#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAX_WAVES 100
#define L (2.0*M_PI)

typedef struct {
    double *A;
    double *sigma;
    double *v;
    double *t;
    int Nt;
    double theta0;
} Wave;

typedef struct {
    double *XT;
    double *BG;
    int Nb;
    int Nfr;
    int Nbg;
    double dt;
    Wave waves[MAX_WAVES];
    int num_waves;
} Data;

/* ======================== Utility Functions ======================== */

double wrap(double x) {
    // return fmod(fmod(x + L/2.0, L) + L, L) - L/2.0;
    return fmod(fmod(x + L/2.0, L) + L, L) - L/2.0;
}

double mod_positive(double x) {
    double r = fmod(x, L);
    return (r < 0) ? r + L : r;
}

double interp1(double *x, double *y, int n, double xi) {
    if (xi <= x[0]) return y[0];
    if (xi >= x[n-1]) return y[n-1];

    for (int i = 0; i < n-1; i++) {
        if (xi >= x[i] && xi <= x[i+1]) {
            double t = (xi - x[i]) / (x[i+1] - x[i]);
            return y[i] + t * (y[i+1] - y[i]);
        }
    }
    return 0.0;
}

/* ======================== CSV Readers ======================== */

double* read_csv_flat(const char *filename, int *rows, int *cols)
{
    FILE *fp = fopen(filename, "r");
    if (!fp) {
        perror("Failed to open file");
        exit(1);
    }

    char *line = NULL;
    size_t len = 0;
    ssize_t read;

    int r = 0;
    int c = -1;
    int capacity = 1024;
    int count = 0;

    double *row_major = malloc(capacity * sizeof(double));

    // --- Read row-wise first ---
    while ((read = getline(&line, &len, fp)) != -1) {

        int current_cols = 0;
        char *token = strtok(line, ",\n\r");

        while (token) {

            if (count >= capacity) {
                capacity *= 2;
                row_major = realloc(row_major, capacity * sizeof(double));
            }

            row_major[count++] = atof(token);
            current_cols++;
            token = strtok(NULL, ",\n\r");
        }

        if (c == -1)
            c = current_cols;
        else if (current_cols != c) {
            printf("ERROR: Inconsistent column count in %s\n", filename);
            printf("Expected %d columns, got %d\n", c, current_cols);
            exit(1);
        }

        r++;
    }

    free(line);
    fclose(fp);

    *rows = r;
    *cols = c;

    // --- Allocate column-major array ---
    double *col_major = malloc(r * c * sizeof(double));

    // Convert row-major → column-major
    for (int i = 0; i < r; i++) {
        for (int j = 0; j < c; j++) {
            col_major[j*r + i] = row_major[i*c + j];
        }
    }

    free(row_major);

    return col_major;
}

double* read_csv_vector(const char *filename, int *n)
{
    int rows, cols;
    double *data = read_csv_flat(filename, &rows, &cols);

    if (rows != 1 && cols != 1) {
        printf("ERROR: %s is not a vector (got %d x %d)\n",
               filename, rows, cols);
        exit(1);
    }

    *n = rows * cols;
    return data;
}

int file_exists(const char *filename)
{
    FILE *fp = fopen(filename, "r");
    if (!fp) return 0;
    fclose(fp);
    return 1;
}

/* ======================== FUNCTION 1 ======================== */
/* Load all data (ECWA_python_v4 layout) */

Data* load_all_data(const char *dir) {

    Data *data = malloc(sizeof(Data));

    int rows, cols;

    char path[512];

    /* Load XT */
    snprintf(path, sizeof(path), "%s/XT.csv", dir);
    data->XT = read_csv_flat(path, &rows, &cols);
    data->Nb = rows;
    data->Nfr = cols;

    /* Load background */
    int r2, c2;
    snprintf(path, sizeof(path), "%s/BG.csv", dir);
    data->BG = read_csv_flat(path, &r2, &c2);
    data->Nbg = c2;

    /* Load dt */
    int r_dt, c_dt;
    snprintf(path, sizeof(path), "%s/dt.csv", dir);

    double *tmp = read_csv_flat(path, &r_dt, &c_dt);

    if (r_dt * c_dt != 1) {
        fprintf(stderr, "dt.csv must contain exactly one value\n");
        exit(EXIT_FAILURE);
    }

    data->dt = tmp[0];
    free(tmp);

    data->num_waves = 0;

    /* Load wave systems.
     *
     * ECWA_python_v4 saves each system in wave_sys_{i}/ as
     *   theta0.csv             n_g starts (one per Gaussian position)
     *   v.csv                  velocity shared by the system's components
     *   single Gaussian        A.csv, sigma.csv
     *   multi-Gaussian (K=1)   A_{g}.csv, sigma_{g}.csv          (g = 1..n_g)
     *   K-component  (K>1)     A_{g}c{c}.csv, sigma_{g}c{c}.csv
     * Every (position, component) pair is one Gaussian advected by the shared
     * velocity, so each pair becomes one Wave entry. */
    for (int i = 1; i <= MAX_WAVES; i++) {

        snprintf(path, sizeof(path), "%s/wave_sys_%d/theta0.csv", dir, i);
        if (!file_exists(path)) break;

        int n_g, Nt, K = 0, ncomp, comp, g, c;
        double *th0, *v, *t;
        char pathA[512];
        char pathS[512];
        char name[16];
        Wave *w;

        /* theta0 starts (n_g values) */
        th0 = read_csv_vector(path, &n_g);

        /* shared velocity series */
        snprintf(path, sizeof(path), "%s/wave_sys_%d/v.csv", dir, i);
        v = read_csv_vector(path, &Nt);

        /* Create shared time vector */
        t = malloc(Nt * sizeof(double));
        double dt_dummy = (double)(data->Nfr - 1) / (double)(Nt - 1);
        for (int k = 0; k < Nt; k++) {
            t[k] = k * dt_dummy;
        }

        /* K = number of A_{g}c{c} components (counted from the g=1 row) */
        for (c = 1; ; c++) {
            snprintf(pathA, sizeof(pathA), "%s/wave_sys_%d/A_1c%d.csv", dir, i, c);
            if (!file_exists(pathA)) break;
            K++;
        }

        snprintf(path, sizeof(path), "%s/wave_sys_%d/A.csv", dir, i);
        if (K > 0)
            ncomp = n_g * K;                    /* K-component profiles */
        else if (file_exists(path))
            ncomp = 1;                          /* single Gaussian */
        else
            ncomp = n_g;                        /* multi-Gaussian */

        for (comp = 0; comp < ncomp; comp++) {

            if (data->num_waves >= MAX_WAVES) {
                fprintf(stderr, "ERROR: more than %d Gaussian components\n",
                        MAX_WAVES);
                exit(EXIT_FAILURE);
            }

            w = &data->waves[data->num_waves];

            if (K > 0) {
                g = comp / K;
                c = comp % K;
                snprintf(name, sizeof(name), "%dc%d", g + 1, c + 1);
            } else if (ncomp == 1) {
                g = 0;
                name[0] = '\0';
            } else {
                g = comp;
                snprintf(name, sizeof(name), "%d", g + 1);
            }

            if (name[0] == '\0') {
                snprintf(pathA, sizeof(pathA), "%s/wave_sys_%d/A.csv", dir, i);
                snprintf(pathS, sizeof(pathS), "%s/wave_sys_%d/sigma.csv", dir, i);
            } else {
                snprintf(pathA, sizeof(pathA), "%s/wave_sys_%d/A_%s.csv", dir, i, name);
                snprintf(pathS, sizeof(pathS), "%s/wave_sys_%d/sigma_%s.csv", dir, i, name);
            }

            int nA, nS;
            w->A = read_csv_vector(pathA, &nA);
            w->sigma = read_csv_vector(pathS, &nS);
            if (nA != Nt || nS != Nt) {
                fprintf(stderr, "ERROR: wave_sys_%d A/sigma length (%d/%d) "
                        "!= v length (%d)\n", i, nA, nS, Nt);
                exit(EXIT_FAILURE);
            }

            w->v = v;                           /* shared by the system */
            w->t = t;
            w->Nt = Nt;
            w->theta0 = th0[g];

            data->num_waves++;
        }

        free(th0);
    }

    return data;
}

/* ======================== FUNCTION 2 ======================== */
/* Compute epsilon */

double compute_epsilon(Data *data) {

    int Nb = data->Nb;
    int Nfr = data->Nfr;
    int Nbg  = data->Nbg;

    /* interpolate XT_bg from BG */
    double *XT_bg = malloc(Nb * Nfr * sizeof(double));
    double scale = (double)(Nbg - 1) / (Nfr - 1);
    for (int k = 0; k < Nfr; k++) {
        int j = (int)(k * scale);   // floor
        for (int i = 0; i < Nb; i++) {
            XT_bg[i + k*Nb] = data->BG[i + j*Nb];
        }
    }

    double *XT_syn = malloc(Nb * Nfr * sizeof(double));
    memcpy(XT_syn, XT_bg, Nb * Nfr * sizeof(double));

    double dth = 2.0 * M_PI / Nb;

    /* theta grid */
    double *theta = malloc(Nb * sizeof(double));
    for (int i = 0; i < Nb; i++)
        theta[i] = i * dth;

    /* Loop over waves */
    for (int w = 0; w < data->num_waves; w++) {

        Wave *wave = &data->waves[w];

        /* Make time array */
        double dt = 1;

        double theta0 = wave->theta0;

        /* Initial frame */
        for (int i = 0; i < Nb; i++) {
            double dx = wrap(theta[i] - theta0);
            XT_syn[i] += wave->A[0] *
                exp(-dx*dx / (2.0 * wave->sigma[0] * wave->sigma[0]));
        }

        /* Time loop */
        for (int it = 1; it < Nfr; it++) {
            double A_it     = interp1(wave->t, wave->A, wave->Nt, (double)it);
            double sigma_it = interp1(wave->t, wave->sigma, wave->Nt, (double)it);
            double v_it     = interp1(wave->t, wave->v, wave->Nt, (double)(it-1));

            theta0 += v_it * data->dt;
            theta0 = mod_positive(theta0);

            for (int i = 0; i < Nb; i++) {
                double dx = wrap(theta[i] - theta0);
                XT_syn[i + it*Nb] +=
                    A_it * exp(-dx*dx / (2.0 * sigma_it * sigma_it));
            }
        }
    }

    /* Compute epsilon */
    double XT_energy = 0.0;
    double diff_sum = 0.0;

    for (int i = 0; i < Nb * Nfr; i++) {
        XT_energy += fabs(data->XT[i]);
        diff_sum  += fabs(XT_syn[i] - data->XT[i]);
    }

    free(XT_syn);
    free(theta);

    double epsilon = diff_sum / XT_energy;

    return epsilon;
}

/* ======================== MAIN ======================== */

int main(int argc, char *argv[]) {

    if (argc < 2) {
        fprintf(stderr, "Usage: %s <data_directory>\n", argv[0]);
        return 1;
    }

    const char *data_dir = argv[1];

    Data *data = load_all_data(data_dir);

    double epsilon_print = compute_epsilon(data);

    printf("residual energy fraction = %.3e\n", epsilon_print);

    return 0;
}
