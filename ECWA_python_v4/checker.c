#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include "densemat.h"

#define MAX_WAVES 100
#define L (2.0*M_PI)

typedef struct {
    double *A;
    double *sigma;
    double *v;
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
            w->Nt = Nt;
            w->theta0 = th0[g];

            data->num_waves++;
        }

        free(th0);
    }

    return data;
}

/* ======================== FUNCTION 2 ======================== */

double range2pi(double x) {
  return x - L * floor (x / L);
}

double wrap(double x) {
  return range2pi(x+M_PI)-M_PI;
}

double interpolate(int Nfr, int Nt, double *y, double k) {
  double a = (k/(double)(Nfr-1))*(Nt-1);
    int j = floor(a);
    // avoid accessing y[j+1] if we're at the very end where y[j+1] does not exist
    double yj = densematn_get(y, 1, 0, j);
    if (j+1<Nt) {
      double yj1 = densematn_get(y, 1, 0, j+1);
      return ((j+1)-a)*yj + (a-j) * yj1;
    }
    else return yj;
}

double synthesize(Data *data) {
  int Nw = data->num_waves;
  int Nb = data->Nb;
  int Nfr = data->Nfr;
  int Nbg  = data->Nbg;
  double dt = data->dt;
  Wave *waves = data->waves;
  double *BG = data->BG;
  double *X = data->XT;
  double theta [ MAX_WAVES ];
  double diff_sum=0.0, energy=0.0, x;
  int w,k,i;

  for (k = 0; k < Nfr; k++) {
    int bg_col = (int)((k/(double)(Nfr - 1))*(Nbg - 1));
    for (i = 0; i < Nb; i++) {
      double a = densematn_get(BG, Nb, i, bg_col);
      for (w = 0; w < Nw; w++) {
        int Nt = waves[w].Nt;
        double A     = interpolate(Nfr,Nt, waves[w].A, k);
        double sigma = interpolate(Nfr,Nt, waves[w].sigma, k);

	if (i==0)
	  if (k==0)
	    theta[w] = waves[w].theta0;
	  else {
	    double v = interpolate(Nfr,Nt, waves[w].v, k-1);
	    theta[w] = range2pi (theta[w] + v * dt);
	  }
        double dx = wrap(i * (L / Nb) - theta[w]);   
        a += A * exp(-(dx*dx / (2.0 * (sigma * sigma))));
      }
      x = densematn_get(X, Nb, i, k);
      energy += fabs(x);
      diff_sum += fabs (x-a);
    }
  }
  return diff_sum / energy;
}


/* ======================== FUNCTION 3 ======================== */

void slowly_varying(Data *data) {
  int Nw = data->num_waves;
  int Nb = data->Nb;
  int Nfr = data->Nfr;
  int Nbg  = data->Nbg;
  Wave *waves = data->waves;
  double *BG = data->BG;
  int w,k,i;

  double BGmax = 0.0, BGdiff = 0.0;
  double BGdiff_sum = 0.0;
  long BGdiff_n = 0;

  for (i=0; i<Nb; i++)
    for (k=1; k < Nbg; k++) {
      double d = fabs(densematn_get(BG,Nb,i,k)-densematn_get(BG,Nb,i,k-1));
      BGmax = fmax(BGmax, fabs(densematn_get(BG,Nb,i,k-1)));
      BGdiff = fmax(BGdiff, d);
      BGdiff_sum += d;
      BGdiff_n++;
    }
  printf("  Maximum BG difference: %f\n", BGdiff/BGmax);
  /* mean of the same |BG[k]-BG[k-1]| differences (columns 0..Nbg-2 set),
     normalized by the same BGmax, so it is comparable with the max */
  printf("  Mean BG difference: %f\n", (BGdiff_sum/BGdiff_n)/BGmax);

  for (w=0; w<Nw; w++) {
    int Nt = waves[w].Nt;
    double mA = 0.0, msigma = 0.0, mv = 0.0;
    double dA = 0.0, dsigma = 0.0, dv = 0.0;
    for (k=1; k<Nt; k++) {
      mA = fmax(dA, fabs(densematn_get(waves[w].A, 1, 0, k-1)));
      dA = fmax(dA, fabs (densematn_get(waves[w].A, 1, 0, k)-densematn_get(waves[w].A, 1, 0, k-1)));
      msigma = fmax(dsigma, fabs (densematn_get(waves[w].sigma, 1, 0, k-1)));
      dsigma = fmax(dsigma, fabs (densematn_get(waves[w].sigma, 1, 0, k)-densematn_get(waves[w].sigma, 1, 0, k-1)));
      mv = fmax(dv, fabs (densematn_get(waves[w].v, 1, 0, k-1)));
      dv = fmax(dv, fabs (densematn_get(waves[w].v, 1, 0, k)-densematn_get(waves[w].v, 1, 0, k-1)));
    }
    printf("  Maximum A%d difference: %f\n", w, dA/mA);    
    printf("  Maximum S%d difference: %f\n", w, dsigma/msigma);    
    printf("  Maximum v%d difference: %f\n", w, dv/mv);    
  }
}


/* ======================== MAIN ======================== */

int main(int argc, char *argv[]) {

    if (argc < 2) {
        fprintf(stderr, "Usage: %s <data_directory>\n", argv[0]);
        return 1;
    }

    const char *data_dir = argv[1];

    Data *data = load_all_data(data_dir);

    double epsilon = synthesize(data);

    printf("residual energy fraction = %0.6f\n", epsilon);
    slowly_varying(data);

    return 0;
}
