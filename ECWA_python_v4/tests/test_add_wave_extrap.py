#!/usr/bin/env python
# Author: Timothy J. Welch
"""Regression tests for ``add_wave`` with windows that do not divide Nfr-1.

``add_wave`` builds ``t_dummy = 1 : win : Nfr`` and interpolates the reduced
series at every frame index 2..Nfr.  When ``win`` does not divide ``Nfr-1``
(e.g. win=12 for Nfr=10001), the last frames query beyond ``t_dummy[-1]``;
without extrapolation they come back NaN and poison the whole synthesis
(epsilon = NaN).  These tests pin down:

  * finite output for non-dividing windows (the bug);
  * linear extrapolation semantics for the tail frames (independent formula);
  * bit-exact invariance of the dividing-window reference path (W=20).
"""
import numpy as np

from ecwa.core import add_wave, periodic_gaussian

NFR = 10
DT = 0.01
THETAP = np.arange(7) * (2.0 * np.pi / 7)
TH0 = 0.5


def _red(win):
    return len(np.arange(1, NFR + 1, win))


def test_finite_when_win_does_not_divide_nfr():
    for win in (2, 4, 5):
        n = _red(win)
        A = np.linspace(1.0, 2.0, n)
        sig = np.full(n, 0.5)
        v = np.full(n, 0.1)
        out = add_wave(np.zeros((7, NFR)), NFR, THETAP, TH0, v, A, sig, DT, win=win)
        assert np.all(np.isfinite(out)), f"win={win} produced non-finite output"
    # the production case: Nfr=10001 with win=12 (10000 % 12 == 4)
    Nfr = 10001
    n = len(np.arange(1, Nfr + 1, 12))
    A = np.linspace(1.0, 2.0, n)
    sig = np.full(n, 0.5)
    v = np.full(n, 0.1)
    out = add_wave(np.zeros((7, Nfr)), Nfr, THETAP, TH0, v, A, sig, DT, win=12)
    assert np.all(np.isfinite(out)), "win=12, Nfr=10001 produced non-finite output"


def test_tail_frames_are_linear_extrapolation():
    """Tail-frame A/sigma/v must equal the linear extrapolation of the reduced
    series (slope = (last - second-last) / win), verified against an
    independent per-frame construction of the expected columns."""
    win = 4  # t_dummy = [1, 5, 9]; frame 10 lies beyond
    n = _red(win)
    t_dummy = np.arange(1, NFR + 1, win, dtype=float)
    A = 10.0 + np.arange(n, dtype=float)          # slope 1 per reduced sample
    sig = 0.5 + 0.01 * np.arange(n, dtype=float)
    v = np.full(n, 0.1)                           # constant: slope 0
    out = add_wave(np.zeros((7, NFR)), NFR, THETAP, TH0, v, A, sig, DT, win=win)

    def series_at(series, x):
        if x > t_dummy[-1]:
            return series[-1] + (series[-1] - series[-2]) / win * (x - t_dummy[-1])
        return float(np.interp(x, t_dummy, series))

    theta = TH0
    for i in range(1, NFR + 1):                   # 1-based frame index
        A_it = series_at(A, i)
        sig_it = series_at(sig, i)
        v_it = series_at(v, i - 1)
        if i > 1:
            theta += v_it * DT
        expect = periodic_gaussian(THETAP, theta, A_it, sig_it)
        np.testing.assert_allclose(out[:, i - 1], expect, rtol=1e-12, atol=1e-15,
                                   err_msg=f"frame {i}")


def test_invariant_when_win_divides_nfr():
    """Win=3 divides NFR-1: every query is in range.  The output must match the
    pure in-range (clamped-interp) reference exactly -- the dividing-window
    behaviour (e.g. the W=20 production setting) must not change."""
    win = 3
    n = _red(win)
    t_dummy = np.arange(1, NFR + 1, win, dtype=float)
    A = np.sin(np.linspace(0, 3, n)) + 2.0
    sig = np.full(n, 0.4)
    v = np.cos(np.linspace(0, 2, n)) * 0.2
    out = add_wave(np.zeros((7, NFR)), NFR, THETAP, TH0, v, A, sig, DT, win=win)

    theta = TH0
    for i in range(1, NFR + 1):
        A_it = float(np.interp(i, t_dummy, A))
        sig_it = float(np.interp(i, t_dummy, sig))
        v_it = float(np.interp(i - 1, t_dummy, v))
        if i > 1:
            theta += v_it * DT
        expect = periodic_gaussian(THETAP, theta if i > 1 else TH0, A_it, sig_it)
        np.testing.assert_allclose(out[:, i - 1], expect, rtol=1e-15, atol=1e-18)
