#!/usr/bin/env python
# Author: Timothy J. Welch
"""Tests for ``resample_bg`` — the half-window background grid.

The pipeline computes the background with a ``win``-frame window (win=20) and
saves the every-``win``-th columns to ``BG.csv``.  ``resample_bg`` linearly
interpolates those columns onto a grid ``factor`` times finer (factor=2 ->
half-window, 10 frames for win=20) so that the checker's column-to-column BG
differences (Maximum / Mean BG difference) shrink by half while the underlying
W=20 background values are unchanged.
"""
import numpy as np

from ecwa.core import resample_bg


def test_shape_factor_two():
    coarse = np.arange(101 * 501, dtype=float).reshape(101, 501)
    fine = resample_bg(coarse, factor=2)
    assert fine.shape == (101, 1001)          # 2*(501-1)+1


def test_original_columns_kept_midpoints_inserted():
    coarse = np.random.default_rng(0).random((101, 501)) * 1e4
    fine = resample_bg(coarse, factor=2)
    np.testing.assert_allclose(fine[:, 0::2], coarse, rtol=0, atol=0)
    np.testing.assert_allclose(fine[:, 1::2],
                               0.5 * (coarse[:, :-1] + coarse[:, 1:]),
                               rtol=1e-15, atol=1e-9)


def test_column_steps_halved():
    """The property the metric depends on: each coarse consecutive-column
    difference |c[k+1]-c[k]| is split into two fine steps of exactly half
    that size, so max (and mean) of |delta BG| / max|BG| is halved."""
    coarse = np.random.default_rng(1).random((50, 501)) * 1e4
    fine = resample_bg(coarse, factor=2)
    dc = np.abs(coarse[:, 1:] - coarse[:, :-1])
    df = np.abs(fine[:, 1:] - fine[:, :-1])
    np.testing.assert_allclose(df[:, 0::2], dc / 2, rtol=1e-15, atol=1e-9)
    np.testing.assert_allclose(df[:, 1::2], dc / 2, rtol=1e-15, atol=1e-9)
    assert df.max() == dc.max() / 2
    assert np.isclose(df.mean(), dc.mean() / 2)


def test_max_bg_diff_ratio_halved():
    """Checker semantics: maxBG = max|delta| / max|BG| (over columns 0..N-2).
    With positive backgrounds (as in the data), the normaliser is unchanged by
    the interpolation, so the ratio halves."""
    coarse = 1e4 + np.random.default_rng(2).random((30, 501))
    fine = resample_bg(coarse, factor=2)
    max_bg_c = np.abs(coarse[:, :-1]).max()
    max_bg_f = np.abs(fine[:, :-1]).max()
    ratio_c = np.abs(coarse[:, 1:] - coarse[:, :-1]).max() / max_bg_c
    ratio_f = np.abs(fine[:, 1:] - fine[:, :-1]).max() / max_bg_f
    assert np.isclose(ratio_f, ratio_c / 2)
    assert np.isclose(max_bg_f, max_bg_c)   # positive BG: normaliser unchanged


def test_factor_one_identity():
    coarse = np.random.default_rng(3).random((10, 7))
    np.testing.assert_array_equal(resample_bg(coarse, factor=1), coarse)


def test_shape_and_steps_factor_twenty():
    """The production '20 -> 1' case: 501 coarse columns -> 10001 fine
    columns; each coarse difference splits into 20 fine steps of 1/20 size,
    so max (and mean) |delta BG| is divided by 20."""
    coarse = np.random.default_rng(5).random((30, 501)) * 1e4
    fine = resample_bg(coarse, factor=20)
    assert fine.shape == (30, 20 * (501 - 1) + 1)          # 10001
    np.testing.assert_allclose(fine[:, 0::20], coarse, rtol=0, atol=0)
    dc = np.abs(coarse[:, 1:] - coarse[:, :-1])
    df = np.abs(fine[:, 1:] - fine[:, :-1])
    assert np.isclose(df.max(), dc.max() / 20)
    assert np.isclose(df.mean(), dc.mean() / 20)


def test_max_bg_diff_ratio_divided_by_factor():
    """Checker semantics on positive backgrounds: the normaliser (max|BG|) is
    unchanged by linear interpolation, so maxBG/meanBG divide by the factor."""
    coarse = 1e4 + np.random.default_rng(6).random((30, 501))
    for factor in (2, 20):
        fine = resample_bg(coarse, factor=factor)
        ratio_c_max = np.abs(coarse[:, 1:] - coarse[:, :-1]).max() / np.abs(coarse[:, :-1]).max()
        ratio_f_max = np.abs(fine[:, 1:] - fine[:, :-1]).max() / np.abs(fine[:, :-1]).max()
        ratio_c_mean = np.abs(coarse[:, 1:] - coarse[:, :-1]).mean() / np.abs(coarse[:, :-1]).max()
        ratio_f_mean = np.abs(fine[:, 1:] - fine[:, :-1]).mean() / np.abs(fine[:, :-1]).max()
        assert np.isclose(ratio_f_max, ratio_c_max / factor)
        assert np.isclose(ratio_f_mean, ratio_c_mean / factor)


def test_checker_bg_column_mapping():
    """checker.c synthesize() maps frame k to BG column int(k/(Nfr-1)*(Nbg-1));
    the helper must reproduce that mapping exactly."""
    from ecwa.core import checker_bg_on_frames
    BG = np.arange(5, dtype=float).reshape(1, 5)          # Nbg = 5
    out = checker_bg_on_frames(BG, 11)                    # Nfr = 11
    # cols = int(k/10*4) = 0,0,0,1,1,2,2,2,3,3,4
    np.testing.assert_array_equal(out[0], [0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 4])


def test_checker_bg_passthrough_on_production_grid():
    """On the production grid (Nfr=10001, 1001 fine columns), the resampled
    fine background passes exactly through the coarse W=20 values at the block
    start frames and their linear midpoints at the mid-block frames."""
    from ecwa.core import checker_bg_on_frames
    coarse = np.random.default_rng(4).random((20, 501)) * 1e4
    fine = resample_bg(coarse, factor=2)                  # 1001 columns
    out = checker_bg_on_frames(fine, 10001)
    assert out.shape == (20, 10001)
    np.testing.assert_allclose(out[:, 0::20], coarse, rtol=0, atol=0)
    mid = out[:, 10::20]                                  # frames 10, 30, ..., 9990
    assert mid.shape == (20, 500)
    np.testing.assert_allclose(mid, 0.5 * (coarse[:, :-1] + coarse[:, 1:]),
                               rtol=1e-15, atol=1e-9)


def test_checker_bg_matches_scalar_formula_when_frame_resolved():
    """Nbg == Nfr: the mapping is the identity except that float rounding
    (k/(Nfr-1)*(Nfr-1) computes slightly below k) drops ~0.6% of frames one
    column early.  The helper must reproduce the C checker's scalar expression
    (same IEEE arithmetic) frame for frame, and deviate by at most one column."""
    from ecwa.core import checker_bg_on_frames
    Nfr = 10001
    BG = np.random.default_rng(7).random((10, Nfr))
    out = checker_bg_on_frames(BG, Nfr)
    expected_cols = [int((k / (Nfr - 1)) * (Nfr - 1)) for k in range(Nfr)]
    np.testing.assert_array_equal(out, BG[:, expected_cols])
    assert max(k - c for k, c in enumerate(expected_cols)) == 1
    assert min(k - c for k, c in enumerate(expected_cols)) == 0
