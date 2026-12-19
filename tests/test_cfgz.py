"""Unit tests for the exact CFGZ (2013) resolution verifier."""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))

import verify_zero_float as v


def test_ast_zero_float_self():
    assert v.check_ast_zero_float(os.path.join(ROOT, "scripts", "verify_zero_float.py")) == (0, 0, 0, 0, 0)
    assert v.check_ast_zero_float(os.path.abspath(__file__)) == (0, 0, 0, 0, 0)


def test_fib_poly_base_and_linear_coeff():
    assert v.fib_poly_t(0) == (1,)
    assert v.fib_poly_t(1) == (1,)
    assert v.fib_poly_t(2) == (1, 1)
    assert v.fib_poly_t(3) == (1, 2)
    assert v.fib_poly_t(4) == (1, 3, 1)
    assert v.fib_poly_t(5) == (1, 4, 3)
    for m in range(1, 15):
        fm = v.fib_poly_t(m)
        lin = fm[1] if len(fm) > 1 else 0
        assert lin == m - 1


def test_phi_fixes_vn_and_preserves_rtilde():
    for n in range(3, 7):
        vn = v.perm_v(n)
        assert v.w0_inv_w0(vn) == vn
        for u in v.perms_from_word(n, v.omega_word(n)):
            fu = v.w0_inv_w0(u)
            assert v.r_tilde(fu, vn) == v.r_tilde(u, vn)


def test_parabolic_cut_example():
    # n=8: v = (1,4,3,6,5,8,7,2) gives F_2(q^{-2})^3 * q^9
    u = (1, 2, 3, 4, 5, 6, 7, 8)
    w = (1, 4, 3, 6, 5, 8, 7, 2)
    hs = v.cfgz_factors(u, w)
    assert hs == [2, 2, 2]
    assert v.r_tilde(u, w) == v.eval_fib_prod_rtilde(9, hs)
    assert v.r_ord(u, w) == v.eval_fib_prod_rord(9, hs)


def test_boundary_n2_and_n3():
    assert v.cfgz_factors((1, 2), (1, 2)) == []
    assert v.cfgz_factors((1, 2), (2, 1)) == []
    assert v.r_tilde((1, 2), (2, 1)) == (0, 1)
    assert v.r_tilde((1, 2, 3), (3, 1, 2)) == (0, 0, 1)
    assert v.r_tilde((1, 2, 3), (3, 2, 1)) == (0, 1, 0, 1)
    assert v.cfgz_factors((1, 2, 3), (3, 2, 1)) == [2]


def test_ordinary_r_duality_sample():
    pairs = [
        ((1, 2, 3, 4), (3, 4, 1, 2)),
        ((1, 2, 3, 4), (3, 4, 2, 1)),
        ((1, 2, 3, 4, 5), (3, 4, 5, 2, 1)),
        ((1, 2, 3, 4, 5, 6), (3, 2, 5, 6, 1, 4)),
    ]
    for u, w in pairs:
        hs = v.cfgz_factors(u, w)
        g = v.inv_count(w) - v.inv_count(u)
        assert v.r_ord(u, w) == v.eval_fib_prod_rord(g, hs)
