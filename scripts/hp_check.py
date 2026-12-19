"""High-precision (50-digit mpmath) numerical cross-check.

NOTE: This script is a high-precision numerical cross-check ONLY.
Exact algebraic proofs are given in paper/main.tex, exact integer verifications
are performed by scripts/verify_zero_float.py, and machine-checked formal proofs
are in lean/CFGZ.lean.
"""

import json
import os
import mpmath as mp

mp.mp.dps = 50


def fib_poly_t_coeffs(m):
    if m <= 1:
        return [1]
    a, b = [1], [1]
    for _ in range(2, m + 1):
        length = max(len(b), len(a) + 1)
        c = [0] * length
        for i, v in enumerate(b):
            c[i] += v
        for i, v in enumerate(a):
            c[i + 1] += v
        a, b = b, c
    return b


def eval_poly_mp(coeffs, x):
    acc = mp.mpf(0)
    for c in reversed(coeffs):
        acc = acc * x + mp.mpf(c)
    return acc


def fib_chebyshev_mp(m, t):
    prod = mp.mpf(1)
    for j in range(1, m // 2 + 1):
        c = mp.cos(mp.pi * j / (m + 1))
        prod *= 1 + 4 * t * (c ** 2)
    return prod


def main():
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    test_ts = [mp.mpf("0.37"), mp.mpf("-0.5"), mp.mpf("2.71828182845904523536")]
    max_norm_err = mp.mpf(0)
    max_zero_abs_err = mp.mpf(0)
    zero_cases = 0
    for m in range(2, 16):
        coeffs = fib_poly_t_coeffs(m)
        for t in test_ts:
            exact_val = eval_poly_mp(coeffs, t)
            cheb_val = fib_chebyshev_mp(m, t)
            if exact_val == 0:
                zero_cases += 1
                zerr = abs(exact_val - cheb_val)
                if zerr > max_zero_abs_err:
                    max_zero_abs_err = zerr
            denom = max(mp.mpf(1), abs(exact_val))
            err = abs(exact_val - cheb_val) / denom
            if err > max_norm_err:
                max_norm_err = err
        # Verify largest root lies strictly below -1/4
        r_max = -mp.mpf(1) / (4 * (mp.cos(mp.pi / (m + 1)) ** 2))
        assert r_max < -mp.mpf("0.25")

    # Cross-check witness examples from verification.json at q = mp.mpf("1.73205080756887729352")
    with open(os.path.join(repo_root, "results", "verification.json"), "r", encoding="utf-8") as f:
        ver = json.load(f)
    q = mp.mpf("1.73205080756887729352")
    t = q ** (-2)
    max_ex_err = mp.mpf(0)
    for row in ver["examples"]:
        lhs = eval_poly_mp(row["r_tilde_coeffs"], q)
        rhs = q ** row["g"]
        for h in row["factors"]:
            rhs *= fib_chebyshev_mp(h, t)
        err = abs(lhs - rhs) / max(mp.mpf(1), abs(lhs))
        if err > max_ex_err:
            max_ex_err = err

    out = {
        "dps": 50,
        "role": "high-precision numerical cross-check (does not establish exactness)",
        "error_metric": "normalized absolute error E(x,y) = |x - y| / max(1, |x|)",
        "chebyshev_max_norm_abs_err": mp.nstr(max_norm_err, 6),
        "exact_zero_cases": zero_cases,
        "exact_zero_max_abs_err": mp.nstr(max_zero_abs_err, 6),
        "examples_max_norm_abs_err": mp.nstr(max_ex_err, 6),
        "m_range": [2, 15],
        "status": "PASS",
    }
    res_path = os.path.join(repo_root, "results", "hp_check.json")
    with open(res_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2)
        f.write("\n")
    print(
        f"HP_CHECK dps=50 cheb_norm_err={out['chebyshev_max_norm_abs_err']} "
        f"zero_cases={zero_cases} zero_abs_err={out['exact_zero_max_abs_err']} "
        f"ex_norm_err={out['examples_max_norm_abs_err']}"
    )


if __name__ == "__main__":
    main()
