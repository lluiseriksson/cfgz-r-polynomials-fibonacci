"""Exact zero-float verification of the Chen-Fan-Guo-Zhong (2013) resolution.

All polynomial arithmetic uses exact Python arbitrary-precision integers (ZZ[q], ZZ[t]).
No floating-point operations, literals, or modules are used anywhere in this script.
"""

import ast
import json
import os
import sys
from itertools import permutations


def check_ast_zero_float(filepath):
    """Return (float_lits, float_calls, float_imps, div_ops, neg_pows) counts."""
    with open(filepath, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    float_lits = 0
    float_calls = 0
    float_imps = 0
    div_ops = 0
    neg_pows = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("float", "complex"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imps += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imps += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                neg_pows += 1
            elif isinstance(node.right, ast.Constant) and isinstance(node.right.value, int) and node.right.value < 0:
                neg_pows += 1
    return (float_lits, float_calls, float_imps, div_ops, neg_pows)


def apply_s_right(p, i):
    """Right-multiply permutation p by simple transposition s_{i+1} (0-indexed i)."""
    lst = list(p)
    lst[i], lst[i + 1] = lst[i + 1], lst[i]
    return tuple(lst)


def apply_s_left(p, i):
    """Left-multiply permutation p by simple transposition s_{i+1} (0-indexed i)."""
    a, b = i + 1, i + 2
    return tuple(b if x == a else (a if x == b else x) for x in p)


def compose(p, q):
    """Permutation composition (p * q)(i) = p(q(i))."""
    return tuple(p[q[i] - 1] for i in range(len(p)))


def embed(p, n, offset):
    """Embed a permutation of S_k into S_n acting on {offset+1, ..., offset+k}."""
    out = list(range(1, n + 1))
    for i, val in enumerate(p):
        out[offset + i] = offset + val
    return tuple(out)


def w0_inv_w0(p):
    """Apply the Coxeter diagram automorphism phi(p) = w_0 p^{-1} w_0."""
    n = len(p)
    inv = [0] * n
    for i, val in enumerate(p):
        inv[val - 1] = i + 1
    return tuple(n + 1 - inv[n - 1 - i] for i in range(n))


def inv_count(p):
    """Coxeter length (inversion number) of permutation p."""
    c = 0
    n = len(p)
    for i in range(n):
        pi = p[i]
        for j in range(i + 1, n):
            if pi > p[j]:
                c += 1
    return c


def bruhat_leq(u, v):
    """Tableau criterion for Bruhat order u <= v in S_n."""
    n = len(u)
    for i in range(n - 1):
        su = sorted(u[: i + 1])
        sv = sorted(v[: i + 1])
        for j in range(i + 1):
            if su[j] > sv[j]:
                return False
    return True


def poly_norm(coeffs):
    out = list(coeffs)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out) if out else (0,)


def poly_add_shift(p1, p2, shift=0):
    """Compute p1(x) + x^shift * p2(x) in ZZ[x]."""
    length = max(len(p1), len(p2) + shift)
    out = [0] * length
    for i, c in enumerate(p1):
        out[i] += c
    for i, c in enumerate(p2):
        out[i + shift] += c
    return poly_norm(out)


def poly_add_lin(p1, p2):
    """Compute q * p1(q) + (q - 1) * p2(q) in ZZ[q] for ordinary R-polynomials."""
    length = max(len(p1) + 1, len(p2) + 1)
    out = [0] * length
    for i, c in enumerate(p1):
        out[i + 1] += c
    for i, c in enumerate(p2):
        out[i + 1] += c
        out[i] -= c
    return poly_norm(out)


def poly_mul(p1, p2):
    """Multiply two polynomials in ZZ[x]."""
    out = [0] * (len(p1) + len(p2) - 1)
    for i, a in enumerate(p1):
        for j, b in enumerate(p2):
            out[i + j] += a * b
    return poly_norm(out)


def poly_pow_q_minus_1(k):
    """Compute (q - 1)^k in ZZ[q]."""
    res = (1,)
    for _ in range(k):
        res = poly_mul(res, (-1, 1))
    return res


def fib_poly_t(m):
    """q-Fibonacci polynomial F_m(t): F_0 = F_1 = 1, F_m(t) = F_{m-1}(t) + t F_{m-2}(t)."""
    if m <= 1:
        return (1,)
    a, b = (1,), (1,)
    for _ in range(2, m + 1):
        a, b = b, poly_add_shift(b, a, 1)
    return b


def fib_poly_q_tilde(m):
    """Cleared ordinary polynomial f~_m(q) = (q - 1)^{2*floor(m/2)} F_m(q/(q-1)^2)."""
    ft = fib_poly_t(m)
    d = len(ft) - 1
    out = (0,)
    for i, c in enumerate(ft):
        if c == 0:
            continue
        term = [0] * (i + 1)
        term[i] = c
        part = poly_mul(tuple(term), poly_pow_q_minus_1(2 * (d - i)))
        out = poly_add_shift(out, part, 0)
    return out


def eval_fib_prod_rtilde(g, hs):
    """Compute q^g * prod_{h in hs} F_h(q^{-2}) in ZZ[q]."""
    p = (1,)
    for h in hs:
        if h >= 2:
            p = poly_mul(p, fib_poly_t(h))
    deg_t = len(p) - 1
    assert g >= 2 * deg_t
    out = [0] * (g + 1)
    for i, c in enumerate(p):
        out[g - 2 * i] = c
    return poly_norm(out)


def eval_fib_prod_rord(g, hs):
    """Compute (q - 1)^{g - sum 2*floor(h/2)} * prod f~_h(q) in ZZ[q]."""
    p = (1,)
    used = 0
    for h in hs:
        if h >= 2:
            p = poly_mul(p, fib_poly_q_tilde(h))
            used += 2 * (h // 2)
    assert g >= used
    return poly_mul(poly_pow_q_minus_1(g - used), p)


_rtilde_cache = {}
_rord_cache = {}


def r_tilde(u, v):
    """Exact Kazhdan-Lusztig R-tilde polynomial via rightmost-descent recurrence."""
    if u == v:
        return (1,)
    if not bruhat_leq(u, v):
        return (0,)
    key = (u, v)
    if key in _rtilde_cache:
        return _rtilde_cache[key]
    n = len(v)
    s = max(i for i in range(n - 1) if v[i] > v[i + 1])
    vs = apply_s_right(v, s)
    us = apply_s_right(u, s)
    if u[s] > u[s + 1]:
        res = r_tilde(us, vs)
    else:
        res = poly_add_shift(r_tilde(us, vs), r_tilde(u, vs), 1)
    _rtilde_cache[key] = res
    return res


def r_ord(u, v):
    """Exact ordinary Kazhdan-Lusztig R-polynomial via rightmost-descent recurrence."""
    if u == v:
        return (1,)
    if not bruhat_leq(u, v):
        return (0,)
    key = (u, v)
    if key in _rord_cache:
        return _rord_cache[key]
    n = len(v)
    s = max(i for i in range(n - 1) if v[i] > v[i + 1])
    vs = apply_s_right(v, s)
    us = apply_s_right(u, s)
    if u[s] > u[s + 1]:
        res = r_ord(us, vs)
    else:
        res = poly_add_lin(r_ord(us, vs), r_ord(u, vs))
    _rord_cache[key] = res
    return res


def omega_word(n):
    """Reduced expression Omega_n = s_2 s_1 s_3 s_2 ... s_{n-1} s_{n-2} (0-indexed)."""
    w = []
    for k in range(2, n):
        w.append(k - 1)
        w.append(k - 2)
    return w


def omega_star_word(n):
    """Reduced expression Omega_n^* = Omega_n s_{n-1} (0-indexed)."""
    if n == 2:
        return [0]
    return omega_word(n) + [n - 2]


def perm_v(n):
    if n == 2:
        return (1, 2)
    return tuple(list(range(3, n + 1)) + [1, 2])


def perm_v_star(n):
    if n == 2:
        return (2, 1)
    return tuple(list(range(3, n + 1)) + [2, 1])


def perms_from_word(n, w):
    e = tuple(range(1, n + 1))
    cur = {e}
    for s in w:
        nxt = set(cur)
        for p in cur:
            if p[s] < p[s + 1]:
                nxt.add(apply_s_right(p, s))
        cur = nxt
    return sorted(cur)


def canonical_right_bits(n, w, p):
    bits = [0] * len(w)
    cur = list(p)
    for idx in range(len(w) - 1, -1, -1):
        s = w[idx]
        if cur[s] > cur[s + 1]:
            cur[s], cur[s + 1] = cur[s + 1], cur[s]
            bits[idx] = 1
    assert cur == list(range(1, n + 1))
    return tuple(bits)


def h_stat_from_word(n, sw):
    d = sum(1 for i in range(len(sw) - 1) if sw[i] - sw[i + 1] == 1)
    return n - len(sw) + d


def h_vn(n, u):
    w = omega_word(n)
    bits = canonical_right_bits(n, w, u)
    return n - sum(1 for j in range(n - 2) if bits[2 * j] or bits[2 * j + 1])


def decompose_parabolic_cut(u, a):
    """Unique decomposition u = iota_0(u_1) * iota_{a-1}(u_2) for u in W_1 W_2."""
    n = len(u)
    u1 = list(u[: a - 1])
    pos_small = [i for i in range(a - 1, n) if u[i] <= a]
    assert len(pos_small) == 1
    ia = pos_small[0]
    u1.append(u[ia])
    u2 = []
    for i in range(a - 1, n):
        if i == ia:
            u2.append(1)
        else:
            u2.append(u[i] - a + 1)
    return tuple(u1), tuple(u2)


def cfgz_factors(u, v):
    """Constructive algorithm returning multiset h_i >= 2 for any e <= u <= v <= v_n^*."""
    n = len(v)
    if u == v or n <= 2:
        return []
    vn = perm_v(n)
    vns = perm_v_star(n)
    if v == vn:
        m = h_vn(n, u) - 2
        return [m] if m >= 2 else []
    if v == vns:
        if u.index(2) < u.index(1):
            m = h_vn(n, apply_s_left(u, 0)) - 2
        elif u[-1] == 2:
            m = h_vn(n, u) - 2
        else:
            m = h_vn(n, u) - 1
        return [m] if m >= 2 else []
    bits = canonical_right_bits(n, omega_star_word(n), v)
    cut_a = None
    for j in range(n - 2):
        if bits[2 * j] == 0 or bits[2 * j + 1] == 0:
            cut_a = j + 2
            break
    assert cut_a is not None
    v1, v2 = decompose_parabolic_cut(v, cut_a)
    u1, u2 = decompose_parabolic_cut(u, cut_a)
    return sorted(cfgz_factors(u1, v1) + cfgz_factors(u2, v2))


def verify_all():
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    ast_counts = check_ast_zero_float(os.path.abspath(__file__))
    assert ast_counts == (0, 0, 0, 0, 0), f"AST zero-float violated: {ast_counts}"

    # Verify explicit cleared-Fibonacci examples f~_2..f~_5
    assert fib_poly_q_tilde(2) == (1, -1, 1)
    assert fib_poly_q_tilde(3) == (1, 0, 1)
    assert fib_poly_q_tilde(4) == (1, -1, 1, -1, 1)
    assert fib_poly_q_tilde(5) == poly_mul((1, -1, 1), (1, 1, 1))
    assert fib_poly_q_tilde(5) == (1, 0, 1, 0, 1)

    # Verify Lemma lem:hblock on ALL reduced subwords of Omega_m for 3 <= m <= 7
    all_subword_counts = {}
    for m in range(3, 8):
        wm = omega_word(m)
        e = tuple(range(1, m + 1))
        states = [(e, ())]
        for idx, s in enumerate(wm):
            nxt = []
            for p, bits in states:
                nxt.append((p, bits + (0,)))
                if p[s] < p[s + 1]:
                    nxt.append((apply_s_right(p, s), bits + (1,)))
            states = nxt
        for p, bits in states:
            sw = tuple(wm[i] + 1 for i in range(len(wm)) if bits[i])
            hm_word = h_stat_from_word(m, sw)
            hm_block = m - sum(1 for j in range(m - 2) if bits[2 * j] or bits[2 * j + 1])
            assert hm_word == hm_block
            assert 2 <= hm_block <= m
        all_subword_counts[f"Omega_{m}"] = len(states)

    # 1. Verify Parabolic Cut Theorem exhaustively on S_3 * S_4 (n=6, a=3) and S_4 * S_3 (n=6, a=4)
    s3 = list(permutations([1, 2, 3]))
    s4 = list(permutations([1, 2, 3, 4]))
    s2 = list(permutations([1, 2]))
    s5 = list(permutations([1, 2, 3, 4, 5]))
    cut_checks = {}
    for label, g1, g2, a, n in [
        ("S3xS4_a3", s3, s4, 3, 6),
        ("S4xS3_a4", s4, s3, 4, 6),
        ("S2xS5_a2", s2, s5, 2, 6),
    ]:
        checked = 0
        for v1 in g1:
            e1 = embed(v1, n, 0)
            for v2 in g2:
                e2 = embed(v2, n, a - 1)
                v = compose(e1, e2)
                assert inv_count(v) == inv_count(v1) + inv_count(v2)
                if label == "S2xS5_a2" and inv_count(v2) > 4:
                    continue
                for u1 in g1:
                    if not bruhat_leq(u1, v1):
                        continue
                    r1 = r_tilde(u1, v1)
                    f1 = embed(u1, n, 0)
                    for u2 in g2:
                        if not bruhat_leq(u2, v2):
                            continue
                        u = compose(f1, embed(u2, n, a - 1))
                        assert decompose_parabolic_cut(u, a) == (u1, u2)
                        assert r_tilde(u, v) == poly_mul(r1, r_tilde(u2, v2))
                        checked += 1
        cut_checks[label] = checked

    # 2. Verify Theorem 2 ([e, v_n]), Theorem 3 ([e, v_n^*]), structural lemmas, and Theorem 4
    interval_vn_stats = []
    interval_vns_stats = []
    distinct_vn_nontriv_max = {}
    all_pair_rord_checked = 0

    for n in range(2, 8):
        elems_s = perms_from_word(n, omega_star_word(n))
        assert len(elems_s) == 2 * (3 ** (n - 2))
        pairs_s = 0
        max_k = 0
        max_h = 0
        max_sum_hm1 = 0
        distinct_polys = set()
        for v in elems_s:
            lv = inv_count(v)
            for u in elems_s:
                if not bruhat_leq(u, v):
                    continue
                pairs_s += 1
                hs = cfgz_factors(u, v)
                g = lv - inv_count(u)
                rt_pred = eval_fib_prod_rtilde(g, hs)
                rt_true = r_tilde(u, v)
                assert rt_pred == rt_true, f"R_tilde mismatch n={n} u={u} v={v}"
                # Also verify ordinary R-polynomial on n <= 6 (all pairs)
                if n <= 6:
                    ro_pred = eval_fib_prod_rord(g, hs)
                    ro_true = r_ord(u, v)
                    assert ro_pred == ro_true, f"R_ord mismatch n={n} u={u} v={v}"
                    all_pair_rord_checked += 1
                assert len(hs) <= (n - 1) // 2
                for hi in hs:
                    assert hi <= n - 1
                assert sum(hi for hi in hs) <= n - 1
                assert sum(hi - 1 for hi in hs) <= n - 2
                max_k = max(max_k, len(hs))
                if hs:
                    max_h = max(max_h, max(hs))
                    max_sum_hm1 = max(max_sum_hm1, sum(hi - 1 for hi in hs))
                distinct_polys.add(tuple(hs))
        interval_vns_stats.append(
            {
                "n": n,
                "size": len(elems_s),
                "pairs": pairs_s,
                "distinct_factor_multisets": len(distinct_polys),
                "max_k": max_k,
                "max_h": max_h,
                "max_sum_h_minus_1": max_sum_hm1,
            }
        )

    # 3. Verify structural lemmas (cascade, boundary 1, boundary 2, push_s1, phi) for n=3..8
    lemma_stats = []
    for n in range(3, 9):
        w = omega_word(n)
        elems = perms_from_word(n, w)
        vn = perm_v(n)
        vns = perm_v_star(n)
        case3_count = 0
        c4a_count = 0
        c4b_count = 0
        for p in elems:
            bits = canonical_right_bits(n, w, p)
            m = n - 2
            # Verify h_n = n - |A u B| matches CFGZ word statistic
            sw = tuple(w[idx] + 1 for idx in range(len(w)) if bits[idx])
            hn = n - sum(1 for j in range(m) if bits[2 * j] or bits[2 * j + 1])
            assert hn == h_stat_from_word(n, sw)
            # Verify CFGZ formula on [e, v_n]
            assert r_tilde(p, vn) == eval_fib_prod_rtilde(
                2 * n - 4 - inv_count(p), [hn - 2] if hn - 2 >= 2 else []
            )
            # Verify automorphism phi(p) = w_0 p^{-1} w_0 preserves v_n and R_tilde
            fp = w0_inv_w0(p)
            assert fp in elems
            assert r_tilde(fp, vn) == r_tilde(p, vn)
            # Verify boundary value 1 at position n-1 iff all b_k == 1
            all_b = all(bits[2 * j + 1] == 1 for j in range(m))
            assert all_b == (p[n - 2] == 1)
            if p[n - 2] == 1:
                assert hn == 2
            # Verify boundary value 2 at position n iff all a_k == 1
            all_a = all(bits[2 * j] == 1 for j in range(m))
            assert all_a == (p[n - 1] == 2)
            if p[n - 1] == 2:
                assert hn == 2
            # Verify Lemma lem:hshift: p s_{n-1} < p => h_n(p s_{n-1}) == h_n(p) + 1
            if p[n - 2] > p[n - 1]:
                assert h_vn(n, apply_s_right(p, n - 2)) == hn + 1
            # Verify tableau characterization of s_1 p <= v_n
            if p.index(1) < p.index(2):
                s1p = apply_s_left(p, 0)
                assert bruhat_leq(s1p, vn) == (p[n - 1] != 2)
                if p[n - 1] != 2:
                    case3_count += 1
                    j0 = next(j for j in range(m) if bits[2 * j] == 0 or bits[2 * j + 1] == 0)
                    assert (bits[2 * j0], bits[2 * j0 + 1]) == (0, 0)
                    nb = list(bits)
                    nb[2 * j0 + 1] = 1
                    nsw = tuple(w[idx] + 1 for idx in range(len(w)) if nb[idx])
                    # Confirm nb evaluates to s1p and lowers h_n by 1
                    cur = list(range(1, n + 1))
                    for s1idx in nsw:
                        cur[s1idx - 1], cur[s1idx] = cur[s1idx], cur[s1idx - 1]
                    assert tuple(cur) == s1p
                    assert h_stat_from_word(n, nsw) == hn - 1
                    assert hn >= 3
            # Verify right s_{n-1} characterization on [e, v_n]
            if p[n - 2] < p[n - 1]:
                ps = apply_s_right(p, n - 2)
                assert bruhat_leq(ps, vn) == (p[n - 2] != 1)
                if p[n - 2] == 1:
                    c4a_count += 1
                else:
                    c4b_count += 1
        # Verify Theorem 3 on [e, v_n^*] and a_k = 1 => b_k = 1 on omega_R(v; Omega_n^*) for n=3..8
        elems_s = perms_from_word(n, omega_star_word(n))
        ws = omega_star_word(n)
        for u in elems_s:
            bits_s = canonical_right_bits(n, ws, u)
            for j in range(n - 2):
                if bits_s[2 * j] == 1:
                    assert bits_s[2 * j + 1] == 1
            hs = cfgz_factors(u, vns)
            assert len(hs) <= 1
            assert r_tilde(u, vns) == eval_fib_prod_rtilde(2 * n - 3 - inv_count(u), hs)
        lemma_stats.append(
            {
                "n": n,
                "size_vn": len(elems),
                "size_vns": len(elems_s),
                "case3": case3_count,
                "c4a": c4a_count,
                "c4b": c4b_count,
            }
        )

    # 4. Also exhaustively verify CFGZ conjecture on ALL pairs e <= u <= v <= v_n for n=8 (149,021 pairs)
    vn8_elems = perms_from_word(8, omega_word(8))
    vn8_pairs = 0
    vn8_distinct = set()
    vn8_max_k = 0
    vn8_max_h = 0
    vn8_max_sum = 0
    for v in vn8_elems:
        lv = inv_count(v)
        for u in vn8_elems:
            if not bruhat_leq(u, v):
                continue
            vn8_pairs += 1
            hs = cfgz_factors(u, v)
            assert r_tilde(u, v) == eval_fib_prod_rtilde(lv - inv_count(u), hs)
            assert sum(hi for hi in hs) <= 7
            vn8_distinct.add(tuple(hs))
            vn8_max_k = max(vn8_max_k, len(hs))
            if hs:
                vn8_max_h = max(vn8_max_h, max(hs))
                vn8_max_sum = max(vn8_max_sum, sum(hi - 1 for hi in hs))
    vn8_summary = {
        "n": 8,
        "size": len(vn8_elems),
        "pairs": vn8_pairs,
        "distinct_factor_multisets": len(vn8_distinct),
        "max_k": vn8_max_k,
        "max_h": vn8_max_h,
        "max_sum_h_minus_1": vn8_max_sum,
    }

    # Record sample non-trivial factorizations for table parity
    examples = [
        ((1, 2, 3, 4), (3, 4, 1, 2)),
        ((1, 2, 3, 4), (3, 4, 2, 1)),
        ((1, 2, 3, 4, 5, 6), (3, 2, 5, 6, 1, 4)),
        ((1, 2, 3, 4, 5, 6), (3, 4, 1, 6, 5, 2)),
        ((1, 2, 3, 4, 5, 6, 7), (3, 2, 5, 6, 7, 1, 4)),
        ((1, 2, 3, 6, 4, 5, 7), (3, 2, 5, 6, 7, 1, 4)),
        ((1, 2, 3, 4, 5, 6, 7, 8), (1, 4, 3, 6, 5, 8, 7, 2)),
        ((1, 2, 3, 4, 5, 6, 7, 8), (1, 4, 3, 6, 7, 8, 5, 2)),
        ((1, 2, 3, 4, 5, 6, 7, 8), (3, 4, 5, 6, 7, 8, 1, 2)),
        ((1, 2, 3, 4, 5, 6, 7, 8), (3, 4, 5, 6, 7, 8, 2, 1)),
    ]
    example_rows = []
    for u, v in examples:
        hs = cfgz_factors(u, v)
        g = inv_count(v) - inv_count(u)
        rt = r_tilde(u, v)
        assert rt == eval_fib_prod_rtilde(g, hs)
        example_rows.append(
            {
                "n": len(v),
                "u": "".join(str(x) for x in u),
                "v": "".join(str(x) for x in v),
                "g": g,
                "factors": hs,
                "r_tilde_coeffs": list(rt),
            }
        )

    # 5. Double-check AST zero-float on all scripts in scripts/ and tests/
    ast_audit = {}
    for sub in ("scripts", "tests"):
        d = os.path.join(repo_root, sub)
        if not os.path.isdir(d):
            continue
        for fn in sorted(os.listdir(d)):
            if fn.endswith(".py") and fn != "hp_check.py":
                c = check_ast_zero_float(os.path.join(d, fn))
                ast_audit[f"{sub}/{fn}"] = list(c)
                assert c == (0, 0, 0, 0, 0), f"AST zero-float violated in {sub}/{fn}: {c}"

    out = {
        "ast_audit_self": list(ast_counts),
        "ast_audit": ast_audit,
        "all_reduced_subwords_checked": all_subword_counts,
        "parabolic_cut_checks": cut_checks,
        "interval_vns_stats": interval_vns_stats,
        "interval_vn_n8": vn8_summary,
        "r_ord_pairs_checked_n_le_6": all_pair_rord_checked,
        "lemma_stats": lemma_stats,
        "examples": example_rows,
        "status": "PASS",
    }
    res_path = os.path.join(repo_root, "results", "verification.json")
    os.makedirs(os.path.dirname(res_path), exist_ok=True)
    with open(res_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2)
        f.write("\n")

    print(f"AST_SELF={ast_counts} STATUS=PASS")
    print(f"PARABOLIC_CUT={cut_checks}")
    print(f"R_ORD_PAIRS_n<=6={all_pair_rord_checked}")
    for row in interval_vns_stats:
        print(f"  [e, v_{row['n']}^*]: size={row['size']} pairs={row['pairs']} distinct={row['distinct_factor_multisets']} max_k={row['max_k']} max_h={row['max_h']} max_sum={row['max_sum_h_minus_1']}")
    print(f"  [e, v_8]: size={vn8_elems.__len__()} pairs={vn8_pairs} distinct={len(vn8_distinct)}")


if __name__ == "__main__":
    verify_all()
