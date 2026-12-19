# Complete Resolution of the Chen-Fan-Guo-Zhong Conjecture

Author: Lluis Eriksson

Unconditional analytical proof, exact zero-float verification, 50-digit numerical
cross-check, and pure-`Init` Lean 4.36.0 formalization resolving the 2013 conjecture of
Chen, Fan, Guo, and Zhong (arXiv:1312.2170) on Kazhdan-Lusztig $\widetilde{R}$-polynomials
below $\Omega_n = s_2 s_1 s_3 s_2 \cdots s_{n-1} s_{n-2}$ ($v_n = 34\cdots n\,12$),
extended to the strictly larger Bruhat interval $[e, v_n^*]$ with
$v_n^* = v_n s_{n-1} = 34\cdots n\,21$.

## Structure

- `paper/main.tex` and `paper/main.pdf`: self-contained manuscript.
- `scripts/verify_zero_float.py`: exact arbitrary-precision integer checks (AST `(0,0,0)` zero-float).
- `scripts/hp_check.py`: 50-digit `mpmath` numerical cross-check of the Chebyshev root formula (does not establish exactness).
- `scripts/check_tex_parity.py`: checks real table cells in `paper/main.tex` against `results/`.
- `tests/test_cfgz.py`: unit tests run with `pytest -W error`.
- `lean/`: pure-`Init` Lean 4.36.0 formalization (`-DwarningAsError=true`, `leanchecker --fresh CFGZ`, all 42 audited declarations strictly within `{propext, Classical.choice, Quot.sound}`).
- `SHA256SUMS`: LF-normalized SHA-256 checksums.

## Reproduction

```bash
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -W error -v
python scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh CFGZ
```
