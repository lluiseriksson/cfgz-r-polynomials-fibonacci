"""Check exact parity between paper/main.tex tables and verification artifacts."""

import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_tex():
    with open(os.path.join(ROOT, "paper", "main.tex"), "r", encoding="utf-8") as f:
        return f.read()


def extract_table_body(tex, label):
    idx = tex.find(r"\label{" + label + "}")
    assert idx != -1, f"Missing label {label}"
    start = tex.find(r"\midrule", idx)
    end = tex.find(r"\bottomrule", start)
    assert start != -1 and end != -1, f"Malformed table {label}"
    return tex[start + len(r"\midrule"):end]


def clean_cell(s, drop_commas=True):
    s = s.strip()
    s = s.replace("$", "").replace("{", "").replace("}", "")
    s = s.replace(r"\_", "_").replace(r"\texttt", "").replace("\\", "")
    if drop_commas:
        s = s.replace(",", "")
    return s.strip()


def main():
    tex = load_tex()
    with open(os.path.join(ROOT, "results", "verification.json"), "r", encoding="utf-8") as f:
        ver = json.load(f)
    with open(os.path.join(ROOT, "results", "hp_check.json"), "r", encoding="utf-8") as f:
        hp = json.load(f)
    with open(os.path.join(ROOT, "results", "axiom_audit.log"), "r", encoding="utf-8") as f:
        audit_text = f.read()

    # Check author & dash hygiene
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex and "Llu\\'{i}s" not in tex
    for bad in ("—", "–"):
        assert bad not in tex, f"Forbidden dash {repr(bad)} in main.tex"

    # 1. Parse Table 1 (tab:enum)
    body1 = extract_table_body(tex, "tab:enum")
    rows1 = []
    for line in body1.splitlines():
        if "&" not in line:
            continue
        cells = [clean_cell(c, drop_commas=False) for c in line.split(r"\\")[0].split("&")]
        rows1.append(cells)
    expected_vns = ver["interval_vns_stats"]
    assert len(rows1) == len(expected_vns) + 1, f"Row count mismatch: {len(rows1)}"
    for row, exp in zip(rows1[: len(expected_vns)], expected_vns):
        assert int(row[1]) == exp["size"], (row, exp)
        assert int(row[2]) == exp["pairs"], (row, exp)
        assert int(row[3]) == exp["distinct_factor_multisets"], (row, exp)
        assert int(row[4]) == exp["max_k"], (row, exp)
        assert int(row[5]) == exp["max_h"], (row, exp)
        assert int(row[6]) == exp["max_sum_h_minus_1"], (row, exp)
    vn8 = ver["interval_vn_n8"]
    r8 = rows1[-1]
    assert int(r8[1]) == vn8["size"]
    assert int(r8[2]) == vn8["pairs"]
    assert int(r8[3]) == vn8["distinct_factor_multisets"]
    assert int(r8[4]) == vn8["max_k"]
    assert int(r8[5]) == vn8["max_h"]
    assert int(r8[6]) == vn8["max_sum_h_minus_1"]

    # 2. Parse Table 2 (tab:examples)
    body2 = extract_table_body(tex, "tab:examples")
    rows2 = []
    for line in body2.splitlines():
        if "&" not in line:
            continue
        cells = [clean_cell(c, drop_commas=False) for c in line.split(r"\\")[0].split("&")]
        rows2.append(cells)
    assert len(rows2) == len(ver["examples"]), f"Example count mismatch: {len(rows2)}"
    for row, exp in zip(rows2, ver["examples"]):
        assert int(row[0]) == exp["n"], (row, exp)
        assert row[1] == exp["u"], (row, exp)
        assert row[2] == exp["v"], (row, exp)
        assert int(row[3]) == exp["g"], (row, exp)
        parsed_facs = [int(x.strip()) for x in row[4].split(",") if x.strip()]
        assert parsed_facs == exp["factors"], (row, exp)

    # 3. Parse Table 3 (tab:lean) and match verbatim against axiom_audit.log
    audited = re.findall(r"^'(CFGZ\.[A-Za-z0-9_]+)' (.+)$", audit_text, re.M)
    assert len(audited) == 42, f"Expected 42 audited decls, got {len(audited)}"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audited_names = set()
    zero_ax = 0
    for name, desc in audited:
        audited_names.add(name)
        assert "sorryAx" not in desc and "ofReduceBool" not in desc and "trustCompiler" not in desc
        if "does not depend on any axioms" in desc:
            zero_ax += 1
        else:
            m = re.search(r"\[([^\]]+)\]", desc)
            assert m, desc
            axs = {a.strip() for a in m.group(1).split(",")}
            assert axs.issubset(allowed), f"Disallowed axiom in {name}: {axs}"

    body3 = extract_table_body(tex, "tab:lean")
    tex_decls = set(re.findall(r"CFGZ\.[A-Za-z0-9_]+", body3.replace(r"\_", "_")))
    assert tex_decls == audited_names, (
        f"Lean decl mismatch: only_tex={tex_decls - audited_names}, only_log={audited_names - tex_decls}"
    )

    # 4. Check hp_check numbers appear in main.tex
    e1 = hp["chebyshev_max_norm_abs_err"].replace("e-51", r" \times 10^{-51}")
    e2 = hp["examples_max_norm_abs_err"].replace("e-51", r" \times 10^{-51}")
    ez = hp["exact_zero_max_abs_err"].replace("e-51", r" \times 10^{-51}").replace("e-50", r" \times 10^{-50}")
    assert e1 in tex, f"Missing {e1} in main.tex"
    assert e2 in tex, f"Missing {e2} in main.tex"
    assert ez in tex, f"Missing {ez} in main.tex"

    print(
        f"TEX_PARITY_OK: tab_enum={len(rows1)} tab_examples={len(rows2)} "
        f"tab_lean={len(tex_decls)} zero_ax={zero_ax}"
    )


if __name__ == "__main__":
    main()
