#!/usr/bin/env python3
"""Verify exact numeric and formatting parity between verification_summary.json and paper/main.tex."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUMMARY_PATH = ROOT / "verification_summary.json"
TEX_PATH = ROOT / "paper" / "main.tex"


def check_forbidden_dashes(text: str, source: str) -> None:
    bad = []
    for lineno, line in enumerate(text.splitlines(), 1):
        if "\u2014" in line:
            bad.append(f"{source}:{lineno}: em-dash (U+2014)")
        if "\u2013" in line:
            bad.append(f"{source}:{lineno}: en-dash (U+2013)")
        stripped = line.split("%", 1)[0]
        # Allow legitimate CLI flags --wfail and --fresh only.
        cleaned = stripped.replace("--wfail", "").replace("--fresh", "")
        if "--" in cleaned:
            bad.append(f"{source}:{lineno}: double hyphen '--' in '{stripped.strip()[:60]}'")
    if bad:
        raise AssertionError("Forbidden dashes found:\n" + "\n".join(bad))


def check_forbidden_leaks(text: str, source: str) -> None:
    leaks = ["/srv/", "/home/", "family-kb", "lenovo-ym", "CLAIM", "ovh-compute"]
    found = [tok for tok in leaks if tok in text]
    if found:
        raise AssertionError(f"Internal metadata leaks in {source}: {found}")


def check_no_tilde_author(text: str) -> None:
    if "Lluís" in text or r"Llu\'is" in text or r"Llu{\'i}s" in text:
        raise AssertionError("Author name must be ASCII 'Lluis Eriksson' without tilde/accent.")
    if "Lluis Eriksson" not in text:
        raise AssertionError("Missing author 'Lluis Eriksson' in paper/main.tex.")


def check_counts_table(tex: str, label: str, expected_counts: list[int]) -> None:
    # Find row matching label in the cardinality table: e.g.
    # $\mathcal{D} = \mathcal{P} \cap \mathcal{Q}$ & 1 & 8 & 25 & 34 & 15 & 2 & 0 & 0 & 0 & 85 \\
    pat = re.compile(re.escape(label) + r"\s*&([^\n\\]+)\\\\")
    m = pat.search(tex)
    assert m is not None, f"Could not find table row starting with {label!r}"
    cells = [int(c.strip()) for c in m.group(1).split("&")]
    expected_row = expected_counts + [sum(expected_counts)]
    assert cells == expected_row, f"Table row {label!r} mismatch: got {cells}, expected {expected_row}"


def main() -> None:
    summary = json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
    tex = TEX_PATH.read_text(encoding="utf-8")

    check_forbidden_dashes(tex, "paper/main.tex")
    check_forbidden_leaks(tex, "paper/main.tex")
    check_no_tilde_author(tex)

    # Parse actual cardinality distribution table cells
    check_counts_table(tex, r"$\mathcal{D} = \mathcal{P} \cap \mathcal{Q}$", summary["D_counts_by_size"])
    check_counts_table(tex, r"$\mathcal{D}_H = \mathcal{P} \cap \mathcal{Q}_H$", summary["DH_counts_by_size"])

    # Parse key scalar facts from paper/main.tex
    required_substrings = [
        f"|\\mathcal{{P}}| = {summary['P_size']}",
        f"|\\mathcal{{Q}}| = {summary['Q_size']}",
        f"|\\mathcal{{D}}| = {summary['D_size']}",
        f"|\\mathcal{{Q}}_H| = {summary['QH_size']}",
        f"|\\mathcal{{D}}_H| = {summary['DH_size']}",
        "7{,}225",
        "(31, 224)",
        "(224, 31)",
        "(55, 200)",
        "(200, 55)",
        f"r_{{\\mathcal{{P}}}}(V) = r_{{\\mathcal{{Q}}}}(V) = {summary['rank_P']}",
        str(summary["axioms_P"]["hereditary_checks"]),
        str(summary["axioms_P"]["augment_checks"]),
        str(summary["axioms_Q"]["hereditary_checks"]),
        str(summary["axioms_Q"]["augment_checks"]),
        str(summary["k4_spanning_trees"]),
        str(summary["k4_ordered_2tree_partitions"]),
        str(summary["k4_ab_splitting_ordered_pairs"]),
        str(summary["tight_4_2_cases_verified"]),
        str(summary["fair_rep_2partitions_checked"]),
    ]
    missing = [s for s in required_substrings if s not in tex]
    if missing:
        raise AssertionError("Missing exact summary strings in paper/main.tex:\n" + "\n".join(missing))

    print("CHECK_TEX_PARITY: PASS")
    print(f"  D counts verified:  {summary['D_counts_by_size']} (sum {summary['D_size']})")
    print(f"  DH counts verified: {summary['DH_counts_by_size']} (sum {summary['DH_size']})")
    print(f"  Scalar checks passed: {len(required_substrings)}")
    print("  Dash check, leak check, author ASCII check: PASS")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print(f"CHECK_TEX_PARITY: FAIL\n{exc}", file=sys.stderr)
        sys.exit(1)
