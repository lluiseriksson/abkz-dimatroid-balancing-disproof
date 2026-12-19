#!/usr/bin/env python3
"""50-digit mpmath cross-check of fractional invariants and summary parity."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import mpmath as mp

mp.mp.dps = 50


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    summary = json.loads((root / "verification_summary.json").read_text(encoding="utf-8"))

    # Cross-check zeta(P), zeta(Q), zeta(QH), beta*(D), and density ratios at 50 digits
    zP = mp.mpf(Fraction(summary["zeta_P"]).numerator) / mp.mpf(Fraction(summary["zeta_P"]).denominator)
    zQ = mp.mpf(Fraction(summary["zeta_Q"]).numerator) / mp.mpf(Fraction(summary["zeta_Q"]).denominator)
    zQH = mp.mpf(Fraction(summary["zeta_QH"]).numerator) / mp.mpf(Fraction(summary["zeta_QH"]).denominator)
    bstar = mp.mpf(Fraction(summary["beta_star_D"]).numerator) / mp.mpf(Fraction(summary["beta_star_D"]).denominator)

    assert mp.fabs(zP - 2) < mp.mpf("1e-48")
    assert mp.fabs(zQ - 2) < mp.mpf("1e-48")
    assert mp.fabs(zQH - 2) < mp.mpf("1e-48")
    assert mp.fabs(bstar - max(zP, zQ)) < mp.mpf("1e-48")

    # Verify fractional cover weights on all 8 elements: 4 sets each of weight 1/2
    w = mp.mpf(1) / mp.mpf(2)
    masks = [31, 224, 55, 200]
    assert mp.fabs(sum(w for _ in masks) - 2) < mp.mpf("1e-48")
    for i in range(8):
        load = sum(w for m in masks if (m >> i) & 1)
        assert load >= 1 - mp.mpf("1e-48")

    # Verify ABKZ Theorem 2.7 fairness parameter delta_{zeta, n} = 1/zeta - 1/n = 1/2 - 1/8 = 3/8
    delta = mp.mpf(1) / zP - mp.mpf(1) / mp.mpf(8)
    assert mp.fabs(delta - mp.mpf(3) / mp.mpf(8)) < mp.mpf("1e-48")

    # Check exact cover imbalance ratio 2 / 8 = 1/4
    ratio = mp.mpf(summary["min_imbalance_D"]) / mp.mpf(summary["ground_set_size"])
    assert mp.fabs(ratio - mp.mpf(1) / mp.mpf(4)) < mp.mpf("1e-48")

    print(f"HP_CHECK (dps={mp.mp.dps}): PASS")
    print(f"  zeta_P={mp.nstr(zP, 20)}, zeta_Q={mp.nstr(zQ, 20)}, beta*_D={mp.nstr(bstar, 20)}")
    print(f"  delta_(2,8)={mp.nstr(delta, 20)}, imb/n={mp.nstr(ratio, 20)}")


if __name__ == "__main__":
    main()
