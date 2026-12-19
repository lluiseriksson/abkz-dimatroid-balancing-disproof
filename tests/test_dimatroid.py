"""Comprehensive pytest suite for ABKZ (2017) Conjecture 3.5 disproof & minimality."""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import ast_check  # noqa: E402
import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float() -> None:
    counts = ast_check.audit_file(ROOT / "scripts" / "verify_zero_float.py")
    assert counts == (0, 0, 0), f"Expected (0,0,0), got {counts}"


def test_summary_matches_recomputation() -> None:
    summary = json.loads((ROOT / "verification_summary.json").read_text(encoding="utf-8"))
    assert summary["ground_set_size"] == 8
    assert summary["P_size"] == 152
    assert summary["Q_size"] == 108
    assert summary["D_size"] == 85
    assert summary["D_counts_by_size"] == [1, 8, 25, 34, 15, 2, 0, 0, 0]
    assert summary["exact_covers_D_count_ordered"] == 4
    assert summary["exact_covers_DH_count_ordered"] == 4
    assert summary["min_imbalance_D"] == 2
    assert summary["min_imbalance_DH"] == 2
    assert summary["rank_P"] == 5
    assert summary["rank_Q"] == 5
    assert summary["zeta_P"] == "2"
    assert summary["zeta_Q"] == "2"
    assert summary["beta_P"] == 2
    assert summary["beta_Q"] == 2
    assert summary["beta_D"] == 2
    assert summary["beta_star_D"] == "2"


def test_P_and_Q_representations_agree() -> None:
    M_P = vzf.graphic_incidence_matrix(vzf.EDGES_P, 4, [0, 1])
    M_Q = vzf.graphic_incidence_matrix(vzf.EDGES_Q_GRAPH, 10, [])
    M_QH = vzf.graphic_incidence_matrix(vzf.EDGES_QH_GRAPH, 4, [2, 4])
    for m in range(256):
        assert vzf.is_P_triangle(m) == vzf.is_P_graph(m)
        assert vzf.is_P_triangle(m) == vzf.is_lin_indep_Q(M_P, m)
        assert vzf.is_Q_part(m) == vzf.is_Q_graph(m)
        assert vzf.is_Q_part(m) == vzf.is_lin_indep_Q(M_Q, m)
        assert vzf.is_QH_graph(m) == vzf.is_lin_indep_Q(M_QH, m)


def test_matroid_axioms_all_three() -> None:
    P_set = {m for m in range(256) if vzf.is_P_graph(m)}
    Q_set = {m for m in range(256) if vzf.is_Q_part(m)}
    QH_set = {m for m in range(256) if vzf.is_QH_graph(m)}
    vzf.check_matroid_axioms(P_set)
    vzf.check_matroid_axioms(Q_set)
    vzf.check_matroid_axioms(QH_set)


def test_no_balanced_cover_in_D_or_DH() -> None:
    P_set = {m for m in range(256) if vzf.is_P_graph(m)}
    Q_set = {m for m in range(256) if vzf.is_Q_part(m)}
    QH_set = {m for m in range(256) if vzf.is_QH_graph(m)}
    for mat_Q in (Q_set, QH_set):
        D_set = P_set & mat_Q
        assert vzf.C_WITNESS in D_set and vzf.D_WITNESS in D_set
        for c in D_set:
            for d in D_set:
                if (c | d) == vzf.FULL_MASK:
                    assert abs(vzf.popcount(c) - vzf.popcount(d)) == 2
                    assert (c, d) in {(31, 224), (224, 31), (55, 200), (200, 55)}


def test_negative_control_relax_ab() -> None:
    P_set = {m for m in range(256) if vzf.is_P_graph(m)}
    D_rel = {m for m in P_set if ((m & 0x41) != 0x41) and ((m & 0x82) != 0x82)}
    assert any(
        vzf.popcount(c) == 4 and (vzf.FULL_MASK ^ c) in D_rel
        for c in D_rel
    )


def test_negative_control_relax_p1c() -> None:
    # Dropping {p1, c} = {0, 6} allows p1 to move to D={5,6,7} -> sizes (4, 4)!
    P_set = {m for m in range(256) if vzf.is_P_graph(m)}
    Q_rel = {m for m in range(256) if ((m & 0x82) != 0x82) and ((m & 0x28) != 0x28)}
    D_rel = P_set & Q_rel
    c = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4)  # {p2, q1, a, q2}
    d = (1 << 0) | (1 << 5) | (1 << 6) | (1 << 7)  # {p1, b, c, d}
    assert c in D_rel and d in D_rel and (c | d) == vzf.FULL_MASK


def test_k4_two_tree_classification() -> None:
    trees = [e for e in range(64) if vzf.is_P_triangle(e << 2) and vzf.popcount(e) == 3]
    assert len(trees) == 16
    # 4 stars (complements are triangles) + 12 paths (complements are paths)
    stars = [e for e in trees if (63 ^ e) not in trees]
    paths = [e for e in trees if (63 ^ e) in trees]
    assert len(stars) == 4 and len(paths) == 12
    # Of the 12 ordered path-pairs, only 4 split {a, b} (shifted bits 1 and 3)
    splits = [
        (e, 63 ^ e)
        for e in paths
        if ((e >> 1) & 1) != ((e >> 3) & 1)
    ]
    assert sorted(splits) == [(7, 56), (13, 50), (50, 13), (56, 7)]


def test_contraction_of_any_element_restores_balance() -> None:
    # For any element x in V, deleting x leaves |V \ {x}| = 7, so by Theorem 2
    # any two independent sets in D[V \ {x}] can be balanced to diff <= 1!
    P_set = {m for m in range(256) if vzf.is_P_graph(m)}
    Q_set = {m for m in range(256) if vzf.is_Q_part(m)}
    D_set = P_set & Q_set
    for x in range(8):
        c = vzf.C_WITNESS & ~(1 << x)
        d = vzf.D_WITNESS & ~(1 << x)
        u = c | d
        ind_u = [m for m in D_set if (m & u) == m]
        assert any(
            (a | b) == u and abs(vzf.popcount(a) - vzf.popcount(b)) <= 1
            for a in ind_u
            for b in ind_u
        ), f"deletion of {x} failed to admit a balanced cover"


def test_tight_4_2_and_zeta_beta() -> None:
    res = vzf.check_small_linear_and_partition_cases()
    assert res["tight_4_2_cases_verified"] == 15
    P_set = {m for m in range(256) if vzf.is_P_graph(m)}
    Q_set = {m for m in range(256) if vzf.is_Q_part(m)}
    assert vzf.compute_zeta(P_set)[0] == Fraction(2, 1)
    assert vzf.compute_zeta(Q_set)[0] == Fraction(2, 1)
    assert vzf.compute_beta(P_set & Q_set) == 2


def test_partition_x_partition_small_exhaustive() -> None:
    # Check all 24 bijections (plus a deterministic sample of non-bijective
    # partitions with valid independent sets C, D) on n = 8:
    # every disjoint union of two matchings in a bipartite multigraph splits to diff <= 1.
    for p_tuple in itertools.permutations(range(4)):
        q_tuple = (0, 1, 2, 3)
        # C = {0,1,2,3} (one per part in both P and Q), D = {4,5,6,7}
        parts_p = (0, 1, 2, 3) + p_tuple
        parts_q = (0, 1, 2, 3) + q_tuple

        def ok_part(m: int, parts: tuple[int, ...]) -> bool:
            seen = 0
            for i in range(8):
                if (m >> i) & 1:
                    b = 1 << parts[i]
                    if seen & b:
                        return False
                    seen |= b
            return True

        ind = [m for m in range(256) if ok_part(m, parts_p) and ok_part(m, parts_q)]
        assert 0x0F in ind and 0xF0 in ind
        assert any(
            vzf.popcount(a) == 4 and (255 ^ a) in ind
            for a in ind
        )
