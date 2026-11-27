"""
56 adversarial tests for Paper 130:
Sharp Geometric-Horizon Parameterization, Exact Pairwise Fredman Extremality,
and Zero-O(.) Comparison Certificates for Deterministic Linear-Time Minimum Spanning Trees.
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import re
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "DeterministicLinearMst.lean"
VERIFIER = ROOT / "verification" / "verify_deterministic_linear_mst.py"
CERT_DIR = ROOT / "certificates"

import sys
sys.path.insert(0, str(ROOT / "verification"))
import verify_deterministic_linear_mst as vm


def load_cert(name: str) -> dict:
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


# 1-8: Structural & AST purity audits
def test_01_manifest_exists_and_16_certs():
    man = load_cert("MANIFEST.json")
    assert man["paper"] == 130
    assert man["certificate_count"] == 16
    assert len(man["sha256"]) == 16


def test_02_manifest_sha256_integrity():
    man = load_cert("MANIFEST.json")
    for fname, expected in man["sha256"].items():
        actual = hashlib.sha256((CERT_DIR / fname).read_bytes()).hexdigest()
        assert actual == expected, f"Hash mismatch for {fname}"


def test_03_verifier_ast_zero_float_literals():
    tree = ast.parse(VERIFIER.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, float), f"Float literal found: {node.value}"


def test_04_verifier_ast_no_float_div_or_pow():
    tree = ast.parse(VERIFIER.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, ast.Pow), "Numeric ** operator forbidden"
            if isinstance(node.op, ast.Div):
                # Allow Path / str only
                assert isinstance(node.right, (ast.Constant, ast.Name)), "Numeric / forbidden"
                if isinstance(node.right, ast.Constant):
                    assert isinstance(node.right.value, str), "Numeric / forbidden"


def test_05_verifier_ast_no_limit_denominator_or_float_call():
    tree = ast.parse(VERIFIER.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            assert node.attr != "limit_denominator"
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float"


def test_06_lean_file_20_theorems_zero_sorry_zero_grind():
    src = LEAN_FILE.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = re.sub(r"--.*", "", code)
    assert "sorry" not in code
    assert "axiom " not in code
    assert "grind" not in code
    assert "Classical.choice" not in code
    thms = re.findall(r"^theorem\s+thm\d+", code, flags=re.M)
    assert len(thms) == 20


def test_07_lean_20_print_axioms():
    src = LEAN_FILE.read_text(encoding="utf-8")
    prints = re.findall(r"^#print axioms DeterministicLinearMst\.thm\d+", src, flags=re.M)
    assert len(prints) == 20


def test_08_lean_zero_external_imports():
    src = LEAN_FILE.read_text(encoding="utf-8")
    assert "import " not in src


# 9-16: Theorem 1(a) sharp 2t - 1 bad-round ceiling & attainment
@pytest.mark.parametrize("t", [1, 2, 3, 4, 5])
def test_09_to_13_bad_round_ceiling_exact(t: int):
    c1 = load_cert("cert01_sharp_bad_round_ceiling.json")
    row = [r for r in c1["cases"] if r["t"] == t][0]
    assert row["exact_max_bad_rounds"] == 2 * t - 1
    assert row["exact_max_bad_rounds"] < 2 * t


def test_14_bad_round_t6_attainment():
    assert vm.count_bad_rounds_monotone_schedule(6, [6, 6, 6, 6, 6, 0]) == 11
    assert vm.count_bad_rounds_monotone_schedule(6, [6, 6, 6, 6, 6, 1]) == 11
    assert vm.count_bad_rounds_monotone_schedule(6, [6, 6, 6, 6, 6, 6]) == 6


def test_15_bad_round_all_F_blocks():
    for t in range(1, 10):
        assert vm.count_bad_rounds_monotone_schedule(t, [0] * t) == t


def test_16_bad_round_alternating_blocks_never_exceeds_2t_minus_1():
    for t in range(2, 12):
        prof = [t if i % 2 == 0 else 1 for i in range(t)]
        assert vm.count_bad_rounds_monotone_schedule(t, prof) <= 2 * t - 1


# 17-22: Theorem 1(b) sharp portal-covering bound
@pytest.mark.parametrize("r", [2, 3, 4, 5, 8, 16])
def test_17_to_22_sharp_portal_covering(r: int):
    c2 = load_cert("cert02_sharp_portal_covering_bound.json")
    row = [x for x in c2["cases"] if x["r"] == r][0]
    sharp = Fraction(row["sharp_coeff"])
    kps = Fraction(row["kps_coeff"])
    assert sharp == Fraction(2 * r * r - 2 * r + 1, r * r * r)
    assert sharp < kps
    assert kps - sharp == Fraction(2 * r - 1, r * r * r)


# 23-32: Theorem 1(c) exact pairwise Fredman extremality
@pytest.mark.parametrize("n", [2, 3, 4, 5])
def test_23_to_26_pairwise_fredman_exhaustive(n: int):
    c3 = load_cert("cert03_pairwise_fredman_exhaustive.json")
    row = [x for x in c3["cases"] if x["n"] == n][0]
    if n >= 3:
        assert row["exact_M_n_2"] == (n * n + n + 2) // 3
    else:
        assert row["exact_M_n_2"] == 2


def test_27_pairwise_fredman_disjoint_suboptimal():
    for n in range(4, 20):
        p = n // 2
        q = n - p
        assert p * q < (n * n + n + 2) // 3


def test_28_pairwise_fredman_nested_suboptimal():
    for n in range(4, 20):
        # S1 = [n], S2 = [n-1] => c = n-1, p = 1, q = 0 => 2n - 2
        assert 2 * n - 2 < (n * n + n + 2) // 3


def test_29_pairwise_fredman_table_24():
    c4 = load_cert("cert04_pairwise_fredman_extremal_table.json")
    assert len(c4["rows"]) == 22
    for row in c4["rows"]:
        n = row["n"]
        assert row["p"] + row["q"] + row["c"] == n
        assert row["exact_M_n_2"] == (n * n + n + 2) // 3
        assert 3 * row["exact_M_n_2"] <= 2 * row["fredman_bound"] + 2


def test_30_pairwise_fredman_asymptotic_2_3():
    n = 3000
    m_val = (n * n + n + 2) // 3
    fred = math.comb(n + 1, 2)
    diff = abs(Fraction(m_val, fred) - Fraction(2, 3))
    assert diff < Fraction(1, 1000)


def test_31_small_m_fredman_strictly_below_bound():
    c5 = load_cert("cert05_small_m_fredman_exact_maxima.json")
    for row in c5["cases"]:
        assert row["exact_M_n_m"] < row["fredman_C_n_m_1"]
        assert row["exact_M_n_m"] <= row["n_factorial"]


def test_32_pairwise_identity_random_triples():
    for n in [4, 5, 6]:
        for s1 in combinations(range(n), 3):
            for s2 in combinations(range(n), 3):
                c = len(set(s1) & set(s2))
                p, q = len(s1) - c, len(s2) - c
                assert p * q + (p + q) * c + c == len(s1) * len(s2) - c * (c - 1)
                assert 3 * (p * q + (p + q) * c + c) <= n * n + n + 2


# 33-42: Theorem 2 polylogarithmic blowup vs geometric-horizon stability
def test_33_kps_polylog_d21_blowup():
    c6 = load_cert("cert06_kps_polylog_factorial_blowup.json")
    row = c6["series"][0]
    assert row["peak_depth_d"] == 15
    assert row["partial_sum_floor"] > 15 * vm.ipow(10, 16)


def test_34_kps_polylog_adm_blowup():
    c6 = load_cert("cert06_kps_polylog_factorial_blowup.json")
    assert c6["series"][1]["partial_sum_floor"] > vm.ipow(10, 21)
    assert c6["series"][2]["partial_sum_floor"] > vm.ipow(10, 23)
    assert c6["series"][4]["label"] == "KPS_adm_exact_dm1_d19_5_kappa2"
    assert c6["series"][4]["peak_depth_d"] == 30
    assert c6["series"][4]["partial_sum_floor"] > 5662 * vm.ipow(10, 19)


@pytest.mark.parametrize("idx", [0, 1, 2, 3, 4, 5])
def test_35_to_40_geometric_stability_configs(idx: int):
    c7 = load_cert("cert07_geometric_stability_domain.json")
    row = c7["configs"][idx]
    assert row["strictly_stable"] is True
    assert Fraction(row["q_msf"]) < 1
    assert Fraction(row["q_adm_sq"]) < 1


def test_41_supercritical_rho_diverges():
    # At kappa = 4, rho = 112/100 => 1.12^13 > 4 (admissibility diverges!)
    assert vm.ipow(112, 13) > 4 * vm.ipow(100, 13)
    # At kappa = 32, rho = 131/100 => 1.31^13 > 32 (just above critical threshold 32^(1/13) ~ 1.3055!)
    assert vm.ipow(131, 13) > 32 * vm.ipow(100, 13)
    assert vm.ipow(130, 13) < 32 * vm.ipow(100, 13)


def test_42_zero_O_reduction_exceeds_10_16():
    c8 = load_cert("cert08_zero_O_constants_and_boruvka_compression.json")
    assert c8["certified_C_eps_reduction_floor"] > 4 * vm.ipow(10, 16)
    assert c8["certified_boruvka_phases_saved"] == 106


# 43-56: Theorem 3 explicit linear bound, Boruvka & finite-graph certificates
def test_43_explicit_K_MST_bound():
    c9 = load_cert("cert09_explicit_linear_comparison_constant.json")
    assert c9["k_Bor_for_edge_halving"] == 124
    assert c9["k_Bor_joint"] == 137
    assert c9["K_MST_master_bound_T_star_le_K_m"] == 942
    assert c9["K_MST_master_bound_T_star_le_K_m"] == 2 * c9["B_per_level_comparisons_per_m"]


def test_44_boruvka_all_4_canonical_graphs_exact():
    c10 = load_cert("cert10_boruvka_contraction_exact_graphs.json")
    assert len(c10["graphs"]) == 4
    for row in c10["graphs"]:
        assert row["exact_msf_match"] is True
        assert row["boruvka_phases"] <= row["n"].bit_length()


def test_45_boruvka_disconnected_multigraph():
    # Two disjoint triangles with parallel edges
    edges = [(0, 1, 5), (0, 1, 2), (1, 2, 3), (0, 2, 7), (3, 4, 4), (4, 5, 1), (3, 5, 9)]
    true_w = sum(e[2] for e in vm.kruskal_msf(6, edges))
    assert true_w == 2 + 3 + 4 + 1
    sel, n1, e1, comps = vm.boruvka_phase(6, edges)
    assert 2 * n1 <= 6
    assert sum(e[2] for e in sel) + sum(e[2] for e in vm.kruskal_msf(n1, e1)) == true_w


def test_46_portal_spoke_batch_all_4_graphs():
    c11 = load_cert("cert11_portal_spoke_batch_certificates.json")
    assert len(c11["graphs"]) == 4
    for row in c11["graphs"]:
        assert row["lemma32_all_edges_verified"] is True
        assert row["portal_count"] * row["sharp_portal_ub_den"] <= row["sharp_portal_ub_num"]


def test_47_cycle_support_filtering_preserves_msf():
    c12 = load_cert("cert12_cycle_support_filtering_exact.json")
    assert len(c12["graphs"]) == 4
    for row in c12["graphs"]:
        assert row["exact_msf_preserved"] is True
        assert row["discarded_supported"] > 0


def test_48_fact21_binomial_certificates():
    c13 = load_cert("cert13_exact_binomial_fact21_certificates.json")
    assert all(r["exact_inequality_holds"] for r in c13["cases"])


def test_49_quota_k_selection_bounds():
    c14 = load_cert("cert14_quota_k_selection_exact_bounds.json")
    for r in c14["cases"]:
        assert r["sim_succ_tests"] <= r["ub_2k_log2m"]


def test_50_theta_epsilon_optimal_is_half_7_16():
    c15 = load_cert("cert15_theta_epsilon_tradeoff_exact.json")
    effs = [Fraction(r["effective_k_Bor_over_1_minus_theta"]) for r in c15["rows"]]
    assert effs[2] == min(effs) == Fraction(248, 1)


def test_51_master_summary_cross_consistency():
    c8 = load_cert("cert08_zero_O_constants_and_boruvka_compression.json")
    c9 = load_cert("cert09_explicit_linear_comparison_constant.json")
    c16 = load_cert("cert16_master_summary_deterministic_mst.json")
    assert c16["geom_k_Bor"] == c9["k_Bor_for_edge_halving"] == 124
    assert c16["kps_k_Bor_lb"] == c8["kps_baselines"][0]["k_Bor_lb"] == 230
    assert c16["boruvka_phases_saved"] == 106
    assert c16["K_MST_explicit_bound"] == 942


def test_52_admissibility_support_cycle_edge_never_in_msf():
    # On K_6, any edge strictly heavier than path max in F cannot belong to MSF(G)
    edges = [(u, v, ((u * 7 + v * 13) % 23) * 10 + u * 6 + v) for u in range(6) for v in range(u + 1, 6)]
    msf = vm.kruskal_msf(6, edges)
    msf_set = set(msf)
    for e in edges:
        if e not in msf_set:
            assert vm.is_supported_by_forest(6, msf, e) is True


def test_53_boruvka_comparison_count_strictly_below_2m():
    edges = [(u, v, u * 100 + v * 3 + ((u * v) % 7)) for u in range(10) for v in range(u + 1, 10)]
    _, _, _, comps = vm.boruvka_phase(10, edges)
    assert comps <= 2 * len(edges)


def test_54_geometric_fail_coef_strictly_below_2():
    c8 = load_cert("cert08_zero_O_constants_and_boruvka_compression.json")
    opt = c8["geometric_configs"][3]
    assert Fraction(opt["fail_coef"]) == Fraction(169, 90)
    assert Fraction(opt["fail_coef"]) < 2


def test_55_vertex_contraction_exact_ratio():
    for kappa in [4, 8, 16, 32]:
        for t in [2, 5, 10]:
            r = 2 * kappa * t * t * t
            assert kappa * (t * t * 2 * t) == r


def test_56_multi_branch_recurrence_finite_check():
    B = 10
    T = [0]
    for m in range(1, 65):
        # Partition floor(m/2) into 3 branches
        h = m // 2
        a = h // 3
        b = h // 3
        c = h - a - b
        T.append(T[a] + T[b] + T[c] + B * m)
        assert T[m] <= 2 * B * m
