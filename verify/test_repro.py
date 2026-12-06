"""Standalone pytest verification suite for `IteratedLayerings` (`arXiv:2612.04784v1`)."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import repro_engine as re_mod  # type: ignore[import-not-found]

STDLIB_ALLOWED = frozenset(
    {
        "__future__",
        "collections",
        "fractions",
        "functools",
        "hashlib",
        "itertools",
        "json",
        "math",
        "pathlib",
        "random",
        "re",
        "sys",
        "time",
        "typing",
        "verify_certs",
        "repro_engine",
    }
)


@pytest.fixture(scope="module")
def report() -> dict[str, Any]:
    return re_mod.run_all_repro_checks()


def test_01_pure_stdlib_runtime_imports() -> None:
    for fname in ("verify_certs.py", "repro_engine.py", "run_verify.py"):
        fp = VERIFY_DIR / fname
        tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
        roots: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    roots.add(alias.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                roots.add(node.module.split(".")[0])
        assert roots.issubset(STDLIB_ALLOWED), (fname, roots - STDLIB_ALLOWED)


def test_02_verifier_sha256_and_lf(report: dict[str, Any]) -> None:
    vi = report["checks"]["verifier_integrity"]
    assert vi["passed"] is True, vi["errors"]
    assert vi["sha256"] == re_mod.EXPECTED_VERIFIER_SHA256
    assert vi["bytes"] == re_mod.EXPECTED_VERIFIER_BYTES == 41_439
    assert vi["lines"] == re_mod.EXPECTED_VERIFIER_LINES == 991


def test_03_basics_and_hub_engine(report: dict[str, Any]) -> None:
    c1 = report["checks"]["C1_Basics_And_NonVacuity"]
    assert c1["passed"] is True
    assert c1["n5_checks"] == 4_096
    assert c1["mode_diffs_n5"] == 0
    assert c1["tail_sep_witness"] == "P3[K2]+v:1 vs P3[K2]:2"
    c2 = report["checks"]["C2_HubBlock_Engine"]
    assert c2["passed"] is True
    assert c2["G2_14v"] == [2, 3, 2, 4, 3, 5]
    assert c2["hub_root_checks"] == 600


def test_04_separation_thresholds_and_chromatic(report: dict[str, Any]) -> None:
    c3 = report["checks"]["C3_MainThm1_Separation"]
    assert c3["instances"] == 8
    assert c3["vertex_counts"]["(2,2,2)"] == 23
    assert c3["vertex_counts"]["(3,2,2)"] == 650
    assert c3["vertex_counts"]["(3,1,2)"] == 512
    c4 = report["checks"]["C4_MainThm1_Thresholds"]
    assert c4["p3_blowups"] == 64
    assert c4["graphs_checked"] == 1_104
    c5 = report["checks"]["C5_MainThm2_Chromatic"]
    assert c5["bipartite_verified"] == 416
    assert c5["exact_chi_classes"] == [3, 4, 5, 6]


def test_05_odd_minors_and_planar_witnesses(report: dict[str, Any]) -> None:
    c6 = report["checks"]["C6_MainThm3_OddMinors_BothFlips"]
    assert c6["odd_cycles"] == 5
    assert c6["lifts_total"] == 337
    assert c6["flips_sg0"] == 168
    assert c6["kept_sg1"] == 168
    assert c6["no_singletons"] == 1
    assert c6["red_dom_lifts"] == 2
    c7 = report["checks"]["C7_MainThm3_Planar_And_Tk"]
    assert c7["T3_edges"] == 60
    assert c7["Ko_edges"] == 36
    assert c7["Ko_bfs"] == [3, 4]
    assert c7["T3_hub_checks"] == 678


def test_06_density_and_kab_bfs_star2(report: dict[str, Any]) -> None:
    c8 = report["checks"]["C8_MainThm4_Density_Exact"]
    assert c8["graphs_checked"] == 1_179
    assert c8["tf_layStar2_eq_1"] == 299
    assert c8["K33"] == [4, 3]
    c9 = report["checks"]["C9_MainThm4_Kab_BfsStar2"]
    assert c9["Kab_pairs_exact"] == 35
    assert c9["K44_bfsStar2"] == 4
    assert c9["K44_layStar2_formula"] == 3


def test_07_extremal_and_non_heredity(report: dict[str, Any]) -> None:
    c10 = report["checks"]["C10_MainThm5_Extremal_Prop6"]
    assert c10["split_cocktail_exact"] == 36
    assert c10["random_n6_9"] == 300
    assert c10["K_ab_plus_v_exact"] == 28


def test_08_lean_static_audit_and_statement_purity(report: dict[str, Any]) -> None:
    sa = report["checks"]["lean_static_audit"]
    assert sa["passed"] is True, sa["violations"]
    assert sa["acyclic_module_count"] == 9
    assert sa["module_count"] == 10
    assert sa["acyclic_total_lines"] == 10_866
    assert sa["total_lines"] == 10_883
    assert sa["total_src_thms"] == 322
    assert sa["computable_defs_count"] == 25
    assert sa["audited_theorems_count"] == 92
    stmt = sa["statement_module_purity"]
    assert stmt["lines"] == 522
    assert stmt["import_count"] == 11
    assert stmt["mathlib_only"] is True
    assert stmt["zero_proofs"] is True
    assert report["passed"] is True
    assert report["max_abs_error"] == "0"
    assert report["math_checks_passed"] == 10
