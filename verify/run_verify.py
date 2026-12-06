"""Standalone exact verification runner for `IteratedLayerings`.

Executes all 10 deterministic exact-integer / `Fraction` mathematical checks plus verifier
integrity and static Lean 4.36.0 / `IteratedLayeringStatement.lean` purity and
compiler-override checks in `verify/repro_engine.py` (pure Python 3.10+ standard library
only; `max_abs_error == "0"`), exiting non-zero on failure.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import repro_engine as re_mod  # type: ignore[import-not-found]


def main() -> int:
    summary = re_mod.run_all_repro_checks()
    checks = summary["checks"]
    sa = checks["lean_static_audit"]
    c1 = checks["C1_Basics_And_NonVacuity"]
    c3 = checks["C3_MainThm1_Separation"]
    c6 = checks["C6_MainThm3_OddMinors_BothFlips"]
    c7 = checks["C7_MainThm3_Planar_And_Tk"]
    c8 = checks["C8_MainThm4_Density_Exact"]
    print(
        json.dumps(
            {
                "passed": summary["passed"],
                "max_abs_error": summary["max_abs_error"],
                "wall_time_sec": summary["wall_time_sec"],
                "math_checks_passed": summary["math_checks_passed"],
                "math_checks_total": summary["math_checks_total"],
                "check_passed": {k: v["passed"] for k, v in checks.items()},
                "highlights": {
                    "c1_n5_checks": c1["n5_checks"],
                    "c1_mode_diffs_n5": c1["mode_diffs_n5"],
                    "c1_tail_sep_witness": c1["tail_sep_witness"],
                    "c3_instances": c3["instances"],
                    "c3_G322_verts": c3["vertex_counts"]["(3,2,2)"],
                    "c6_lifts_total": c6["lifts_total"],
                    "c6_flips_sg0": c6["flips_sg0"],
                    "c6_kept_sg1": c6["kept_sg1"],
                    "c6_no_singletons": c6["no_singletons"],
                    "c7_T3_edges": c7["T3_edges"],
                    "c7_Ko_edges": c7["Ko_edges"],
                    "c7_Ko_bfs": c7["Ko_bfs"],
                    "c8_graphs_checked": c8["graphs_checked"],
                    "standalone_lean_acyclic_modules": sa["acyclic_module_count"],
                    "standalone_lean_files_with_barrel": sa["module_count"],
                    "standalone_lean_acyclic_lines": sa["acyclic_total_lines"],
                    "standalone_lean_total_lines": sa["total_lines"],
                    "standalone_lean_src_thms": sa["total_src_thms"],
                    "computable_defs_tier1": sa["computable_defs_count"],
                    "audited_theorems_tier2": sa["audited_theorems_count"],
                    "statement_module_lines": sa["statement_module_purity"]["lines"],
                    "statement_module_zero_proofs": sa["statement_module_purity"]["zero_proofs"],
                },
            },
            indent=2,
        )
    )
    return 0 if (summary["passed"] and summary["max_abs_error"] == "0") else 1


if __name__ == "__main__":
    raise SystemExit(main())
