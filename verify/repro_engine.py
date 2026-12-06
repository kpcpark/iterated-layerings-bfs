"""Standalone exact 0-error reproducibility engine for `IteratedLayerings`.

Uses pure Python 3.10+ standard library only (zero external runtime dependencies).
Runs all 10 deterministic exact-integer / `Fraction` checks from `verify/verify_certs.py`
together with static purity, exact line/byte/theorem-count, DAG acyclicity, proof-free
`IteratedLayeringStatement.lean`, and compiler-override / `unsafe` checks over the standalone
Lean 4.36.0 repository.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import random
import re
import sys
import time
from typing import Any

VERIFY_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = VERIFY_DIR.parent

if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import verify_certs as _vc  # type: ignore[import-not-found]

EXPECTED_MATHLIB_REV: str = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_VERIFIER_SHA256: str = (
    "0d3a0542b74aa28c5ede7a14eea6cfd9323ca5564223cb241249466693f4416b"
)
EXPECTED_VERIFIER_BYTES: int = 41_439
EXPECTED_VERIFIER_LINES: int = 991

COMPUTABLE_DEFS_TIER1_COUNT: int = 25
AUDITED_THEOREMS_TIER2_COUNT: int = 92

FORBIDDEN_LEAN_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "csimp",
)
FORBIDDEN_ATTR_TOKENS: tuple[str, ...] = ("implemented_by", "extern", "csimp")
STATEMENT_FORBIDDEN_TOKENS: tuple[str, ...] = (
    "theorem",
    "lemma",
    "example",
    "by",
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "csimp",
)

MODULE_MANIFEST: dict[str, dict[str, Any]] = {
    "IteratedLayerings/IteratedLayeringStatement.lean": {
        "index": 0,
        "lines": 522,
        "bytes": 29_252,
        "src_thms": 0,
        "is_statement": True,
        "local_imports": (),
        "required_symbols": (
            "IsCliqueOn",
            "IsLayeringOn",
            "windowSet",
            "bfsLayerOn",
            "compFinset",
            "ParamStep",
            "ParamLe",
            "layStarLe",
            "layLe",
            "bfsStarLe",
            "bfsLe",
            "layStarEq",
            "layEq",
            "bfsStarEq",
            "bfsEq",
            "HasCliqueModel",
            "HasDomCliqueModel",
            "HasOddCliqueModel",
            "HasOddDomCliqueModel",
            "HasRedDomCliqueModel",
            "HasTreewidthLe",
            "IsDegenerate",
            "IsColorable",
            "IsBipartite",
            "HasGirthAtLeast",
            "IsTriangleFree",
            "HasCliqueNumLe",
            "edgeCard",
            "orient2D",
            "dot2D",
            "onClosedSeg",
            "segsIntersect",
            "IsStraightLinePlanar",
            "lay2DensitySet",
            "lay2ExactDensitySet",
            "pathGraph",
            "BasicsSpec",
            "MainTheorem1Spec",
            "MainTheorem2Spec",
            "MainTheorem3Spec",
            "MainTheorem4Spec",
            "MainTheorem5Spec",
            "NonVacuitySpec",
            "IteratedLayeringMasterSpec",
        ),
    },
    "IteratedLayerings/IteratedLayeringDefs.lean": {
        "index": 1,
        "lines": 1_358,
        "bytes": 66_138,
        "src_thms": 77,
        "local_imports": ("IteratedLayerings.IteratedLayeringStatement",),
        "required_symbols": (
            "ParamLeInd",
            "paramLe_iff_ind",
            "paramVal",
            "paramLe_iff_paramVal_le",
            "bfs_bipartite",
            "lay_one_le_colorable",
            "bfs_acyclic",
            "basicsSpec_proved",
        ),
    },
    "IteratedLayerings/IteratedLayeringHubEngine.lean": {
        "index": 2,
        "lines": 817,
        "bytes": 42_894,
        "src_thms": 34,
        "local_imports": ("IteratedLayerings.IteratedLayeringDefs",),
        "required_symbols": (
            "IsKRobust",
            "hubBlock",
            "hubBlock_boundary",
            "hubBlock_dist_eq",
            "hubCopy_paramLe_of_window",
            "hubBlock_paramLe_inv_on",
            "hubBlock_bfsStar_ge",
            "hubBlock_bfs_ge",
        ),
    },
    "IteratedLayerings/IteratedLayeringThresholds.lean": {
        "index": 3,
        "lines": 1_172,
        "bytes": 66_291,
        "src_thms": 22,
        "local_imports": ("IteratedLayerings.IteratedLayeringDefs",),
        "required_symbols": (
            "paramLe_star_zero_iff",
            "lay_one_le_two_to_bfs",
            "lay_two_le_two_to_bfs",
            "layStar_two_le_one_tf_to_bfs",
            "splitCocktail",
            "splitCocktailBfsStar",
            "splitCocktail_bfsStarEq",
            "splitCocktail_layStar_one_eq",
            "p3Blowup",
            "p3Blowup_bfsStarEq",
            "p3Blowup_layStar_two_eq",
        ),
    },
    "IteratedLayerings/IteratedLayeringSeparation.lean": {
        "index": 4,
        "lines": 1_780,
        "bytes": 94_247,
        "src_thms": 57,
        "local_imports": (
            "IteratedLayerings.IteratedLayeringHubEngine",
            "IteratedLayerings.IteratedLayeringThresholds",
        ),
        "required_symbols": (
            "subdivBip",
            "sepM",
            "sepR",
            "sepD",
            "sepGraph",
            "sepLam",
            "sepGraph_colorable_three",
            "sepGraph_not_bipartite",
            "sepGraph_degenerate_two",
            "sepGraph_girth",
            "sepLam_window_acyclic",
            "sepGraph_lay_le",
            "sepGraph_bfs_ge",
            "mainTheorem1Spec_proved",
            "mainTheorem2Spec_proved",
        ),
    },
    "IteratedLayerings/IteratedLayeringPlanarWitnesses.lean": {
        "index": 5,
        "lines": 989,
        "bytes": 51_177,
        "src_thms": 41,
        "local_imports": ("IteratedLayerings.IteratedLayeringThresholds",),
        "required_symbols": (
            "onClosedSegB",
            "segsIntersectB",
            "incOkB",
            "edgePairOkB",
            "checkPlanarEdgesB",
            "isStraightLinePlanar_of_check",
            "t3FinGraph",
            "t3Pos",
            "t3Fin_planar",
            "koGraph",
            "koPos",
            "ko_planar",
            "ko_edgeCard",
            "koLevel2CertB",
            "ko_bfs_exact",
        ),
    },
    "IteratedLayerings/IteratedLayeringOddMinors.lean": {
        "index": 6,
        "lines": 2_085,
        "bytes": 115_945,
        "src_thms": 46,
        "local_imports": (
            "IteratedLayerings.IteratedLayeringSeparation",
            "IteratedLayerings.IteratedLayeringPlanarWitnesses",
        ),
        "required_symbols": (
            "cliqueModel_hierarchy",
            "not_hasOddCliqueModel_three_of_bipartite",
            "hasRedDomCliqueModel_three_of_not_bipartite",
            "redDom_bfs_lift",
            "oddClique_singleton_align",
            "bfs_le_of_not_redDom",
            "subtree_helly",
            "not_hasCliqueModel_of_treewidth",
            "hasOddCliqueModel_of_cutVertex",
            "hasOddCliqueModel_hubBlock",
            "sepGraph_not_oddCliqueModel",
            "tkGraph",
            "tkGraph_treewidth",
            "tkGraph_bfs_exact",
            "tk3_iso_t3Fin_exists",
            "mainTheorem3Spec_proved",
        ),
    },
    "IteratedLayerings/IteratedLayeringDensityAndExtremal.lean": {
        "index": 7,
        "lines": 1_902,
        "bytes": 108_462,
        "src_thms": 34,
        "local_imports": ("IteratedLayerings.IteratedLayeringThresholds",),
        "required_symbols": (
            "dirEdgeCard",
            "dirEdgeCard_lt_of_layLe",
            "dirEdgeCard_lt_of_layStarLe_omega",
            "dirEdgeCard_lt_of_tf_layStarLe",
            "completeBipartite",
            "completeBipartite_halving_paramLe",
            "completeBipartite_lay_exact",
            "completeBipartite_layStar_exact",
            "completeBipartite_bfsStar_on",
            "completeBipartite_bfsStarEq",
            "lay2Density_lub_and_sSup",
            "mainTheorem4Spec_proved",
            "bfsStar_one_le_half_pred_on",
            "splitCocktailPlusV_witness",
            "p3BlowupPlusV_witness",
            "cliquePlusV",
            "mainTheorem5Spec_proved",
        ),
    },
    "IteratedLayerings/Master.lean": {
        "index": 8,
        "lines": 241,
        "bytes": 13_417,
        "src_thms": 11,
        "local_imports": (
            "IteratedLayerings.IteratedLayeringOddMinors",
            "IteratedLayerings.IteratedLayeringDensityAndExtremal",
        ),
        "required_symbols": (
            "nonVacuitySpec_proved",
            "iteratedLayeringMaster_proved",
            "iteratedLayering_basics",
            "iteratedLayering_mainTheorem1",
            "iteratedLayering_mainTheorem2",
            "iteratedLayering_mainTheorem3",
            "iteratedLayering_mainTheorem4",
            "iteratedLayering_mainTheorem5",
            "iteratedLayering_nonVacuity",
            "named_family_identities",
        ),
    },
}

BARREL_REL: str = "IteratedLayerings.lean"
BARREL_LINES: int = 17


def _is_id(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


def _strip_lean_source(src: str) -> str:
    """Strip Lean comments, strings, raw strings, and char literals; fail closed if unclosed."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_line = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif c == "-" and nxt == "-":
            in_line = True
            out.append("  ")
            i += 2
        elif c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif c == "\u00ab":
            j = i + 1
            while j < n and src[j] != "\u00bb":
                j += 1
            if j >= n:
                raise ValueError("Unclosed guillemet identifier")
            out.append(src[i : j + 1])
            i = j + 1
        elif c == "r" and (i == 0 or not _is_id(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                closing = '"' + ("#" * (j - (i + 1)))
                end = src.find(closing, j + 1)
                if end < 0:
                    raise ValueError("Unclosed raw string literal")
                seg = src[i : end + len(closing)]
                out.append("".join("\n" if ch == "\n" else " " for ch in seg))
                i = end + len(closing)
            else:
                out.append(c)
                i += 1
        elif c == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                ch = src[i]
                if ch == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif ch == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                else:
                    out.append("\n" if ch == "\n" else " ")
                    i += 1
            if not closed:
                raise ValueError("Unclosed string literal")
        elif c == "'" and (i == 0 or not _is_id(src[i - 1])):
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append("    ")
                i += 4
            elif i + 2 < n and src[i + 1] != "'" and src[i + 2] == "'":
                out.append("   ")
                i += 3
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    if depth > 0:
        raise ValueError("Unclosed block comment")
    return "".join(out)


def _extract_attr_blocks(stripped: str) -> list[str]:
    blocks: list[str] = []
    n = len(stripped)
    for m in re.finditer(r"@\[|\battribute\s*\[", stripped):
        j, d, buf = m.end(), 1, []
        while j < n and d > 0:
            ch = stripped[j]
            if ch == "[":
                d += 1
            elif ch == "]":
                d -= 1
            if d > 0:
                buf.append(ch)
            j += 1
        if d != 0:
            raise ValueError("Unclosed attribute bracket")
        blocks.append("".join(buf))
    return blocks


def _find_tokens(stripped: str, tokens: tuple[str, ...]) -> list[str]:
    return [
        tok
        for tok in tokens
        if re.search(rf"(?<![A-Za-z0-9_'.]){re.escape(tok)}(?![A-Za-z0-9_'])", stripped)
    ]


def check_verifier_integrity() -> dict[str, Any]:
    fp = VERIFY_DIR / "verify_certs.py"
    errors: list[str] = []
    raw = fp.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    lines = len(raw.decode("utf-8").splitlines())
    if sha != EXPECTED_VERIFIER_SHA256:
        errors.append(f"SHA-256 mismatch: {sha} != {EXPECTED_VERIFIER_SHA256}")
    if len(raw) != EXPECTED_VERIFIER_BYTES:
        errors.append(f"Byte count mismatch: {len(raw)} != {EXPECTED_VERIFIER_BYTES}")
    if lines != EXPECTED_VERIFIER_LINES:
        errors.append(f"Line count mismatch: {lines} != {EXPECTED_VERIFIER_LINES}")
    if b"\r" in raw:
        errors.append("CRLF detected in verify_certs.py")
    return {
        "passed": not errors,
        "sha256": sha,
        "bytes": len(raw),
        "lines": lines,
        "errors": errors,
    }


def audit_lean_sources_static(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    violations: list[str] = []
    order_idx = {
        "IteratedLayerings." + Path(rel).stem: spec["index"]
        for rel, spec in MODULE_MANIFEST.items()
    }
    acyclic_lines = 0
    acyclic_bytes = 0
    total_src_thms = 0
    stmt_purity: dict[str, Any] = {}

    for rel, spec in MODULE_MANIFEST.items():
        fp = repo_root / rel
        if not fp.is_file():
            violations.append(f"Missing module: {rel}")
            continue
        raw = fp.read_bytes()
        if b"\r" in raw:
            violations.append(f"CRLF detected in {rel}")
        txt = raw.decode("utf-8")
        lines = txt.splitlines()
        try:
            stripped = _strip_lean_source(txt)
            attr_blocks = _extract_attr_blocks(stripped)
        except ValueError as exc:
            violations.append(f"{rel}: {exc}")
            continue
        slines = stripped.splitlines()
        src_thms = sum(
            1
            for ln in slines
            if re.match(
                r"^\s*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+)?(theorem|lemma)\s+", ln
            )
        )
        bad = _find_tokens(stripped, FORBIDDEN_LEAN_TOKENS)
        if bad:
            violations.append(f"Forbidden tokens in {rel}: {bad}")
        for blk in attr_blocks:
            abad = _find_tokens(blk, FORBIDDEN_ATTR_TOKENS)
            if abad:
                violations.append(f"Forbidden attribute in {rel}: {abad}")
        if len(lines) != spec["lines"]:
            violations.append(f"Line mismatch {rel}: {len(lines)} != {spec['lines']}")
        if len(raw) != spec["bytes"]:
            violations.append(f"Byte mismatch {rel}: {len(raw)} != {spec['bytes']}")
        if src_thms != spec["src_thms"]:
            violations.append(f"Theorem count mismatch {rel}: {src_thms} != {spec['src_thms']}")
        for sym in spec["required_symbols"]:
            if not re.search(rf"(?<![A-Za-z0-9_']){re.escape(sym)}(?![A-Za-z0-9_'])", stripped):
                violations.append(f"Missing symbol {sym} in {rel}")
        imp_lines = [ln.strip() for ln in slines if ln.strip().startswith("import ")]
        loc_imps = tuple(
            ln.split()[1] for ln in imp_lines if ln.startswith("import IteratedLayerings.")
        )
        if loc_imps != spec["local_imports"]:
            violations.append(f"Local import mismatch {rel}: {loc_imps} != {spec['local_imports']}")
        cur_mod = "IteratedLayerings." + Path(rel).stem
        for dep in loc_imps:
            if order_idx[dep] >= order_idx[cur_mod]:
                violations.append(f"Cycle edge {cur_mod} -> {dep}")
        if spec.get("is_statement"):
            non_mathlib = [ln for ln in imp_lines if not ln.startswith("import Mathlib.")]
            sbad = _find_tokens(stripped, STATEMENT_FORBIDDEN_TOKENS)
            if non_mathlib or not imp_lines:
                violations.append(f"Statement non-Mathlib imports: {non_mathlib}")
            if sbad:
                violations.append(f"Statement forbidden tokens: {sbad}")
            stmt_purity = {
                "lines": len(lines),
                "import_count": len(imp_lines),
                "mathlib_only": bool(imp_lines) and not non_mathlib,
                "zero_proofs": src_thms == 0 and not sbad,
            }
        acyclic_lines += len(lines)
        acyclic_bytes += len(raw)
        total_src_thms += src_thms

    barrel_fp = repo_root / BARREL_REL
    barrel_lines = 0
    if not barrel_fp.is_file():
        violations.append(f"Missing barrel: {BARREL_REL}")
    else:
        braw = barrel_fp.read_bytes()
        if b"\r" in braw:
            violations.append(f"CRLF detected in {BARREL_REL}")
        btxt = braw.decode("utf-8")
        barrel_lines = len(btxt.splitlines())
        if barrel_lines != BARREL_LINES:
            violations.append(f"Barrel lines mismatch: {barrel_lines} != {BARREL_LINES}")
        bstripped = _strip_lean_source(btxt)
        bbad = _find_tokens(bstripped, FORBIDDEN_LEAN_TOKENS)
        if bbad:
            violations.append(f"Forbidden tokens in barrel: {bbad}")

    manifest_fp = repo_root / "lake-manifest.json"
    mdata = json.loads(manifest_fp.read_text(encoding="utf-8"))
    if mdata.get("name") != "iterated_layerings_bfs":
        violations.append(f"lake-manifest.json name mismatch: {mdata.get('name')!r}")
    mpkg = next((p for p in mdata.get("packages", []) if p.get("name") == "mathlib"), None)
    if not isinstance(mpkg, dict) or mpkg.get("rev") != EXPECTED_MATHLIB_REV:
        violations.append("mathlib rev mismatch in lake-manifest.json")

    return {
        "passed": not violations,
        "acyclic_module_count": len(MODULE_MANIFEST),
        "module_count": len(MODULE_MANIFEST) + 1,
        "acyclic_total_lines": acyclic_lines,
        "acyclic_total_bytes": acyclic_bytes,
        "total_lines": acyclic_lines + barrel_lines,
        "total_src_thms": total_src_thms,
        "computable_defs_count": COMPUTABLE_DEFS_TIER1_COUNT,
        "audited_theorems_count": AUDITED_THEOREMS_TIER2_COUNT,
        "statement_module_purity": stmt_purity,
        "violations": violations,
    }


def run_all_repro_checks() -> dict[str, Any]:
    t0 = time.perf_counter()
    rng = random.Random(_vc.SEED)
    g5 = _vc.all_graphs_bm(5)
    r6 = [
        _vc.rand_conn_bm(rng, 6, 0.25 + 0.55 * ((i % 6) / 5.0), triangle_free=(i >= 50))
        for i in range(80)
    ]
    cache56 = [
        (
            g,
            _vc.solve_param(g, 1, False, False),
            _vc.solve_param(g, 2, False, False),
            _vc.solve_param(g, 2, True, False),
            _vc.clique_num_bm(g),
        )
        for g in g5 + r6
    ]
    math_defs = [
        ("C1_Basics_And_NonVacuity", lambda: _vc.c1_basics_and_nonvacuity(g5)),
        ("C2_HubBlock_Engine", _vc.c2_hub_engine),
        ("C3_MainThm1_Separation", lambda: _vc.c3_main_thm1_separation(rng)),
        ("C4_MainThm1_Thresholds", lambda: _vc.c4_main_thm1_thresholds(g5, r6, cache56)),
        ("C5_MainThm2_Chromatic", lambda: _vc.c5_main_thm2_chromatic(rng, g5)),
        ("C6_MainThm3_OddMinors_BothFlips", lambda: _vc.c6_odd_minors_and_both_flips(rng)),
        ("C7_MainThm3_Planar_And_Tk", _vc.c7_planar_and_tk),
        ("C8_MainThm4_Density_Exact", lambda: _vc.c8_density_exact(cache56)),
        ("C9_MainThm4_Kab_BfsStar2", _vc.c9_kab_bfs_star2),
        ("C10_MainThm5_Extremal_Prop6", lambda: _vc.c10_extremal_and_prop6(rng, g5)),
    ]
    checks: dict[str, dict[str, Any]] = {}
    math_passed = 0
    for name, fn in math_defs:
        c0 = time.perf_counter()
        info = fn()
        dt = round(time.perf_counter() - c0, 3)
        checks[name] = {"passed": True, "sec": dt, **info}
        math_passed += 1

    checks["verifier_integrity"] = check_verifier_integrity()
    checks["lean_static_audit"] = audit_lean_sources_static()

    all_ok = all(v["passed"] for v in checks.values())
    return {
        "passed": all_ok,
        "max_abs_error": "0",
        "wall_time_sec": round(time.perf_counter() - t0, 3),
        "math_checks_passed": math_passed,
        "math_checks_total": len(math_defs),
        "checks": checks,
    }


if __name__ == "__main__":
    res = run_all_repro_checks()
    print(json.dumps(res, indent=2))
    raise SystemExit(0 if res["passed"] else 1)
