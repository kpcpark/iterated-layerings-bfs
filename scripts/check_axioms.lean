import Lean
import IteratedLayerings

/-!
Dual-tier fail-closed axiom, computability, compiler-override, and specification-lock audit
for `IteratedLayerings` (Lean 4.36.0 + Mathlib4 v4.36.0).

1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between `IteratedLayerings.iteratedLayeringMaster_proved` (in `IteratedLayerings/Master.lean`)
   and all seven headline propositions isolated in the proof-free module
   `IteratedLayerings/IteratedLayeringStatement.lean`, plus explicit `∀` unfolding of
   `IteratedLayerings.named_family_identities` (exact graph-level identities for the four
   named extremal families `K_{2^{k-2}, N}`, `K_{2^m, N}`, `K_{a, b}`, and `splitCocktail b a`).
2. **Tier 1 — Computable planar, certificate, and formula helpers (strictly choice-free):**
   checks all computable definitions (`orient2D`, `dot2D`, `splitCocktailBfsStar`, `sepM`, `sepR`,
   `sepD`, `allPairsB`, `onClosedSegB`, `segsIntersectB`, `incOkB`, `edgePairOkB`,
   `checkPlanarEdgesB`, `t3Edges`, `t3Pos`, `koEdges`, `koPos`, `koAdj`, `koBfsAux`,
   `koBfsLayers`, `layerDepth`, `checkBfsAux`, `checkBfsCert`, `hasP3MaskB`, `isLevel1B`,
   `koLevel2CertB`) using `Lean.collectAxioms` against the strict allowlist `{propext, Quot.sound}`
   (rejecting `Classical.choice` and all non-standard axioms), together with
   `!Lean.isNoncomputable env decl` and `!info.isUnsafe`.
3. **Tier 2 — Principal theorems (standard kernel allowlist):**
   checks all principal theorems across all 8 proof modules (`IteratedLayeringDefs`,
   `IteratedLayeringHubEngine`, `IteratedLayeringThresholds`, `IteratedLayeringSeparation`,
   `IteratedLayeringPlanarWitnesses`, `IteratedLayeringOddMinors`,
   `IteratedLayeringDensityAndExtremal`, `Master`) via `Lean.collectAxioms` against
   `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`.
4. **Tier 3 — Fail-closed compiler-override & `unsafe` source guard:**
   scans `IteratedLayerings.lean` and every `.lean` file in `IteratedLayerings/` (after
   stripping line/block comments, string literals, and character literals) and fails closed
   if any `unsafe` declaration or compiler-override attribute (`implemented_by`, `csimp`, or
   `extern`) appears, or if any comment/string/attribute bracket is unclosed.
-/

section StatementLocks

universe u

example : IteratedLayerings.IteratedLayeringMasterSpec.{u} :=
  IteratedLayerings.iteratedLayeringMaster_proved.{u}

example : IteratedLayerings.BasicsSpec.{u} :=
  IteratedLayerings.iteratedLayering_basics.{u}

example : IteratedLayerings.MainTheorem1Spec.{u} :=
  IteratedLayerings.iteratedLayering_mainTheorem1.{u}

example : IteratedLayerings.MainTheorem2Spec.{u} :=
  IteratedLayerings.iteratedLayering_mainTheorem2.{u}

example : IteratedLayerings.MainTheorem3Spec.{u} :=
  IteratedLayerings.iteratedLayering_mainTheorem3.{u}

example : IteratedLayerings.MainTheorem4Spec.{u} :=
  IteratedLayerings.iteratedLayering_mainTheorem4.{u}

example : IteratedLayerings.MainTheorem5Spec.{u} :=
  IteratedLayerings.iteratedLayering_mainTheorem5.{u}

example : IteratedLayerings.NonVacuitySpec :=
  IteratedLayerings.iteratedLayering_nonVacuity

-- Explicit ∀ unfolding check for the four named extremal families (`named_family_identities`):
example :
    (∀ (k N : ℕ), 2 ≤ k → 1 ≤ N →
      IteratedLayerings.layLe (IteratedLayerings.completeBipartite (2 ^ (k - 2)) N) 2 k ∧
      (2 ^ (k - 2) ≤ N →
        IteratedLayerings.layEq (IteratedLayerings.completeBipartite (2 ^ (k - 2)) N) 2 k)) ∧
    (∀ (m N : ℕ), 1 ≤ m → 2 ^ m ≤ N →
      IteratedLayerings.layStarEq (IteratedLayerings.completeBipartite (2 ^ m) N) 2 (m + 1)) ∧
    (∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      IteratedLayerings.bfsStarEq (IteratedLayerings.completeBipartite a b) 2
        (if max a b ≤ 1 then 0 else min a b)) ∧
    (∀ (b a : ℕ),
      IteratedLayerings.bfsStarEq (IteratedLayerings.splitCocktail b a) 1
        (IteratedLayerings.splitCocktailBfsStar b a)) :=
  IteratedLayerings.named_family_identities

end StatementLocks

namespace AuditHelpers

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), string literals
    (`"..."`), and char literals, returning an error if a block comment or string is unclosed. -/
def stripLeanCommentsAndStrings (src : String) : Except String String := do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  let mut inStr : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if inStr then
      if c == '\\' && i + 1 < n then
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '"' then
        inStr := false
        out := out.push ' '
        i := i + 1
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else
      if c == '-' && next? == some '-' then
        inLine := true
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '/' && next? == some '-' then
        blockDepth := 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) && i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
        out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
        i := i + 4
      else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) && i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
        out := out.push ' '; out := out.push ' '; out := out.push ' '
        i := i + 3
      else if c == '"' then
        inStr := true
        out := out.push ' '
        i := i + 1
      else
        out := out.push c
        i := i + 1
  if blockDepth > 0 then
    throw "unclosed block comment"
  if inStr then
    throw "unclosed string literal"
  return String.ofList out.toList

/-- Extract all maximal identifier tokens from stripped Lean source. -/
def extractIdentTokens (s : String) : Array String := Id.run do
  let mut toks : Array String := #[]
  let mut cur : Array Char := #[]
  for c in s.toList do
    if isIdentChar c then
      cur := cur.push c
    else if !cur.isEmpty then
      toks := toks.push (String.ofList cur.toList)
      cur := #[]
  if !cur.isEmpty then
    toks := toks.push (String.ofList cur.toList)
  return toks

/-- Return every `@[...]` and `attribute [...]` bracket body found in stripped Lean source,
    handling arbitrary whitespace and nested `[...]` brackets, failing closed if unclosed. -/
def extractAttrBlocks (s : String) : Except String (Array String) := do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      if depth != 0 then
        throw "unclosed @[...] attribute bracket"
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        if depth != 0 then
          throw "unclosed attribute [...] bracket"
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 1: Strictly choice-free, computable, safe definitions ({propext, Quot.sound} only)
  let allowedComputable : List Name := [``propext, ``Quot.sound]
  let computableDefs : List Name := [
    -- Statement geometric primitives (2)
    ``IteratedLayerings.orient2D,
    ``IteratedLayerings.dot2D,
    -- Closed-form parameter formulas (4)
    ``IteratedLayerings.splitCocktailBfsStar,
    ``IteratedLayerings.sepM,
    ``IteratedLayerings.sepR,
    ``IteratedLayerings.sepD,
    -- Planar straight-line & Kleetope(oct) computable certificate helpers (19)
    ``IteratedLayerings.allPairsB,
    ``IteratedLayerings.onClosedSegB,
    ``IteratedLayerings.segsIntersectB,
    ``IteratedLayerings.incOkB,
    ``IteratedLayerings.edgePairOkB,
    ``IteratedLayerings.checkPlanarEdgesB,
    ``IteratedLayerings.t3Edges,
    ``IteratedLayerings.t3Pos,
    ``IteratedLayerings.koEdges,
    ``IteratedLayerings.koPos,
    ``IteratedLayerings.koAdj,
    ``IteratedLayerings.koBfsAux,
    ``IteratedLayerings.koBfsLayers,
    ``IteratedLayerings.layerDepth,
    ``IteratedLayerings.checkBfsAux,
    ``IteratedLayerings.checkBfsCert,
    ``IteratedLayerings.hasP3MaskB,
    ``IteratedLayerings.isLevel1B,
    ``IteratedLayerings.koLevel2CertB
  ]
  IO.println "=== Tier 1: Computable Definitions (strictly {propext, Quot.sound}, computable, safe) ==="
  for declName in computableDefs do
    match env.find? declName with
    | none =>
      violations := violations.push s!"[Tier 1] missing declaration: {declName}"
    | some info =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedComputable.contains ax
      if isNoncomp then
        violations := violations.push s!"[Tier 1] {declName} is marked noncomputable"
      if isUns then
        violations := violations.push s!"[Tier 1] {declName} is marked unsafe"
      if !disallowed.isEmpty then
        violations := violations.push
          s!"[Tier 1] {declName} uses axiom(s) outside [propext, Quot.sound]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-COMP] {declName} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 2: Principal theorems across all 8 proof modules ({propext, Classical.choice, Quot.sound})
  let allowedTheorems : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let auditedTheorems : List Name := [
    -- Module 8: Master.lean (10)
    ``IteratedLayerings.nonVacuitySpec_proved,
    ``IteratedLayerings.iteratedLayeringMaster_proved,
    ``IteratedLayerings.iteratedLayering_basics,
    ``IteratedLayerings.iteratedLayering_mainTheorem1,
    ``IteratedLayerings.iteratedLayering_mainTheorem2,
    ``IteratedLayerings.iteratedLayering_mainTheorem3,
    ``IteratedLayerings.iteratedLayering_mainTheorem4,
    ``IteratedLayerings.iteratedLayering_mainTheorem5,
    ``IteratedLayerings.iteratedLayering_nonVacuity,
    ``IteratedLayerings.named_family_identities,
    -- Module 1: IteratedLayeringDefs.lean (10)
    ``IteratedLayerings.paramLe_iff_ind,
    ``IteratedLayerings.ParamLe.mono_k,
    ``IteratedLayerings.ParamLe.del_any,
    ``IteratedLayerings.paramLe_exists_le_card,
    ``IteratedLayerings.paramLe_iff_paramVal_le,
    ``IteratedLayerings.paramLe_iff_of_iso,
    ``IteratedLayerings.bfs_bipartite,
    ``IteratedLayerings.lay_one_le_colorable,
    ``IteratedLayerings.bfs_acyclic,
    ``IteratedLayerings.basicsSpec_proved,
    -- Module 2: IteratedLayeringHubEngine.lean (10)
    ``IteratedLayerings.isKRobust_top,
    ``IteratedLayerings.hubBlock_boundary,
    ``IteratedLayerings.hubPot_walk_le,
    ``IteratedLayerings.hubBlock_dist_eq,
    ``IteratedLayerings.hubCopy_paramLe_of_window,
    ``IteratedLayerings.hubBlock_paramLe_inv_on,
    ``IteratedLayerings.hubBlock_bfsStar_ge,
    ``IteratedLayerings.hubBlock_bfs_ge,
    ``IteratedLayerings.hubBlock_connected,
    ``IteratedLayerings.hubBlock_not_clique,
    -- Module 3: IteratedLayeringThresholds.lean (8)
    ``IteratedLayerings.paramLe_star_zero_iff,
    ``IteratedLayerings.lay_one_le_two_to_bfs,
    ``IteratedLayerings.lay_two_le_two_to_bfs,
    ``IteratedLayerings.layStar_two_le_one_tf_to_bfs,
    ``IteratedLayerings.splitCocktail_bfsStarEq,
    ``IteratedLayerings.splitCocktail_layStar_one_eq,
    ``IteratedLayerings.p3Blowup_bfsStarEq,
    ``IteratedLayerings.p3Blowup_layStar_two_eq,
    -- Module 4: IteratedLayeringSeparation.lean (12)
    ``IteratedLayerings.hubBlock_girth,
    ``IteratedLayerings.sepGraph_connected,
    ``IteratedLayerings.sepGraph_not_bipartite,
    ``IteratedLayerings.sepGraph_colorable_three,
    ``IteratedLayerings.sepGraph_degenerate_two,
    ``IteratedLayerings.sepGraph_girth,
    ``IteratedLayerings.sepLam_isLayering,
    ``IteratedLayerings.sepLam_window_acyclic,
    ``IteratedLayerings.sepGraph_lay_le,
    ``IteratedLayerings.sepGraph_bfs_ge,
    ``IteratedLayerings.mainTheorem1Spec_proved,
    ``IteratedLayerings.mainTheorem2Spec_proved,
    -- Module 5: IteratedLayeringPlanarWitnesses.lean (10)
    ``IteratedLayerings.onClosedSegB_eq_true_iff,
    ``IteratedLayerings.segsIntersectB_eq_true_iff,
    ``IteratedLayerings.isStraightLinePlanar_of_check,
    ``IteratedLayerings.t3Fin_planar,
    ``IteratedLayerings.ko_planar,
    ``IteratedLayerings.ko_edgeCard,
    ``IteratedLayerings.checkBfsCert_sound,
    ``IteratedLayerings.ko_bfs_upper,
    ``IteratedLayerings.ko_bfs_lower,
    ``IteratedLayerings.ko_bfs_exact,
    -- Module 6: IteratedLayeringOddMinors.lean (17)
    ``IteratedLayerings.cliqueModel_hierarchy,
    ``IteratedLayerings.not_hasOddCliqueModel_three_of_bipartite,
    ``IteratedLayerings.edgeless_of_not_redDom_two,
    ``IteratedLayerings.hasRedDomCliqueModel_three_of_not_bipartite,
    ``IteratedLayerings.redDom_bfs_lift,
    ``IteratedLayerings.oddClique_singleton_align,
    ``IteratedLayerings.oddClique_bfs_lift,
    ``IteratedLayerings.bfs_le_of_not_redDom,
    ``IteratedLayerings.subtree_helly,
    ``IteratedLayerings.not_hasCliqueModel_of_treewidth,
    ``IteratedLayerings.hasOddCliqueModel_of_cutVertex,
    ``IteratedLayerings.hasOddCliqueModel_hubBlock,
    ``IteratedLayerings.sepGraph_not_oddCliqueModel,
    ``IteratedLayerings.tkGraph_treewidth,
    ``IteratedLayerings.tkGraph_bfs_exact,
    ``IteratedLayerings.tk3_iso_t3Fin_exists,
    ``IteratedLayerings.mainTheorem3Spec_proved,
    -- Module 7: IteratedLayeringDensityAndExtremal.lean (15)
    ``IteratedLayerings.dirEdgeCard_univ_eq_twice_edgeCard,
    ``IteratedLayerings.dirEdgeCard_lt_of_layLe,
    ``IteratedLayerings.dirEdgeCard_lt_of_layStarLe_omega,
    ``IteratedLayerings.dirEdgeCard_lt_of_tf_layStarLe,
    ``IteratedLayerings.completeBipartite_halving_paramLe,
    ``IteratedLayerings.completeBipartite_lay_exact,
    ``IteratedLayerings.completeBipartite_layStar_exact,
    ``IteratedLayerings.completeBipartite_bfsStar_on,
    ``IteratedLayerings.completeBipartite_bfsStarEq,
    ``IteratedLayerings.lay2Density_lub_and_sSup,
    ``IteratedLayerings.mainTheorem4Spec_proved,
    ``IteratedLayerings.bfsStar_one_le_half_pred_on,
    ``IteratedLayerings.splitCocktailPlusV_witness,
    ``IteratedLayerings.p3BlowupPlusV_witness,
    ``IteratedLayerings.mainTheorem5Spec_proved
  ]
  IO.println "=== Tier 2: Principal Theorems ({propext, Classical.choice, Quot.sound}, safe) ==="
  for declName in auditedTheorems do
    match env.find? declName with
    | none =>
      violations := violations.push s!"[Tier 2] missing declaration: {declName}"
    | some info =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedTheorems.contains ax
      if isUns then
        violations := violations.push s!"[Tier 2] {declName} is marked unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {declName} uses disallowed axiom(s): {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-THM] {declName} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override & unsafe source guard across all exported .lean files
  IO.println "=== Tier 3: Exported .lean Compiler-Override & Unsafe Source Guard ==="
  let pkgDir : System.FilePath := "IteratedLayerings"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["IteratedLayerings.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 10 then
    violations := violations.push s!"[Tier 3] expected exactly 10 exported .lean files, found {leanFiles.size}"
  let forbiddenIdents : List String := ["unsafe", "implemented_by", "csimp"]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    match AuditHelpers.stripLeanCommentsAndStrings raw with
    | .error err =>
      violations := violations.push s!"[Tier 3] {fp}: {err}"
    | .ok stripped =>
      let toks := AuditHelpers.extractIdentTokens stripped
      for bad in forbiddenIdents do
        if toks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
      match AuditHelpers.extractAttrBlocks stripped with
      | .error err =>
        violations := violations.push s!"[Tier 3] {fp}: {err}"
      | .ok blocks =>
        for blk in blocks do
          let btoks := AuditHelpers.extractIdentTokens blk
          for bad in forbiddenAttrTokens do
            if btoks.contains bad then
              violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe / implemented_by / extern / csimp)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED DUAL-TIER AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 1 ({computableDefs.length} computable defs strictly in {allowedComputable}, computable & safe), Tier 2 ({auditedTheorems.length} principal theorems strictly in {allowedTheorems}, safe), Tier 3 ({leanFiles.size} exported .lean files clean of compiler overrides & unsafe)."
