# Exact Separations, Odd-Minor Maxima, and Edge-Density Thresholds for Iterated Layerings and Iterated BFS

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: IteratedLayeringStatement.lean (522 lines)](https://img.shields.io/badge/Human%20Audit-IteratedLayeringStatement.lean%20(522%20lines)-blueviolet)](IteratedLayerings/IteratedLayeringStatement.lean)
[![Verify CI](https://github.com/kpcpark/iterated-layerings-bfs/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/iterated-layerings-bfs/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24901386.svg)](https://doi.org/10.5281/zenodo.24901386)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified from first principles in **Lean 4.36.0 + Mathlib4** (`10,866` acyclic lines across `9` strictly acyclic modules plus `17`-line thin barrel `IteratedLayerings.lean` = `10,883` total lines in independent namespace `IteratedLayerings`, `322` source theorems, `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` non-module-system warnings, dual-tier fail-closed `Lean.collectAxioms` guard checking all `25` computable planar, certificate, and formula helpers strictly inside `[propext, Quot.sound]` with `!Lean.isNoncomputable && !info.isUnsafe`, `92` principal theorems strictly inside `[propext, Classical.choice, Quot.sound]`, zero compiler-override or `unsafe` declarations, and required sequential `lake env leanchecker` `.olean` replay) paired with a **proof-free human-auditable specification [`IteratedLayerings/IteratedLayeringStatement.lean`](IteratedLayerings/IteratedLayeringStatement.lean) (`522` lines, Mathlib-only imports; mapped 1:1 to `[IKLMMNSW26]` in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, an exact **pure Python 3.10+ standard-library** verification suite (`10/10` exact integer/rational checks, `8/8` `pytest` passing, `max_abs_error = 0`), and a self-contained full-proof manuscript (`paper/Main.tex`).

> **Exact Separations, Odd-Minor Maxima, and Edge-Density Thresholds for Iterated Layerings and Iterated BFS**
> Yoon-Jong Lee (2026)
> Building on Freddie Illingworth, Nikolai Karol, Chun-Hung Liu, Piotr Micek, Bojan Mohar, Sergey Norin, Raphael Steiner, and David R. Wood (`[IKLMMNSW26]`), *Iterated Treewidth*, [`arXiv:2612.04784v1`](https://arxiv.org/abs/2612.04784) (`DOI: 10.48550/arXiv.2612.04784`; rendered PDF numbering). Upper-bound lifting for odd-minor-free graphs explicitly credits Ken-ichi Kawarabayashi, David R. Wood, and Chun-Ying Yip (`[KWY26]`, *Independence number and odd dominating models*, [`arXiv:2611.11205v2`](https://arxiv.org/abs/2611.11205), Section 5 `had_rd`, Proposition 22, and footnotes 3–5).

- **Repository:** [`kpcpark/iterated-layerings-bfs`](https://github.com/kpcpark/iterated-layerings-bfs)
- **Zenodo Archive (Concept DOI — all versions):** [`10.5281/zenodo.24901386`](https://doi.org/10.5281/zenodo.24901386)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.24901387`](https://doi.org/10.5281/zenodo.24901387)

---

## What a Human Must Check

To audit specification fidelity without reading `10,344` lines of downstream proof scripts, inspect the single proof-free specification file **[`IteratedLayerings/IteratedLayeringStatement.lean`](IteratedLayerings/IteratedLayeringStatement.lean)** (`522` lines) alongside the line-by-line map and three-column boundary table in **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)**:

1. **Zero proof code & Mathlib-only imports:** `IteratedLayerings/IteratedLayeringStatement.lean` imports only `11` standard Mathlib modules (lines `1–11`; zero local proof imports, zero `theorem`/`lemma`/`example`/`by`/`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`).
2. **Primary-source fidelity (`[IKLMMNSW26]` rendered PDF numbering & notation):** Encodes `lay*_ℓ` (`layStarLe`/`layStarEq`, $`K_n \mapsto 0`$), `lay_ℓ` (`layLe`/`layEq`, $`K_n \mapsto n`$), `bfs*_ℓ` (`bfsStarLe`/`bfsStarEq`, $`K_n \mapsto 0`$), and `bfs_ℓ` (`bfsLe`/`bfsEq`, $`K_n \mapsto n`$), all with $`K_0 \mapsto 0`$, using the exact `∀ i : ℕ` (`max_{i ≥ 0}`) window convention of `[IKLMMNSW26]` §1.2, via the pure Knaster–Tarski least fixed point `ParamLe` (proved equivalent to `Nat.find`-based `paramVal` in `IteratedLayeringDefs.lean`). Also defines `HasCliqueModel`, `HasDomCliqueModel`, `HasOddCliqueModel` (bichromatic on tree edges only), `HasOddDomCliqueModel`, `HasRedDomCliqueModel` (`[KWY26]` §5), `HasTreewidthLe` (`Fin m` universe-pinned), exact `ℤ × ℤ` straight-line planarity `IsStraightLinePlanar` (including non-incident vertex exclusion), `lay2DensitySet`, `lay2ExactDensitySet`, and all `7` headline `Prop`s bundled as `IteratedLayeringMasterSpec`.
3. **Direct named extremal family identities (`named_family_identities`):** Because `IteratedLayeringStatement.lean` isolates specifications via existential witness quantifiers (`∃ G, ...`), `IteratedLayerings/Master.lean` additionally exports `named_family_identities`, locking exact graph-level identities for $`K_{2^{k-2}, N}`$, $`K_{2^m, N}`$, $`K_{a, b}`$, and $`K_{2^{(b)}, 1^{(a)}}`$.
4. **Dual-tier fail-closed kernel, computability & compiler-override guard (`scripts/check_axioms.lean`):**
   - Locks compile-time definitional equality between `IteratedLayerings.iteratedLayeringMaster_proved` and all `7` headline `Prop`s in `IteratedLayeringStatement.lean`, plus explicit `∀` unfolding of `named_family_identities`.
   - **Tier 1 (choice-free computable helpers):** verifies that all `25` computable planar, certificate, and formula definitions (`orient2D`, `dot2D`, `onClosedSegB`, `segsIntersectB`, `incOkB`, `edgePairOkB`, `checkPlanarEdgesB`, `t3Edges`, `t3Pos`, `koEdges`, `koPos`, `koAdj`, `koBfsAux`, `koBfsLayers`, `layerDepth`, `checkBfsAux`, `checkBfsCert`, `hasP3MaskB`, `isLevel1B`, `koLevel2CertB`, `allPairsB`, `splitCocktailBfsStar`, `sepM`, `sepR`, `sepD`) depend strictly on `{propext, Quot.sound}` (**zero `Classical.choice`**) and satisfy `!Lean.isNoncomputable && !info.isUnsafe`.
   - **Tier 2 (principal theorems):** verifies `92` principal theorems across all `8` proof modules strictly inside `{propext, Classical.choice, Quot.sound}` with `!info.isUnsafe`.
   - **Tier 3 (compiler-override & `unsafe` ban):** blocks `unsafe`, `implemented_by`, `csimp`, and `@[extern]` across all `10` exported `.lean` files (enforced in both `scripts/check_axioms.lean` and `.github/workflows/verify.yml`), followed by required sequential `lake env leanchecker -v` `.olean` replay (`timeout-minutes: 90`).

---

## 1. Main Theorems Resolved & Explicit Attribution

Building on `[IKLMMNSW26]` (`arXiv:2612.04784v1`), we resolve **all `6/6` open `?` entries** in Figure 5 and Table 2, settle the **explicit §3.5 open edge-density question after Lemma 3.16**, and sharpen **6 additional rows of Table 2** (5 exact maxima plus a tighter pathwidth upper bound):

| Exhibit in `[IKLMMNSW26]` (Rendered PDF) | Prior Status | Verified Result | Primary Lean Theorem |
| :--- | :---: | :--- | :--- |
| **Figure 5:** $`\mathrm{lay}^*_2 \to \mathrm{bfs}^*_2`$ | `?` | Separated ($`\forall \ell \ge 2, r \ge 1`$, $`\mathrm{lay}^*_\ell \le \ell + 1`$) | `mainTheorem1Spec_proved` |
| **Figure 5:** $`\mathrm{lay}_2 \to \mathrm{bfs}_2`$ | `?` | Separated ($`\forall \ell \ge 2, r \ge 1`$, $`\mathrm{lay}_\ell \le \ell + 2`$) | `mainTheorem1Spec_proved` |
| **Table 2:** chromatic number $`\chi`$ (`bfs*_1`, `bfs_1`) | `?`, `?` | $`\chi \le 2`$: `(1, 2)` · $`\chi \ge 3`$: unbounded | `mainTheorem2Spec_proved` |
| **Table 2:** $`\text{odd-}K_t`$ minor-free (`bfs*_1`, `bfs_1`) | `?`, `?` | Exact $`t - 2`$ ($`t \ge 3`$), $`t - 1`$ ($`t \ge 2`$) | `mainTheorem3Spec_proved` |
| **Table 2:** $`\text{odd-}K_t`$ minor-free (`lay_1`) | $`O(t)`$ | Exact $`t - 1`$ ($`t \ge 2`$) | `mainTheorem3Spec_proved` |
| **Table 2:** $`K_t`$-minor-free (`bfs*_1`) | $`\le t - 1`$ | Exact $`t - 2`$ ($`t \ge 2`$) | `mainTheorem3Spec_proved` |
| **Table 2:** treewidth $`k`$ (`bfs*_1`) | $`\le k + 1`$ | Exact $`k`$ ($`k \ge 0`$, witnessed by $`T_k`$) | `tkGraph_bfs_exact` |
| **Table 2:** pathwidth $`k`$ (`bfs*_1`) | $`\le k + 1`$ | $`\le k`$ *(prose via $`\mathrm{tw} \le \mathrm{pw}`$; tight $`k \le 2`$)* | Prose (§1.2 below) |
| **Table 2:** planar (`bfs*_1`) | $`\le 4`$ | Exact `3` *(upper bound via Wagner 1937 prose)* | `t3Fin_planar`, `ko_bfs_exact` |
| **Table 2:** $`n`$-vertex graphs (`bfs*_1`) | $`\Omega(\log n)`$ | Exact $`\lfloor (n - 1) / 2 \rfloor`$ ($`\forall n \ge 1`$) | `mainTheorem5Spec_proved` |
| **§3.5 Lemma 3.16 open Q (`lay_2`)** | Open | Strict $`\lvert E \rvert < 2^{k-2}\lvert V \rvert`$, exact $`\sup = 2^{k-2}`$ | `lay2Density_lub_and_sSup` |

### 1.1 Summary of Results
1. **Master Lower-Bound Engine (`HubBlockLowerBound`, `IteratedLayeringHubEngine.lean`):** For any $`k`$-robust hub $`(J, a)`$ ($`k \ge 2`$), ray depth $`D \ge 1`$, and connected non-complete graph $`H`$, the hub-block graph $`J \bowtie_D H`$ satisfies $`\mathrm{bfs}^*_r \ge \min(k, 1 + \mathrm{bfs}^*_r(H))`$ and $`\mathrm{bfs}_r \ge \min(k + 1, 1 + \mathrm{bfs}_r(H))`$ simultaneously for every $`r \ge 1`$, via the additive invariant $`\min \le \lvert X \rvert + f(C_X)`$ and exact distance potential $`\mathrm{dist}_{C_X}(r, x) = d + \varphi(x)`$.
2. **Main Theorems 1 & 2 (`IteratedLayeringThresholds.lean`, `IteratedLayeringSeparation.lean`):** The recursive family $`G(k, \ell, g)`$ (`sepGraph`) built from subdivided complete bipartite hubs $`K_{k-1,k}^{(m)}`$ ($`m = 2\max(\ell, g)`$ even, $`L = m + 1`$ odd) is connected, 2-degenerate, triangle-free, of exact chromatic number 3 (for $`k \ge 2`$), and of girth at least $`2g + 1`$, admits a forest-window $`\ell`$-layering giving $`\mathrm{lay}^*_\ell \le \ell + 1, \mathrm{lay}_\ell \le \ell + 2`$, and satisfies $`\mathrm{bfs}^*_r \ge k, \mathrm{bfs}_r \ge k + 1`$ for all $`r \ge 1`$. Sharp separation thresholds are proved for `lay*_1` ($`K_{2^{(m)}, 1}`$), `lay_1` ($`\le 2`$ vs. `3`), `lay*_2` ($`P_3[K_k]`$ vs. triangle-free $`\le 1`$), and `lay_2` ($`\le 2`$ vs. $`\le 4`$). Taking $`G(\max(k,2), 2, 2) \sqcup K_c`$ resolves both `?` entries for fixed $`\chi = c \ge 3`$.
3. **Main Theorem 3 (`IteratedLayeringPlanarWitnesses.lean`, `IteratedLayeringOddMinors.lean`):** Explicitly crediting **`[KWY26]` (`arXiv:2611.11205v2`, Section 5 `had_rd`, Proposition 22, and footnotes 3–5)** for all three upper-bound ingredients (red-dominating BFS spanning-tree lifting, alternating odd-cycle bipartite characterization, and singleton-color alignment), we verify that every graph with no red-dominating $`K_t`$-model ($`t \ge 2`$) satisfies $`\mathrm{bfs}^*_1 \le t - 2`$ and $`\mathrm{lay}_1 \le \mathrm{bfs}_1 \le t - 1`$. Matching exact lower bounds are established by $`G(t - 2, 2, g)`$ ($`\text{odd-}K_t`$ minor-free), $`K_{t-1}`$, $`T_k`$ ($`T_0 = K_1, T_1 = P_3, T_k = K_k \bowtie_1 T_{k-1}`$), and two straight-line planar `ℤ × ℤ` witnesses: $`T_3`$ (`27` vertices, `60` edges, $`\mathrm{tw} \le 3`$) and the octahedral Kleetope (`14` vertices, `36` edges).
4. **Main Theorem 4 (`IteratedLayeringDensityAndExtremal.lean`):** For every nonempty graph, $`\mathrm{lay}_2 \le 1 \implies \lvert E \rvert = 0`$ and $`\mathrm{lay}_2 \le k`$ ($`k \ge 2`$) $`\implies \lvert E \rvert < 2^{k-2}\lvert V \rvert`$, with matching supremum $`2^{k-2}`$ (both `IsLUB` and `sSup` over both $`\mathrm{lay}_2 \le k`$ and $`\mathrm{lay}_2 = k`$) realized by halving layerings of $`K_{2^{k-2}, N}`$. Companion Lemma 3.17 tightenings yield $`2\lvert E \rvert < 2^k \omega \lvert V \rvert`$ in general, $`\lvert E \rvert < 2^{k-1}\lvert V \rvert`$ for triangle-free graphs ($`k \ge 1`$), exact $`\mathrm{lay}^*_2(K_{2^m, N}) = m + 1`$ ($`m \ge 1, N \ge 2^m`$, sharpening Lemma 6.3), and exact $`\mathrm{bfs}^*_2(K_{a,b}) = \min(a,b)`$ for $`\max(a,b) \ge 2`$.
5. **Main Theorem 5 & Proposition 6 (`IteratedLayeringDensityAndExtremal.lean`):** Proves $`\mathrm{bfs}^*_1(G) \le \lfloor (n - 1) / 2 \rfloor`$ for all $`n`$-vertex graphs, attained for every $`n \ge 1`$ by split-cocktail graphs $`K_{2^{(b)}, 1^{(a)}}`$, plus three unbounded single-vertex non-heredity jump families contrasting with Lemmas 2.9 and 2.11: $`K_{2^{(m)}, 1} + v`$ ($`m \to 1`$), $`P_3[K_k] + v`$ ($`k \to 1`$), and $`K_{a+b} + v`$ ($`a + b \to 1 + \max(a, b)`$).

### 1.2 Explicit Prose-Only Consequences & Open Boundaries
- **Four explicit prose-only deductions (not independently predicated in Lean):** (1) Wagner's theorem (1937) linking our formalized `¬ HasCliqueModel G 5 → bfsStarLe G 1 3 ∧ bfsLe G 1 4` to all planar graphs (both planar witnesses $`T_3`$ and `Kleetope(oct)` *are* formally verified as straight-line planar on `ℤ × ℤ`); (2) pathwidth bound $`\mathrm{bfs}^*_1 \le k`$ via $`\mathrm{tw} \le \mathrm{pw}`$ (tight for $`k = 0, 1, 2`$ via $`K_1, P_3, T_2`$); (3) chordal/interval representation of $`P_3[K_k]`$; (4) base case $`k = 1`$ ($`m = 0`$) triangle-free $`\mathrm{lay}^*_2`$ density supremum `1` via stars $`K_{1, N}`$.
- **Prior art attributed:** `[IKLMMNSW26]` (`arXiv:2612.04784v1`), `[KWY26]` (`arXiv:2611.11205v2`, §5 `had_rd`, Prop. 22, footnotes 3–5), Wagner (1937, 1964), Dujmović–Morin–Wood (*JCTB* 2017), Shahrokhi (2013), Bose et al. (*DMTCS* 2022), Illingworth–Wood (*JGT* 2025), Steiner (*JCTB* 2022, `arXiv:2109.02302`), Kühn–Sauermann–Steiner–Wigderson (2025), Klein–Plotkin–Rao (1993), Baker (1994), and Diestel (2017).
- **Preserved open boundaries (6 items):** (1) sharp threshold at $`\mathrm{lay}_2(G) = 3`$ vs. `bfs_2`, triangle-free $`\mathrm{lay}^*_2 = 2`$, and minimum constant $`\mathrm{lay}_\ell`$ for $`\ell \ge 3`$; (2) whether exponential edge-density dependence is also necessary for `bfs_2`; (3) optimal asymptotic growth rate in $`\lvert V(G) \rvert`$ at fixed $`\chi = 3`$ or $`\mathrm{lay}_2 \le 4`$ (currently $`\Omega(\log n / \log\log n)`$); (4) exact maximum of `bfs*_1` for pathwidth $`k \ge 3`$; (5) other independent problems in `[IKLMMNSW26]` (Conjecture 4.5, planar `ipw ∈ {6, 7}`, Corollary 3.3 constant $`3/2`$, odd `tw`/`pw` tightness of Lemma 7.2, exact $`n`$-vertex leading constants for `lay*_2`/`bfs*_2`); (6) separate natural open question (contrasting with Lemma 2.10 / Corollary 2.12, not printed in `[IKLMMNSW26]`): whether $`\mathrm{bfs}_1 \le \mathrm{bfs}_2 \le \dots`$ holds for all graphs.

---

## 2. Repository Layout

| Path | Lines | Src Thms | Scope |
| :--- | ---: | ---: | :--- |
| [`IteratedLayerings/IteratedLayeringStatement.lean`](IteratedLayerings/IteratedLayeringStatement.lean) | 522 | 0 | **Proof-free** Mathlib-only specification (`7` headline `Prop`s) |
| [`IteratedLayerings/IteratedLayeringDefs.lean`](IteratedLayerings/IteratedLayeringDefs.lean) | 1,358 | 77 | `ParamLeInd`, `Nat.find` `paramVal`, `≃g` invariance, forest bound (Lem. 7.1) |
| [`IteratedLayerings/IteratedLayeringHubEngine.lean`](IteratedLayerings/IteratedLayeringHubEngine.lean) | 817 | 34 | `hubBlock`, potential $`\mathrm{dist} = d + \varphi`$, `HubBlockLowerBound` |
| [`IteratedLayerings/IteratedLayeringThresholds.lean`](IteratedLayerings/IteratedLayeringThresholds.lean) | 1,172 | 22 | Positive thresholds, `splitCocktail`, `p3Blowup` exact formulas |
| [`IteratedLayerings/IteratedLayeringSeparation.lean`](IteratedLayerings/IteratedLayeringSeparation.lean) | 1,780 | 57 | `subdivBip`, `sepGraph`, `sepLam`, **Main Thms 1 & 2** |
| [`IteratedLayerings/IteratedLayeringPlanarWitnesses.lean`](IteratedLayerings/IteratedLayeringPlanarWitnesses.lean) | 989 | 41 | Choice-free `ℤ × ℤ` planar checker, $`T_3`$ (`27v`), `Kleetope(oct)` (`14v`) |
| [`IteratedLayerings/IteratedLayeringOddMinors.lean`](IteratedLayerings/IteratedLayeringOddMinors.lean) | 2,085 | 46 | `[KWY26]` lifting, `tw`, $`T_k`$, odd-minor closure, **Main Thm 3** |
| [`IteratedLayerings/IteratedLayeringDensityAndExtremal.lean`](IteratedLayerings/IteratedLayeringDensityAndExtremal.lean) | 1,902 | 34 | Strict density, `sSup`, $`K_{a,b}`$, Prop. 6, **Main Thms 4 & 5** |
| [`IteratedLayerings/Master.lean`](IteratedLayerings/Master.lean) | 241 | 11 | `iteratedLayeringMaster_proved` & `named_family_identities` |
| [`IteratedLayerings.lean`](IteratedLayerings.lean) | 17 | 0 | Thin barrel re-exporting all `9` acyclic submodules |
| [`scripts/check_axioms.lean`](scripts/check_axioms.lean) | — | — | Dual-tier fail-closed `Lean.collectAxioms`, computability & compiler-override guard |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | — | — | `[IKLMMNSW26]` ↔ `Statement.lean` map & 3-column boundary table |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | — | — | CI (`timeout-minutes: 90`): serial build, override guard, `check_axioms`, `leanchecker`, `pytest` |
| `verify/` | — | — | Pure Python 3.10+ stdlib exact verifier (`10/10` checks, `8/8` `pytest`, `max_abs_error = 0`) |
| `paper/Main.tex` | — | — | Self-contained full-proof manuscript (1:1 with Lean 4 modules + Appendix A coords) |

*(Total standalone Lean 4.36.0 library: `10,866` lines across `9` strictly acyclic modules plus `17`-line thin barrel = `10,883` total lines, `322` source theorems in namespace `IteratedLayerings`.)*

---

## 3. Quick Reproduction

### Lean 4.36.0 Kernel, Dual-Tier Axiom Audit & `.olean` Replay
Requires [elan / Lean 4.36.0](https://github.com/leanprover/elan) matching `lean-toolchain` and pinned Mathlib4 (`lake-manifest.json`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):
```bash
lake exe cache get
for mod in \
  IteratedLayerings.IteratedLayeringStatement \
  IteratedLayerings.IteratedLayeringDefs \
  IteratedLayerings.IteratedLayeringHubEngine \
  IteratedLayerings.IteratedLayeringThresholds \
  IteratedLayerings.IteratedLayeringSeparation \
  IteratedLayerings.IteratedLayeringPlanarWitnesses \
  IteratedLayerings.IteratedLayeringOddMinors \
  IteratedLayerings.IteratedLayeringDensityAndExtremal \
  IteratedLayerings.Master; do
  lake build "$mod"
done
lake build
lake env lean scripts/check_axioms.lean
for mod in \
  IteratedLayerings.IteratedLayeringStatement \
  IteratedLayerings.IteratedLayeringDefs \
  IteratedLayerings.IteratedLayeringHubEngine \
  IteratedLayerings.IteratedLayeringThresholds \
  IteratedLayerings.IteratedLayeringSeparation \
  IteratedLayerings.IteratedLayeringPlanarWitnesses \
  IteratedLayerings.IteratedLayeringOddMinors \
  IteratedLayerings.IteratedLayeringDensityAndExtremal \
  IteratedLayerings.Master; do
  lake env leanchecker -v "$mod"
done
```

### Exact Python Verification Suite (Pure Standard Library)
Requires **Python 3.10+ standard library only** (zero external runtime dependencies; see `verify/requirements.txt`; `pytest` is used solely to run `verify/test_repro.py`). Uses 100% exact integer and `fractions.Fraction` arithmetic (`max_abs_error = 0`, ~3.4 s):
```bash
python verify/run_verify.py
pytest verify/test_repro.py -v
```

### Manuscript (`paper/Main.tex`)
```bash
cd paper && pdflatex Main.tex && pdflatex Main.tex
```

---

## AI-Assistance and Methodology Disclosure

Proof exploration, exact integer/rational verification coding in Python, Lean 4.36.0 + Mathlib4 formalization, and manuscript drafting were predominantly AI-assisted using **Google Antigravity** under the author's direction. The human author directed problem selection, soundness constraints (proof-free `Statement.lean` isolation, choice-free computable planar certificate checkers, dual-tier axiom and compiler-override checks), line-by-line formal-statement auditing against the rendered PDF of `[IKLMMNSW26]`, prior-art attribution (notably `[KWY26]`), and honest open-boundary preservation. While the Lean 4.36.0 kernel checks every derivation step, verifying that the formal definitions match the intended semantics of `[IKLMMNSW26]` remains open to human review.

## License

Released under the [MIT License](LICENSE).
