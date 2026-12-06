# Human Reviewer Audit Guide (`REVIEW_GUIDE.md`)

This guide explains **what a human mathematician or referee needs to check** to verify that our Lean 4.36.0 + Mathlib4 formalization faithfully resolves the open iterated-layering and iterated-BFS questions from:

> Freddie Illingworth, Nikolai Karol, Chun-Hung Liu, Piotr Micek, Bojan Mohar, Sergey Norin, Raphael Steiner, and David R. Wood (`[IKLMMNSW26]`),
> *"Iterated Treewidth"*,
> `arXiv:2612.04784v1` (`[math.CO, cs.DM]`, submitted 3 December 2026; PDF dated 4 December 2026),
> DOI `10.48550/arXiv.2612.04784`.

With explicit prior/concurrent technique attribution for all three upper-bound ingredients of Theorem 3 to:

> Ken-ichi Kawarabayashi, David R. Wood, and Chun-Ying Yip (`[KWY26]`),
> *"Independence number and odd dominating models"*,
> `arXiv:2611.11205v2` (`[math.CO]`, v1 8 November 2026, v2 10 November 2026): Section 5 (`had_rd(G)`), Section 5 Proposition 22 (BFS parity-2-colored spanning-tree lifting), footnotes 3 and 5 (singleton-color alignment), and footnote 4 (alternating odd-cycle bipartite characterization).

> **Rendered Notation & Numbering Lock (`[IKLMMNSW26]`):** All theorem, lemma, table, and figure numbers match the **authoritative rendered PDF** (`article [section]`): Table 1, Table 2 (containing `4` visible `?` entries), Observation 1.2, Lemmas 1.3–1.4, 2.8–2.11, Corollary 2.12, Lemmas 3.11–3.17 (explicit open question after Lemma 3.16 in Section 3.5), **Figure 5** (containing `2` visible `?` arrows: $\mathrm{lay}^*_2 \to \mathrm{bfs}^*_2$ and $\mathrm{lay}_2 \to \mathrm{bfs}_2$), Lemmas 6.3–6.5, 7.1, 8.3, and Theorem 8.5. Furthermore, our Lean identifiers (`layStar`, `lay`, `bfsStar`, `bfs`) follow the **rendered PDF notation** strictly:
> - `layStar` / $\mathrm{lay}^*_\ell$ maps $K_n \mapsto 0$ and $K_0 \mapsto 0$;
> - `lay` / $\mathrm{lay}_\ell$ maps $K_n \mapsto n$ and $K_0 \mapsto 0$;
> - `bfsStar` / $\mathrm{bfs}^*_\ell$ maps $K_n \mapsto 0$ and $K_0 \mapsto 0$;
> - `bfs` / $\mathrm{bfs}_\ell$ maps $K_n \mapsto n$ and $K_0 \mapsto 0$.

---

## 1. Two-Step Verification Architecture (1–2 Punch)

1. **Deterministic Machine Verification (Lean 4.36.0 + Dual-Tier Fail-Closed Guard + `.olean` Replay):**
   All `8` proof modules (`IteratedLayeringDefs`, `IteratedLayeringHubEngine`, `IteratedLayeringThresholds`, `IteratedLayeringSeparation`, `IteratedLayeringPlanarWitnesses`, `IteratedLayeringOddMinors`, `IteratedLayeringDensityAndExtremal`, and `Master`) re-exported alongside `IteratedLayeringStatement` by the `17`-line thin barrel `IteratedLayerings.lean` compile strictly serially against pinned Mathlib4 (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, and `0` non-module-system warnings:
   - **Dual-tier fail-closed audit (`scripts/check_axioms.lean`):**
     - *Compile-time specification locks (`StatementLocks`):* proves definitional equality between `IteratedLayerings.iteratedLayeringMaster_proved` and all `7` headline `Prop`s in `IteratedLayerings/IteratedLayeringStatement.lean`, plus explicit `∀` unfolding of `IteratedLayerings.named_family_identities` (direct graph-level equalities for $K_{2^{k-2}, N}$, $K_{2^m, N}$, $K_{a,b}$, and $K_{2^{(b)}, 1^{(a)}}$).
     - *Tier 1 (Computable planar, certificate, and formula helpers — strictly choice-free):* checks `25` computable definitions (`orient2D`, `dot2D`, `splitCocktailBfsStar`, `sepM`, `sepR`, `sepD`, and all `19` planar straight-line & octahedral Kleetope certificate helpers in `IteratedLayeringPlanarWitnesses.lean`) via `Lean.collectAxioms` against `{propext, Quot.sound}` (**rejecting `Classical.choice`**), together with `!Lean.isNoncomputable env decl` and `!info.isUnsafe`.
     - *Tier 2 (Principal theorems — standard allowlist):* checks `92` principal theorems across all `8` proof modules against `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`.
     - *Tier 3 (Compiler-override & `unsafe` source guard):* strips comments, string literals, and character literals across `IteratedLayerings.lean` and all `9` `.lean` files in `IteratedLayerings/` and fails closed on any `unsafe`, `implemented_by`, `csimp`, or `extern` attribute, or any unclosed comment/string/attribute bracket (independently duplicated in `.github/workflows/verify.yml`).
   - **Independent `.olean` kernel replay (`.github/workflows/verify.yml`, `timeout-minutes: 90`):** builds all `9` leaf modules strictly serially in topological order, executes the compiler-override source guard and `lake env lean scripts/check_axioms.lean`, and runs the toolchain-bundled `lake env leanchecker -v` sequentially on every leaf module as a required check.

2. **Human-Auditable Specification (`IteratedLayerings/IteratedLayeringStatement.lean`, `522` lines, proof-free):**
   You do **not** need to read the `10,344` lines of downstream proof code to verify that the formal definitions and theorems match `[IKLMMNSW26]`. Every definition, graph-class predicate, exact integer planarity check, density set, and all `7` headline propositions are isolated in:
   - [`IteratedLayerings/IteratedLayeringStatement.lean`](IteratedLayerings/IteratedLayeringStatement.lean) (`522` lines)
   - Imports **only** `11` standard Mathlib modules (lines `1–11`) — zero local proof imports.
   - Contains **zero** `theorem`, `lemma`, `example`, `by`, `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` tokens (`0` kernel theorems, `54` kernel declarations).

---

## 2. Primary Source ↔ `IteratedLayeringStatement.lean` Line-by-Line Map

| Rendered PDF Item (`[IKLMMNSW26]` · `[KWY26]`) | `Statement.lean` Lines | Lean Identifier(s) & Fidelity Notes |
| :--- | :---: | :--- |
| **Mathlib-only imports** | `L1–L11` | `SimpleGraph.{Acyclic,Basic,Clique,Coloring.Vertex,Connectivity.Connected,Finite,Metric,Subgraph}`, `Finset.Card`, `Fintype.Card`, `Real.Basic` |
| **§1.2 Clique, layering, `max_{i ≥ 0}` window, BFS dist** | `L89–L115` | `IsCliqueOn`, `IsLayeringOn`, `windowSet` (`∀ i : ℕ`), `bfsLayerOn` (total wrapper returning `0` outside `S × S`), `compFinset` |
| **§1.2 `lay*_ℓ, lay_ℓ, bfs*_ℓ, bfs_ℓ` (`K_0 ↦ 0`)** | `L126–L190` | 5-constructor `ParamStep` + Knaster–Tarski least fixed point `ParamLe`; `layStarLe..bfsLe`; anti-vacuous `layStarEq..bfsEq` (`≤ k ∧ (k = 0 ∨ ¬ ≤ k - 1)`) |
| **§8 Clique & odd-clique models; `[KWY26]` §5 `had_rd`** | `L196–L239` | `HasCliqueModel`, `HasDomCliqueModel`, `HasOddCliqueModel` (bichromatic on **tree** edges only), `HasOddDomCliqueModel`, `HasRedDomCliqueModel` |
| **§1 Treewidth, degeneracy, colorability, girth, clique num** | `L243–L280` | `HasTreewidthLe` (`Fin m` universe-pinned, nonempty connected vertex-subtrees), `IsDegenerate`, `IsColorable`, `IsBipartite`, `HasGirthAtLeast`, `IsTriangleFree`, `HasCliqueNumLe`, `edgeCard` |
| **Exact `ℤ × ℤ` straight-line planarity** | `L283–L312` | `orient2D`, `dot2D`, `onClosedSeg`, `segsIntersect`, `IsStraightLinePlanar` (includes non-incident vertex-off-edge exclusion) |
| **§3.5 Density sets & path graph $`P_n`$** | `L315–L326` | `lay2DensitySet`, `lay2ExactDensitySet` (in `ℝ`), `pathGraph` |
| **Headline Prop 1 (Obs. 1.2, Lemmas 1.4, 2.8, 3.11–3.12, 7.1)** | `L332–L357` | `BasicsSpec`: monotonicity, totality (`≤ S.card`), `DeleteOne`, parameter comparisons, `≃g` invariance, bipartite, colorable, forest bounds |
| **Headline Prop 2 (Fig. 5 both `?` arrows & thresholds)** | `L362–L387` | `MainTheorem1Spec`: all-`ℓ ≥ 2`, all-`r ≥ 1` simultaneous separation (`G(max k 2, ℓ, g)`) + sharp thresholds (`lay*_1`, `lay_1`, `lay*_2` incl. triangle-free, `lay_2`) |
| **Headline Prop 3 (Table 2 `chromatic number χ` both `?`)** | `L391–L397` | `MainTheorem2Spec`: `χ ≤ 2` upper bound vs. `∀ c ≥ 3, k ≥ 1` exact `χ = c` with `bfs*_1 ≥ k, bfs_1 ≥ k + 1` |
| **Headline Prop 4 (Table 2 `odd-K_t`, `K_t`, `tw`, planar)** | `L403–L439` | `MainTheorem3Spec`: model hierarchy, `¬HasRedDom` upper bound (`[KWY26]`), `odd-K_t` exact `t - 2`/`t - 1`/`t - 1`, `tw k` exact `k`, `¬K_5 → ≤ 3`, `27v` & `14v` planar witnesses |
| **Headline Prop 5 (§3.5 Lemma 3.16 open Q, Lem. 3.17, 6.3)** | `L444–L470` | `MainTheorem4Spec`: strict `|E| < 2^{k-2}|V|`, `IsLUB`/`sSup = 2^{k-2}`, general `ω`, triangle-free `2^{k-1}`, `lay*_2(K_{2^m,N}) = m + 1`, `bfs*_2(K_{a,b})` |
| **Headline Prop 6 (Table 2 `n-vertex` & Prop. 6)** | `L475–L497` | `MainTheorem5Spec`: exact `⌊(n-1)/2⌋`, split-cocktail closed form, 3 unbounded single-vertex non-heredity families |
| **Headline Prop 7 (Anti-vacuity witnesses)** | `L500–L510` | `NonVacuitySpec`: `K_0`, `K_3`, `P_3`, `had_rd` on `K_3` vs `P_3`, `tw(P_3) ≤ 1`, straight-line planarity of `P_3` & `K_5`-model in `K_5` |
| **Bundled Master Target** | `L513–L520` | `IteratedLayeringMasterSpec` — proved verbatim by `iteratedLayeringMaster_proved` in `Master.lean` |

---

## 3. Master Three-Column Boundary & Notation Sheet (Locked Before `paper/Main.tex`)

Every notation choice, formula, intermediate bound, and side condition in `paper/Main.tex` matches the exact Lean 4 term listed below.

| Mathematical Symbol / Statement (`Main.tex`) | Lean Identifier (`Module`) | Exact Bound / Formula / Side-Conditions |
| :--- | :--- | :--- |
| Layering $`\lambda : V \to \mathbb{N}`$ on $`G[S]`$ | `IsLayeringOn` (`Statement`) | $`\forall u, v \in S,\; uv \in E \implies \lvert \lambda(u) - \lambda(v) \rvert \le 1`$ (encoded as $\lambda(u) \le \lambda(v)+1 \land \lambda(v) \le \lambda(u)+1$) |
| $`\ell`$-layer window $`W_i(S, \lambda, \ell)`$ | `windowSet` (`Statement`) | $`\{v \in S : i \le \lambda(v) < i + \ell\}`$ indexed over **`∀ i : ℕ`** (`max_{i ≥ 0}` verbatim `[IKLMMNSW26]` §1.2) |
| Total BFS distance $`\operatorname{dist}_{G[S]}(r, v)`$ | `bfsLayerOn` (`Statement`) | `if h : r ∈ S ∧ v ∈ S then (G.induce S).dist ⟨r,h.1⟩ ⟨v,h.2⟩ else 0` |
| Inductive relation $`f_\ell(G[S]) \le k`$ | `ParamStep`, `ParamLe` (`Statement`) | Knaster–Tarski least fixed point; proved equivalent to `ParamLeInd` and `paramVal ≤ k` via `Nat.find` (`Defs`) |
| Exact equality $`f_\ell(G) = k`$ | `layStarEq`, `layEq`, `bfsStarEq`, `bfsEq` (`Statement`) | $`f_\ell(G) \le k \land (k = 0 \lor \neg(f_\ell(G) \le k - 1))`$; empty graph $`K_0 \mapsto 0`$; complete $`K_n \mapsto 0`$ (starred) or $`n`$ (unstarred) |
| Forest upper bound (`Lemma 7.1`) | `bfs_acyclic` (`Defs`) | Requires $`\ell \ge 1`$, $`G`$ acyclic: $`\mathrm{bfs}^*_\ell(G) \le \ell \land \mathrm{bfs}_\ell(G) \le \ell + 1`$ |
| $`k`$-robust hub $`(J, a)`$ | `IsKRobust` (`HubEngine`) | $`a : \mathrm{Fin}\,k \to V(J)`$ injective; $`\forall Y \subseteq V(J),\; \lvert Y \rvert \le k - 2 \implies`$ surviving $`a_i \notin Y`$ lie in one component of $`J - Y`$ |
| Hub-block graph $`J \bowtie_D H`$ | `hubBlock`, `HubVert` (`HubEngine`) | $`V(J) \oplus (\mathrm{Fin}\,k \times V(H) \times \mathrm{Fin}\,D)`$; uniform for $`D = 1`$ and $`D \ge 2`$ |
| Distance potential on intact $`B_{i^*}`$ | `hubBlock_dist_eq` (`HubEngine`) | For $`r \in C_X \setminus B_{i^*}`$: $`\operatorname{dist}_{C_X}(r, x) = \operatorname{dist}_{C_X}(r, a_{i^*}) + \varphi(x)`$ where $`\varphi(a_{i^*}) = 0`$, $`\varphi(i^*, u, s) = s + 1`$ |
| Master lower-bound invariant | `hubBlock_paramLe_inv_on`, `hubBlock_bfsStar_ge`, `hubBlock_bfs_ge` (`HubEngine`) | $`k \ge 2, D \ge 1, \ell \ge 1`$, $`H`$ connected non-complete, $`\lvert X \rvert \le k - 2`$: additive $`\min(k, 1 + \mathrm{bfs}^*_\ell(H)) \le \lvert X \rvert + \mathrm{bfs}^*_\ell(C_X)`$ and $`\min(k + 1, 1 + \mathrm{bfs}_\ell(H)) \le \lvert X \rvert + \mathrm{bfs}_\ell(C_X)`$ |
| Recursive separation family $`G(k, \ell, g)`$ | `sepGraph`, `sepM`, `sepR`, `sepD`, `sepLam` (`Separation`) | $`G(0) = G(1) = P_3`$; $`m = 2\max(\ell, g)`$, odd $`L = m + 1`$, $`R_{k+2} = L + \ell + R_{k+1}`$, $`D = \max(R_{k+1} + \ell, g)`$; $`G(k+2) = K_{k+1,k+2}^{(m)} \bowtie_D G(k+1)`$ |
| All-$`\ell`$ simultaneous separation | `sepGraph_lay_le`, `sepGraph_bfs_ge`, `mainTheorem1Spec_proved` (`Separation`) | $`\ell \ge 2, k \ge 1, g \ge 2`$: using $`G(\max(k,2), \ell, g)`$, connected, $`2`$-degenerate, $`\chi = 3`$, triangle-free, girth $`\ge 2g + 1`$, $`\mathrm{lay}^*_\ell \le \ell + 1`$, $`\mathrm{lay}_\ell \le \ell + 2`$, and $`\forall r \ge 1,\; \mathrm{bfs}^*_r \ge k \land \mathrm{bfs}_r \ge k + 1`$ |
| Sharp thresholds (`lay*_1`, `lay_1`, `lay*_2`, `lay_2`) | `paramLe_star_zero_iff`, `lay_one_le_two_to_bfs`, `lay_two_le_two_to_bfs`, `layStar_two_le_one_tf_to_bfs` (`Thresholds`) | $`\mathrm{lay}^*_\ell = 0 \iff \mathrm{bfs}^*_\ell = 0`$ ($`\ell \ge 1`$); $`\mathrm{lay}_1 \le 2 \implies \mathrm{bfs}_1 = \mathrm{lay}_1`$; $`\mathrm{lay}_2 \le 2 \implies \mathrm{bfs}_2 = \mathrm{lay}_2`$; triangle-free $`\mathrm{lay}^*_2 \le 1 \implies \mathrm{bfs}^*_2 = \mathrm{lay}^*_2`$ |
| Blowup $`P_3[K_a, K_b, K_c]`$ | `p3Blowup`, `p3Blowup_bfsStarEq`, `p3Blowup_layStar_two_eq` (`Thresholds`) | $`\mathrm{bfs}^*_2(P_3[K_a, K_b, K_c]) = \min(a,b,c)`$ ($`a,b,c \ge 1`$, else $`0`$); $`\mathrm{lay}^*_2(P_3[K_k]) = 1`$ ($`k \ge 1`$) |
| Split-cocktail $`K_{2^{(b)}, 1^{(a)}}`$ | `splitCocktail`, `splitCocktailBfsStar`, `splitCocktail_bfsStarEq`, `splitCocktail_layStar_one_eq` (`Thresholds`) | $`2b + a`$ vertices; $`\mathrm{bfs}^*_1 = 0`$ if $`b = 0`$, $`b - 1`$ if $`a = 0`$, else $`b`$; $`\mathrm{lay}^*_1(K_{2^{(m)}, 1}) = 1`$ ($`m \ge 1`$) |
| Exact $`\chi = c`$ unbounded `bfs_1` | `mainTheorem2Spec_proved` (`Separation`) | $`c \ge 3, k \ge 1`$: `graphDisjUnion (sepGraph (max k 2) 2 2) K_c` uniformly for all $`c \ge 3`$, exact $`\chi = c`$, $`\mathrm{bfs}^*_1 \ge k`$, $`\mathrm{bfs}_1 \ge k + 1`$ |
| Red-dominating $`K_t`$-model lifting (`[KWY26]`) | `redDom_bfs_lift`, `oddClique_singleton_align`, `bfs_le_of_not_redDom` (`OddMinors`) | $`t \ge 2`$: $`\neg\mathrm{HasRedDomCliqueModel}\;G\;t \implies \mathrm{bfs}^*_1 \le t - 2 \land \mathrm{bfs}_1 \le t - 1 \land \mathrm{lay}_1 \le t - 1`$ |
| Odd-minor-free exact lower bounds | `sepGraph_not_oddCliqueModel`, `mainTheorem3Spec_proved` (`OddMinors`) | $`t \ge 3, g \ge 2`$: `sepGraph (t - 2) 2 g` is `odd-K_t`-minor-free, girth $`\ge 2g + 1`$, $`2`$-degenerate, exact $`\mathrm{bfs}^*_1 = t - 2, \mathrm{bfs}_1 = t - 1`$; $`t \ge 2`$: $`K_{t-1}`$ gives exact $`\mathrm{lay}_1 = \mathrm{bfs}_1 = t - 1`$ |
| Treewidth-$`k`$ family $`T_k`$ | `tkGraph`, `tkGraph_treewidth`, `tkGraph_bfs_exact` (`OddMinors`) | $`T_0 = K_1, T_1 = P_3, T_{k+2} = K_{k+2} \bowtie_1 T_{k+1}`$; $`\mathrm{tw}(T_k) \le k`$, $`\neg K_{k+2}`$-minor, exact $`\mathrm{bfs}^*_1(T_k) = k, \mathrm{bfs}_1(T_k) = k + 1`$ |
| Planar witnesses $`T_3`$ (`27v`) & `Kleetope(oct)` (`14v`) | `t3Fin_planar`, `tk3_iso_t3Fin_exists`, `ko_planar`, `ko_edgeCard`, `ko_bfs_exact` (`PlanarWitnesses`, `OddMinors`) | Exact `ℤ × ℤ` straight-line planar embeddings checked by choice-free `checkPlanarEdgesB`; $`T_3`$ (`27v, 60e, tw ≤ 3`) and `Kleetope(oct)` (`14v, 36e`) both have exact $`\mathrm{bfs}^*_1 = 3, \mathrm{bfs}_1 = 4`$ |
| Strict `lay_2` density bound & `sSup` | `dirEdgeCard_lt_of_layLe`, `completeBipartite_lay_exact`, `lay2Density_lub_and_sSup` (`DensityAndExtremal`) | $`\mathrm{lay}_2 \le 1 \implies \lvert E \rvert = 0`$; nonempty $`G`$, $`k \ge 2`$, $`\mathrm{lay}_2(G) \le k \implies \lvert E \rvert < 2^{k-2}\lvert V \rvert`$; `IsLUB` & `sSup = 2^{k-2}` on both `lay2DensitySet k` and `lay2ExactDensitySet k` |
| Companion Lemma 3.17 tightenings | `dirEdgeCard_lt_of_layStarLe_omega`, `dirEdgeCard_lt_of_tf_layStarLe`, `completeBipartite_layStar_exact` (`DensityAndExtremal`) | Nonempty $`G`$: general $`2\lvert E \rvert < 2^k \omega \lvert V \rvert`$ ($`k \ge 0`$); triangle-free $`\lvert E \rvert < 2^{k-1}\lvert V \rvert`$ ($`k \ge 1`$); exact $`\mathrm{lay}^*_2(K_{2^m, N}) = m + 1`$ ($`m \ge 1, N \ge 2^m`$) |
| Exact $`\mathrm{bfs}^*_2(K_{a,b})`$ | `completeBipartite_bfsStarEq` (`DensityAndExtremal`) | $`a, b \ge 1`$: $`\mathrm{bfs}^*_2(K_{a,b}) = 0`$ if $`\max(a,b) \le 1`$, else $`\min(a,b)`$ |
| Named family identities bundle | `named_family_identities` (`Master`) | Direct graph-level conjunction for $`K_{2^{k-2}, N}`$, $`K_{2^m, N}`$, $`K_{a,b}`$, and `splitCocktail b a` (complementing existential conjuncts in `Statement.lean`) |
| Exact $`n`$-vertex $`\mathrm{bfs}^*_1`$ & Prop. 6 | `bfsStar_one_le_half_pred_on`, `splitCocktailPlusV_witness`, `p3BlowupPlusV_witness`, `cliquePlusV`, `mainTheorem5Spec_proved` (`DensityAndExtremal`) | $`\mathrm{bfs}^*_1(G) \le \lfloor(n-1)/2\rfloor`$ (tight $`\forall n \ge 1`$); single-vertex drops: $`K_{2^{(m)},1}+v`$ ($`m \to 1`$), $`P_3[K_k]+v`$ ($`k \to 1`$), $`K_{a+b}+v`$ ($`a+b \to 1+\max(a,b)`$ for $`a, b \ge 1`$) |

---

## 4. Subtle Conventions, Explicit Prose-Only Items, and Open Boundaries

### 4.1 Window Indexing (`max_{i ≥ 0}` vs. `full` Windows)
`[IKLMMNSW26]` §1.2 defines windows over **all `i ≥ 0`** (`∀ i : ℕ` in `windowSet` / `ParamStep.lay`, with $V_j = \emptyset$ for $j > \operatorname{ecc}(r)$). Because `bfs_ℓ` and `bfs*_ℓ` are non-hereditary, `max_{i ≥ 0}` (`nat`) can differ from `0 ≤ i ≤ ecc(r) - ℓ + 1` (`full`) on larger graphs — even though the two coincide on all `1,024` 5-vertex graphs (`4,096` checks, `mode_diffs_n5 = 0` in `verify/verify_certs.py`). Our `C1` check verifies the concrete separating witness $P_3[K_2] + v$ (`bfs*_2 = 1`) vs. $P_3[K_2]$ (`bfs*_2 = 2`).
- **Remark on fixed-$\ell$ `full` windows:** For any fixed $\ell \ge 2$, attaching a private pendant path of length $D + \ell - 1$ at each apex $a_i$ inside $B_i$ (labeled monotonically $L+1, \dots, L+D+\ell-1$) preserves $2$-degeneracy, $\chi = 3$, girth $\ge 2g + 1$, `odd-K_t`-minor-freeness, and acyclic $\ell$-layer windows while forcing $\operatorname{ecc}(r) \ge d + D + \ell - 1$, making $i = d + D$ a nonempty full $w$-layer window for all $1 \le w \le \ell$. ($P_3[K_k]$ and $K_{a,b}$ already use the full window $i = 1$.)

### 4.2 Four Explicit Prose-Only Consequences (Not Independently Predicated in Lean)
To ensure full transparency between machine-checked Lean terms and classical prose deductions in `paper/Main.tex`:
1. **Planar upper bound via Wagner's theorem (1937):** Lean proves `¬ HasCliqueModel G 5 → bfsStarLe G 1 3 ∧ bfsLe G 1 4`. Concluding $\mathrm{bfs}^*_1(G) \le 3$ for all planar graphs uses the classical inclusion $\text{planar} \subseteq K_5\text{-minor-free}$ (Wagner 1937) in prose (avoiding formalizing the polygonal Jordan curve theorem). Both lower-bound witnesses $T_3$ (`27v, 60e, tw ≤ 3`) and `Kleetope(oct)` (`14v, 36e`) are formally verified in Lean as `IsStraightLinePlanar` on $\mathbb{Z} \times \mathbb{Z}$.
2. **Pathwidth upper bound (`tw ≤ pw`):** There is no separate `HasPathwidthLe` predicate in `Statement.lean`; the bound $\mathrm{bfs}^*_1(G) \le k$ for graphs of pathwidth $\le k$ (tight for $k = 0, 1, 2$ via a width-$2$ path decomposition of $T_2$) follows in prose from $\operatorname{tw}(G) \le \operatorname{pw}(G)$.
3. **Chordal/interval status of $P_3[K_k]$:** Lean directly proves `p3Blowup_layStar_two_eq` and `p3Blowup_bfsStarEq`; recognizing $P_3[K_k]$ as a chordal interval graph is a trivial one-line interval representation noted in prose.
4. **$k = 1$ ($m = 0$) triangle-free $\mathrm{lay}^*_2$ density supremum $1$:** Lean proves the strict upper bound $\lvert E(G) \rvert < 2^{k-1}\lvert V(G) \rvert$ for all $k \ge 1$ and the matching exact family $K_{2^m, N}$ for all $m \ge 1$ ($k \ge 2$). The remaining base case $k = 1$ ($m = 0$, supremum $1$) is achieved by stars $K_{1, N}$ ($\lvert E \rvert / \lvert V \rvert = N / (N+1) \to 1$), recorded in prose.

### 4.3 Reuse of `sepGraph k 2 g` for `ℓ = 1` Witness Conjuncts
In `MainTheorem1Spec` (`layEq G 1 3`), `MainTheorem2Spec` (chromatic number $c \ge 3$), and `MainTheorem3Spec` (`odd-K_t`-minor-free), Lean instantiates `sepGraph` with $\ell = 2$ (e.g., `sepGraph (t - 2) 2 g`), because the simultaneous lower bound `sepGraph_bfs_ge` applies to **every** $r \ge 1$ (including $r = 1$), while the upper bound $\mathrm{lay}_1 \le 3$ follows directly from $3$-colorability (`lay_one_le_colorable`).

### 4.4 Preserved Open Boundaries (Not Claimed Resolved)
1. Whether $\mathrm{lay}_2(G) = 3$ bounds $\mathrm{bfs}_2(G)$ (we prove $\mathrm{lay}_2 \le 2 \implies \mathrm{bfs}_2 = \mathrm{lay}_2$ and unboundedness at $\mathrm{lay}_2 \le 4$), triangle-free $\mathrm{lay}^*_2(G) = 2$, and the minimum constant $\mathrm{lay}_\ell$ separating $\mathrm{bfs}_\ell$ for $\ell \ge 3$.
2. Whether exponential edge-density dependence is also necessary for $\mathrm{bfs}_2(G)$ (the open question after Lemma 3.16 asks about $\mathrm{lay}_2(G)$, which we resolve completely with exact supremum $2^{k-2}$).
3. Optimal growth rate of $\mathrm{bfs}^*_1$ / $\mathrm{bfs}^*_2$ in $\lvert V(G) \rvert$ at fixed $\chi = 3$ or fixed $\mathrm{lay}_2 \le 4$ (our recursive family $G(k, \ell, g)$ gives $\Omega(\log n / \log\log n)$).
4. Exact maximum of $\mathrm{bfs}^*_1(G)$ for pathwidth $k \ge 3$ (tightened from $\le k + 1$ to $\le k$, tight for $k = 0, 1, 2$).
5. Other independent open problems in `[IKLMMNSW26]`: Conjecture 4.5 ($\mathrm{itw}^* \le \lfloor \Delta/2 \rfloor + 1$ for $\Delta \ge 5$), planar $\mathrm{ipw} \in \{6, 7\}$, Corollary 3.3 constant $3/2$, odd $\mathrm{tw}$/$\mathrm{pw}$ tightness in Lemma 7.2, and exact $n$-vertex leading constants for $\mathrm{lay}^*_2$ and $\mathrm{bfs}^*_2$.
6. Separate natural open question (contrasting with printed Lemma 2.10 $\mathrm{lay}_1 \le \mathrm{lay}_2 \le \dots$ and Corollary 2.12 $\mathrm{lay}^*_1 \le \mathrm{lay}^*_2 \le \dots$, not printed in `[IKLMMNSW26]`): whether $\mathrm{bfs}_1(G) \le \mathrm{bfs}_2(G) \le \dots$ holds for every graph $G$.
