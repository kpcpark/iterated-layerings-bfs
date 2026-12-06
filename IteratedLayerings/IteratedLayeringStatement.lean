import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Iterated Layerings and Iterated BFS — Proof-Free Formal Specification

This single proof-free specification module isolates every mathematical definition and
headline theorem statement resolving the open iterated-layering and iterated-BFS questions
from:

- Freddie Illingworth, Nikolai Karol, Chun-Hung Liu, Piotr Micek, Bojan Mohar, Sergey Norin,
  Raphael Steiner, and David R. Wood (`[IKLMMNSW26]`),
  *"Iterated Treewidth"*, `arXiv:2612.04784v1` (`[math.CO, cs.DM]`, 3 Dec 2026;
  DOI `10.48550/arXiv.2612.04784`).

It uses **Mathlib-only imports** and contains **zero** local imports and **zero** proofs
(`theorem`/`lemma`/`example`/`by` count = `0`).

### Rendered Notation Lock (`[IKLMMNSW26]` §1.2)

- `layStarLe` / `layStarEq` encode rendered `lay*_ℓ(G)` (`K_n ↦ 0`, `K_0 ↦ 0`).
- `layLe` / `layEq` encode rendered `lay_ℓ(G)` (`K_n ↦ n`, `K_0 ↦ 0`).
- `bfsStarLe` / `bfsStarEq` encode rendered `bfs*_ℓ(G)` (`K_n ↦ 0`, `K_0 ↦ 0`).
- `bfsLe` / `bfsEq` encode rendered `bfs_ℓ(G)` (`K_n ↦ n`, `K_0 ↦ 0`).

### Open Questions Resolved (`[IKLMMNSW26]`, rendered PDF numbering)

1. **Figure 5 (`fig:tied`):** Both open arrows `lay*_2 → bfs*_2` and `lay_2 → bfs_2`
   are separated negatively (extended simultaneously to all `ℓ ≥ 2` and all `r ≥ 1` via
   `2`-degenerate, `3`-chromatic, high-girth graphs `G(k, ℓ, g)`), accompanied by sharp
   separation thresholds for `lay*_1`, `lay_1`, `lay*_2` (including triangle-free graphs
   and `P_3[K_k]`), and `lay_2`.
2. **Table 2 (`tab:layered`), row `chromatic number χ`:** Both `?` entries (`bfs*_1`, `bfs_1`)
   are unbounded for every fixed `χ ≥ 3` (sharp against Lemma 3.11 for `χ ≤ 2`).
3. **Table 2 (`tab:layered`), row `odd-K_t-minor-free` + exact tightenings:** Both `?` entries
   are resolved to exact maxima `bfs*_1 = t - 2` (`t ≥ 3`) and `bfs_1 = t - 1` (`t ≥ 2`);
   `lay_1` is tightened from `O(t)` to exact `t - 1` (`t ≥ 2`); `K_t`-minor-free `bfs*_1`
   is tightened to exact `t - 2` (`t ≥ 2`); `treewidth k` `bfs*_1` is tightened to exact `k`
   (`k ≥ 0`); and `K_5`-minor-free `bfs*_1 ≤ 3` (which applies to all planar graphs via
   Wagner's theorem) is matched by two `ℤ × ℤ` straight-line planar graphs (`T_3` on 27
   vertices with `tw ≤ 3`, and the octahedral Kleetope on 14 vertices, 36 edges).
4. **Section 3.5, after Lemma 3.16 (`BFS-AvgDeg`):** Exact edge-density supremum
   `sup |E(G)| / |V(G)| = 2^{k - 2}` over nonempty graphs with `lay_2(G) ≤ k` (and with
   `lay_2(G) = k`) for every `k ≥ 2`, with strict inequality `|E(G)| < 2^{k - 2} |V(G)|`
   and companion tightenings of Lemma 3.17 (general `ω` and triangle-free `2^{k - 1}`) plus
   exact `lay*_2(K_{2^m, N}) = m + 1` (sharpening Lemma 6.3) and exact `bfs*_2(K_{a, b})`.
5. **Table 2 (`tab:layered`), row `n-vertex graphs` + non-heredity companion:** Exact
   `max_{|V(G)|=n} bfs*_1(G) = ⌊(n - 1) / 2⌋` for all `n ≥ 1` (attained by split-cocktail
   graphs `K_{2^{(b)}, 1^{(a)}}`), plus unbounded single-vertex non-heredity jumps for
   `bfs*_1`, `bfs*_2`, and `bfs_1` (contrasting with Lemmas 2.9 and 2.11).

### Prior-Art Attribution & Open Boundaries

- **Kawarabayashi, Wood, and Yip (`[KWY26]`, `arXiv:2611.11205v2`, Nov 2026):**
  *Independence number and odd dominating models*. Introduces red-dominating clique models
  `had_rd(G)` (Section 5) and proves the BFS parity-colored spanning-tree lifting bound
  `had_rd(G[L_i]) ≤ had_rd(G) - 1` (Section 5, Proposition 22, adapting Wagner 1964), as
  well as singleton-color alignment (footnotes 3 and 5) and the odd-cycle bipartite
  characterization `had_od(G) ≤ 2 ↔ bipartite` (footnote 4). All three upper-bound
  ingredients in Theorem 3 are explicitly credited to `[KWY26]`; our contribution is
  combining them to resolve `[IKLMMNSW26]`'s Table 2 entries, sharpening `lay_1` and
  `bfs*_1` across the minor/treewidth rows, and supplying the matching exact lower bounds.
- **Planar upper-bound boundary:** The upper bound is stated for `K_5`-minor-free graphs
  (`¬ HasCliqueModel G 5 → bfsStarLe G 1 3 ∧ bfsLe G 1 4`), invoking classical Wagner's
  theorem in prose for `planar ⊆ K_5-minor-free`, while formalizing exact integer
  straight-line planar embeddings (`IsStraightLinePlanar`) for both lower-bound witnesses.
- **Open boundaries preserved:** `lay_2(G) = 3` vs `bfs_2`, triangle-free `lay*_2(G) = 2`
  vs `bfs*_2`, minimum constant `lay_ℓ` for `ℓ ≥ 3`, exponential edge density for `bfs_2`,
  optimal growth rate in `|V(G)|` at fixed `χ = 3` or `lay_2 ≤ 4`, exact `bfs*_1` maximum
  for pathwidth `k ≥ 3` (lowered here to `≤ k`), and whether `bfs_1 ≤ bfs_2 ≤ ...` holds.
-/

namespace IteratedLayerings

open Finset

/-! ### 1. Layerings, BFS Distance, and Pure Inductive `ParamLe` (`[IKLMMNSW26]` §1.2) -/

/-- `S` induces a clique in `G`: every pair of distinct vertices in `S` is adjacent. -/
def IsCliqueOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

/-- `layer : V → ℕ` is a valid graph layering on the induced subgraph `G[S]`:
    every edge inside `S` spans at most one layer step (`|layer u - layer v| ≤ 1`). -/
def IsLayeringOn {V : Type*} (G : SimpleGraph V) (S : Finset V) (layer : V → ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1

/-- The `ℓ`-layer window `S ∩ (V_i ∪ ... ∪ V_{i + ℓ - 1})` for index `i : ℕ`,
    matching `[IKLMMNSW26]` §1.2 (`max_{i ≥ 0}`). -/
def windowSet {V : Type*} (S : Finset V) (layer : V → ℕ) (ℓ i : ℕ) : Finset V :=
  S.filter fun v => i ≤ layer v ∧ layer v < i + ℓ

/-- Total wrapper for BFS graph distance from `r` to `v` inside the induced subgraph `G[S]`,
    returning `0` outside `S × S`. -/
noncomputable def bfsLayerOn {V : Type*} (G : SimpleGraph V) (S : Finset V) (r v : V) : ℕ :=
  open Classical in
  if h : r ∈ S ∧ v ∈ S then
    (G.induce (S : Set V)).dist ⟨r, h.1⟩ ⟨v, h.2⟩
  else
    0

/-- Vertex `Finset` of a connected component `C` of the induced subgraph `G[S]`. -/
noncomputable def compFinset {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (C : (G.induce (S : Set V)).ConnectedComponent) : Finset V :=
  open Classical in
  S.filter fun v => ∃ h : v ∈ S, (G.induce (S : Set V)).connectedComponentMk ⟨v, h⟩ = C

/-- Single-step closure rules for the four iterated layering parameters of `[IKLMMNSW26]`
    §1.2 on induced subgraphs `G[S]`:
    - `starred = true,  bfsOnly = false` : `lay*_ℓ(G[S]) ≤ k`
    - `starred = false, bfsOnly = false` : `lay_ℓ(G[S]) ≤ k`
    - `starred = true,  bfsOnly = true`  : `bfs*_ℓ(G[S]) ≤ k`
    - `starred = false, bfsOnly = true`  : `bfs_ℓ(G[S]) ≤ k`

    Window indices range over `∀ i : ℕ` strictly verbatim per `[IKLMMNSW26]` §1.2, and
    the empty graph has parameter `0`. -/
inductive ParamStep {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (ℓ : ℕ) (starred bfsOnly : Bool)
    (R : Finset V → ℕ → Prop) : Finset V → ℕ → Prop
  | empty (k : ℕ) :
      ParamStep G ℓ starred bfsOnly R ∅ k
  | clique (S : Finset V) (hS : S.Nonempty) (hcl : IsCliqueOn G S) (k : ℕ)
      (hk : (if starred then 0 else S.card) ≤ k) :
      ParamStep G ℓ starred bfsOnly R S k
  | disconn (S : Finset V) (hS : S.Nonempty) (hnc : ¬ (G.induce (S : Set V)).Connected)
      (k : ℕ)
      (hc : ∀ C : (G.induce (S : Set V)).ConnectedComponent,
        R (compFinset G S C) k) :
      ParamStep G ℓ starred bfsOnly R S k
  | del (S : Finset V) (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S)
      (r : V) (hr : r ∈ S) (k : ℕ)
      (hsub : R (S.erase r) k) :
      ParamStep G ℓ starred bfsOnly R S (k + 1)
  | lay (S : Finset V) (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S)
      (layer : V → ℕ) (hlay : IsLayeringOn G S layer)
      (hprop : ∀ i : ℕ, (windowSet S layer ℓ i).card < S.card)
      (hbfs : bfsOnly = true → ∃ r ∈ S, ∀ v ∈ S, layer v = bfsLayerOn G S r v)
      (k : ℕ)
      (hw : ∀ i : ℕ, R (windowSet S layer ℓ i) k) :
      ParamStep G ℓ starred bfsOnly R S (k + 1)

/-- Pure inductive upper-bound relation `f_ℓ(G[S]) ≤ k`, presented as the impredicative
    (Knaster–Tarski) least fixed point of the five `ParamStep` rules (`empty`, `clique`,
    `disconn`, `del`, `lay`). Proved equivalent to the recursive `Prop` inductive predicate
    and to the exact `Nat.find`-based `ℕ`-valued parameter `paramVal` in `IteratedLayeringDefs.lean`. -/
def ParamLe {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (ℓ : ℕ) (starred bfsOnly : Bool) (S : Finset V) (k : ℕ) : Prop :=
  ∀ R : Finset V → ℕ → Prop,
    (∀ T m, ParamStep G ℓ starred bfsOnly R T m → R T m) → R S k

/-- `lay*_ℓ(G) ≤ k`. -/
def layStarLe {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  ParamLe G ℓ true false Finset.univ k

/-- `lay_ℓ(G) ≤ k`. -/
def layLe {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  ParamLe G ℓ false false Finset.univ k

/-- `bfs*_ℓ(G) ≤ k`. -/
def bfsStarLe {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  ParamLe G ℓ true true Finset.univ k

/-- `bfs_ℓ(G) ≤ k`. -/
def bfsLe {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  ParamLe G ℓ false true Finset.univ k

/-- Exact equality `lay*_ℓ(G) = k` (anti-vacuous: `≤ k` and not `≤ k - 1`). -/
def layStarEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  layStarLe G ℓ k ∧ (k = 0 ∨ ¬ layStarLe G ℓ (k - 1))

/-- Exact equality `lay_ℓ(G) = k` (anti-vacuous: `≤ k` and not `≤ k - 1`). -/
def layEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  layLe G ℓ k ∧ (k = 0 ∨ ¬ layLe G ℓ (k - 1))

/-- Exact equality `bfs*_ℓ(G) = k` (anti-vacuous: `≤ k` and not `≤ k - 1`). -/
def bfsStarEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  bfsStarLe G ℓ k ∧ (k = 0 ∨ ¬ bfsStarLe G ℓ (k - 1))

/-- Exact equality `bfs_ℓ(G) = k` (anti-vacuous: `≤ k` and not `≤ k - 1`). -/
def bfsEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k : ℕ) : Prop :=
  bfsLe G ℓ k ∧ (k = 0 ∨ ¬ bfsLe G ℓ (k - 1))

/-! ### 2. Graph-Class Predicates and Exact Integer Planarity -/

/-- `K_t`-model (equivalently `K_t` is a minor of `G`): `t` pairwise vertex-disjoint
    nonempty tree subgraphs with at least one edge between every distinct pair. -/
def HasCliqueModel {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ T : Fin t → G.Subgraph,
    (∀ α, (T α).verts.Nonempty ∧ (T α).coe.IsTree) ∧
    (∀ α β, α ≠ β → Disjoint (T α).verts (T β).verts) ∧
    (∀ α β, α ≠ β → ∃ u ∈ (T α).verts, ∃ v ∈ (T β).verts, G.Adj u v)

/-- Ordered dominating `K_t`-model: each branch tree `T α` dominates every later branch
    tree `T β` (`α < β`). -/
def HasDomCliqueModel {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ T : Fin t → G.Subgraph,
    (∀ α, (T α).verts.Nonempty ∧ (T α).coe.IsTree) ∧
    (∀ α β, α ≠ β → Disjoint (T α).verts (T β).verts) ∧
    (∀ α β, α < β → ∀ v ∈ (T β).verts, ∃ u ∈ (T α).verts, G.Adj u v)

/-- Odd `K_t`-model (equivalently `K_t` is an odd minor of `G`): a `K_t`-model equipped
    with a `2`-coloring `σ : V → Bool` that is bichromatic on every **tree** edge
    `(T α).Adj u v` (allowing monochromatic non-tree chords) and admits a monochromatic
    linking edge between every distinct pair of branch trees. -/
def HasOddCliqueModel {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (T : Fin t → G.Subgraph) (σ : V → Bool),
    (∀ α, (T α).verts.Nonempty ∧ (T α).coe.IsTree) ∧
    (∀ α β, α ≠ β → Disjoint (T α).verts (T β).verts) ∧
    (∀ α u v, (T α).Adj u v → σ u ≠ σ v) ∧
    (∀ α β, α ≠ β → ∃ u ∈ (T α).verts, ∃ v ∈ (T β).verts, G.Adj u v ∧ σ u = σ v)

/-- Ordered odd dominating `K_t`-model (`[KWY26]`). -/
def HasOddDomCliqueModel {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (T : Fin t → G.Subgraph) (σ : V → Bool),
    (∀ α, (T α).verts.Nonempty ∧ (T α).coe.IsTree) ∧
    (∀ α β, α ≠ β → Disjoint (T α).verts (T β).verts) ∧
    (∀ α u v, (T α).Adj u v → σ u ≠ σ v) ∧
    (∀ α β, α ≠ β → ∃ u ∈ (T α).verts, ∃ v ∈ (T β).verts, G.Adj u v ∧ σ u = σ v) ∧
    (∀ α β, α < β → ∀ v ∈ (T β).verts, ∃ u ∈ (T α).verts, G.Adj u v)

/-- Red-dominating `K_t`-model (`had_rd(G) ≥ t`, `[KWY26]` Section 5): an odd `K_t`-model
    where every branch tree contains a red (`true`) vertex and each `T α` dominates every
    vertex of every later `T β` (`α < β`) via a red vertex in `T α`. -/
def HasRedDomCliqueModel {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (T : Fin t → G.Subgraph) (σ : V → Bool),
    (∀ α, (T α).verts.Nonempty ∧ (T α).coe.IsTree) ∧
    (∀ α β, α ≠ β → Disjoint (T α).verts (T β).verts) ∧
    (∀ α u v, (T α).Adj u v → σ u ≠ σ v) ∧
    (∀ α, ∃ v ∈ (T α).verts, σ v = true) ∧
    (∀ α β, α < β → ∀ v ∈ (T β).verts, ∃ u ∈ (T α).verts, σ u = true ∧ G.Adj u v)

/-- Treewidth at most `k` via a nonempty finite tree decomposition `(T, B)` on `Fin m`
    whose vertex-indexed subtrees are connected (and nonempty) and bags have size `≤ k + 1`. -/
def HasTreewidthLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (T : SimpleGraph (Fin m)),
    T.IsTree ∧
    ∃ B : Fin m → Finset V,
      (∀ v, ∃ x, v ∈ B x) ∧
      (∀ u v, G.Adj u v → ∃ x, u ∈ B x ∧ v ∈ B x) ∧
      (∀ v, (T.induce {x : Fin m | v ∈ B x}).Connected) ∧
      (∀ x, (B x).card ≤ k + 1)

/-- `d`-degeneracy via a vertex peeling ordering `σ : V ≃ Fin |V|` with forward degree `≤ d`. -/
def IsDegenerate {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  open Classical in
  ∃ σ : V ≃ Fin (Fintype.card V),
    ∀ v : V, (Finset.univ.filter fun w => G.Adj v w ∧ (σ v).val < (σ w).val).card ≤ d

/-- Proper `c`-colorability (`χ(G) ≤ c`). -/
def IsColorable {V : Type*} (G : SimpleGraph V) (c : ℕ) : Prop :=
  Nonempty (G.Coloring (Fin c))

/-- Bipartiteness (`χ(G) ≤ 2`). -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  IsColorable G 2

/-- Girth at least `m`: every cycle in `G` has length `≥ m`. -/
def HasGirthAtLeast {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → m ≤ p.length

/-- Triangle-freeness (`ω(G) ≤ 2`). -/
def IsTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  G.CliqueFree 3

/-- Clique number at most `ω`: every clique in `G` has cardinality `≤ ω`. -/
def HasCliqueNumLe {V : Type*} (G : SimpleGraph V) (ω : ℕ) : Prop :=
  ∀ S : Finset V, IsCliqueOn G S → S.card ≤ ω

/-- Number of undirected edges `|E(G)|` of a finite simple graph `G`. -/
noncomputable def edgeCard {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open Classical in G.edgeFinset.card

/-- 2D signed cross product `(b - a) × (c - a)` in `ℤ`. -/
def orient2D (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- 2D dot product `(b - a) · (c - a)` in `ℤ`. -/
def dot2D (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)

/-- Exact `ℤ` closed-segment membership: `p` lies on the closed segment `[a, b]` in `ℝ²`. -/
def onClosedSeg (a b p : ℤ × ℤ) : Prop :=
  orient2D a b p = 0 ∧
  min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
  min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2

/-- Exact `ℤ` closed-segment intersection test for `[a, b]` and `[c, d]` in `ℝ²`. -/
def segsIntersect (a b c d : ℤ × ℤ) : Prop :=
  (orient2D a b c * orient2D a b d < 0 ∧ orient2D c d a * orient2D c d b < 0) ∨
  onClosedSeg a b c ∨ onClosedSeg a b d ∨ onClosedSeg c d a ∨ onClosedSeg c d b

/-- Exact straight-line planar drawing on `ℤ × ℤ`:
    injective placement, no non-incident vertex on an edge, no overlapping incident edges,
    and disjoint closed segments for vertex-disjoint edges. -/
def IsStraightLinePlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ pos : V → ℤ × ℤ,
    Function.Injective pos ∧
    (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → ¬ onClosedSeg (pos u) (pos v) (pos w)) ∧
    (∀ w a b, G.Adj w a → G.Adj w b → a ≠ b →
      orient2D (pos w) (pos a) (pos b) ≠ 0 ∨ dot2D (pos w) (pos a) (pos b) < 0) ∧
    (∀ u v x y, G.Adj u v → G.Adj x y →
      u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      ¬ segsIntersect (pos u) (pos v) (pos x) (pos y))

/-- Density set `{ |E(G)| / |V(G)| : |V(G)| > 0, lay_2(G) ≤ k }` in `ℝ`. -/
def lay2DensitySet (k : ℕ) : Set ℝ :=
  {q : ℝ | ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)),
    layLe G 2 k ∧ q = (edgeCard G : ℝ) / (n : ℝ)}

/-- Exact-value density set `{ |E(G)| / |V(G)| : |V(G)| > 0, lay_2(G) = k }` in `ℝ`. -/
def lay2ExactDensitySet (k : ℕ) : Set ℝ :=
  {q : ℝ | ∃ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)),
    layEq G 2 k ∧ q = (edgeCard G : ℝ) / (n : ℝ)}

/-- Path graph `P_n` on `Fin n` with edges `{i, i + 1}`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j : Fin n => i.val + 1 = j.val

/-! ### 3. Headline Theorem Specifications (`: Prop`, Proved in `Master.lean`) -/

/-- Foundational properties of `ParamLe` (`[IKLMMNSW26]` Obs. 1.2, Lemmas 1.4, 2.8, 3.11,
    3.12, 7.1, totality, monotonicity, and isomorphism invariance). -/
def BasicsSpec.{u} : Prop :=
  (∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) (st bfs : Bool)
      (S : Finset V) (k k' : ℕ),
    ParamLe G ℓ st bfs S k → k ≤ k' → ParamLe G ℓ st bfs S k') ∧
  (∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) (st bfs : Bool) (S : Finset V),
    ∃ k ≤ S.card, ParamLe G ℓ st bfs S k) ∧
  (∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) (st bfs : Bool)
      (S : Finset V) (r : V) (k : ℕ),
    ParamLe G ℓ st bfs (S.erase r) k → ParamLe G ℓ st bfs S (k + 1)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ k ω : ℕ),
    (layLe G ℓ k → layStarLe G ℓ k) ∧
    (bfsLe G ℓ k → bfsStarLe G ℓ k) ∧
    (bfsStarLe G ℓ k → layStarLe G ℓ k) ∧
    (bfsLe G ℓ k → layLe G ℓ k) ∧
    (HasCliqueNumLe G ω → layStarLe G ℓ k → layLe G ℓ (k + ω)) ∧
    (HasCliqueNumLe G ω → bfsStarLe G ℓ k → bfsLe G ℓ (k + ω))) ∧
  (∀ {V W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (ℓ : ℕ) (st bfs : Bool) (k : ℕ),
    Nonempty (G ≃g H) →
    (ParamLe G ℓ st bfs Finset.univ k ↔ ParamLe H ℓ st bfs Finset.univ k)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsBipartite G → bfsStarLe G 1 1 ∧ bfsLe G 1 2) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : ℕ),
    IsColorable G c → layLe G 1 c) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ),
    1 ≤ ℓ → G.IsAcyclic → bfsStarLe G ℓ ℓ ∧ bfsLe G ℓ (ℓ + 1))

/-- **Main Theorem 1 Specification** (Figure 5 `fig:tied` both `?` arrows, all-`ℓ`
    high-girth `2`-degenerate `3`-chromatic simultaneous separation, and sharp
    separation thresholds for `lay*_1`, `lay_1`, `lay*_2`, `lay_2`). -/
def MainTheorem1Spec.{u} : Prop :=
  (∀ ℓ ≥ 2, ∀ k ≥ 1, ∀ g ≥ 2,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ IsDegenerate G 2 ∧ IsColorable G 3 ∧ ¬ IsColorable G 2 ∧
      IsTriangleFree G ∧ HasGirthAtLeast G (2 * g + 1) ∧
      layStarLe G ℓ (ℓ + 1) ∧ layLe G ℓ (ℓ + 2) ∧
      ∀ r ≥ 1, ¬ bfsStarLe G r (k - 1) ∧ ¬ bfsLe G r k) ∧
  (∀ k ≥ 1,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      layStarLe G 2 3 ∧ layLe G 2 4 ∧ ¬ bfsStarLe G 2 (k - 1) ∧ ¬ bfsLe G 2 k) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ),
    1 ≤ ℓ → (layStarLe G ℓ 0 ↔ bfsStarLe G ℓ 0)) ∧
  (∀ m ≥ 1,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), layStarEq G 1 1 ∧ bfsStarEq G 1 m) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    layLe G 1 2 → ∀ k, layLe G 1 k ↔ bfsLe G 1 k) ∧
  (∀ k ≥ 2, ∀ g ≥ 2,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      layEq G 1 3 ∧ IsDegenerate G 2 ∧ IsColorable G 3 ∧ ¬ IsColorable G 2 ∧
      HasGirthAtLeast G (2 * g + 1) ∧ ¬ bfsStarLe G 1 (k - 1) ∧ ¬ bfsLe G 1 k) ∧
  (∀ k ≥ 1,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), layStarEq G 2 1 ∧ bfsStarEq G 2 k) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsTriangleFree G → layStarLe G 2 1 → ∀ k, layStarLe G 2 k ↔ bfsStarLe G 2 k) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    layLe G 2 2 → ∀ k, layLe G 2 k ↔ bfsLe G 2 k)

/-- **Main Theorem 2 Specification** (Table 2 `tab:layered`, row `chromatic number χ`,
    resolving both `?` entries `bfs*_1` and `bfs_1`). -/
def MainTheorem2Spec.{u} : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsColorable G 2 → bfsStarLe G 1 1 ∧ bfsLe G 1 2) ∧
  (∀ c ≥ 3, ∀ k ≥ 1,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsColorable G c ∧ ¬ IsColorable G (c - 1) ∧
      ¬ bfsStarLe G 1 (k - 1) ∧ ¬ bfsLe G 1 k)

/-- **Main Theorem 3 Specification** (Table 2 `tab:layered`, resolving both `?` entries for
    `odd-K_t-minor-free`, tightening `odd-K_t-minor-free` `lay_1` from `O(t)` to exact `t - 1`,
    and determining exact `bfs*_1` maxima for `K_t`-minor-free, `treewidth k`, and planar
    graphs; upper-bound lifting credits `[KWY26]` Sec. 5 Prop. 22 & footnotes 3–5). -/
def MainTheorem3Spec.{u} : Prop :=
  (∀ {V : Type u} (G : SimpleGraph V) (t : ℕ),
    (HasRedDomCliqueModel G t → HasOddDomCliqueModel G t) ∧
    (HasOddDomCliqueModel G t → HasOddCliqueModel G t) ∧
    (HasOddDomCliqueModel G t → HasDomCliqueModel G t) ∧
    (HasOddCliqueModel G t → HasCliqueModel G t) ∧
    (HasDomCliqueModel G t → HasCliqueModel G t)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ),
    2 ≤ t → ¬ HasRedDomCliqueModel G t →
      bfsStarLe G 1 (t - 2) ∧ bfsLe G 1 (t - 1) ∧ layLe G 1 (t - 1)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ),
    2 ≤ t → ¬ HasOddCliqueModel G t →
      bfsStarLe G 1 (t - 2) ∧ bfsLe G 1 (t - 1) ∧ layLe G 1 (t - 1)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ),
    2 ≤ t → ¬ HasCliqueModel G t →
      bfsStarLe G 1 (t - 2) ∧ bfsLe G 1 (t - 1) ∧ layLe G 1 (t - 1)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    HasTreewidthLe G k → ¬ HasCliqueModel G (k + 2) ∧ bfsStarLe G 1 k ∧ bfsLe G 1 (k + 1)) ∧
  (∀ t ≥ 3, ∀ g ≥ 2,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ HasOddCliqueModel G t ∧ HasGirthAtLeast G (2 * g + 1) ∧ IsDegenerate G 2 ∧
      bfsStarEq G 1 (t - 2) ∧ bfsEq G 1 (t - 1)) ∧
  (∀ t ≥ 2,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ HasOddCliqueModel G t ∧ layEq G 1 (t - 1) ∧ bfsEq G 1 (t - 1)) ∧
  (∀ k : ℕ,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      HasTreewidthLe G k ∧ ¬ HasCliqueModel G (k + 2) ∧
      bfsStarEq G 1 k ∧ bfsEq G 1 (k + 1)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ¬ HasCliqueModel G 5 → bfsStarLe G 1 3 ∧ bfsLe G 1 4) ∧
  (∃ G : SimpleGraph (Fin 27),
    IsStraightLinePlanar G ∧ HasTreewidthLe G 3 ∧ ¬ HasCliqueModel G 5 ∧
    bfsStarEq G 1 3 ∧ bfsEq G 1 4) ∧
  (∃ G : SimpleGraph (Fin 14),
    IsStraightLinePlanar G ∧ edgeCard G = 36 ∧
    bfsStarEq G 1 3 ∧ bfsEq G 1 4)

/-- **Main Theorem 4 Specification** (`[IKLMMNSW26]` §3.5 open question after Lemma 3.16
    `BFS-AvgDeg`: exact edge-density supremum `2^{k - 2}`, companion Lemma 3.17 tightenings,
    exact `lay*_2(K_{2^m, N}) = m + 1`, and exact `bfs*_2(K_{a, b})`). -/
def MainTheorem4Spec.{u} : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    layLe G 2 1 → edgeCard G = 0) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    Nonempty V → 2 ≤ k → layLe G 2 k → edgeCard G < 2 ^ (k - 2) * Fintype.card V) ∧
  (∀ k ≥ 2, ∀ N ≥ 1,
    ∃ G : SimpleGraph (Fin (2 ^ (k - 2) + N)),
      IsBipartite G ∧ edgeCard G = 2 ^ (k - 2) * N ∧
      layLe G 2 k ∧ (2 ^ (k - 2) ≤ N → layEq G 2 k)) ∧
  (∀ k ≥ 2,
    IsLUB (lay2DensitySet k) ((2 ^ (k - 2) : ℕ) : ℝ) ∧
    sSup (lay2DensitySet k) = ((2 ^ (k - 2) : ℕ) : ℝ) ∧
    IsLUB (lay2ExactDensitySet k) ((2 ^ (k - 2) : ℕ) : ℝ) ∧
    sSup (lay2ExactDensitySet k) = ((2 ^ (k - 2) : ℕ) : ℝ)) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ω k : ℕ),
    Nonempty V → HasCliqueNumLe G ω → layStarLe G 2 k →
      2 * edgeCard G < 2 ^ k * ω * Fintype.card V) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    Nonempty V → IsTriangleFree G → 1 ≤ k → layStarLe G 2 k →
      edgeCard G < 2 ^ (k - 1) * Fintype.card V) ∧
  (∀ m ≥ 1, ∀ N ≥ 2 ^ m,
    ∃ G : SimpleGraph (Fin (2 ^ m + N)),
      IsBipartite G ∧ edgeCard G = 2 ^ m * N ∧ layStarEq G 2 (m + 1)) ∧
  (∀ a ≥ 1, ∀ b ≥ 1,
    ∃ G : SimpleGraph (Fin (a + b)),
      IsBipartite G ∧ edgeCard G = a * b ∧
      bfsStarEq G 2 (if max a b ≤ 1 then 0 else min a b))

/-- **Main Theorem 5 & Companion Proposition 6 Specification** (Table 2 `tab:layered`,
    exact `n`-vertex maximum `bfs*_1 = ⌊(n - 1) / 2⌋`, plus unbounded single-vertex
    non-heredity for `bfs*_1`, `bfs*_2`, and `bfs_1`). -/
def MainTheorem5Spec.{u} : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    bfsStarLe G 1 ((Fintype.card V - 1) / 2)) ∧
  (∀ n ≥ 1,
    ∃ G : SimpleGraph (Fin n), bfsStarEq G 1 ((n - 1) / 2)) ∧
  (∀ a b : ℕ,
    ∃ G : SimpleGraph (Fin (2 * b + a)),
      bfsStarEq G 1 (if b = 0 then 0 else if a = 0 then b - 1 else b)) ∧
  (∀ m ≥ 1,
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)),
      bfsStarEq G 1 1 ∧
      ParamLe G 1 true true (Finset.univ.erase v) m ∧
      ¬ ParamLe G 1 true true (Finset.univ.erase v) (m - 1)) ∧
  (∀ k ≥ 1,
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)),
      bfsStarEq G 2 1 ∧
      ParamLe G 2 true true (Finset.univ.erase v) k ∧
      ¬ ParamLe G 2 true true (Finset.univ.erase v) (k - 1)) ∧
  (∀ a ≥ 1, ∀ b ≥ 1,
    ∃ (G : SimpleGraph (Fin (a + b + 1))) (v : Fin (a + b + 1)),
      bfsEq G 1 (1 + max a b) ∧
      ParamLe G 1 false true (Finset.univ.erase v) (a + b) ∧
      ¬ ParamLe G 1 false true (Finset.univ.erase v) (a + b - 1))

/-- Anti-vacuity witness specification ruling out degenerate base definitions. -/
def NonVacuitySpec : Prop :=
  (layStarEq (⊥ : SimpleGraph (Fin 0)) 1 0 ∧ layEq (⊥ : SimpleGraph (Fin 0)) 1 0 ∧
    bfsStarEq (⊥ : SimpleGraph (Fin 0)) 1 0 ∧ bfsEq (⊥ : SimpleGraph (Fin 0)) 1 0) ∧
  (layStarEq (⊤ : SimpleGraph (Fin 3)) 2 0 ∧ layEq (⊤ : SimpleGraph (Fin 3)) 2 3 ∧
    bfsStarEq (⊤ : SimpleGraph (Fin 3)) 2 0 ∧ bfsEq (⊤ : SimpleGraph (Fin 3)) 2 3) ∧
  (layStarEq (pathGraph 3) 1 1 ∧ layEq (pathGraph 3) 1 2 ∧
    bfsStarEq (pathGraph 3) 1 1 ∧ bfsEq (pathGraph 3) 1 2) ∧
  (HasRedDomCliqueModel (⊤ : SimpleGraph (Fin 3)) 3 ∧
    ¬ HasRedDomCliqueModel (pathGraph 3) 3) ∧
  (HasTreewidthLe (pathGraph 3) 1 ∧ ¬ HasCliqueModel (pathGraph 3) 3) ∧
  (IsStraightLinePlanar (pathGraph 3) ∧ HasCliqueModel (⊤ : SimpleGraph (Fin 5)) 5)

/-- Complete top-level specification proved by `Master.lean`. -/
def IteratedLayeringMasterSpec.{u} : Prop :=
  BasicsSpec.{u} ∧
  MainTheorem1Spec.{u} ∧
  MainTheorem2Spec.{u} ∧
  MainTheorem3Spec.{u} ∧
  MainTheorem4Spec.{u} ∧
  MainTheorem5Spec.{u} ∧
  NonVacuitySpec

end IteratedLayerings
