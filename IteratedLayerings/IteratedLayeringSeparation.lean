import IteratedLayerings.IteratedLayeringHubEngine
import IteratedLayerings.IteratedLayeringThresholds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Iterated Layerings — Separations & Chromatic Thresholds (Main Theorems 1 & 2)

This module proves `MainTheorem1Spec` and `MainTheorem2Spec` from
`IteratedLayeringStatement.lean`, resolving:
- **Figure 5 (`fig:tied`, `[IKLMMNSW26]`):** Both open `?` arrows `lay*_2 → bfs*_2` and
  `lay_2 → bfs_2`, generalized simultaneously to all `ℓ ≥ 2` and all `r ≥ 1` via the
  recursive `2`-degenerate, `3`-chromatic, high-girth (`≥ 2g + 1`) family `sepGraph k ℓ g`.
- **Table 2 (`tab:layered`, row `chromatic number χ`):** Both open `?` entries (`bfs*_1`,
  `bfs_1`) are unbounded for every fixed `χ ≥ 3` (sharp against Lemma 3.11 for `χ ≤ 2`).
- **Sharp separation thresholds:** `lay*_1 = 0` vs `1` (`splitCocktail`), `lay_1 ≤ 2` vs `3`
  (`sepGraph`), `lay*_2 = 0` vs `1` (`p3Blowup` `P_3[K_k]`), triangle-free `lay*_2 ≤ 1`,
  and `lay_2 ≤ 2` vs `4`.

Reusable families `subdivBip`, `sepGraph`, `splitCocktail`, `p3Blowup`, and structural
helpers (`cycle_two_neighbors`, `walk_two_color_parity`, `isDegenerate_peel`,
`graphDisjUnion`, isomorphism transport) are exported for downstream Module 6 (with `splitCocktail`/`p3Blowup` from Module 3 also reused in Modules 7–8).
-/

namespace IteratedLayerings

open Finset SimpleGraph

/-! ### 1. Reusable Structural Helpers & Isomorphism Transport -/

section StructuralHelpers

/-- Any cycle vertex has two distinct neighbors belonging to the cycle's support. -/
theorem cycle_two_neighbors {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u u} (hp : p.IsCycle) (hv : v ∈ p.support) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ ∧ w₁ ∈ p.support ∧ w₂ ∈ p.support := by
  let q := p.rotate v hv
  have hq : q.IsCycle := hp.rotate hv
  have hq_mem : ∀ x, x ∈ q.support → x ∈ p.support := fun x hx =>
    (p.mem_support_rotate_iff v hv).mp hx
  match q, hq, hq_mem with
  | .nil, hq, _ => exact absurd hq.three_le_length (by simp)
  | .cons _ .nil, hq, _ => exact absurd hq.three_le_length (by simp)
  | @Walk.cons _ _ _ w₁ _ h₁ r, hq, hq_mem =>
    have hrev_len : r.reverse.length = r.length := r.length_reverse
    have hlen3 : 3 ≤ (Walk.cons h₁ r).length := hq.three_le_length
    cases hrev : r.reverse with
    | nil => simp [hrev] at hrev_len; simp at hlen3; omega
    | @cons _ w₂ _ h₂ r' =>
      have hw₁_ne : w₁ ≠ w₂ := by
        intro heq; subst heq
        have hnd : (Walk.cons h₁ r).support.tail.Nodup := hq.support_nodup
        have hr_eq : r = r'.reverse.concat h₂.symm := by
          have := congrArg Walk.reverse hrev
          rwa [Walk.reverse_reverse, Walk.reverse_cons] at this
        have hsupp : (Walk.cons h₁ r).support.tail = r'.reverse.support ++ [v] := by
          simp [hr_eq, Walk.support_concat]
        rw [hsupp, List.nodup_append] at hnd
        have hhead_nodup : r'.reverse.support.Nodup := hnd.1
        cases hrr : r'.reverse with
        | nil =>
          have hrl : r.length = 1 := by simp [hr_eq, hrr]
          simp at hlen3; omega
        | @cons _ _ _ _ s =>
          rw [hrr] at hhead_nodup
          exact (List.nodup_cons.mp hhead_nodup).1 (Walk.end_mem_support s)
      have hw₂_mem : w₂ ∈ p.support := by
        apply hq_mem w₂
        have : w₂ ∈ r.reverse.support := by rw [hrev]; simp
        rw [Walk.support_reverse, List.mem_reverse] at this
        exact List.mem_cons_of_mem _ this
      exact ⟨w₁, w₂, hw₁_ne, h₁, h₂, hq_mem w₁ (by simp), hw₂_mem⟩

/-- Length of a cycle is at least the cardinality of any `Finset` contained in its support. -/
theorem cycle_length_ge_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) {S : Finset V}
    (hS : ∀ x ∈ S, x ∈ p.support) : S.card ≤ p.length := by
  have hsub : S ⊆ p.support.tail.toFinset := by
    intro x hx; rw [List.mem_toFinset]
    have hxm := hS x hx
    cases p with
    | nil => exact absurd hp.three_le_length (by simp)
    | cons _ r =>
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hxm ⊢
      exact hxm.elim (fun h => h ▸ Walk.end_mem_support r) id
  calc S.card ≤ p.support.tail.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.support.tail.length := List.toFinset_card_le _
    _ = p.length := by simp [Walk.length_support]

/-- In any proper `2`-coloring, walk endpoint colors shift by walk length modulo `2`. -/
theorem walk_two_color_parity {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), (c v).val = ((c u).val + p.length) % 2
  | u, _, .nil => by have := (c u).isLt; simp; omega
  | u, _, .cons (v := w) h r => by
    have ih := walk_two_color_parity c r
    have hne : (c u).val ≠ (c w).val := fun heq => c.valid h (Fin.ext heq)
    have hcu := (c u).isLt; have hcw := (c w).isLt
    simp only [Walk.length_cons]; omega

/-- Any graph admitting a closed walk of odd length is not `2`-colorable. -/
theorem not_colorable_two_of_odd_walk {V : Type*} {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (hodd : p.length % 2 = 1) : ¬ IsColorable G 2 := by
  rintro ⟨c⟩
  have h := walk_two_color_parity c p
  have := (c u).isLt; omega

/-- Pick a color in `Fin 3` distinct from both `a` and `b`. -/
def pickThird (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

theorem pickThird_ne_left (a b : Fin 3) : pickThird a b ≠ a := by
  fin_cases a <;> fin_cases b <;> decide

theorem pickThird_ne_right (a b : Fin 3) : pickThird a b ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Girth `≥ 4` implies triangle-freeness. -/
theorem isTriangleFree_of_girth_ge_four {V : Type*} {G : SimpleGraph V}
    (hg : HasGirthAtLeast G 4) : IsTriangleFree G := by
  classical
  intro S hS
  rw [SimpleGraph.isNClique_iff] at hS
  obtain ⟨hcl, hcard⟩ := hS
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, hSeq⟩ := hcard
  subst hSeq
  have h1 : G.Adj a b := hcl (by simp) (by simp) hab
  have h2 : G.Adj b c := hcl (by simp) (by simp) hbc
  have h3 : G.Adj c a := hcl (by simp) (by simp) hac.symm
  let w : G.Walk a a := .cons h1 (.cons h2 (.cons h3 .nil))
  have htr : w.IsTrail := ⟨by simp [w, hab, hac, hbc, hab.symm, hac.symm]⟩
  have hcir : w.IsCircuit := ⟨htr, by simp [w]⟩
  have hw : w.IsCycle := ⟨hcir, by simp [w, hbc, hab.symm, hac.symm]⟩
  have := hg a w hw; simp [w] at this

/-- Peel a `Finset S` of vertices of total degree `≤ d` ahead of a `d`-degenerate complement. -/
theorem isDegenerate_peel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} (S : Finset V)
    (hS : ∀ v ∈ S, ∀ T : Finset V, (∀ w ∈ T, G.Adj v w) → T.card ≤ d)
    (hSc : IsDegenerate (G.induce {x : V | x ∉ S}) d) :
    IsDegenerate G d := by
  classical
  obtain ⟨σc, hσc⟩ := hSc
  let eS : {x : V // x ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eSplit : V ≃ {x : V // x ∈ S} ⊕ {x : V // x ∉ S} := (Equiv.sumCompl (· ∈ S)).symm
  have hcard : S.card + Fintype.card {x : V // x ∉ S} = Fintype.card V := by
    have := Fintype.card_congr eSplit
    simpa [Fintype.card_sum, Fintype.card_coe] using this.symm
  let σ : V ≃ Fin (Fintype.card V) :=
    (eSplit.trans (eS.sumCongr σc)).trans (finSumFinEquiv.trans (finCongr hcard))
  refine ⟨σ, fun v => ?_⟩
  by_cases hv : v ∈ S
  · exact hS v hv _ fun w hw => (Finset.mem_filter.mp hw).2.1
  · have hσv : (σ v).val = S.card + (σc ⟨v, hv⟩).val := by simp [σ, eSplit, hv]
    have hnotS : ∀ w, (σ v).val < (σ w).val → w ∉ S := fun w hlt hmem => by
      have hσw : (σ w).val = (eS ⟨w, hmem⟩).val := by simp [σ, eSplit, hmem]
      have := (eS ⟨w, hmem⟩).isLt; omega
    refine (Finset.card_le_card_of_injOn (fun w => if h : w ∈ S then ⟨v, hv⟩ else ⟨w, h⟩)
      ?_ ?_).trans (hσc ⟨v, hv⟩)
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hwS := hnotS w hw.2
      simp only [hwS, ↓reduceDIte]
      have hσw : (σ w).val = S.card + (σc ⟨w, hwS⟩).val := by simp [σ, eSplit, hwS]
      exact ⟨hw.1, by omega⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have h₁ := hnotS w₁ hw₁.2; have h₂ := hnotS w₂ hw₂.2
      simp only [h₁, h₂, ↓reduceDIte, Subtype.mk.injEq] at heq; exact heq

/-- Disjoint union of two graphs on `V ⊕ W` (no cross edges). -/
def graphDisjUnion {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => H.Adj u v
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl x => exact G.loopless.irrefl x h
    | inr x => exact H.loopless.irrefl x h⟩

/-- Disjoint union of `k` copies of `H` on `Fin k × VH`. -/
def graphCopies (k : ℕ) {VH : Type*} (H : SimpleGraph VH) : SimpleGraph (Fin k × VH) where
  Adj p q := p.1 = q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => H.loopless.irrefl _ h⟩

/-- `d`-degeneracy of `k` disjoint copies of a `d`-degenerate graph. -/
theorem isDegenerate_graphCopies (k : ℕ) {VH : Type*} [Fintype VH]
    {H : SimpleGraph VH} {d : ℕ} (hH : IsDegenerate H d) :
    IsDegenerate (graphCopies k H) d := by
  classical
  obtain ⟨σ, hσ⟩ := hH
  let e : Fin k × VH ≃ Fin (Fintype.card (Fin k × VH)) :=
    ((Equiv.refl (Fin k)).prodCongr σ).trans
      (finProdFinEquiv.trans (finCongr (by simp [Fintype.card_prod])))
  refine ⟨e, fun ⟨i, u⟩ => (Finset.card_le_card_of_injOn Prod.snd ?_ ?_).trans (hσ u)⟩
  · intro ⟨j, v⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rcases hq with ⟨⟨hij, hadj⟩, hlt⟩
    dsimp [graphCopies] at hij hadj
    subst hij
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk] at hlt
    exact ⟨hadj, by omega⟩
  · intro ⟨j₁, v₁⟩ h₁ ⟨j₂, v₂⟩ h₂ heq
    have h1' := (Finset.mem_filter.mp h₁).2.1.1
    have h2' := (Finset.mem_filter.mp h₂).2.1.1
    exact Prod.ext (h1'.symm.trans h2') heq

/-- Transfer `IsDegenerate` along a graph isomorphism. -/
theorem isDegenerate_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (e : G ≃g H) (hG : IsDegenerate G d) : IsDegenerate H d := by
  classical
  obtain ⟨σ, hσ⟩ := hG
  let σ' : W ≃ Fin (Fintype.card W) :=
    (e.symm.toEquiv.trans σ).trans (finCongr (Fintype.card_congr e.toEquiv))
  refine ⟨σ', fun w => (Finset.card_le_card_of_injOn e.symm ?_ ?_).trans (hσ (e.symm w))⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨e.symm.map_rel_iff.mpr hx.1, by simpa [σ'] using hx.2⟩
  · intro _ _ _ _ h; exact e.symm.injective h

/-- Transfer `IsColorable` along a graph isomorphism. -/
theorem isColorable_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {c : ℕ}
    (e : G ≃g H) : IsColorable G c ↔ IsColorable H c :=
  ⟨fun ⟨f⟩ => ⟨f.comp e.symm.toHom⟩, fun ⟨f⟩ => ⟨f.comp e.toHom⟩⟩

/-- Transfer `HasGirthAtLeast` along a graph isomorphism. -/
theorem hasGirthAtLeast_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (e : G ≃g H) (hG : HasGirthAtLeast G m) : HasGirthAtLeast H m := by
  intro w p hp
  have := hG (e.symm w) (p.map e.symm.toHom) (hp.map e.symm.injective)
  simpa [Walk.length_map] using this

/-- Transfer `Connected` along a graph isomorphism. -/
theorem connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  have : Nonempty W := ⟨e v₀⟩
  refine Connected.mk fun x y => ?_
  obtain ⟨p⟩ := hG (e.symm x) (e.symm y)
  exact ⟨(p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

/-- Transport a finite graph `G` to an isomorphic graph on `Fin |V|`. -/
def toFinGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (e : V ≃ Fin (Fintype.card V)) :
    SimpleGraph (Fin (Fintype.card V)) :=
  G.comap e.symm

def toFinGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V) (e : V ≃ Fin (Fintype.card V)) :
    G ≃g toFinGraph G e where
  toEquiv := e
  map_rel_iff' := by intro u v; simp [toFinGraph]

/-- `pathGraph 3` basic facts used as base case `k = 1` of `sepGraph` and `T_k`. -/
theorem pathGraph3_adj_01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph]
theorem pathGraph3_adj_12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph]
theorem pathGraph3_not_adj_02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph]

theorem pathGraph3_connected : (pathGraph 3).Connected := by
  refine Connected.mk fun u v => ?_
  have h1 : ∀ x : Fin 3, (pathGraph 3).Reachable x 1 := by
    intro x; fin_cases x
    · exact Adj.reachable pathGraph3_adj_01
    · exact Reachable.refl 1
    · exact Adj.reachable pathGraph3_adj_12.symm
  exact (h1 u).trans (h1 v).symm

theorem pathGraph3_not_clique : ¬ IsCliqueOn (pathGraph 3) Finset.univ := fun h =>
  pathGraph3_not_adj_02 (h 0 (Finset.mem_univ _) 2 (Finset.mem_univ _) (by decide))

theorem pathGraph3_acyclic : (pathGraph 3).IsAcyclic := by
  intro u p hp
  have hge := hp.three_le_length
  have h0 : (0 : Fin 3) ∈ p.support := by
    by_contra h0
    have hsub : p.support.tail.toFinset ⊆ ({1, 2} : Finset (Fin 3)) := by
      intro x hx; rw [List.mem_toFinset] at hx
      have hxm : x ∈ p.support := List.mem_of_mem_tail hx
      fin_cases x
      · exact absurd hxm h0
      · simp
      · simp
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hp.support_nodup] at hcard
    simp [Walk.length_support] at hcard; omega
  obtain ⟨w₁, w₂, hne, h01, h02, _, _⟩ := cycle_two_neighbors hp h0
  fin_cases w₁ <;> fin_cases w₂ <;> simp_all [pathGraph]

theorem pathGraph3_bipartite : IsBipartite (pathGraph 3) := by
  refine ⟨SimpleGraph.Coloring.mk (fun x : Fin 3 => if x = 1 then 1 else 0) ?_⟩
  intro u v h; fin_cases u <;> fin_cases v <;> simp_all [pathGraph]

theorem pathGraph3_degenerate_two : IsDegenerate (pathGraph 3) 2 := by
  classical
  refine ⟨Equiv.refl (Fin 3), fun v => ?_⟩
  have hsub : (Finset.univ.filter fun w : Fin 3 =>
      (pathGraph 3).Adj v w ∧ v.val < w.val) ⊆ Finset.univ.erase v := by
    intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ _⟩
  exact (Finset.card_le_card hsub).trans (by simp)

theorem pathGraph3_bfs_ge {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ bfsStarVal (pathGraph 3) r ∧ 2 ≤ bfsVal (pathGraph 3) r := by
  have : Nonempty ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := ⟨⟨0, Finset.mem_univ _⟩⟩
  let fU : pathGraph 3 →g (pathGraph 3).induce ((Finset.univ : Finset (Fin 3)) : Set _) :=
    ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun h => h⟩
  have hconn : ((pathGraph 3).induce ((Finset.univ : Finset (Fin 3)) : Set _)).Connected := by
    refine Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => ?_
    obtain ⟨p⟩ := pathGraph3_connected u v
    exact ⟨p.map fU⟩
  have h1 := ParamLe.not_zero_of_connected_not_clique (ℓ := r) (st := true) (bfs := true)
    hconn pathGraph3_not_clique
  have h2 := ParamLe.not_one_of_connected_not_clique_unstarred (ℓ := r) (bfs := true)
    hr hconn pathGraph3_not_clique
  rw [paramLe_iff_paramVal_le] at h1 h2
  simp only [bfsStarVal, bfsVal]
  exact ⟨by omega, by omega⟩

end StructuralHelpers

/-! ### 2. Subdivided Complete Bipartite Hub Graph `subdivBip p q m` (`K_{p,q}^{(m)}`) -/

section SubdivBip

/-- Vertices of the `m`-subdivision of `K_{p, q}` (`m ≥ 1` internal vertices per edge,
    so each subdivided edge has length `L = m + 1`). -/
abbrev SubdivBipVert (p q m : ℕ) := Fin p ⊕ Fin q ⊕ (Fin p × Fin q × Fin m)

/-- Adjacency of `subdivBip p q m` (intended for `m ≥ 1`). -/
def subdivBipAdj (p q m : ℕ) : SubdivBipVert p q m → SubdivBipVert p q m → Prop
  | .inl x, .inr (.inr (x', _, t)) => x = x' ∧ t.val = 0
  | .inr (.inr (x', _, t)), .inl x => x = x' ∧ t.val = 0
  | .inr (.inl y), .inr (.inr (_, y', t)) => y = y' ∧ t.val + 1 = m
  | .inr (.inr (_, y', t)), .inr (.inl y) => y = y' ∧ t.val + 1 = m
  | .inr (.inr (x, y, t)), .inr (.inr (x', y', t')) =>
      x = x' ∧ y = y' ∧ (t.val + 1 = t'.val ∨ t'.val + 1 = t.val)
  | _, _ => False

/-- The `m`-subdivision `K_{p, q}^{(m)}` of `K_{p, q}`. -/
def subdivBip (p q m : ℕ) : SimpleGraph (SubdivBipVert p q m) where
  Adj := subdivBipAdj p q m
  symm := ⟨fun u v h => by
    rcases u with x | y | ⟨x, y, t⟩ <;> rcases v with x' | y' | ⟨x', y', t'⟩ <;>
      first | exact h | exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases u with _ | _ | ⟨_, _, t⟩
    · exact h
    · exact h
    · simp only [subdivBipAdj] at h; omega⟩

instance instDecidableRelSubdivBip (p q m : ℕ) : DecidableRel (subdivBip p q m).Adj
  | .inl x, .inr (.inr (x', _, t)) => inferInstanceAs (Decidable (x = x' ∧ t.val = 0))
  | .inr (.inr (x', _, t)), .inl x => inferInstanceAs (Decidable (x = x' ∧ t.val = 0))
  | .inr (.inl y), .inr (.inr (_, y', t)) =>
      inferInstanceAs (Decidable (y = y' ∧ t.val + 1 = m))
  | .inr (.inr (_, y', t)), .inr (.inl y) =>
      inferInstanceAs (Decidable (y = y' ∧ t.val + 1 = m))
  | .inr (.inr (x, y, t)), .inr (.inr (x', y', t')) =>
      inferInstanceAs (Decidable (x = x' ∧ y = y' ∧ (t.val + 1 = t'.val ∨ t'.val + 1 = t.val)))
  | .inl _, .inl _ => isFalse id
  | .inl _, .inr (.inl _) => isFalse id
  | .inr (.inl _), .inl _ => isFalse id
  | .inr (.inl _), .inr (.inl _) => isFalse id

/-- Right-side apex injection `a : Fin q → SubdivBipVert p q m`. -/
def subdivBipApex {p q m : ℕ} (y : Fin q) : SubdivBipVert p q m := .inr (.inl y)

theorem subdivBipApex_injective {p q m : ℕ} :
    Function.Injective (subdivBipApex (p := p) (q := q) (m := m)) := fun _ _ h =>
  Sum.inl.inj (Sum.inr.inj h)

private theorem subdivBip_reach_internal {p q m : ℕ} {S : Finset (SubdivBipVert p q m)}
    (x : Fin p) (y : Fin q) (hx : .inl x ∈ S) :
    ∀ (t : ℕ) (ht : t < m)
      (hall : ∀ (s : ℕ) (_ : s ≤ t), .inr (.inr (x, y, ⟨s, by omega⟩)) ∈ S),
      ((subdivBip p q m).induce (S : Set _)).Reachable
        ⟨.inl x, hx⟩ ⟨.inr (.inr (x, y, ⟨t, ht⟩)), hall t le_rfl⟩
  | 0, ht, _ =>
      Adj.reachable (show (subdivBip p q m).Adj (.inl x) (.inr (.inr (x, y, ⟨0, ht⟩))) from
        ⟨rfl, rfl⟩)
  | t + 1, ht, hall =>
      (subdivBip_reach_internal x y hx t (by omega) fun s hs => hall s (by omega)).trans
        (Adj.reachable (show (subdivBip p q m).Adj
            (.inr (.inr (x, y, ⟨t, by omega⟩))) (.inr (.inr (x, y, ⟨t + 1, ht⟩))) from
          ⟨rfl, rfl, Or.inl rfl⟩))

/-- `subdivBip (k - 1) k m` is `k`-robust for all `k ≥ 2` and `m ≥ 1`. -/
theorem subdivBip_isKRobust {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    IsKRobust (subdivBip (k - 1) k m) subdivBipApex := by
  classical
  refine ⟨subdivBipApex_injective, fun Y hY i j hi hj => ?_⟩
  let leftBlock (x : Fin (k - 1)) : Finset (SubdivBipVert (k - 1) k m) :=
    insert (.inl x) (Finset.univ.filter fun v =>
      match v with | .inr (.inr (x', _, _)) => x' = x | _ => False)
  have hdisj : ∀ x₁ x₂ : Fin (k - 1), x₁ ≠ x₂ → Disjoint (leftBlock x₁) (leftBlock x₂) := by
    intro x₁ x₂ hne; rw [Finset.disjoint_left]; intro v h₁ h₂
    rcases v with x | y | ⟨x, y, t⟩ <;> simp [leftBlock] at h₁ h₂ <;>
      exact hne (h₁.symm.trans h₂)
  have hex : ∃ x : Fin (k - 1), Disjoint (leftBlock x) Y := by
    by_contra hall; push Not at hall
    have h1 : ∀ x : Fin (k - 1), ∃ v ∈ Y, v ∈ leftBlock x := fun x => by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (hall x); exact ⟨v, hv2, hv1⟩
    choose f hfY hfB using h1
    have hcard : k - 1 ≤ Y.card := by
      calc k - 1 = (Finset.univ : Finset (Fin (k - 1))).card := by simp
        _ ≤ Y.card := Finset.card_le_card_of_injOn f (fun x _ => hfY x) fun x₁ _ x₂ _ heq => by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj x₁ x₂ hne) (hfB x₁) (heq ▸ hfB x₂)
    omega
  obtain ⟨x, hxdisj⟩ := hex
  set S := (Finset.univ : Finset (SubdivBipVert (k - 1) k m)) \ Y
  have hxS : .inl x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    Finset.disjoint_left.mp hxdisj (by simp [leftBlock])⟩
  have hto : ∀ (y : Fin k) (hy : subdivBipApex y ∉ Y),
      ((subdivBip (k - 1) k m).induce (S : Set _)).Reachable
        ⟨.inl x, hxS⟩ ⟨subdivBipApex y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩ := by
    intro y hy
    have hall : ∀ (s : ℕ) (_ : s ≤ m - 1), .inr (.inr (x, y, ⟨s, by omega⟩)) ∈ S := fun s _ =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_left.mp hxdisj (by simp [leftBlock])⟩
    exact (subdivBip_reach_internal (S := S) x y hxS (m - 1) (by omega) hall).trans
      (Adj.reachable (show (subdivBip (k - 1) k m).Adj
        (.inr (.inr (x, y, ⟨m - 1, by omega⟩))) (.inr (.inl y)) from ⟨rfl, by dsimp; omega⟩))
  exact (hto i hi).symm.trans (hto j hj)

/-- `subdivBip p q m` is connected whenever `p, q, m ≥ 1`. -/
theorem subdivBip_connected {p q m : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (subdivBip p q m).Connected := by
  let x₀ : Fin p := ⟨0, hp⟩
  let y₀ : Fin q := ⟨0, hq⟩
  have : Nonempty (SubdivBipVert p q m) := ⟨.inl x₀⟩
  let U : Finset (SubdivBipVert p q m) := Finset.univ
  have hlift : ∀ {u v : SubdivBipVert p q m},
      ((subdivBip p q m).induce (U : Set _)).Reachable
        ⟨u, Finset.mem_univ _⟩ ⟨v, Finset.mem_univ _⟩ →
      (subdivBip p q m).Reachable u v := fun ⟨w⟩ => ⟨w.map ⟨Subtype.val, fun h => h⟩⟩
  have hxy : ∀ (x : Fin p) (y : Fin q),
      (subdivBip p q m).Reachable (.inl x) (.inr (.inl y)) := fun x y =>
    (hlift (subdivBip_reach_internal (S := U) x y (Finset.mem_univ _)
      (m - 1) (by omega) fun _ _ => Finset.mem_univ _)).trans
      (Adj.reachable (show (subdivBip p q m).Adj
        (.inr (.inr (x, y, ⟨m - 1, by omega⟩))) (.inr (.inl y)) from ⟨rfl, by dsimp; omega⟩))
  have hto : ∀ v : SubdivBipVert p q m, (subdivBip p q m).Reachable (.inl x₀) v := by
    rintro (x | y | ⟨x, y, t⟩)
    · exact (hxy x₀ y₀).trans (hxy x y₀).symm
    · exact hxy x₀ y
    · exact ((hxy x₀ y₀).trans (hxy x y₀).symm).trans
        (hlift (subdivBip_reach_internal (S := U) x y (Finset.mem_univ _)
          t.val t.isLt fun _ _ => Finset.mem_univ _))
  exact Connected.mk fun u v => (hto u).symm.trans (hto v)

/-- Proper `2`-coloring of `subdivBip p q m` when `m` is even (odd path length `m + 1`). -/
def subdivBipColor {p q m : ℕ} : SubdivBipVert p q m → Fin 2
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (_, _, t)) => ⟨(t.val + 1) % 2, Nat.mod_lt _ (by omega)⟩

theorem subdivBip_isBipartite {p q m : ℕ} (heven : m % 2 = 0) :
    IsBipartite (subdivBip p q m) := by
  refine ⟨SimpleGraph.Coloring.mk subdivBipColor fun {u v} hadj => ?_⟩
  rcases u with x | y | ⟨x, y, t⟩ <;> rcases v with x' | y' | ⟨x', y', t'⟩ <;>
    simp [subdivBip, subdivBipAdj] at hadj
  · rcases hadj with ⟨_, ht⟩; simp [subdivBipColor, ht]
  · rcases hadj with ⟨_, ht⟩
    intro h; have := congrArg Fin.val h; simp [subdivBipColor] at this; omega
  · rcases hadj with ⟨_, ht⟩; simp [subdivBipColor, ht]
  · rcases hadj with ⟨_, ht⟩
    intro h; have := congrArg Fin.val h; simp [subdivBipColor] at this; omega
  · rcases hadj with ⟨_, _, hst⟩
    intro h; have := congrArg Fin.val h; simp [subdivBipColor] at this; omega

/-- Explicit two-neighbor characterization of every internal vertex of `subdivBip p q m`. -/
theorem subdivBip_internal_adj {p q m : ℕ} (x : Fin p) (y : Fin q) (t : Fin m)
    {w : SubdivBipVert p q m} (h : (subdivBip p q m).Adj (.inr (.inr (x, y, t))) w) :
    (w = if _h0 : t.val = 0 then .inl x else .inr (.inr (x, y, ⟨t.val - 1, by omega⟩))) ∨
    (w = if _hm : t.val + 1 = m then .inr (.inl y)
         else .inr (.inr (x, y, ⟨t.val + 1, by omega⟩))) := by
  rcases w with x' | y' | ⟨x', y', t'⟩ <;> simp only [subdivBip, subdivBipAdj] at h
  · left; rcases h with ⟨rfl, ht⟩; simp [ht]
  · right; rcases h with ⟨rfl, ht⟩; simp [ht]
  · rcases h with ⟨rfl, rfl, h1 | h2⟩
    · right; have hm : t.val + 1 ≠ m := by have := t'.isLt; omega
      simp only [hm, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact Fin.ext h1.symm
    · left; have h0 : t.val ≠ 0 := by omega
      simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact Fin.ext (by dsimp; omega)

/-- Any two distinct neighbors of an internal `subdivBip` vertex are its path predecessor
    and successor. -/
theorem subdivBip_internal_both_nbrs {p q m : ℕ} (x : Fin p) (y : Fin q) (t : Fin m)
    {P : SubdivBipVert p q m → Prop}
    (h2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧
      (subdivBip p q m).Adj (.inr (.inr (x, y, t))) w₁ ∧
      (subdivBip p q m).Adj (.inr (.inr (x, y, t))) w₂ ∧ P w₁ ∧ P w₂) :
    P (if _h0 : t.val = 0 then .inl x else .inr (.inr (x, y, ⟨t.val - 1, by omega⟩))) ∧
    P (if _hm : t.val + 1 = m then .inr (.inl y)
       else .inr (.inr (x, y, ⟨t.val + 1, by omega⟩))) := by
  obtain ⟨w₁, w₂, hne, ha₁, ha₂, hp₁, hp₂⟩ := h2
  rcases subdivBip_internal_adj x y t ha₁ with rfl | rfl <;>
  rcases subdivBip_internal_adj x y t ha₂ with h | h
  · exact absurd h.symm hne
  · exact ⟨hp₁, h ▸ hp₂⟩
  · exact ⟨h ▸ hp₂, hp₁⟩
  · exact absurd h.symm hne

/-- Girth of `subdivBip p q m` is at least `4 * (m + 1)` (`m ≥ 1`). -/
theorem subdivBip_girth {p q m : ℕ} (_hm : 1 ≤ m) :
    HasGirthAtLeast (subdivBip p q m) (4 * (m + 1)) := by
  intro u c hc
  have hup : ∀ (x : Fin p) (y : Fin q) (d : ℕ) (t : Fin m),
      m - 1 - t.val = d → .inr (.inr (x, y, t)) ∈ c.support →
      .inr (.inl y) ∈ c.support ∧
        ∀ s : Fin m, t.val ≤ s.val → .inr (.inr (x, y, s)) ∈ c.support := by
    intro x y d; induction d with
    | zero =>
      intro t ht hmem
      have htm : t.val + 1 = m := by have := t.isLt; omega
      have hboth := subdivBip_internal_both_nbrs x y t (cycle_two_neighbors hc hmem)
      simp only [htm, ↓reduceDIte] at hboth
      exact ⟨hboth.2, fun s hs => by
        have hst : s = t := Fin.ext (by have := s.isLt; omega)
        exact hst ▸ hmem⟩
    | succ d ih =>
      intro t ht hmem
      have htm : t.val + 1 ≠ m := by omega
      have hboth := subdivBip_internal_both_nbrs x y t (cycle_two_neighbors hc hmem)
      simp only [htm, ↓reduceDIte] at hboth
      have ⟨hy, hs⟩ := ih ⟨t.val + 1, by omega⟩ (by dsimp; omega) hboth.2
      refine ⟨hy, fun s hts => ?_⟩
      by_cases heq : s.val = t.val
      · exact (Fin.ext heq : s = t) ▸ hmem
      · exact hs s (by dsimp; omega)
  have hdn : ∀ (x : Fin p) (y : Fin q) (t : ℕ) (ht : t < m),
      .inr (.inr (x, y, ⟨t, ht⟩)) ∈ c.support →
      .inl x ∈ c.support ∧
        ∀ s : Fin m, s.val ≤ t → .inr (.inr (x, y, s)) ∈ c.support := by
    intro x y t; induction t with
    | zero =>
      intro ht hmem
      have hboth := subdivBip_internal_both_nbrs x y ⟨0, ht⟩ (cycle_two_neighbors hc hmem)
      simp only [↓reduceDIte] at hboth
      exact ⟨hboth.1, fun s hs => by
        have hs0 : s = ⟨0, ht⟩ := Fin.ext (by dsimp; omega)
        exact hs0 ▸ hmem⟩
    | succ t ih =>
      intro ht hmem
      have hboth := subdivBip_internal_both_nbrs x y ⟨t + 1, ht⟩ (cycle_two_neighbors hc hmem)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        add_tsub_cancel_right] at hboth
      have ⟨hx, hs⟩ := ih (by omega) hboth.1
      refine ⟨hx, fun s hst => ?_⟩
      by_cases heq : s.val = t + 1
      · exact (Fin.ext heq : s = ⟨t + 1, ht⟩) ▸ hmem
      · exact hs s (by omega)
  have hfull : ∀ (x : Fin p) (y : Fin q) (t : Fin m),
      .inr (.inr (x, y, t)) ∈ c.support →
      .inl x ∈ c.support ∧ .inr (.inl y) ∈ c.support ∧
        ∀ s : Fin m, .inr (.inr (x, y, s)) ∈ c.support := fun x y t hmem => by
    have ⟨hy, h1⟩ := hup x y (m - 1 - t.val) t rfl hmem
    have ⟨hx, h2⟩ := hdn x y t.val t.isLt hmem
    exact ⟨hx, hy, fun s => (le_total t.val s.val).elim (h1 s) (h2 s)⟩
  have hstart : ∃ (x₀ : Fin p) (y₀ : Fin q) (t₀ : Fin m),
      .inr (.inr (x₀, y₀, t₀)) ∈ c.support := by
    obtain ⟨w₁, _, _, ha, _, hw₁, _⟩ := cycle_two_neighbors hc (Walk.start_mem_support c)
    rcases u with _ | _ | ⟨x, y, t⟩
    · rcases w₁ with _ | _ | ⟨x', y', t'⟩
      · exact False.elim ha
      · exact False.elim ha
      · exact ⟨x', y', t', hw₁⟩
    · rcases w₁ with _ | _ | ⟨x', y', t'⟩
      · exact False.elim ha
      · exact False.elim ha
      · exact ⟨x', y', t', hw₁⟩
    · exact ⟨x, y, t, Walk.start_mem_support c⟩
  obtain ⟨x₀, y₀, t₀, h0⟩ := hstart
  have ⟨hx₀, hy₀, hp00⟩ := hfull x₀ y₀ t₀ h0
  have hotherY : ∃ y₁ : Fin q, y₁ ≠ y₀ ∧
      .inr (.inl y₁) ∈ c.support ∧ ∀ s : Fin m, .inr (.inr (x₀, y₁, s)) ∈ c.support := by
    obtain ⟨w₁, w₂, hne, ha₁, ha₂, hw₁, hw₂⟩ := cycle_two_neighbors hc hx₀
    rcases w₁ with _ | _ | ⟨x₁, y₁, t₁⟩ <;> [exact False.elim ha₁; exact False.elim ha₁; skip]
    rcases w₂ with _ | _ | ⟨x₂, y₂, t₂⟩ <;> [exact False.elim ha₂; exact False.elim ha₂; skip]
    rcases ha₁ with ⟨hx1, ht₁⟩; rcases ha₂ with ⟨hx2, ht₂⟩
    cases hx1; cases hx2
    by_cases h : y₁ = y₀
    · subst h
      have hy₂ : y₂ ≠ y₁ := fun heq => hne (by
        subst heq; congr 2; exact Prod.ext rfl (Prod.ext rfl (Fin.ext (ht₁.trans ht₂.symm))))
      have ⟨_, hmy, hps⟩ := hfull _ y₂ t₂ hw₂; exact ⟨y₂, hy₂, hmy, hps⟩
    · have ⟨_, hmy, hps⟩ := hfull _ y₁ t₁ hw₁; exact ⟨y₁, h, hmy, hps⟩
  obtain ⟨y₁, hy₁_ne, hy₁, hp01⟩ := hotherY
  have hotherX : ∀ y : Fin q, .inr (.inl y) ∈ c.support →
      ∃ x' : Fin p, x' ≠ x₀ ∧ .inl x' ∈ c.support ∧
        ∀ s : Fin m, .inr (.inr (x', y, s)) ∈ c.support := by
    intro y hy
    obtain ⟨w₁, w₂, hne, ha₁, ha₂, hw₁, hw₂⟩ := cycle_two_neighbors hc hy
    rcases w₁ with _ | _ | ⟨x₁, y₁', t₁⟩ <;> [exact False.elim ha₁; exact False.elim ha₁; skip]
    rcases w₂ with _ | _ | ⟨x₂, y₂', t₂⟩ <;> [exact False.elim ha₂; exact False.elim ha₂; skip]
    rcases ha₁ with ⟨hy1, ht₁⟩; rcases ha₂ with ⟨hy2, ht₂⟩
    cases hy1; cases hy2
    by_cases h : x₁ = x₀
    · subst h
      have hx₂ : x₂ ≠ x₁ := fun heq => hne (by
        subst heq; congr 2; exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega))))
      have ⟨hmx, _, hps⟩ := hfull x₂ _ t₂ hw₂; exact ⟨x₂, hx₂, hmx, hps⟩
    · have ⟨hmx, _, hps⟩ := hfull x₁ _ t₁ hw₁; exact ⟨x₁, h, hmx, hps⟩
  obtain ⟨x₁, hx₁_ne, hx₁, hp10⟩ := hotherX y₀ hy₀
  obtain ⟨x₂, hx₂_ne, _, hp21⟩ := hotherX y₁ hy₁
  let pairs : Finset (Fin p × Fin q) := {(x₀, y₀), (x₀, y₁), (x₁, y₀), (x₂, y₁)}
  have hpairs_card : pairs.card = 4 := by
    simp [pairs, Finset.card_insert_of_notMem, hy₁_ne.symm, hx₁_ne.symm, hx₂_ne.symm]
  let S_int : Finset (SubdivBipVert p q m) :=
    (pairs ×ˢ (Finset.univ : Finset (Fin m))).image fun ⟨⟨x, y⟩, s⟩ => .inr (.inr (x, y, s))
  let S_hub : Finset (SubdivBipVert p q m) :=
    {.inl x₀, .inl x₁, .inr (.inl y₀), .inr (.inl y₁)}
  have hSint_card : S_int.card = 4 * m := by
    rw [Finset.card_image_of_injective]
    · simp [hpairs_card]
    · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; simp at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hShub_card : S_hub.card = 4 := by
    simp [S_hub, Finset.card_insert_of_notMem, hx₁_ne.symm, hy₁_ne.symm]
  have hdisj : Disjoint S_hub S_int := by
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv₂; simp [S_hub] at hv₁
  have hlen := cycle_length_ge_card hc (S := S_hub ∪ S_int) (by
    intro v hv; rcases Finset.mem_union.mp hv with hh | hi
    · simp only [S_hub, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> assumption
    · simp only [S_int, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hi
      obtain ⟨⟨⟨x, y⟩, s⟩, hxy, rfl⟩ := hi
      simp only [pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp00 s
      · exact hp01 s
      · exact hp10 s
      · exact hp21 s)
  rw [Finset.card_union_of_disjoint hdisj, hShub_card, hSint_card] at hlen; omega

end SubdivBip

/-! ### 3. Girth & Ray-Neighbor Lemmas for `hubBlock` -/

section HubBlockGirth

/-- Explicit two-neighbor characterization of every strict internal ray vertex
    (`s.val + 1 < D`) of `hubBlock J a D H`. -/
theorem hubBlock_ray_adj {VJ VH : Type*} {k D : ℕ}
    {J : SimpleGraph VJ} {a : Fin k → VJ} {H : SimpleGraph VH}
    (i : Fin k) (u : VH) (s : Fin D) (hs : s.val + 1 < D)
    {w : HubVert VJ VH k D} (h : (hubBlock J a D H).Adj (.inr (i, u, s)) w) :
    (w = if _h0 : s.val = 0 then .inl (a i) else .inr (i, u, ⟨s.val - 1, by omega⟩)) ∨
    (w = .inr (i, u, ⟨s.val + 1, hs⟩)) := by
  cases w with
  | inl _ => left; rcases h with ⟨rfl, h0⟩; simp [h0]
  | inr q =>
    rcases q with ⟨j, v, t⟩
    rcases h with ⟨rfl, ⟨rfl, h1 | h2⟩ | ⟨hD, _, _⟩⟩
    · right; exact congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl (Fin.ext h1.symm)))
    · left; have h0 : s.val ≠ 0 := by omega
      simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact Fin.ext (by dsimp; omega)
    · omega

theorem hubBlock_ray_both_nbrs {VJ VH : Type*} {k D : ℕ}
    {J : SimpleGraph VJ} {a : Fin k → VJ} {H : SimpleGraph VH}
    (i : Fin k) (u : VH) (s : Fin D) (hs : s.val + 1 < D)
    {P : HubVert VJ VH k D → Prop}
    (h2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧
      (hubBlock J a D H).Adj (.inr (i, u, s)) w₁ ∧
      (hubBlock J a D H).Adj (.inr (i, u, s)) w₂ ∧ P w₁ ∧ P w₂) :
    P (if _h0 : s.val = 0 then .inl (a i) else .inr (i, u, ⟨s.val - 1, by omega⟩)) ∧
    P (.inr (i, u, ⟨s.val + 1, hs⟩)) := by
  obtain ⟨w₁, w₂, hne, ha₁, ha₂, hp₁, hp₂⟩ := h2
  rcases hubBlock_ray_adj i u s hs ha₁ with rfl | rfl <;>
  rcases hubBlock_ray_adj i u s hs ha₂ with h | h
  · exact absurd h.symm hne
  · exact ⟨hp₁, h ▸ hp₂⟩
  · exact ⟨h ▸ hp₂, hp₁⟩
  · exact absurd h.symm hne

/-- Any walk exiting `B_i \ {inl (a i)}` must traverse an edge `{(i, v, 0), inl (a i)}`. -/
private theorem hubBlock_walk_exit_ray {VJ VH : Type*} {k D : ℕ}
    {J : SimpleGraph VJ} {a : Fin k → VJ} {H : SimpleGraph VH} (i : Fin k) :
    ∀ {x y : HubVert VJ VH k D} (p : (hubBlock J a D H).Walk x y),
      (∃ u s, x = .inr (i, u, s)) → (¬ ∃ u s, y = .inr (i, u, s)) →
      ∃ (v : VH) (hD : 0 < D), .inr (i, v, ⟨0, hD⟩) ∈ p.support ∧
        s((.inr (i, v, ⟨0, hD⟩) : HubVert VJ VH k D), .inl (a i)) ∈ p.edges
  | _, _, .nil, hx, hy => absurd hx hy
  | .inl _, _, .cons _ _, ⟨_, _, h⟩, _ => by cases h
  | .inr (j, u, s), _, .cons (v := z) hadj r, hx, hy => by
    obtain ⟨u0, s0, heq⟩ := hx
    simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨hij, rfl, rfl⟩
    cases hij
    by_cases hz : ∃ u' s', z = .inr (i, u', s')
    · obtain ⟨v, hD, hv, he⟩ := hubBlock_walk_exit_ray i r hz hy
      exact ⟨v, hD, List.mem_cons_of_mem _ hv, List.mem_cons_of_mem _ he⟩
    · cases z with
      | inl w =>
        have hadj' := hadj
        rcases hadj' with ⟨rfl, hs0⟩
        have hD : 0 < D := s.pos
        have hseq : s = ⟨0, hD⟩ := Fin.ext hs0
        refine ⟨u, hD, ?_, ?_⟩
        · rw [← hseq]; exact List.mem_cons_self
        · rw [← hseq]; exact List.mem_cons_self
      | inr q =>
        rcases q with ⟨_, v, t⟩; rcases hadj with ⟨rfl, _⟩
        exact absurd ⟨v, t, rfl⟩ hz

/-- Lift a walk in `G` whose support stays in the image of a graph embedding `f : H ↪g G`. -/
noncomputable def walkPullbackEmb {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) :
    ∀ {x y : W} (w : G.Walk x y), (∀ z ∈ w.support, ∃ u : V, z = f u) →
      ∀ {u v : V}, x = f u → y = f v → H.Walk u v
  | _, _, .nil, _, _, _, h1, h2 => by
    have : _ = _ := f.injective (h1.symm.trans h2); subst this; exact .nil
  | _, _, .cons (v := z) hadj r, hall, u, _, hx, hy => by
    classical
    have hzm := hall z (by simp)
    let u' := Classical.choose hzm
    have hu' : z = f u' := Classical.choose_spec hzm
    have hadjH : H.Adj u u' := f.map_rel_iff.mp (hx ▸ hu' ▸ hadj)
    exact .cons hadjH (walkPullbackEmb f r (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hu' hy)

theorem walkPullbackEmb_length {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) : ∀ {x y : W} (w : G.Walk x y)
      (hall : ∀ z ∈ w.support, ∃ u : V, z = f u) {u v : V} (hx : x = f u) (hy : y = f v),
      (walkPullbackEmb f w hall hx hy).length = w.length
  | _, _, .nil, _, _, _, h1, h2 => by
    have := f.injective (h1.symm.trans h2); subst this; rfl
  | _, _, .cons _ r, hall, _, _, hx, hy => by
    simp [walkPullbackEmb, walkPullbackEmb_length f r]

theorem walkPullbackEmb_map {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) : ∀ {x y : W} (w : G.Walk x y)
      (hall : ∀ z ∈ w.support, ∃ u : V, z = f u) {u v : V} (hx : x = f u) (hy : y = f v),
      (walkPullbackEmb f w hall hx hy).map f.toHom = w.copy hx hy
  | _, _, .nil, _, _, _, h1, h2 => by
    have := f.injective (h1.symm.trans h2); subst this; subst h1; rfl
  | _, _, .cons (v := z) _ r, hall, _, _, hx, hy => by
    classical
    have hu' := Classical.choose_spec (hall z (by simp))
    have ih := walkPullbackEmb_map f r (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hu' hy
    subst hx hy; simp [walkPullbackEmb, ih]

/-- Girth lower bound for `hubBlock J a D H` (`D ≥ 2`). -/
theorem hubBlock_girth {VJ VH : Type*} [DecidableEq VJ] [DecidableEq VH] {k D m : ℕ}
    (hD : 2 ≤ D) {J : SimpleGraph VJ} {a : Fin k → VJ} {H : SimpleGraph VH}
    (hJ : HasGirthAtLeast J m) (hH : HasGirthAtLeast H m) (hDm : m ≤ 2 * D + 1) :
    HasGirthAtLeast (hubBlock J a D H) m := by
  intro x c hc
  by_cases hray : ∃ (i : Fin k) (u : VH) (s : Fin D),
      s.val + 1 < D ∧ .inr (i, u, s) ∈ c.support
  · have hray_all : ∀ (i : Fin k) (u : VH) (s : Fin D),
        s.val + 1 < D → .inr (i, u, s) ∈ c.support →
        .inl (a i) ∈ c.support ∧ ∀ t : Fin D, .inr (i, u, t) ∈ c.support := by
      intro i u s hs hmem
      have hup : ∀ (d : ℕ) (r : Fin D), D - 1 - r.val = d → .inr (i, u, r) ∈ c.support →
          ∀ t : Fin D, r.val ≤ t.val → .inr (i, u, t) ∈ c.support := by
        intro d; induction d with
        | zero =>
          intro r hr hm t ht
          exact (Fin.ext (by have := t.isLt; have := r.isLt; omega) : t = r) ▸ hm
        | succ d ih =>
          intro r hr hm t ht
          have hrl : r.val + 1 < D := by omega
          have hboth := hubBlock_ray_both_nbrs i u r hrl (cycle_two_neighbors hc hm)
          by_cases heq : t.val = r.val
          · exact (Fin.ext heq : t = r) ▸ hm
          · exact ih ⟨r.val + 1, hrl⟩ (by dsimp; omega) hboth.2 t (by dsimp; omega)
      have hdn : ∀ (r : ℕ) (hr : r + 1 < D), .inr (i, u, ⟨r, by omega⟩) ∈ c.support →
          .inl (a i) ∈ c.support ∧ ∀ t : Fin D, t.val ≤ r → .inr (i, u, t) ∈ c.support := by
        intro r; induction r with
        | zero =>
          intro hr hm
          have hboth := hubBlock_ray_both_nbrs i u ⟨0, by omega⟩ hr (cycle_two_neighbors hc hm)
          simp only [↓reduceDIte] at hboth
          exact ⟨hboth.1, fun t ht =>
            (Fin.ext (by dsimp; omega) : t = ⟨0, by omega⟩) ▸ hm⟩
        | succ r ih =>
          intro hr hm
          have hboth := hubBlock_ray_both_nbrs i u ⟨r + 1, by omega⟩ hr
            (cycle_two_neighbors hc hm)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            add_tsub_cancel_right] at hboth
          have ⟨ha, hts⟩ := ih (by omega) hboth.1
          refine ⟨ha, fun t ht => ?_⟩
          by_cases heq : t.val = r + 1
          · exact (Fin.ext heq : t = ⟨r + 1, by omega⟩) ▸ hm
          · exact hts t (by omega)
      have h1 := hup (D - 1 - s.val) s rfl hmem
      have ⟨ha, h2⟩ := hdn s.val hs hmem
      exact ⟨ha, fun t => (le_total s.val t.val).elim (h1 t) (h2 t)⟩
    obtain ⟨i, u, s, hs, hmem⟩ := hray
    have ⟨ha, hu_all⟩ := hray_all i u s hs hmem
    let u0 : HubVert VJ VH k D := .inr (i, u, ⟨0, by omega⟩)
    have hu0 : u0 ∈ c.support := hu_all ⟨0, by omega⟩
    let q := c.rotate u0 hu0
    have hq : q.IsCycle := hc.rotate hu0
    have hq_mem : ∀ z, z ∈ q.support → z ∈ c.support := fun z hz =>
      (c.mem_support_rotate_iff u0 hu0).mp hz
    have hv_ex : ∃ v : VH, v ≠ u ∧ .inr (i, v, ⟨0, by omega⟩) ∈ c.support := by
      cases hqq : q with
      | nil => exact absurd (hqq ▸ hq.three_le_length) (by simp)
      | @cons _ z _ hadj rest =>
        have hedg_nd : q.edges.Nodup := hq.edges_nodup
        rw [hqq, Walk.edges_cons, List.nodup_cons] at hedg_nd
        by_cases hza : z = .inl (a i)
        · subst hza
          obtain ⟨v, hD0, hv_m, hv_e⟩ := hubBlock_walk_exit_ray i rest.reverse
            ⟨u, ⟨0, by omega⟩, rfl⟩ (by rintro ⟨_, _, h⟩; cases h)
          rw [Walk.edges_reverse, List.mem_reverse] at hv_e
          rw [Walk.support_reverse, List.mem_reverse] at hv_m
          refine ⟨v, fun heq => ?_,
            hq_mem _ (by rw [hqq]; exact List.mem_cons_of_mem _ hv_m)⟩
          subst heq
          exact hedg_nd.1 (by simpa [u0] using hv_e)
        · have hz_in : ∃ u' s', z = .inr (i, u', s') := by
            cases z with
            | inl _ => rcases hadj with ⟨rfl, _⟩; exact absurd rfl hza
            | inr p => rcases p with ⟨_, u', s'⟩; rcases hadj with ⟨rfl, _⟩; exact ⟨u', s', rfl⟩
          have ha_rest : .inl (a i) ∈ rest.support := by
            have ha_q : .inl (a i) ∈ q.support := (c.mem_support_rotate_iff u0 hu0).mpr ha
            rw [hqq, Walk.support_cons, List.mem_cons] at ha_q
            exact ha_q.resolve_left (by simp [u0])
          let pref := rest.takeUntil (.inl (a i)) ha_rest
          obtain ⟨v, hD0, hv_m, _⟩ := hubBlock_walk_exit_ray i pref
            hz_in (by rintro ⟨_, _, h⟩; cases h)
          have hvu : v ≠ u := by
            intro heq; subst heq
            have hnd : rest.support.Nodup := by
              have := hq.support_nodup; rw [hqq] at this; simpa using this
            have hsup : rest.support = pref.support ++
                (rest.dropUntil (.inl (a i)) ha_rest).support.tail := by
              have := congrArg Walk.support (Walk.take_spec rest ha_rest)
              rw [Walk.support_append] at this; exact this.symm
            have hend : u0 ∈ (rest.dropUntil (.inl (a i)) ha_rest).support.tail := by
              have hne_end : ∀ {x₁ x₂ : HubVert VJ VH k D} (w : (hubBlock J a D H).Walk x₁ x₂),
                  x₁ ≠ x₂ → x₂ ∈ w.support.tail := by
                intro x₁ x₂ w hne; cases w with
                | nil => exact absurd rfl hne
                | cons _ r2 => simp [Walk.end_mem_support]
              exact hne_end _ (by simp [u0])
            rw [hsup, List.nodup_append] at hnd
            exact hnd.2.2 u0 hv_m u0 hend rfl
          exact ⟨v, hvu, hq_mem _ (by
            rw [hqq]
            exact List.mem_cons_of_mem _
              (Walk.support_takeUntil_subset_support rest ha_rest hv_m))⟩
    obtain ⟨v, hvu, hv0⟩ := hv_ex
    have ⟨_, hv_all⟩ := hray_all i v ⟨0, by omega⟩ (by dsimp; omega) hv0
    let Su : Finset (HubVert VJ VH k D) := Finset.univ.image fun t : Fin D => .inr (i, u, t)
    let Sv : Finset (HubVert VJ VH k D) := Finset.univ.image fun t : Fin D => .inr (i, v, t)
    have hSu : Su.card = D := by
      rw [Finset.card_image_of_injective]; · simp
      · intro _ _ h; simp at h; exact h
    have hSv : Sv.card = D := by
      rw [Finset.card_image_of_injective]; · simp
      · intro _ _ h; simp at h; exact h
    have hdisj : Disjoint Su Sv := by
      rw [Finset.disjoint_left]; intro _ h1 h2
      simp [Su, Sv] at h1 h2; obtain ⟨_, rfl⟩ := h1; obtain ⟨_, h⟩ := h2
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hvu h.2.1
    have hlen := cycle_length_ge_card hc (S := insert (.inl (a i)) (Su ∪ Sv)) (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_union, Su, Sv, Finset.mem_image,
        Finset.mem_univ, true_and] at hz
      rcases hz with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ha
      · exact hu_all t
      · exact hv_all t)
    rw [Finset.card_insert_of_notMem (by simp [Su, Sv]),
      Finset.card_union_of_disjoint hdisj, hSu, hSv] at hlen; omega
  · push Not at hray
    cases x with
    | inl x₀ =>
      let fJ : J ↪g hubBlock J a D H :=
        ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
      have hinl : ∀ z ∈ c.support, ∃ w : VJ, z = fJ w := by
        intro z hz
        cases hzx : z with
        | inl w => exact ⟨w, rfl⟩
        | inr p =>
          rcases p with ⟨i, u, s⟩
          let pref := (c.rotate z hz).takeUntil (.inl x₀)
            ((c.mem_support_rotate_iff z hz).mpr (Walk.start_mem_support c))
          obtain ⟨v, hD0, hv_m, _⟩ := hubBlock_walk_exit_ray i pref
            ⟨u, s, hzx⟩ (by rintro ⟨_, _, h⟩; cases h)
          exact absurd ((c.mem_support_rotate_iff z hz).mp
            (Walk.support_takeUntil_subset_support _ _ hv_m))
            (hray i v ⟨0, hD0⟩ (by dsimp; omega))
      let cJ := walkPullbackEmb fJ c hinl rfl rfl
      have hcJ : cJ.IsCycle := by
        have hcopy : (c.copy rfl rfl).IsCycle := hc
        rw [← walkPullbackEmb_map fJ c hinl rfl rfl] at hcopy
        exact hcopy.of_map
      have := hJ x₀ cJ hcJ; rwa [walkPullbackEmb_length] at this
    | inr p₀ =>
      rcases p₀ with ⟨i₀, u₀, s₀⟩
      let sTop : Fin D := ⟨D - 1, by omega⟩
      let fH : H ↪g hubBlock J a D H :=
        ⟨⟨fun u => .inr (i₀, u, sTop), fun _ _ h => by simp at h; exact h⟩, by
          intro u v; constructor
          · rintro ⟨_, ⟨_, h1 | h2⟩ | ⟨_, _, h⟩⟩ <;> [omega; omega; exact h]
          · intro h; exact ⟨rfl, Or.inr ⟨by dsimp [sTop]; omega, by dsimp [sTop]; omega, h⟩⟩⟩
      have hx' : (.inr (i₀, u₀, s₀) : HubVert VJ VH k D) = fH u₀ := by
        change (Sum.inr (i₀, u₀, s₀) : HubVert VJ VH k D) = Sum.inr (i₀, u₀, sTop)
        have hs0 : s₀ = sTop := Fin.ext <| by
          by_contra hne
          have hlt : s₀.val + 1 < D := by have := s₀.isLt; dsimp [sTop] at hne; omega
          exact hray i₀ u₀ s₀ hlt (Walk.start_mem_support c)
        rw [hs0]
      have hstay : ∀ {p q : HubVert VJ VH k D} (w : (hubBlock J a D H).Walk p q),
          (∀ z ∈ w.support, z ∈ c.support) → (∃ u, p = fH u) → ∃ u, q = fH u := by
        intro p q w; induction w with
        | nil => intro _ h; exact h
        | @cons p b d hadj r ih =>
          intro hsub ⟨ua, hp⟩; subst hp
          cases b with
          | inl _ => rcases hadj with ⟨_, h0⟩; dsimp [fH, sTop] at h0; omega
          | inr qb =>
            rcases qb with ⟨jb, ub, sb⟩
            have hadj' := hadj
            rcases hadj' with ⟨hjb, ⟨_, h1 | h2⟩ | ⟨_, hsb, _⟩⟩
            · have := sb.isLt; dsimp [fH, sTop] at h1; omega
            · exfalso
              have hlt : sb.val + 1 < D := by dsimp [fH, sTop] at h2; omega
              have hmem_b : (.inr (jb, ub, sb) : HubVert VJ VH k D) ∈ c.support :=
                hsub _ (List.mem_cons_of_mem _ (Walk.start_mem_support r))
              exact hray jb ub sb hlt hmem_b
            · subst hjb
              exact ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                ⟨ub, congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl
                  (Fin.ext (by dsimp [sTop]; omega))))⟩
      have hsame : ∀ z ∈ c.support, ∃ u : VH, z = fH u := fun z hz =>
        hstay (c.takeUntil z hz) (fun q hq => Walk.support_takeUntil_subset_support c hz hq)
          ⟨u₀, hx'⟩
      let cH := walkPullbackEmb fH c hsame hx' hx'
      have hcH : cH.IsCycle := by
        have hcopy : (c.copy hx' hx').IsCycle := by simpa using hc
        rw [← walkPullbackEmb_map fH c hsame hx' hx'] at hcopy
        exact hcopy.of_map
      have := hH u₀ cH hcH; rwa [walkPullbackEmb_length] at this

end HubBlockGirth

/-! ### 4. Recursive High-Girth `2`-Degenerate `3`-Chromatic Separation Family `sepGraph k ℓ g` -/

section SepGraph

/-- Even subdivision parameter `m = 2 * max ℓ g` so each edge of `K_{k-1, k}` becomes an
    odd path of length `L = m + 1 = 2 * max ℓ g + 1`. -/
def sepM (ℓ g : ℕ) : ℕ := 2 * max ℓ g

/-- Maximum layer index `R_k` of the forest-window `ℓ`-layering of `sepGraph k ℓ g`. -/
def sepR : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | k + 2, ℓ, g => (sepM ℓ g + 1) + ℓ + sepR (k + 1) ℓ g

/-- Ray depth `D = max (R_{k-1} + ℓ) g` at recursion step `k + 2`. -/
def sepD (k ℓ g : ℕ) : ℕ := max (sepR (k + 1) ℓ g + ℓ) g

/-- Vertex type of `sepGraph k ℓ g` (`k = 0, 1` give `P_3`). -/
@[reducible] def sepVert : ℕ → ℕ → ℕ → Type
  | 0, _, _ => Fin 3
  | 1, _, _ => Fin 3
  | k + 2, ℓ, g =>
      HubVert (SubdivBipVert (k + 1) (k + 2) (sepM ℓ g))
        (sepVert (k + 1) ℓ g) (k + 2) (sepD k ℓ g)

instance instFintypeSepVert : (k ℓ g : ℕ) → Fintype (sepVert k ℓ g)
  | 0, _, _ => inferInstanceAs (Fintype (Fin 3))
  | 1, _, _ => inferInstanceAs (Fintype (Fin 3))
  | k + 2, ℓ, g =>
      letI := instFintypeSepVert (k + 1) ℓ g
      inferInstanceAs (Fintype (HubVert (SubdivBipVert (k + 1) (k + 2) (sepM ℓ g))
        (sepVert (k + 1) ℓ g) (k + 2) (sepD k ℓ g)))

instance instDecEqSepVert : (k ℓ g : ℕ) → DecidableEq (sepVert k ℓ g)
  | 0, _, _ => inferInstanceAs (DecidableEq (Fin 3))
  | 1, _, _ => inferInstanceAs (DecidableEq (Fin 3))
  | k + 2, ℓ, g =>
      letI := instDecEqSepVert (k + 1) ℓ g
      inferInstanceAs (DecidableEq (HubVert (SubdivBipVert (k + 1) (k + 2) (sepM ℓ g))
        (sepVert (k + 1) ℓ g) (k + 2) (sepD k ℓ g)))

/-- The recursive separation family `G(k, ℓ, g)` (`[IKLMMNSW26]` Figure 5 & Table 2). -/
def sepGraph : (k ℓ g : ℕ) → SimpleGraph (sepVert k ℓ g)
  | 0, _, _ => pathGraph 3
  | 1, _, _ => pathGraph 3
  | k + 2, ℓ, g =>
      hubBlock (subdivBip (k + 1) (k + 2) (sepM ℓ g)) subdivBipApex
        (sepD k ℓ g) (sepGraph (k + 1) ℓ g)

/-- Forest-window `ℓ`-layering `λ` of `sepGraph k ℓ g` (`ℓ ≥ 2`). -/
def sepLam : (k ℓ g : ℕ) → sepVert k ℓ g → ℕ
  | 0, _, _ => fun _ => 0
  | 1, _, _ => fun _ => 0
  | k + 2, ℓ, g => fun v =>
      let L := sepM ℓ g + 1
      let D := sepD k ℓ g
      match v with
      | .inl (.inl _) => 0
      | .inl (.inr (.inl _)) => L
      | .inl (.inr (.inr (_, _, t))) => t.val + 1
      | .inr (_, u, s) => max (L + 1) ((L + ℓ + sepLam (k + 1) ℓ g u) - (D - (s.val + 1)))

/-- Proper `3`-coloring of a length-`D` (`D ≥ 2`) ray starting at an apex of color `1`
    and ending at `e : Fin 3`. -/
def sepRayColor (D : ℕ) (e : Fin 3) (s : Fin D) : Fin 3 :=
  if s.val + 1 = D then e
  else if s.val + 2 = D then
    pickThird (if D = 2 then 1 else if (D - 2) % 2 = 1 then 0 else 1) e
  else if (s.val + 1) % 2 = 1 then 0 else 1

/-- Explicit proper `3`-coloring of `sepGraph k ℓ g`. -/
def sepCol : (k ℓ g : ℕ) → sepVert k ℓ g → Fin 3
  | 0, _, _ => fun x => if x = 1 then 1 else 0
  | 1, _, _ => fun x => if x = 1 then 1 else 0
  | k + 2, ℓ, g => fun v =>
      match v with
      | .inl (.inl _) => 0
      | .inl (.inr (.inl _)) => 1
      | .inl (.inr (.inr (_, _, t))) => if (t.val + 1) % 2 = 1 then 1 else 0
      | .inr (_, u, s) => sepRayColor (sepD k ℓ g) (sepCol (k + 1) ℓ g u) s

theorem sepM_ge_four {ℓ g : ℕ} (hg : 2 ≤ g) : 4 ≤ sepM ℓ g := by
  unfold sepM; omega

theorem sepM_even (ℓ g : ℕ) : sepM ℓ g % 2 = 0 := by
  unfold sepM; omega

theorem sepD_ge {k ℓ g : ℕ} (hg : 2 ≤ g) :
    2 ≤ sepD k ℓ g ∧ g ≤ sepD k ℓ g ∧ sepR (k + 1) ℓ g + ℓ ≤ sepD k ℓ g := by
  unfold sepD; omega

theorem sepGraph_connected : ∀ (k ℓ g : ℕ), 2 ≤ g → (sepGraph k ℓ g).Connected
  | 0, _, _, _ => pathGraph3_connected
  | 1, _, _, _ => pathGraph3_connected
  | k + 2, ℓ, g, hg =>
      hubBlock_connected (subdivBip_connected (by omega) (by omega)
        (by have := sepM_ge_four (ℓ := ℓ) hg; omega))

theorem sepGraph_not_clique : ∀ (k ℓ g : ℕ), 2 ≤ g → ¬ IsCliqueOn (sepGraph k ℓ g) Finset.univ
  | 0, _, _, _ => pathGraph3_not_clique
  | 1, _, _, _ => pathGraph3_not_clique
  | k + 2, ℓ, g, hg =>
      hubBlock_not_clique (by omega) (by have := (sepD_ge (k := k) (ℓ := ℓ) hg).1; omega)
        (sepGraph_not_clique (k + 1) ℓ g hg)

theorem sepGraph_has_edge : ∀ (k ℓ g : ℕ), 2 ≤ g →
    ∃ u v : sepVert k ℓ g, (sepGraph k ℓ g).Adj u v
  | 0, _, _, _ => ⟨0, 1, pathGraph3_adj_01⟩
  | 1, _, _, _ => ⟨0, 1, pathGraph3_adj_01⟩
  | k + 2, ℓ, g, hg => by
      obtain ⟨u, v, huv⟩ := sepGraph_has_edge (k + 1) ℓ g hg
      have hD := (sepD_ge (k := k) (ℓ := ℓ) hg).1
      let sTop : Fin (sepD k ℓ g) := ⟨sepD k ℓ g - 1, by omega⟩
      exact ⟨.inr (⟨0, by omega⟩, u, sTop), .inr (⟨0, by omega⟩, v, sTop),
        ⟨rfl, Or.inr ⟨by dsimp [sTop]; omega, by dsimp [sTop]; omega, huv⟩⟩⟩

/-- Direct ray walk from `.inl (a i)` to `.inr (i, u, ⟨s, hs⟩)` of length `s + 1`. -/
def hubRayWalk {VJ VH : Type*} {k D : ℕ} {J : SimpleGraph VJ} {a : Fin k → VJ}
    {H : SimpleGraph VH} (i : Fin k) (u : VH) :
    ∀ (s : ℕ) (hs : s < D), (hubBlock J a D H).Walk (.inl (a i)) (.inr (i, u, ⟨s, hs⟩))
  | 0, hs => Walk.cons (show (hubBlock J a D H).Adj (.inl (a i)) (.inr (i, u, ⟨0, hs⟩)) from
      ⟨rfl, rfl⟩) .nil
  | s + 1, hs =>
      (hubRayWalk i u s (by omega)).concat
        (show (hubBlock J a D H).Adj (.inr (i, u, ⟨s, by omega⟩)) (.inr (i, u, ⟨s + 1, hs⟩)) from
          ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩)

theorem hubRayWalk_length {VJ VH : Type*} {k D : ℕ} {J : SimpleGraph VJ} {a : Fin k → VJ}
    {H : SimpleGraph VH} (i : Fin k) (u : VH) :
    ∀ (s : ℕ) (hs : s < D), (hubRayWalk (D := D) (J := J) (a := a) (H := H) i u s hs).length = s + 1
  | 0, _ => rfl
  | s + 1, hs => by
      simp [hubRayWalk, hubRayWalk_length (D := D) (J := J) (a := a) (H := H) i u s (by omega)]

/-- For every `k ≥ 2`, `sepGraph k ℓ g` contains an odd closed walk of length `2D + 1`,
    hence is not `2`-colorable. -/
theorem sepGraph_not_bipartite {k ℓ g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) :
    ¬ IsColorable (sepGraph k ℓ g) 2 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ k =>
      obtain ⟨u, v, huv⟩ := sepGraph_has_edge (k + 1) ℓ g hg
      have hD := (sepD_ge (k := k) (ℓ := ℓ) hg).1
      let D := sepD k ℓ g
      let i₀ : Fin (k + 2) := ⟨0, by omega⟩
      let wu := hubRayWalk (D := D) (J := subdivBip (k + 1) (k + 2) (sepM ℓ g))
        (a := subdivBipApex) (H := sepGraph (k + 1) ℓ g) i₀ u (D - 1) (by omega)
      let wv := hubRayWalk (D := D) (J := subdivBip (k + 1) (k + 2) (sepM ℓ g))
        (a := subdivBipApex) (H := sepGraph (k + 1) ℓ g) i₀ v (D - 1) (by omega)
      have he : (sepGraph (k + 2) ℓ g).Adj
          (.inr (i₀, u, ⟨D - 1, by omega⟩)) (.inr (i₀, v, ⟨D - 1, by omega⟩)) :=
        ⟨rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, huv⟩⟩
      let closed := wu.append (.cons he wv.reverse)
      have hcl_len : closed.length = 2 * D + 1 := by
        have hwul : wu.length = D := by
          have := hubRayWalk_length (D := D) (J := subdivBip (k + 1) (k + 2) (sepM ℓ g))
            (a := subdivBipApex) (H := sepGraph (k + 1) ℓ g) i₀ u (D - 1) (by omega)
          dsimp [wu]; omega
        have hwvl : wv.length = D := by
          have := hubRayWalk_length (D := D) (J := subdivBip (k + 1) (k + 2) (sepM ℓ g))
            (a := subdivBipApex) (H := sepGraph (k + 1) ℓ g) i₀ v (D - 1) (by omega)
          dsimp [wv]; omega
        have ha : (wu.append (Walk.cons he wv.reverse)).length =
            wu.length + (Walk.cons he wv.reverse).length := Walk.length_append _ _
        have hc : (Walk.cons he wv.reverse).length = wv.reverse.length + 1 := Walk.length_cons _ _
        have hr : wv.reverse.length = wv.length := Walk.length_reverse _
        dsimp [closed]; omega
      exact not_colorable_two_of_odd_walk
        (G := hubBlock (subdivBip (k + 1) (k + 2) (sepM ℓ g)) subdivBipApex D
          (sepGraph (k + 1) ℓ g))
        closed (by rw [hcl_len]; omega)

theorem sepRayColor_step {D : ℕ} (e : Fin 3) (s t : Fin D)
    (hst : s.val + 1 = t.val) : sepRayColor D e s ≠ sepRayColor D e t := by
  unfold sepRayColor
  have hs_lt : s.val + 1 ≠ D := by have := t.isLt; omega
  simp only [hs_lt, ↓reduceIte]
  by_cases ht1 : t.val + 1 = D
  · have hs2 : s.val + 2 = D := by omega
    simp only [hs2, ht1, ↓reduceIte]
    exact pickThird_ne_right _ e
  · have hs2 : s.val + 2 ≠ D := by omega
    simp only [hs2, ht1, ↓reduceIte]
    by_cases ht2 : t.val + 2 = D
    · simp only [ht2, ↓reduceIte]
      have hD2 : D ≠ 2 := by omega
      have hseq : s.val + 1 = D - 2 := by omega
      simp only [hD2, ↓reduceIte, hseq]
      exact (pickThird_ne_left _ e).symm
    · simp only [ht2, ↓reduceIte]
      split_ifs with h1 h2
      · omega
      · decide
      · decide
      · omega

theorem sepRayColor_zero_ne_one {D : ℕ} (hD : 2 ≤ D) (e : Fin 3) (h0 : 0 < D) :
    (1 : Fin 3) ≠ sepRayColor D e ⟨0, h0⟩ := by
  unfold sepRayColor
  have h1 : 0 + 1 ≠ D := by omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : D = 2
  · subst h2; simp only [↓reduceIte]; exact (pickThird_ne_left 1 e).symm
  · have h2' : 0 + 2 ≠ D := by omega
    simp only [h2', ↓reduceIte]; decide

theorem sepCol_valid : ∀ (k ℓ g : ℕ) (_ : 2 ≤ g) (u v : sepVert k ℓ g),
    (sepGraph k ℓ g).Adj u v → sepCol k ℓ g u ≠ sepCol k ℓ g v
  | 0, _, _, _, u, v, h => by fin_cases u <;> fin_cases v <;> simp_all [sepGraph, pathGraph, sepCol]
  | 1, _, _, _, u, v, h => by fin_cases u <;> fin_cases v <;> simp_all [sepGraph, pathGraph, sepCol]
  | k + 2, ℓ, g, hg, u, v, h => by
      have hD := (sepD_ge (k := k) (ℓ := ℓ) hg).1
      have hm_ev := sepM_even ℓ g
      rcases u with (x | y | ⟨x, y, t⟩) | ⟨i, a, s⟩ <;>
      rcases v with (x' | y' | ⟨x', y', t'⟩) | ⟨j, b, r⟩
      · exact False.elim h
      · exact False.elim h
      · rcases h with ⟨_, ht⟩; simp [sepCol, ht]
      · rcases h with ⟨hx, _⟩; cases hx
      · exact False.elim h
      · exact False.elim h
      · rcases h with ⟨_, ht⟩
        have : (t'.val + 1) % 2 = 0 := by omega
        simp [sepCol, this]
      · rcases h with ⟨_, hr0⟩
        have hreq : r = ⟨0, r.pos⟩ := Fin.ext hr0
        rw [hreq]; exact sepRayColor_zero_ne_one hD _ r.pos
      · rcases h with ⟨_, ht⟩; simp [sepCol, ht]
      · rcases h with ⟨_, ht⟩
        have : (t.val + 1) % 2 = 0 := by omega
        simp [sepCol, this]
      · rcases h with ⟨_, _, h1 | h2⟩ <;> (simp only [sepCol]; split_ifs <;> omega)
      · rcases h with ⟨hx, _⟩; cases hx
      · rcases h with ⟨hx, _⟩; cases hx
      · rcases h with ⟨_, hs0⟩
        have hseq : s = ⟨0, s.pos⟩ := Fin.ext hs0
        rw [hseq]; exact (sepRayColor_zero_ne_one hD _ s.pos).symm
      · rcases h with ⟨hx, _⟩; cases hx
      · rcases h with ⟨rfl, ⟨rfl, h1 | h2⟩ | ⟨hs, hr, hadj⟩⟩
        · exact sepRayColor_step _ s r h1
        · exact (sepRayColor_step _ r s h2).symm
        · simp only [sepCol, sepRayColor, hs, hr, ↓reduceIte]
          exact sepCol_valid (k + 1) ℓ g hg a b hadj

theorem sepGraph_colorable_three (k ℓ g : ℕ) (hg : 2 ≤ g) : IsColorable (sepGraph k ℓ g) 3 :=
  ⟨SimpleGraph.Coloring.mk (sepCol k ℓ g) fun h => sepCol_valid k ℓ g hg _ _ h⟩

theorem sepGraph_degenerate_two : ∀ (k ℓ g : ℕ), 2 ≤ g → IsDegenerate (sepGraph k ℓ g) 2
  | 0, _, _, _ => pathGraph3_degenerate_two
  | 1, _, _, _ => pathGraph3_degenerate_two
  | k + 2, ℓ, g, hg => by
      classical
      have hm := sepM_ge_four (ℓ := ℓ) hg
      have hD := (sepD_ge (k := k) (ℓ := ℓ) hg).1
      let m := sepM ℓ g
      let D := sepD k ℓ g
      let G := sepGraph (k + 2) ℓ g
      let S₁ : Finset (sepVert (k + 2) ℓ g) := Finset.univ.filter fun v =>
        match v with
        | .inl (.inr (.inr _)) => True
        | .inr (_, _, s) => s.val + 1 < D
        | _ => False
      refine isDegenerate_peel S₁ ?_ ?_
      · intro v hv T hT
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with (x | y | ⟨x, y, t⟩) | ⟨i, u, s⟩
        · exact False.elim hv
        · exact False.elim hv
        · let n₁ : sepVert (k + 2) ℓ g :=
            .inl (if _ : t.val = 0 then .inl x else .inr (.inr (x, y, ⟨t.val - 1, by omega⟩)))
          let n₂ : sepVert (k + 2) ℓ g :=
            .inl (if _ : t.val + 1 = m then .inr (.inl y)
                  else .inr (.inr (x, y, ⟨t.val + 1, by omega⟩)))
          have hsub : T ⊆ {n₁, n₂} := by
            intro w hw; have ha := hT w hw
            cases w with
            | inl w' =>
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases subdivBip_internal_adj x y t ha with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            | inr _ => rcases ha with ⟨hx, _⟩; cases hx
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · have hs : s.val + 1 < D := hv
          let n₁ : sepVert (k + 2) ℓ g :=
            if _ : s.val = 0 then .inl (subdivBipApex i) else .inr (i, u, ⟨s.val - 1, by omega⟩)
          let n₂ : sepVert (k + 2) ℓ g := .inr (i, u, ⟨s.val + 1, hs⟩)
          have hsub : T ⊆ {n₁, n₂} := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hubBlock_ray_adj i u s hs (hT w hw)
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hcast : ∀ {α : Type} {i1 i2 : Fintype α} {H : SimpleGraph α} {d : ℕ},
            @IsDegenerate α i1 H d → @IsDegenerate α i2 H d := fun {α i1 i2 H d} h => by
          have : i1 = i2 := Subsingleton.elim _ _; subst this; exact h
        let instS1 : Fintype {x : sepVert (k + 2) ℓ g // x ∉ S₁} := inferInstance
        let S₂ : Finset {x : sepVert (k + 2) ℓ g // x ∉ S₁} :=
          (@Finset.univ _ instS1).filter fun x => match x.1 with | .inl _ => True | .inr _ => False
        refine hcast (@isDegenerate_peel _ instS1 _ _ _ S₂ ?_ ?_)
        · intro ⟨v, hv1⟩ hv2 T hT
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv2
          have hTe : T = ∅ := Finset.eq_empty_of_forall_notMem fun ⟨w, hw1⟩ hwT => by
            have ha := hT ⟨w, hw1⟩ hwT
            rcases v with (x | y | ⟨x, y, t⟩) | ⟨_, _, _⟩
            · rcases w with (_ | _ | ⟨_, _, _⟩) | ⟨_, _, _⟩
              · exact ha
              · exact ha
              · exact hw1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)
              · rcases ha with ⟨hx, _⟩; cases hx
            · rcases w with (_ | _ | ⟨_, _, _⟩) | ⟨_, _, s⟩
              · exact ha
              · exact ha
              · exact hw1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)
              · rcases ha with ⟨_, hs0⟩
                exact hw1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change s.val + 1 < D; omega⟩)
            · exact hv1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)
            · exact False.elim hv2
          simp [hTe]
        · let sTop : Fin D := ⟨D - 1, by omega⟩
          have htopNot : ∀ (i : Fin (k + 2)) (u : sepVert (k + 1) ℓ g),
              (.inr (i, u, sTop) : sepVert (k + 2) ℓ g) ∉ S₁ := fun i u hm => by
            have h := (Finset.mem_filter.mp hm).2
            change sTop.val + 1 < D at h; dsimp [sTop] at h; omega
          have hmem : ∀ (p : Fin (k + 2) × sepVert (k + 1) ℓ g),
              (⟨.inr (p.1, p.2, sTop), htopNot p.1 p.2⟩ :
                {x : sepVert (k + 2) ℓ g // x ∉ S₁}) ∉ S₂ := fun p hm =>
            (Finset.mem_filter.mp hm).2
          let e : graphCopies (k + 2) (sepGraph (k + 1) ℓ g) ≃g
              ((sepGraph (k + 2) ℓ g).induce {x | x ∉ S₁}).induce {y | y ∉ S₂} :=
            { toFun := fun p => ⟨⟨.inr (p.1, p.2, sTop), htopNot p.1 p.2⟩, hmem p⟩
              invFun := fun ⟨⟨v, hv1⟩, hv2⟩ =>
                match v, hv1, hv2 with
                | .inl _, _, hv2 => False.elim (hv2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩))
                | .inr (i, u, _), _, _ => (i, u)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨⟨v, hv1⟩, hv2⟩ => by
                cases v with
                | inl _ => exact False.elim (hv2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩))
                | inr p =>
                  rcases p with ⟨i, u, s⟩
                  apply Subtype.ext; apply Subtype.ext
                  have hs : s = sTop := Fin.ext <| by
                    have hns : ¬ s.val + 1 < D := fun hlt =>
                      hv1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                    have := s.isLt; dsimp [sTop]; omega
                  dsimp; rw [hs]
              map_rel_iff' := by
                rintro ⟨i, u⟩ ⟨j, v⟩
                change (sepGraph (k + 2) ℓ g).Adj (.inr (i, u, sTop)) (.inr (j, v, sTop)) ↔
                  i = j ∧ (sepGraph (k + 1) ℓ g).Adj u v
                constructor
                · rintro ⟨rfl, ⟨_, h1 | h2⟩ | ⟨_, _, h⟩⟩ <;> [omega; omega; exact ⟨rfl, h⟩]
                · rintro ⟨rfl, h⟩
                  exact ⟨rfl, Or.inr ⟨by dsimp [sTop]; omega, by dsimp [sTop]; omega, h⟩⟩ }
          exact isDegenerate_of_iso e
            (isDegenerate_graphCopies (k + 2) (sepGraph_degenerate_two (k + 1) ℓ g hg))

theorem sepGraph_girth : ∀ (k ℓ g : ℕ), 2 ≤ g →
    HasGirthAtLeast (sepGraph k ℓ g) (2 * g + 1)
  | 0, _, _, _ => fun _ _ hp => absurd hp (pathGraph3_acyclic _)
  | 1, _, _, _ => fun _ _ hp => absurd hp (pathGraph3_acyclic _)
  | k + 2, ℓ, g, hg =>
      hubBlock_girth (sepD_ge (k := k) (ℓ := ℓ) hg).1
        (fun u c hc => by
          have h1 := subdivBip_girth (p := k + 1) (q := k + 2) (m := sepM ℓ g)
            (by have := sepM_ge_four (ℓ := ℓ) hg; omega) u c hc
          have h2 : 2 * g + 1 ≤ 4 * (sepM ℓ g + 1) := by unfold sepM; omega
          exact h2.trans h1)
        (sepGraph_girth (k + 1) ℓ g hg)
        (by have := (sepD_ge (k := k) (ℓ := ℓ) hg).2.1; omega)

theorem sepLam_le : ∀ (k ℓ g : ℕ), 1 ≤ ℓ → ∀ (v : sepVert k ℓ g), sepLam k ℓ g v ≤ sepR k ℓ g
  | 0, _, _, _, _ => le_rfl
  | 1, _, _, _, _ => le_rfl
  | k + 2, ℓ, g, hℓ, v => by
      rcases v with (_ | _ | ⟨_, _, t⟩) | ⟨_, u, s⟩
      · simp [sepLam]
      · simp only [sepLam, sepR]; omega
      · simp only [sepLam, sepR]; have := t.isLt; omega
      · simp only [sepLam, sepR]
        have := sepLam_le (k + 1) ℓ g hℓ u; omega

theorem sepLam_isLayering : ∀ (k ℓ g : ℕ), 1 ≤ ℓ → 2 ≤ g →
    IsLayeringOn (sepGraph k ℓ g) Finset.univ (sepLam k ℓ g)
  | 0, _, _, _, _ => fun _ _ _ _ _ => by simp [sepLam]
  | 1, _, _, _, _ => fun _ _ _ _ _ => by simp [sepLam]
  | k + 2, ℓ, g, hℓ, hg => fun u _ v _ h => by
      have hDR := (sepD_ge (k := k) (ℓ := ℓ) hg).2.2
      have hD2 := (sepD_ge (k := k) (ℓ := ℓ) hg).1
      rcases u with (_ | _ | ⟨_, _, t⟩) | ⟨_, a, s⟩ <;>
      rcases v with (_ | _ | ⟨_, _, t'⟩) | ⟨_, b, r⟩ <;>
        simp only [sepLam]
      · exact False.elim h
      · exact False.elim h
      · rcases h with ⟨_, ht⟩; omega
      · rcases h with ⟨hx, _⟩; cases hx
      · exact False.elim h
      · exact False.elim h
      · rcases h with ⟨_, ht⟩; omega
      · rcases h with ⟨_, hr0⟩; have := sepLam_le (k + 1) ℓ g hℓ b; omega
      · rcases h with ⟨_, ht⟩; omega
      · rcases h with ⟨_, ht⟩; omega
      · rcases h with ⟨_, _, h1 | h2⟩ <;> omega
      · rcases h with ⟨hx, _⟩; cases hx
      · rcases h with ⟨hx, _⟩; cases hx
      · rcases h with ⟨_, hs0⟩; have := sepLam_le (k + 1) ℓ g hℓ a; omega
      · rcases h with ⟨hx, _⟩; cases hx
      · rcases h with ⟨_, ⟨rfl, h1 | h2⟩ | ⟨hs, hr, hadj⟩⟩
        · omega
        · omega
        · have ih := sepLam_isLayering (k + 1) ℓ g hℓ hg a (Finset.mem_univ _)
            b (Finset.mem_univ _) hadj
          omega

/-- Every `ℓ`-layer window of `sepLam` (`ℓ ≥ 2, g ≥ 2`) induces a forest (acyclic graph). -/
theorem sepLam_window_acyclic : ∀ (k ℓ g : ℕ), 2 ≤ ℓ → 2 ≤ g → ∀ j : ℕ,
    ((sepGraph k ℓ g).induce
      ((windowSet Finset.univ (sepLam k ℓ g) ℓ j : Finset _) : Set _)).IsAcyclic
  | 0, _, _, _, _, j => fun ⟨_, _⟩ c hc =>
      pathGraph3_acyclic (c.map ⟨Subtype.val, fun h => h⟩) (hc.map Subtype.val_injective)
  | 1, _, _, _, _, j => fun ⟨_, _⟩ c hc =>
      pathGraph3_acyclic (c.map ⟨Subtype.val, fun h => h⟩) (hc.map Subtype.val_injective)
  | k + 2, ℓ, g, hℓ, hg, j => fun ⟨u₀, hu₀⟩ cSub hcSub => by
      let W := windowSet (Finset.univ : Finset (sepVert (k + 2) ℓ g)) (sepLam (k + 2) ℓ g) ℓ j
      let m := sepM ℓ g
      let L := m + 1
      let D := sepD k ℓ g
      have hL : 2 * ℓ + 1 ≤ L := by dsimp [L, m, sepM]; omega
      have hD2 : 2 ≤ D := (sepD_ge (k := k) (ℓ := ℓ) hg).1
      let fW : (sepGraph (k + 2) ℓ g).induce (W : Set _) →g sepGraph (k + 2) ℓ g :=
        ⟨Subtype.val, fun h => h⟩
      let c := cSub.map fW
      have hc : c.IsCycle := hcSub.map Subtype.val_injective
      have hcW : ∀ v ∈ c.support, v ∈ W := fun v hv => by
        rw [Walk.support_map, List.mem_map] at hv
        obtain ⟨⟨w, hw⟩, _, rfl⟩ := hv; exact hw
      have hlam : ∀ v ∈ c.support, j ≤ sepLam (k + 2) ℓ g v ∧ sepLam (k + 2) ℓ g v < j + ℓ :=
        fun v hv => (mem_windowSet_iff.mp (hcW v hv)).2
      have h2J : ∀ (x : Fin (k + 1)) (y : Fin (k + 2)) (t : Fin m),
          .inl (.inr (.inr (x, y, t))) ∈ c.support →
          ∃ w₁ w₂, w₁ ≠ w₂ ∧
            (subdivBip (k + 1) (k + 2) m).Adj (.inr (.inr (x, y, t))) w₁ ∧
            (subdivBip (k + 1) (k + 2) m).Adj (.inr (.inr (x, y, t))) w₂ ∧
            .inl w₁ ∈ c.support ∧ .inl w₂ ∈ c.support := fun x y t hmem => by
        obtain ⟨w₁, w₂, hne, ha₁, ha₂, hm₁, hm₂⟩ := cycle_two_neighbors hc hmem
        cases w₁ with
        | inr _ => rcases ha₁ with ⟨hx, _⟩; cases hx
        | inl w₁ =>
          cases w₂ with
          | inr _ => rcases ha₂ with ⟨hx, _⟩; cases hx
          | inl w₂ => exact ⟨w₁, w₂, fun h => hne (congrArg Sum.inl h), ha₁, ha₂, hm₁, hm₂⟩
      have hJ_up : ∀ (x : Fin (k + 1)) (y : Fin (k + 2)) (d : ℕ) (t : Fin m),
          m - 1 - t.val = d → .inl (.inr (.inr (x, y, t))) ∈ c.support →
          .inl (.inr (.inl y)) ∈ c.support := by
        intro x y d; induction d with
        | zero =>
          intro t ht hmem
          have htm : t.val + 1 = m := by have := t.isLt; omega
          have hboth := subdivBip_internal_both_nbrs x y t (h2J x y t hmem)
          simp only [htm, ↓reduceDIte] at hboth; exact hboth.2
        | succ d ih =>
          intro t ht hmem
          have htm : t.val + 1 ≠ m := by omega
          have hboth := subdivBip_internal_both_nbrs x y t (h2J x y t hmem)
          simp only [htm, ↓reduceDIte] at hboth
          exact ih ⟨t.val + 1, by omega⟩ (by dsimp; omega) hboth.2
      have hJ_dn : ∀ (x : Fin (k + 1)) (y : Fin (k + 2)) (t : ℕ) (ht : t < m),
          .inl (.inr (.inr (x, y, ⟨t, ht⟩))) ∈ c.support → .inl (.inl x) ∈ c.support := by
        intro x y t; induction t with
        | zero =>
          intro ht hmem
          have hboth := subdivBip_internal_both_nbrs x y ⟨0, ht⟩ (h2J x y ⟨0, ht⟩ hmem)
          simp only [↓reduceDIte] at hboth; exact hboth.1
        | succ t ih =>
          intro ht hmem
          have hboth := subdivBip_internal_both_nbrs x y ⟨t + 1, ht⟩ (h2J x y ⟨t + 1, ht⟩ hmem)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            add_tsub_cancel_right] at hboth
          exact ih (by omega) hboth.1
      have hR_up : ∀ (i : Fin (k + 2)) (u : sepVert (k + 1) ℓ g) (d : ℕ) (s : Fin (sepD k ℓ g)),
          D - 1 - s.val = d → .inr (i, u, s) ∈ c.support →
          .inr (i, u, ⟨D - 1, by omega⟩) ∈ c.support := by
        intro i u d; induction d with
        | zero =>
          intro s hs hmem
          exact (Fin.ext (by have := s.isLt; dsimp [D] at hs ⊢; omega) :
            s = ⟨D - 1, by omega⟩) ▸ hmem
        | succ d ih =>
          intro s hs hmem
          have hsl : s.val + 1 < D := by omega
          exact ih ⟨s.val + 1, hsl⟩ (by dsimp; omega)
            (hubBlock_ray_both_nbrs i u s hsl (cycle_two_neighbors hc hmem)).2
      have hR_dn : ∀ (i : Fin (k + 2)) (u : sepVert (k + 1) ℓ g) (s : ℕ) (hs : s + 1 < D),
          .inr (i, u, ⟨s, by omega⟩) ∈ c.support → .inl (subdivBipApex i) ∈ c.support := by
        intro i u s; induction s with
        | zero =>
          intro hs hmem
          have hboth := hubBlock_ray_both_nbrs i u ⟨0, by omega⟩ hs (cycle_two_neighbors hc hmem)
          simp only [↓reduceDIte] at hboth; exact hboth.1
        | succ s ih =>
          intro hs hmem
          have hboth := hubBlock_ray_both_nbrs i u ⟨s + 1, by omega⟩ hs
            (cycle_two_neighbors hc hmem)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            add_tsub_cancel_right] at hboth
          exact ih (by omega) hboth.1
      have hu0_mem : u₀ ∈ c.support := Walk.start_mem_support c
      by_cases hj1 : j + ℓ ≤ L
      · rcases u₀ with (x | y | ⟨x, y, t⟩) | ⟨_, _, _⟩
        · obtain ⟨w₁, _, _, ha, _, hw₁, _⟩ := cycle_two_neighbors hc hu0_mem
          rcases w₁ with (_ | _ | ⟨x', y', t'⟩) | ⟨_, _, _⟩
          · exact ha
          · exact ha
          · have := hlam _ (hJ_up x' y' (m - 1 - t'.val) t' rfl hw₁); simp [sepLam] at this; omega
          · rcases ha with ⟨hx, _⟩; cases hx
        · have := hlam _ hu0_mem; simp [sepLam] at this; omega
        · have := hlam _ (hJ_up x y (m - 1 - t.val) t rfl hu0_mem); simp [sepLam] at this; omega
        · have := hlam _ hu0_mem; simp [sepLam] at this; omega
      · by_cases hj2 : j ≤ L
        · rcases u₀ with (x | y | ⟨x, y, t⟩) | ⟨i, u, s⟩
          · have := hlam _ hu0_mem; simp [sepLam] at this; omega
          · obtain ⟨w₁, _, _, ha, _, hw₁, _⟩ := cycle_two_neighbors hc hu0_mem
            rcases w₁ with (_ | _ | ⟨x', y', t'⟩) | ⟨i', u', s'⟩
            · exact ha
            · exact ha
            · have := hlam _ (hJ_dn x' y' t'.val t'.isLt hw₁); simp [sepLam] at this; omega
            · have := hlam _ (hR_up i' u' (D - 1 - s'.val) s' rfl hw₁)
              simp [sepLam] at this; omega
          · have := hlam _ (hJ_dn x y t.val t.isLt hu0_mem); simp [sepLam] at this; omega
          · have := hlam _ (hR_up i u (D - 1 - s.val) s rfl hu0_mem); simp [sepLam] at this; omega
        · have hnoInl : ∀ x, .inl x ∉ c.support := fun x hx => by
            have := hlam _ hx
            rcases x with _ | _ | ⟨_, _, t⟩ <;> simp [sepLam] at this
            · omega
            · omega
            · have := t.isLt; omega
          have hnoRay : ∀ i u (s : Fin D), s.val + 1 < D → .inr (i, u, s) ∉ c.support :=
            fun i u s hs hm => hnoInl _ (hR_dn i u s.val hs hm)
          cases u₀ with
          | inl x => exact hnoInl x hu0_mem
          | inr p₀ =>
            rcases p₀ with ⟨i₀, a₀, s₀⟩
            let sTop : Fin D := ⟨D - 1, by omega⟩
            let j' := j - (L + ℓ)
            let W' := windowSet (Finset.univ : Finset (sepVert (k + 1) ℓ g))
              (sepLam (k + 1) ℓ g) ℓ j'
            have haW' : ∀ u, .inr (i₀, u, sTop) ∈ c.support → u ∈ W' := fun u hu => by
              have hl := hlam _ hu
              simp only [sepLam, sTop] at hl
              refine mem_windowSet_iff.mpr ⟨Finset.mem_univ _, ?_, ?_⟩ <;> omega
            let fH : (sepGraph (k + 1) ℓ g).induce (W' : Set _) ↪g sepGraph (k + 2) ℓ g :=
              ⟨⟨fun ⟨u, _⟩ => .inr (i₀, u, sTop), fun ⟨_, _⟩ ⟨_, _⟩ h => by
                  dsimp at h; simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                  exact Subtype.ext h.2.1⟩, by
                rintro ⟨u, _⟩ ⟨v, _⟩; constructor
                · rintro ⟨_, ⟨_, h1 | h2⟩ | ⟨_, _, h⟩⟩ <;> [omega; omega; exact h]
                · intro h; exact ⟨rfl, Or.inr ⟨by dsimp [sTop]; omega, by dsimp [sTop]; omega, h⟩⟩⟩
            have hs0 : s₀ = sTop := Fin.ext <| by
              by_contra hne
              exact hnoRay i₀ a₀ s₀ (by have := s₀.isLt; dsimp [sTop] at hne; omega) hu0_mem
            have ha0W' : a₀ ∈ W' := haW' a₀ (hs0 ▸ hu0_mem)
            have hstay : ∀ {p q : sepVert (k + 2) ℓ g} (w : (sepGraph (k + 2) ℓ g).Walk p q),
                (∀ z ∈ w.support, z ∈ c.support) → (∃ u, p = fH u) → ∃ u, q = fH u := by
              intro p q w; induction w with
              | nil => intro _ h; exact h
              | @cons p b _ hadj r ih =>
                intro hsub ⟨⟨ua, _⟩, hp⟩; subst hp
                cases b with
                | inl x =>
                  exact False.elim (hnoInl x (hsub _ (List.mem_cons_of_mem _ (Walk.start_mem_support r))))
                | inr qb =>
                  rcases qb with ⟨jb, ub, sb⟩
                  have hadj' := hadj
                  rcases hadj' with ⟨hjb, ⟨_, h1 | h2⟩ | ⟨_, hsb, _⟩⟩
                  · have := sb.isLt; dsimp [fH, sTop] at h1; omega
                  · exact False.elim (hnoRay jb ub sb (by dsimp [fH, sTop] at h2; omega)
                      (hsub _ (List.mem_cons_of_mem _ (Walk.start_mem_support r))))
                  · subst hjb
                    have hsb' : sb = sTop := Fin.ext (by dsimp [sTop]; omega)
                    have hmb : .inr (i₀, ub, sTop) ∈ c.support :=
                      hsb' ▸ hsub _ (List.mem_cons_of_mem _ (Walk.start_mem_support r))
                    exact ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
                      ⟨⟨ub, haW' ub hmb⟩, by rw [hsb']; rfl⟩
            have hx' : (.inr (i₀, a₀, s₀) : sepVert (k + 2) ℓ g) = fH ⟨a₀, ha0W'⟩ := by
              rw [hs0]; rfl
            have hall : ∀ z ∈ c.support, ∃ u, z = fH u := fun z hz =>
              hstay (c.takeUntil z hz) (fun q hq => Walk.support_takeUntil_subset_support c hz hq)
                ⟨⟨a₀, ha0W'⟩, hx'⟩
            let cH := walkPullbackEmb fH c hall hx' hx'
            have hcH : cH.IsCycle := by
              have hcopy_cyc : ∀ {a b : sepVert (k + 2) ℓ g}
                  (w : (sepGraph (k + 2) ℓ g).Walk a a) (h : a = b),
                  w.IsCycle → (w.copy h h).IsCycle := fun w h hw => by subst h; exact hw
              have hcopy : (c.copy hx' hx').IsCycle := hcopy_cyc c hx' hc
              rw [← walkPullbackEmb_map fH c hall hx' hx'] at hcopy
              exact hcopy.of_map
            exact sepLam_window_acyclic (k + 1) ℓ g hℓ hg j' cH hcH

/-- `lay*_ℓ(G(k, ℓ, g)) ≤ ℓ + 1` and `lay_ℓ(G(k, ℓ, g)) ≤ ℓ + 2` for all `ℓ ≥ 2, g ≥ 2`. -/
theorem sepGraph_lay_le {k ℓ g : ℕ} (hℓ : 2 ≤ ℓ) (hg : 2 ≤ g) :
    layStarLe (sepGraph k ℓ g) ℓ (ℓ + 1) ∧ layLe (sepGraph k ℓ g) ℓ (ℓ + 2) := by
  cases k with
  | zero =>
    have ⟨h1, h2⟩ := bfs_acyclic (G := pathGraph 3) (by omega : 1 ≤ ℓ) pathGraph3_acyclic
    exact ⟨h1.to_nonbfs.mono_k (by omega), h2.to_nonbfs.mono_k (by omega)⟩
  | succ k' =>
    cases k' with
    | zero =>
      have ⟨h1, h2⟩ := bfs_acyclic (G := pathGraph 3) (by omega : 1 ≤ ℓ) pathGraph3_acyclic
      exact ⟨h1.to_nonbfs.mono_k (by omega), h2.to_nonbfs.mono_k (by omega)⟩
    | succ k =>
      have hconn_g := sepGraph_connected (k + 2) ℓ g hg
      have : Nonempty ((Finset.univ : Finset (sepVert (k + 2) ℓ g)) : Set _) :=
        ⟨⟨(Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin (k + 1))) : sepVert (k + 2) ℓ g),
          Finset.mem_univ _⟩⟩
      let fU : sepGraph (k + 2) ℓ g →g
          (sepGraph (k + 2) ℓ g).induce ((Finset.univ : Finset (sepVert (k + 2) ℓ g)) : Set _) :=
        ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun h => h⟩
      have hconn : ((sepGraph (k + 2) ℓ g).induce
          ((Finset.univ : Finset (sepVert (k + 2) ℓ g)) : Set _)).Connected :=
        Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => let ⟨p⟩ := hconn_g u v; ⟨p.map fU⟩
      have hncl := sepGraph_not_clique (k + 2) ℓ g hg
      have hlay := sepLam_isLayering (k + 2) ℓ g (by omega) hg
      have hprop : ∀ j : ℕ, (windowSet Finset.univ (sepLam (k + 2) ℓ g) ℓ j).card <
          (Finset.univ : Finset (sepVert (k + 2) ℓ g)).card := by
        intro j
        by_cases hj : j = 0
        · subst hj
          refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => ?_)
          have hm : (.inl (.inr (.inl ⟨0, by omega⟩)) : sepVert (k + 2) ℓ g) ∈
              windowSet Finset.univ (sepLam (k + 2) ℓ g) ℓ 0 := by rw [heq]; exact Finset.mem_univ _
          have hl := (mem_windowSet_iff.mp hm).2
          simp [sepLam, sepM] at hl; omega
        · refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => ?_)
          have hm : (.inl (.inl ⟨0, by omega⟩) : sepVert (k + 2) ℓ g) ∈
              windowSet Finset.univ (sepLam (k + 2) ℓ g) ℓ j := by rw [heq]; exact Finset.mem_univ _
          have hl := (mem_windowSet_iff.mp hm).2
          simp [sepLam] at hl; omega
      refine ⟨ParamLe.lay hconn hncl (sepLam (k + 2) ℓ g) hlay hprop (by simp) fun j => ?_,
              ParamLe.lay hconn hncl (sepLam (k + 2) ℓ g) hlay hprop (by simp) fun j => ?_⟩
      · exact (paramLe_acyclic_on (by omega) (sepLam_window_acyclic (k + 2) ℓ g hℓ hg j)).1.to_nonbfs
      · exact (paramLe_acyclic_on (by omega) (sepLam_window_acyclic (k + 2) ℓ g hℓ hg j)).2.to_nonbfs

/-- Simultaneous lower bound: for ALL `k ≥ 1, g ≥ 2, r ≥ 1` (and any `ℓ`),
    `bfs*_r(G(k, ℓ, g)) ≥ k` and `bfs_r(G(k, ℓ, g)) ≥ k + 1`. -/
theorem sepGraph_bfs_ge : ∀ (k : ℕ), 1 ≤ k → ∀ {ℓ g r : ℕ}, 2 ≤ g → 1 ≤ r →
    k ≤ bfsStarVal (sepGraph k ℓ g) r ∧ k + 1 ≤ bfsVal (sepGraph k ℓ g) r
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, _, _, _, _, hr => pathGraph3_bfs_ge hr
  | k + 2, _, ℓ, g, r, hg, hr => by
      have ⟨ih1, ih2⟩ := sepGraph_bfs_ge (k + 1) (by omega) (ℓ := ℓ) hg hr
      have hrob : IsKRobust (subdivBip (k + 1) (k + 2) (sepM ℓ g)) subdivBipApex := by
        simpa using subdivBip_isKRobust (k := k + 2) (m := sepM ℓ g) (by omega)
          (by have := sepM_ge_four (ℓ := ℓ) hg; omega)
      have hD : 1 ≤ sepD k ℓ g := by have := (sepD_ge (k := k) (ℓ := ℓ) hg).1; omega
      exact ⟨hubBlock_bfsStar_step (by omega) hD hr hrob
               (sepGraph_connected (k + 1) ℓ g hg) (sepGraph_not_clique (k + 1) ℓ g hg)
               (by omega),
             hubBlock_bfs_step (by omega) hD hr hrob
               (sepGraph_connected (k + 1) ℓ g hg) (sepGraph_not_clique (k + 1) ℓ g hg)
               (by omega)⟩

end SepGraph

/-! ### 5. Main Theorems 1 & 2 (`MainTheorem1Spec` and `MainTheorem2Spec`) -/

section MainTheorems12

/-- **Main Theorem 1 (`MainTheorem1Spec` proved).**
    Resolves both open `?` arrows in Figure 5 (`fig:tied`) of `[IKLMMNSW26]` (`lay*_2 → bfs*_2`
    and `lay_2 → bfs_2`), generalizes to all `ℓ ≥ 2` and all `r ≥ 1` via `2`-degenerate,
    `3`-chromatic, triangle-free, girth `≥ 2g + 1` graphs `sepGraph`, and establishes sharp
    separation thresholds for `lay*_1`, `lay_1`, `lay*_2` (including `P_3[K_k]` and
    triangle-free graphs), and `lay_2`. -/
theorem mainTheorem1Spec_proved.{u} : MainTheorem1Spec.{u} := by
  have hfam : ∀ ℓ ≥ 2, ∀ k ≥ 1, ∀ g ≥ 2,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected ∧ IsDegenerate G 2 ∧ IsColorable G 3 ∧ ¬ IsColorable G 2 ∧
        IsTriangleFree G ∧ HasGirthAtLeast G (2 * g + 1) ∧
        layStarLe G ℓ (ℓ + 1) ∧ layLe G ℓ (ℓ + 2) ∧
        ∀ r ≥ 1, ¬ bfsStarLe G r (k - 1) ∧ ¬ bfsLe G r k := by
    intro ℓ hℓ k hk g hg
    let m := max k 2
    let e := Fintype.equivFin (sepVert m ℓ g)
    let iso := toFinGraphIso (sepGraph m ℓ g) e
    refine ⟨Fintype.card (sepVert m ℓ g), toFinGraph (sepGraph m ℓ g) e,
      connected_of_iso iso (sepGraph_connected m ℓ g hg),
      isDegenerate_of_iso iso (sepGraph_degenerate_two m ℓ g hg),
      (isColorable_iff_of_iso iso).mp (sepGraph_colorable_three m ℓ g hg),
      fun h => sepGraph_not_bipartite (by omega : 2 ≤ m) hg ((isColorable_iff_of_iso iso).mpr h),
      isTriangleFree_of_girth_ge_four (fun u c hc =>
        le_trans (by omega : 4 ≤ 2 * g + 1)
          (hasGirthAtLeast_of_iso iso (sepGraph_girth m ℓ g hg) u c hc)),
      hasGirthAtLeast_of_iso iso (sepGraph_girth m ℓ g hg),
      (paramLe_iff_of_iso iso).mp (sepGraph_lay_le hℓ hg).1,
      (paramLe_iff_of_iso iso).mp (sepGraph_lay_le hℓ hg).2,
      fun r hr => ?_⟩
    have ⟨hb1, hb2⟩ := sepGraph_bfs_ge m (by omega) (ℓ := ℓ) hg hr
    exact ⟨fun h => by
        have := paramLe_iff_paramVal_le.mp ((paramLe_iff_of_iso iso).mpr h)
        dsimp [bfsStarVal] at hb1; omega,
      fun h => by
        have := paramLe_iff_paramVal_le.mp ((paramLe_iff_of_iso iso).mpr h)
        dsimp [bfsVal] at hb2; omega⟩
  have hl1_2 : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      layLe G 1 2 → ∀ k, layLe G 1 k ↔ bfsLe G 1 k := by
    intro V _ _ G h2 k
    refine ⟨fun hk => ?_, fun hk => hk.to_nonbfs⟩
    match k with
    | 0 => exact paramLe_unstarred_zero_iff.mpr (paramLe_unstarred_zero_iff.mp hk)
    | 1 => exact (paramLe_unstarred_one_iff le_rfl).mpr ((paramLe_unstarred_one_iff le_rfl).mp hk)
    | k + 2 => exact (lay_one_le_two_to_bfs h2).mono_k (by omega)
  refine ⟨hfam, ?_, ?_, ?_, hl1_2, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨n, G, _, _, _, _, _, _, h1, h2, hr⟩ := hfam 2 le_rfl k hk 2 le_rfl
    exact ⟨n, G, h1, h2, (hr 2 (by omega)).1, (hr 2 (by omega)).2⟩
  · intro V _ _ G ℓ _
    exact paramLe_star_zero_iff.trans paramLe_star_zero_iff.symm
  · intro m hm
    let e := Fintype.equivFin (SplitCocktailVert m 1)
    let iso := toFinGraphIso (splitCocktail m 1) e
    have hls := splitCocktail_layStar_one_eq hm
    have hbs := splitCocktail_bfsStarEq m 1
    simp only [splitCocktailBfsStar, show m ≠ 0 by omega, one_ne_zero, ↓reduceIte] at hbs
    exact ⟨_, _, ⟨(paramLe_iff_of_iso iso).mp hls.1,
        hls.2.imp id fun h h' => h ((paramLe_iff_of_iso iso).mpr h')⟩,
      ⟨(paramLe_iff_of_iso iso).mp hbs.1,
        hbs.2.imp id fun h h' => h ((paramLe_iff_of_iso iso).mpr h')⟩⟩
  · intro k hk g hg
    obtain ⟨n, G, _, hdeg, hc3, hnc2, _, hgir, _, _, hr⟩ := hfam 2 le_rfl k (by omega) g hg
    have ⟨hb1, hb2⟩ := hr 1 le_rfl
    refine ⟨n, G, ⟨lay_one_le_colorable hc3, Or.inr fun h2 => hb2 ?_⟩,
      hdeg, hc3, hnc2, hgir, hb1, hb2⟩
    exact (lay_one_le_two_to_bfs h2).mono_k (by omega)
  · intro k hk
    let e := Fintype.equivFin (P3BlowupVert k k k)
    let iso := toFinGraphIso (p3Blowup k k k) e
    have hls := p3Blowup_layStar_two_eq hk
    have hbs := p3Blowup_bfsStarEq k k k
    simp only [min_self] at hbs
    exact ⟨_, _, ⟨(paramLe_iff_of_iso iso).mp hls.1,
        hls.2.imp id fun h h' => h ((paramLe_iff_of_iso iso).mpr h')⟩,
      ⟨(paramLe_iff_of_iso iso).mp hbs.1,
        hbs.2.imp id fun h h' => h ((paramLe_iff_of_iso iso).mpr h')⟩⟩
  · intro V _ _ G htf h1 k
    refine ⟨fun hk => ?_, fun hk => hk.to_nonbfs⟩
    cases k with
    | zero => exact paramLe_star_zero_iff.mpr (paramLe_star_zero_iff.mp hk)
    | succ _ => exact (layStar_two_le_one_tf_to_bfs htf h1).mono_k (by omega)
  · intro V _ _ G h2 k
    refine ⟨fun hk => ?_, fun hk => hk.to_nonbfs⟩
    match k with
    | 0 => exact paramLe_unstarred_zero_iff.mpr (paramLe_unstarred_zero_iff.mp hk)
    | 1 =>
      exact (paramLe_unstarred_one_iff (by omega)).mpr
        ((paramLe_unstarred_one_iff (by omega)).mp hk)
    | _ + 2 => exact (lay_two_le_two_to_bfs h2).mono_k (by omega)

/-- **Main Theorem 2 (`MainTheorem2Spec` proved).**
    Resolves both open `?` entries (`bfs*_1`, `bfs_1`) in Table 2 (`tab:layered`), row
    `chromatic number χ`, of `[IKLMMNSW26]`. -/
theorem mainTheorem2Spec_proved.{u} : MainTheorem2Spec.{u} := by
  refine ⟨fun G hb => bfs_bipartite hb, fun c hc k hk => ?_⟩
  let m := max k 2
  let H := graphDisjUnion (sepGraph m 2 2) (⊤ : SimpleGraph (Fin c))
  let e := Fintype.equivFin (sepVert m 2 2 ⊕ Fin c)
  let iso := toFinGraphIso H e
  have hc_pos : IsColorable H c := by
    let col : sepVert m 2 2 ⊕ Fin c → Fin c
      | .inl u => ⟨(sepCol m 2 2 u).val, lt_of_lt_of_le (sepCol m 2 2 u).isLt hc⟩
      | .inr i => i
    refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj heq => ?_⟩
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        have hv : (sepCol m 2 2 u).val = (sepCol m 2 2 v).val := by
          have := congrArg Fin.val heq; simpa [col] using this
        exact sepCol_valid m 2 2 le_rfl u v hadj (Fin.ext hv)
      | inr _ => exact hadj
    | inr u =>
      cases v with
      | inl _ => exact hadj
      | inr v => exact hadj (by simpa [col] using heq)
  have hnc : ¬ IsColorable H (c - 1) := by
    rintro ⟨f⟩
    have hinj : Function.Injective (fun i : Fin c => f (.inr i)) := fun i j hij => by
      by_contra hne; exact f.valid (show H.Adj (.inr i) (.inr j) from hne) hij
    have := Fintype.card_le_of_injective _ hinj
    simp at this; omega
  let fL : sepGraph m 2 2 ↪g H := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
  let TL : Finset (sepVert m 2 2 ⊕ Fin c) := Finset.univ.map ⟨fL, fL.injective⟩
  obtain ⟨u₀⟩ := (sepGraph_connected m 2 2 le_rfl).nonempty
  have hTL_ne : TL.Nonempty := ⟨fL u₀, Finset.mem_map_of_mem _ (Finset.mem_univ u₀)⟩
  have : Nonempty (TL : Set (sepVert m 2 2 ⊕ Fin c)) :=
    ⟨⟨fL u₀, Finset.mem_map_of_mem _ (Finset.mem_univ u₀)⟩⟩
  have hTL_conn : (H.induce (TL : Set _)).Connected := by
    let fTo : sepGraph m 2 2 →g H.induce (TL : Set _) :=
      ⟨fun u => ⟨fL u, Finset.mem_map_of_mem _ (Finset.mem_univ u)⟩, fun h => h⟩
    refine Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
    obtain ⟨ux, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨uy, _, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨p⟩ := sepGraph_connected m 2 2 le_rfl ux uy
    exact ⟨p.map fTo⟩
  have hTL_closed : ∀ u ∈ TL, ∀ v ∈ (Finset.univ : Finset _), H.Adj u v → v ∈ TL := by
    intro u hu v _ ha
    obtain ⟨ux, _, rfl⟩ := Finset.mem_map.mp hu
    cases v with
    | inl vx => exact Finset.mem_map_of_mem _ (Finset.mem_univ vx)
    | inr _ => exact False.elim ha
  have ⟨hb1, hb2⟩ := sepGraph_bfs_ge m (by omega) (ℓ := 2) le_rfl le_rfl
  refine ⟨_, _, (isColorable_iff_of_iso iso).mp hc_pos,
    fun h => hnc ((isColorable_iff_of_iso iso).mpr h), ?_, ?_⟩
  · intro h
    have hL := ParamLe.of_closed_connected_subset (Finset.subset_univ TL) hTL_ne hTL_conn
      hTL_closed ((paramLe_iff_of_iso iso).mpr h)
    have := paramLe_iff_paramVal_le.mp ((paramLe_iff_of_emb fL Finset.univ (k - 1)).mpr hL)
    dsimp [bfsStarVal] at hb1; omega
  · intro h
    have hL := ParamLe.of_closed_connected_subset (Finset.subset_univ TL) hTL_ne hTL_conn
      hTL_closed ((paramLe_iff_of_iso iso).mpr h)
    have := paramLe_iff_paramVal_le.mp ((paramLe_iff_of_emb fL Finset.univ k).mpr hL)
    dsimp [bfsVal] at hb2; omega

end MainTheorems12

end IteratedLayerings
