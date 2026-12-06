import IteratedLayerings.IteratedLayeringDefs

/-!
# Iterated Layerings — Master Hub-Block Lower-Bound Engine (`HubBlockLowerBound`)

Given a `k`-robust hub graph `J` with `k ≥ 2` distinct apex vertices `a : Fin k → VJ`,
a depth `D ≥ 1`, and a connected non-complete graph `H`, we form the hub-block graph
`hubBlock J a D H` (`J ⋈_D H`) on vertex type `VJ ⊕ (Fin k × VH × Fin D)` by attaching
at each apex `a i` a private depth-`D` subdivided cone `B_D(H)` over a copy `H_i ≃ H`.

Main results proved in this module:
- `hubBlock_dist_eq`: for every intact block `B_i ⊆ C_X` and every BFS root `r ∈ C_X \ B_i`,
  `bfsLayerOn G C_X r x = bfsLayerOn G C_X r (.inl (a i)) + hubPot x` for all `x ∈ B_i`.
- `hubCopy_paramLe_of_window`: the copy `H_i` is an exact isolated connected component of
  the `ℓ`-layer BFS window starting at `d + D` (simultaneously for every `ℓ ≥ 1`).
- `hubBlock_lower_bound_on_starred` / `hubBlock_lower_bound_on_unstarred`: additive
  downward-induction invariants (zero `ℕ` truncated subtraction) yielding
  `min k (1 + bfsStarVal H ℓ) ≤ bfsStarVal (hubBlock J a D H) ℓ` and
  `min (k + 1) (1 + bfsVal H ℓ) ≤ bfsVal (hubBlock J a D H) ℓ` for all `ℓ ≥ 1`.
-/

namespace IteratedLayerings

open Finset SimpleGraph

/-- `J` with `k` distinct apex vertices `a : Fin k → VJ` is `k`-robust: deleting any
    `Y : Finset VJ` of cardinality at most `k - 2` leaves all surviving apexes in a
    single connected component of `J - Y`. -/
def IsKRobust {VJ : Type*} [Fintype VJ] [DecidableEq VJ]
    (J : SimpleGraph VJ) {k : ℕ} (a : Fin k → VJ) : Prop :=
  Function.Injective a ∧
  ∀ (Y : Finset VJ), Y.card ≤ k - 2 →
    ∀ (i j : Fin k) (hi : a i ∉ Y) (hj : a j ∉ Y),
      (J.induce ((Finset.univ \ Y : Finset VJ) : Set VJ)).Reachable
        ⟨a i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
        ⟨a j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩

/-- The complete graph `K_k` with identity apex map is `k`-robust for every `k : ℕ`. -/
theorem isKRobust_top (k : ℕ) : IsKRobust (⊤ : SimpleGraph (Fin k)) id := by
  refine ⟨Function.injective_id, fun Y _ i j hi hj => ?_⟩
  by_cases hij : i = j
  · subst hij; exact Reachable.refl _
  · exact Adj.reachable (show (⊤ : SimpleGraph (Fin k)).Adj i j from hij)

/-- Vertex type of the hub-block graph `J ⋈_D H`: hub vertices `VJ` together with `k`
    private depth-`D` cone-stars over `VH` (`s = 0..D-2` internal ray vertices, `s = D-1`
    the induced copy of `H`). -/
abbrev HubVert (VJ VH : Type*) (k D : ℕ) := VJ ⊕ (Fin k × VH × Fin D)

/-- Adjacency predicate of `hubBlock J a D H`. Works uniformly for `D = 1` and `D ≥ 2`. -/
def hubBlockAdj {VJ VH : Type*} {k : ℕ} (J : SimpleGraph VJ) (a : Fin k → VJ)
    (D : ℕ) (H : SimpleGraph VH) : HubVert VJ VH k D → HubVert VJ VH k D → Prop
  | .inl x, .inl y => J.Adj x y
  | .inl x, .inr (i, _, s) => x = a i ∧ s.val = 0
  | .inr (i, _, s), .inl x => x = a i ∧ s.val = 0
  | .inr (i, u, s), .inr (j, v, t) =>
    i = j ∧
    ((u = v ∧ (s.val + 1 = t.val ∨ t.val + 1 = s.val)) ∨
      (s.val + 1 = D ∧ t.val + 1 = D ∧ H.Adj u v))

/-- The hub-block graph `J ⋈_D H`. -/
def hubBlock {VJ VH : Type*} {k : ℕ} (J : SimpleGraph VJ) (a : Fin k → VJ)
    (D : ℕ) (H : SimpleGraph VH) : SimpleGraph (HubVert VJ VH k D) where
  Adj := hubBlockAdj J a D H
  symm := ⟨fun x y h => by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact J.symm.symm _ _ h
      | inr p => exact h
    | inr p =>
      cases y with
      | inl y => exact h
      | inr q =>
        rcases p with ⟨i, u, s⟩
        rcases q with ⟨j, v, t⟩
        rcases h with ⟨hij, ⟨huv, hst⟩ | ⟨hs, ht, hadj⟩⟩
        · exact ⟨hij.symm, Or.inl ⟨huv.symm, hst.symm⟩⟩
        · exact ⟨hij.symm, Or.inr ⟨ht, hs, H.symm.symm _ _ hadj⟩⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl x => exact J.loopless.irrefl x h
    | inr p =>
      rcases p with ⟨i, u, s⟩
      rcases h with ⟨_, ⟨_, hst⟩ | ⟨_, _, hadj⟩⟩
      · omega
      · exact H.loopless.irrefl u hadj⟩

instance instDecidableRelHubBlock {VJ VH : Type*} {k D : ℕ}
    [DecidableEq VJ] [DecidableEq VH]
    (J : SimpleGraph VJ) [DecidableRel J.Adj] (a : Fin k → VJ)
    (H : SimpleGraph VH) [DecidableRel H.Adj] :
    DecidableRel (hubBlock J a D H).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (J.Adj x y))
  | .inl x, .inr (i, _, s) => inferInstanceAs (Decidable (x = a i ∧ s.val = 0))
  | .inr (i, _, s), .inl x => inferInstanceAs (Decidable (x = a i ∧ s.val = 0))
  | .inr (i, u, s), .inr (j, v, t) =>
    inferInstanceAs (Decidable (i = j ∧
      ((u = v ∧ (s.val + 1 = t.val ∨ t.val + 1 = s.val)) ∨
        (s.val + 1 = D ∧ t.val + 1 = D ∧ H.Adj u v))))

section StructureLemmas

variable {VJ VH : Type*} [Fintype VJ] [DecidableEq VJ] [Fintype VH] [DecidableEq VH]
variable {k D : ℕ} {J : SimpleGraph VJ} {a : Fin k → VJ} {H : SimpleGraph VH}

/-- Vertex set of the `i`-th attached block `B_i = {inl (a i)} ∪ {inr (i, u, s)}`. -/
def hubBlockSet (a : Fin k → VJ) (D : ℕ) (i : Fin k) : Finset (HubVert VJ VH k D) :=
  insert (.inl (a i))
    (Finset.univ.filter fun x =>
      (match x with | .inl _ => false | .inr (j, _, _) => decide (j = i)) = true)

theorem mem_hubBlockSet_iff {i : Fin k} {x : HubVert VJ VH k D} :
    x ∈ (hubBlockSet (VH := VH) a D i) ↔ x = .inl (a i) ∨ ∃ u s, x = .inr (i, u, s) := by
  cases x with
  | inl y => simp [hubBlockSet]
  | inr p =>
    rcases p with ⟨j, u, s⟩
    simp only [hubBlockSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      reduceCtorEq, false_or, decide_eq_true_eq, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨u, s, rfl, rfl, rfl⟩
    · rintro ⟨_, _, rfl, _, _⟩; rfl

theorem apex_mem_hubBlockSet (a : Fin k → VJ) (D : ℕ) (i : Fin k) :
    (Sum.inl (a i) : HubVert VJ VH k D) ∈ hubBlockSet a D i :=
  Finset.mem_insert_self _ _

theorem inr_mem_hubBlockSet (a : Fin k → VJ) (i : Fin k) (u : VH) (s : Fin D) :
    (Sum.inr (i, u, s) : HubVert VJ VH k D) ∈ hubBlockSet a D i :=
  mem_hubBlockSet_iff.mpr (Or.inr ⟨u, s, rfl⟩)

theorem hubBlockSet_disjoint (ha : Function.Injective a) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (hubBlockSet (VH := VH) a D i) (hubBlockSet a D j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases mem_hubBlockSet_iff.mp hxi with rfl | ⟨u, s, rfl⟩
  · rcases mem_hubBlockSet_iff.mp hxj with h | ⟨_, _, h⟩
    · exact hij (ha (Sum.inl.inj h))
    · exact absurd h (by simp)
  · rcases mem_hubBlockSet_iff.mp hxj with h | ⟨_, _, h⟩
    · exact absurd h (by simp)
    · exact hij (congrArg Prod.fst (Sum.inr.inj h))

/-- Induced embedding of `H` as the bottom layer `s = D - 1` of the `i`-th block `B_i`. -/
def hubCopyEmb (J : SimpleGraph VJ) (a : Fin k → VJ) (D : ℕ) (hD : 1 ≤ D)
    (H : SimpleGraph VH) (i : Fin k) : H ↪g hubBlock J a D H where
  toFun u := .inr (i, u, ⟨D - 1, by omega⟩)
  inj' u v h := by
    have h1 := Sum.inr.inj h
    exact (Prod.mk.inj (Prod.mk.inj h1).2).1
  map_rel_iff' := by
    intro u v
    show hubBlockAdj J a D H (.inr (i, u, ⟨D - 1, _⟩)) (.inr (i, v, ⟨D - 1, _⟩)) ↔ H.Adj u v
    simp only [hubBlockAdj, true_and]
    constructor
    · rintro (⟨_, hst⟩ | ⟨_, _, hadj⟩)
      · omega
      · exact hadj
    · intro hadj
      exact Or.inr ⟨by omega, by omega, hadj⟩

/-- Vertex set `H_i` of the `i`-th embedded copy of `H` (`s = D - 1`). -/
def hubCopySet (D : ℕ) (hD : 1 ≤ D) (i : Fin k) : Finset (HubVert VJ VH k D) :=
  Finset.univ.map
    ⟨fun u : VH => (Sum.inr (i, u, ⟨D - 1, by omega⟩) : HubVert VJ VH k D),
     fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1⟩

omit [Fintype VJ] [DecidableEq VJ] [DecidableEq VH] in
theorem mem_hubCopySet_iff {hD : 1 ≤ D} {i : Fin k} {x : HubVert VJ VH k D} :
    x ∈ (hubCopySet (VJ := VJ) (VH := VH) D hD i) ↔
      ∃ u : VH, x = .inr (i, u, ⟨D - 1, by omega⟩) := by
  simp only [hubCopySet, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u, hu.symm⟩
  · rintro ⟨u, hu⟩; exact ⟨u, hu.symm⟩

theorem hubCopySet_subset_hubBlockSet (a : Fin k → VJ) (hD : 1 ≤ D) (i : Fin k) :
    hubCopySet (VH := VH) D hD i ⊆ hubBlockSet a D i := by
  intro x hx
  obtain ⟨u, rfl⟩ := mem_hubCopySet_iff.mp hx
  exact inr_mem_hubBlockSet a i u ⟨D - 1, by omega⟩

/-- Every edge between `B_i` and its complement hits the unique boundary apex `inl (a i)`. -/
theorem hubBlock_boundary {i : Fin k} {x y : HubVert VJ VH k D}
    (hx : x ∈ hubBlockSet (VH := VH) a D i) (hy : y ∉ hubBlockSet a D i)
    (hadj : (hubBlock J a D H).Adj x y) : x = .inl (a i) := by
  rcases mem_hubBlockSet_iff.mp hx with rfl | ⟨u, s, rfl⟩
  · rfl
  · exfalso
    cases y with
    | inl z =>
      rcases hadj with ⟨rfl, _⟩
      exact hy (apex_mem_hubBlockSet a D i)
    | inr q =>
      rcases q with ⟨j, v, t⟩
      rcases hadj with ⟨rfl, _⟩
      exact hy (inr_mem_hubBlockSet a i v t)

/-- Potential function `φ` measuring depth inside a block (`inl ↦ 0`, `inr (_, _, s) ↦ s + 1`). -/
def hubPot : HubVert VJ VH k D → ℕ
  | .inl _ => 0
  | .inr (_, _, s) => s.val + 1

theorem hubCopy_neighbor {hD : 1 ≤ D} {i : Fin k} {u : VH} {y : HubVert VJ VH k D}
    (hadj : (hubBlock J a D H).Adj (.inr (i, u, ⟨D - 1, by omega⟩)) y) :
    y ∈ (hubCopySet (VJ := VJ) D hD i) ∨
      (y ∈ hubBlockSet a D i ∧ hubPot y = D - 1) := by
  cases y with
  | inl z =>
    rcases hadj with ⟨rfl, hs0⟩
    exact Or.inr ⟨apex_mem_hubBlockSet a D i, hs0.symm⟩
  | inr q =>
    rcases q with ⟨j, v, t⟩
    rcases hadj with ⟨rfl, ⟨rfl, hst⟩ | ⟨_, ht, _⟩⟩
    · refine Or.inr ⟨inr_mem_hubBlockSet a i u t, ?_⟩
      have hst' : (D - 1) + 1 = t.val ∨ t.val + 1 = D - 1 := hst
      dsimp only [hubPot]; have := t.isLt; omega
    · refine Or.inl (mem_hubCopySet_iff.mpr ⟨v, ?_⟩)
      have hteq : t = ⟨D - 1, by omega⟩ := Fin.ext (by omega)
      rw [hteq]

theorem hubPot_adj_le {i : Fin k} {x y : HubVert VJ VH k D}
    (hx : x ∈ hubBlockSet (VH := VH) a D i) (hy : y ∈ hubBlockSet a D i)
    (hadj : (hubBlock J a D H).Adj x y) :
    hubPot y ≤ hubPot x + 1 := by
  rcases mem_hubBlockSet_iff.mp hx with rfl | ⟨u, s, rfl⟩
  · rcases mem_hubBlockSet_iff.mp hy with rfl | ⟨v, t, rfl⟩
    · exact absurd hadj (SimpleGraph.irrefl _)
    · rcases hadj with ⟨_, ht0⟩
      simp [hubPot, ht0]
  · rcases mem_hubBlockSet_iff.mp hy with rfl | ⟨v, t, rfl⟩
    · simp [hubPot]
    · rcases hadj with ⟨_, ⟨_, hst⟩ | ⟨hs, ht, _⟩⟩ <;> simp [hubPot] <;> omega

theorem hubPot_walk_le {S : Finset (HubVert VJ VH k D)} {i : Fin k} :
    ∀ {x y : (S : Set (HubVert VJ VH k D))}
      (p : ((hubBlock J a D H).induce (S : Set _)).Walk x y),
      (∀ z ∈ p.support, z.1 ∈ hubBlockSet a D i) →
      hubPot x.1 ≤ hubPot y.1 + p.length
  | _, _, .nil, _ => by simp
  | x, _, @Walk.cons _ _ _ w _ hadj rest, hmem => by
    have hx := hmem x (Walk.start_mem_support _)
    have hw := hmem w (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
    have hstep := hubPot_adj_le (J := J) (H := H) hw hx hadj.symm
    have ih := hubPot_walk_le rest fun z hz => hmem z (List.mem_cons_of_mem _ hz)
    simp only [Walk.length_cons]; omega

private theorem hubRayStep_adj {S : Finset (HubVert VJ VH k D)} {i : Fin k}
    (hBS : hubBlockSet (VH := VH) a D i ⊆ S) (u : VH) (n : ℕ) (hn : n + 1 < D) :
    ((hubBlock J a D H).induce (S : Set _)).Adj
      ⟨.inr (i, u, ⟨n, Nat.lt_of_succ_lt hn⟩), hBS (inr_mem_hubBlockSet a i u _)⟩
      ⟨.inr (i, u, ⟨n + 1, hn⟩), hBS (inr_mem_hubBlockSet a i u ⟨n + 1, hn⟩)⟩ :=
  ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩

/-- Private ray walk from `inl (a i)` to `inr (i, u, ⟨n, hn⟩)` of exact length `n + 1`. -/
def hubRayWalkAux {S : Finset (HubVert VJ VH k D)} {i : Fin k}
    (hBS : hubBlockSet (VH := VH) a D i ⊆ S) (u : VH) :
    ∀ (n : ℕ) (hn : n < D),
      ((hubBlock J a D H).induce (S : Set _)).Walk
        ⟨.inl (a i), hBS (apex_mem_hubBlockSet a D i)⟩
        ⟨.inr (i, u, ⟨n, hn⟩), hBS (inr_mem_hubBlockSet a i u ⟨n, hn⟩)⟩
  | 0, hn =>
    let hadj : ((hubBlock J a D H).induce (S : Set _)).Adj
        ⟨.inl (a i), hBS (apex_mem_hubBlockSet a D i)⟩
        ⟨.inr (i, u, ⟨0, hn⟩), hBS (inr_mem_hubBlockSet a i u ⟨0, hn⟩)⟩ := ⟨rfl, rfl⟩
    Walk.cons hadj .nil
  | n + 1, hn =>
    (hubRayWalkAux hBS u n (Nat.lt_of_succ_lt hn)).append
      (Walk.cons (hubRayStep_adj hBS u n hn) .nil)

theorem hubRayWalkAux_length {S : Finset (HubVert VJ VH k D)} {i : Fin k}
    (hBS : hubBlockSet (VH := VH) a D i ⊆ S) (u : VH) :
    ∀ (n : ℕ) (hn : n < D), (hubRayWalkAux (J := J) (H := H) hBS u n hn).length = n + 1
  | 0, _ => rfl
  | n + 1, hn => by
    rw [hubRayWalkAux, Walk.length_append, Walk.length_cons, Walk.length_nil,
      hubRayWalkAux_length hBS u n (Nat.lt_of_succ_lt hn)]

theorem hubBlock_dist_from_apex_le {S : Finset (HubVert VJ VH k D)} {i : Fin k}
    (hBS : hubBlockSet (VH := VH) a D i ⊆ S) {x : HubVert VJ VH k D}
    (hx : x ∈ hubBlockSet a D i) :
    ((hubBlock J a D H).induce (S : Set _)).dist
      ⟨.inl (a i), hBS (apex_mem_hubBlockSet a D i)⟩ ⟨x, hBS hx⟩ ≤ hubPot x := by
  rcases mem_hubBlockSet_iff.mp hx with rfl | ⟨u, s, rfl⟩
  · simp [hubPot]
  · calc ((hubBlock J a D H).induce (S : Set _)).dist _ _
        ≤ (hubRayWalkAux (J := J) (H := H) hBS u s.val s.isLt).length := dist_le _
      _ = s.val + 1 := hubRayWalkAux_length hBS u s.val s.isLt

theorem hubBlock_reachable_apex {S : Finset (HubVert VJ VH k D)} {i : Fin k}
    (hBS : hubBlockSet (VH := VH) a D i ⊆ S) {x : HubVert VJ VH k D}
    (hx : x ∈ hubBlockSet a D i) :
    ((hubBlock J a D H).induce (S : Set _)).Reachable
      ⟨.inl (a i), hBS (apex_mem_hubBlockSet a D i)⟩ ⟨x, hBS hx⟩ := by
  rcases mem_hubBlockSet_iff.mp hx with rfl | ⟨u, s, rfl⟩
  · exact Reachable.refl _
  · exact ⟨hubRayWalkAux hBS u s.val s.isLt⟩

/-- Splitting a walk exiting `B_i` at its first exit vertex, which must be `inl (a i)`. -/
private theorem walk_first_exit_hubBlock {S : Finset (HubVert VJ VH k D)} {i : Fin k}
    (haS : (Sum.inl (a i) : HubVert VJ VH k D) ∈ S) :
    ∀ {x r : (S : Set (HubVert VJ VH k D))}
      (p : ((hubBlock J a D H).induce (S : Set _)).Walk x r),
      x.1 ∈ hubBlockSet a D i → r.1 ∉ hubBlockSet a D i →
      ∃ (q1 : ((hubBlock J a D H).induce (S : Set _)).Walk x ⟨.inl (a i), haS⟩)
        (q2 : ((hubBlock J a D H).induce (S : Set _)).Walk ⟨.inl (a i), haS⟩ r),
        q1.length + q2.length = p.length ∧ ∀ z ∈ q1.support, z.1 ∈ hubBlockSet a D i
  | _, _, .nil, hx, hr => absurd hx hr
  | x, r, @Walk.cons _ _ _ w _ hadj rest, hx, hr => by
    by_cases hw : w.1 ∈ hubBlockSet a D i
    · obtain ⟨q1, q2, hlen, hmem⟩ := walk_first_exit_hubBlock haS rest hw hr
      refine ⟨Walk.cons hadj q1, q2, ?_, ?_⟩
      · simp only [Walk.length_cons]; omega
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hx
        · exact hmem z hz
    · have hxa : x = ⟨.inl (a i), haS⟩ :=
        Subtype.ext (hubBlock_boundary (J := J) (H := H) hx hw hadj)
      subst hxa
      refine ⟨.nil, Walk.cons hadj rest, by simp, ?_⟩
      intro z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact hx

/-- **Potential distance theorem:** for every intact block `B_i ⊆ C` in a connected induced
    subgraph `G[C]` and every root `r ∈ C \ B_i`, `dist_C(r, x) = dist_C(r, a_i) + φ(x)`. -/
theorem hubBlock_dist_eq {C : Finset (HubVert VJ VH k D)}
    (hCconn : ((hubBlock J a D H).induce (C : Set _)).Connected)
    {i : Fin k} (hBC : hubBlockSet (VH := VH) a D i ⊆ C)
    {r x : HubVert VJ VH k D} (hrC : r ∈ C) (hrB : r ∉ hubBlockSet a D i)
    (hxB : x ∈ hubBlockSet a D i) :
    bfsLayerOn (hubBlock J a D H) C r x =
      bfsLayerOn (hubBlock J a D H) C r (.inl (a i)) + hubPot x := by
  have haC : (Sum.inl (a i) : HubVert VJ VH k D) ∈ C := hBC (apex_mem_hubBlockSet a D i)
  have hxC : x ∈ C := hBC hxB
  rw [bfsLayerOn_of_mem hrC hxC, bfsLayerOn_of_mem hrC haC]
  apply Nat.le_antisymm
  · calc ((hubBlock J a D H).induce (C : Set _)).dist ⟨r, hrC⟩ ⟨x, hxC⟩
        ≤ ((hubBlock J a D H).induce (C : Set _)).dist ⟨r, hrC⟩ ⟨.inl (a i), haC⟩ +
          ((hubBlock J a D H).induce (C : Set _)).dist ⟨.inl (a i), haC⟩ ⟨x, hxC⟩ :=
          hCconn.dist_triangle
      _ ≤ _ + hubPot x := Nat.add_le_add_left (hubBlock_dist_from_apex_le hBC hxB) _
  · obtain ⟨p, hplen⟩ := hCconn.exists_walk_length_eq_dist ⟨r, hrC⟩ ⟨x, hxC⟩
    obtain ⟨q1, q2, hlen, hmem⟩ := walk_first_exit_hubBlock haC p.reverse hxB hrB
    have hpot : hubPot x ≤ 0 + q1.length := hubPot_walk_le q1 hmem
    have hda : ((hubBlock J a D H).induce (C : Set _)).dist ⟨r, hrC⟩ ⟨.inl (a i), haC⟩ ≤
        q2.reverse.length := dist_le _
    rw [Walk.length_reverse] at hda hlen
    omega

/-- **Isolated copy theorem:** in the `ℓ`-layer BFS window starting at `d + D`, the copy
    `H_i` is an exact isolated connected component isomorphic to `H` (`∀ ℓ ≥ 1`). -/
theorem hubCopy_paramLe_of_window {C : Finset (HubVert VJ VH k D)}
    (hD : 1 ≤ D) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hHconn : H.Connected)
    (hCconn : ((hubBlock J a D H).induce (C : Set _)).Connected)
    {i : Fin k} (hBC : hubBlockSet (VH := VH) a D i ⊆ C)
    {r : HubVert VJ VH k D} (hrC : r ∈ C) (hrB : r ∉ hubBlockSet a D i)
    {st bfs : Bool} {m : ℕ}
    (hw : ParamLe (hubBlock J a D H) ℓ st bfs
      (windowSet C (bfsLayerOn (hubBlock J a D H) C r) ℓ
        (bfsLayerOn (hubBlock J a D H) C r (.inl (a i)) + D)) m) :
    ParamLe H ℓ st bfs Finset.univ m := by
  let d := bfsLayerOn (hubBlock J a D H) C r (.inl (a i))
  let W := windowSet C (bfsLayerOn (hubBlock J a D H) C r) ℓ (d + D)
  let Hi := hubCopySet (VJ := VJ) (VH := VH) D hD i
  have hHiW : Hi ⊆ W := by
    intro x hx
    obtain ⟨u, rfl⟩ := mem_hubCopySet_iff.mp hx
    have hxB : (Sum.inr (i, u, ⟨D - 1, by omega⟩) : HubVert VJ VH k D) ∈ hubBlockSet a D i :=
      inr_mem_hubBlockSet a i u _
    rw [mem_windowSet_iff]
    refine ⟨hBC hxB, ?_, ?_⟩ <;>
      · rw [hubBlock_dist_eq hCconn hBC hrC hrB hxB]
        dsimp only [d, hubPot]
        omega
  obtain ⟨u₀⟩ := hHconn.nonempty
  have hHine : Hi.Nonempty := ⟨.inr (i, u₀, ⟨D - 1, by omega⟩), mem_hubCopySet_iff.mpr ⟨u₀, rfl⟩⟩
  have hHiconn : ((hubBlock J a D H).induce (Hi : Set _)).Connected := by
    let f : H →g (hubBlock J a D H).induce (Hi : Set _) :=
      { toFun := fun u => ⟨.inr (i, u, ⟨D - 1, by omega⟩), mem_hubCopySet_iff.mpr ⟨u, rfl⟩⟩
        map_rel' := fun hadj => (hubCopyEmb J a D hD H i).map_rel_iff.mpr hadj }
    refine hHconn.map f ?_
    rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := mem_hubCopySet_iff.mp hx
    exact ⟨u, rfl⟩
  have hclosed : ∀ x ∈ Hi, ∀ y ∈ W, (hubBlock J a D H).Adj x y → y ∈ Hi := by
    intro x hx y hy hadj
    obtain ⟨u, rfl⟩ := mem_hubCopySet_iff.mp hx
    rcases hubCopy_neighbor hadj with hyHi | ⟨hyB, hpot⟩
    · exact hyHi
    · exfalso
      have hyW := mem_windowSet_iff.mp hy
      rw [hubBlock_dist_eq hCconn hBC hrC hrB hyB, hpot] at hyW
      dsimp only [d] at hyW
      omega
  have hHiLe : ParamLe (hubBlock J a D H) ℓ st bfs Hi m :=
    ParamLe.of_closed_connected_subset hHiW hHine hHiconn hclosed hw
  exact (paramLe_iff_of_emb (hubCopyEmb J a D hD H i) Finset.univ m).mpr hHiLe

end StructureLemmas

/-! ### Intact Blocks, Main Component `C_X`, and Additive `HubBlockLowerBound` -/

section LowerBoundEngine

variable {VJ VH : Type*} [Fintype VJ] [DecidableEq VJ] [Fintype VH] [DecidableEq VH]
variable {k D : ℕ} {J : SimpleGraph VJ} {a : Fin k → VJ} {H : SimpleGraph VH}

/-- Indices `i : Fin k` whose attached block `B_i` avoids the deletion set `X`. -/
def intactIndices (a : Fin k → VJ) (D : ℕ) (X : Finset (HubVert VJ VH k D)) :
    Finset (Fin k) :=
  Finset.univ.filter fun i => Disjoint (hubBlockSet a D i) X

theorem mem_intactIndices_iff {X : Finset (HubVert VJ VH k D)} {i : Fin k} :
    i ∈ intactIndices a D X ↔ Disjoint (hubBlockSet a D i) X := by
  simp [intactIndices]

theorem hubBlockSet_subset_sdiff_of_intact {X : Finset (HubVert VJ VH k D)} {i : Fin k}
    (hi : i ∈ intactIndices a D X) :
    hubBlockSet a D i ⊆ Finset.univ \ X := by
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp
    (mem_intactIndices_iff.mp hi) hx⟩

/-- Additive intact-block count: `k ≤ |X| + |intactIndices a D X|`. -/
theorem card_intactIndices_ge (ha : Function.Injective a) (X : Finset (HubVert VJ VH k D)) :
    k ≤ X.card + (intactIndices a D X).card := by
  classical
  let bad := Finset.univ \ intactIndices a D X
  have hbad_mem : ∀ i ∈ bad, (hubBlockSet a D i ∩ X).Nonempty := by
    intro i hi
    have hnd : ¬ Disjoint (hubBlockSet a D i) X := by
      rw [Finset.mem_sdiff, mem_intactIndices_iff] at hi
      exact hi.2
    exact Finset.not_disjoint_iff_nonempty_inter.mp hnd
  let wit : Fin k → HubVert VJ VH k D := fun i =>
    if h : i ∈ bad then (hbad_mem i h).choose else .inl (a i)
  have hwit_mem : ∀ i ∈ bad, wit i ∈ hubBlockSet a D i ∩ X := fun i hi => by
    simp only [wit, hi, ↓reduceDIte]
    exact (hbad_mem i hi).choose_spec
  have hbad_le : bad.card ≤ X.card := by
    have hinj : Set.InjOn wit (bad : Set (Fin k)) := fun i hi j hj heq => by
      by_contra hij
      have hwi := (Finset.mem_inter.mp (hwit_mem i hi)).1
      have hwj := (Finset.mem_inter.mp (hwit_mem j hj)).1
      rw [heq] at hwi
      exact Finset.disjoint_left.mp (hubBlockSet_disjoint ha hij) hwi hwj
    have himg : bad.image wit ⊆ X := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_inter.mp (hwit_mem i hi)).2
    calc bad.card = (bad.image wit).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ X.card := Finset.card_le_card himg
  have hsum : (intactIndices a D X).card + bad.card = k := by
    have hsub : intactIndices a D X ⊆ Finset.univ := Finset.subset_univ _
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard_eq
    change bad.card + (intactIndices a D X).card = k at hcard_eq
    omega
  omega

/-- Pick an intact block avoiding any single vertex `r` whenever `|X| + 2 ≤ k`. -/
theorem exists_intact_notMem (ha : Function.Injective a) {X : Finset (HubVert VJ VH k D)}
    (hX : X.card + 2 ≤ k) (r : HubVert VJ VH k D) :
    ∃ i ∈ intactIndices a D X, r ∉ hubBlockSet a D i := by
  have h2 : 1 < (intactIndices a D X).card := by
    have := card_intactIndices_ge ha X; omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp h2
  by_cases hr1 : r ∈ hubBlockSet a D i₁
  · exact ⟨i₂, hi₂, fun hr2 => Finset.disjoint_left.mp (hubBlockSet_disjoint ha hne) hr1 hr2⟩
  · exact ⟨i₁, hi₁, hr1⟩

/-- The unique connected component `C_X` of `G - X` containing all intact blocks. -/
noncomputable def hubComp (J : SimpleGraph VJ) (a : Fin k → VJ) (D : ℕ) (H : SimpleGraph VH)
    (X : Finset (HubVert VJ VH k D)) (i₀ : Fin k) (hi₀ : i₀ ∈ intactIndices a D X) :
    Finset (HubVert VJ VH k D) :=
  compFinset (hubBlock J a D H) (Finset.univ \ X)
    (((hubBlock J a D H).induce ((Finset.univ \ X : Finset _) : Set _)).connectedComponentMk
      ⟨.inl (a i₀), hubBlockSet_subset_sdiff_of_intact hi₀ (apex_mem_hubBlockSet a D i₀)⟩)

/-- Push a walk in `J - Y` into `(hubBlock J a D H)[univ \ X]` where `Y = {y | inl y ∈ X}`. -/
private def pushHubWalk {X : Finset (HubVert VJ VH k D)}
    {Y : Finset VJ} (hYX : ∀ y : VJ, y ∉ Y → (Sum.inl y : HubVert VJ VH k D) ∉ X) :
    ∀ {u v : ((Finset.univ \ Y : Finset VJ) : Set VJ)},
      (J.induce ((Finset.univ \ Y : Finset VJ) : Set VJ)).Walk u v →
      ((hubBlock J a D H).induce ((Finset.univ \ X : Finset _) : Set _)).Walk
        ⟨.inl u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hYX u.1 (Finset.mem_sdiff.mp u.2).2⟩⟩
        ⟨.inl v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hYX v.1 (Finset.mem_sdiff.mp v.2).2⟩⟩
  | _, _, .nil => .nil
  | u, _, @Walk.cons _ _ _ w _ hadj rest =>
    let h' : ((hubBlock J a D H).induce ((Finset.univ \ X : Finset _) : Set _)).Adj
        ⟨.inl u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hYX u.1 (Finset.mem_sdiff.mp u.2).2⟩⟩
        ⟨.inl w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hYX w.1 (Finset.mem_sdiff.mp w.2).2⟩⟩ :=
      hadj
    Walk.cons h' (pushHubWalk hYX rest)

theorem hubBlockSet_subset_hubComp (hrob : IsKRobust J a)
    {X : Finset (HubVert VJ VH k D)} (hX : X.card + 2 ≤ k)
    {i₀ i : Fin k} (hi₀ : i₀ ∈ intactIndices a D X) (hi : i ∈ intactIndices a D X) :
    hubBlockSet a D i ⊆ hubComp J a D H X i₀ hi₀ := by
  let Y : Finset VJ := Finset.univ.filter fun y => (Sum.inl y : HubVert VJ VH k D) ∈ X
  have hYcard : Y.card ≤ k - 2 := by
    have himg : Y.image (Sum.inl : VJ → HubVert VJ VH k D) ⊆ X := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hy).2
    have hle : Y.card ≤ X.card := by
      calc Y.card = (Y.image (Sum.inl : VJ → HubVert VJ VH k D)).card :=
            (Finset.card_image_of_injective Y Sum.inl_injective).symm
        _ ≤ X.card := Finset.card_le_card himg
    omega
  have hai₀ : a i₀ ∉ Y := fun h =>
    (Finset.mem_sdiff.mp (hubBlockSet_subset_sdiff_of_intact hi₀ (apex_mem_hubBlockSet a D i₀))).2
      (Finset.mem_filter.mp h).2
  have hai : a i ∉ Y := fun h =>
    (Finset.mem_sdiff.mp (hubBlockSet_subset_sdiff_of_intact hi (apex_mem_hubBlockSet a D i))).2
      (Finset.mem_filter.mp h).2
  have hYX : ∀ y : VJ, y ∉ Y → (Sum.inl y : HubVert VJ VH k D) ∉ X := fun y hy hx =>
    hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  obtain ⟨pJ⟩ := hrob.2 Y hYcard i i₀ hai hai₀
  have hreach_apex :
      ((hubBlock J a D H).induce ((Finset.univ \ X : Finset _) : Set _)).Reachable
        ⟨.inl (a i), hubBlockSet_subset_sdiff_of_intact hi (apex_mem_hubBlockSet a D i)⟩
        ⟨.inl (a i₀), hubBlockSet_subset_sdiff_of_intact hi₀ (apex_mem_hubBlockSet a D i₀)⟩ :=
    ⟨pushHubWalk hYX pJ⟩
  intro x hx
  have hxS := hubBlockSet_subset_sdiff_of_intact hi hx
  rw [hubComp, mem_compFinset_iff]
  refine ⟨hxS, ConnectedComponent.eq.mpr ?_⟩
  exact (hubBlock_reachable_apex (hubBlockSet_subset_sdiff_of_intact hi) hx).symm.trans hreach_apex

theorem hubComp_eq_of_intact (hrob : IsKRobust J a)
    {X : Finset (HubVert VJ VH k D)} (hX : X.card + 2 ≤ k)
    {i₀ i₁ : Fin k} (hi₀ : i₀ ∈ intactIndices a D X) (hi₁ : i₁ ∈ intactIndices a D X) :
    hubComp J a D H X i₀ hi₀ = hubComp J a D H X i₁ hi₁ := by
  have hmem : (Sum.inl (a i₁) : HubVert VJ VH k D) ∈ hubComp J a D H X i₀ hi₀ :=
    hubBlockSet_subset_hubComp hrob hX hi₀ hi₁ (apex_mem_hubBlockSet a D i₁)
  obtain ⟨_, heq⟩ := mem_compFinset_iff.mp hmem
  simp only [hubComp, ← heq]

omit [Fintype VJ] [DecidableEq VJ] [DecidableEq VH] in
theorem not_isCliqueOn_of_hubCopy_subset {S : Finset (HubVert VJ VH k D)}
    (hD : 1 ≤ D) (hHncl : ¬ IsCliqueOn H Finset.univ) {i : Fin k}
    (hsub : hubCopySet D hD i ⊆ S) :
    ¬ IsCliqueOn (hubBlock J a D H) S := by
  intro hcl; apply hHncl
  intro u _ v _ huv
  have hu : (hubCopyEmb J a D hD H i) u ∈ S :=
    hsub (mem_hubCopySet_iff.mpr ⟨u, rfl⟩)
  have hv : (hubCopyEmb J a D hD H i) v ∈ S :=
    hsub (mem_hubCopySet_iff.mpr ⟨v, rfl⟩)
  exact (hubCopyEmb J a D hD H i).map_rel_iff.mp
    (hcl _ hu _ hv fun h => huv ((hubCopyEmb J a D hD H i).injective h))

/-- Unified downward-induction core of `HubBlockLowerBound` (simultaneously for every
    `ℓ ≥ 1` and both `st = true` [`bfs*_ℓ`] and `st = false` [`bfs_ℓ`]). -/
theorem hubBlock_paramLe_inv_on
    (hD : 1 ≤ D) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hrob : IsKRobust J a) (hHconn : H.Connected) (hHncl : ¬ IsCliqueOn H Finset.univ)
    {st : Bool} :
    ∀ (gap : ℕ) (X : Finset (HubVert VJ VH k D)),
      X.card + 2 + gap = k →
      ∀ (i₀ : Fin k) (hi₀ : i₀ ∈ intactIndices a D X) (m : ℕ),
        ParamLe (hubBlock J a D H) ℓ st true (hubComp J a D H X i₀ hi₀) m →
        X.card + m < k + (if st then 0 else 1) →
        1 ≤ m ∧ ParamLe H ℓ st true Finset.univ (m - 1) := by
  intro gap
  induction gap with
  | zero =>
    intro X hX i₀ hi₀ m hm hlt
    have hX2 : X.card + 2 ≤ k := by omega
    have hCXconn : ((hubBlock J a D H).induce (hubComp J a D H X i₀ hi₀ : Set _)).Connected :=
      compFinset_connected (hubBlock J a D H) (Finset.univ \ X) _
    have hCXncl : ¬ IsCliqueOn (hubBlock J a D H) (hubComp J a D H X i₀ hi₀) :=
      not_isCliqueOn_of_hubCopy_subset hD hHncl
        ((hubCopySet_subset_hubBlockSet a hD i₀).trans
          (hubBlockSet_subset_hubComp hrob hX2 hi₀ hi₀))
    generalize hCeq : hubComp J a D H X i₀ hi₀ = CX at hm hCXconn hCXncl
    cases hm.inv with
    | empty _ => exact absurd rfl (connected_nonempty hCXconn).ne_empty
    | clique _ _ hcl _ _ => exact absurd hcl hCXncl
    | disconn _ _ hnc _ _ => exact absurd hCXconn hnc
    | del _ _ _ r hr m₁ hsub =>
      exfalso
      obtain ⟨i₁, hi₁, hri₁⟩ := exists_intact_notMem hrob.1 hX2 r
      have hBC : hubBlockSet a D i₁ ⊆ CX := hCeq ▸ hubBlockSet_subset_hubComp hrob hX2 hi₀ hi₁
      have hBer : hubBlockSet a D i₁ ⊆ CX.erase r := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hri₁ (h ▸ hx), hBC hx⟩
      let a₁ : (CX.erase r : Set (HubVert VJ VH k D)) :=
        ⟨Sum.inl (a i₁), hBer (apex_mem_hubBlockSet a D i₁)⟩
      let K := compFinset (hubBlock J a D H) (CX.erase r)
        (((hubBlock J a D H).induce (CX.erase r : Set _)).connectedComponentMk a₁)
      have hBK : hubBlockSet a D i₁ ⊆ K := fun x hx =>
        mem_compFinset_iff.mpr ⟨hBer hx,
          ConnectedComponent.eq.mpr (hubBlock_reachable_apex hBer hx).symm⟩
      have hKconn : ((hubBlock J a D H).induce (K : Set _)).Connected :=
        compFinset_connected (hubBlock J a D H) (CX.erase r) _
      have hKncl : ¬ IsCliqueOn (hubBlock J a D H) K :=
        not_isCliqueOn_of_hubCopy_subset hD hHncl
          ((hubCopySet_subset_hubBlockSet a hD i₁).trans hBK)
      have hKLe : ParamLe (hubBlock J a D H) ℓ st true K m₁ :=
        ParamLe.of_closed_connected_subset (compFinset_subset _ _ _) (compFinset_nonempty _ _ _)
          hKconn (fun _ hu _ hv h => compFinset_closed _ hu hv h) hsub
      cases st
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlt
        exact ParamLe.not_one_of_connected_not_clique_unstarred hℓ hKconn hKncl
          (hKLe.mono_k (by omega))
      · simp only [↓reduceIte] at hlt
        have hm1 : m₁ = 0 := by omega
        subst hm1
        exact ParamLe.not_zero_of_connected_not_clique hKconn hKncl hKLe
    | lay _ _ _ layer _ _ hbfs m₁ hw =>
      obtain ⟨r, hrCX, hreq⟩ := hbfs rfl
      obtain ⟨i₁, hi₁, hri₁⟩ := exists_intact_notMem hrob.1 hX2 r
      have hBC : hubBlockSet a D i₁ ⊆ CX := hCeq ▸ hubBlockSet_subset_hubComp hrob hX2 hi₀ hi₁
      let iw := bfsLayerOn (hubBlock J a D H) CX r (.inl (a i₁)) + D
      have hweq := windowSet_congr (ℓ := ℓ) (i := iw) hreq
      refine ⟨Nat.succ_pos _, ?_⟩
      simpa only [Nat.add_sub_cancel] using
        hubCopy_paramLe_of_window hD hℓ hHconn hCXconn hBC hrCX hri₁ (hweq ▸ hw iw)
  | succ gap ih =>
    intro X hX i₀ hi₀ m hm hlt
    have hX2 : X.card + 2 ≤ k := by omega
    have hCXconn : ((hubBlock J a D H).induce (hubComp J a D H X i₀ hi₀ : Set _)).Connected :=
      compFinset_connected (hubBlock J a D H) (Finset.univ \ X) _
    have hCXncl : ¬ IsCliqueOn (hubBlock J a D H) (hubComp J a D H X i₀ hi₀) :=
      not_isCliqueOn_of_hubCopy_subset hD hHncl
        ((hubCopySet_subset_hubBlockSet a hD i₀).trans
          (hubBlockSet_subset_hubComp hrob hX2 hi₀ hi₀))
    generalize hCeq : hubComp J a D H X i₀ hi₀ = CX at hm hCXconn hCXncl
    cases hm.inv with
    | empty _ => exact absurd rfl (connected_nonempty hCXconn).ne_empty
    | clique _ _ hcl _ _ => exact absurd hcl hCXncl
    | disconn _ _ hnc _ _ => exact absurd hCXconn hnc
    | del _ _ _ r hr m₁ hsub =>
      have hrNotX : r ∉ X :=
        (Finset.mem_sdiff.mp (compFinset_subset _ _ _ (hCeq.symm ▸ hr))).2
      let X' := insert r X
      have hX'card : X'.card = X.card + 1 := Finset.card_insert_of_notMem hrNotX
      obtain ⟨i₁, hi₁, hri₁⟩ := exists_intact_notMem hrob.1 hX2 r
      have hi₁' : i₁ ∈ intactIndices a D X' := by
        rw [mem_intactIndices_iff, Finset.disjoint_insert_right]
        exact ⟨hri₁, mem_intactIndices_iff.mp hi₁⟩
      let CX' := hubComp J a D H X' i₁ hi₁'
      have hsub_sdiff : Finset.univ \ X' ⊆ Finset.univ \ X := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem h)⟩
      have hCX'sub : CX' ⊆ CX.erase r := by
        intro x hx
        obtain ⟨hxS', heq⟩ := mem_compFinset_iff.mp hx
        have hxr : x ≠ r := fun h =>
          (Finset.mem_sdiff.mp hxS').2 (h ▸ Finset.mem_insert_self r X)
        refine Finset.mem_erase.mpr ⟨hxr, ?_⟩
        rw [← hCeq, hubComp_eq_of_intact hrob hX2 hi₀ hi₁, hubComp, mem_compFinset_iff]
        refine ⟨hsub_sdiff hxS', ConnectedComponent.eq.mpr ?_⟩
        obtain ⟨p⟩ := ConnectedComponent.exact heq
        exact ⟨walkInduceMono hsub_sdiff p⟩
      have hCX'closed : ∀ x ∈ CX', ∀ y ∈ CX.erase r, (hubBlock J a D H).Adj x y → y ∈ CX' := by
        intro x hx y hy hadj
        have hyS : y ∈ Finset.univ \ X :=
          compFinset_subset _ _ _ (hCeq.symm ▸ Finset.mem_of_mem_erase hy)
        have hyS' : y ∈ Finset.univ \ X' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          rcases Finset.mem_insert.mp h with rfl | hyX
          · exact Finset.ne_of_mem_erase hy rfl
          · exact (Finset.mem_sdiff.mp hyS).2 hyX⟩
        exact compFinset_closed _ hx hyS' hadj
      have hCX'Le : ParamLe (hubBlock J a D H) ℓ st true CX' m₁ :=
        ParamLe.of_closed_connected_subset hCX'sub (compFinset_nonempty _ _ _)
          (compFinset_connected _ _ _) hCX'closed hsub
      obtain ⟨_, hHm⟩ := ih X' (by omega) i₁ hi₁' m₁ hCX'Le (by omega)
      refine ⟨Nat.succ_pos _, ?_⟩
      simpa only [Nat.add_sub_cancel] using hHm.mono_k (Nat.sub_le m₁ 1)
    | lay _ _ _ layer _ _ hbfs m₁ hw =>
      obtain ⟨r, hrCX, hreq⟩ := hbfs rfl
      obtain ⟨i₁, hi₁, hri₁⟩ := exists_intact_notMem hrob.1 hX2 r
      have hBC : hubBlockSet a D i₁ ⊆ CX := hCeq ▸ hubBlockSet_subset_hubComp hrob hX2 hi₀ hi₁
      let iw := bfsLayerOn (hubBlock J a D H) CX r (.inl (a i₁)) + D
      have hweq := windowSet_congr (ℓ := ℓ) (i := iw) hreq
      refine ⟨Nat.succ_pos _, ?_⟩
      simpa only [Nat.add_sub_cancel] using
        hubCopy_paramLe_of_window hD hℓ hHconn hCXconn hBC hrCX hri₁ (hweq ▸ hw iw)

/-- Additive component invariant for `bfs*_ℓ` (zero `ℕ` truncated subtraction). -/
theorem hubBlock_lower_bound_on_starred
    (hD : 1 ≤ D) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hrob : IsKRobust J a) (hHconn : H.Connected) (hHncl : ¬ IsCliqueOn H Finset.univ)
    {X : Finset (HubVert VJ VH k D)} (hX : X.card + 2 ≤ k)
    {i₀ : Fin k} (hi₀ : i₀ ∈ intactIndices a D X) :
    min k (1 + bfsStarVal H ℓ) ≤
      X.card + paramVal (hubBlock J a D H) ℓ true true (hubComp J a D H X i₀ hi₀) := by
  set m := paramVal (hubBlock J a D H) ℓ true true (hubComp J a D H X i₀ hi₀)
  by_cases hmk : k ≤ X.card + m
  · exact (min_le_left _ _).trans hmk
  · push Not at hmk
    have hm : ParamLe (hubBlock J a D H) ℓ true true (hubComp J a D H X i₀ hi₀) m :=
      paramLe_iff_paramVal_le.mpr le_rfl
    obtain ⟨hm1, hHle⟩ := hubBlock_paramLe_inv_on hD hℓ hrob hHconn hHncl
      (k - (X.card + 2)) X (by omega) i₀ hi₀ m hm (by simpa using hmk)
    have hHv : bfsStarVal H ℓ ≤ m - 1 := paramLe_iff_paramVal_le.mp hHle
    exact (min_le_right _ _).trans (by omega)

/-- Additive component invariant for `bfs_ℓ` (zero `ℕ` truncated subtraction). -/
theorem hubBlock_lower_bound_on_unstarred
    (hD : 1 ≤ D) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hrob : IsKRobust J a) (hHconn : H.Connected) (hHncl : ¬ IsCliqueOn H Finset.univ)
    {X : Finset (HubVert VJ VH k D)} (hX : X.card + 2 ≤ k)
    {i₀ : Fin k} (hi₀ : i₀ ∈ intactIndices a D X) :
    min (k + 1) (1 + bfsVal H ℓ) ≤
      X.card + paramVal (hubBlock J a D H) ℓ false true (hubComp J a D H X i₀ hi₀) := by
  set m := paramVal (hubBlock J a D H) ℓ false true (hubComp J a D H X i₀ hi₀)
  by_cases hmk : k + 1 ≤ X.card + m
  · exact (min_le_left _ _).trans hmk
  · push Not at hmk
    have hm : ParamLe (hubBlock J a D H) ℓ false true (hubComp J a D H X i₀ hi₀) m :=
      paramLe_iff_paramVal_le.mpr le_rfl
    obtain ⟨hm1, hHle⟩ := hubBlock_paramLe_inv_on hD hℓ hrob hHconn hHncl
      (k - (X.card + 2)) X (by omega) i₀ hi₀ m hm (by simpa using hmk)
    have hHv : bfsVal H ℓ ≤ m - 1 := paramLe_iff_paramVal_le.mp hHle
    exact (min_le_right _ _).trans (by omega)

/-- Full-graph **`HubBlockLowerBound`** for `bfs*_ℓ` (simultaneously for all `ℓ ≥ 1`). -/
theorem hubBlock_bfsStar_ge
    (hk : 2 ≤ k) (hD : 1 ≤ D) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hrob : IsKRobust J a) (hHconn : H.Connected) (hHncl : ¬ IsCliqueOn H Finset.univ) :
    min k (1 + bfsStarVal H ℓ) ≤ bfsStarVal (hubBlock J a D H) ℓ := by
  let i₀ : Fin k := ⟨0, by omega⟩
  have hi₀ : i₀ ∈ intactIndices (VH := VH) a D ∅ := by simp [intactIndices]
  have hinv := hubBlock_lower_bound_on_starred (J := J) (H := H) hD hℓ hrob hHconn hHncl
    (X := ∅) (by simpa using hk) hi₀
  simp only [Finset.card_empty, zero_add] at hinv
  have hcomp_le : paramVal (hubBlock J a D H) ℓ true true (hubComp J a D H ∅ i₀ hi₀) ≤
      bfsStarVal (hubBlock J a D H) ℓ := by
    rw [← paramLe_iff_paramVal_le]
    have huniv : ParamLe (hubBlock J a D H) ℓ true true Finset.univ
        (bfsStarVal (hubBlock J a D H) ℓ) := paramLe_iff_paramVal_le.mpr le_rfl
    rw [show (Finset.univ : Finset (HubVert VJ VH k D)) = Finset.univ \ ∅ by simp] at huniv
    exact ParamLe.of_closed_connected_subset (compFinset_subset _ _ _) (compFinset_nonempty _ _ _)
      (compFinset_connected _ _ _) (fun _ hu _ hv h => compFinset_closed _ hu hv h) huniv
  exact hinv.trans hcomp_le

/-- Full-graph **`HubBlockLowerBound`** for `bfs_ℓ` (simultaneously for all `ℓ ≥ 1`). -/
theorem hubBlock_bfs_ge
    (hk : 2 ≤ k) (hD : 1 ≤ D) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hrob : IsKRobust J a) (hHconn : H.Connected) (hHncl : ¬ IsCliqueOn H Finset.univ) :
    min (k + 1) (1 + bfsVal H ℓ) ≤ bfsVal (hubBlock J a D H) ℓ := by
  let i₀ : Fin k := ⟨0, by omega⟩
  have hi₀ : i₀ ∈ intactIndices (VH := VH) a D ∅ := by simp [intactIndices]
  have hinv := hubBlock_lower_bound_on_unstarred (J := J) (H := H) hD hℓ hrob hHconn hHncl
    (X := ∅) (by simpa using hk) hi₀
  simp only [Finset.card_empty, zero_add] at hinv
  have hcomp_le : paramVal (hubBlock J a D H) ℓ false true (hubComp J a D H ∅ i₀ hi₀) ≤
      bfsVal (hubBlock J a D H) ℓ := by
    rw [← paramLe_iff_paramVal_le]
    have huniv : ParamLe (hubBlock J a D H) ℓ false true Finset.univ
        (bfsVal (hubBlock J a D H) ℓ) := paramLe_iff_paramVal_le.mpr le_rfl
    rw [show (Finset.univ : Finset (HubVert VJ VH k D)) = Finset.univ \ ∅ by simp] at huniv
    exact ParamLe.of_closed_connected_subset (compFinset_subset _ _ _) (compFinset_nonempty _ _ _)
      (compFinset_connected _ _ _) (fun _ hu _ hv h => compFinset_closed _ hu hv h) huniv
  exact hinv.trans hcomp_le

/-- Induction step corollary: `bfs*_ℓ(H) ≥ k - 1 → bfs*_ℓ(J ⋈_D H) ≥ k`. -/
theorem hubBlock_bfsStar_step
    (hk : 2 ≤ k) (hD : 1 ≤ D) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hrob : IsKRobust J a) (hHconn : H.Connected) (hHncl : ¬ IsCliqueOn H Finset.univ)
    (hH : k - 1 ≤ bfsStarVal H ℓ) :
    k ≤ bfsStarVal (hubBlock J a D H) ℓ := by
  have := hubBlock_bfsStar_ge hk hD hℓ hrob hHconn hHncl
  omega

/-- Induction step corollary: `bfs_ℓ(H) ≥ k → bfs_ℓ(J ⋈_D H) ≥ k + 1`. -/
theorem hubBlock_bfs_step
    (hk : 2 ≤ k) (hD : 1 ≤ D) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hrob : IsKRobust J a) (hHconn : H.Connected) (hHncl : ¬ IsCliqueOn H Finset.univ)
    (hH : k ≤ bfsVal H ℓ) :
    k + 1 ≤ bfsVal (hubBlock J a D H) ℓ := by
  have := hubBlock_bfs_ge hk hD hℓ hrob hHconn hHncl
  omega

/-- If the hub graph `J` is connected, then `hubBlock J a D H` is connected. -/
theorem hubBlock_connected (hJ : J.Connected) :
    (hubBlock J a D H).Connected := by
  obtain ⟨v₀⟩ := hJ.nonempty
  have : Nonempty (HubVert VJ VH k D) := ⟨.inl v₀⟩
  have hto_inl : ∀ x : HubVert VJ VH k D,
      ∃ y : VJ, (hubBlock J a D H).Reachable x (.inl y) := by
    intro x
    cases x with
    | inl y => exact ⟨y, Reachable.refl _⟩
    | inr p =>
      rcases p with ⟨i, u, s⟩
      refine ⟨a i, ?_⟩
      obtain ⟨pw⟩ := hubBlock_reachable_apex (J := J) (H := H) (S := Finset.univ)
        (Finset.subset_univ _) (inr_mem_hubBlockSet a i u s)
      let fU : (hubBlock J a D H).induce ((Finset.univ : Finset (HubVert VJ VH k D)) : Set _) →g
          hubBlock J a D H :=
        ⟨Subtype.val, fun h => h⟩
      exact ⟨(pw.map fU).reverse⟩
  refine Connected.mk fun x y => ?_
  obtain ⟨ux, hux⟩ := hto_inl x
  obtain ⟨uy, huy⟩ := hto_inl y
  obtain ⟨pJ⟩ := hJ ux uy
  let fJ : J →g hubBlock J a D H := ⟨Sum.inl, fun h => h⟩
  have hxy : (hubBlock J a D H).Reachable (.inl ux) (.inl uy) := ⟨pJ.map fJ⟩
  exact hux.trans (hxy.trans huy.symm)

omit [DecidableEq VJ] [DecidableEq VH] in
/-- If `k ≥ 1`, `D ≥ 1`, and `H` is non-complete, then `hubBlock J a D H` is non-complete. -/
theorem hubBlock_not_clique (hk : 1 ≤ k) (hD : 1 ≤ D) (hHncl : ¬ IsCliqueOn H Finset.univ) :
    ¬ IsCliqueOn (hubBlock J a D H) Finset.univ :=
  not_isCliqueOn_of_hubCopy_subset hD hHncl (i := ⟨0, hk⟩) (Finset.subset_univ _)

end LowerBoundEngine

end IteratedLayerings
