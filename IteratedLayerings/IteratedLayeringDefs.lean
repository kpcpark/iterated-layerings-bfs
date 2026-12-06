import IteratedLayerings.IteratedLayeringStatement

/-!
# Iterated Layerings — Core Definitions, Value Recursion, and Foundational Lemmas

This module develops the foundational API for `ParamLe` defined in
`IteratedLayeringStatement.lean`:
- Equivalence between the Knaster–Tarski least fixed point `ParamLe` and the recursive
  `Prop`-valued inductive predicate `ParamLeInd`.
- Induced-subgraph component (`compFinset`), window (`windowSet`), and BFS distance
  (`bfsLayerOn`) lemmas.
- Monotonicity, inversion, closed-component restriction, Observation 1.2 (`DeleteOne`),
  totality / Lemma 2.8 (`LAY-vertices`), exact `ℕ`-valued `paramVal` equivalence,
  Lemma 1.4 (`lay-LAY`) comparisons, induced-subgraph isomorphism transport, and
  Lemmas 3.11 (`bfs1bipartite`), 3.12 (`LAY-chi`), and 7.1 (`Trees` / forests).
-/

namespace IteratedLayerings

open Finset SimpleGraph

section CoreInductive

variable {V : Type*} [DecidableEq V]

/-- Recursive `Prop`-valued inductive predicate equivalent to `ParamLe`. -/
inductive ParamLeInd (G : SimpleGraph V) (ℓ : ℕ) (starred bfsOnly : Bool) :
    Finset V → ℕ → Prop
  | empty (k : ℕ) :
      ParamLeInd G ℓ starred bfsOnly ∅ k
  | clique (S : Finset V) (hS : S.Nonempty) (hcl : IsCliqueOn G S) (k : ℕ)
      (hk : (if starred then 0 else S.card) ≤ k) :
      ParamLeInd G ℓ starred bfsOnly S k
  | disconn (S : Finset V) (hS : S.Nonempty) (hnc : ¬ (G.induce (S : Set V)).Connected)
      (k : ℕ)
      (hc : ∀ C : (G.induce (S : Set V)).ConnectedComponent,
        ParamLeInd G ℓ starred bfsOnly (compFinset G S C) k) :
      ParamLeInd G ℓ starred bfsOnly S k
  | del (S : Finset V) (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S)
      (r : V) (hr : r ∈ S) (k : ℕ)
      (hsub : ParamLeInd G ℓ starred bfsOnly (S.erase r) k) :
      ParamLeInd G ℓ starred bfsOnly S (k + 1)
  | lay (S : Finset V) (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S)
      (layer : V → ℕ) (hlay : IsLayeringOn G S layer)
      (hprop : ∀ i : ℕ, (windowSet S layer ℓ i).card < S.card)
      (hbfs : bfsOnly = true → ∃ r ∈ S, ∀ v ∈ S, layer v = bfsLayerOn G S r v)
      (k : ℕ)
      (hw : ∀ i : ℕ, ParamLeInd G ℓ starred bfsOnly (windowSet S layer ℓ i) k) :
      ParamLeInd G ℓ starred bfsOnly S (k + 1)

theorem paramLe_iff_ind {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} {k : ℕ} :
    ParamLe G ℓ st bfs S k ↔ ParamLeInd G ℓ st bfs S k := by
  constructor
  · intro h
    refine h (ParamLeInd G ℓ st bfs) fun T m hs => ?_
    cases hs with
    | empty m => exact ParamLeInd.empty m
    | clique T hT hcl m hk => exact ParamLeInd.clique T hT hcl m hk
    | disconn T hT hnc m hc => exact ParamLeInd.disconn T hT hnc m hc
    | del T hconn hncl r hr m hsub => exact ParamLeInd.del T hconn hncl r hr m hsub
    | lay T hconn hncl layer hlay hprop hbfs m hw =>
      exact ParamLeInd.lay T hconn hncl layer hlay hprop hbfs m hw
  · intro h R hR
    induction h with
    | empty k => exact hR _ _ (.empty k)
    | clique T hT hcl k hk => exact hR _ _ (.clique T hT hcl k hk)
    | disconn T hT hnc k _ ih => exact hR _ _ (.disconn T hT hnc k ih)
    | del T hconn hncl r hr k _ ih => exact hR _ _ (.del T hconn hncl r hr k ih)
    | lay T hconn hncl layer hlay hprop hbfs k _ ih =>
      exact hR _ _ (.lay T hconn hncl layer hlay hprop hbfs k ih)

theorem ParamLe.empty {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool} (k : ℕ) :
    ParamLe G ℓ st bfs ∅ k :=
  paramLe_iff_ind.mpr (.empty k)

theorem ParamLe.clique {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hS : S.Nonempty) (hcl : IsCliqueOn G S) {k : ℕ}
    (hk : (if st then 0 else S.card) ≤ k) :
    ParamLe G ℓ st bfs S k :=
  paramLe_iff_ind.mpr (.clique S hS hcl k hk)

theorem ParamLe.disconn {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hS : S.Nonempty) (hnc : ¬ (G.induce (S : Set V)).Connected) {k : ℕ}
    (hc : ∀ C : (G.induce (S : Set V)).ConnectedComponent,
      ParamLe G ℓ st bfs (compFinset G S C) k) :
    ParamLe G ℓ st bfs S k :=
  paramLe_iff_ind.mpr (.disconn S hS hnc k fun C => paramLe_iff_ind.mp (hc C))

theorem ParamLe.del {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S)
    (r : V) (hr : r ∈ S) {k : ℕ} (hsub : ParamLe G ℓ st bfs (S.erase r) k) :
    ParamLe G ℓ st bfs S (k + 1) :=
  paramLe_iff_ind.mpr (.del S hconn hncl r hr k (paramLe_iff_ind.mp hsub))

theorem ParamLe.lay {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S)
    (layer : V → ℕ) (hlay : IsLayeringOn G S layer)
    (hprop : ∀ i : ℕ, (windowSet S layer ℓ i).card < S.card)
    (hbfs : bfs = true → ∃ r ∈ S, ∀ v ∈ S, layer v = bfsLayerOn G S r v)
    {k : ℕ} (hw : ∀ i : ℕ, ParamLe G ℓ st bfs (windowSet S layer ℓ i) k) :
    ParamLe G ℓ st bfs S (k + 1) :=
  paramLe_iff_ind.mpr
    (.lay S hconn hncl layer hlay hprop hbfs k fun i => paramLe_iff_ind.mp (hw i))

theorem ParamLe.inv {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} {k : ℕ} (h : ParamLe G ℓ st bfs S k) :
    ParamStep G ℓ st bfs (ParamLe G ℓ st bfs) S k := by
  cases paramLe_iff_ind.mp h with
  | empty k => exact .empty k
  | clique S hS hcl k hk => exact .clique S hS hcl k hk
  | disconn S hS hnc k hc => exact .disconn S hS hnc k fun C => paramLe_iff_ind.mpr (hc C)
  | del S hconn hncl r hr k hsub =>
    exact .del S hconn hncl r hr k (paramLe_iff_ind.mpr hsub)
  | lay S hconn hncl layer hlay hprop hbfs k hw =>
    exact .lay S hconn hncl layer hlay hprop hbfs k fun i => paramLe_iff_ind.mpr (hw i)

end CoreInductive

/-! ### Induced-Subgraph, Component, Window, and BFS Distance Lemmas -/

section GraphHelpers

variable {V : Type*} {G : SimpleGraph V}

theorem mem_windowSet_iff {S : Finset V} {layer : V → ℕ} {ℓ i : ℕ} {v : V} :
    v ∈ windowSet S layer ℓ i ↔ v ∈ S ∧ i ≤ layer v ∧ layer v < i + ℓ := by
  simp [windowSet]

theorem windowSet_subset (S : Finset V) (layer : V → ℕ) (ℓ i : ℕ) :
    windowSet S layer ℓ i ⊆ S :=
  Finset.filter_subset _ _

theorem windowSet_congr {S : Finset V} {f g : V → ℕ} {ℓ i : ℕ}
    (h : ∀ v ∈ S, f v = g v) :
    windowSet S f ℓ i = windowSet S g ℓ i := by
  ext v
  simp only [mem_windowSet_iff]
  constructor <;> rintro ⟨hv, h1, h2⟩
  · exact ⟨hv, by rwa [← h v hv], by rwa [← h v hv]⟩
  · exact ⟨hv, by rwa [h v hv], by rwa [h v hv]⟩

theorem mem_compFinset_iff {S : Finset V}
    {C : (G.induce (S : Set V)).ConnectedComponent} {v : V} :
    v ∈ compFinset G S C ↔
      ∃ h : v ∈ S, (G.induce (S : Set V)).connectedComponentMk ⟨v, h⟩ = C := by
  classical
  simp [compFinset]

theorem compFinset_subset (G : SimpleGraph V) (S : Finset V)
    (C : (G.induce (S : Set V)).ConnectedComponent) :
    compFinset G S C ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem compFinset_nonempty (G : SimpleGraph V) (S : Finset V)
    (C : (G.induce (S : Set V)).ConnectedComponent) :
    (compFinset G S C).Nonempty := by
  obtain ⟨⟨u, hu⟩, hC⟩ := C.exists_rep
  exact ⟨u, mem_compFinset_iff.mpr ⟨hu, hC⟩⟩

theorem compFinset_closed {S : Finset V}
    (C : (G.induce (S : Set V)).ConnectedComponent)
    {u v : V} (hu : u ∈ compFinset G S C) (hv : v ∈ S) (hadj : G.Adj u v) :
    v ∈ compFinset G S C := by
  obtain ⟨huS, hCu⟩ := mem_compFinset_iff.mp hu
  refine mem_compFinset_iff.mpr ⟨hv, ?_⟩
  rw [← hCu]
  exact ConnectedComponent.eq.mpr
    (Adj.reachable (show (G.induce (S : Set V)).Adj ⟨v, hv⟩ ⟨u, huS⟩ from hadj.symm))

/-- Lift a walk in `G[S]` whose vertices all lie in `T` to a walk in `G[T]`. -/
def walkInduceLift {S T : Finset V} : ∀ {u v : (S : Set V)}
    (p : (G.induce (S : Set V)).Walk u v)
    (hmem : ∀ x ∈ p.support, x.1 ∈ T),
    (G.induce (T : Set V)).Walk
      ⟨u.1, hmem u (Walk.start_mem_support p)⟩
      ⟨v.1, hmem v (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | u, _, @Walk.cons _ _ _ w _ hadj rest, hmem =>
    let hw : w.1 ∈ T := hmem w (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
    let h' : (G.induce (T : Set V)).Adj ⟨u.1, hmem u (Walk.start_mem_support _)⟩ ⟨w.1, hw⟩ := hadj
    Walk.cons h' (walkInduceLift rest fun x hx => hmem x (List.mem_cons_of_mem _ hx))

/-- Push a walk in `G[T]` along `T ⊆ S` to a walk in `G[S]`. -/
def walkInduceMono {S T : Finset V} (hTS : T ⊆ S) : ∀ {u v : (T : Set V)},
    (G.induce (T : Set V)).Walk u v →
    (G.induce (S : Set V)).Walk ⟨u.1, hTS u.2⟩ ⟨v.1, hTS v.2⟩
  | _, _, .nil => .nil
  | u, _, @Walk.cons _ _ _ w _ hadj rest =>
    let h' : (G.induce (S : Set V)).Adj ⟨u.1, hTS u.2⟩ ⟨w.1, hTS w.2⟩ := hadj
    Walk.cons h' (walkInduceMono hTS rest)

theorem walkInduceLift_length {S T : Finset V} {u v : (S : Set V)}
    (p : (G.induce (S : Set V)).Walk u v) (hmem : ∀ x ∈ p.support, x.1 ∈ T) :
    (walkInduceLift p hmem).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    simp only [walkInduceLift, Walk.length_cons]
    exact congrArg Nat.succ (ih _)

theorem walkInduceMono_length {S T : Finset V} (hTS : T ⊆ S) {u v : (T : Set V)}
    (p : (G.induce (T : Set V)).Walk u v) :
    (walkInduceMono hTS p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    simp only [walkInduceMono, Walk.length_cons]
    exact congrArg Nat.succ ih

theorem walk_stay_closed {S T : Finset V}
    (hclosed : ∀ u ∈ T, ∀ v ∈ S, G.Adj u v → v ∈ T)
    {u v : (S : Set V)} (p : (G.induce (S : Set V)).Walk u v) (hu : u.1 ∈ T) :
    ∀ x ∈ p.support, x.1 ∈ T := by
  induction p with
  | nil =>
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    rwa [hx]
  | @cons a b _ hadj _ ih =>
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih (hclosed a.1 hu b.1 b.2 hadj) x hx

theorem compFinset_connected (G : SimpleGraph V) (S : Finset V)
    (C : (G.induce (S : Set V)).ConnectedComponent) :
    (G.induce (compFinset G S C : Set V)).Connected := by
  obtain ⟨u₀, hu₀⟩ := compFinset_nonempty G S C
  have : Nonempty (compFinset G S C : Set V) := ⟨⟨u₀, hu₀⟩⟩
  refine Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  obtain ⟨huS, hCu⟩ := mem_compFinset_iff.mp hu
  obtain ⟨hvS, hCv⟩ := mem_compFinset_iff.mp hv
  obtain ⟨p⟩ := ConnectedComponent.exact (hCu.trans hCv.symm)
  exact ⟨walkInduceLift p (walk_stay_closed (fun _ ha _ hb h => compFinset_closed C ha hb h) p hu)⟩

theorem eq_of_closed_connected_subset {S T : Finset V}
    (hTS : T ⊆ S) (hTne : T.Nonempty)
    (hconn : (G.induce (S : Set V)).Connected)
    (hclosed : ∀ u ∈ T, ∀ v ∈ S, G.Adj u v → v ∈ T) :
    T = S := by
  apply Finset.Subset.antisymm hTS
  intro v hvS
  obtain ⟨u, huT⟩ := hTne
  obtain ⟨p⟩ := hconn ⟨u, hTS huT⟩ ⟨v, hvS⟩
  exact walk_stay_closed hclosed p huT ⟨v, hvS⟩ (Walk.end_mem_support p)

theorem compFinset_eq_of_closed_connected {S T : Finset V}
    (hTS : T ⊆ S) (hTconn : (G.induce (T : Set V)).Connected)
    (hclosed : ∀ u ∈ T, ∀ v ∈ S, G.Adj u v → v ∈ T)
    {u : V} (huT : u ∈ T) :
    compFinset G S ((G.induce (S : Set V)).connectedComponentMk ⟨u, hTS huT⟩) = T := by
  ext v
  rw [mem_compFinset_iff]
  constructor
  · rintro ⟨hvS, heq⟩
    obtain ⟨p⟩ := ConnectedComponent.exact heq.symm
    exact walk_stay_closed hclosed p huT ⟨v, hvS⟩ (Walk.end_mem_support p)
  · intro hvT
    refine ⟨hTS hvT, ?_⟩
    obtain ⟨p⟩ := hTconn ⟨v, hvT⟩ ⟨u, huT⟩
    exact ConnectedComponent.eq.mpr ⟨walkInduceMono hTS p⟩

theorem compFinset_eq_self_of_connected {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected)
    (C : (G.induce (S : Set V)).ConnectedComponent) :
    compFinset G S C = S :=
  eq_of_closed_connected_subset (compFinset_subset G S C) (compFinset_nonempty G S C)
    hconn (fun _ hu _ hv h => compFinset_closed C hu hv h)

theorem compFinset_card_lt_of_not_connected {S : Finset V}
    (hnc : ¬ (G.induce (S : Set V)).Connected)
    (C : (G.induce (S : Set V)).ConnectedComponent) :
    (compFinset G S C).card < S.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨compFinset_subset G S C, ?_⟩)
  intro heq
  exact hnc (heq ▸ compFinset_connected G S C)

theorem isCliqueOn_mono {S T : Finset V} (hTS : T ⊆ S) (h : IsCliqueOn G S) :
    IsCliqueOn G T :=
  fun u hu v hv hne => h u (hTS hu) v (hTS hv) hne

theorem isCliqueOn_of_card_le_one {S : Finset V} (h : S.card ≤ 1) :
    IsCliqueOn G S :=
  fun _ hu _ hv hne => absurd (Finset.card_le_one.mp h _ hu _ hv) hne

theorem isCliqueOn_connected {S : Finset V} (hS : S.Nonempty) (hcl : IsCliqueOn G S) :
    (G.induce (S : Set V)).Connected := by
  obtain ⟨u₀, hu₀⟩ := hS
  have : Nonempty (S : Set V) := ⟨⟨u₀, hu₀⟩⟩
  refine Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · exact Adj.reachable (hcl u hu v hv huv)

theorem connected_nonempty {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) :
    S.Nonempty :=
  let ⟨u, hu⟩ := hconn.nonempty; ⟨u, hu⟩

theorem card_ge_three_of_connected_not_clique {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S) :
    3 ≤ S.card := by
  by_contra hlt
  push Not at hlt
  apply hncl
  intro u hu v hv hne
  have hcard : S.card = 2 := by
    have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
    omega
  obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj _ =>
    have hw : w.1 = u ∨ w.1 = v := by
      classical
      have hpair : ({u, v} : Finset V) = S :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
          (by rw [Finset.card_pair hne, hcard])
      simpa using (hpair ▸ w.2 : w.1 ∈ ({u, v} : Finset V))
    rcases hw with hwu | hwv
    · exact absurd (Subtype.ext hwu.symm) hadj.ne
    · exact hwv ▸ hadj

theorem isLayeringOn_bfsLayerOn (G : SimpleGraph V) (S : Finset V) (r : V) :
    IsLayeringOn G S (bfsLayerOn G S r) := by
  intro u hu v hv hadj
  classical
  by_cases hr : r ∈ S
  · simp only [bfsLayerOn, hr, hu, hv, and_self, ↓reduceDIte]
    have hdiff := SimpleGraph.Adj.diff_dist_adj
      (G := G.induce (S : Set V)) (u := ⟨r, hr⟩)
      (show (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
    omega
  · simp [bfsLayerOn, hr]

theorem bfsLayerOn_of_mem {S : Finset V} {r v : V} (hr : r ∈ S) (hv : v ∈ S) :
    bfsLayerOn G S r v = (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨v, hv⟩ := by
  classical
  simp [bfsLayerOn, hr, hv]

theorem bfsLayerOn_self {S : Finset V} {r : V} (hr : r ∈ S) :
    bfsLayerOn G S r r = 0 := by
  rw [bfsLayerOn_of_mem hr hr, dist_self]

theorem bfsLayerOn_pos {S : Finset V} (hconn : (G.induce (S : Set V)).Connected)
    {r v : V} (hr : r ∈ S) (hv : v ∈ S) (hne : v ≠ r) :
    0 < bfsLayerOn G S r v := by
  classical
  simp only [bfsLayerOn, hr, hv, and_self, ↓reduceDIte]
  exact hconn.pos_dist_of_ne (fun h => hne (congrArg Subtype.val h).symm)

theorem bfsLayerOn_proper_of_far {S : Finset V}
    {r v : V} {ℓ : ℕ} (hr : r ∈ S) (hv : v ∈ S) (hfar : ℓ ≤ bfsLayerOn G S r v) :
    ∀ i : ℕ, (windowSet S (bfsLayerOn G S r) ℓ i).card < S.card := by
  intro i
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨windowSet_subset _ _ _ _, ?_⟩)
  intro heq
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hvm := mem_windowSet_iff.mp (heq ▸ hv)
    omega
  · have hrm := mem_windowSet_iff.mp (heq ▸ hr)
    rw [bfsLayerOn_self hr] at hrm
    omega

theorem bfsLayerOn_proper_one {S : Finset V} (hconn : (G.induce (S : Set V)).Connected)
    (hcard : 2 ≤ S.card) {r : V} (hr : r ∈ S) :
    ∀ i : ℕ, (windowSet S (bfsLayerOn G S r) 1 i).card < S.card := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  by_cases har : a = r
  · subst har
    exact bfsLayerOn_proper_of_far hr hb (bfsLayerOn_pos hconn hr hb hab.symm)
  · exact bfsLayerOn_proper_of_far hr ha (bfsLayerOn_pos hconn hr ha har)

end GraphHelpers

/-! ### Monotonicity, Component Closure, `DeleteOne`, Totality, and `paramVal` -/

section BasicProps

variable {V : Type*} [DecidableEq V]

theorem ParamLe.mono_k {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} {k k' : ℕ} (h : ParamLe G ℓ st bfs S k) (hle : k ≤ k') :
    ParamLe G ℓ st bfs S k' := by
  have hi := paramLe_iff_ind.mp h
  clear h
  induction hi generalizing k' with
  | empty _ => exact .empty k'
  | clique _ hS hcl _ hk => exact .clique hS hcl (hk.trans hle)
  | disconn _ hS hnc _ _ ih => exact .disconn hS hnc fun C => ih C hle
  | del _ hconn hncl r hr _ _ ih =>
    cases k' with
    | zero => omega
    | succ _ => exact .del hconn hncl r hr (ih (by omega))
  | lay _ hconn hncl layer hlay hprop hbfs _ _ ih =>
    cases k' with
    | zero => omega
    | succ _ => exact .lay hconn hncl layer hlay hprop hbfs fun i => ih i (by omega)

theorem ParamLe.not_zero_of_nonempty_unstarred {G : SimpleGraph V} {ℓ : ℕ} {bfs : Bool}
    {S : Finset V} (hS : S.Nonempty) :
    ¬ ParamLe G ℓ false bfs S 0 := by
  intro h
  have hi := paramLe_iff_ind.mp h
  clear h
  generalize hk : (0 : ℕ) = k at hi
  induction hi with
  | empty _ => exact Finset.not_nonempty_empty hS
  | clique _ hS' _ _ hle =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hle
    have := hS'.card_pos
    omega
  | disconn S hS' _ _ _ ih =>
    obtain ⟨u, hu⟩ := hS'
    let C := (G.induce (S : Set V)).connectedComponentMk ⟨u, hu⟩
    exact ih C (compFinset_nonempty G S C) hk
  | del _ _ _ _ _ _ _ => omega
  | lay _ _ _ _ _ _ _ _ _ => omega

theorem ParamLe.not_zero_of_connected_not_clique {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S) :
    ¬ ParamLe G ℓ st bfs S 0 := by
  intro h
  cases h.inv with
  | empty _ => exact Finset.not_nonempty_empty (connected_nonempty hconn)
  | clique _ _ hcl _ _ => exact hncl hcl
  | disconn _ _ hnc _ _ => exact hnc hconn

theorem ParamLe.not_one_of_connected_not_clique_unstarred {G : SimpleGraph V} {ℓ : ℕ}
    {bfs : Bool} (hℓ : 1 ≤ ℓ) {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S) :
    ¬ ParamLe G ℓ false bfs S 1 := by
  intro h
  cases h.inv with
  | empty _ => exact Finset.not_nonempty_empty (connected_nonempty hconn)
  | clique _ _ hcl _ _ => exact hncl hcl
  | disconn _ _ hnc _ _ => exact hnc hconn
  | del _ _ _ r hr _ hsub =>
    have h3 := card_ge_three_of_connected_not_clique hconn hncl
    have hne : (S.erase r).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr]; omega)
    exact ParamLe.not_zero_of_nonempty_unstarred hne hsub
  | lay _ _ _ layer _ _ _ _ hw =>
    obtain ⟨u, hu⟩ := connected_nonempty hconn
    exact ParamLe.not_zero_of_nonempty_unstarred
      ⟨u, mem_windowSet_iff.mpr ⟨hu, le_rfl, by omega⟩⟩ (hw (layer u))

theorem ParamLe.of_closed_connected_subset {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S T : Finset V} {k : ℕ}
    (hTS : T ⊆ S) (hTne : T.Nonempty) (hTconn : (G.induce (T : Set V)).Connected)
    (hclosed : ∀ u ∈ T, ∀ v ∈ S, G.Adj u v → v ∈ T)
    (h : ParamLe G ℓ st bfs S k) :
    ParamLe G ℓ st bfs T k := by
  by_cases hSconn : (G.induce (S : Set V)).Connected
  · rwa [eq_of_closed_connected_subset hTS hTne hSconn hclosed]
  · cases h.inv with
    | empty _ => exact absurd (Finset.subset_empty.mp hTS) hTne.ne_empty
    | clique _ hS hcl _ _ => exact absurd (isCliqueOn_connected hS hcl) hSconn
    | disconn _ _ _ _ hc =>
      obtain ⟨u, huT⟩ := hTne
      rw [← compFinset_eq_of_closed_connected hTS hTconn hclosed huT]
      exact hc _
    | del _ hconn _ _ _ _ _ => exact absurd hconn hSconn
    | lay _ hconn _ _ _ _ _ _ _ => exact absurd hconn hSconn

theorem ParamLe.of_all_components {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} {k : ℕ}
    (hc : ∀ C : (G.induce (S : Set V)).ConnectedComponent,
      ParamLe G ℓ st bfs (compFinset G S C) k) :
    ParamLe G ℓ st bfs S k := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact .empty k
  · by_cases hconn : (G.induce (S : Set V)).Connected
    · obtain ⟨u, hu⟩ := hS
      let C := (G.induce (S : Set V)).connectedComponentMk ⟨u, hu⟩
      rw [← compFinset_eq_self_of_connected hconn C]
      exact hc C
    · exact .disconn hS hconn hc

theorem ParamLe.of_edgeless {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hedg : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    ParamLe G ℓ st bfs S (if st then 0 else if S.Nonempty then 1 else 0) := by
  apply ParamLe.of_all_components
  intro C
  have hne := compFinset_nonempty G S C
  obtain ⟨u, hu⟩ := hne
  have hcard : (compFinset G S C).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨p⟩ := (compFinset_connected G S C) ⟨a, ha⟩ ⟨b, hb⟩
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ =>
      exact absurd hadj (hedg a (compFinset_subset G S C ha) w.1 (compFinset_subset G S C w.2))
  have hSne : S.Nonempty := ⟨u, compFinset_subset G S C hu⟩
  refine ParamLe.clique ⟨u, hu⟩ (isCliqueOn_of_card_le_one hcard) ?_
  cases st <;> simp [hSne, hcard]

/-- Observation 1.2 (`DeleteOne` in `[IKLMMNSW26]`): deleting any vertex drops each
    iterated layering parameter by at most `1`. -/
theorem ParamLe.del_any {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    (S : Finset V) (r : V) (k : ℕ)
    (h : ParamLe G ℓ st bfs (S.erase r) k) :
    ParamLe G ℓ st bfs S (k + 1) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hr : r ∈ S
    · by_cases hcl : IsCliqueOn G S
      · have hSne : S.Nonempty := ⟨r, hr⟩
        refine ParamLe.clique hSne hcl ?_
        cases st
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : S.card = 1
          · omega
          · have hSne' : (S.erase r).Nonempty :=
              Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr]; have := hSne.card_pos; omega)
            have hcl' : IsCliqueOn G (S.erase r) := isCliqueOn_mono (Finset.erase_subset r S) hcl
            generalize hT : S.erase r = T at h hSne' hcl'
            cases h.inv with
            | empty _ => exact absurd rfl hSne'.ne_empty
            | clique _ _ _ _ hk =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hk
              rw [← hT, Finset.card_erase_of_mem hr] at hk
              omega
            | disconn _ _ hnc _ _ => exact absurd (isCliqueOn_connected hSne' hcl') hnc
            | del _ _ hncl _ _ _ _ => exact absurd hcl' hncl
            | lay _ _ hncl _ _ _ _ _ _ => exact absurd hcl' hncl
        · simp
      · by_cases hconn : (G.induce (S : Set V)).Connected
        · exact ParamLe.del hconn hcl r hr h
        · refine ParamLe.disconn ⟨r, hr⟩ hconn fun C => ?_
          have hCS := compFinset_subset G S C
          have hCconn := compFinset_connected G S C
          have hCne := compFinset_nonempty G S C
          by_cases hrC : r ∈ compFinset G S C
          · have hlt : (compFinset G S C).card < n :=
              hn ▸ compFinset_card_lt_of_not_connected hconn C
            refine ih _ hlt (compFinset G S C) ?_ rfl
            apply ParamLe.of_all_components
            intro D
            refine ParamLe.of_closed_connected_subset
              ((compFinset_subset _ _ _).trans (Finset.erase_subset_erase r hCS))
              (compFinset_nonempty _ _ D) (compFinset_connected _ _ D) ?_ h
            intro a ha b hb hab
            have haC := Finset.mem_of_mem_erase (compFinset_subset _ _ D ha)
            have hbC := compFinset_closed C haC (Finset.mem_of_mem_erase hb) hab
            exact compFinset_closed D ha (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hb, hbC⟩) hab
          · have hsub : compFinset G S C ⊆ S.erase r := fun x hx =>
              Finset.mem_erase.mpr ⟨fun hxr => hrC (hxr ▸ hx), hCS hx⟩
            exact (ParamLe.of_closed_connected_subset hsub hCne hCconn
              (fun _ ha _ hb hab => compFinset_closed C ha (Finset.mem_of_mem_erase hb) hab)
              h).mono_k (Nat.le_succ k)
    · rw [Finset.erase_eq_of_notMem hr] at h
      exact h.mono_k (Nat.le_succ k)

/-- Lemma 2.8 (`LAY-vertices` in `[IKLMMNSW26]`) and totality of `ParamLe`. -/
theorem paramLe_exists_le_card (G : SimpleGraph V) (ℓ : ℕ) (st bfs : Bool) (S : Finset V) :
    ∃ k ≤ S.card, ParamLe G ℓ st bfs S k := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · exact ⟨0, Nat.zero_le _, .empty 0⟩
    · have hlt : (S.erase r).card < n := by
        rw [Finset.card_erase_of_mem hr, ← hn]
        exact Nat.sub_lt (Finset.Nonempty.card_pos ⟨r, hr⟩) Nat.one_pos
      obtain ⟨k, hkle, hk⟩ := ih _ hlt (S.erase r) rfl
      refine ⟨k + 1, ?_, ParamLe.del_any S r k hk⟩
      rw [Finset.card_erase_of_mem hr] at hkle
      have := Finset.Nonempty.card_pos ⟨r, hr⟩
      omega

theorem paramLe_exists (G : SimpleGraph V) (ℓ : ℕ) (st bfs : Bool) (S : Finset V) :
    ∃ k, ParamLe G ℓ st bfs S k :=
  let ⟨k, _, hk⟩ := paramLe_exists_le_card G ℓ st bfs S; ⟨k, hk⟩

/-- Exact `ℕ`-valued iterated layering parameter on an induced subgraph `G[S]`. -/
noncomputable def paramVal (G : SimpleGraph V) (ℓ : ℕ) (st bfs : Bool) (S : Finset V) : ℕ :=
  open Classical in Nat.find (paramLe_exists G ℓ st bfs S)

theorem paramLe_iff_paramVal_le {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} {k : ℕ} :
    ParamLe G ℓ st bfs S k ↔ paramVal G ℓ st bfs S ≤ k := by
  classical
  exact ⟨fun h => Nat.find_min' (paramLe_exists G ℓ st bfs S) h,
    fun hle => ParamLe.mono_k (Nat.find_spec (paramLe_exists G ℓ st bfs S)) hle⟩

theorem paramVal_le_card (G : SimpleGraph V) (ℓ : ℕ) (st bfs : Bool) (S : Finset V) :
    paramVal G ℓ st bfs S ≤ S.card := by
  obtain ⟨k, hkle, hk⟩ := paramLe_exists_le_card G ℓ st bfs S
  exact (paramLe_iff_paramVal_le.mp hk).trans hkle

theorem paramVal_eq_iff {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} {k : ℕ} :
    paramVal G ℓ st bfs S = k ↔
      ParamLe G ℓ st bfs S k ∧ (k = 0 ∨ ¬ ParamLe G ℓ st bfs S (k - 1)) := by
  simp only [paramLe_iff_paramVal_le]
  omega

/-- Full-graph exact `ℕ`-valued `lay*_ℓ(G)`. -/
noncomputable def layStarVal {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (ℓ : ℕ) : ℕ :=
  paramVal G ℓ true false Finset.univ

/-- Full-graph exact `ℕ`-valued `lay_ℓ(G)`. -/
noncomputable def layVal {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (ℓ : ℕ) : ℕ :=
  paramVal G ℓ false false Finset.univ

/-- Full-graph exact `ℕ`-valued `bfs*_ℓ(G)`. -/
noncomputable def bfsStarVal {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (ℓ : ℕ) : ℕ :=
  paramVal G ℓ true true Finset.univ

/-- Full-graph exact `ℕ`-valued `bfs_ℓ(G)`. -/
noncomputable def bfsVal {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (ℓ : ℕ) : ℕ :=
  paramVal G ℓ false true Finset.univ

theorem ParamLe.to_starred {G : SimpleGraph V} {ℓ : ℕ} {bfs : Bool}
    {S : Finset V} {k : ℕ} (h : ParamLe G ℓ false bfs S k) :
    ParamLe G ℓ true bfs S k := by
  have hi := paramLe_iff_ind.mp h
  clear h
  induction hi with
  | empty k => exact .empty k
  | clique _ hS hcl _ _ => exact .clique hS hcl (by simp)
  | disconn _ hS hnc _ _ ih => exact .disconn hS hnc ih
  | del _ hconn hncl r hr _ _ ih => exact .del hconn hncl r hr ih
  | lay _ hconn hncl layer hlay hprop hbfs _ _ ih =>
    exact .lay hconn hncl layer hlay hprop hbfs ih

theorem ParamLe.to_nonbfs {G : SimpleGraph V} {ℓ : ℕ} {st : Bool}
    {S : Finset V} {k : ℕ} (h : ParamLe G ℓ st true S k) :
    ParamLe G ℓ st false S k := by
  have hi := paramLe_iff_ind.mp h
  clear h
  induction hi with
  | empty k => exact .empty k
  | clique _ hS hcl _ hk => exact .clique hS hcl hk
  | disconn _ hS hnc _ _ ih => exact .disconn hS hnc ih
  | del _ hconn hncl r hr _ _ ih => exact .del hconn hncl r hr ih
  | lay _ hconn hncl layer hlay hprop _ _ _ ih =>
    exact .lay hconn hncl layer hlay hprop (by simp) ih

theorem ParamLe.to_unstarred_add_cliqueNum {G : SimpleGraph V} {ℓ : ℕ} {bfs : Bool}
    {S : Finset V} {k ω : ℕ}
    (hω : ∀ T ⊆ S, IsCliqueOn G T → T.card ≤ ω)
    (h : ParamLe G ℓ true bfs S k) :
    ParamLe G ℓ false bfs S (k + ω) := by
  have hi := paramLe_iff_ind.mp h
  clear h
  induction hi with
  | empty k => exact .empty (k + ω)
  | clique T hT hcl _ _ =>
    exact .clique hT hcl (by simp; have := hω T Subset.rfl hcl; omega)
  | disconn T hT hnc _ _ ih =>
    exact .disconn hT hnc fun C => ih C fun U hU => hω U (hU.trans (compFinset_subset G T C))
  | del T hconn hncl r hr _ _ ih =>
    rw [Nat.add_right_comm]
    exact .del hconn hncl r hr (ih fun U hU => hω U (hU.trans (Finset.erase_subset r T)))
  | lay T hconn hncl layer hlay hprop hbfs _ _ ih =>
    rw [Nat.add_right_comm]
    exact .lay hconn hncl layer hlay hprop hbfs fun i =>
      ih i fun U hU => hω U (hU.trans (windowSet_subset T layer ℓ i))

end BasicProps

/-! ### Exact Defining Equations for `paramVal` -/

section ParamValEqns

variable {V : Type*} [DecidableEq V]

theorem paramVal_empty (G : SimpleGraph V) (ℓ : ℕ) (st bfs : Bool) :
    paramVal G ℓ st bfs ∅ = 0 :=
  Nat.eq_zero_of_le_zero (paramLe_iff_paramVal_le.mp (.empty 0))

theorem paramVal_clique {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hS : S.Nonempty) (hcl : IsCliqueOn G S) :
    paramVal G ℓ st bfs S = if st then 0 else S.card := by
  apply Nat.le_antisymm
  · exact paramLe_iff_paramVal_le.mp (.clique hS hcl le_rfl)
  · have hspec : ParamLe G ℓ st bfs S (paramVal G ℓ st bfs S) :=
      paramLe_iff_paramVal_le.mpr le_rfl
    generalize hm : paramVal G ℓ st bfs S = m at hspec
    cases hspec.inv with
    | empty _ => exact absurd rfl hS.ne_empty
    | clique _ _ _ _ hk => exact hk
    | disconn _ _ hnc _ _ => exact absurd (isCliqueOn_connected hS hcl) hnc
    | del _ _ hncl _ _ _ _ => exact absurd hcl hncl
    | lay _ _ hncl _ _ _ _ _ _ => exact absurd hcl hncl

theorem paramVal_disconn_le_iff {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hS : S.Nonempty) (hnc : ¬ (G.induce (S : Set V)).Connected) (k : ℕ) :
    paramVal G ℓ st bfs S ≤ k ↔
      ∀ C : (G.induce (S : Set V)).ConnectedComponent,
        paramVal G ℓ st bfs (compFinset G S C) ≤ k := by
  simp only [← paramLe_iff_paramVal_le]
  constructor
  · intro h C
    exact ParamLe.of_closed_connected_subset (compFinset_subset G S C)
      (compFinset_nonempty G S C) (compFinset_connected G S C)
      (fun _ ha _ hb hab => compFinset_closed C ha hb hab) h
  · exact ParamLe.disconn hS hnc

theorem paramVal_conn_not_clique_le_succ_iff {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) (hncl : ¬ IsCliqueOn G S)
    (k : ℕ) :
    paramVal G ℓ st bfs S ≤ k + 1 ↔
      (∃ r ∈ S, paramVal G ℓ st bfs (S.erase r) ≤ k) ∨
      (∃ layer : V → ℕ,
        IsLayeringOn G S layer ∧
        (∀ i : ℕ, (windowSet S layer ℓ i).card < S.card) ∧
        (bfs = true → ∃ r ∈ S, ∀ v ∈ S, layer v = bfsLayerOn G S r v) ∧
        ∀ i : ℕ, paramVal G ℓ st bfs (windowSet S layer ℓ i) ≤ k) := by
  simp only [← paramLe_iff_paramVal_le]
  constructor
  · intro h
    cases h.inv with
    | empty _ => exact absurd rfl (connected_nonempty hconn).ne_empty
    | clique _ _ hcl _ _ => exact absurd hcl hncl
    | disconn _ _ hnc _ _ => exact absurd hconn hnc
    | del _ _ _ r hr _ hsub => exact Or.inl ⟨r, hr, hsub⟩
    | lay _ _ _ layer hlay hprop hbfs _ hw =>
      exact Or.inr ⟨layer, hlay, hprop, hbfs, hw⟩
  · rintro (⟨r, hr, hsub⟩ | ⟨layer, hlay, hprop, hbfs, hw⟩)
    · exact .del hconn hncl r hr hsub
    · exact .lay hconn hncl layer hlay hprop hbfs hw

theorem layStarEq_iff_val {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {ℓ k : ℕ} :
    layStarEq G ℓ k ↔ layStarVal G ℓ = k :=
  paramVal_eq_iff.symm

theorem layEq_iff_val {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {ℓ k : ℕ} :
    layEq G ℓ k ↔ layVal G ℓ = k :=
  paramVal_eq_iff.symm

theorem bfsStarEq_iff_val {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {ℓ k : ℕ} :
    bfsStarEq G ℓ k ↔ bfsStarVal G ℓ = k :=
  paramVal_eq_iff.symm

theorem bfsEq_iff_val {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {ℓ k : ℕ} :
    bfsEq G ℓ k ↔ bfsVal G ℓ = k :=
  paramVal_eq_iff.symm

end ParamValEqns

/-! ### Induced-Subgraph Isomorphism and Embedding Transport -/

section IsoTransport

theorem iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    H.dist (e u) (e v) = G.dist u v := by
  by_cases hr : G.Reachable u v
  · have hr' : H.Reachable (e u) (e v) := hr.map e.toHom
    apply Nat.le_antisymm
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      rw [← hp, ← Walk.length_map e.toHom p]
      exact dist_le (p.map e.toHom)
    · obtain ⟨q, hq⟩ := hr'.exists_walk_length_eq_dist
      rw [← hq, ← Walk.length_map e.symm.toHom q]
      have hle := dist_le (q.map e.symm.toHom)
      simpa using hle
  · have hr' : ¬ H.Reachable (e u) (e v) := fun h => by
      have := h.map e.symm.toHom
      simp at this
      exact hr this
    rw [dist_eq_zero_of_not_reachable hr, dist_eq_zero_of_not_reachable hr']

/-- Restrict an induced-subgraph isomorphism `G[S] ≃g H[T]` to corresponding subsets. -/
private def restrictInduceIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {S S' : Finset V} {T T' : Finset W}
    (e : G.induce (S : Set V) ≃g H.induce (T : Set W))
    (hS' : S' ⊆ S) (hT' : T' ⊆ T)
    (hmap : ∀ x : (S : Set V), x.1 ∈ S' ↔ (e x).1 ∈ T') :
    G.induce (S' : Set V) ≃g H.induce (T' : Set W) where
  toFun x := ⟨(e ⟨x.1, hS' x.2⟩).1, (hmap ⟨x.1, hS' x.2⟩).mp x.2⟩
  invFun y := ⟨(e.symm ⟨y.1, hT' y.2⟩).1,
    (hmap (e.symm ⟨y.1, hT' y.2⟩)).mpr (by simp [e.apply_symm_apply])⟩
  left_inv x := Subtype.ext <| by
    show (e.symm (e ⟨x.1, hS' x.2⟩)).1 = x.1
    simp
  right_inv y := Subtype.ext <| by
    show (e (e.symm ⟨y.1, hT' y.2⟩)).1 = y.1
    simp
  map_rel_iff' := by intro _ _; exact e.map_rel_iff'

/-- Transport `ParamLe` across any isomorphism of induced subgraphs `G[S] ≃g H[T]`. -/
theorem paramLe_of_induce_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} {k : ℕ} (h : ParamLe G ℓ st bfs S k)
    {T : Finset W} (e : G.induce (S : Set V) ≃g H.induce (T : Set W)) :
    ParamLe H ℓ st bfs T k := by
  classical
  have hi := paramLe_iff_ind.mp h
  clear h
  induction hi generalizing T with
  | empty k =>
    have hT : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact Finset.notMem_empty (e.symm ⟨w, hw⟩).1 (e.symm ⟨w, hw⟩).2
    subst hT; exact .empty k
  | clique S hS hcl k hk =>
    obtain ⟨u₀, hu₀⟩ := hS
    have hTne : T.Nonempty := ⟨(e ⟨u₀, hu₀⟩).1, (e ⟨u₀, hu₀⟩).2⟩
    have hTcl : IsCliqueOn H T := fun x hx y hy hne => by
      have hne' : (e.symm ⟨x, hx⟩).1 ≠ (e.symm ⟨y, hy⟩).1 := fun h =>
        hne (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
      exact e.symm.map_rel_iff.mp (hcl _ (e.symm ⟨x, hx⟩).2 _ (e.symm ⟨y, hy⟩).2 hne')
    have hcard : T.card = S.card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact (Fintype.card_congr e.toEquiv).symm
    exact .clique hTne hTcl (hcard ▸ hk)
  | disconn S hS hnc k _ ih =>
    obtain ⟨u₀, hu₀⟩ := hS
    have hTne : T.Nonempty := ⟨(e ⟨u₀, hu₀⟩).1, (e ⟨u₀, hu₀⟩).2⟩
    have hTnc : ¬ (H.induce (T : Set W)).Connected := fun hc =>
      hnc (hc.map e.symm.toHom e.symm.surjective)
    refine .disconn hTne hTnc fun D => ?_
    obtain ⟨d₀, hd₀⟩ := D.exists_rep
    let C := (G.induce (S : Set V)).connectedComponentMk (e.symm d₀)
    have hmap : ∀ x : (S : Set V),
        x.1 ∈ compFinset G S C ↔ (e x).1 ∈ compFinset H T D := fun x => by
      have hxS : x.1 ∈ S := x.2
      have hexT : (e x).1 ∈ T := (e x).2
      rw [mem_compFinset_iff, mem_compFinset_iff]
      constructor
      · rintro ⟨_, hC⟩
        refine ⟨hexT, ?_⟩
        have hr' : (H.induce (T : Set W)).Reachable (e x) (e (e.symm d₀)) :=
          (ConnectedComponent.exact hC).map e.toHom
        rw [e.apply_symm_apply] at hr'
        exact (ConnectedComponent.eq.mpr hr').trans hd₀
      · rintro ⟨_, hD⟩
        refine ⟨hxS, ?_⟩
        have hr' : (G.induce (S : Set V)).Reachable (e.symm (e x)) (e.symm d₀) :=
          (ConnectedComponent.exact (hD.trans hd₀.symm)).map e.symm.toHom
        rw [e.symm_apply_apply] at hr'
        exact ConnectedComponent.eq.mpr hr'
    exact ih C (restrictInduceIso e (compFinset_subset G S C) (compFinset_subset H T D) hmap)
  | del S hconn hncl r hr k _ ih =>
    have hTconn : (H.induce (T : Set W)).Connected := hconn.map e.toHom e.surjective
    have hTncl : ¬ IsCliqueOn H T := fun hTcl => hncl fun u hu v hv hne => by
      have hne' : (e ⟨u, hu⟩).1 ≠ (e ⟨v, hv⟩).1 :=
        fun h => hne (congrArg Subtype.val (e.injective (Subtype.ext h)))
      exact e.map_rel_iff.mp (hTcl _ (e ⟨u, hu⟩).2 _ (e ⟨v, hv⟩).2 hne')
    let r' : W := (e ⟨r, hr⟩).1
    have hr' : r' ∈ T := (e ⟨r, hr⟩).2
    have hmap : ∀ x : (S : Set V), x.1 ∈ S.erase r ↔ (e x).1 ∈ T.erase r' := fun x => by
      have hxS : x.1 ∈ S := x.2
      have hexT : (e x).1 ∈ T := (e x).2
      simp only [Finset.mem_erase, hxS, hexT, and_true]
      constructor
      · intro hne heq; exact hne (congrArg Subtype.val (e.injective (Subtype.ext heq)))
      · intro hne heq; exact hne (congrArg Subtype.val (congrArg e (Subtype.ext heq)))
    exact .del hTconn hTncl r' hr'
      (ih (restrictInduceIso e (Finset.erase_subset r S) (Finset.erase_subset r' T) hmap))
  | lay S hconn hncl layer hlay hprop hbfs k _ ih =>
    have hTconn : (H.induce (T : Set W)).Connected := hconn.map e.toHom e.surjective
    have hTncl : ¬ IsCliqueOn H T := fun hTcl => hncl fun u hu v hv hne => by
      have hne' : (e ⟨u, hu⟩).1 ≠ (e ⟨v, hv⟩).1 :=
        fun h => hne (congrArg Subtype.val (e.injective (Subtype.ext h)))
      exact e.map_rel_iff.mp (hTcl _ (e ⟨u, hu⟩).2 _ (e ⟨v, hv⟩).2 hne')
    let layer' : W → ℕ := fun w => if hw : w ∈ T then layer (e.symm ⟨w, hw⟩).1 else 0
    have hlay' : IsLayeringOn H T layer' := fun x hx y hy hxy => by
      simp only [layer', hx, hy, ↓reduceDIte]
      exact hlay _ (e.symm ⟨x, hx⟩).2 _ (e.symm ⟨y, hy⟩).2 (e.symm.map_rel_iff.mpr hxy)
    have hwin_mem : ∀ (i : ℕ) (x : (S : Set V)),
        x.1 ∈ windowSet S layer ℓ i ↔ (e x).1 ∈ windowSet T layer' ℓ i := fun i x => by
      have hxS : x.1 ∈ S := x.2
      have hexT : (e x).1 ∈ T := (e x).2
      have hle' : layer' (e x).1 = layer x.1 := by
        simp [layer', hexT]
      rw [mem_windowSet_iff, mem_windowSet_iff, hle']
      simp [hxS, hexT]
    let hwin_iso : ∀ i : ℕ,
        G.induce (windowSet S layer ℓ i : Set V) ≃g
          H.induce (windowSet T layer' ℓ i : Set W) := fun i =>
      restrictInduceIso e (windowSet_subset _ _ _ _) (windowSet_subset _ _ _ _) (hwin_mem i)
    have hprop' : ∀ i : ℕ, (windowSet T layer' ℓ i).card < T.card := fun i => by
      have hc1 : (windowSet T layer' ℓ i).card = (windowSet S layer ℓ i).card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        exact (Fintype.card_congr (hwin_iso i).toEquiv).symm
      have hc2 : T.card = S.card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        exact (Fintype.card_congr e.toEquiv).symm
      rw [hc1, hc2]; exact hprop i
    have hbfs' : bfs = true → ∃ r' ∈ T, ∀ w ∈ T, layer' w = bfsLayerOn H T r' w := by
      intro hbt
      obtain ⟨r, hr, hreq⟩ := hbfs hbt
      refine ⟨(e ⟨r, hr⟩).1, (e ⟨r, hr⟩).2, fun w hw => ?_⟩
      simp only [layer', hw, ↓reduceDIte]
      rw [hreq _ (e.symm ⟨w, hw⟩).2,
        bfsLayerOn_of_mem hr (e.symm ⟨w, hw⟩).2,
        bfsLayerOn_of_mem (e ⟨r, hr⟩).2 hw]
      have hd := iso_dist_eq e ⟨r, hr⟩ (e.symm ⟨w, hw⟩)
      simpa using hd.symm
    exact .lay hTconn hTncl layer' hlay' hprop' hbfs' fun i => ih i (hwin_iso i)

theorem paramLe_iff_of_induce_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ} {st bfs : Bool}
    {S : Finset V} {T : Finset W} {k : ℕ}
    (e : G.induce (S : Set V) ≃g H.induce (T : Set W)) :
    ParamLe G ℓ st bfs S k ↔ ParamLe H ℓ st bfs T k :=
  ⟨fun h => paramLe_of_induce_iso h e, fun h => paramLe_of_induce_iso h e.symm⟩

theorem paramLe_iff_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ} {st bfs : Bool} {k : ℕ}
    (e : G ≃g H) :
    ParamLe G ℓ st bfs Finset.univ k ↔ ParamLe H ℓ st bfs Finset.univ k :=
  paramLe_iff_of_induce_iso
    { toFun := fun ⟨v, _⟩ => ⟨e v, Finset.mem_univ _⟩
      invFun := fun ⟨w, _⟩ => ⟨e.symm w, Finset.mem_univ _⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := by intro ⟨_, _⟩ ⟨_, _⟩; exact e.map_rel_iff' }

theorem paramLe_iff_of_emb {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ} {st bfs : Bool}
    (f : G ↪g H) (S : Finset V) (k : ℕ) :
    ParamLe G ℓ st bfs S k ↔ ParamLe H ℓ st bfs (S.map ⟨f, f.injective⟩) k := by
  classical
  exact paramLe_iff_of_induce_iso
    { toFun := fun ⟨v, hv⟩ => ⟨f v, Finset.mem_map_of_mem _ hv⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨Classical.choose (Finset.mem_map.mp hw),
         (Classical.choose_spec (Finset.mem_map.mp hw)).1⟩
      left_inv := fun ⟨v, hv⟩ => Subtype.ext <| f.injective <|
        (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem ⟨f, f.injective⟩ hv))).2
      right_inv := fun ⟨w, hw⟩ => Subtype.ext <|
        (Classical.choose_spec (Finset.mem_map.mp hw)).2
      map_rel_iff' := by intro ⟨_, _⟩ ⟨_, _⟩; exact f.map_rel_iff }

theorem paramLe_induce_univ_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {ℓ : ℕ} {st bfs : Bool} (S : Finset V) (k : ℕ) :
    ParamLe (G.induce (S : Set V)) ℓ st bfs Finset.univ k ↔ ParamLe G ℓ st bfs S k :=
  paramLe_iff_of_induce_iso
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

end IsoTransport

/-! ### Bipartite, Chromatic, and Forest Upper Bounds (Lemmas 3.11, 3.12, 7.1) -/

section ClassBounds

private theorem coloring_two_walk_parity {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) : ∀ {u v : V} (p : G.Walk u v),
    ((c u).val + p.length) % 2 = (c v).val
  | u, _, .nil => by simp only [Walk.length_nil]; have := (c u).isLt; omega
  | u, _, @Walk.cons _ _ _ w _ hadj rest => by
    have ih := coloring_two_walk_parity c rest
    have hne : (c u).val ≠ (c w).val := fun h => c.valid hadj (Fin.ext h)
    have hu := (c u).isLt
    have hw := (c w).isLt
    simp only [Walk.length_cons]
    omega

/-- Lemma 3.11 (`bfs1bipartite` in `[IKLMMNSW26]`): every bipartite induced subgraph
    satisfies `bfs*_1 ≤ 1` and `bfs_1 ≤ 2`. -/
theorem paramLe_bipartite_on {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (c : G.Coloring (Fin 2)) :
    ParamLe G 1 true true S 1 ∧ ParamLe G 1 false true S 2 := by
  suffices h : ∀ st : Bool, ParamLe G 1 st true S (if st then 1 else 2) from ⟨h true, h false⟩
  intro st
  apply ParamLe.of_all_components
  intro C
  set T := compFinset G S C
  have hTne : T.Nonempty := compFinset_nonempty G S C
  have hTconn : (G.induce (T : Set V)).Connected := compFinset_connected G S C
  by_cases hcl : IsCliqueOn G T
  · have hle2 : T.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      have hcard_er : 0 < ((T.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha]
        omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hcard_er
      have hdb : d ≠ b := Finset.ne_of_mem_erase hd
      have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
      have hdT : d ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
      have h1 : (c a).val ≠ (c b).val := fun h => c.valid (hcl a ha b hb hab) (Fin.ext h)
      have h2 : (c a).val ≠ (c d).val := fun h => c.valid (hcl a ha d hdT hda.symm) (Fin.ext h)
      have h3 : (c b).val ≠ (c d).val := fun h => c.valid (hcl b hb d hdT hdb.symm) (Fin.ext h)
      have := (c a).isLt; have := (c b).isLt; have := (c d).isLt
      omega
    refine ParamLe.clique hTne hcl ?_
    cases st <;> simp [hle2]
  · obtain ⟨r, hr⟩ := hTne
    have h3 := card_ge_three_of_connected_not_clique hTconn hcl
    have hstep : ParamLe G 1 st true T ((if st then 0 else 1) + 1) := by
      refine ParamLe.lay hTconn hcl (bfsLayerOn G T r) (isLayeringOn_bfsLayerOn G T r)
        (bfsLayerOn_proper_one hTconn (by omega) hr)
        (fun _ => ⟨r, hr, fun _ _ => rfl⟩) fun i => ?_
      have hedg : ∀ u ∈ windowSet T (bfsLayerOn G T r) 1 i,
          ∀ v ∈ windowSet T (bfsLayerOn G T r) 1 i, ¬ G.Adj u v := by
        intro u hu v hv hadj
        rw [mem_windowSet_iff] at hu hv
        have hdu : bfsLayerOn G T r u = i := by omega
        have hdv : bfsLayerOn G T r v = i := by omega
        classical
        simp only [bfsLayerOn, hr, hu.1, hv.1, and_self, ↓reduceDIte] at hdu hdv
        obtain ⟨pu, hpu⟩ := hTconn.exists_walk_length_eq_dist ⟨r, hr⟩ ⟨u, hu.1⟩
        obtain ⟨pv, hpv⟩ := hTconn.exists_walk_length_eq_dist ⟨r, hr⟩ ⟨v, hv.1⟩
        let cT : (G.induce (T : Set V)).Coloring (Fin 2) :=
          c.comp (Embedding.induce (T : Set V)).toHom
        have hcu := coloring_two_walk_parity cT pu
        have hcv := coloring_two_walk_parity cT pv
        rw [hpu, hdu] at hcu
        rw [hpv, hdv] at hcv
        exact c.valid hadj (Fin.ext (hcu.symm.trans hcv))
      refine (ParamLe.of_edgeless hedg).mono_k ?_
      cases st <;> split_ifs <;> simp
    cases st <;> exact hstep

theorem bfs_bipartite {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hb : IsBipartite G) : bfsStarLe G 1 1 ∧ bfsLe G 1 2 :=
  let ⟨c⟩ := hb; paramLe_bipartite_on c

/-- Lemma 3.12 (`LAY-chi` in `[IKLMMNSW26]`): `lay_1(G) ≤ χ(G)`. -/
theorem paramLe_colorable_on {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {c : ℕ} {S : Finset V}, (∃ f : V → Fin c, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) →
      ParamLe G 1 false false S c
  | 0, S, ⟨f, _⟩ => by
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun v _ => (f v).elim0
    subst hS; exact .empty 0
  | 1, S, ⟨f, hf⟩ => by
    have hedg : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v :=
      fun u hu v hv h => hf u hu v hv h (Subsingleton.elim _ _)
    exact (ParamLe.of_edgeless hedg).mono_k (by split_ifs <;> simp)
  | c + 2, S, ⟨f, hf⟩ => by
    apply ParamLe.of_all_components
    intro C
    set T := compFinset G S C
    have hTS : T ⊆ S := compFinset_subset G S C
    have hTne : T.Nonempty := compFinset_nonempty G S C
    have hTconn : (G.induce (T : Set V)).Connected := compFinset_connected G S C
    by_cases hcl : IsCliqueOn G T
    · have hcard : T.card ≤ c + 2 := by
        have hinj : Set.InjOn f (T : Set V) := fun u hu v hv heq => by
          by_contra hne
          exact hf u (hTS hu) v (hTS hv) (hcl u hu v hv hne) heq
        calc T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin (c + 2))).card := Finset.card_le_univ _
          _ = c + 2 := Fintype.card_fin _
      exact ParamLe.clique hTne hcl (by simp [hcard])
    · let layer : V → ℕ := fun v => if (f v).val = 0 then 0 else 1
      by_cases h0 : ∃ u ∈ T, (f u).val = 0
      · by_cases h1 : ∃ v ∈ T, (f v).val ≠ 0
        · refine ParamLe.lay hTconn hcl layer ?_ ?_ (by simp) fun i => ?_
          · intro u _ v _ _; dsimp [layer]; split_ifs <;> omega
          · intro i
            refine Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨windowSet_subset _ _ _ _, fun heq => ?_⟩)
            rcases h0 with ⟨u, hu, hfu⟩
            rcases h1 with ⟨v, hv, hfv⟩
            rcases Nat.eq_zero_or_pos i with rfl | hi
            · have hvm := mem_windowSet_iff.mp (heq ▸ hv)
              dsimp only [layer] at hvm
              simp only [hfv, ↓reduceIte] at hvm; omega
            · have hum := mem_windowSet_iff.mp (heq ▸ hu)
              dsimp only [layer] at hum
              simp only [hfu, ↓reduceIte] at hum; omega
          · rcases i with _ | _ | i
            · have hedg : ∀ u ∈ windowSet T layer 1 0,
                  ∀ v ∈ windowSet T layer 1 0, ¬ G.Adj u v := fun u hu v hv hadj => by
                rw [mem_windowSet_iff] at hu hv
                have hfu : (f u).val = 0 := by dsimp [layer] at hu; split_ifs at hu with h <;> omega
                have hfv : (f v).val = 0 := by dsimp [layer] at hv; split_ifs at hv with h <;> omega
                exact hf u (hTS hu.1) v (hTS hv.1) hadj (Fin.ext (hfu.trans hfv.symm))
              exact (ParamLe.of_edgeless hedg).mono_k (by split_ifs <;> omega)
            · refine paramLe_colorable_on (c := c + 1)
                ⟨fun v => ⟨(f v).val - 1, by have := (f v).isLt; omega⟩, fun u hu v hv hadj heq => ?_⟩
              rw [mem_windowSet_iff] at hu hv
              have hfu : (f u).val ≠ 0 := by dsimp [layer] at hu; split_ifs at hu with h <;> omega
              have hfv : (f v).val ≠ 0 := by dsimp [layer] at hv; split_ifs at hv with h <;> omega
              have hval : (f u).val - 1 = (f v).val - 1 := congrArg Fin.val heq
              exact hf u (hTS hu.1) v (hTS hv.1) hadj (Fin.ext (by omega))
            · have hem : windowSet T layer 1 (i + 2) = ∅ :=
                Finset.eq_empty_of_forall_notMem fun v hv => by
                  rw [mem_windowSet_iff] at hv; dsimp [layer] at hv; split_ifs at hv <;> omega
              rw [hem]; exact .empty _
        · push Not at h1
          have hedg : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v := fun u hu v hv hadj =>
            hf u (hTS hu) v (hTS hv) hadj (Fin.ext ((h1 u hu).trans (h1 v hv).symm))
          exact (ParamLe.of_edgeless hedg).mono_k (by split_ifs <;> omega)
      · push Not at h0
        refine (paramLe_colorable_on (c := c + 1)
          ⟨fun v => ⟨(f v).val - 1, by have := (f v).isLt; omega⟩, fun u hu v hv hadj heq => ?_⟩).mono_k
            (Nat.le_succ _)
        have hfu := h0 u hu; have hfv := h0 v hv
        have hval : (f u).val - 1 = (f v).val - 1 := congrArg Fin.val heq
        exact hf u (hTS hu) v (hTS hv) hadj (Fin.ext (by omega))

theorem lay_one_le_colorable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : ℕ} (hc : IsColorable G c) : layLe G 1 c :=
  let ⟨f⟩ := hc; paramLe_colorable_on ⟨f, fun _ _ _ _ h => f.valid h⟩

private theorem walk_exit_edge {V : Type*} {G : SimpleGraph V} {S T : Finset V} :
    ∀ {a b : (S : Set V)} (_ : (G.induce (S : Set V)).Walk a b),
      a.1 ∈ T → b.1 ∉ T → ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ G.Adj x y
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, @Walk.cons _ _ _ w _ hadj rest, ha, hb =>
    open Classical in
    if hw : w.1 ∈ T then walk_exit_edge rest hw hb
    else ⟨a.1, ha, w.1, w.2, hw, hadj⟩

private theorem walkInduceMono_support_map {V : Type*} {G : SimpleGraph V}
    {S T : Finset V} (hTS : T ⊆ S) : ∀ {u v : (T : Set V)}
    (p : (G.induce (T : Set V)).Walk u v),
    (walkInduceMono hTS p).support = p.support.map (fun x => ⟨x.1, hTS x.2⟩)
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by
    simp only [walkInduceMono, Walk.support_cons, List.map_cons]
    exact congrArg _ (walkInduceMono_support_map hTS rest)

private theorem walkInduceMono_isPath {V : Type*} {G : SimpleGraph V}
    {S T : Finset V} (hTS : T ⊆ S) {u v : (T : Set V)}
    {p : (G.induce (T : Set V)).Walk u v} (hp : p.IsPath) :
    (walkInduceMono hTS p).IsPath := by
  rw [Walk.isPath_def, walkInduceMono_support_map]
  exact hp.support_nodup.map fun a b h => Subtype.ext (congrArg (fun z : (S : Set V) => z.1) h)

private theorem isAcyclic_induce_subset {V : Type*} {G : SimpleGraph V}
    {S T : Finset V} (hTS : T ⊆ S) (h : (G.induce (S : Set V)).IsAcyclic) :
    (G.induce (T : Set V)).IsAcyclic :=
  h.embedding
    { toFun := fun x => ⟨x.1, hTS x.2⟩
      inj' := fun _ _ hx => Subtype.ext (congrArg (fun z : (S : Set V) => z.1) hx)
      map_rel_iff' := Iff.rfl }

/-- Helper for Lemma 7.1: a tree of radius `≤ d` from `r` has `bfs*_ℓ ≤ d` and `bfs_ℓ ≤ d + 1`. -/
theorem paramLe_tree_radius {V : Type*} [DecidableEq V] {G : SimpleGraph V} {ℓ : ℕ} :
    ∀ {d : ℕ} {S : Finset V} {r : V},
      (G.induce (S : Set V)).IsTree → r ∈ S →
      (∀ v ∈ S, bfsLayerOn G S r v ≤ d) →
      ParamLe G ℓ true true S d ∧ ParamLe G ℓ false true S (d + 1)
  | 0, S, r, htree, hr, hrad => by
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have ha0 := Nat.eq_zero_of_le_zero (hrad a ha)
      have hb0 := Nat.eq_zero_of_le_zero (hrad b hb)
      classical
      simp only [bfsLayerOn, hr, ha, hb, and_self, ↓reduceDIte] at ha0 hb0
      have ear := htree.connected.dist_eq_zero_iff.mp ha0
      have ebr := htree.connected.dist_eq_zero_iff.mp hb0
      exact (congrArg Subtype.val ear).symm.trans (congrArg Subtype.val ebr)
    exact ⟨.clique ⟨r, hr⟩ (isCliqueOn_of_card_le_one hcard) (by simp),
      .clique ⟨r, hr⟩ (isCliqueOn_of_card_le_one hcard) (by simp [hcard])⟩
  | d + 1, S, r, htree, hr, hrad => by
    suffices hsub : ParamLe G ℓ true true (S.erase r) d ∧
        ParamLe G ℓ false true (S.erase r) (d + 1) from
      ⟨ParamLe.del_any S r d hsub.1, ParamLe.del_any S r (d + 1) hsub.2⟩
    have hcomp : ∀ C : (G.induce (S.erase r : Set V)).ConnectedComponent,
        ParamLe G ℓ true true (compFinset G (S.erase r) C) d ∧
        ParamLe G ℓ false true (compFinset G (S.erase r) C) (d + 1) := by
      intro C
      set T := compFinset G (S.erase r) C
      have hTer : T ⊆ S.erase r := compFinset_subset G (S.erase r) C
      have hTS : T ⊆ S := hTer.trans (Finset.erase_subset r S)
      have hrT : r ∉ T := fun h => Finset.notMem_erase r S (hTer h)
      have hTconn : (G.induce (T : Set V)).Connected := compFinset_connected G (S.erase r) C
      have hTtree : (G.induce (T : Set V)).IsTree :=
        ⟨hTconn, isAcyclic_induce_subset hTS htree.isAcyclic⟩
      obtain ⟨u₀, hu₀⟩ := compFinset_nonempty G (S.erase r) C
      obtain ⟨p0⟩ := htree.connected ⟨u₀, hTS hu₀⟩ ⟨r, hr⟩
      obtain ⟨c, hcT, y, hyS, hyT, hadjcy⟩ := walk_exit_edge p0 hu₀ hrT
      have hyr : y = r := by
        by_contra hne
        exact hyT (compFinset_closed C hcT (Finset.mem_erase.mpr ⟨hne, hyS⟩) hadjcy)
      rw [hyr] at hadjcy
      refine paramLe_tree_radius hTtree hcT fun v hv => ?_
      rw [bfsLayerOn_of_mem hcT hv]
      obtain ⟨q, hqlen⟩ := hTconn.exists_walk_length_eq_dist ⟨c, hcT⟩ ⟨v, hv⟩
      have hqpath : q.IsPath := Walk.isPath_of_length_eq_dist q hqlen
      let qS := walkInduceMono hTS q
      have hqSpath : qS.IsPath := walkInduceMono_isPath hTS hqpath
      have hrNotMem : (⟨r, hr⟩ : (S : Set V)) ∉ qS.support := by
        rw [walkInduceMono_support_map]
        rintro hmem
        obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
        have hxr : x.1 = r := congrArg (fun z : (S : Set V) => z.1) hx
        exact hrT (hxr ▸ x.2)
      have hadjrc : (G.induce (S : Set V)).Adj ⟨r, hr⟩ ⟨c, hTS hcT⟩ := hadjcy.symm
      let q' : (G.induce (S : Set V)).Walk ⟨r, hr⟩ ⟨v, hTS hv⟩ :=
        Walk.cons hadjrc qS
      have hq'path : q'.IsPath := Walk.IsPath.cons hqSpath hrNotMem
      obtain ⟨pv, hpvlen⟩ := htree.connected.exists_walk_length_eq_dist ⟨r, hr⟩ ⟨v, hTS hv⟩
      have hpvpath : pv.IsPath := Walk.isPath_of_length_eq_dist pv hpvlen
      have heq : (⟨q', hq'path⟩ : (G.induce (S : Set V)).Path _ _) = ⟨pv, hpvpath⟩ :=
        (htree.isAcyclic.subsingleton_path _ _).elim _ _
      have hlen : q'.length = pv.length := congrArg (fun p => p.1.length) heq
      have hrv := hrad v (hTS hv)
      rw [bfsLayerOn_of_mem hr (hTS hv)] at hrv
      have hq'len : q'.length = q.length + 1 := by
        simp only [q', Walk.length_cons, qS, walkInduceMono_length]
      have hdist_eq : (G.induce (T : Set V)).dist ⟨c, hcT⟩ ⟨v, hv⟩ = q.length := hqlen.symm
      change (G.induce (T : Set V)).dist ⟨c, hcT⟩ ⟨v, hv⟩ ≤ d
      omega
    exact ⟨ParamLe.of_all_components fun C => (hcomp C).1,
      ParamLe.of_all_components fun C => (hcomp C).2⟩

private theorem walk_append_isPath {V : Type*} {G : SimpleGraph V}
    {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.Nodup.append hp.support_nodup (hq.support_nodup.tail) ?_
  intro z hzp hzq
  have hzqs : z ∈ q.support := List.mem_of_mem_tail hzq
  have hzv : z = v := hdisj z hzp hzqs
  subst hzv
  have hnd := hq.support_nodup
  rw [show q.support = z :: q.support.tail from by cases q <;> rfl] at hnd
  exact (List.nodup_cons.mp hnd).1 hzq

/-- Lemma 7.1 (`Trees` in `[IKLMMNSW26]`): every finite acyclic graph (forest) satisfies
    `bfs*_ℓ(G) ≤ ℓ` and `bfs_ℓ(G) ≤ ℓ + 1` for all `ℓ ≥ 1`. -/
theorem paramLe_acyclic_on {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hacyc : (G.induce (S : Set V)).IsAcyclic) :
    ParamLe G ℓ true true S ℓ ∧ ParamLe G ℓ false true S (ℓ + 1) := by
  have hcomp : ∀ C : (G.induce (S : Set V)).ConnectedComponent,
      ParamLe G ℓ true true (compFinset G S C) ℓ ∧
      ParamLe G ℓ false true (compFinset G S C) (ℓ + 1) := by
    intro C
    set T := compFinset G S C
    have hTne : T.Nonempty := compFinset_nonempty G S C
    have hTconn : (G.induce (T : Set V)).Connected := compFinset_connected G S C
    have hTtree : (G.induce (T : Set V)).IsTree :=
      ⟨hTconn, isAcyclic_induce_subset (compFinset_subset G S C) hacyc⟩
    obtain ⟨r, hr⟩ := hTne
    by_cases hrad : ∀ v ∈ T, bfsLayerOn G T r v ≤ ℓ
    · exact paramLe_tree_radius hTtree hr hrad
    · push Not at hrad
      obtain ⟨vfar, hvfar, hfar⟩ := hrad
      have hncl : ¬ IsCliqueOn G T := fun hcl => by
        have hne : r ≠ vfar := by
          intro h; subst h; rw [bfsLayerOn_self hr] at hfar; omega
        have hadj : (G.induce (T : Set V)).Adj ⟨r, hr⟩ ⟨vfar, hvfar⟩ := hcl r hr vfar hvfar hne
        rw [bfsLayerOn_of_mem hr hvfar] at hfar
        have h1 : (G.induce (T : Set V)).dist ⟨r, hr⟩ ⟨vfar, hvfar⟩ = 1 :=
          dist_eq_one_iff_adj.mpr hadj
        omega
      have hprop := bfsLayerOn_proper_of_far hr hvfar (by omega : ℓ ≤ bfsLayerOn G T r vfar)
      have hwin : ∀ i : ℕ,
          ParamLe G ℓ true true (windowSet T (bfsLayerOn G T r) ℓ i) (ℓ - 1) ∧
          ParamLe G ℓ false true (windowSet T (bfsLayerOn G T r) ℓ i) ℓ := by
        intro i
        set W := windowSet T (bfsLayerOn G T r) ℓ i
        have hwc : ∀ D : (G.induce (W : Set V)).ConnectedComponent,
            ParamLe G ℓ true true (compFinset G W D) (ℓ - 1) ∧
            ParamLe G ℓ false true (compFinset G W D) ℓ := by
          intro D
          set K := compFinset G W D
          have hKW : K ⊆ W := compFinset_subset G W D
          have hKT : K ⊆ T := hKW.trans (windowSet_subset _ _ _ _)
          have hKne : K.Nonempty := compFinset_nonempty G W D
          have hKconn : (G.induce (K : Set V)).Connected := compFinset_connected G W D
          have hKtree : (G.induce (K : Set V)).IsTree :=
            ⟨hKconn, isAcyclic_induce_subset hKT hTtree.isAcyclic⟩
          obtain ⟨u₀, hu₀K, hu₀min⟩ := Finset.exists_min_image K (bfsLayerOn G T r) hKne
          have hKrad : ∀ v ∈ K, bfsLayerOn G K u₀ v ≤ ℓ - 1 := by
            intro v hvK
            rw [bfsLayerOn_of_mem hu₀K hvK]
            obtain ⟨p0, hp0len⟩ := hTconn.exists_walk_length_eq_dist ⟨r, hr⟩ ⟨u₀, hKT hu₀K⟩
            have hp0path := Walk.isPath_of_length_eq_dist p0 hp0len
            obtain ⟨q, hqlen⟩ := hKconn.exists_walk_length_eq_dist ⟨u₀, hu₀K⟩ ⟨v, hvK⟩
            have hqpath := Walk.isPath_of_length_eq_dist q hqlen
            let qT := walkInduceMono hKT q
            have hqTpath := walkInduceMono_isPath hKT hqpath
            have hdisj : ∀ z ∈ p0.support, z ∈ qT.support → z = ⟨u₀, hKT hu₀K⟩ := by
              intro z hzp hzq
              by_contra hzne
              have hzK : z.1 ∈ K := by
                rw [walkInduceMono_support_map] at hzq
                obtain ⟨x, _, hx⟩ := List.mem_map.mp hzq
                exact congrArg (fun y : (T : Set V) => y.1) hx ▸ x.2
              have hmin := hu₀min z.1 hzK
              rw [bfsLayerOn_of_mem hr (hKT hu₀K), bfsLayerOn_of_mem hr (hKT hzK)] at hmin
              have hsplit := Walk.take_spec p0 hzp
              have hlen_sum : (p0.takeUntil z hzp).length + (p0.dropUntil z hzp).length =
                  p0.length := by
                rw [← Walk.length_append, hsplit]
              have hdrop_pos : 0 < (p0.dropUntil z hzp).length := by
                cases hd : p0.dropUntil z hzp with
                | nil => exact absurd rfl hzne
                | cons _ _ => simp
              have hdz : (G.induce (T : Set V)).dist ⟨r, hr⟩ ⟨z.1, hKT hzK⟩ ≤
                  (p0.takeUntil z hzp).length := dist_le _
              omega
            have happ_path := walk_append_isPath hp0path hqTpath hdisj
            obtain ⟨pv, hpvlen⟩ := hTconn.exists_walk_length_eq_dist ⟨r, hr⟩ ⟨v, hKT hvK⟩
            have hpvpath := Walk.isPath_of_length_eq_dist pv hpvlen
            have heq : (⟨p0.append qT, happ_path⟩ : (G.induce (T : Set V)).Path _ _) =
                ⟨pv, hpvpath⟩ :=
              (hTtree.isAcyclic.subsingleton_path _ _).elim _ _
            have hlen : p0.length + qT.length = pv.length := by
              rw [← Walk.length_append]; exact congrArg (fun p => p.1.length) heq
            rw [walkInduceMono_length] at hlen
            have hu₀W := mem_windowSet_iff.mp (hKW hu₀K)
            have hvW := mem_windowSet_iff.mp (hKW hvK)
            rw [bfsLayerOn_of_mem hr (hKT hu₀K)] at hu₀W
            rw [bfsLayerOn_of_mem hr (hKT hvK)] at hvW
            omega
          have hb := paramLe_tree_radius (ℓ := ℓ) hKtree hu₀K hKrad
          refine ⟨hb.1, ?_⟩
          have hb2 := hb.2
          rwa [Nat.sub_add_cancel hℓ] at hb2
        exact ⟨ParamLe.of_all_components fun D => (hwc D).1,
          ParamLe.of_all_components fun D => (hwc D).2⟩
      constructor
      · have h1 := ParamLe.lay hTconn hncl (bfsLayerOn G T r) (isLayeringOn_bfsLayerOn G T r)
          hprop (fun _ => ⟨r, hr, fun _ _ => rfl⟩) fun i => (hwin i).1
        rwa [Nat.sub_add_cancel hℓ] at h1
      · exact ParamLe.lay hTconn hncl (bfsLayerOn G T r) (isLayeringOn_bfsLayerOn G T r)
          hprop (fun _ => ⟨r, hr, fun _ _ => rfl⟩) fun i => (hwin i).2
  exact ⟨ParamLe.of_all_components fun C => (hcomp C).1,
    ParamLe.of_all_components fun C => (hcomp C).2⟩

theorem bfs_acyclic {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hacyc : G.IsAcyclic) :
    bfsStarLe G ℓ ℓ ∧ bfsLe G ℓ (ℓ + 1) :=
  paramLe_acyclic_on hℓ <|
    hacyc.embedding
      { toFun := Subtype.val
        inj' := Subtype.val_injective
        map_rel_iff' := Iff.rfl }

/-- Complete proof of `BasicsSpec` declared in `IteratedLayeringStatement.lean`. -/
theorem basicsSpec_proved.{u} : BasicsSpec.{u} :=
  ⟨fun _ _ _ _ _ _ _ h hle => h.mono_k hle,
   fun G ℓ st bfs S => paramLe_exists_le_card G ℓ st bfs S,
   fun _ _ _ _ S r k h => ParamLe.del_any S r k h,
   fun _ _ _ _ =>
     ⟨ParamLe.to_starred, ParamLe.to_starred, ParamLe.to_nonbfs, ParamLe.to_nonbfs,
      fun hω h => h.to_unstarred_add_cliqueNum (fun T _ => hω T),
      fun hω h => h.to_unstarred_add_cliqueNum (fun T _ => hω T)⟩,
   fun _ _ _ _ _ _ ⟨e⟩ => paramLe_iff_of_iso e,
   fun _ hb => bfs_bipartite hb,
   fun _ _ hc => lay_one_le_colorable hc,
   fun _ _ hℓ ha => bfs_acyclic hℓ ha⟩

end ClassBounds

end IteratedLayerings
