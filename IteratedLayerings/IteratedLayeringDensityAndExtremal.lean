import IteratedLayerings.IteratedLayeringThresholds

/-!
# Iterated Layerings — Edge-Density Supremum, Extremal `bfs*_1`, and Non-Heredity

Density/extremal submodule of the 9-module formalization of `[IKLMMNSW26]` (`arXiv:2612.04784v1`,
*Iterated Treewidth*), reusing `splitCocktail` and `p3Blowup` from
`IteratedLayeringThresholds.lean`:

1. **Main Theorem 4 (`mainTheorem4Spec_proved`, `[IKLMMNSW26]` §3.5 open question after
   Lemma 3.16 `BFS-AvgDeg` & Lemma 3.17 tightenings):**
   - `lay_2(G) ≤ 1 → |E(G)| = 0`, and strict `|E(G)| < 2^{k - 2} |V(G)|` for nonempty `G`
     with `lay_2(G) ≤ k` (`k ≥ 2`).
   - Exact matching bipartite halving family `K_{2^{k - 2}, N}` (`lay_2 ≤ k`, exact `= k`
     for `N ≥ 2^{k - 2}`), establishing `IsLUB` and `sSup = 2^{k - 2}` for both
     `lay2DensitySet k` and `lay2ExactDensitySet k`.
   - Companion Lemma 3.17 tightenings: general `2 |E(G)| < 2^k ω(G) |V(G)|` (`k ≥ 0`) and
     triangle-free strict `|E(G)| < 2^{k - 1} |V(G)|` (`k ≥ 1`, explicit `k = 1`
     `DEL`/`LAY` base steps).
   - Exact `lay*_2(K_{2^m, N}) = m + 1` (`m ≥ 1, N ≥ 2^m`, sharpening Lemma 6.3).
   - Exact `bfs*_2(K_{a, b}) = if max a b ≤ 1 then 0 else min a b` (`a, b ≥ 1`).
2. **Main Theorem 5 & Companion Proposition 6 (`mainTheorem5Spec_proved`, Table 2
   `n`-vertex graphs row and unbounded single-vertex non-heredity contrasting with
   Lemmas 2.9 and 2.11).**
-/

namespace IteratedLayerings

open Finset SimpleGraph

/-! ### 1. Directed-Edge Counting Helpers (`dirEdgeCard = 2 |E|`) -/

section DirEdgeHelpers

/-- Number of ordered adjacent pairs `(u, v) ∈ S × S` in `G` (equals `2 |E(G[S])|`). -/
noncomputable def dirEdgeCard {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  open Classical in ∑ v ∈ S, (S.filter fun w => G.Adj v w).card

theorem dirEdgeCard_empty {V : Type*} (G : SimpleGraph V) :
    dirEdgeCard G ∅ = 0 := by
  simp [dirEdgeCard]

theorem dirEdgeCard_univ_eq_twice_edgeCard {V : Type*} [Fintype V] (G : SimpleGraph V) :
    dirEdgeCard G Finset.univ = 2 * edgeCard G := by
  classical
  unfold dirEdgeCard edgeCard
  have hdeg : ∀ v : V, (Finset.univ.filter fun w => G.Adj v w).card = G.degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg]
  exact G.sum_degrees_eq_twice_card_edges

theorem dirEdgeCard_le_card_mul_pred {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} : dirEdgeCard G S ≤ S.card * (S.card - 1) := by
  classical
  unfold dirEdgeCard
  calc ∑ v ∈ S, (S.filter fun w => G.Adj v w).card
      ≤ ∑ _v ∈ S, (S.card - 1) := Finset.sum_le_sum fun v hv => by
        have hsub : S.filter (fun w => G.Adj v w) ⊆ S.erase v := fun w hw => by
          obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hwS⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv])
    _ = S.card * (S.card - 1) := by simp

theorem dirEdgeCard_eq_zero_of_edgeless {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hedg : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) : dirEdgeCard G S = 0 := by
  classical
  unfold dirEdgeCard
  refine Finset.sum_eq_zero fun v hv => Finset.card_eq_zero.mpr ?_
  ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  exact fun hw => hedg v hv w hw

/-- Finite set of connected components of `G[S]` (no `Fintype` instance required). -/
noncomputable def compsFinset {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Finset (G.induce (S : Set V)).ConnectedComponent :=
  open Classical in
  S.attach.image fun x => (G.induce (S : Set V)).connectedComponentMk ⟨x.1, x.2⟩

theorem compsFinset_nonempty {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) : (compsFinset G S).Nonempty := by
  classical
  obtain ⟨u, hu⟩ := hS
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨u, hu⟩)⟩

private theorem sum_eq_sum_compFinset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (f : V → ℕ) :
    ∑ v ∈ S, f v =
      ∑ C ∈ compsFinset G S, ∑ v ∈ compFinset G S C, f v := by
  classical
  have hpart : S = (compsFinset G S).biUnion (fun C => compFinset G S C) := by
    ext v; simp only [Finset.mem_biUnion, mem_compFinset_iff, compsFinset, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun hv => ⟨_, ⟨v, hv, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
  have hdisj : Set.PairwiseDisjoint (compsFinset G S : Set (G.induce (S : Set V)).ConnectedComponent)
      (fun C => compFinset G S C) := by
    intro C₁ _ C₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
    exact hne ((mem_compFinset_iff.mp h1).2.symm.trans (mem_compFinset_iff.mp h2).2)
  conv_lhs => rw [hpart]
  exact Finset.sum_biUnion hdisj

theorem card_eq_sum_compFinset {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    S.card = ∑ C ∈ compsFinset G S, (compFinset G S C).card := by
  simpa using sum_eq_sum_compFinset G S (fun _ => 1)

theorem dirEdgeCard_eq_sum_compFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    dirEdgeCard G S =
      ∑ C ∈ compsFinset G S, dirEdgeCard G (compFinset G S C) := by
  classical
  unfold dirEdgeCard
  rw [sum_eq_sum_compFinset G S]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun v hv => ?_
  congr 1; ext w; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hwS, hadj⟩ => ⟨compFinset_closed C hv hwS hadj, hadj⟩,
    fun ⟨hwC, hadj⟩ => ⟨compFinset_subset G S C hwC, hadj⟩⟩

theorem dirEdgeCard_erase_add {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {r : V} (hr : r ∈ S) :
    open Classical in
    dirEdgeCard G S =
      dirEdgeCard G (S.erase r) + 2 * ((S.erase r).filter fun w => G.Adj r w).card := by
  classical
  unfold dirEdgeCard
  rw [← Finset.add_sum_erase S _ hr]
  have hrm : (S.filter fun w => G.Adj r w) = (S.erase r).filter fun w => G.Adj r w := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hw, ha⟩ => ⟨⟨ha.ne.symm, hw⟩, ha⟩, fun ⟨⟨_, hw⟩, ha⟩ => ⟨hw, ha⟩⟩
  have hstep : ∀ v ∈ S.erase r,
      (S.filter fun w => G.Adj v w).card =
        ((S.erase r).filter fun w => G.Adj v w).card + if G.Adj r v then 1 else 0 := by
    intro v _
    by_cases ha : G.Adj r v
    · simp only [ha, ↓reduceIte]
      have heq : (S.filter fun w => G.Adj v w) =
          insert r ((S.erase r).filter fun w => G.Adj v w) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hwS, hvw⟩
          by_cases hwr : w = r
          · exact Or.inl hwr
          · exact Or.inr ⟨⟨hwr, hwS⟩, hvw⟩
        · rintro (rfl | ⟨⟨_, hwS⟩, hvw⟩)
          · exact ⟨hr, ha.symm⟩
          · exact ⟨hwS, hvw⟩
      rw [heq, Finset.card_insert_of_notMem (by simp)]
    · simp only [ha, ↓reduceIte, add_zero]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hwS, hvw⟩ => ⟨⟨fun hwr => ha (hwr ▸ hvw.symm), hwS⟩, hvw⟩,
        fun ⟨⟨_, hwS⟩, hvw⟩ => ⟨hwS, hvw⟩⟩
  rw [hrm, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_boole]
  simp only [Nat.cast_id]; omega

theorem dirEdgeCard_le_sum_windows {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {layer : V → ℕ} (hlay : IsLayeringOn G S layer)
    {i₀ M : ℕ} (hlo : ∀ v ∈ S, i₀ ≤ layer v) (hhi : ∀ v ∈ S, layer v < M) :
    dirEdgeCard G S ≤ ∑ i ∈ Finset.Ico i₀ M, dirEdgeCard G (windowSet S layer 2 i) := by
  classical
  unfold dirEdgeCard
  have hswap :
      ∑ i ∈ Finset.Ico i₀ M, ∑ v ∈ windowSet S layer 2 i,
        ((windowSet S layer 2 i).filter fun w => G.Adj v w).card =
      ∑ v ∈ S, ∑ i ∈ Finset.Ico i₀ M,
        if i ≤ layer v ∧ layer v < i + 2 then
          ((windowSet S layer 2 i).filter fun w => G.Adj v w).card
        else 0 := by
    calc ∑ i ∈ Finset.Ico i₀ M, ∑ v ∈ windowSet S layer 2 i,
            ((windowSet S layer 2 i).filter fun w => G.Adj v w).card
        = ∑ i ∈ Finset.Ico i₀ M, ∑ v ∈ S,
            if i ≤ layer v ∧ layer v < i + 2 then
              ((windowSet S layer 2 i).filter fun w => G.Adj v w).card
            else 0 := Finset.sum_congr rfl fun i _ => by rw [windowSet, Finset.sum_filter]
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun v hv => ?_
  have hvlo := hlo v hv; have hvhi := hhi v hv
  by_cases heq : layer v = i₀
  · have hmem : i₀ ∈ Finset.Ico i₀ M := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hsub : (S.filter fun w => G.Adj v w) ⊆
        (windowSet S layer 2 i₀).filter fun w => G.Adj v w := fun w hw => by
      obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
      have hs := hlay v hv w hwS hadj; have hwlo := hlo w hwS
      exact Finset.mem_filter.mpr ⟨mem_windowSet_iff.mpr ⟨hwS, hwlo, by omega⟩, hadj⟩
    let g : ℕ → ℕ := fun i =>
      if i ≤ layer v ∧ layer v < i + 2 then
        ((windowSet S layer 2 i).filter fun w => G.Adj v w).card else 0
    calc (S.filter fun w => G.Adj v w).card
        ≤ ((windowSet S layer 2 i₀).filter fun w => G.Adj v w).card := Finset.card_le_card hsub
      _ = g i₀ := by simp [g, heq]
      _ ≤ ∑ i ∈ Finset.Ico i₀ M, g i :=
          Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
  · have hm1 : layer v - 1 ∈ Finset.Ico i₀ M := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hm2 : layer v ∈ Finset.Ico i₀ M := Finset.mem_Ico.mpr ⟨hvlo, hvhi⟩
    have hsub : (S.filter fun w => G.Adj v w) ⊆
        ((windowSet S layer 2 (layer v - 1)).filter fun w => G.Adj v w) ∪
        ((windowSet S layer 2 (layer v)).filter fun w => G.Adj v w) := fun w hw => by
      obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
      have hs := hlay v hv w hwS hadj
      by_cases hle : layer v ≤ layer w
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨mem_windowSet_iff.mpr ⟨hwS, hle, by omega⟩, hadj⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨mem_windowSet_iff.mpr ⟨hwS, by omega, by omega⟩, hadj⟩)
    have hpair : ({layer v - 1, layer v} : Finset ℕ) ⊆ Finset.Ico i₀ M := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc (S.filter fun w => G.Adj v w).card
        ≤ ((windowSet S layer 2 (layer v - 1)).filter fun w => G.Adj v w).card +
          ((windowSet S layer 2 (layer v)).filter fun w => G.Adj v w).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ = ∑ i ∈ ({layer v - 1, layer v} : Finset ℕ),
            if i ≤ layer v ∧ layer v < i + 2 then
              ((windowSet S layer 2 i).filter fun w => G.Adj v w).card else 0 := by
          rw [Finset.sum_pair (by omega)]
          have h1 : layer v - 1 ≤ layer v ∧ layer v < layer v - 1 + 2 := by omega
          have h2 : layer v ≤ layer v ∧ layer v < layer v + 2 := by omega
          simp [h1, h2]
      _ ≤ _ := Finset.sum_le_sum_of_subset hpair

theorem sum_window_card_lt_twice {V : Type*} [DecidableEq V] {S : Finset V}
    (layer : V → ℕ) {i₀ M : ℕ} (hmin : ∃ v₀ ∈ S, layer v₀ = i₀) :
    ∑ i ∈ Finset.Ico i₀ M, (windowSet S layer 2 i).card < 2 * S.card := by
  classical
  have hswap :
      ∑ i ∈ Finset.Ico i₀ M, (windowSet S layer 2 i).card =
      ∑ v ∈ S, ((Finset.Ico i₀ M).filter fun i => i ≤ layer v ∧ layer v < i + 2).card := by
    simp_rw [windowSet, Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  have hle : ∀ v ∈ S,
      ((Finset.Ico i₀ M).filter fun i => i ≤ layer v ∧ layer v < i + 2).card ≤ 2 := fun v _ => by
    have hsub : ((Finset.Ico i₀ M).filter fun i => i ≤ layer v ∧ layer v < i + 2) ⊆
        {layer v - 1, layer v} := fun i hi => by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  obtain ⟨v₀, hv₀, hv₀eq⟩ := hmin
  have hlt : ((Finset.Ico i₀ M).filter fun i => i ≤ layer v₀ ∧ layer v₀ < i + 2).card < 2 := by
    have hsub : ((Finset.Ico i₀ M).filter fun i => i ≤ layer v₀ ∧ layer v₀ < i + 2) ⊆ {i₀} :=
      fun i hi => by
        obtain ⟨hI, h1, h2⟩ := Finset.mem_filter.mp hi
        have := (Finset.mem_Ico.mp hI).1
        simp only [Finset.mem_singleton]; omega
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (by simp)
  calc ∑ v ∈ S, ((Finset.Ico i₀ M).filter fun i => i ≤ layer v ∧ layer v < i + 2).card
      < ∑ _v ∈ S, 2 := Finset.sum_lt_sum hle ⟨v₀, hv₀, hlt⟩
    _ = 2 * S.card := by simp [mul_comm]

end DirEdgeHelpers

/-! ### 2. Strict Edge-Density Bounds (Lemma 3.16 Open Q & Lemma 3.17 Tightenings) -/

section DensityBounds

/-- Strict upper bound for `lay_2` (`[IKLMMNSW26]` §3.5, Lemma 3.16 sharpening):
    `lay_2 ≤ 1 → |E| = 0`, and `lay_2 ≤ k` (`k ≥ 2`, `S.Nonempty`) `→ 2 |E(G[S])| < 2^{k-1} |S|`. -/
theorem dirEdgeCard_lt_of_layLe {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {k : ℕ} (h : ParamLe G 2 false false S k) :
    (k ≤ 1 → dirEdgeCard G S = 0) ∧
    (2 ≤ k → S.Nonempty → dirEdgeCard G S < 2 ^ (k - 1) * S.card) := by
  have hind : ∀ {T : Finset V} {m : ℕ}, ParamLeInd G 2 false false T m →
      (m ≤ 1 → dirEdgeCard G T = 0) ∧
      (2 ≤ m → T.Nonempty → dirEdgeCard G T < 2 ^ (m - 1) * T.card) := by
    intro T m hT
    induction hT with
    | empty _ => exact ⟨fun _ => dirEdgeCard_empty G, fun _ hne => absurd hne (by simp)⟩
    | clique T hT _ m hm =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      refine ⟨fun hm1 => ?_, fun hm2 _ => ?_⟩
      · exact dirEdgeCard_eq_zero_of_edgeless fun u hu v hv ha =>
          ha.ne (Finset.card_le_one.mp (show T.card ≤ 1 by omega) u hu v hv)
      · have hpow : T.card - 1 < 2 ^ (m - 1) :=
          lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := m - 1))
        calc dirEdgeCard G T ≤ T.card * (T.card - 1) := dirEdgeCard_le_card_mul_pred
          _ = (T.card - 1) * T.card := mul_comm _ _
          _ < 2 ^ (m - 1) * T.card := Nat.mul_lt_mul_of_pos_right hpow hT.card_pos
    | disconn T hT _ _ _ ih =>
      refine ⟨fun hm1 => ?_, fun hm2 _ => ?_⟩
      · rw [dirEdgeCard_eq_sum_compFinset]
        exact Finset.sum_eq_zero fun C _ => (ih C).1 hm1
      · rw [dirEdgeCard_eq_sum_compFinset, card_eq_sum_compFinset G T, Finset.mul_sum]
        exact Finset.sum_lt_sum_of_nonempty (compsFinset_nonempty hT) fun C _ =>
          (ih C).2 hm2 (compFinset_nonempty G T C)
    | del T hconn hncl r hr m hsub ih =>
      classical
      have h3 := card_ge_three_of_connected_not_clique hconn hncl
      have hcard_er : (T.erase r).card = T.card - 1 := Finset.card_erase_of_mem hr
      have hdeg_le : ((T.erase r).filter fun w => G.Adj r w).card ≤ T.card - 1 :=
        (Finset.card_filter_le _ _).trans (le_of_eq hcard_er)
      refine ⟨fun hm1 => ?_, fun hm2 _ => ?_⟩
      · have hm0 : m = 0 := by omega
        subst hm0
        have he := paramLe_unstarred_zero_iff.mp (paramLe_iff_ind.mpr hsub)
        rw [he] at hcard_er; simp at hcard_er; omega
      · rw [dirEdgeCard_erase_add hr, Nat.add_sub_cancel]
        by_cases hm_one : m ≤ 1
        · have hz := ih.1 hm_one
          have hpow : 2 ≤ 2 ^ m := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          rw [hz, zero_add]
          calc 2 * ((T.erase r).filter fun w => G.Adj r w).card
              ≤ 2 * (T.card - 1) := Nat.mul_le_mul_left 2 hdeg_le
            _ < 2 * T.card := by omega
            _ ≤ 2 ^ m * T.card := Nat.mul_le_mul_right T.card hpow
        · have hne_er : (T.erase r).Nonempty := Finset.card_pos.mp (by omega)
          have hlt := ih.2 (by omega) hne_er
          rw [hcard_er] at hlt
          have h2le : 2 ≤ 2 ^ (m - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow_eq : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_two]
          calc dirEdgeCard G (T.erase r) + 2 * ((T.erase r).filter fun w => G.Adj r w).card
              < 2 ^ (m - 1) * (T.card - 1) + 2 * (T.card - 1) := by
                have := Nat.mul_le_mul_left 2 hdeg_le; omega
            _ ≤ 2 ^ (m - 1) * (T.card - 1) + 2 ^ (m - 1) * (T.card - 1) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ h2le) _
            _ = 2 ^ m * (T.card - 1) := by rw [hpow_eq, add_mul]
            _ < 2 ^ m * T.card := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    | lay T hconn _ layer hlay _ _ m _ ih =>
      have hneT := connected_nonempty hconn
      obtain ⟨v₀, hv₀, hv₀min⟩ := Finset.exists_min_image T layer hneT
      let i₀ := layer v₀; let M := T.sup layer + 1
      have hhi : ∀ v ∈ T, layer v < M := fun v hv =>
        Nat.lt_succ_of_le (Finset.le_sup (f := layer) hv)
      refine ⟨fun hm1 => ?_, fun _ _ => ?_⟩
      · have hsum0 : ∑ i ∈ Finset.Ico i₀ M, dirEdgeCard G (windowSet T layer 2 i) = 0 :=
          Finset.sum_eq_zero fun i _ => (ih i).1 (by omega)
        exact Nat.eq_zero_of_le_zero ((dirEdgeCard_le_sum_windows hlay hv₀min hhi).trans_eq hsum0)
      · rw [Nat.add_sub_cancel]
        by_cases hm_one : m ≤ 1
        · have hsum0 : ∑ i ∈ Finset.Ico i₀ M, dirEdgeCard G (windowSet T layer 2 i) = 0 :=
            Finset.sum_eq_zero fun i _ => (ih i).1 hm_one
          exact lt_of_le_of_lt ((dirEdgeCard_le_sum_windows hlay hv₀min hhi).trans_eq hsum0)
            (Nat.mul_pos (by positivity) hneT.card_pos)
        · have hw_le : ∀ i ∈ Finset.Ico i₀ M,
              dirEdgeCard G (windowSet T layer 2 i) ≤
                2 ^ (m - 1) * (windowSet T layer 2 i).card := fun i _ => by
            rcases (windowSet T layer 2 i).eq_empty_or_nonempty with he | hne
            · rw [he, dirEdgeCard_empty]; simp
            · exact le_of_lt ((ih i).2 (by omega) hne)
          have hsum_lt := sum_window_card_lt_twice layer (M := M) ⟨v₀, hv₀, rfl⟩
          have hpow_eq : 2 ^ (m - 1) * 2 = 2 ^ m := by
            rw [← pow_succ, show m - 1 + 1 = m by omega]
          calc dirEdgeCard G T
              ≤ ∑ i ∈ Finset.Ico i₀ M, dirEdgeCard G (windowSet T layer 2 i) :=
                dirEdgeCard_le_sum_windows hlay hv₀min hhi
            _ ≤ ∑ i ∈ Finset.Ico i₀ M, 2 ^ (m - 1) * (windowSet T layer 2 i).card :=
                Finset.sum_le_sum hw_le
            _ = 2 ^ (m - 1) * ∑ i ∈ Finset.Ico i₀ M, (windowSet T layer 2 i).card :=
                (Finset.mul_sum ..).symm
            _ < 2 ^ (m - 1) * (2 * T.card) :=
                Nat.mul_lt_mul_of_pos_left hsum_lt (by positivity)
            _ = 2 ^ m * T.card := by rw [← mul_assoc, hpow_eq]
  exact hind (paramLe_iff_ind.mp h)

/-- General-`ω` strict Lemma 3.17 tightening: `2 |E(G[S])| < 2^k ω |S|` for `S.Nonempty`. -/
theorem dirEdgeCard_lt_of_layStarLe_omega {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {ω : ℕ} (hω : ∀ T : Finset V, IsCliqueOn G T → T.card ≤ ω)
    {S : Finset V} {k : ℕ} (hS : S.Nonempty) (h : ParamLe G 2 true false S k) :
    dirEdgeCard G S < 2 ^ k * ω * S.card := by
  have hind : ∀ {T : Finset V} {m : ℕ}, ParamLeInd G 2 true false T m →
      T.Nonempty → dirEdgeCard G T < 2 ^ m * ω * T.card := by
    intro T m hT
    induction hT with
    | empty _ => intro hne; exact absurd hne (by simp)
    | clique T hT hcl m _ =>
      intro _
      have hTω := hω T hcl
      calc dirEdgeCard G T ≤ T.card * (T.card - 1) := dirEdgeCard_le_card_mul_pred
        _ = (T.card - 1) * T.card := mul_comm _ _
        _ < ω * T.card :=
            Nat.mul_lt_mul_of_pos_right (by have := hT.card_pos; omega) hT.card_pos
        _ = 1 * ω * T.card := by ring
        _ ≤ 2 ^ m * ω * T.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.one_le_two_pow)
    | disconn T hT _ _ _ ih =>
      intro _
      rw [dirEdgeCard_eq_sum_compFinset, card_eq_sum_compFinset G T, Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty (compsFinset_nonempty hT) fun C _ =>
        ih C (compFinset_nonempty G T C)
    | del T hconn hncl r hr m _ ih =>
      classical
      intro _
      have h3 := card_ge_three_of_connected_not_clique hconn hncl
      have hω2 : 2 ≤ ω := by
        obtain ⟨u, hu⟩ := connected_nonempty hconn
        obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) u
        obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ hadj _ =>
          have hcl2 : IsCliqueOn G {u, w.1} := fun a ha b hb hab => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact hadj | exact hadj.symm
          exact (Finset.card_pair fun e => hadj.ne (Subtype.ext e)) ▸ hω {u, w.1} hcl2
      have hcard_er : (T.erase r).card = T.card - 1 := Finset.card_erase_of_mem hr
      have hlt := ih (Finset.card_pos.mp (by omega))
      rw [hcard_er] at hlt
      have hdeg_le : ((T.erase r).filter fun w => G.Adj r w).card ≤ T.card - 1 :=
        (Finset.card_filter_le _ _).trans (le_of_eq hcard_er)
      have h2le : 2 ≤ 2 ^ m * ω :=
        (show 2 ≤ 1 * ω by omega).trans (Nat.mul_le_mul_right ω Nat.one_le_two_pow)
      rw [dirEdgeCard_erase_add hr]
      calc dirEdgeCard G (T.erase r) + 2 * ((T.erase r).filter fun w => G.Adj r w).card
          < 2 ^ m * ω * (T.card - 1) + 2 * (T.card - 1) := by
            have := Nat.mul_le_mul_left 2 hdeg_le; omega
        _ ≤ 2 ^ m * ω * (T.card - 1) + 2 ^ m * ω * (T.card - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ h2le) _
        _ = 2 ^ (m + 1) * ω * (T.card - 1) := by rw [pow_succ]; ring
        _ < 2 ^ (m + 1) * ω * T.card :=
            Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by positivity) (by omega))
    | lay T hconn _ layer hlay _ _ m _ ih =>
      intro _
      have hneT := connected_nonempty hconn
      obtain ⟨v₀, hv₀, hv₀min⟩ := Finset.exists_min_image T layer hneT
      have hωpos : 0 < ω := by
        have := hω {v₀} (isCliqueOn_of_card_le_one (by simp)); simp at this; omega
      let i₀ := layer v₀; let M := T.sup layer + 1
      have hhi : ∀ v ∈ T, layer v < M := fun v hv =>
        Nat.lt_succ_of_le (Finset.le_sup (f := layer) hv)
      have hw_le : ∀ i ∈ Finset.Ico i₀ M,
          dirEdgeCard G (windowSet T layer 2 i) ≤
            2 ^ m * ω * (windowSet T layer 2 i).card := fun i _ => by
        rcases (windowSet T layer 2 i).eq_empty_or_nonempty with he | hne
        · rw [he, dirEdgeCard_empty]; simp
        · exact le_of_lt (ih i hne)
      have hsum_lt := sum_window_card_lt_twice layer (M := M) ⟨v₀, hv₀, rfl⟩
      calc dirEdgeCard G T
          ≤ ∑ i ∈ Finset.Ico i₀ M, dirEdgeCard G (windowSet T layer 2 i) :=
            dirEdgeCard_le_sum_windows hlay hv₀min hhi
        _ ≤ ∑ i ∈ Finset.Ico i₀ M, 2 ^ m * ω * (windowSet T layer 2 i).card :=
            Finset.sum_le_sum hw_le
        _ = 2 ^ m * ω * ∑ i ∈ Finset.Ico i₀ M, (windowSet T layer 2 i).card :=
            (Finset.mul_sum ..).symm
        _ < 2 ^ m * ω * (2 * T.card) :=
            Nat.mul_lt_mul_of_pos_left hsum_lt (Nat.mul_pos (by positivity) hωpos)
        _ = 2 ^ (m + 1) * ω * T.card := by rw [pow_succ]; ring
  exact hind (paramLe_iff_ind.mp h) hS

theorem clique_card_le_two_of_triangleFree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (htf : IsTriangleFree G) {T : Finset V} (hcl : IsCliqueOn G T) : T.card ≤ 2 := by
  by_contra hgt
  obtain ⟨U, hUT, hU3⟩ := Finset.exists_subset_card_eq (show 3 ≤ T.card by omega)
  exact htf U ⟨fun a ha b hb hab => hcl a (hUT ha) b (hUT hb) hab, hU3⟩

/-- Triangle-free strict Lemma 3.17 tightening (`|E(G[S])| < 2^{k-1} |S|`, proved as
    `2 |E(G[S])| < 2^k |S|` for `k ≥ 1`, with explicit `k = 1` `DEL`/`LAY` base steps). -/
theorem dirEdgeCard_lt_of_tf_layStarLe {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (htf : IsTriangleFree G) {S : Finset V} {k : ℕ}
    (hS : S.Nonempty) (hk : 1 ≤ k) (h : ParamLe G 2 true false S k) :
    dirEdgeCard G S < 2 ^ k * S.card := by
  have hind : ∀ {T : Finset V} {m : ℕ}, ParamLeInd G 2 true false T m →
      (m = 0 → dirEdgeCard G T ≤ T.card) ∧
      (1 ≤ m → T.Nonempty → dirEdgeCard G T < 2 ^ m * T.card) := by
    intro T m hT
    induction hT with
    | empty _ => exact ⟨fun _ => by simp [dirEdgeCard_empty], fun _ hne => absurd hne (by simp)⟩
    | clique T hT hcl m _ =>
      have hc2 := clique_card_le_two_of_triangleFree htf hcl
      have hle : dirEdgeCard G T ≤ T.card :=
        dirEdgeCard_le_card_mul_pred.trans
          ((Nat.mul_le_mul_left T.card (show T.card - 1 ≤ 1 by omega)).trans (by simp))
      refine ⟨fun _ => hle, fun hm1 _ => ?_⟩
      have h2m : 2 ≤ 2 ^ m :=
        (show 2 = 2 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) hm1)
      calc dirEdgeCard G T ≤ T.card := hle
        _ < 2 * T.card := by have := hT.card_pos; omega
        _ ≤ 2 ^ m * T.card := Nat.mul_le_mul_right _ h2m
    | disconn T hT _ _ _ ih =>
      refine ⟨fun hm0 => ?_, fun hm1 _ => ?_⟩
      · rw [dirEdgeCard_eq_sum_compFinset, card_eq_sum_compFinset G T]
        exact Finset.sum_le_sum fun C _ => (ih C).1 hm0
      · rw [dirEdgeCard_eq_sum_compFinset, card_eq_sum_compFinset G T, Finset.mul_sum]
        exact Finset.sum_lt_sum_of_nonempty (compsFinset_nonempty hT) fun C _ =>
          (ih C).2 hm1 (compFinset_nonempty G T C)
    | del T hconn hncl r hr m hsub ih =>
      classical
      have h3 := card_ge_three_of_connected_not_clique hconn hncl
      have hcard_er : (T.erase r).card = T.card - 1 := Finset.card_erase_of_mem hr
      refine ⟨fun hm0 => by omega, fun _ _ => ?_⟩
      rw [dirEdgeCard_erase_add hr]
      cases m with
      | zero =>
        -- Explicit `k = 1` DEL base step: `r` meets `≤ 1` vertex of each `K_1`/`K_2` component.
        have hclC := paramLe_star_zero_iff.mp (paramLe_iff_ind.mpr hsub)
        let U := T.erase r
        have hnbr_sum : (U.filter fun w => G.Adj r w).card =
            ∑ C ∈ compsFinset G U,
              ((compFinset G U C).filter fun w => G.Adj r w).card := by
          simp_rw [Finset.card_filter]
          exact sum_eq_sum_compFinset G U (fun w => if G.Adj r w then 1 else 0)
        rw [show T.erase r = U from rfl, dirEdgeCard_eq_sum_compFinset, hnbr_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        have hcomp_le : ∀ C : (G.induce (U : Set V)).ConnectedComponent,
            dirEdgeCard G (compFinset G U C) +
              2 * ((compFinset G U C).filter fun w => G.Adj r w).card ≤
              2 * (compFinset G U C).card := by
          intro C
          have hc2 : (compFinset G U C).card ≤ 2 :=
            clique_card_le_two_of_triangleFree htf (hclC C)
          have hnb1 : ((compFinset G U C).filter fun w => G.Adj r w).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb => by
              obtain ⟨haC, hra⟩ := Finset.mem_filter.mp ha
              obtain ⟨hbC, hrb⟩ := Finset.mem_filter.mp hb
              by_contra hab
              have hab_adj := hclC C a haC b hbC hab
              refine htf {r, a, b} ⟨?_, ?_⟩
              · intro x hx y hy hxy
                simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
                rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
                  first | exact absurd rfl hxy | exact hra | exact hra.symm
                        | exact hrb | exact hrb.symm | exact hab_adj | exact hab_adj.symm
              · rw [Finset.card_insert_of_notMem (by simp [hra.ne, hrb.ne]),
                  Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
          have hde : dirEdgeCard G (compFinset G U C) ≤
              (compFinset G U C).card * ((compFinset G U C).card - 1) :=
            dirEdgeCard_le_card_mul_pred
          have hcp := (compFinset_nonempty G U C).card_pos
          have hcases : (compFinset G U C).card = 1 ∨ (compFinset G U C).card = 2 := by omega
          rcases hcases with h1 | h2
          · rw [h1] at hde ⊢; omega
          · rw [h2] at hde ⊢; omega
        calc ∑ C ∈ compsFinset G U, (dirEdgeCard G (compFinset G U C) +
                2 * ((compFinset G U C).filter fun w => G.Adj r w).card)
            ≤ ∑ C ∈ compsFinset G U, 2 * (compFinset G U C).card :=
              Finset.sum_le_sum fun C _ => hcomp_le C
          _ = 2 * U.card := by rw [← Finset.mul_sum, ← card_eq_sum_compFinset]
          _ = 2 * (T.card - 1) := by rw [hcard_er]
          _ < 2 ^ 1 * T.card := by norm_num; omega
      | succ m' =>
        have hlt := ih.2 (by omega) (Finset.card_pos.mp (by omega))
        rw [hcard_er] at hlt
        have hdeg_le : ((T.erase r).filter fun w => G.Adj r w).card ≤ T.card - 1 :=
          (Finset.card_filter_le _ _).trans (le_of_eq hcard_er)
        have h2le : 2 ≤ 2 ^ (m' + 1) :=
          (show 2 = 2 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
        calc dirEdgeCard G (T.erase r) + 2 * ((T.erase r).filter fun w => G.Adj r w).card
            < 2 ^ (m' + 1) * (T.card - 1) + 2 * (T.card - 1) := by
              have := Nat.mul_le_mul_left 2 hdeg_le; omega
          _ ≤ 2 ^ (m' + 1) * (T.card - 1) + 2 ^ (m' + 1) * (T.card - 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ h2le) _
          _ = 2 ^ (m' + 2) * (T.card - 1) := by rw [pow_succ]; ring
          _ < 2 ^ (m' + 2) * T.card := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    | lay T hconn _ layer hlay _ _ m _ ih =>
      refine ⟨fun hm0 => by omega, fun _ _ => ?_⟩
      have hneT := connected_nonempty hconn
      obtain ⟨v₀, hv₀, hv₀min⟩ := Finset.exists_min_image T layer hneT
      let i₀ := layer v₀; let M := T.sup layer + 1
      have hhi : ∀ v ∈ T, layer v < M := fun v hv =>
        Nat.lt_succ_of_le (Finset.le_sup (f := layer) hv)
      have hw_le : ∀ i ∈ Finset.Ico i₀ M,
          dirEdgeCard G (windowSet T layer 2 i) ≤
            2 ^ m * (windowSet T layer 2 i).card := fun i _ => by
        cases m with
        | zero => simpa using (ih i).1 rfl
        | succ _ =>
          rcases (windowSet T layer 2 i).eq_empty_or_nonempty with he | hne
          · rw [he, dirEdgeCard_empty]; simp
          · exact le_of_lt ((ih i).2 (by omega) hne)
      have hsum_lt := sum_window_card_lt_twice layer (M := M) ⟨v₀, hv₀, rfl⟩
      calc dirEdgeCard G T
          ≤ ∑ i ∈ Finset.Ico i₀ M, dirEdgeCard G (windowSet T layer 2 i) :=
            dirEdgeCard_le_sum_windows hlay hv₀min hhi
        _ ≤ ∑ i ∈ Finset.Ico i₀ M, 2 ^ m * (windowSet T layer 2 i).card :=
            Finset.sum_le_sum hw_le
        _ = 2 ^ m * ∑ i ∈ Finset.Ico i₀ M, (windowSet T layer 2 i).card :=
            (Finset.mul_sum ..).symm
        _ < 2 ^ m * (2 * T.card) := Nat.mul_lt_mul_of_pos_left hsum_lt (by positivity)
        _ = 2 ^ (m + 1) * T.card := by rw [pow_succ]; ring
  exact (hind (paramLe_iff_ind.mp h)).2 hk hS

end DensityBounds

/-! ### 3. Complete Bipartite Graphs `K_{a, b}`: Halving Layering & Exact `bfs*_2` -/

section CompleteBipartite

/-- Complete bipartite graph `K_{a, b}` directly on `Fin (a + b)`. -/
def completeBipartite (a b : ℕ) : SimpleGraph (Fin (a + b)) where
  Adj u v := (u.val < a ∧ a ≤ v.val) ∨ (a ≤ u.val ∧ v.val < a)
  symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

theorem completeBipartite_bipartite (a b : ℕ) : IsBipartite (completeBipartite a b) :=
  ⟨SimpleGraph.Coloring.mk (fun u => if u.val < a then 0 else 1) fun {u v} h heq => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceIte, show ¬ v.val < a by omega] at heq; exact absurd heq (by decide)
    · simp only [show ¬ u.val < a by omega, ↓reduceIte, h2] at heq; exact absurd heq (by decide)⟩

theorem completeBipartite_triangleFree (a b : ℕ) : IsTriangleFree (completeBipartite a b) := by
  intro T hT
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (show 2 < T.card by rw [hT.2]; omega)
  have h1 := hT.1 hu hv huv; have h2 := hT.1 hu hw huw; have h3 := hT.1 hv hw hvw
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases h3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem completeBipartite_card_left (a b : ℕ) :
    (Finset.univ.filter fun u : Fin (a + b) => u.val < a).card = a := by
  let e : Fin a ↪ Fin (a + b) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using h)⟩
  have heq : (Finset.univ.filter fun u : Fin (a + b) => u.val < a) = Finset.univ.map e := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
    exact ⟨fun h => ⟨⟨u.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

theorem completeBipartite_card_right (a b : ℕ) :
    (Finset.univ.filter fun u : Fin (a + b) => a ≤ u.val).card = b := by
  let fn : Fin b → Fin (a + b) := fun j => ⟨a + j.val, by omega⟩
  have hinj : Function.Injective fn := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [fn] at this; omega)
  let e : Fin b ↪ Fin (a + b) := ⟨fn, hinj⟩
  have heq : (Finset.univ.filter fun u : Fin (a + b) => a ≤ u.val) = Finset.univ.map e := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e, fn]
    exact ⟨fun h => ⟨⟨u.val - a, by omega⟩, Fin.ext (by change a + (u.val - a) = u.val; omega)⟩,
      fun ⟨j, hj⟩ => by have := congrArg Fin.val hj; change a + j.val = u.val at this; omega⟩
  rw [heq, Finset.card_map, Finset.card_fin]

theorem completeBipartite_edgeCard (a b : ℕ) : edgeCard (completeBipartite a b) = a * b := by
  classical
  have hL := completeBipartite_card_left a b
  have hR := completeBipartite_card_right a b
  have hdir : dirEdgeCard (completeBipartite a b) Finset.univ = 2 * (a * b) := by
    unfold dirEdgeCard
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (a + b) => u.val < a)]
    have hsL : ∀ u ∈ Finset.univ.filter (fun u : Fin (a + b) => u.val < a),
        (Finset.univ.filter fun w => (completeBipartite a b).Adj u w).card = b := fun u hu => by
      have hua := (Finset.mem_filter.mp hu).2
      have : (Finset.univ.filter fun w => (completeBipartite a b).Adj u w) =
          Finset.univ.filter fun w : Fin (a + b) => a ≤ w.val := by
        ext w; rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun ⟨_, h⟩ => ⟨Finset.mem_univ _, by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩,
          fun ⟨_, h⟩ => ⟨Finset.mem_univ _, Or.inl ⟨hua, h⟩⟩⟩
      rw [this, hR]
    have hnot : (Finset.univ.filter fun u : Fin (a + b) => ¬ u.val < a) =
        Finset.univ.filter fun u : Fin (a + b) => a ≤ u.val := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.not_lt
    have hsR : ∀ u ∈ Finset.univ.filter (fun u : Fin (a + b) => a ≤ u.val),
        (Finset.univ.filter fun w => (completeBipartite a b).Adj u w).card = a := fun u hu => by
      have hua := (Finset.mem_filter.mp hu).2
      have : (Finset.univ.filter fun w => (completeBipartite a b).Adj u w) =
          Finset.univ.filter fun w : Fin (a + b) => w.val < a := by
        ext w; rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun ⟨_, h⟩ => ⟨Finset.mem_univ _, by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> omega⟩,
          fun ⟨_, h⟩ => ⟨Finset.mem_univ _, Or.inr ⟨hua, h⟩⟩⟩
      rw [this, hL]
    rw [hnot, Finset.sum_congr rfl hsL, Finset.sum_congr rfl hsR, Finset.sum_const,
      Finset.sum_const, hL, hR, smul_eq_mul, smul_eq_mul]; ring
  have h2 := dirEdgeCard_univ_eq_twice_edgeCard (completeBipartite a b)
  omega

private theorem completeBipartite_conn_of_both_nonempty {a b : ℕ}
    {S : Finset (Fin (a + b))}
    (hL : (S.filter fun u => u.val < a).Nonempty)
    (hR : (S.filter fun u => a ≤ u.val).Nonempty) :
    ((completeBipartite a b).induce (S : Set _)).Connected := by
  obtain ⟨x₀, hx₀⟩ := hL; obtain ⟨y₀, hy₀⟩ := hR
  obtain ⟨hx₀S, hx₀a⟩ := Finset.mem_filter.mp hx₀
  obtain ⟨hy₀S, hy₀a⟩ := Finset.mem_filter.mp hy₀
  have : Nonempty (S : Set (Fin (a + b))) := ⟨⟨y₀, hy₀S⟩⟩
  have hto : ∀ u (hu : u ∈ S),
      ((completeBipartite a b).induce (S : Set _)).Reachable ⟨u, hu⟩ ⟨y₀, hy₀S⟩ := fun u hu => by
    by_cases hua : u.val < a
    · exact Adj.reachable (Or.inl ⟨hua, hy₀a⟩)
    · have h1 : ((completeBipartite a b).induce (S : Set _)).Adj ⟨u, hu⟩ ⟨x₀, hx₀S⟩ :=
        show (completeBipartite a b).Adj u x₀ from Or.inr ⟨by omega, hx₀a⟩
      have h2 : ((completeBipartite a b).induce (S : Set _)).Adj ⟨x₀, hx₀S⟩ ⟨y₀, hy₀S⟩ :=
        show (completeBipartite a b).Adj x₀ y₀ from Or.inl ⟨hx₀a, hy₀a⟩
      exact (Adj.reachable h1).trans (Adj.reachable h2)
  exact Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => (hto u hu).trans (hto v hv).symm

/-- Recursive halving `2`-layering on any induced subgraph `S` of `K_{a, b}`:
    `|L ∩ S| ≤ 2^m → lay_2(G[S]) ≤ m + 2` and `lay*_2(G[S]) ≤ m + 1`. -/
theorem completeBipartite_halving_paramLe {a b : ℕ} (st : Bool) :
    ∀ (m : ℕ) (S : Finset (Fin (a + b))),
      (S.filter fun u => u.val < a).card ≤ 2 ^ m →
      ParamLe (completeBipartite a b) 2 st false S (m + if st then 1 else 2) := by
  intro m
  induction m with
  | zero =>
    intro S hL
    simp only [pow_zero] at hL
    rcases (S.filter fun u => u.val < a).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · refine (ParamLe.of_edgeless fun u hu v hv ha => ?_).mono_k
        (by cases st <;> split_ifs <;> simp)
      rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Finset.notMem_empty u (he ▸ Finset.mem_filter.mpr ⟨hu, h1⟩)
      · exact Finset.notMem_empty v (he ▸ Finset.mem_filter.mpr ⟨hv, h2⟩)
    · have hsub_edg : ∀ u ∈ S.erase x, ∀ v ∈ S.erase x, ¬ (completeBipartite a b).Adj u v := by
        intro u hu v hv ha
        obtain ⟨hux, huS⟩ := Finset.mem_erase.mp hu
        obtain ⟨hvx, hvS⟩ := Finset.mem_erase.mp hv
        rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hux (Finset.card_le_one.mp hL u (Finset.mem_filter.mpr ⟨huS, h1⟩) x hx)
        · exact hvx (Finset.card_le_one.mp hL v (Finset.mem_filter.mpr ⟨hvS, h2⟩) x hx)
      exact (ParamLe.del_any (G := completeBipartite a b) (ℓ := 2) (st := st) (bfs := false)
        S x (if st then 0 else 1)
        ((ParamLe.of_edgeless hsub_edg).mono_k (by cases st <;> split_ifs <;> simp))).mono_k
        (by cases st <;> simp)
  | succ m ih =>
    intro S hL
    let LS := S.filter fun u => u.val < a
    let RS := S.filter fun u => a ≤ u.val
    by_cases hsmall : LS.card ≤ 2 ^ m
    · exact (ih S hsmall).mono_k (by cases st <;> simp)
    · rcases RS.eq_empty_or_nonempty with hRe | hRne
      · refine (ParamLe.of_edgeless fun u hu v hv ha => ?_).mono_k
          (by cases st <;> split_ifs <;> omega)
        rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.notMem_empty v (hRe ▸ Finset.mem_filter.mpr ⟨hv, h2⟩)
        · exact Finset.notMem_empty u (hRe ▸ Finset.mem_filter.mpr ⟨hu, h1⟩)
      · have hgt : 2 ^ m < LS.card := Nat.lt_of_not_ge hsmall
        obtain ⟨A, hAL, hAcard⟩ := Finset.exists_subset_card_eq (le_of_lt hgt)
        let B := LS \ A
        have hL' : LS.card ≤ 2 ^ (m + 1) := hL
        have hBcard : B.card ≤ 2 ^ m := by
          rw [Finset.card_sdiff_of_subset hAL, hAcard]
          rw [pow_succ] at hL'; omega
        obtain ⟨xA, hxA⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hAcard]; positivity)
        obtain ⟨xB, hxB⟩ := Finset.card_pos.mp (show 0 < B.card by
          rw [Finset.card_sdiff_of_subset hAL, hAcard]; omega)
        have hxAL : xA ∈ LS := hAL hxA
        have hxBL : xB ∈ LS := (Finset.mem_sdiff.mp hxB).1
        have hconn := completeBipartite_conn_of_both_nonempty ⟨xA, hxAL⟩ hRne
        have hncl : ¬ IsCliqueOn (completeBipartite a b) S := fun hcl => by
          have hxAB : xA ≠ xB := fun e => (Finset.mem_sdiff.mp hxB).2 (e ▸ hxA)
          have ha := hcl xA (Finset.mem_filter.mp hxAL).1 xB (Finset.mem_filter.mp hxBL).1 hxAB
          have h1 := (Finset.mem_filter.mp hxAL).2
          have h2 := (Finset.mem_filter.mp hxBL).2
          rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        let layer : Fin (a + b) → ℕ := fun u => if u ∈ A then 0 else if u ∈ B then 2 else 1
        have hlay : IsLayeringOn (completeBipartite a b) S layer := by
          intro u _ v _ ha
          rcases ha with ⟨_, hvR⟩ | ⟨huR, _⟩
          · have hvA : v ∉ A := fun h => by have := (Finset.mem_filter.mp (hAL h)).2; omega
            have hvB : v ∉ B := fun h => by
              have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; omega
            dsimp only [layer]; simp only [hvA, hvB, ↓reduceIte]; split_ifs <;> omega
          · have huA : u ∉ A := fun h => by have := (Finset.mem_filter.mp (hAL h)).2; omega
            have huB : u ∉ B := fun h => by
              have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; omega
            dsimp only [layer]; simp only [huA, huB, ↓reduceIte]; split_ifs <;> omega
        have hprop : ∀ i : ℕ, (windowSet S layer 2 i).card < S.card := fun i => by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨windowSet_subset S layer 2 i, fun heq => ?_⟩)
          by_cases hi : i = 0
          · subst hi
            have hlv := (mem_windowSet_iff.mp (heq ▸ (Finset.mem_filter.mp hxBL).1)).2
            have hxBnA : xB ∉ A := (Finset.mem_sdiff.mp hxB).2
            simp [layer, hxBnA, hxB] at hlv
          · have hlv := (mem_windowSet_iff.mp (heq ▸ (Finset.mem_filter.mp hxAL).1)).2
            simp [layer, hxA] at hlv; omega
        rw [show m + 1 + (if st then 1 else 2) = (m + if st then 1 else 2) + 1 by omega]
        refine ParamLe.lay hconn hncl layer hlay hprop (by simp) fun i => ih _ ?_
        by_cases hi : i = 0
        · subst hi
          have hsub : (windowSet S layer 2 0).filter (fun u => u.val < a) ⊆ A := fun u hu => by
            obtain ⟨huW, hua⟩ := Finset.mem_filter.mp hu
            obtain ⟨huS, _, hhi⟩ := mem_windowSet_iff.mp huW
            by_contra hnA
            have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨huS, hua⟩, hnA⟩
            simp [layer, hnA, huB] at hhi
          exact (Finset.card_le_card hsub).trans (le_of_eq hAcard)
        · have hsub : (windowSet S layer 2 i).filter (fun u => u.val < a) ⊆ B := fun u hu => by
            obtain ⟨huW, hua⟩ := Finset.mem_filter.mp hu
            obtain ⟨huS, hlo', _⟩ := mem_windowSet_iff.mp huW
            have hnA : u ∉ A := fun hA => by simp [layer, hA] at hlo'; omega
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨huS, hua⟩, hnA⟩
          exact (Finset.card_le_card hsub).trans hBcard

theorem completeBipartite_lay_exact {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    layLe (completeBipartite (2 ^ (k - 2)) N) 2 k ∧
    (2 ^ (k - 2) ≤ N → layEq (completeBipartite (2 ^ (k - 2)) N) 2 k) := by
  have hup : layLe (completeBipartite (2 ^ (k - 2)) N) 2 k := by
    have h := completeBipartite_halving_paramLe (a := 2 ^ (k - 2)) (b := N) false (k - 2)
      Finset.univ (by rw [completeBipartite_card_left])
    simpa [layLe, show k - 2 + 2 = k by omega] using h
  refine ⟨hup, fun hge => ⟨hup, Or.inr fun hlo => ?_⟩⟩
  have hec := completeBipartite_edgeCard (2 ^ (k - 2)) N
  have h2e := dirEdgeCard_univ_eq_twice_edgeCard (completeBipartite (2 ^ (k - 2)) N)
  by_cases hk2 : k = 2
  · subst hk2
    have hz := (dirEdgeCard_lt_of_layLe hlo).1 le_rfl
    simp only [Nat.sub_self, pow_zero, one_mul] at hec h2e
    omega
  · have hlt := (dirEdgeCard_lt_of_layLe hlo).2 (by omega)
      ⟨⟨0, by have hp : 0 < 2 ^ (k - 2) := Nat.two_pow_pos _; omega⟩, Finset.mem_univ _⟩
    rw [h2e, hec, Finset.card_fin] at hlt
    have hpow : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
      conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, pow_succ, mul_comm]
    have hpow' : 2 ^ (k - 1 - 1) = 2 * 2 ^ (k - 3) := by
      rw [show k - 1 - 1 = k - 2 by omega, hpow]
    rw [hpow, hpow'] at hlt
    have hpos : 0 < 2 ^ (k - 3) := by positivity
    nlinarith

theorem completeBipartite_layStar_exact {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ^ m ≤ N) :
    layStarEq (completeBipartite (2 ^ m) N) 2 (m + 1) := by
  have hup : layStarLe (completeBipartite (2 ^ m) N) 2 (m + 1) := by
    have h := completeBipartite_halving_paramLe (a := 2 ^ m) (b := N) true m
      Finset.univ (by rw [completeBipartite_card_left])
    simpa [layStarLe] using h
  refine ⟨hup, Or.inr fun hlo => ?_⟩
  rw [Nat.add_sub_cancel] at hlo
  have hlt := dirEdgeCard_lt_of_tf_layStarLe (completeBipartite_triangleFree (2 ^ m) N)
    ⟨⟨0, by have hp : 0 < 2 ^ m := Nat.two_pow_pos _; omega⟩, Finset.mem_univ _⟩ hm hlo
  rw [dirEdgeCard_univ_eq_twice_edgeCard, completeBipartite_edgeCard, Finset.card_fin] at hlt
  have hpos : 0 < 2 ^ m := by positivity
  nlinarith

/-- Closed form for `bfs*_2` on any induced subgraph `K_{p, q}` of `K_{a, b}`. -/
def kbBfsStar (p q : ℕ) : ℕ :=
  if p = 0 ∨ q = 0 ∨ (p = 1 ∧ q = 1) then 0 else min p q

theorem completeBipartite_bfsStar_on {a b : ℕ} :
    ∀ (n : ℕ) (S : Finset (Fin (a + b))), S.card = n →
      let p := (S.filter fun u => u.val < a).card
      let q := (S.filter fun u => a ≤ u.val).card
      ParamLe (completeBipartite a b) 2 true true S (kbBfsStar p q) ∧
      (kbBfsStar p q = 0 ∨ ¬ ParamLe (completeBipartite a b) 2 true true S (kbBfsStar p q - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hSn
    let LS := S.filter fun u => u.val < a
    let RS := S.filter fun u => a ≤ u.val
    have hsum : LS.card + RS.card = S.card := by
      have hnot : RS = S.filter fun u => ¬ u.val < a := by
        ext u; simp only [RS, Finset.mem_filter, Nat.not_lt]
      rw [hnot]; exact Finset.card_filter_add_card_filter_not _
    by_cases hbase : LS.card = 0 ∨ RS.card = 0 ∨ (LS.card = 1 ∧ RS.card = 1)
    · have hz : kbBfsStar LS.card RS.card = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hbase h
      change ParamLe _ _ _ _ _ (kbBfsStar LS.card RS.card) ∧ _
      rw [hz]; refine ⟨?_, Or.inl rfl⟩
      rcases hbase with hL0 | hR0 | ⟨hL1, hR1⟩
      · have hLe : LS = ∅ := Finset.card_eq_zero.mp hL0
        exact (ParamLe.of_edgeless fun u hu v hv ha => by
          rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Finset.notMem_empty u (hLe ▸ Finset.mem_filter.mpr ⟨hu, h1⟩)
          · exact Finset.notMem_empty v (hLe ▸ Finset.mem_filter.mpr ⟨hv, h2⟩)).mono_k (by simp)
      · have hRe : RS = ∅ := Finset.card_eq_zero.mp hR0
        exact (ParamLe.of_edgeless fun u hu v hv ha => by
          rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Finset.notMem_empty v (hRe ▸ Finset.mem_filter.mpr ⟨hv, h2⟩)
          · exact Finset.notMem_empty u (hRe ▸ Finset.mem_filter.mpr ⟨hu, h1⟩)).mono_k (by simp)
      · exact paramLe_star_zero_of_card_le_two (by omega)
    · have hLp : 1 ≤ LS.card := by omega
      have hRp : 1 ≤ RS.card := by omega
      have hge3 : 3 ≤ S.card := by omega
      have hval : kbBfsStar LS.card RS.card = min LS.card RS.card :=
        ite_eq_right_iff.mpr fun h => absurd h hbase
      have hconn := completeBipartite_conn_of_both_nonempty
        (Finset.card_pos.mp hLp) (Finset.card_pos.mp hRp)
      have hncl : ¬ IsCliqueOn (completeBipartite a b) S := fun hcl => by
        by_cases hL2 : 2 ≤ LS.card
        · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < LS.card)
          have ha := hcl u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
          have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
          rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < RS.card)
          have ha := hcl u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
          have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
          rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have herase_L : ∀ r ∈ LS,
          ((S.erase r).filter fun u => u.val < a).card = LS.card - 1 ∧
          ((S.erase r).filter fun u => a ≤ u.val).card = RS.card := fun r hr => by
        have h1 : ((S.erase r).filter fun u => u.val < a) = LS.erase r := by
          ext u; simp only [LS, Finset.mem_filter, Finset.mem_erase, and_assoc]
        have h2 : ((S.erase r).filter fun u => a ≤ u.val) = RS := by
          ext u; simp only [RS, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, huS⟩, hua⟩ => ⟨huS, hua⟩,
            fun ⟨huS, hua⟩ => ⟨⟨fun e => by have := (Finset.mem_filter.mp hr).2; subst e; omega, huS⟩, hua⟩⟩
        rw [h1, h2, Finset.card_erase_of_mem hr]; exact ⟨rfl, rfl⟩
      have herase_R : ∀ r ∈ RS,
          ((S.erase r).filter fun u => u.val < a).card = LS.card ∧
          ((S.erase r).filter fun u => a ≤ u.val).card = RS.card - 1 := fun r hr => by
        have h1 : ((S.erase r).filter fun u => u.val < a) = LS := by
          ext u; simp only [LS, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, huS⟩, hua⟩ => ⟨huS, hua⟩,
            fun ⟨huS, hua⟩ => ⟨⟨fun e => by have := (Finset.mem_filter.mp hr).2; subst e; omega, huS⟩, hua⟩⟩
        have h2 : ((S.erase r).filter fun u => a ≤ u.val) = RS.erase r := by
          ext u; simp only [RS, Finset.mem_filter, Finset.mem_erase, and_assoc]
        rw [h1, h2, Finset.card_erase_of_mem hr]; exact ⟨rfl, rfl⟩
      change ParamLe _ _ _ _ _ (kbBfsStar LS.card RS.card) ∧ _
      rw [hval]
      have hup : ParamLe (completeBipartite a b) 2 true true S (min LS.card RS.card) := by
        rw [show min LS.card RS.card = (min LS.card RS.card - 1) + 1 by omega]
        by_cases hle : LS.card ≤ RS.card
        · obtain ⟨r, hr⟩ := Finset.card_pos.mp hLp
          have hrS := (Finset.mem_filter.mp hr).1
          have hsub := (ih (S.erase r).card (by rw [Finset.card_erase_of_mem hrS]; omega)
            (S.erase r) rfl).1
          have ⟨hcL, hcR⟩ := herase_L r hr
          refine ParamLe.del hconn hncl r hrS (hsub.mono_k ?_)
          rw [hcL, hcR]; unfold kbBfsStar; split_ifs <;> omega
        · obtain ⟨r, hr⟩ := Finset.card_pos.mp hRp
          have hrS := (Finset.mem_filter.mp hr).1
          have hsub := (ih (S.erase r).card (by rw [Finset.card_erase_of_mem hrS]; omega)
            (S.erase r) rfl).1
          have ⟨hcL, hcR⟩ := herase_R r hr
          refine ParamLe.del hconn hncl r hrS (hsub.mono_k ?_)
          rw [hcL, hcR]; unfold kbBfsStar; split_ifs <;> omega
      refine ⟨hup, Or.inr fun hlo => ?_⟩
      by_cases hm1 : min LS.card RS.card = 1
      · rw [hm1, Nat.sub_self] at hlo
        exact ParamLe.not_zero_of_connected_not_clique hconn hncl hlo
      · have hL2 : 2 ≤ LS.card := by omega
        have hR2 : 2 ≤ RS.card := by omega
        have hno_del : ∀ r ∈ S,
            ¬ ParamLe (completeBipartite a b) 2 true true (S.erase r)
                (min LS.card RS.card - 2) := fun r hrS hsub => by
          have ih_r := (ih (S.erase r).card (by rw [Finset.card_erase_of_mem hrS]; omega)
            (S.erase r) rfl).2
          by_cases hra : r.val < a
          · have ⟨hcL, hcR⟩ := herase_L r (Finset.mem_filter.mpr ⟨hrS, hra⟩)
            rw [hcL, hcR] at ih_r
            rcases ih_r with h0 | hnot
            · unfold kbBfsStar at h0; split_ifs at h0 <;> omega
            · exact hnot (hsub.mono_k (by unfold kbBfsStar; split_ifs <;> omega))
          · have ⟨hcL, hcR⟩ := herase_R r (Finset.mem_filter.mpr ⟨hrS, by omega⟩)
            rw [hcL, hcR] at ih_r
            rcases ih_r with h0 | hnot
            · unfold kbBfsStar at h0; split_ifs at h0 <;> omega
            · exact hnot (hsub.mono_k (by unfold kbBfsStar; split_ifs <;> omega))
        have hinv := (paramVal_conn_not_clique_le_succ_iff (ℓ := 2) (st := true) (bfs := true)
            hconn hncl (min LS.card RS.card - 2)).mp
          (by have := paramLe_iff_paramVal_le.mp hlo; omega)
        rcases hinv with ⟨r, hrS, hsub⟩ | ⟨layer, _, _, hbfs, hw⟩
        · exact hno_del r hrS (paramLe_iff_paramVal_le.mpr hsub)
        · obtain ⟨r, hrS, hreq⟩ := hbfs rfl
          have hweq : windowSet S layer 2 1 = S.erase r := by
            ext x; simp only [mem_windowSet_iff, Finset.mem_erase]
            constructor
            · rintro ⟨hxS, hlo', _⟩
              refine ⟨fun hxr => ?_, hxS⟩
              subst hxr; rw [hreq x hxS, bfsLayerOn_self hxS] at hlo'; omega
            · rintro ⟨hxr, hxS⟩
              refine ⟨hxS, ?_⟩
              rw [hreq x hxS]
              have hpos := bfsLayerOn_pos hconn hrS hxS hxr
              have hd2 : bfsLayerOn (completeBipartite a b) S r x ≤ 2 := by
                rw [bfsLayerOn_of_mem hrS hxS]
                by_cases hadj : (completeBipartite a b).Adj r x
                · exact (SimpleGraph.dist_le (Walk.cons
                    (show ((completeBipartite a b).induce (S : Set _)).Adj ⟨r, hrS⟩ ⟨x, hxS⟩
                      from hadj) .nil)).trans (by simp)
                · by_cases hra : r.val < a
                  · obtain ⟨y, hy⟩ := Finset.card_pos.mp hRp
                    obtain ⟨hyS, hya⟩ := Finset.mem_filter.mp hy
                    have hxa : x.val < a := by
                      by_contra h; exact hadj (Or.inl ⟨hra, by omega⟩)
                    have h1 : ((completeBipartite a b).induce (S : Set _)).Adj
                        ⟨r, hrS⟩ ⟨y, hyS⟩ := Or.inl ⟨hra, hya⟩
                    have h2 : ((completeBipartite a b).induce (S : Set _)).Adj
                        ⟨y, hyS⟩ ⟨x, hxS⟩ := Or.inr ⟨hya, hxa⟩
                    exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
                  · obtain ⟨y, hy⟩ := Finset.card_pos.mp hLp
                    obtain ⟨hyS, hya⟩ := Finset.mem_filter.mp hy
                    have hxa : a ≤ x.val := by
                      by_contra h; exact hadj (Or.inr ⟨by omega, by omega⟩)
                    have h1 : ((completeBipartite a b).induce (S : Set _)).Adj
                        ⟨r, hrS⟩ ⟨y, hyS⟩ :=
                      show (completeBipartite a b).Adj r y from Or.inr ⟨by omega, hya⟩
                    have h2 : ((completeBipartite a b).induce (S : Set _)).Adj
                        ⟨y, hyS⟩ ⟨x, hxS⟩ :=
                      show (completeBipartite a b).Adj y x from Or.inl ⟨hya, hxa⟩
                    exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
              omega
          have hw1 := paramLe_iff_paramVal_le.mpr (hw 1)
          rw [hweq] at hw1
          exact hno_del r hrS hw1

/-- Exact `bfs*_2` value on the complete bipartite graph `K_{a, b}` (`a, b ≥ 1`). -/
theorem completeBipartite_bfsStarEq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    bfsStarEq (completeBipartite a b) 2 (if max a b ≤ 1 then 0 else min a b) := by
  have h := completeBipartite_bfsStar_on (a := a) (b := b) (a + b) Finset.univ (by simp)
  dsimp only at h
  rw [completeBipartite_card_left, completeBipartite_card_right] at h
  have hkb : kbBfsStar a b = if max a b ≤ 1 then 0 else min a b := by
    unfold kbBfsStar; split_ifs <;> omega
  rwa [hkb] at h

theorem lay2Density_lub_and_sSup {k : ℕ} (hk : 2 ≤ k) :
    IsLUB (lay2DensitySet k) ((2 ^ (k - 2) : ℕ) : ℝ) ∧
    sSup (lay2DensitySet k) = ((2 ^ (k - 2) : ℕ) : ℝ) ∧
    IsLUB (lay2ExactDensitySet k) ((2 ^ (k - 2) : ℕ) : ℝ) ∧
    sSup (lay2ExactDensitySet k) = ((2 ^ (k - 2) : ℕ) : ℝ) := by
  set a : ℕ := 2 ^ (k - 2)
  have ha_pos : 0 < a := by positivity
  have ha_rpos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hub_all : ((a : ℕ) : ℝ) ∈ upperBounds (lay2DensitySet k) := by
    rintro q ⟨n, hn, G, hlay, rfl⟩
    have hlt := (dirEdgeCard_lt_of_layLe hlay).2 hk ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [dirEdgeCard_univ_eq_twice_edgeCard, Finset.card_fin] at hlt
    have hpow : 2 ^ (k - 1) = 2 * a := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_comm]
    have hne : edgeCard G < a * n := by rw [hpow, mul_assoc] at hlt; omega
    have hcast : (edgeCard G : ℝ) ≤ (a : ℝ) * (n : ℝ) := by
      exact_mod_cast le_of_lt hne
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hcast
  have hsub : lay2ExactDensitySet k ⊆ lay2DensitySet k := by
    rintro q ⟨n, hn, G, heq, rfl⟩; exact ⟨n, hn, G, heq.1, rfl⟩
  have hne_ex : (lay2ExactDensitySet k).Nonempty := by
    refine ⟨(edgeCard (completeBipartite a a) : ℝ) / ((a + a : ℕ) : ℝ),
      a + a, by omega, completeBipartite a a, ?_, rfl⟩
    exact (completeBipartite_lay_exact hk ha_pos).2 le_rfl
  have hleast_ex : ∀ u ∈ upperBounds (lay2ExactDensitySet k), (a : ℝ) ≤ u := by
    intro u hu
    by_contra hlt
    push Not at hlt
    have hdiff : (0 : ℝ) < (a : ℝ) - u := sub_pos.mpr hlt
    obtain ⟨M, hM⟩ := exists_nat_gt ((a : ℝ) / ((a : ℝ) - u))
    have hMpos : 0 < (M : ℝ) := lt_trans (div_pos ha_rpos hdiff) hM
    have hM1 : 1 ≤ M := Nat.succ_le_of_lt (Nat.cast_pos.mp hMpos)
    let N := a * M
    have hNge : a ≤ N := Nat.le_mul_of_pos_right a hM1
    have hmem : (edgeCard (completeBipartite a N) : ℝ) / ((a + N : ℕ) : ℝ) ∈
        lay2ExactDensitySet k :=
      ⟨a + N, by omega, completeBipartite a N,
        (completeBipartite_lay_exact hk (le_trans ha_pos hNge)).2 hNge, rfl⟩
    have hqu := hu hmem
    have hden : (0 : ℝ) < ((a + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := (div_le_iff₀ hden).mp hqu
    rw [completeBipartite_edgeCard] at hmul
    have he1 : ((a * N : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) * (M : ℝ)) := by simp [N]
    have he2 : ((a + N : ℕ) : ℝ) = (a : ℝ) * ((M : ℝ) + 1) := by simp [N]; ring
    rw [he1, he2] at hmul
    have hmul' : (a : ℝ) * (M : ℝ) ≤ u * ((M : ℝ) + 1) := by nlinarith
    have hM' : (a : ℝ) < (M : ℝ) * ((a : ℝ) - u) := (div_lt_iff₀ hdiff).mp hM
    nlinarith
  have hlub_ex : IsLUB (lay2ExactDensitySet k) (a : ℝ) :=
    ⟨fun q hq => hub_all (hsub hq), hleast_ex⟩
  have hlub_all : IsLUB (lay2DensitySet k) (a : ℝ) :=
    ⟨hub_all, fun u hu => hleast_ex u fun q hq => hu (hsub hq)⟩
  exact ⟨hlub_all, hlub_all.csSup_eq (hne_ex.mono hsub), hlub_ex, hlub_ex.csSup_eq hne_ex⟩

/-- Complete proof of `MainTheorem4Spec.{u}` declared in `IteratedLayeringStatement.lean`. -/
theorem mainTheorem4Spec_proved.{u} : MainTheorem4Spec.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ G hlay
    have hz := (dirEdgeCard_lt_of_layLe hlay).1 le_rfl
    have h2 := dirEdgeCard_univ_eq_twice_edgeCard G; omega
  · intro V _ _ G k hne hk hlay
    have hlt := (dirEdgeCard_lt_of_layLe hlay).2 hk Finset.univ_nonempty
    rw [dirEdgeCard_univ_eq_twice_edgeCard, Finset.card_univ] at hlt
    have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_comm]
    rw [hpow, mul_assoc] at hlt; omega
  · intro k hk N hN
    have ⟨hl, heq⟩ := completeBipartite_lay_exact hk hN
    exact ⟨completeBipartite (2 ^ (k - 2)) N, completeBipartite_bipartite _ _,
      completeBipartite_edgeCard _ _, hl, heq⟩
  · intro k hk; exact lay2Density_lub_and_sSup hk
  · intro V _ _ G ω k hne hω hlay
    have hlt := dirEdgeCard_lt_of_layStarLe_omega hω Finset.univ_nonempty hlay
    rwa [dirEdgeCard_univ_eq_twice_edgeCard, Finset.card_univ] at hlt
  · intro V _ _ G k hne htf hk hlay
    have hlt := dirEdgeCard_lt_of_tf_layStarLe htf Finset.univ_nonempty hk hlay
    rw [dirEdgeCard_univ_eq_twice_edgeCard, Finset.card_univ] at hlt
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow, mul_assoc] at hlt; omega
  · intro m hm N hN
    exact ⟨completeBipartite (2 ^ m) N, completeBipartite_bipartite _ _,
      completeBipartite_edgeCard _ _, completeBipartite_layStar_exact hm hN⟩
  · intro a ha b hb
    exact ⟨completeBipartite a b, completeBipartite_bipartite a b,
      completeBipartite_edgeCard a b, completeBipartite_bfsStarEq ha hb⟩

end CompleteBipartite

/-! ### 4. Exact `n`-Vertex Maximum of `bfs*_1` & Unbounded Single-Vertex Non-Heredity -/

section ExtremalAndNonHeredity

/-- Transport a graph across an equivalence `V ≃ Fin n`. -/
private def finTransport {V : Type*} (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) :
    SimpleGraph (Fin n) :=
  SimpleGraph.comap e.symm G

private def finTransportIso {V : Type*} (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) :
    G ≃g finTransport G e where
  toEquiv := e
  map_rel_iff' := by intro a b; simp [finTransport]

private theorem paramLe_erase_iff_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {ℓ : ℕ} {st bfs : Bool} (v : V) (k : ℕ) :
    ParamLe G ℓ st bfs (Finset.univ.erase v) k ↔
    ParamLe H ℓ st bfs (Finset.univ.erase (e v)) k := by
  have hmap : (Finset.univ.erase v).map ⟨e.toEmbedding, e.injective⟩ =
      Finset.univ.erase (e v) := by
    ext w; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hxv, rfl⟩; exact fun h => hxv (e.injective h)
    · intro hne; exact ⟨e.symm w, fun h => hne (by simpa using congrArg e h), by simp⟩
  rw [← hmap]
  exact paramLe_iff_of_emb e.toEmbedding (Finset.univ.erase v) k

/-- Universal `n`-vertex upper bound (`Table 2`, row `n-vertex graphs`):
    `bfs*_1(G[S]) ≤ (|S| - 1) / 2` for every finite vertex set `S`. -/
theorem bfsStar_one_le_half_pred_on {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → ParamLe G 1 true true S ((n - 1) / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hSn
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact .empty _
    · by_cases hcl : IsCliqueOn G S
      · exact .clique hSne hcl (by simp)
      · by_cases hconn : (G.induce (S : Set V)).Connected
        · have h3 := card_ge_three_of_connected_not_clique hconn hcl
          have hex : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v := by
            unfold IsCliqueOn at hcl; push Not at hcl; exact hcl
          obtain ⟨u, hu, v, hv, huv, hna⟩ := hex
          obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
          cases p with
          | nil => exact absurd rfl huv
          | @cons _ w _ huw _ =>
            have hdu : bfsLayerOn G S u u = 0 := bfsLayerOn_self hu
            have hne_uw : u ≠ w.1 := fun e => huw.ne (Subtype.ext e)
            have hdw : bfsLayerOn G S u w.1 = 1 := by
              have hp := bfsLayerOn_pos hconn hu w.2 hne_uw.symm
              have hl : bfsLayerOn G S u w.1 ≤ 1 := by
                rw [bfsLayerOn_of_mem hu w.2]
                exact SimpleGraph.dist_le (Walk.cons huw .nil)
              omega
            have hdv : 2 ≤ bfsLayerOn G S u v := by
              have hp := bfsLayerOn_pos hconn hu hv huv.symm
              by_contra hlt
              have h1 : bfsLayerOn G S u v = 1 := by omega
              obtain ⟨q, hq, hqv, hdq⟩ := bfsLayerOn_pred hconn hu hv h1
              have hqu : q = u := by
                by_contra hne; have := bfsLayerOn_pos hconn hu hq hne; omega
              exact hna (hqu ▸ hqv)
            have hne_wv : w.1 ≠ v := fun e => by rw [e] at hdw; omega
            have hwin_le : ∀ i : ℕ, (windowSet S (bfsLayerOn G S u) 1 i).card ≤ S.card - 2 := by
              intro i
              have drop2 : ∀ {x y : V}, x ∈ S → y ∈ S → x ≠ y →
                  x ∉ windowSet S (bfsLayerOn G S u) 1 i →
                  y ∉ windowSet S (bfsLayerOn G S u) 1 i →
                  (windowSet S (bfsLayerOn G S u) 1 i).card ≤ S.card - 2 :=
                fun {x y} hx hy hxy hnx hny => by
                  have hsub : windowSet S (bfsLayerOn G S u) 1 i ⊆ (S.erase x).erase y :=
                    fun z hz => Finset.mem_erase.mpr
                      ⟨fun e => hny (e ▸ hz), Finset.mem_erase.mpr
                        ⟨fun e => hnx (e ▸ hz), windowSet_subset _ _ _ _ hz⟩⟩
                  calc (windowSet S (bfsLayerOn G S u) 1 i).card
                      ≤ ((S.erase x).erase y).card := Finset.card_le_card hsub
                    _ = S.card - 2 := by
                        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
                          Finset.card_erase_of_mem hx]; omega
              match i with
              | 0 =>
                exact drop2 w.2 hv hne_wv
                  (fun h => by have := (mem_windowSet_iff.mp h).2; omega)
                  (fun h => by have := (mem_windowSet_iff.mp h).2; omega)
              | 1 =>
                exact drop2 hu hv huv
                  (fun h => by have := (mem_windowSet_iff.mp h).2; omega)
                  (fun h => by have := (mem_windowSet_iff.mp h).2; omega)
              | i + 2 =>
                exact drop2 hu w.2 hne_uw
                  (fun h => by have := (mem_windowSet_iff.mp h).2; omega)
                  (fun h => by have := (mem_windowSet_iff.mp h).2; omega)
            rw [show (n - 1) / 2 = ((n - 2) - 1) / 2 + 1 by omega]
            refine ParamLe.lay hconn hcl (bfsLayerOn G S u) (isLayeringOn_bfsLayerOn G S u)
              (fun i => lt_of_le_of_lt (hwin_le i) (by omega))
              (fun _ => ⟨u, hu, fun _ _ => rfl⟩) fun i => ?_
            have hlt : (windowSet S (bfsLayerOn G S u) 1 i).card < n := by
              have := hwin_le i; omega
            exact (ih _ hlt _ rfl).mono_k (by have := hwin_le i; omega)
        · refine ParamLe.disconn hSne hconn fun C => ?_
          have hlt := compFinset_card_lt_of_not_connected hconn C
          exact (ih _ (by omega) _ rfl).mono_k (by omega)

/-- Companion Prop. 6(a): `K_{2^{(m)}, 1} + v` (`v = none` adj to one `K_{m+1}`). -/
def splitCocktailPlusV (m : ℕ) : SimpleGraph (Option (SplitCocktailVert m 1)) where
  Adj u v := match u with
    | none => match v with
      | none => False
      | some (.inl (_, t)) => t = 0
      | some (.inr _) => True
    | some x => match v with
      | none => match x with
        | .inl (_, t) => t = 0
        | .inr _ => True
      | some y => (splitCocktail m 1).Adj x y
  symm := ⟨fun u v h => by
    rcases u with _ | ⟨_, _⟩ | _ <;> rcases v with _ | ⟨_, _⟩ | _ <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨fun u h => by
    rcases u with _ | x
    · exact h
    · exact (splitCocktail m 1).loopless.irrefl x h⟩

theorem splitCocktailPlusV_witness {m : ℕ} (hm : 1 ≤ m) :
    bfsStarEq (splitCocktailPlusV m) 1 1 ∧
    ParamLe (splitCocktailPlusV m) 1 true true (Finset.univ.erase none) m ∧
    ¬ ParamLe (splitCocktailPlusV m) 1 true true (Finset.univ.erase none) (m - 1) := by
  let G := splitCocktailPlusV m
  let U : Finset (Option (SplitCocktailVert m 1)) := Finset.univ
  have : Nonempty (U : Set (Option (SplitCocktailVert m 1))) := ⟨⟨none, Finset.mem_univ _⟩⟩
  let r₀ : Option (SplitCocktailVert m 1) := some (.inr 0)
  have hconn : (G.induce (U : Set _)).Connected := by
    have hto : ∀ x : Option (SplitCocktailVert m 1),
        (G.induce (U : Set _)).Reachable ⟨x, Finset.mem_univ _⟩ ⟨r₀, Finset.mem_univ _⟩ := by
      intro x
      rcases x with _ | ⟨j, t⟩ | y
      · exact Adj.reachable (show G.Adj none r₀ from trivial)
      · exact Adj.reachable (show G.Adj (some (.inl (j, t))) r₀ from
          ⟨by simp, by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h⟩)
      · fin_cases y; exact Reachable.refl _
    exact Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => (hto u).trans (hto v).symm
  have hncl : ¬ IsCliqueOn G U := fun h => by
    have ha : (1 : Fin 2) = 0 := h none (Finset.mem_univ _) (some (.inl (⟨0, hm⟩, 1)))
      (Finset.mem_univ _) (by simp)
    exact absurd ha (by decide)
  have hdist : ∀ x : Option (SplitCocktailVert m 1),
      bfsLayerOn G U none x = match x with
        | none => 0
        | some (.inl (_, t)) => if t = 0 then 1 else 2
        | some (.inr _) => 1 := by
    intro x
    rcases x with _ | ⟨j, t⟩ | y
    · exact bfsLayerOn_self (Finset.mem_univ _)
    · fin_cases t
      · change bfsLayerOn G U none (some (.inl (j, 0))) = 1
        have hp := bfsLayerOn_pos hconn (Finset.mem_univ none)
          (Finset.mem_univ (some (.inl (j, 0)))) (by simp)
        have hl : bfsLayerOn G U none (some (.inl (j, 0))) ≤ 1 := by
          rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
          exact SimpleGraph.dist_le (Walk.cons (show (G.induce (U : Set _)).Adj
            ⟨none, Finset.mem_univ _⟩ ⟨some (.inl (j, 0)), Finset.mem_univ _⟩ from rfl) .nil)
        omega
      · change bfsLayerOn G U none (some (.inl (j, 1))) = 2
        have hp := bfsLayerOn_pos hconn (Finset.mem_univ none)
          (Finset.mem_univ (some (.inl (j, 1)))) (by simp)
        have hge2 : 2 ≤ bfsLayerOn G U none (some (.inl (j, 1))) := by
          by_contra hlt
          obtain ⟨q, _, hqa, hdq⟩ := bfsLayerOn_pred hconn (Finset.mem_univ none)
            (Finset.mem_univ (some (.inl (j, 1)))) (by omega : bfsLayerOn G U none _ = 1)
          have hqn : q = none := by
            by_contra hne; have := bfsLayerOn_pos hconn (Finset.mem_univ none)
              (Finset.mem_univ q) hne; omega
          subst hqn; exact absurd (show (1 : Fin 2) = 0 from hqa) (by decide)
        have hle2 : bfsLayerOn G U none (some (.inl (j, 1))) ≤ 2 := by
          rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
          have h1 : (G.induce (U : Set _)).Adj ⟨none, Finset.mem_univ _⟩ ⟨r₀, Finset.mem_univ _⟩ :=
            trivial
          have h2 : (G.induce (U : Set _)).Adj ⟨r₀, Finset.mem_univ _⟩
              ⟨some (.inl (j, 1)), Finset.mem_univ _⟩ :=
            show (splitCocktail m 1).Adj (.inr 0) (.inl (j, 1)) from
              ⟨by simp, by rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h⟩
          exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
        omega
    · change bfsLayerOn G U none (some (.inr y)) = 1
      have hp := bfsLayerOn_pos hconn (Finset.mem_univ none)
        (Finset.mem_univ (some (.inr y))) (by simp)
      have hl : bfsLayerOn G U none (some (.inr y)) ≤ 1 := by
        rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
        exact SimpleGraph.dist_le (Walk.cons (show (G.induce (U : Set _)).Adj
          ⟨none, Finset.mem_univ _⟩ ⟨some (.inr y), Finset.mem_univ _⟩ from trivial) .nil)
      omega
  have hup : bfsStarLe G 1 1 := by
    refine ParamLe.lay hconn hncl (bfsLayerOn G U none) (isLayeringOn_bfsLayerOn G U none)
      (fun i => Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => by
        by_cases hi : i = 0
        · subst hi
          have hl := (mem_windowSet_iff.mp (heq ▸ Finset.mem_univ r₀)).2
          rw [hdist] at hl; simp [r₀] at hl
        · have hl := (mem_windowSet_iff.mp (heq ▸ Finset.mem_univ none)).2
          rw [hdist] at hl; dsimp at hl; omega))
      (fun _ => ⟨none, Finset.mem_univ _, fun _ _ => rfl⟩) fun i => ?_
    rcases (windowSet U (bfsLayerOn G U none) 1 i).eq_empty_or_nonempty with he | hne
    · rw [he]; exact .empty 0
    · refine ParamLe.clique (G := G) hne (fun u hu v hv huv => ?_) (by simp)
      have hlu := (mem_windowSet_iff.mp hu).2; have hlv := (mem_windowSet_iff.mp hv).2
      rw [hdist] at hlu hlv
      rcases u with _ | ⟨j₁, t₁⟩ | y₁ <;> rcases v with _ | ⟨j₂, t₂⟩ | y₂
      · exact absurd rfl huv
      · fin_cases t₂ <;> simp at hlu hlv <;> omega
      · simp at hlu hlv; omega
      · fin_cases t₁ <;> simp at hlu hlv <;> omega
      · refine ⟨fun e => huv (congrArg some e), ?_⟩
        rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp at h1 h2
        · rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, rfl⟩; simp at hlu hlv; omega
        · rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, rfl⟩; simp at hlu hlv; omega
      · exact ⟨by simp, by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h⟩
      · simp at hlu hlv; omega
      · exact ⟨by simp, by rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h⟩
      · fin_cases y₁; fin_cases y₂; exact absurd rfl huv
  let emb : splitCocktail m 1 ↪g G := ⟨⟨some, Option.some_injective _⟩, Iff.rfl⟩
  have hmap : Finset.univ.map ⟨emb, emb.injective⟩ = (Finset.univ.erase none : Finset _) := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    cases x with
    | none => simp [emb]
    | some y => exact ⟨fun _ => by simp, fun _ => ⟨y, rfl⟩⟩
  have hsc := splitCocktail_bfsStarEq m 1
  have hval : splitCocktailBfsStar m 1 = m := by
    unfold splitCocktailBfsStar; simp [show m ≠ 0 by omega]
  rw [hval] at hsc
  refine ⟨⟨hup, Or.inr (ParamLe.not_zero_of_connected_not_clique hconn hncl)⟩,
    (hmap ▸ (paramLe_iff_of_emb emb Finset.univ m).mp hsc.1), ?_⟩
  rcases hsc.2 with h0 | hnot
  · omega
  · intro h; exact hnot ((paramLe_iff_of_emb emb Finset.univ (m - 1)).mpr (hmap.symm ▸ h))

/-- Companion Prop. 6(b): `P_3[K_k] + v` (`v = none` adj to first `K_k`). -/
def p3BlowupPlusV (k : ℕ) : SimpleGraph (Option (P3BlowupVert k k k)) where
  Adj u v := match u with
    | none => match v with
      | some (.inl _) => True
      | _ => False
    | some x => match v with
      | none => match x with
        | .inl _ => True
        | _ => False
      | some y => (p3Blowup k k k).Adj x y
  symm := ⟨fun u v h => by
    rcases u with _ | _ | _ | _ <;> rcases v with _ | _ | _ | _ <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨fun u h => by
    rcases u with _ | x
    · exact h
    · exact (p3Blowup k k k).loopless.irrefl x h⟩

theorem p3BlowupPlusV_witness {k : ℕ} (hk : 1 ≤ k) :
    bfsStarEq (p3BlowupPlusV k) 2 1 ∧
    ParamLe (p3BlowupPlusV k) 2 true true (Finset.univ.erase none) k ∧
    ¬ ParamLe (p3BlowupPlusV k) 2 true true (Finset.univ.erase none) (k - 1) := by
  let G := p3BlowupPlusV k
  let U : Finset (Option (P3BlowupVert k k k)) := Finset.univ
  let i0 : Fin k := ⟨0, hk⟩
  have : Nonempty (U : Set (Option (P3BlowupVert k k k))) := ⟨⟨none, Finset.mem_univ _⟩⟩
  have hconn : (G.induce (U : Set _)).Connected := by
    have h01 : (G.induce (U : Set _)).Adj ⟨none, Finset.mem_univ _⟩
        ⟨some (.inl i0), Finset.mem_univ _⟩ := trivial
    have h12 : (G.induce (U : Set _)).Adj ⟨some (.inl i0), Finset.mem_univ _⟩
        ⟨some (.inr (.inl i0)), Finset.mem_univ _⟩ := ⟨by simp, by simp [p3Part]⟩
    have hto : ∀ x : Option (P3BlowupVert k k k),
        (G.induce (U : Set _)).Reachable ⟨none, Finset.mem_univ _⟩ ⟨x, Finset.mem_univ _⟩ := by
      rintro (_ | i | j | z)
      · exact Reachable.refl _
      · exact Adj.reachable (show G.Adj none (some (.inl i)) from trivial)
      · exact (Adj.reachable h01).trans (Adj.reachable
          (show G.Adj (some (.inl i0)) (some (.inr (.inl j))) from ⟨by simp, by simp [p3Part]⟩))
      · exact ((Adj.reachable h01).trans (Adj.reachable h12)).trans (Adj.reachable
          (show G.Adj (some (.inr (.inl i0))) (some (.inr (.inr z))) from
            ⟨by simp, by simp [p3Part]⟩))
    exact Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => (hto u).symm.trans (hto v)
  have hncl : ¬ IsCliqueOn G U := fun h =>
    h none (Finset.mem_univ _) (some (.inr (.inl i0))) (Finset.mem_univ _) (by simp)
  have hdist : ∀ x : Option (P3BlowupVert k k k),
      bfsLayerOn G U none x = match x with
        | none => 0
        | some y => p3Part y + 1 := by
    intro x
    rcases x with _ | i | j | z
    · exact bfsLayerOn_self (Finset.mem_univ _)
    · dsimp [p3Part]
      have hp := bfsLayerOn_pos hconn (Finset.mem_univ none)
        (Finset.mem_univ (some (.inl i))) (by simp)
      have hl : bfsLayerOn G U none (some (.inl i)) ≤ 1 := by
        rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
        exact SimpleGraph.dist_le (Walk.cons (show (G.induce (U : Set _)).Adj
          ⟨none, Finset.mem_univ _⟩ ⟨some (.inl i), Finset.mem_univ _⟩ from trivial) .nil)
      omega
    · dsimp [p3Part]
      have hp := bfsLayerOn_pos hconn (Finset.mem_univ none)
        (Finset.mem_univ (some (.inr (.inl j)))) (by simp)
      have hge2 : 2 ≤ bfsLayerOn G U none (some (.inr (.inl j))) := by
        by_contra hlt
        obtain ⟨q, _, hqa, hdq⟩ := bfsLayerOn_pred hconn (Finset.mem_univ none)
          (Finset.mem_univ (some (.inr (.inl j)))) (by omega : bfsLayerOn G U none _ = 1)
        have hqn : q = none := by
          by_contra hne; have := bfsLayerOn_pos hconn (Finset.mem_univ none)
            (Finset.mem_univ q) hne; omega
        subst hqn; exact hqa
      have hle2 : bfsLayerOn G U none (some (.inr (.inl j))) ≤ 2 := by
        rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
        have h1 : (G.induce (U : Set _)).Adj ⟨none, Finset.mem_univ _⟩
            ⟨some (.inl i0), Finset.mem_univ _⟩ := trivial
        have h2 : (G.induce (U : Set _)).Adj ⟨some (.inl i0), Finset.mem_univ _⟩
            ⟨some (.inr (.inl j)), Finset.mem_univ _⟩ := ⟨by simp, by simp [p3Part]⟩
        exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
      omega
    · dsimp [p3Part]
      have hge3 : 3 ≤ bfsLayerOn G U none (some (.inr (.inr z))) := by
        by_contra hlt
        have hp := bfsLayerOn_pos hconn (Finset.mem_univ none)
          (Finset.mem_univ (some (.inr (.inr z)))) (by simp)
        by_cases h1 : bfsLayerOn G U none (some (.inr (.inr z))) = 1
        · obtain ⟨q, _, hqa, hdq⟩ := bfsLayerOn_pred hconn (Finset.mem_univ none)
            (Finset.mem_univ (some (.inr (.inr z)))) h1
          have hqn : q = none := by
            by_contra hne; have := bfsLayerOn_pos hconn (Finset.mem_univ none)
              (Finset.mem_univ q) hne; omega
          subst hqn; exact hqa
        · obtain ⟨q, _, hqa, hdq⟩ := bfsLayerOn_pred hconn (Finset.mem_univ none)
            (Finset.mem_univ (some (.inr (.inr z)))) (by omega : bfsLayerOn G U none _ = 2)
          obtain ⟨q0, _, hq0a, hdq0⟩ := bfsLayerOn_pred hconn (Finset.mem_univ none)
            (Finset.mem_univ q) hdq
          have hq0n : q0 = none := by
            by_contra hne; have := bfsLayerOn_pos hconn (Finset.mem_univ none)
              (Finset.mem_univ q0) hne; omega
          subst hq0n
          rcases q with _ | _ | _ | _
          · exact hq0a
          · have := hqa.2.2; simp [p3Part] at this
          · exact hq0a
          · exact hq0a
      have hle3 : bfsLayerOn G U none (some (.inr (.inr z))) ≤ 3 := by
        rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
        have h1 : (G.induce (U : Set _)).Adj ⟨none, Finset.mem_univ _⟩
            ⟨some (.inl i0), Finset.mem_univ _⟩ := trivial
        have h2 : (G.induce (U : Set _)).Adj ⟨some (.inl i0), Finset.mem_univ _⟩
            ⟨some (.inr (.inl i0)), Finset.mem_univ _⟩ := ⟨by simp, by simp [p3Part]⟩
        have h3 : (G.induce (U : Set _)).Adj ⟨some (.inr (.inl i0)), Finset.mem_univ _⟩
            ⟨some (.inr (.inr z)), Finset.mem_univ _⟩ := ⟨by simp, by simp [p3Part]⟩
        exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))
      omega
  have hup : bfsStarLe G 2 1 := by
    refine ParamLe.lay hconn hncl (bfsLayerOn G U none) (isLayeringOn_bfsLayerOn G U none)
      (fun i => Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => by
        by_cases hi : i = 0
        · subst hi
          let mid : Option (P3BlowupVert k k k) := some (Sum.inr (Sum.inl i0))
          have hl := (mem_windowSet_iff.mp (heq ▸ Finset.mem_univ mid)).2
          rw [hdist] at hl; simp [mid, p3Part] at hl
        · have hl := (mem_windowSet_iff.mp (heq ▸ Finset.mem_univ none)).2
          rw [hdist] at hl; dsimp at hl; omega))
      (fun _ => ⟨none, Finset.mem_univ _, fun _ _ => rfl⟩) fun i => ?_
    rcases (windowSet U (bfsLayerOn G U none) 2 i).eq_empty_or_nonempty with he | hne
    · rw [he]; exact .empty 0
    · refine ParamLe.clique (G := G) hne (fun u hu v hv huv => ?_) (by simp)
      have hlu := (mem_windowSet_iff.mp hu).2; have hlv := (mem_windowSet_iff.mp hv).2
      rw [hdist] at hlu hlv
      rcases u with _ | x <;> rcases v with _ | y
      · exact absurd rfl huv
      · rcases y with _ | _ | _
        · trivial
        · simp [p3Part] at hlu hlv; omega
        · simp [p3Part] at hlu hlv; omega
      · rcases x with _ | _ | _
        · trivial
        · simp [p3Part] at hlu hlv; omega
        · simp [p3Part] at hlu hlv; omega
      · dsimp at hlu hlv; exact ⟨fun e => huv (congrArg some e), by omega, by omega⟩
  let emb : p3Blowup k k k ↪g G := ⟨⟨some, Option.some_injective _⟩, Iff.rfl⟩
  have hmap : Finset.univ.map ⟨emb, emb.injective⟩ = (Finset.univ.erase none : Finset _) := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    cases x with
    | none => simp [emb]
    | some y => exact ⟨fun _ => by simp, fun _ => ⟨y, rfl⟩⟩
  have hp3 := p3Blowup_bfsStarEq k k k
  simp only [min_self] at hp3
  refine ⟨⟨hup, Or.inr (ParamLe.not_zero_of_connected_not_clique hconn hncl)⟩,
    (hmap ▸ (paramLe_iff_of_emb emb Finset.univ k).mp hp3.1), ?_⟩
  rcases hp3.2 with h0 | hnot
  · omega
  · intro h; exact hnot ((paramLe_iff_of_emb emb Finset.univ (k - 1)).mpr (hmap.symm ▸ h))

/-- Companion Prop. 6(c): `K_{a + b} + v` on `Fin (a + b + 1)` with `v = Fin.last (a + b)`
    adjacent to `{0, ..., a - 1}` and non-adjacent to `{a, ..., a + b - 1}`. -/
def cliquePlusV (a b : ℕ) : SimpleGraph (Fin (a + b + 1)) where
  Adj u v := u ≠ v ∧
    ((u.val < a + b ∧ v.val < a + b) ∨
     (u.val = a + b ∧ v.val < a) ∨
     (v.val = a + b ∧ u.val < a))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private theorem cliquePlusV_bfs_on {a b : ℕ} :
    ∀ (n : ℕ) (S : Finset (Fin (a + b + 1))), S.card = n →
      Fin.last (a + b) ∈ S →
      1 ≤ (S.filter fun u => u.val < a).card →
      1 ≤ (S.filter fun u => a ≤ u.val ∧ u.val < a + b).card →
      let p := (S.filter fun u => u.val < a).card
      let q := (S.filter fun u => a ≤ u.val ∧ u.val < a + b).card
      ParamLe (cliquePlusV a b) 1 false true S (1 + max p q) ∧
      ¬ ParamLe (cliquePlusV a b) 1 false true S (max p q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hSn hvS hp1 hq1
    let v0 : Fin (a + b + 1) := Fin.last (a + b)
    let AS := S.filter fun u => u.val < a
    let BS := S.filter fun u => a ≤ u.val ∧ u.val < a + b
    have hp1' : 1 ≤ AS.card := hp1
    have hq1' : 1 ≤ BS.card := hq1
    have hS_er_v : S.erase v0 = AS ∪ BS := by
      ext u; simp only [AS, BS, v0, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      have hult := u.isLt; constructor
      · rintro ⟨hne, huS⟩
        have hnv : u.val ≠ a + b := fun e => hne (Fin.ext (by simpa using e))
        by_cases h : u.val < a
        · exact Or.inl ⟨huS, h⟩
        · exact Or.inr ⟨huS, by omega, by omega⟩
      · rintro (⟨huS, h⟩ | ⟨huS, _, h⟩) <;>
          exact ⟨fun e => by have := congrArg Fin.val e; simp at this; omega, huS⟩
    have hdisj : Disjoint AS BS := Finset.disjoint_left.mpr fun u h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hcard_er_v : (S.erase v0).card = AS.card + BS.card := by
      rw [hS_er_v, Finset.card_union_of_disjoint hdisj]
    have hcl_er_v : IsCliqueOn (cliquePlusV a b) (S.erase v0) := fun x hx y hy hxy =>
      ⟨hxy, Or.inl ⟨by have hxn := (Finset.mem_erase.mp hx).1; have hxlt := x.isLt
                       have : x.val ≠ a + b := fun e => hxn (Fin.ext (by simpa [v0] using e))
                       omega,
                    by have hyn := (Finset.mem_erase.mp hy).1; have hylt := y.isLt
                       have : y.val ≠ a + b := fun e => hyn (Fin.ext (by simpa [v0] using e))
                       omega⟩⟩
    obtain ⟨xA, hxA⟩ := Finset.card_pos.mp hp1'
    obtain ⟨xB, hxB⟩ := Finset.card_pos.mp hq1'
    obtain ⟨hxAS, hxAa⟩ := Finset.mem_filter.mp hxA
    obtain ⟨hxBS, hxBa, hxBab⟩ := Finset.mem_filter.mp hxB
    have : Nonempty (S : Set (Fin (a + b + 1))) := ⟨⟨v0, hvS⟩⟩
    have hconn : ((cliquePlusV a b).induce (S : Set _)).Connected := by
      have hto : ∀ u (hu : u ∈ S),
          ((cliquePlusV a b).induce (S : Set _)).Reachable ⟨u, hu⟩ ⟨xA, hxAS⟩ := fun u hu => by
        by_cases hux : u = xA
        · subst hux; exact Reachable.refl _
        · refine Adj.reachable (show (cliquePlusV a b).Adj u xA from ⟨hux, ?_⟩)
          have := u.isLt
          by_cases huv : u.val < a + b
          · exact Or.inl ⟨huv, by omega⟩
          · exact Or.inr (Or.inl ⟨by omega, hxAa⟩)
      exact Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => (hto u hu).trans (hto v hv).symm
    have hncl : ¬ IsCliqueOn (cliquePlusV a b) S := fun hcl => by
      have hne : v0 ≠ xB := fun e => by have := congrArg Fin.val e; simp [v0] at this; omega
      have ha := (hcl v0 hvS xB hxBS hne).2
      simp only [v0, Fin.val_last] at ha; omega
    have hdist_v0 : ∀ u ∈ S, bfsLayerOn (cliquePlusV a b) S v0 u =
        if u = v0 then 0 else if u.val < a then 1 else 2 := fun u hu => by
      by_cases h0 : u = v0
      · subst h0; simp only [↓reduceIte]; exact bfsLayerOn_self hvS
      · simp only [h0, ↓reduceIte]
        have hp : 0 < bfsLayerOn (cliquePlusV a b) S v0 u := bfsLayerOn_pos hconn hvS hu h0
        by_cases ha : u.val < a
        · simp only [ha, ↓reduceIte]
          have hl : bfsLayerOn (cliquePlusV a b) S v0 u ≤ 1 := by
            rw [bfsLayerOn_of_mem hvS hu]
            have hadj : ((cliquePlusV a b).induce (S : Set _)).Adj ⟨v0, hvS⟩ ⟨u, hu⟩ :=
              show (cliquePlusV a b).Adj v0 u from
                ⟨Ne.symm h0, Or.inr (Or.inl ⟨by simp [v0], ha⟩)⟩
            exact SimpleGraph.dist_le (Walk.cons hadj .nil)
          omega
        · simp only [ha, ↓reduceIte]
          have hge2 : 2 ≤ bfsLayerOn (cliquePlusV a b) S v0 u := by
            by_contra hlt
            obtain ⟨q, hq, hqa, hdq⟩ := bfsLayerOn_pred hconn hvS hu
              (show bfsLayerOn (cliquePlusV a b) S v0 u = 1 by omega)
            have hqv : q = v0 := by
              by_contra hne; have := bfsLayerOn_pos hconn hvS hq hne; omega
            subst hqv; have := hqa.2; simp only [v0, Fin.val_last] at this; omega
          have hle2 : bfsLayerOn (cliquePlusV a b) S v0 u ≤ 2 := by
            rw [bfsLayerOn_of_mem hvS hu]
            have huv : u.val < a + b := by
              have hult := u.isLt
              have : u.val ≠ a + b := fun e => h0 (Fin.ext (by simpa [v0] using e))
              omega
            have h1 : ((cliquePlusV a b).induce (S : Set _)).Adj ⟨v0, hvS⟩ ⟨xA, hxAS⟩ :=
              show (cliquePlusV a b).Adj v0 xA from
                ⟨fun e => by have := congrArg Fin.val e; simp [v0] at this; omega,
                  Or.inr (Or.inl ⟨by simp [v0], hxAa⟩)⟩
            have h2 : ((cliquePlusV a b).induce (S : Set _)).Adj ⟨xA, hxAS⟩ ⟨u, hu⟩ :=
              show (cliquePlusV a b).Adj xA u from
                ⟨fun e => by subst e; omega, Or.inl ⟨by omega, huv⟩⟩
            exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
          omega
    have hwin_v0_1 : windowSet S (bfsLayerOn (cliquePlusV a b) S v0) 1 1 = AS := by
      ext u; simp only [AS, mem_windowSet_iff, Finset.mem_filter]
      constructor
      · rintro ⟨huS, hlo, hhi⟩; rw [hdist_v0 u huS] at hlo hhi
        split_ifs at hlo hhi with c1 c2 <;> first | omega | exact ⟨huS, c2⟩
      · rintro ⟨huS, hua⟩; refine ⟨huS, ?_⟩; rw [hdist_v0 u huS]
        have hne : u ≠ v0 := fun e => by subst e; simp [v0] at hua
        simp [hne, hua]
    have hwin_v0_2 : windowSet S (bfsLayerOn (cliquePlusV a b) S v0) 1 2 = BS := by
      ext u; simp only [BS, mem_windowSet_iff, Finset.mem_filter]
      constructor
      · rintro ⟨huS, hlo, hhi⟩; rw [hdist_v0 u huS] at hlo hhi
        split_ifs at hlo hhi with c1 c2
        · omega
        · omega
        · have := u.isLt; have : u.val ≠ a + b := fun e => c1 (Fin.ext (by simpa [v0] using e))
          exact ⟨huS, by omega, by omega⟩
      · rintro ⟨huS, h1, h2⟩; refine ⟨huS, ?_⟩; rw [hdist_v0 u huS]
        have hne : u ≠ v0 := fun e => by subst e; simp [v0] at h2
        have hna : ¬ u.val < a := by omega
        simp [hne, hna]
    have hcl_AS : IsCliqueOn (cliquePlusV a b) AS :=
      isCliqueOn_mono (hS_er_v ▸ Finset.subset_union_left) hcl_er_v
    have hcl_BS : IsCliqueOn (cliquePlusV a b) BS :=
      isCliqueOn_mono (hS_er_v ▸ Finset.subset_union_right) hcl_er_v
    have hup : ParamLe (cliquePlusV a b) 1 false true S (1 + max AS.card BS.card) := by
      rw [add_comm 1]
      refine ParamLe.lay hconn hncl (bfsLayerOn (cliquePlusV a b) S v0)
        (isLayeringOn_bfsLayerOn _ _ _)
        (fun i => Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨windowSet_subset _ _ _ _, fun heq => by
            by_cases hi : i = 0
            · subst hi
              have hl := (mem_windowSet_iff.mp (heq ▸ hxAS)).2
              rw [hdist_v0 xA hxAS] at hl
              have hne : xA ≠ v0 := fun e => by subst e; simp [v0] at hxAa
              simp [hne, hxAa] at hl
            · have hl := (mem_windowSet_iff.mp (heq ▸ hvS)).2
              rw [hdist_v0 v0 hvS] at hl; simp at hl; exact hi hl⟩))
        (fun _ => ⟨v0, hvS, fun _ _ => rfl⟩) fun i => ?_
      match i with
      | 0 =>
        have heq0 : windowSet S (bfsLayerOn (cliquePlusV a b) S v0) 1 0 = {v0} := by
          ext u; simp only [mem_windowSet_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨huS, _, hhi⟩; rw [hdist_v0 u huS] at hhi
            by_contra hne; simp only [hne, ↓reduceIte] at hhi; split_ifs at hhi <;> omega
          · rintro rfl; refine ⟨hvS, ?_⟩; rw [hdist_v0 v0 hvS]; simp
        rw [heq0]
        exact ParamLe.clique (Finset.singleton_nonempty v0)
          (isCliqueOn_of_card_le_one (by simp))
          (by simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_singleton]; omega)
      | 1 =>
        rw [hwin_v0_1]
        exact ParamLe.clique ⟨xA, hxA⟩ hcl_AS (by simp)
      | 2 =>
        rw [hwin_v0_2]
        exact ParamLe.clique ⟨xB, hxB⟩ hcl_BS (by simp)
      | i + 3 =>
        have hem : windowSet S (bfsLayerOn (cliquePlusV a b) S v0) 1 (i + 3) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun u hu => by
            obtain ⟨huS, hlo, _⟩ := mem_windowSet_iff.mp hu
            rw [hdist_v0 u huS] at hlo; split_ifs at hlo <;> omega
        rw [hem]; exact .empty _
    change ParamLe (cliquePlusV a b) 1 false true S (1 + max AS.card BS.card) ∧
      ¬ ParamLe (cliquePlusV a b) 1 false true S (max AS.card BS.card)
    refine ⟨hup, fun hlo => ?_⟩
    have hno_del : ∀ r ∈ S, ¬ ParamLe (cliquePlusV a b) 1 false true (S.erase r)
        (max AS.card BS.card - 1) := fun r hrS hsub => by
      by_cases hrv : r = v0
      · subst hrv
        have hv := paramLe_iff_paramVal_le.mp hsub
        rw [paramVal_clique (Finset.card_pos.mp (by rw [hcard_er_v]; omega)) hcl_er_v,
          hcard_er_v] at hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
      · have hrv_lt : r.val < a + b := by
          have := r.isLt; have : r.val ≠ a + b := fun e => hrv (Fin.ext (by simpa [v0] using e))
          omega
        by_cases hra : r.val < a
        · have hrA : r ∈ AS := Finset.mem_filter.mpr ⟨hrS, hra⟩
          have hcA : ((S.erase r).filter fun u => u.val < a).card = AS.card - 1 := by
            have : ((S.erase r).filter fun u => u.val < a) = AS.erase r := by
              ext u; simp only [AS, Finset.mem_filter, Finset.mem_erase, and_assoc]
            rw [this, Finset.card_erase_of_mem hrA]
          have hcB : ((S.erase r).filter fun u => a ≤ u.val ∧ u.val < a + b).card = BS.card := by
            have : ((S.erase r).filter fun u => a ≤ u.val ∧ u.val < a + b) = BS := by
              ext u; simp only [BS, Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ => ⟨⟨fun e => by subst e; omega, h1⟩, h2⟩⟩
            rw [this]
          by_cases hp_eq1 : AS.card = 1
          · have hBS_sub : BS ⊆ S.erase r := fun u hu =>
              Finset.mem_erase.mpr ⟨fun e => by have := (Finset.mem_filter.mp hu).2; subst e; omega,
                (Finset.mem_filter.mp hu).1⟩
            have hBS_closed : ∀ u ∈ BS, ∀ w ∈ S.erase r, (cliquePlusV a b).Adj u w → w ∈ BS := by
              intro u hu w hw ha
              obtain ⟨hwr, hwS⟩ := Finset.mem_erase.mp hw
              have huB := (Finset.mem_filter.mp hu).2
              by_cases hwa : w.val < a
              · exact absurd (Finset.card_le_one.mp (by omega : AS.card ≤ 1) w
                  (Finset.mem_filter.mpr ⟨hwS, hwa⟩) r hrA) hwr
              · have hwv : w.val < a + b := by
                  have := ha.2; omega
                exact Finset.mem_filter.mpr ⟨hwS, by omega, hwv⟩
            have hB_le := ParamLe.of_closed_connected_subset hBS_sub ⟨xB, hxB⟩
              (isCliqueOn_connected ⟨xB, hxB⟩ hcl_BS) hBS_closed hsub
            have hv := paramLe_iff_paramVal_le.mp hB_le
            rw [paramVal_clique ⟨xB, hxB⟩ hcl_BS] at hv
            simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
          · have hlt_card : (S.erase r).card < n := by
              rw [Finset.card_erase_of_mem hrS, hSn]
              have : 0 < S.card := Finset.card_pos.mpr ⟨r, hrS⟩; omega
            have hih := (ih (S.erase r).card hlt_card
              (S.erase r) rfl (Finset.mem_erase.mpr ⟨Ne.symm hrv, hvS⟩)
              (by rw [hcA]; omega) (by rw [hcB]; omega)).2
            rw [hcA, hcB] at hih
            exact hih (hsub.mono_k (by omega))
        · have hrB : r ∈ BS := Finset.mem_filter.mpr ⟨hrS, by omega, hrv_lt⟩
          have hcA : ((S.erase r).filter fun u => u.val < a).card = AS.card := by
            have : ((S.erase r).filter fun u => u.val < a) = AS := by
              ext u; simp only [AS, Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ => ⟨⟨fun e => by subst e; omega, h1⟩, h2⟩⟩
            rw [this]
          have hcB : ((S.erase r).filter fun u => a ≤ u.val ∧ u.val < a + b).card = BS.card - 1 := by
            have : ((S.erase r).filter fun u => a ≤ u.val ∧ u.val < a + b) = BS.erase r := by
              ext u; simp only [BS, Finset.mem_filter, Finset.mem_erase, and_assoc]
            rw [this, Finset.card_erase_of_mem hrB]
          by_cases hq_eq1 : BS.card = 1
          · have hcl_er : IsCliqueOn (cliquePlusV a b) (S.erase r) := fun x hx y hy hxy => by
              obtain ⟨hxr, hxS⟩ := Finset.mem_erase.mp hx
              obtain ⟨hyr, hyS⟩ := Finset.mem_erase.mp hy
              have hnotB : ∀ z ∈ S.erase r, ¬ (a ≤ z.val ∧ z.val < a + b) := fun z hz hzb =>
                (Finset.mem_erase.mp hz).1 (Finset.card_le_one.mp (by omega : BS.card ≤ 1) z
                  (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hz).2, hzb⟩) r hrB)
              have hxb := hnotB x hx; have hyb := hnotB y hy
              have := x.isLt; have := y.isLt
              refine ⟨hxy, ?_⟩
              by_cases hxv : x.val < a + b
              · by_cases hyv : y.val < a + b
                · exact Or.inl ⟨hxv, hyv⟩
                · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by
                  by_contra h; exact hxy (Fin.ext (by omega))⟩)
            have hv := paramLe_iff_paramVal_le.mp hsub
            have hcer : (S.erase r).card = AS.card + 1 := by
              have h1 := Finset.card_erase_of_mem hrS
              have h2 : (S.erase v0).card = S.card - 1 := Finset.card_erase_of_mem hvS
              omega
            rw [paramVal_clique (Finset.card_pos.mp (by omega)) hcl_er, hcer] at hv
            simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega
          · have hlt_card : (S.erase r).card < n := by
              rw [Finset.card_erase_of_mem hrS, hSn]
              have : 0 < S.card := Finset.card_pos.mpr ⟨r, hrS⟩; omega
            have hih := (ih (S.erase r).card hlt_card
              (S.erase r) rfl (Finset.mem_erase.mpr ⟨Ne.symm hrv, hvS⟩)
              (by rw [hcA]; omega) (by rw [hcB]; omega)).2
            rw [hcA, hcB] at hih
            exact hih (hsub.mono_k (by omega))
    have hinv := (paramVal_conn_not_clique_le_succ_iff (ℓ := 1) (st := false) (bfs := true)
        hconn hncl (max AS.card BS.card - 1)).mp
      (by have := paramLe_iff_paramVal_le.mp hlo; omega)
    rcases hinv with ⟨r, hrS, hsub⟩ | ⟨layer, _, _, hbfs, hw⟩
    · exact hno_del r hrS (paramLe_iff_paramVal_le.mpr hsub)
    · obtain ⟨r, hrS, hreq⟩ := hbfs rfl
      by_cases hrv : r = v0
      · subst hrv
        have hw1 := paramLe_iff_paramVal_le.mpr (hw 1)
        have hw2 := paramLe_iff_paramVal_le.mpr (hw 2)
        rw [windowSet_congr hreq, hwin_v0_1] at hw1
        rw [windowSet_congr hreq, hwin_v0_2] at hw2
        have hv1 := paramLe_iff_paramVal_le.mp hw1
        have hv2 := paramLe_iff_paramVal_le.mp hw2
        rw [paramVal_clique ⟨xA, hxA⟩ hcl_AS] at hv1
        rw [paramVal_clique ⟨xB, hxB⟩ hcl_BS] at hv2
        simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2; omega
      · have hrv_lt : r.val < a + b := by
          have := r.isLt; have : r.val ≠ a + b := fun e => hrv (Fin.ext (by simpa [v0] using e))
          omega
        by_cases hra : r.val < a
        · have hweq : windowSet S layer 1 1 = S.erase r := by
            ext u; simp only [mem_windowSet_iff, Finset.mem_erase]
            constructor
            · rintro ⟨huS, hlo', _⟩; refine ⟨fun e => ?_, huS⟩
              subst e; rw [hreq u huS, bfsLayerOn_self huS] at hlo'; omega
            · rintro ⟨hur, huS⟩; refine ⟨huS, ?_⟩; rw [hreq u huS]
              have hp := bfsLayerOn_pos hconn hrS huS hur
              have hl : bfsLayerOn (cliquePlusV a b) S r u ≤ 1 := by
                rw [bfsLayerOn_of_mem hrS huS]
                have hadj : ((cliquePlusV a b).induce (S : Set _)).Adj ⟨r, hrS⟩ ⟨u, huS⟩ :=
                  show (cliquePlusV a b).Adj r u from ⟨Ne.symm hur, by
                    have := u.isLt; by_cases huv : u.val < a + b
                    · exact Or.inl ⟨hrv_lt, huv⟩
                    · exact Or.inr (Or.inr ⟨by omega, hra⟩)⟩
                exact SimpleGraph.dist_le (Walk.cons hadj .nil)
              omega
          have hw1 := paramLe_iff_paramVal_le.mpr (hw 1)
          rw [hweq] at hw1; exact hno_del r hrS hw1
        · have hweq : windowSet S layer 1 1 = (S.erase v0).erase r := by
            ext u; simp only [mem_windowSet_iff, Finset.mem_erase]
            constructor
            · rintro ⟨huS, hlo', hhi'⟩; rw [hreq u huS] at hlo' hhi'
              refine ⟨fun e => by subst e; rw [bfsLayerOn_self huS] at hlo'; omega,
                fun e => ?_, huS⟩
              subst e
              obtain ⟨q, hq, hqa, hdq⟩ := bfsLayerOn_pred hconn hrS huS
                (show bfsLayerOn (cliquePlusV a b) S r v0 = 1 by omega)
              have hqr : q = r := by
                by_contra hne; have := bfsLayerOn_pos hconn hrS hq hne; omega
              subst hqr; have := hqa.2; simp only [v0, Fin.val_last] at this; omega
            · rintro ⟨hur, huv, huS⟩; refine ⟨huS, ?_⟩; rw [hreq u huS]
              have hp := bfsLayerOn_pos hconn hrS huS hur
              have hl : bfsLayerOn (cliquePlusV a b) S r u ≤ 1 := by
                rw [bfsLayerOn_of_mem hrS huS]
                have huv_lt : u.val < a + b := by
                  have hult := u.isLt
                  have : u.val ≠ a + b := fun e => huv (Fin.ext (by simpa [v0] using e))
                  omega
                have hadj : ((cliquePlusV a b).induce (S : Set _)).Adj ⟨r, hrS⟩ ⟨u, huS⟩ :=
                  show (cliquePlusV a b).Adj r u from ⟨Ne.symm hur, Or.inl ⟨hrv_lt, huv_lt⟩⟩
                exact SimpleGraph.dist_le (Walk.cons hadj .nil)
              omega
          have hw1 := paramLe_iff_paramVal_le.mpr (hw 1)
          rw [hweq] at hw1
          have hcard1 : ((S.erase v0).erase r).card = AS.card + BS.card - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrv, hrS⟩), hcard_er_v]
          have hv := paramLe_iff_paramVal_le.mp hw1
          rw [paramVal_clique (Finset.card_pos.mp (by omega))
            (isCliqueOn_mono (Finset.erase_subset _ _) hcl_er_v), hcard1] at hv
          simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega

/-- Complete proof of `MainTheorem5Spec.{u}` declared in `IteratedLayeringStatement.lean`. -/
theorem mainTheorem5Spec_proved.{u} : MainTheorem5Spec.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ G; exact bfsStar_one_le_half_pred_on G (Fintype.card V) Finset.univ rfl
  · intro n hn
    have hcard : Fintype.card (SplitCocktailVert (n / 2) (n % 2)) = n := by
      simp [SplitCocktailVert]; omega
    let e := Fintype.equivFinOfCardEq hcard
    let iso := finTransportIso (splitCocktail (n / 2) (n % 2)) e
    have hsc := splitCocktail_bfsStarEq (n / 2) (n % 2)
    have hval : splitCocktailBfsStar (n / 2) (n % 2) = (n - 1) / 2 := by
      unfold splitCocktailBfsStar; split_ifs <;> omega
    rw [hval] at hsc
    exact ⟨finTransport (splitCocktail (n / 2) (n % 2)) e,
      (paramLe_iff_of_iso iso).mp hsc.1,
      hsc.2.imp id fun h hn' => h ((paramLe_iff_of_iso iso).mpr hn')⟩
  · intro a b
    have hcard : Fintype.card (SplitCocktailVert b a) = 2 * b + a := by
      simp [SplitCocktailVert]; ring
    let e := Fintype.equivFinOfCardEq hcard
    let iso := finTransportIso (splitCocktail b a) e
    have hsc := splitCocktail_bfsStarEq b a
    exact ⟨finTransport (splitCocktail b a) e,
      (paramLe_iff_of_iso iso).mp hsc.1,
      hsc.2.imp id fun h hn' => h ((paramLe_iff_of_iso iso).mpr hn')⟩
  · intro m hm
    have hcard : Fintype.card (Option (SplitCocktailVert m 1)) = (2 * m + 1) + 1 := by
      simp [SplitCocktailVert]; ring
    let e := Fintype.equivFinOfCardEq hcard
    let iso := finTransportIso (splitCocktailPlusV m) e
    have ⟨heq, hle, hgt⟩ := splitCocktailPlusV_witness hm
    exact ⟨2 * m + 1, finTransport (splitCocktailPlusV m) e, e none,
      ⟨(paramLe_iff_of_iso iso).mp heq.1,
        heq.2.imp id fun h hn' => h ((paramLe_iff_of_iso iso).mpr hn')⟩,
      (paramLe_erase_iff_of_iso iso none m).mp hle,
      fun h => hgt ((paramLe_erase_iff_of_iso iso none (m - 1)).mpr h)⟩
  · intro k hk
    have hcard : Fintype.card (Option (P3BlowupVert k k k)) = (k + k + k) + 1 := by
      simp [P3BlowupVert]; ring
    let e := Fintype.equivFinOfCardEq hcard
    let iso := finTransportIso (p3BlowupPlusV k) e
    have ⟨heq, hle, hgt⟩ := p3BlowupPlusV_witness hk
    exact ⟨k + k + k, finTransport (p3BlowupPlusV k) e, e none,
      ⟨(paramLe_iff_of_iso iso).mp heq.1,
        heq.2.imp id fun h hn' => h ((paramLe_iff_of_iso iso).mpr hn')⟩,
      (paramLe_erase_iff_of_iso iso none k).mp hle,
      fun h => hgt ((paramLe_erase_iff_of_iso iso none (k - 1)).mpr h)⟩
  · intro a ha b hb
    have hcardA : (Finset.univ.filter fun u : Fin (a + b + 1) => u.val < a).card = a := by
      let e : Fin a ↪ Fin (a + b + 1) :=
        ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using h)⟩
      have heq : (Finset.univ.filter fun u : Fin (a + b + 1) => u.val < a) = Finset.univ.map e := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun h => ⟨⟨u.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have hcardB : (Finset.univ.filter fun u : Fin (a + b + 1) =>
        a ≤ u.val ∧ u.val < a + b).card = b := by
      let fn : Fin b → Fin (a + b + 1) := fun j => ⟨a + j.val, by omega⟩
      let e : Fin b ↪ Fin (a + b + 1) := ⟨fn, fun _ _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [fn] at this; omega)⟩
      have heq : (Finset.univ.filter fun u : Fin (a + b + 1) => a ≤ u.val ∧ u.val < a + b) =
          Finset.univ.map e := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e, fn]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u.val - a, by omega⟩,
            Fin.ext (by change a + (u.val - a) = u.val; omega)⟩,
          fun ⟨j, hj⟩ => by
            have := congrArg Fin.val hj; change a + j.val = u.val at this; omega⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have ⟨hup, hlo⟩ := cliquePlusV_bfs_on (a := a) (b := b) (a + b + 1) Finset.univ (by simp)
      (Finset.mem_univ _) (by rw [hcardA]; omega) (by rw [hcardB]; omega)
    rw [hcardA, hcardB] at hup hlo
    let v0 : Fin (a + b + 1) := Fin.last (a + b)
    have hcl_er : IsCliqueOn (cliquePlusV a b) (Finset.univ.erase v0) := fun x hx y hy hxy =>
      ⟨hxy, Or.inl ⟨by have hxn := (Finset.mem_erase.mp hx).1; have hxlt := x.isLt
                       have : x.val ≠ a + b := fun e => hxn (Fin.ext (by simpa [v0] using e))
                       omega,
                    by have hyn := (Finset.mem_erase.mp hy).1; have hylt := y.isLt
                       have : y.val ≠ a + b := fun e => hyn (Fin.ext (by simpa [v0] using e))
                       omega⟩⟩
    have hcer : (Finset.univ.erase v0 : Finset (Fin (a + b + 1))).card = a + b := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    have hne_er : (Finset.univ.erase v0 : Finset (Fin (a + b + 1))).Nonempty :=
      Finset.card_pos.mp (by omega)
    refine ⟨cliquePlusV a b, v0,
      ⟨hup, Or.inr (by rw [Nat.add_sub_cancel_left]; exact hlo)⟩,
      ParamLe.clique hne_er hcl_er (by simp [hcer]), fun h => ?_⟩
    have hv := paramLe_iff_paramVal_le.mp h
    rw [paramVal_clique hne_er hcl_er, hcer] at hv
    simp only [Bool.false_eq_true, ↓reduceIte] at hv; omega

end ExtremalAndNonHeredity

end IteratedLayerings
