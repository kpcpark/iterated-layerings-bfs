import IteratedLayerings.IteratedLayeringDefs

/-!
# Iterated Layerings — Sharp Separation Thresholds, `splitCocktail`, and `p3Blowup`

Helper module imported by `IteratedLayeringSeparation.lean` (Main Theorem 1) and
`IteratedLayeringDensityAndExtremal.lean` (Main Theorem 5 & Proposition 6), isolating:
1. Low-value characterizations (`ParamLe ... true _ S 0`, `ParamLe ... false _ S 0`,
   `ParamLe ... false _ S 1`) and sharp coincidence thresholds:
   - `lay_one_le_two_to_bfs` (`lay_1 ≤ 2 → bfs_1 ≤ 2`),
   - `lay_two_le_two_to_bfs` (`lay_2 ≤ 2 → bfs_2 ≤ 2`),
   - `layStar_two_le_one_tf_to_bfs` (triangle-free `lay*_2 ≤ 1 → bfs*_2 ≤ 1`).
2. Exact closed form for split-cocktail graphs `splitCocktail b a` (`K_{2^{(b)}, 1^{(a)}}`):
   `layStarEq (splitCocktail m 1) 1 1` and `bfsStarEq (splitCocktail b a) 1 (if b = 0 then 0 else if a = 0 then b - 1 else b)`.
3. Exact closed form for `P_3`-blowups `p3Blowup a b c` (`(K_a ⊔ K_c) ∨ K_b`):
   `layStarEq (p3Blowup k k k) 2 1` and `bfsStarEq (p3Blowup a b c) 2 (min a (min b c))`.
-/

namespace IteratedLayerings

open Finset SimpleGraph

/-! ### 1. Low-Value Characterizations & Sharp Threshold Coincidences -/

section ThresholdCoincidences

/-- `ParamLe G ℓ true bfs S 0` holds iff every component of `G[S]` is a clique. -/
theorem paramLe_star_zero_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {ℓ : ℕ} {bfs : Bool} {S : Finset V} :
    ParamLe G ℓ true bfs S 0 ↔
      ∀ C : (G.induce (S : Set V)).ConnectedComponent, IsCliqueOn G (compFinset G S C) := by
  constructor
  · intro h C
    have hC := ParamLe.of_closed_connected_subset (compFinset_subset G S C)
      (compFinset_nonempty G S C) (compFinset_connected G S C)
      (fun _ hu _ hv ha => compFinset_closed C hu hv ha) h
    by_contra hncl
    exact ParamLe.not_zero_of_connected_not_clique (compFinset_connected G S C) hncl hC
  · intro h
    exact ParamLe.of_all_components fun C =>
      ParamLe.clique (compFinset_nonempty G S C) (h C) (by simp)

/-- `ParamLe G ℓ false bfs S 0 ↔ S = ∅`. -/
theorem paramLe_unstarred_zero_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {ℓ : ℕ} {bfs : Bool} {S : Finset V} :
    ParamLe G ℓ false bfs S 0 ↔ S = ∅ := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rfl
    · exact absurd h (ParamLe.not_zero_of_nonempty_unstarred hne)
  · rintro rfl; exact .empty 0

/-- For `ℓ ≥ 1`, `ParamLe G ℓ false bfs S 1` holds iff `G[S]` is edgeless. -/
theorem paramLe_unstarred_one_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {bfs : Bool} {S : Finset V} :
    ParamLe G ℓ false bfs S 1 ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  constructor
  · intro h u hu v hv hadj
    let C := (G.induce (S : Set V)).connectedComponentMk ⟨u, hu⟩
    have hC := ParamLe.of_closed_connected_subset (compFinset_subset G S C)
      (compFinset_nonempty G S C) (compFinset_connected G S C)
      (fun _ ha _ hb hab => compFinset_closed C ha hb hab) h
    have huC : u ∈ compFinset G S C := mem_compFinset_iff.mpr ⟨hu, rfl⟩
    have hreach : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
      Adj.reachable (show (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
    have hvC : v ∈ compFinset G S C := mem_compFinset_iff.mpr
      ⟨hv, (ConnectedComponent.eq.mpr hreach).symm⟩
    have h2 : 2 ≤ (compFinset G S C).card :=
      Finset.one_lt_card.mpr ⟨u, huC, v, hvC, hadj.ne⟩
    by_cases hcl : IsCliqueOn G (compFinset G S C)
    · rw [paramLe_iff_paramVal_le, paramVal_clique (compFinset_nonempty G S C) hcl] at hC
      simp at hC; omega
    · exact ParamLe.not_one_of_connected_not_clique_unstarred hℓ
        (compFinset_connected G S C) hcl hC
  · intro hedg
    exact (ParamLe.of_edgeless hedg).mono_k (by split_ifs <;> omega)

/-- `lay_1(G[S]) ≤ 2 → bfs_1(G[S]) ≤ 2` (every component is bipartite). -/
theorem lay_one_le_two_to_bfs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (h : ParamLe G 1 false false S 2) :
    ParamLe G 1 false true S 2 := by
  have hind : ∀ {T : Finset V} {k : ℕ}, ParamLeInd G 1 false false T k →
      k ≤ 2 → ParamLe G 1 false true T k := by
    intro T k hT
    induction hT with
    | empty k => intro _; exact .empty k
    | clique T hT hcl k hk => intro _; exact .clique hT hcl hk
    | disconn T hT hnc k _ ih => intro hk; exact .disconn hT hnc fun C => ih C hk
    | del T hconn hncl r hr k hsub _ =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0
        have he := paramLe_unstarred_zero_iff.mp (paramLe_iff_ind.mpr hsub)
        have h3 := card_ge_three_of_connected_not_clique hconn hncl
        have := Finset.card_erase_of_mem hr; rw [he] at this; simp at this; omega
      · have hk1 : k = 1 := by omega
        subst hk1
        have hedg := (paramLe_unstarred_one_iff le_rfl).mp (paramLe_iff_ind.mpr hsub)
        refine (paramLe_induce_univ_iff T 2).mp (bfs_bipartite ?_).2
        refine ⟨SimpleGraph.Coloring.mk (fun x => if x.1 = r then 0 else 1) fun {a b} hab => ?_⟩
        by_cases ha : a.1 = r
        · have hb : b.1 ≠ r := fun h => hab.ne (Subtype.ext (ha.trans h.symm))
          simp [ha, hb]
        · by_cases hb : b.1 = r
          · simp [ha, hb]
          · exact False.elim (hedg a.1 (Finset.mem_erase.mpr ⟨ha, a.2⟩)
              b.1 (Finset.mem_erase.mpr ⟨hb, b.2⟩) hab)
    | lay T hconn hncl layer hlay _ _ k hw _ =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨u, hu⟩ := connected_nonempty hconn
        have he := paramLe_unstarred_zero_iff.mp (paramLe_iff_ind.mpr (hw (layer u)))
        have : u ∈ windowSet T layer 1 (layer u) := mem_windowSet_iff.mpr ⟨hu, le_rfl, by omega⟩
        rw [he] at this; exact absurd this (Finset.notMem_empty _)
      · have hk1 : k = 1 := by omega
        subst hk1
        refine (paramLe_induce_univ_iff T 2).mp (bfs_bipartite ?_).2
        refine ⟨SimpleGraph.Coloring.mk
          (fun x => ⟨layer x.1 % 2, Nat.mod_lt _ (by omega)⟩) fun {a b} hab heq => ?_⟩
        have hstep := hlay a.1 a.2 b.1 b.2 hab
        have hval := congrArg Fin.val heq; dsimp at hval
        have hleq : layer a.1 = layer b.1 := by omega
        have hedg := (paramLe_unstarred_one_iff le_rfl).mp (paramLe_iff_ind.mpr (hw (layer a.1)))
        exact hedg a.1 (mem_windowSet_iff.mpr ⟨a.2, le_rfl, by omega⟩)
          b.1 (mem_windowSet_iff.mpr ⟨b.2, by omega, by omega⟩) hab
  exact hind (paramLe_iff_ind.mp h) le_rfl

/-- `lay_2(G[S]) ≤ 2 → bfs_2(G[S]) ≤ 2`. -/
theorem lay_two_le_two_to_bfs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (h : ParamLe G 2 false false S 2) :
    ParamLe G 2 false true S 2 := by
  have hind : ∀ {T : Finset V} {k : ℕ}, ParamLeInd G 2 false false T k →
      k ≤ 2 → ParamLe G 2 false true T k := by
    intro T k hT
    induction hT with
    | empty k => intro _; exact .empty k
    | clique T hT hcl k hk => intro _; exact .clique hT hcl hk
    | disconn T hT hnc k _ ih => intro hk; exact .disconn hT hnc fun C => ih C hk
    | del T hconn hncl r hr k hsub ih =>
      intro hk; exact .del hconn hncl r hr (ih (by omega))
    | lay T hconn hncl layer hlay _ _ k hw _ =>
      intro hk
      have h3 := card_ge_three_of_connected_not_clique hconn hncl
      obtain ⟨u, hu⟩ := connected_nonempty hconn
      obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) u
      obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ hadj _ =>
        have hstep := hlay u hu w.1 w.2 hadj
        let i := min (layer u) (layer w.1)
        have huW : u ∈ windowSet T layer 2 i :=
          mem_windowSet_iff.mpr ⟨hu, min_le_left _ _, by omega⟩
        have hwW : w.1 ∈ windowSet T layer 2 i :=
          mem_windowSet_iff.mpr ⟨w.2, min_le_right _ _, by omega⟩
        have h1 : ParamLe G 2 false false (windowSet T layer 2 i) 1 :=
          (paramLe_iff_ind.mpr (hw i)).mono_k (by omega)
        exact absurd hadj ((paramLe_unstarred_one_iff (by omega)).mp h1 u huW w.1 hwW)
  exact hind (paramLe_iff_ind.mp h) le_rfl

/-- Every vertex set of cardinality `≤ 2` has `ParamLe G ℓ true bfs S 0`. -/
theorem paramLe_star_zero_of_card_le_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {ℓ : ℕ} {bfs : Bool} {S : Finset V} (h : S.card ≤ 2) :
    ParamLe G ℓ true bfs S 0 := by
  refine paramLe_star_zero_iff.mpr fun C u hu v hv huv => ?_
  obtain ⟨p⟩ := (compFinset_connected G S C) ⟨u, hu⟩ ⟨v, hv⟩
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ ha _ =>
    by_cases hvw : w.1 = v
    · exact hvw ▸ ha
    · exfalso
      have hsub : ({u, w.1, v} : Finset V) ⊆ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact compFinset_subset G S C hu
        · exact compFinset_subset G S C w.2
        · exact compFinset_subset G S C hv
      have huw : u ≠ w.1 := fun heq => ha.ne (Subtype.ext heq)
      have h1 : u ∉ ({w.1, v} : Finset V) := by simp [huw, huv]
      have h2 : w.1 ∉ ({v} : Finset V) := by simp [hvw]
      have h3 : ({u, w.1, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_singleton]
      have := Finset.card_le_card hsub; omega

/-- Shortest-walk predecessor lemma for `bfsLayerOn`. -/
theorem bfsLayerOn_pred {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) {r v : V}
    (hr : r ∈ S) (hv : v ∈ S) {d : ℕ} (hd : bfsLayerOn G S r v = d + 1) :
    ∃ p ∈ S, G.Adj p v ∧ bfsLayerOn G S r p = d := by
  rw [bfsLayerOn_of_mem hr hv] at hd
  obtain ⟨w, hw⟩ := (hconn ⟨r, hr⟩ ⟨v, hv⟩).exists_walk_length_eq_dist
  rw [hd] at hw
  cases hrev : w.reverse with
  | nil => have := w.length_reverse; rw [hrev] at this; simp at this; omega
  | @cons _ p _ hpv rest =>
    rcases p with ⟨pv, hpvS⟩
    refine ⟨pv, hpvS, hpv.symm, ?_⟩
    rw [bfsLayerOn_of_mem hr hpvS]
    have hle : (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨pv, hpvS⟩ ≤ d := by
      have h1 := SimpleGraph.dist_le rest.reverse
      have h2 : w.reverse.length = w.length := w.length_reverse
      rw [hrev, Walk.length_cons] at h2
      rw [Walk.length_reverse] at h1; omega
    have hge : d + 1 ≤ (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨pv, hpvS⟩ + 1 := by
      obtain ⟨wp, hwp⟩ := (hconn ⟨r, hr⟩ ⟨pv, hpvS⟩).exists_walk_length_eq_dist
      have hdv := SimpleGraph.dist_le (wp.concat hpv.symm)
      simp only [Walk.length_concat] at hdv; omega
    omega

/-- Triangle-free sharp threshold: `IsTriangleFree G → lay*_2(G[S]) ≤ 1 → bfs*_2(G[S]) ≤ 1`. -/
theorem layStar_two_le_one_tf_to_bfs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (htf : IsTriangleFree G) {S : Finset V} (h : ParamLe G 2 true false S 1) :
    ParamLe G 2 true true S 1 := by
  have hind : ∀ {T : Finset V} {k : ℕ}, ParamLeInd G 2 true false T k →
      k ≤ 1 → ParamLe G 2 true true T k := by
    intro T k hT
    induction hT with
    | empty k => intro _; exact .empty k
    | clique T hT hcl k hk => intro _; exact .clique hT hcl hk
    | disconn T hT hnc k _ ih => intro hk; exact .disconn hT hnc fun C => ih C hk
    | del T hconn hncl r hr k hsub ih =>
      intro hk; exact .del hconn hncl r hr (ih (by omega))
    | lay T hconn hncl layer hlay _ _ k hw _ =>
      intro hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hwin_deg1 : ∀ j v w₁ w₂, v ∈ windowSet T layer 2 j →
          w₁ ∈ windowSet T layer 2 j → w₂ ∈ windowSet T layer 2 j →
          G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ := by
        intro j v w₁ w₂ hv hw₁ hw₂ ha₁ ha₂
        by_contra hne
        let Wj := windowSet T layer 2 j
        have hcl := paramLe_star_zero_iff.mp (paramLe_iff_ind.mpr (hw j))
          ((G.induce (Wj : Set V)).connectedComponentMk ⟨v, hv⟩)
        have hr₁ : (G.induce (Wj : Set V)).Reachable ⟨v, hv⟩ ⟨w₁, hw₁⟩ :=
          Adj.reachable (show (G.induce (Wj : Set V)).Adj ⟨v, hv⟩ ⟨w₁, hw₁⟩ from ha₁)
        have hr₂ : (G.induce (Wj : Set V)).Reachable ⟨v, hv⟩ ⟨w₂, hw₂⟩ :=
          Adj.reachable (show (G.induce (Wj : Set V)).Adj ⟨v, hv⟩ ⟨w₂, hw₂⟩ from ha₂)
        have hm₁ : w₁ ∈ compFinset G Wj _ :=
          mem_compFinset_iff.mpr ⟨hw₁, (ConnectedComponent.eq.mpr hr₁).symm⟩
        have hm₂ : w₂ ∈ compFinset G Wj _ :=
          mem_compFinset_iff.mpr ⟨hw₂, (ConnectedComponent.eq.mpr hr₂).symm⟩
        have ha₁₂ : G.Adj w₁ w₂ := hcl w₁ hm₁ w₂ hm₂ hne
        refine htf {v, w₁, w₂} ?_
        rw [SimpleGraph.isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            first | exact absurd rfl hab | exact ha₁ | exact ha₁.symm | exact ha₂
                  | exact ha₂.symm | exact ha₁₂ | exact ha₁₂.symm
        · rw [Finset.card_insert_of_notMem (by simp [ha₁.ne, ha₂.ne]),
            Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image T layer (connected_nonempty hconn)
      have hdeg_r : ∀ w₁ ∈ T, ∀ w₂ ∈ T, G.Adj r w₁ → G.Adj r w₂ → w₁ = w₂ := by
        intro w₁ hw₁ w₂ hw₂ ha₁ ha₂
        have hs₁ := hlay r hr w₁ hw₁ ha₁; have hs₂ := hlay r hr w₂ hw₂ ha₂
        have hm₁ := hrmin w₁ hw₁; have hm₂ := hrmin w₂ hw₂
        exact hwin_deg1 (layer r) r w₁ w₂
          (mem_windowSet_iff.mpr ⟨hr, le_rfl, by omega⟩)
          (mem_windowSet_iff.mpr ⟨hw₁, hm₁, by omega⟩)
          (mem_windowSet_iff.mpr ⟨hw₂, hm₂, by omega⟩) ha₁ ha₂
      have hdeg_le2 : ∀ v ∈ T, ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
          G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ a = c ∨ b = c := by
        intro v hv a ha b hb c hc hva hvb hvc
        have hsa := hlay v hv a ha hva
        have hsb := hlay v hv b hb hvb
        have hsc := hlay v hv c hc hvc
        by_cases h0 : layer v = 0
        · exact Or.inl (hwin_deg1 0 v a b
            (mem_windowSet_iff.mpr ⟨hv, by omega, by omega⟩)
            (mem_windowSet_iff.mpr ⟨ha, by omega, by omega⟩)
            (mem_windowSet_iff.mpr ⟨hb, by omega, by omega⟩) hva hvb)
        · by_cases ha_hi : layer v ≤ layer a <;> by_cases hb_hi : layer v ≤ layer b
          · exact Or.inl (hwin_deg1 (layer v) v a b
              (mem_windowSet_iff.mpr ⟨hv, le_rfl, by omega⟩)
              (mem_windowSet_iff.mpr ⟨ha, ha_hi, by omega⟩)
              (mem_windowSet_iff.mpr ⟨hb, hb_hi, by omega⟩) hva hvb)
          · by_cases hc_hi : layer v ≤ layer c
            · exact Or.inr (Or.inl (hwin_deg1 (layer v) v a c
                (mem_windowSet_iff.mpr ⟨hv, le_rfl, by omega⟩)
                (mem_windowSet_iff.mpr ⟨ha, ha_hi, by omega⟩)
                (mem_windowSet_iff.mpr ⟨hc, hc_hi, by omega⟩) hva hvc))
            · exact Or.inr (Or.inr (hwin_deg1 (layer v - 1) v b c
                (mem_windowSet_iff.mpr ⟨hv, by omega, by omega⟩)
                (mem_windowSet_iff.mpr ⟨hb, by omega, by omega⟩)
                (mem_windowSet_iff.mpr ⟨hc, by omega, by omega⟩) hvb hvc))
          · by_cases hc_hi : layer v ≤ layer c
            · exact Or.inr (Or.inr (hwin_deg1 (layer v) v b c
                (mem_windowSet_iff.mpr ⟨hv, le_rfl, by omega⟩)
                (mem_windowSet_iff.mpr ⟨hb, hb_hi, by omega⟩)
                (mem_windowSet_iff.mpr ⟨hc, hc_hi, by omega⟩) hvb hvc))
            · exact Or.inr (Or.inl (hwin_deg1 (layer v - 1) v a c
                (mem_windowSet_iff.mpr ⟨hv, by omega, by omega⟩)
                (mem_windowSet_iff.mpr ⟨ha, by omega, by omega⟩)
                (mem_windowSet_iff.mpr ⟨hc, by omega, by omega⟩) hva hvc))
          · exact Or.inl (hwin_deg1 (layer v - 1) v a b
              (mem_windowSet_iff.mpr ⟨hv, by omega, by omega⟩)
              (mem_windowSet_iff.mpr ⟨ha, by omega, by omega⟩)
              (mem_windowSet_iff.mpr ⟨hb, by omega, by omega⟩) hva hvb)
      have hlayer_sub : ∀ d : ℕ, ∀ x ∈ T, ∀ y ∈ T,
          bfsLayerOn G T r x = d → bfsLayerOn G T r y = d → x = y := by
        intro d; induction d with
        | zero =>
          intro x hx y hy hdx hdy
          have hxr : x = r := by
            by_contra hne; have := bfsLayerOn_pos hconn hr hx hne; omega
          have hyr : y = r := by
            by_contra hne; have := bfsLayerOn_pos hconn hr hy hne; omega
          exact hxr.trans hyr.symm
        | succ d ih =>
          intro x hx y hy hdx hdy
          obtain ⟨px, hpx, hax, hdpx⟩ := bfsLayerOn_pred hconn hr hx hdx
          obtain ⟨py, hpy, hay, hdpy⟩ := bfsLayerOn_pred hconn hr hy hdy
          have hpeq : px = py := ih px hpx py hpy hdpx hdpy
          subst hpeq
          cases d with
          | zero =>
            have hpr : px = r := by
              by_contra hne; have := bfsLayerOn_pos hconn hr hpx hne; omega
            subst hpr; exact hdeg_r x hx y hy hax hay
          | succ _ =>
            obtain ⟨q, hq, haq, hdq⟩ := bfsLayerOn_pred hconn hr hpx hdpx
            rcases hdeg_le2 px hpx q hq x hx y hy haq.symm hax hay with h | h | h
            · subst h; omega
            · subst h; omega
            · exact h
      have hwin_le2 : ∀ j : ℕ, (windowSet T (bfsLayerOn G T r) 2 j).card ≤ 2 := by
        intro j
        let L0 := T.filter fun v => bfsLayerOn G T r v = j
        let L1 := T.filter fun v => bfsLayerOn G T r v = j + 1
        have hsub : windowSet T (bfsLayerOn G T r) 2 j ⊆ L0 ∪ L1 := by
          intro v hv; obtain ⟨hvT, hlo, hhi⟩ := mem_windowSet_iff.mp hv
          rcases (show bfsLayerOn G T r v = j ∨ bfsLayerOn G T r v = j + 1 by omega) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, h⟩)
        have h0 : L0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          hlayer_sub j a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        have h1 : L1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          hlayer_sub (j + 1) a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      have h3 := card_ge_three_of_connected_not_clique hconn hncl
      exact ParamLe.lay hconn hncl (bfsLayerOn G T r) (isLayeringOn_bfsLayerOn G T r)
        (fun j => lt_of_le_of_lt (hwin_le2 j) (by omega))
        (fun _ => ⟨r, hr, fun _ _ => rfl⟩)
        fun j => paramLe_star_zero_of_card_le_two (hwin_le2 j)
  exact hind (paramLe_iff_ind.mp h) le_rfl

end ThresholdCoincidences

/-! ### 2. `finDrop` Inverse to `Fin.succAbove` -/

/-- Exact inverse to `Fin.succAbove j` on `{x : Fin (n + 1) // x ≠ j}`. -/
def finDrop {n : ℕ} (j x : Fin (n + 1)) (hx : x ≠ j) : Fin n :=
  if h : x.val < j.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by have := x.isLt; have : x.val ≠ j.val := fun e => hx (Fin.ext e); omega⟩

theorem succAbove_finDrop {n : ℕ} (j x : Fin (n + 1)) (hx : x ≠ j) :
    j.succAbove (finDrop j x hx) = x := by
  apply Fin.ext; unfold finDrop Fin.succAbove
  have hne : x.val ≠ j.val := fun e => hx (Fin.ext e)
  split_ifs with h1 h2 h3
  · rfl
  · rw [Fin.lt_def] at h2; dsimp [Fin.castSucc] at h2; omega
  · rw [Fin.lt_def] at h3; dsimp [Fin.castSucc] at h3; omega
  · dsimp [Fin.succ]; omega

theorem finDrop_succAbove {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    finDrop j (j.succAbove i) (j.succAbove_ne i) = i :=
  j.succAbove_right_injective (succAbove_finDrop j (j.succAbove i) (j.succAbove_ne i))

theorem finDrop_eq_iff {n : ℕ} (j x y : Fin (n + 1)) (hx : x ≠ j) (hy : y ≠ j) :
    finDrop j x hx = finDrop j y hy ↔ x = y :=
  ⟨fun h => by
    have := congrArg j.succAbove h
    rwa [succAbove_finDrop, succAbove_finDrop] at this,
   fun h => by subst h; rfl⟩

/-! ### 3. Split-Cocktail Graphs `K_{2^{(b)}, 1^{(a)}}` (`splitCocktail b a`) -/

section SplitCocktail

/-- Vertex type of `K_{2^{(b)}, 1^{(a)}}`: `b` twin non-edges plus `a` universal vertices. -/
abbrev SplitCocktailVert (b a : ℕ) := (Fin b × Fin 2) ⊕ Fin a

/-- Split-cocktail graph `K_{2^{(b)}, 1^{(a)}}`. -/
def splitCocktail (b a : ℕ) : SimpleGraph (SplitCocktailVert b a) where
  Adj u v := u ≠ v ∧ ¬ ∃ j : Fin b,
    (u = .inl (j, 0) ∧ v = .inl (j, 1)) ∨ (u = .inl (j, 1) ∧ v = .inl (j, 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun ⟨j, hj⟩ =>
    h ⟨j, hj.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Exact `bfs*_1` formula for `splitCocktail b a` (also used by Module 7, `IteratedLayeringDensityAndExtremal.lean`). -/
def splitCocktailBfsStar (b a : ℕ) : ℕ :=
  if b = 0 then 0 else if a = 0 then b - 1 else b

private theorem splitCocktail_erase_inl_paramLe {b a k : ℕ} (j : Fin (b + 1)) (s : Fin 2) :
    ParamLe (splitCocktail (b + 1) a) 1 true true
      (Finset.univ.erase (.inl (j, s))) k ↔
    ParamLe (splitCocktail b (a + 1)) 1 true true Finset.univ k := by
  let s' : Fin 2 := if s = 0 then 1 else 0
  have hss' : s' ≠ s := by fin_cases s <;> decide
  let fn : SplitCocktailVert b (a + 1) → SplitCocktailVert (b + 1) a
    | .inl (i, t) => .inl (j.succAbove i, t)
    | .inr y => if h : y.val < a then .inr ⟨y.val, h⟩ else .inl (j, s')
  have hinj : Function.Injective fn := by
    rintro (⟨i₁, t₁⟩ | y₁) (⟨i₂, t₂⟩ | y₂) h <;> dsimp only [fn] at h
    · simp only [Sum.inl.injEq, Prod.mk.injEq, j.succAbove_right_injective.eq_iff] at h
      exact congrArg Sum.inl (Prod.ext h.1 h.2)
    · by_cases hy : y₂.val < a
      · simp [hy] at h
      · simp only [hy, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at h
        exact absurd h.1 (j.succAbove_ne i₁)
    · by_cases hy : y₁.val < a
      · simp [hy] at h
      · simp only [hy, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at h
        exact absurd h.1.symm (j.succAbove_ne i₂)
    · by_cases h1 : y₁.val < a <;> by_cases h2 : y₂.val < a
      · simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at h
        exact congrArg Sum.inr (Fin.ext h)
      · simp [h1, h2] at h
      · simp [h1, h2] at h
      · exact congrArg Sum.inr (Fin.ext (by have := y₁.isLt; have := y₂.isLt; omega))
  let f : splitCocktail b (a + 1) ↪g splitCocktail (b + 1) a :=
    ⟨⟨fn, hinj⟩, by
      intro u v
      change (splitCocktail (b + 1) a).Adj (fn u) (fn v) ↔ (splitCocktail b (a + 1)).Adj u v
      have hne_iff : fn u ≠ fn v ↔ u ≠ v := hinj.ne_iff
      rcases u with ⟨i₁, t₁⟩ | y₁ <;> rcases v with ⟨i₂, t₂⟩ | y₂
      · dsimp only [fn, splitCocktail]
        simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, j.succAbove_right_injective.eq_iff]
        constructor
        · rintro ⟨hne, hnp⟩; refine ⟨hne, fun ⟨m, hm⟩ => hnp ⟨j.succAbove m, ?_⟩⟩
          rcases hm with ⟨⟨rfl, a1⟩, ⟨rfl, a2⟩⟩ | ⟨⟨rfl, a1⟩, ⟨rfl, a2⟩⟩
          · exact Or.inl ⟨⟨rfl, a1⟩, ⟨rfl, a2⟩⟩
          · exact Or.inr ⟨⟨rfl, a1⟩, ⟨rfl, a2⟩⟩
        · rintro ⟨hne, hnp⟩; refine ⟨hne, fun ⟨m, hm⟩ => hnp ?_⟩
          rcases hm with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ | ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
          · exact ⟨i₁, Or.inl ⟨⟨rfl, b1⟩, ⟨j.succAbove_right_injective (a2.trans a1.symm), b2⟩⟩⟩
          · exact ⟨i₁, Or.inr ⟨⟨rfl, b1⟩, ⟨j.succAbove_right_injective (a2.trans a1.symm), b2⟩⟩⟩
      · refine iff_of_true ?_ (by simp [splitCocktail])
        refine ⟨hne_iff.mpr (by simp), ?_⟩
        dsimp only [fn]; split_ifs with hy
        · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
        · rintro ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp at h1 h2 <;>
            exact j.succAbove_ne i₁ (h1.1.trans h2.1.symm)
      · refine iff_of_true ?_ (by simp [splitCocktail])
        refine ⟨hne_iff.mpr (by simp), ?_⟩
        dsimp only [fn]; split_ifs with hy
        · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
        · rintro ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp at h1 h2 <;>
            exact j.succAbove_ne i₂ (h2.1.trans h1.1.symm)
      · constructor
        · intro h; exact ⟨hne_iff.mp h.1, by rintro ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1⟩
        · intro h; refine ⟨hne_iff.mpr h.1, ?_⟩
          dsimp only [fn]; split_ifs with h1 h2
          · rintro ⟨_, ⟨e, _⟩ | ⟨e, _⟩⟩ <;> cases e
          · rintro ⟨_, ⟨e, _⟩ | ⟨e, _⟩⟩ <;> cases e
          · rintro ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> cases e
          · rintro ⟨_, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;> simp at e1 e2 <;>
              exact absurd (e1.2.symm.trans e2.2) (by decide)⟩
  have hmap : (Finset.univ : Finset (SplitCocktailVert b (a + 1))).map ⟨f, f.injective⟩ =
      Finset.univ.erase (.inl (j, s)) := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨(⟨i, t⟩ | y), rfl⟩
      · change fn (.inl (i, t)) ≠ .inl (j, s); simp [fn, j.succAbove_ne]
      · change fn (.inr y) ≠ .inl (j, s); dsimp only [fn]; split_ifs <;> simp [hss']
    · intro hne; rcases x with ⟨i, t⟩ | y
      · by_cases hij : i = j
        · subst hij
          have hts : t = s' := by
            have hne' : t ≠ s := fun h => hne (by rw [h])
            fin_cases s <;> fin_cases t <;> simp_all [s']
          subst hts
          refine ⟨.inr (Fin.last a), ?_⟩
          change fn (.inr (Fin.last a)) = .inl (i, s'); simp [fn]
        · refine ⟨.inl (finDrop j i hij, t), ?_⟩
          change fn (.inl (finDrop j i hij, t)) = .inl (i, t); simp [fn, succAbove_finDrop]
      · refine ⟨.inr y.castSucc, ?_⟩
        change fn (.inr y.castSucc) = .inr y; simp [fn, y.isLt]
  exact (hmap ▸ paramLe_iff_of_emb f Finset.univ k).symm

private theorem splitCocktail_erase_pair_paramLe {b a k : ℕ} (j : Fin (b + 1)) :
    ParamLe (splitCocktail (b + 1) a) 1 true true
      ((Finset.univ.erase (.inl (j, 0))).erase (.inl (j, 1))) k ↔
    ParamLe (splitCocktail b a) 1 true true Finset.univ k := by
  let fn : SplitCocktailVert b a → SplitCocktailVert (b + 1) a
    | .inl (i, t) => .inl (j.succAbove i, t)
    | .inr y => .inr y
  have hinj : Function.Injective fn := by
    rintro (⟨i₁, t₁⟩ | y₁) (⟨i₂, t₂⟩ | y₂) h <;> dsimp [fn] at h <;> simp at h
    · exact congrArg Sum.inl (Prod.ext h.1 h.2)
    · exact congrArg Sum.inr h
  let f : splitCocktail b a ↪g splitCocktail (b + 1) a :=
    ⟨⟨fn, hinj⟩, by
      rintro (⟨i₁, t₁⟩ | y₁) (⟨i₂, t₂⟩ | y₂) <;> dsimp [fn]
      · simp only [splitCocktail, ne_eq, Sum.inl.injEq, Prod.mk.injEq,
          j.succAbove_right_injective.eq_iff]
        constructor
        · rintro ⟨hne, hnp⟩; refine ⟨hne, fun ⟨m, hm⟩ => hnp ⟨j.succAbove m, ?_⟩⟩
          rcases hm with ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩ | ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
          · exact Or.inl ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
          · exact Or.inr ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
        · rintro ⟨hne, hnp⟩; refine ⟨hne, fun ⟨m, hm⟩ => hnp ?_⟩
          rcases hm with ⟨⟨h1, ht1⟩, ⟨h2, ht2⟩⟩ | ⟨⟨h1, ht1⟩, ⟨h2, ht2⟩⟩
          · exact ⟨i₁, Or.inl ⟨⟨rfl, ht1⟩, ⟨j.succAbove_right_injective (h2.trans h1.symm), ht2⟩⟩⟩
          · exact ⟨i₁, Or.inr ⟨⟨rfl, ht1⟩, ⟨j.succAbove_right_injective (h2.trans h1.symm), ht2⟩⟩⟩
      · simp [splitCocktail]
      · simp [splitCocktail]
      · simp [splitCocktail]⟩
  have hmap : (Finset.univ : Finset (SplitCocktailVert b a)).map ⟨f, f.injective⟩ =
      ((Finset.univ.erase (.inl (j, 0))).erase (.inl (j, 1))) := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨(⟨i, t⟩ | y), rfl⟩
      · change ¬ fn (.inl (i, t)) = .inl (j, 1) ∧ ¬ fn (.inl (i, t)) = .inl (j, 0)
        simp [fn, j.succAbove_ne]
      · change ¬ fn (.inr y) = .inl (j, 1) ∧ ¬ fn (.inr y) = .inl (j, 0); simp [fn]
    · rintro ⟨h1, h0⟩; rcases x with ⟨i, t⟩ | y
      · have hij : i ≠ j := fun h => by subst h; fin_cases t <;> simp_all
        refine ⟨.inl (finDrop j i hij, t), ?_⟩
        change fn (.inl (finDrop j i hij, t)) = .inl (i, t)
        simp [fn, succAbove_finDrop]
      · exact ⟨.inr y, rfl⟩
  exact (hmap ▸ paramLe_iff_of_emb f Finset.univ k).symm

private theorem splitCocktail_erase_inr_paramLe {b a k : ℕ} (y : Fin (a + 1)) :
    ParamLe (splitCocktail b (a + 1)) 1 true true (Finset.univ.erase (.inr y)) k ↔
    ParamLe (splitCocktail b a) 1 true true Finset.univ k := by
  let fn : SplitCocktailVert b a → SplitCocktailVert b (a + 1)
    | .inl p => .inl p
    | .inr z => .inr (y.succAbove z)
  have hinj : Function.Injective fn := by
    rintro (p₁ | z₁) (p₂ | z₂) h <;> dsimp [fn] at h <;> simp at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr h
  let f : splitCocktail b a ↪g splitCocktail b (a + 1) :=
    ⟨⟨fn, hinj⟩, by
      rintro (p₁ | z₁) (p₂ | z₂) <;>
        simp [fn, splitCocktail, y.succAbove_right_injective.eq_iff]⟩
  have hmap : (Finset.univ : Finset (SplitCocktailVert b a)).map ⟨f, f.injective⟩ =
      Finset.univ.erase (.inr y) := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨(p | z), rfl⟩
      · change fn (.inl p) ≠ .inr y; simp [fn]
      · change fn (.inr z) ≠ .inr y; simp [fn, y.succAbove_ne]
    · intro hne; rcases x with p | z
      · exact ⟨.inl p, rfl⟩
      · have hzy : z ≠ y := fun h => hne (congrArg Sum.inr h)
        refine ⟨.inr (finDrop y z hzy), ?_⟩
        change fn (.inr (finDrop y z hzy)) = .inr z; simp [fn, succAbove_finDrop]
  exact (hmap ▸ paramLe_iff_of_emb f Finset.univ k).symm

theorem splitCocktail_bfsStarEq : ∀ (b a : ℕ),
    bfsStarEq (splitCocktail b a) 1 (splitCocktailBfsStar b a) := by
  intro b a
  induction hn : 2 * b + a using Nat.strong_induction_on generalizing b a with
  | _ n ih =>
    cases b with
    | zero =>
      simp only [splitCocktailBfsStar, ↓reduceIte]
      refine ⟨?_, Or.inl rfl⟩
      cases a with
      | zero =>
        have he : (Finset.univ : Finset (SplitCocktailVert 0 0)) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun x _ => by
            rcases x with ⟨i, _⟩ | y; exact i.elim0; exact y.elim0
        unfold bfsStarLe; rw [he]; exact .empty 0
      | succ a =>
        refine ParamLe.clique (G := splitCocktail 0 (a + 1)) ⟨.inr 0, Finset.mem_univ _⟩
          (fun u _ v _ huv => ⟨huv, fun ⟨j, _⟩ => j.elim0⟩) (by simp)
    | succ b =>
      by_cases h10 : b = 0 ∧ a = 0
      · rcases h10 with ⟨rfl, rfl⟩
        simp only [splitCocktailBfsStar, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.sub_self]
        refine ⟨(ParamLe.of_edgeless fun u _ v _ h => ?_).mono_k (by simp), Or.inl rfl⟩
        rcases u with ⟨i₁, t₁⟩ | y₁
        · rcases v with ⟨i₂, t₂⟩ | y₂
          · fin_cases i₁; fin_cases i₂
            fin_cases t₁ <;> fin_cases t₂ <;> simp_all [splitCocktail]
          · exact y₂.elim0
        · exact y₁.elim0
      · let U : Finset (SplitCocktailVert (b + 1) a) := Finset.univ
        have : Nonempty (U : Set (SplitCocktailVert (b + 1) a)) :=
          ⟨⟨.inl (0, 0), Finset.mem_univ _⟩⟩
        have hconn : ((splitCocktail (b + 1) a).induce (U : Set _)).Connected := by
          refine Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => ?_
          by_cases huv : u = v
          · subst huv; exact Reachable.refl _
          · by_cases hadj : (splitCocktail (b + 1) a).Adj u v
            · exact Adj.reachable hadj
            · have hex : ∃ j, (u = .inl (j, 0) ∧ v = .inl (j, 1)) ∨
                  (u = .inl (j, 1) ∧ v = .inl (j, 0)) := by
                simp only [splitCocktail, huv, ne_eq, not_false_eq_true, true_and, not_not] at hadj
                exact hadj
              obtain ⟨j, hjj⟩ := hex
              by_cases ha : 0 < a
              · let w : (U : Set (SplitCocktailVert (b + 1) a)) :=
                  ⟨Sum.inr ⟨0, ha⟩, Finset.mem_univ _⟩
                have h1 : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                    ⟨u, Finset.mem_univ _⟩ w := by
                  rcases hjj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [w, splitCocktail]
                have h2 : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                    w ⟨v, Finset.mem_univ _⟩ := by
                  rcases hjj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [w, splitCocktail]
                exact (Adj.reachable h1).trans (Adj.reachable h2)
              · let j' : Fin (b + 1) := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                have hjj' : j' ≠ j := by
                  intro h; have hv := congrArg Fin.val h; dsimp [j'] at hv
                  split_ifs at hv <;> dsimp at hv <;> omega
                let w : (U : Set (SplitCocktailVert (b + 1) a)) :=
                  ⟨Sum.inl (j', 0), Finset.mem_univ _⟩
                have h1 : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                    ⟨u, Finset.mem_univ _⟩ w := by
                  rcases hjj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                    simp [w, splitCocktail, hjj', hjj'.symm]
                have h2 : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                    w ⟨v, Finset.mem_univ _⟩ := by
                  rcases hjj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                    simp [w, splitCocktail, hjj', hjj'.symm]
                exact (Adj.reachable h1).trans (Adj.reachable h2)
        have hncl : ¬ IsCliqueOn (splitCocktail (b + 1) a) U := fun h =>
          (h (.inl (0, 0)) (Finset.mem_univ _) (.inl (0, 1)) (Finset.mem_univ _)
            (fun e => by simp at e)).2 ⟨0, Or.inl ⟨rfl, rfl⟩⟩
        have hbfs_pair : ∀ (j : Fin (b + 1)) (s : Fin 2) (x : SplitCocktailVert (b + 1) a),
            bfsLayerOn (splitCocktail (b + 1) a) U (.inl (j, s)) x =
              if x = .inl (j, s) then 0
              else if x = .inl (j, if s = 0 then 1 else 0) then 2 else 1 := by
          intro j s x
          by_cases h0 : x = .inl (j, s)
          · subst h0; simp only [↓reduceIte]; exact bfsLayerOn_self (Finset.mem_univ _)
          · simp only [h0, ↓reduceIte]
            by_cases h2 : x = .inl (j, if s = 0 then 1 else 0)
            · subst h2; simp only [↓reduceIte]
              have hne_pair : (.inl (j, if s = 0 then 1 else 0) : SplitCocktailVert (b + 1) a) ≠
                  .inl (j, s) := by
                intro h; simp at h; fin_cases s <;> simp at h
              have hge2 : 2 ≤ bfsLayerOn (splitCocktail (b + 1) a) U (.inl (j, s))
                  (.inl (j, if s = 0 then 1 else 0)) := by
                have hpos := bfsLayerOn_pos hconn (Finset.mem_univ (.inl (j, s)))
                  (Finset.mem_univ (.inl (j, if s = 0 then 1 else 0))) hne_pair
                by_contra hlt
                have h1eq : bfsLayerOn (splitCocktail (b + 1) a) U (.inl (j, s))
                    (.inl (j, if s = 0 then 1 else 0)) = 1 := by omega
                obtain ⟨p, _, hp, hdp⟩ := bfsLayerOn_pred hconn (Finset.mem_univ (.inl (j, s)))
                  (Finset.mem_univ (.inl (j, if s = 0 then 1 else 0))) h1eq
                have hpj : p = .inl (j, s) := by
                  by_contra hne
                  have := bfsLayerOn_pos hconn (Finset.mem_univ (.inl (j, s)))
                    (Finset.mem_univ p) hne
                  omega
                rw [hpj] at hp; exact hp.2 ⟨j, by fin_cases s <;> simp⟩
              have hle2 : bfsLayerOn (splitCocktail (b + 1) a) U (.inl (j, s))
                  (.inl (j, if s = 0 then 1 else 0)) ≤ 2 := by
                rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
                by_cases ha : 0 < a
                · let wm : (U : Set (SplitCocktailVert (b + 1) a)) :=
                    ⟨Sum.inr ⟨0, ha⟩, Finset.mem_univ _⟩
                  have h1 : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                      ⟨.inl (j, s), Finset.mem_univ _⟩ wm := by simp [wm, splitCocktail]
                  have h2 : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                      wm ⟨.inl (j, if s = 0 then 1 else 0), Finset.mem_univ _⟩ := by
                    simp [wm, splitCocktail]
                  exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
                · let j' : Fin (b + 1) := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                  have hjj' : j' ≠ j := by
                    intro h; have hv := congrArg Fin.val h; dsimp [j'] at hv
                    split_ifs at hv <;> dsimp at hv <;> omega
                  let wm : (U : Set (SplitCocktailVert (b + 1) a)) :=
                    ⟨Sum.inl (j', 0), Finset.mem_univ _⟩
                  have h1 : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                      ⟨.inl (j, s), Finset.mem_univ _⟩ wm := by
                    simp [wm, splitCocktail, hjj', hjj'.symm]
                  have h2 : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                      wm ⟨.inl (j, if s = 0 then 1 else 0), Finset.mem_univ _⟩ := by
                    simp [wm, splitCocktail, hjj', hjj'.symm]
                  exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
              omega
            · simp only [h2, ↓reduceIte]
              have hadj : (splitCocktail (b + 1) a).Adj (.inl (j, s)) x := by
                refine ⟨Ne.symm h0, ?_⟩
                rintro ⟨j', ⟨h1, h1'⟩ | ⟨h1, h1'⟩⟩ <;> simp at h1 <;>
                  rcases h1 with ⟨rfl, rfl⟩ <;> exact h2 (by simp [h1'])
              have hpos := bfsLayerOn_pos hconn (Finset.mem_univ (.inl (j, s)))
                (Finset.mem_univ x) h0
              have hle1 : bfsLayerOn (splitCocktail (b + 1) a) U (.inl (j, s)) x ≤ 1 := by
                rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
                have ha' : ((splitCocktail (b + 1) a).induce (U : Set _)).Adj
                    ⟨.inl (j, s), Finset.mem_univ _⟩ ⟨x, Finset.mem_univ _⟩ := hadj
                exact SimpleGraph.dist_le (Walk.cons ha' .nil)
              omega
        have hbfs_win1 : ∀ (j : Fin (b + 1)) (s : Fin 2),
            windowSet U (bfsLayerOn (splitCocktail (b + 1) a) U (.inl (j, s))) 1 1 =
              ((U.erase (.inl (j, 0))).erase (.inl (j, 1))) := by
          intro j s; ext x
          simp only [mem_windowSet_iff, U, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
            hbfs_pair j s x]
          fin_cases s <;> split_ifs with c1 c2 <;> simp_all
        have hstep_eq : splitCocktailBfsStar (b + 1) a = splitCocktailBfsStar b a + 1 := by
          unfold splitCocktailBfsStar; split_ifs <;> omega
        have hup : bfsStarLe (splitCocktail (b + 1) a) 1 (splitCocktailBfsStar (b + 1) a) := by
          rw [hstep_eq]
          refine ParamLe.lay hconn hncl
            (bfsLayerOn (splitCocktail (b + 1) a) U (.inl (0, 0)))
            (isLayeringOn_bfsLayerOn _ _ _)
            (fun i => Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => by
              by_cases hi : i = 0
              · subst hi
                have hm : (Sum.inl (0, 1) : SplitCocktailVert (b + 1) a) ∈
                    windowSet U (bfsLayerOn (splitCocktail (b + 1) a) U (.inl (0, 0))) 1 0 :=
                  heq ▸ Finset.mem_univ _
                have hl := (mem_windowSet_iff.mp hm).2; rw [hbfs_pair] at hl
                simp at hl
              · have hm : (Sum.inl (0, 0) : SplitCocktailVert (b + 1) a) ∈
                    windowSet U (bfsLayerOn (splitCocktail (b + 1) a) U (.inl (0, 0))) 1 i :=
                  heq ▸ Finset.mem_univ _
                have hl := (mem_windowSet_iff.mp hm).2; rw [hbfs_pair] at hl
                simp at hl; omega))
            (fun _ => ⟨.inl (0, 0), Finset.mem_univ _, fun _ _ => rfl⟩) fun i => ?_
          match i with
          | 0 =>
            refine (paramLe_star_zero_of_card_le_two ?_).mono_k (Nat.zero_le _)
            have hsub : windowSet U (bfsLayerOn (splitCocktail (b + 1) a) U (.inl (0, 0))) 1 0 ⊆
                {.inl (0, 0)} := fun x hx => by
              have hl := (mem_windowSet_iff.mp hx).2; rw [hbfs_pair] at hl
              by_cases c1 : x = .inl (0, 0)
              · exact Finset.mem_singleton.mpr c1
              · simp only [c1, ↓reduceIte] at hl; split_ifs at hl <;> omega
            exact (Finset.card_le_card hsub).trans (by simp)
          | 1 =>
            rw [hbfs_win1]; exact (splitCocktail_erase_pair_paramLe 0).mpr
              (ih (2 * b + a) (by omega) b a rfl).1
          | 2 =>
            refine (paramLe_star_zero_of_card_le_two ?_).mono_k (Nat.zero_le _)
            have hsub : windowSet U (bfsLayerOn (splitCocktail (b + 1) a) U (.inl (0, 0))) 1 2 ⊆
                {.inl (0, 1)} := fun x hx => by
              have hl := (mem_windowSet_iff.mp hx).2; rw [hbfs_pair] at hl
              by_cases c1 : x = .inl (0, 0)
              · simp [c1] at hl
              · simp only [c1, ↓reduceIte] at hl
                by_cases c2 : x = .inl (0, 1)
                · exact Finset.mem_singleton.mpr c2
                · simp [c2] at hl
            exact (Finset.card_le_card hsub).trans (by simp)
          | i + 3 =>
            have he : windowSet U (bfsLayerOn (splitCocktail (b + 1) a) U (.inl (0, 0)))
                1 (i + 3) = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
              have := (mem_windowSet_iff.mp hx).2; rw [hbfs_pair] at this
              split_ifs at this <;> omega
            rw [he]; exact .empty _
        refine ⟨hup, Or.inr fun hlo => ?_⟩
        rw [hstep_eq, Nat.add_sub_cancel] at hlo
        have hlo' : ParamLe (splitCocktail (b + 1) a) 1 true true U (splitCocktailBfsStar b a) := hlo
        have hval_pos : ¬ splitCocktailBfsStar b a = 0 ∨ False := by
          by_cases h0 : splitCocktailBfsStar b a = 0
          · rw [h0] at hlo'; exact absurd hlo' (ParamLe.not_zero_of_connected_not_clique hconn hncl)
          · exact Or.inl h0
        have hbpos : 1 ≤ splitCocktailBfsStar b a := by rcases hval_pos with h | h <;> [omega; exact h.elim]
        have hinv := (paramVal_conn_not_clique_le_succ_iff (ℓ := 1) (st := true) (bfs := true)
            hconn hncl (splitCocktailBfsStar b a - 1)).mp
          (by have hv := paramLe_iff_paramVal_le.mp hlo'; omega)
        rcases hinv with ⟨r, _, hsub⟩ | ⟨layer, _, _, hbfs, hw⟩
        · rw [← paramLe_iff_paramVal_le] at hsub
          rcases r with ⟨j, s⟩ | y
          · have h' := (splitCocktail_erase_inl_paramLe j s).mp hsub
            rcases (ih (2 * b + (a + 1)) (by omega) b (a + 1) rfl).2 with h0 | hnot
            · unfold splitCocktailBfsStar at h0 hbpos; split_ifs at h0 hbpos <;> omega
            · exact hnot (h'.mono_k (by unfold splitCocktailBfsStar at *; split_ifs at * <;> omega))
          · cases a with
            | zero => exact y.elim0
            | succ a =>
              have h' := (splitCocktail_erase_inr_paramLe y).mp hsub
              rcases (ih (2 * (b + 1) + a) (by omega) (b + 1) a rfl).2 with h0 | hnot
              · unfold splitCocktailBfsStar at h0 hbpos; split_ifs at h0 hbpos <;> omega
              · exact hnot (h'.mono_k (by unfold splitCocktailBfsStar at *; split_ifs at * <;> omega))
        · obtain ⟨r, _, hreq⟩ := hbfs rfl
          have hw1 := (paramLe_iff_paramVal_le.mpr (hw 1))
          rw [windowSet_congr (fun v hv => hreq v hv)] at hw1
          rcases r with ⟨j, s⟩ | y
          · rw [hbfs_win1] at hw1
            have h' := (splitCocktail_erase_pair_paramLe j).mp hw1
            rcases (ih (2 * b + a) (by omega) b a rfl).2 with h0 | hnot
            · omega
            · exact hnot h'
          · cases a with
            | zero => exact y.elim0
            | succ a =>
              have hwin_y : windowSet U
                  (bfsLayerOn (splitCocktail (b + 1) (a + 1)) U (.inr y)) 1 1 =
                  U.erase (.inr y) := by
                ext x; simp only [mem_windowSet_iff, U, Finset.mem_univ, true_and,
                  Finset.mem_erase, and_true]
                by_cases hxy : x = .inr y
                · subst hxy; simp [bfsLayerOn_self]
                · have hp := bfsLayerOn_pos hconn (Finset.mem_univ (.inr y))
                    (Finset.mem_univ x) hxy
                  have hl : bfsLayerOn (splitCocktail (b + 1) (a + 1)) U (.inr y) x ≤ 1 := by
                    rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
                    have ha' : ((splitCocktail (b + 1) (a + 1)).induce (U : Set _)).Adj
                        ⟨.inr y, Finset.mem_univ _⟩ ⟨x, Finset.mem_univ _⟩ :=
                      ⟨Ne.symm hxy, by rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h⟩
                    exact SimpleGraph.dist_le (Walk.cons ha' .nil)
                  dsimp only [U] at hp hl
                  exact iff_of_true ⟨by omega, by omega⟩ hxy
              rw [hwin_y] at hw1
              have h' := (splitCocktail_erase_inr_paramLe y).mp hw1
              rcases (ih (2 * (b + 1) + a) (by omega) (b + 1) a rfl).2 with h0 | hnot
              · unfold splitCocktailBfsStar at h0 hbpos; split_ifs at h0 hbpos <;> omega
              · exact hnot (h'.mono_k (by unfold splitCocktailBfsStar at *; split_ifs at * <;> omega))

theorem splitCocktail_layStar_one_eq {m : ℕ} (hm : 1 ≤ m) :
    layStarEq (splitCocktail m 1) 1 1 := by
  let U : Finset (SplitCocktailVert m 1) := Finset.univ
  have hncl : ¬ IsCliqueOn (splitCocktail m 1) U := fun h =>
    (h (.inl (⟨0, hm⟩, 0)) (Finset.mem_univ _) (.inl (⟨0, hm⟩, 1)) (Finset.mem_univ _)
      (by intro e; simp at e)).2 ⟨⟨0, hm⟩, Or.inl ⟨rfl, rfl⟩⟩
  have : Nonempty (U : Set (SplitCocktailVert m 1)) := ⟨⟨.inr 0, Finset.mem_univ _⟩⟩
  have hconn : ((splitCocktail m 1).induce (U : Set _)).Connected := by
    have h0 : ∀ x : SplitCocktailVert m 1,
        ((splitCocktail m 1).induce (U : Set _)).Reachable
          ⟨x, Finset.mem_univ _⟩ ⟨.inr 0, Finset.mem_univ _⟩ := fun x => by
      by_cases hx : x = .inr 0
      · subst hx; exact Reachable.refl _
      · exact Adj.reachable (show (splitCocktail m 1).Adj x (.inr 0) from
          ⟨hx, by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h⟩)
    exact Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => (h0 u).trans (h0 v).symm
  let layer : SplitCocktailVert m 1 → ℕ
    | .inl (_, t) => t.val
    | .inr _ => 0
  refine ⟨ParamLe.lay hconn hncl layer
    (fun u _ v _ _ => by rcases u with ⟨_, t⟩ | _ <;> rcases v with ⟨_, s⟩ | _ <;>
      simp [layer] <;> omega)
    (fun i => Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => by
      by_cases hi : i = 0
      · subst hi
        have hm' : (Sum.inl (⟨0, hm⟩, 1) : SplitCocktailVert m 1) ∈ windowSet U layer 1 0 :=
          heq ▸ Finset.mem_univ _
        have := (mem_windowSet_iff.mp hm').2; simp [layer] at this
      · have hm' : (Sum.inr 0 : SplitCocktailVert m 1) ∈ windowSet U layer 1 i :=
          heq ▸ Finset.mem_univ _
        have := (mem_windowSet_iff.mp hm').2; simp [layer] at this; omega))
    (by simp) fun i => ?_,
    Or.inr (ParamLe.not_zero_of_connected_not_clique hconn hncl)⟩
  rcases (windowSet U layer 1 i).eq_empty_or_nonempty with he | hne
  · rw [he]; exact .empty 0
  · refine ParamLe.clique (G := splitCocktail m 1) hne (fun u hu v hv huv => ⟨huv, ?_⟩) (by simp)
    have hlu := (mem_windowSet_iff.mp hu).2; have hlv := (mem_windowSet_iff.mp hv).2
    rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [layer] at hlu hlv <;> omega

end SplitCocktail

/-! ### 4. Blowup `(K_a ⊔ K_c) ∨ K_b` of `P_3` (`p3Blowup a b c`) -/

section P3Blowup

/-- Vertex type of `(K_a ⊔ K_c) ∨ K_b`. -/
abbrev P3BlowupVert (a b c : ℕ) := Fin a ⊕ Fin b ⊕ Fin c

def p3Part {a b c : ℕ} : P3BlowupVert a b c → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- Chordal interval blowup `P_3[K_a, K_b, K_c] = (K_a ⊔ K_c) ∨ K_b` (reused in Module 7, `IteratedLayeringDensityAndExtremal.lean`). -/
def p3Blowup (a b c : ℕ) : SimpleGraph (P3BlowupVert a b c) where
  Adj u v := u ≠ v ∧ p3Part u ≤ p3Part v + 1 ∧ p3Part v ≤ p3Part u + 1
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private theorem p3Blowup_erase0 {a b c k : ℕ} (x : Fin (a + 1)) :
    ParamLe (p3Blowup (a + 1) b c) 2 true true (Finset.univ.erase (.inl x)) k ↔
    ParamLe (p3Blowup a b c) 2 true true Finset.univ k := by
  let fn : P3BlowupVert a b c → P3BlowupVert (a + 1) b c
    | .inl i => .inl (x.succAbove i)
    | .inr y => .inr y
  have hinj : Function.Injective fn := by
    rintro (i | y) (j | z) h <;> dsimp [fn] at h <;> simp at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr h
  let f : p3Blowup a b c ↪g p3Blowup (a + 1) b c :=
    ⟨⟨fn, hinj⟩, by
      rintro (i | y | z) (i' | y' | z') <;>
        simp [fn, p3Blowup, p3Part, x.succAbove_right_injective.eq_iff]⟩
  have hmap : Finset.univ.map ⟨f, f.injective⟩ = Finset.univ.erase (.inl x) := by
    ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨(i | y), rfl⟩
      · change fn (.inl i) ≠ .inl x; simp [fn, x.succAbove_ne]
      · change fn (.inr y) ≠ .inl x; simp [fn]
    · intro hne; rcases v with i | y
      · have hi : i ≠ x := fun h => hne (congrArg Sum.inl h)
        refine ⟨.inl (finDrop x i hi), ?_⟩
        change fn (.inl (finDrop x i hi)) = .inl i; simp [fn, succAbove_finDrop]
      · exact ⟨.inr y, rfl⟩
  exact (hmap ▸ paramLe_iff_of_emb f Finset.univ k).symm

private theorem p3Blowup_erase1 {a b c k : ℕ} (x : Fin (b + 1)) :
    ParamLe (p3Blowup a (b + 1) c) 2 true true (Finset.univ.erase (.inr (.inl x))) k ↔
    ParamLe (p3Blowup a b c) 2 true true Finset.univ k := by
  let fn : P3BlowupVert a b c → P3BlowupVert a (b + 1) c
    | .inl i => .inl i
    | .inr (.inl j) => .inr (.inl (x.succAbove j))
    | .inr (.inr z) => .inr (.inr z)
  have hinj : Function.Injective fn := by
    rintro (i | j | z) (i' | j' | z') h <;> dsimp [fn] at h <;> simp at h
    · exact congrArg Sum.inl h
    · exact congrArg (fun t => Sum.inr (Sum.inl t)) h
    · exact congrArg (fun t => Sum.inr (Sum.inr t)) h
  let f : p3Blowup a b c ↪g p3Blowup a (b + 1) c :=
    ⟨⟨fn, hinj⟩, by
      rintro (i | j | z) (i' | j' | z') <;>
        simp [fn, p3Blowup, p3Part, x.succAbove_right_injective.eq_iff]⟩
  have hmap : Finset.univ.map ⟨f, f.injective⟩ = Finset.univ.erase (.inr (.inl x)) := by
    ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨(i | j | z), rfl⟩
      · change fn (.inl i) ≠ .inr (.inl x); simp [fn]
      · change fn (.inr (.inl j)) ≠ .inr (.inl x); simp [fn, x.succAbove_ne]
      · change fn (.inr (.inr z)) ≠ .inr (.inl x); simp [fn]
    · intro hne; rcases v with i | j | z
      · exact ⟨.inl i, rfl⟩
      · have hj : j ≠ x := fun h => hne (by subst h; rfl)
        refine ⟨.inr (.inl (finDrop x j hj)), ?_⟩
        change fn (.inr (.inl (finDrop x j hj))) = .inr (.inl j); simp [fn, succAbove_finDrop]
      · exact ⟨.inr (.inr z), rfl⟩
  exact (hmap ▸ paramLe_iff_of_emb f Finset.univ k).symm

private theorem p3Blowup_erase2 {a b c k : ℕ} (x : Fin (c + 1)) :
    ParamLe (p3Blowup a b (c + 1)) 2 true true (Finset.univ.erase (.inr (.inr x))) k ↔
    ParamLe (p3Blowup a b c) 2 true true Finset.univ k := by
  let fn : P3BlowupVert a b c → P3BlowupVert a b (c + 1)
    | .inl i => .inl i
    | .inr (.inl j) => .inr (.inl j)
    | .inr (.inr z) => .inr (.inr (x.succAbove z))
  have hinj : Function.Injective fn := by
    rintro (i | j | z) (i' | j' | z') h <;> dsimp [fn] at h <;> simp at h
    · exact congrArg Sum.inl h
    · exact congrArg (fun t => Sum.inr (Sum.inl t)) h
    · exact congrArg (fun t => Sum.inr (Sum.inr t)) h
  let f : p3Blowup a b c ↪g p3Blowup a b (c + 1) :=
    ⟨⟨fn, hinj⟩, by
      rintro (i | j | z) (i' | j' | z') <;>
        simp [fn, p3Blowup, p3Part, x.succAbove_right_injective.eq_iff]⟩
  have hmap : Finset.univ.map ⟨f, f.injective⟩ = Finset.univ.erase (.inr (.inr x)) := by
    ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨(i | j | z), rfl⟩
      · change fn (.inl i) ≠ .inr (.inr x); simp [fn]
      · change fn (.inr (.inl j)) ≠ .inr (.inr x); simp [fn]
      · change fn (.inr (.inr z)) ≠ .inr (.inr x); simp [fn, x.succAbove_ne]
    · intro hne; rcases v with i | j | z
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr (.inl j), rfl⟩
      · have hz : z ≠ x := fun h => hne (by subst h; rfl)
        refine ⟨.inr (.inr (finDrop x z hz)), ?_⟩
        change fn (.inr (.inr (finDrop x z hz))) = .inr (.inr z); simp [fn, succAbove_finDrop]
  exact (hmap ▸ paramLe_iff_of_emb f Finset.univ k).symm

private theorem p3Blowup_zero_no_cross {a c : ℕ} {x y : P3BlowupVert a 0 c}
    (w : (p3Blowup a 0 c).Walk x y) : p3Part x = 0 → p3Part y = 0 := by
  induction w with
  | nil => exact id
  | @cons _ b _ ha _ ih =>
    intro hx; refine ih ?_
    rcases b with _ | j0 | _
    · rfl
    · exact j0.elim0
    · have := ha.2.2; simp [p3Part] at this hx; omega

theorem p3Blowup_bfsStarEq : ∀ (a b c : ℕ),
    bfsStarEq (p3Blowup a b c) 2 (min a (min b c)) := by
  intro a b c
  induction hn : a + b + c using Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
    by_cases hz : a = 0 ∨ b = 0 ∨ c = 0
    · have hm0 : min a (min b c) = 0 := by rcases hz with rfl | rfl | rfl <;> simp
      rw [hm0]; refine ⟨paramLe_star_zero_iff.mpr fun C u hu v hv huv => ⟨huv, ?_⟩, Or.inl rfl⟩
      rcases u with i | j | z <;> rcases v with i' | j' | z' <;> simp [p3Part]
      · rcases hz with rfl | rfl | rfl
        · exact i.elim0
        · obtain ⟨p⟩ := (compFinset_connected _ _ C) ⟨.inl i, hu⟩ ⟨.inr (.inr z'), hv⟩
          have := p3Blowup_zero_no_cross (p.map ⟨Subtype.val, fun h => h⟩) rfl
          simp [p3Part] at this
        · exact z'.elim0
      · rcases hz with rfl | rfl | rfl
        · exact i'.elim0
        · obtain ⟨p⟩ := (compFinset_connected _ _ C) ⟨.inl i', hv⟩ ⟨.inr (.inr z), hu⟩
          have := p3Blowup_zero_no_cross (p.map ⟨Subtype.val, fun h => h⟩) rfl
          simp [p3Part] at this
        · exact z.elim0
    · push Not at hz
      cases a with
      | zero => omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          cases c with
          | zero => omega
          | succ c =>
            let U : Finset (P3BlowupVert (a + 1) (b + 1) (c + 1)) := Finset.univ
            have : Nonempty (U : Set (P3BlowupVert (a + 1) (b + 1) (c + 1))) :=
              ⟨⟨.inr (.inl 0), Finset.mem_univ _⟩⟩
            have hconn : ((p3Blowup (a + 1) (b + 1) (c + 1)).induce (U : Set _)).Connected := by
              have hmid : ∀ x, ((p3Blowup (a + 1) (b + 1) (c + 1)).induce (U : Set _)).Reachable
                  ⟨x, Finset.mem_univ _⟩ ⟨.inr (.inl 0), Finset.mem_univ _⟩ := fun x => by
                by_cases hx : x = .inr (.inl 0)
                · subst hx; exact Reachable.refl _
                · exact Adj.reachable (show (p3Blowup (a + 1) (b + 1) (c + 1)).Adj x (.inr (.inl 0))
                    from ⟨hx, by rcases x with _ | _ | _ <;> simp [p3Part]⟩)
              exact Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => (hmid u).trans (hmid v).symm
            have hncl : ¬ IsCliqueOn (p3Blowup (a + 1) (b + 1) (c + 1)) U := fun h => by
              have := (h (.inl 0) (Finset.mem_univ _) (.inr (.inr 0)) (Finset.mem_univ _)
                (by intro e; cases e)).2.2
              simp [p3Part] at this
            have hm_eq : min (a + 1) (min (b + 1) (c + 1)) = min a (min b c) + 1 := by omega
            have hup : bfsStarLe (p3Blowup (a + 1) (b + 1) (c + 1)) 2
                (min (a + 1) (min (b + 1) (c + 1))) := by
              rw [hm_eq]
              by_cases hmin : a ≤ b ∧ a ≤ c
              · refine ParamLe.del hconn hncl (.inl 0) (Finset.mem_univ _) ?_
                exact (p3Blowup_erase0 0).mpr
                  ((ih (a + (b + 1) + (c + 1)) (by omega) a (b + 1) (c + 1) rfl).1.mono_k (by omega))
              · by_cases hbc : b ≤ c
                · refine ParamLe.del hconn hncl (.inr (.inl 0)) (Finset.mem_univ _) ?_
                  exact (p3Blowup_erase1 0).mpr
                    ((ih ((a + 1) + b + (c + 1)) (by omega) (a + 1) b (c + 1) rfl).1.mono_k (by omega))
                · refine ParamLe.del hconn hncl (.inr (.inr 0)) (Finset.mem_univ _) ?_
                  exact (p3Blowup_erase2 0).mpr
                    ((ih ((a + 1) + (b + 1) + c) (by omega) (a + 1) (b + 1) c rfl).1.mono_k (by omega))
            refine ⟨hup, Or.inr fun hlo => ?_⟩
            rw [hm_eq, Nat.add_sub_cancel] at hlo
            have hlo' : ParamLe (p3Blowup (a + 1) (b + 1) (c + 1)) 2 true true U
                (min a (min b c)) := hlo
            have hpos : 1 ≤ min a (min b c) := by
              by_contra h0
              have : min a (min b c) = 0 := by omega
              rw [this] at hlo'
              exact ParamLe.not_zero_of_connected_not_clique hconn hncl hlo'
            have hinv := (paramVal_conn_not_clique_le_succ_iff (ℓ := 2) (st := true) (bfs := true)
                hconn hncl (min a (min b c) - 1)).mp
              (by have hv := paramLe_iff_paramVal_le.mp hlo'; omega)
            rcases hinv with ⟨r, _, hsub⟩ | ⟨layer, _, hprop, hbfs, hw⟩
            · rw [← paramLe_iff_paramVal_le] at hsub
              rcases r with i | j | z
              · have h' := (p3Blowup_erase0 i).mp hsub
                rcases (ih (a + (b + 1) + (c + 1)) (by omega) a (b + 1) (c + 1) rfl).2 with h0 | hnot
                · omega
                · exact hnot (h'.mono_k (by omega))
              · have h' := (p3Blowup_erase1 j).mp hsub
                rcases (ih ((a + 1) + b + (c + 1)) (by omega) (a + 1) b (c + 1) rfl).2 with h0 | hnot
                · omega
                · exact hnot (h'.mono_k (by omega))
              · have h' := (p3Blowup_erase2 z).mp hsub
                rcases (ih ((a + 1) + (b + 1) + c) (by omega) (a + 1) (b + 1) c rfl).2 with h0 | hnot
                · omega
                · exact hnot (h'.mono_k (by omega))
            · obtain ⟨r, _, hreq⟩ := hbfs rfl
              have hwin_le2 : ∀ x : P3BlowupVert (a + 1) (b + 1) (c + 1),
                  bfsLayerOn (p3Blowup (a + 1) (b + 1) (c + 1)) U r x ≤ 2 := fun x => by
                rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
                let mid : (U : Set (P3BlowupVert (a + 1) (b + 1) (c + 1))) :=
                  ⟨Sum.inr (Sum.inl 0), Finset.mem_univ _⟩
                by_cases hr1 : r = .inr (.inl 0)
                · subst hr1; by_cases hx : x = .inr (.inl 0)
                  · subst hx; simp
                  · have ha' : ((p3Blowup (a + 1) (b + 1) (c + 1)).induce (U : Set _)).Adj
                        mid ⟨x, Finset.mem_univ _⟩ :=
                      ⟨Ne.symm hx, by rcases x with _ | _ | _ <;> simp [mid, p3Part]⟩
                    have hd := SimpleGraph.dist_le (Walk.cons ha' .nil)
                    simp only [Walk.length_cons, Walk.length_nil, zero_add] at hd
                    exact hd.trans (by omega)
                · by_cases hx : x = .inr (.inl 0)
                  · subst hx
                    have ha' : ((p3Blowup (a + 1) (b + 1) (c + 1)).induce (U : Set _)).Adj
                        ⟨r, Finset.mem_univ _⟩ mid :=
                      ⟨hr1, by rcases r with _ | _ | _ <;> simp [mid, p3Part]⟩
                    have hd := SimpleGraph.dist_le (Walk.cons ha' .nil)
                    simp only [Walk.length_cons, Walk.length_nil, zero_add] at hd
                    exact hd.trans (by omega)
                  · have h1 : ((p3Blowup (a + 1) (b + 1) (c + 1)).induce (U : Set _)).Adj
                        ⟨r, Finset.mem_univ _⟩ mid :=
                      ⟨hr1, by rcases r with _ | _ | _ <;> simp [mid, p3Part]⟩
                    have h2 : ((p3Blowup (a + 1) (b + 1) (c + 1)).induce (U : Set _)).Adj
                        mid ⟨x, Finset.mem_univ _⟩ :=
                      ⟨Ne.symm hx, by rcases x with _ | _ | _ <;> simp [mid, p3Part]⟩
                    exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
              have hweq : windowSet U layer 2 1 = U.erase r := by
                ext x; simp only [mem_windowSet_iff, U, Finset.mem_univ, true_and,
                  Finset.mem_erase, and_true, hreq x (Finset.mem_univ _)]
                by_cases hx : x = r
                · subst hx
                  change (1 ≤ bfsLayerOn (p3Blowup (a + 1) (b + 1) (c + 1)) U x x ∧
                    bfsLayerOn (p3Blowup (a + 1) (b + 1) (c + 1)) U x x < 3) ↔ x ≠ x
                  rw [bfsLayerOn_self (Finset.mem_univ _)]; simp
                · have hp := bfsLayerOn_pos hconn (Finset.mem_univ r) (Finset.mem_univ x) hx
                  have hl := hwin_le2 x
                  dsimp only [U] at hp hl
                  exact iff_of_true ⟨by omega, by omega⟩ hx
              have hw1 := paramLe_iff_paramVal_le.mpr (hw 1)
              rw [hweq] at hw1
              rcases r with i | j | z
              · have h' := (p3Blowup_erase0 i).mp hw1
                rcases (ih (a + (b + 1) + (c + 1)) (by omega) a (b + 1) (c + 1) rfl).2 with h0 | hnot
                · omega
                · exact hnot (h'.mono_k (by omega))
              · have hall : windowSet U layer 2 0 = U := by
                  ext x; simp only [mem_windowSet_iff, U, Finset.mem_univ, true_and, iff_true,
                    hreq x (Finset.mem_univ _)]
                  refine ⟨Nat.zero_le _, ?_⟩
                  by_cases hx : x = .inr (.inl j)
                  · subst hx; simp [bfsLayerOn_self]
                  · rw [bfsLayerOn_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]
                    have ha' : ((p3Blowup (a + 1) (b + 1) (c + 1)).induce (U : Set _)).Adj
                        ⟨.inr (.inl j), Finset.mem_univ _⟩ ⟨x, Finset.mem_univ _⟩ :=
                      ⟨Ne.symm hx, by rcases x with _ | _ | _ <;> simp [p3Part]⟩
                    have hd := SimpleGraph.dist_le (Walk.cons ha' .nil)
                    simp only [Walk.length_cons, Walk.length_nil, zero_add] at hd
                    dsimp only [U] at hd; omega
                have := hprop 0; rw [hall] at this; omega
              · have h' := (p3Blowup_erase2 z).mp hw1
                rcases (ih ((a + 1) + (b + 1) + c) (by omega) (a + 1) (b + 1) c rfl).2 with h0 | hnot
                · omega
                · exact hnot (h'.mono_k (by omega))

theorem p3Blowup_layStar_two_eq {k : ℕ} (hk : 1 ≤ k) :
    layStarEq (p3Blowup k k k) 2 1 := by
  let U : Finset (P3BlowupVert k k k) := Finset.univ
  have hncl : ¬ IsCliqueOn (p3Blowup k k k) U := fun h => by
    have := (h (.inl ⟨0, hk⟩) (Finset.mem_univ _) (.inr (.inr ⟨0, hk⟩)) (Finset.mem_univ _)
      (by intro e; cases e)).2.2
    simp [p3Part] at this
  have : Nonempty (U : Set (P3BlowupVert k k k)) := ⟨⟨.inr (.inl ⟨0, hk⟩), Finset.mem_univ _⟩⟩
  have hconn : ((p3Blowup k k k).induce (U : Set _)).Connected := by
    have hm : ∀ x, ((p3Blowup k k k).induce (U : Set _)).Reachable
        ⟨x, Finset.mem_univ _⟩ ⟨.inr (.inl ⟨0, hk⟩), Finset.mem_univ _⟩ := fun x => by
      by_cases hx : x = .inr (.inl ⟨0, hk⟩)
      · subst hx; exact Reachable.refl _
      · exact Adj.reachable (show (p3Blowup k k k).Adj x (.inr (.inl ⟨0, hk⟩)) from
          ⟨hx, by rcases x with _ | _ | _ <;> simp [p3Part]⟩)
    exact Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => (hm u).trans (hm v).symm
  refine ⟨ParamLe.lay hconn hncl p3Part (fun _ _ _ _ h => h.2)
    (fun i => Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => by
      by_cases hi : i = 0
      · subst hi
        have hm' : (Sum.inr (Sum.inr ⟨0, hk⟩) : P3BlowupVert k k k) ∈ windowSet U p3Part 2 0 :=
          heq ▸ Finset.mem_univ _
        have := (mem_windowSet_iff.mp hm').2; simp [p3Part] at this
      · have hm' : (Sum.inl ⟨0, hk⟩ : P3BlowupVert k k k) ∈ windowSet U p3Part 2 i :=
          heq ▸ Finset.mem_univ _
        have := (mem_windowSet_iff.mp hm').2; simp [p3Part] at this; omega))
    (by simp) fun i => ?_,
    Or.inr (ParamLe.not_zero_of_connected_not_clique hconn hncl)⟩
  rcases (windowSet U p3Part 2 i).eq_empty_or_nonempty with he | hne
  · rw [he]; exact .empty 0
  · refine ParamLe.clique (G := p3Blowup k k k) hne (fun u hu v hv huv => ⟨huv, ?_⟩) (by simp)
    have hlu := (mem_windowSet_iff.mp hu).2; have hlv := (mem_windowSet_iff.mp hv).2
    omega

end P3Blowup

end IteratedLayerings
