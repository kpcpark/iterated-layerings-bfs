import IteratedLayerings.IteratedLayeringSeparation
import IteratedLayerings.IteratedLayeringPlanarWitnesses

/-!
# Iterated Layerings — Odd Clique Models, Treewidth & Planar Witnesses (Main Theorem 3)

This module proves `MainTheorem3Spec` from `IteratedLayeringStatement.lean`, resolving:
- **Table 2 (`tab:layered`, row `odd-K_t-minor-free`, `[IKLMMNSW26]`):** Both open `?`
  entries are determined exactly (`bfs*_1 = t - 2` for `t ≥ 3`, `bfs_1 = t - 1` for
  `t ≥ 2`), and `lay_1` is tightened from `O(t)` to exact `t - 1` (`t ≥ 2`).
- **Exact `bfs*_1` tightenings:** `K_t`-minor-free (`t - 2`), `treewidth k` (`k`), and
  `K_5`-minor-free (`≤ 3`, covering all planar graphs via Wagner's theorem in prose).
- **Exact `ℤ × ℤ` straight-line planar lower-bound witnesses:** `T_3` (27 vertices,
  `tw ≤ 3`, `¬ HasCliqueModel T_3 5`, `bfs*_1 = 3, bfs_1 = 4`) and the octahedral Kleetope
  `Kleetope(oct)` (14 vertices, 36 edges, `bfs*_1 = 3, bfs_1 = 4`).

### Explicit Prior-Art Attribution (`[KWY26]`)
All three upper-bound ingredients for `had_rd` and `odd-K_t`-minor-free graphs follow and
explicitly credit Kawarabayashi, Wood, and Yip (`arXiv:2611.11205v2`, Nov 2026):
1. `redDom_bfs_lift`: parity-`2`-colored BFS spanning tree prepending
   `had_rd(G[L_i]) ≤ had_rd(G) - 1` (**[KWY26], Section 5, Proposition 22**).
2. `oddClique_singleton_align` & `oddClique_bfs_lift`: singleton-color alignment in odd clique models
   (**[KWY26], footnotes 3 and 5**).
3. `hasRedDomCliqueModel_three_of_not_bipartite`: odd-cycle bipartite characterization
   `had_rd(G) ≤ 2 ↔ had_od(G) ≤ 2 ↔ G` bipartite (**[KWY26], footnote 4**).
-/

namespace IteratedLayerings

open Finset SimpleGraph

/-! ### 1. Model Hierarchy Coercions, Monotonicity & Base Characterizations -/

section ModelHierarchy

/-- Hierarchy of clique-model predicates (`HasRedDomCliqueModel → HasOddDomCliqueModel →
    HasOddCliqueModel / HasDomCliqueModel → HasCliqueModel`). -/
theorem cliqueModel_hierarchy {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    (HasRedDomCliqueModel G t → HasOddDomCliqueModel G t) ∧
    (HasOddDomCliqueModel G t → HasOddCliqueModel G t) ∧
    (HasOddDomCliqueModel G t → HasDomCliqueModel G t) ∧
    (HasOddCliqueModel G t → HasCliqueModel G t) ∧
    (HasDomCliqueModel G t → HasCliqueModel G t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨T, σ, htree, hdisj, hbich, hred, hdom⟩
    refine ⟨T, σ, htree, hdisj, hbich, fun α β hne => ?_,
      fun α β hlt v hv => let ⟨u, hu, _, ha⟩ := hdom α β hlt v hv; ⟨u, hu, ha⟩⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨v, hv, hvr⟩ := hred β
      obtain ⟨u, hu, hur, ha⟩ := hdom α β hlt v hv
      exact ⟨u, hu, v, hv, ha, hur.trans hvr.symm⟩
    · obtain ⟨u, hu, hur⟩ := hred α
      obtain ⟨v, hv, hvr, ha⟩ := hdom β α hgt u hu
      exact ⟨u, hu, v, hv, ha.symm, hur.trans hvr.symm⟩
  · rintro ⟨T, σ, h1, h2, h3, h4, _⟩; exact ⟨T, σ, h1, h2, h3, h4⟩
  · rintro ⟨T, _, h1, h2, _, _, h5⟩; exact ⟨T, h1, h2, h5⟩
  · rintro ⟨T, _, h1, h2, _, h4⟩
    exact ⟨T, h1, h2, fun α β hne =>
      let ⟨u, hu, v, hv, ha, _⟩ := h4 α β hne; ⟨u, hu, v, hv, ha⟩⟩
  · rintro ⟨T, h1, h2, hdom⟩
    refine ⟨T, h1, h2, fun α β hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨v, hv⟩ := (h1 β).1
      obtain ⟨u, hu, ha⟩ := hdom α β hlt v hv; exact ⟨u, hu, v, hv, ha⟩
    · obtain ⟨u, hu⟩ := (h1 α).1
      obtain ⟨v, hv, ha⟩ := hdom β α hgt u hu; exact ⟨u, hu, v, hv, ha.symm⟩

/-- A `1`-vertex subgraph `{v}` with no edges is a nonempty tree. -/
def singletonSubgraph {V : Type*} (G : SimpleGraph V) (v : V) : G.Subgraph where
  verts := {v}
  Adj _ _ := False
  adj_sub h := h.elim
  edge_vert h := h.elim
  symm := ⟨fun _ _ h => h⟩

theorem singletonSubgraph_isTree {V : Type*} (G : SimpleGraph V) (v : V) :
    (singletonSubgraph G v).verts.Nonempty ∧ (singletonSubgraph G v).coe.IsTree := by
  refine ⟨⟨v, rfl⟩, ?_, ?_⟩
  · have : Nonempty (singletonSubgraph G v).verts := ⟨⟨v, rfl⟩⟩
    exact Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      have : a = b := ha.trans hb.symm; subst this; exact Reachable.refl _
  · intro _ c hc
    cases c with
    | nil => exact absurd hc.three_le_length (by simp)
    | cons h _ => exact h

/-- Lift a subgraph along an injective graph homomorphism `f : H →g G`, preserving `IsTree`. -/
def mapSubgraph {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (S : H.Subgraph) : G.Subgraph where
  verts := f '' S.verts
  Adj x y := ∃ a b, S.Adj a b ∧ f a = x ∧ f b = y
  adj_sub := by rintro _ _ ⟨a, b, hab, rfl, rfl⟩; exact f.map_rel (S.adj_sub hab)
  edge_vert := by rintro _ _ ⟨a, b, hab, rfl, rfl⟩; exact ⟨a, S.edge_vert hab, rfl⟩
  symm := ⟨fun _ _ ⟨a, b, hab, hx, hy⟩ => ⟨b, a, S.symm.symm _ _ hab, hy, hx⟩⟩

theorem mapSubgraph_isTree {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (S : H.Subgraph) (hS : S.coe.IsTree) :
    (mapSubgraph f S).coe.IsTree := by
  classical
  let e : S.coe ≃g (mapSubgraph f S).coe :=
    { toFun := fun ⟨a, ha⟩ => ⟨f a, ⟨a, ha, rfl⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
      left_inv := fun ⟨a, ha⟩ => Subtype.ext
        (hf (Classical.choose_spec (show f a ∈ f '' S.verts from ⟨a, ha, rfl⟩)).2)
      right_inv := fun ⟨_, hx⟩ => Subtype.ext (Classical.choose_spec hx).2
      map_rel_iff' := by
        rintro ⟨a, _⟩ ⟨b, _⟩; constructor
        · rintro ⟨a', b', hab, h1, h2⟩
          change S.Adj a b
          have ha' : a' = a := hf h1; have hb' : b' = b := hf h2
          subst ha' hb'; exact hab
        · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ }
  refine ⟨connected_of_iso e hS.1, fun _ c hc => ?_⟩
  exact hS.2 (c.map e.symm.toHom) (hc.map e.symm.injective)

/-- Lift `HasRedDomCliqueModel` along an injective graph homomorphism `f : H →g G`. -/
theorem hasRedDomCliqueModel_of_hom {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {t : ℕ}
    (h : HasRedDomCliqueModel H t) : HasRedDomCliqueModel G t := by
  classical
  obtain ⟨T, σ, htree, hdisj, hbich, hred, hdom⟩ := h
  let σ' : W → Bool := fun w =>
    if hw : ∃ u : V, f u = w then σ (Classical.choose hw) else false
  have hσ' : ∀ u : V, σ' (f u) = σ u := fun u => by
    have hex : ∃ a : V, f a = f u := ⟨u, rfl⟩
    simp only [σ', hex, ↓reduceDIte]
    exact congrArg σ (hf (Classical.choose_spec hex))
  refine ⟨fun α => mapSubgraph f (T α), σ',
    fun α => ⟨(htree α).1.image f, mapSubgraph_isTree f hf (T α) (htree α).2⟩,
    fun α β hne => Set.disjoint_image_of_injective hf (hdisj α β hne),
    fun α _ _ ⟨a, b, hab, ha, hb⟩ => by rw [← ha, ← hb, hσ', hσ']; exact hbich α a b hab,
    fun α => let ⟨v, hv, hvr⟩ := hred α; ⟨f v, ⟨v, hv, rfl⟩, by rwa [hσ']⟩,
    fun α β hlt x hx => by
      rcases hx with ⟨v, hv, rfl⟩
      obtain ⟨u, hu, hur, ha⟩ := hdom α β hlt v hv
      exact ⟨f u, ⟨u, hu, rfl⟩, by rwa [hσ'], f.map_rel ha⟩⟩

/-- Lift `HasOddCliqueModel` along an injective graph homomorphism `f : H →g G`. -/
theorem hasOddCliqueModel_of_hom {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {t : ℕ}
    (h : HasOddCliqueModel H t) : HasOddCliqueModel G t := by
  classical
  obtain ⟨T, σ, htree, hdisj, hbich, hlink⟩ := h
  let σ' : W → Bool := fun w =>
    if hw : ∃ u : V, f u = w then σ (Classical.choose hw) else false
  have hσ' : ∀ u : V, σ' (f u) = σ u := fun u => by
    have hex : ∃ a : V, f a = f u := ⟨u, rfl⟩
    simp only [σ', hex, ↓reduceDIte]
    exact congrArg σ (hf (Classical.choose_spec hex))
  refine ⟨fun α => mapSubgraph f (T α), σ',
    fun α => ⟨(htree α).1.image f, mapSubgraph_isTree f hf (T α) (htree α).2⟩,
    fun α β hne => Set.disjoint_image_of_injective hf (hdisj α β hne),
    fun α _ _ ⟨a, b, hab, ha, hb⟩ => by rw [← ha, ← hb, hσ', hσ']; exact hbich α a b hab,
    fun α β hne => by
      obtain ⟨u, hu, v, hv, ha, heq⟩ := hlink α β hne
      exact ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, f.map_rel ha, by rwa [hσ', hσ']⟩⟩

/-- Lift `HasCliqueModel` along an injective graph homomorphism. -/
theorem hasCliqueModel_of_hom {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {t : ℕ}
    (h : HasCliqueModel H t) : HasCliqueModel G t := by
  obtain ⟨T, htree, hdisj, hlink⟩ := h
  refine ⟨fun α => mapSubgraph f (T α),
    fun α => ⟨(htree α).1.image f, mapSubgraph_isTree f hf (T α) (htree α).2⟩,
    fun α β hne => Set.disjoint_image_of_injective hf (hdisj α β hne),
    fun α β hne => let ⟨u, hu, v, hv, ha⟩ := hlink α β hne
      ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, f.map_rel ha⟩⟩

/-- Monotonicity in `t`: an odd `K_t`-model contains an odd `K_s`-model for `s ≤ t`. -/
theorem hasOddCliqueModel_mono {V : Type*} {G : SimpleGraph V} {s t : ℕ} (hst : s ≤ t)
    (h : HasOddCliqueModel G t) : HasOddCliqueModel G s := by
  obtain ⟨T, σ, h1, h2, h3, h4⟩ := h
  let inc : Fin s → Fin t := Fin.castLE hst
  have hinj : Function.Injective inc := Fin.castLE_injective hst
  exact ⟨fun α => T (inc α), σ, fun α => h1 (inc α),
    fun α β hne => h2 _ _ (hinj.ne hne), fun α => h3 (inc α),
    fun α β hne => h4 _ _ (hinj.ne hne)⟩

/-- No graph on `< t` vertices admits a `K_t`-model. -/
theorem not_hasCliqueModel_of_card_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (hcard : Fintype.card V < t) : ¬ HasCliqueModel G t := by
  rintro ⟨T, htree, hdisj, _⟩
  choose f hf using fun α => (htree α).1
  have hinj : Function.Injective f := fun α β heq => by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj α β hne) (hf α) (heq ▸ hf β)
  have := Fintype.card_le_of_injective f hinj
  simp at this; omega

/-- Every clique of size `≥ t` contains a red-dominating `K_t`-model. -/
theorem hasRedDomCliqueModel_of_clique {V : Type*} {G : SimpleGraph V} {S : Finset V} {t : ℕ}
    (hcl : IsCliqueOn G S) (ht : t ≤ S.card) : HasRedDomCliqueModel G t := by
  let e : Fin S.card ≃ {x : V // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let g : Fin t → V := fun α => (e (Fin.castLE ht α)).1
  have hg_mem : ∀ α, g α ∈ S := fun α => (e (Fin.castLE ht α)).2
  have hg_inj : Function.Injective g := fun α β h =>
    Fin.castLE_injective ht (e.injective (Subtype.ext h))
  refine ⟨fun α => singletonSubgraph G (g α), fun _ => true,
    fun α => singletonSubgraph_isTree G (g α),
    fun α β hne => by
      rw [Set.disjoint_left]; rintro x hx1 hx2
      exact hne (hg_inj (hx1.symm.trans hx2)),
    fun _ _ _ h => h.elim,
    fun α => ⟨g α, rfl, rfl⟩,
    fun α β hlt x hx => by
      have : x = g β := hx; subst this
      exact ⟨g α, rfl, rfl, hcl _ (hg_mem α) _ (hg_mem β) (hg_inj.ne hlt.ne)⟩⟩

/-- Any bipartite graph is `odd-K_3`-minor-free (`¬ HasOddCliqueModel G 3`). -/
theorem not_hasOddCliqueModel_three_of_bipartite {V : Type*} {G : SimpleGraph V}
    (hb : IsBipartite G) : ¬ HasOddCliqueModel G 3 := by
  obtain ⟨c⟩ := hb
  rintro ⟨T, σ, htree, _, hbich, hlink⟩
  have hconst : ∀ (α : Fin 3) {u v : (T α).verts},
      (T α).coe.Walk u v → (σ u.1 == (c u.1 == 0)) = (σ v.1 == (c v.1 == 0)) := by
    intro α u v w; induction w with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      refine Eq.trans ?_ ih
      have hσ : σ a.1 ≠ σ b.1 := hbich α a.1 b.1 hab
      have hc : c a.1 ≠ c b.1 := c.valid ((T α).adj_sub hab)
      have ha2 : c a.1 = 0 ∨ c a.1 = 1 := by
        have := (c a.1).isLt; rcases (show (c a.1).val = 0 ∨ (c a.1).val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hb2 : c b.1 = 0 ∨ c b.1 = 1 := by
        have := (c b.1).isLt; rcases (show (c b.1).val = 0 ∨ (c b.1).val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      cases h1 : σ a.1 <;> cases h2 : σ b.1 <;> rcases ha2 with hca | hca <;>
        rcases hb2 with hcb | hcb <;> simp_all
  choose r hr using fun α : Fin 3 => (htree α).1
  let par : Fin 3 → Bool := fun α => σ (r α) == (c (r α) == 0)
  have hpar_eq : ∃ α β : Fin 3, α ≠ β ∧ par α = par β := by
    cases h0 : par 0 <;> cases h1 : par 1 <;> cases h2 : par 2
    · exact ⟨0, 1, by decide, by rw [h0, h1]⟩
    · exact ⟨0, 1, by decide, by rw [h0, h1]⟩
    · exact ⟨0, 2, by decide, by rw [h0, h2]⟩
    · exact ⟨1, 2, by decide, by rw [h1, h2]⟩
    · exact ⟨1, 2, by decide, by rw [h1, h2]⟩
    · exact ⟨0, 2, by decide, by rw [h0, h2]⟩
    · exact ⟨0, 1, by decide, by rw [h0, h1]⟩
    · exact ⟨0, 1, by decide, by rw [h0, h1]⟩
  obtain ⟨α, β, hne, hp⟩ := hpar_eq
  obtain ⟨u, hu, v, hv, hadj, hσeq⟩ := hlink α β hne
  obtain ⟨wu⟩ := (htree α).2.1 ⟨r α, hr α⟩ ⟨u, hu⟩
  obtain ⟨wv⟩ := (htree β).2.1 ⟨r β, hr β⟩ ⟨v, hv⟩
  have heq_b : (σ u == (c u == 0)) = (σ v == (c v == 0)) :=
    (hconst α wu).symm.trans (hp.trans (hconst β wv))
  rw [hσeq] at heq_b
  have hcu2 : c u = 0 ∨ c u = 1 := by
    have := (c u).isLt; rcases (show (c u).val = 0 ∨ (c u).val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hcv2 : c v = 0 ∨ c v = 1 := by
    have := (c v).isLt; rcases (show (c v).val = 0 ∨ (c v).val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hcv := c.valid hadj
  cases hs : σ v <;> rcases hcu2 with h1 | h1 <;> rcases hcv2 with h2 | h2 <;> simp_all

/-- `¬ HasRedDomCliqueModel G 2` implies `G` is edgeless. -/
theorem edgeless_of_not_redDom_two {V : Type*} {G : SimpleGraph V}
    (h : ¬ HasRedDomCliqueModel G 2) : ∀ u v : V, ¬ G.Adj u v := fun u v huv => by
  classical
  refine h (hasRedDomCliqueModel_of_clique (S := {u, v}) ?_ ?_)
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | exact huv | exact huv.symm
  · rw [Finset.card_insert_of_notMem (by simp [huv.ne]), Finset.card_singleton]

end ModelHierarchy

/-! ### 2. Odd-Cycle Bipartite Characterization (`[KWY26]` Footnote 4) -/

section OddCycleBipartite

/-- A minimum-length odd closed walk in a simple graph has `Nodup` tail support. -/
private theorem exists_nodup_odd_closed_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hex : ∃ (u : V) (p : G.Walk u u), p.length % 2 = 1) :
    ∃ (u : V) (p : G.Walk u u), p.length % 2 = 1 ∧ 3 ≤ p.length ∧ p.support.tail.Nodup := by
  obtain ⟨u, p, hodd⟩ := hex
  induction hn : p.length using Nat.strong_induction_on generalizing u p with
  | _ n ih =>
    have hge3 : 3 ≤ p.length := by
      cases p with
      | nil => simp at hodd
      | cons h r =>
        cases r with
        | nil => exact absurd h (G.loopless.irrefl _)
        | cons _ r' =>
          cases r' with
          | nil => simp at hodd
          | cons _ _ => simp
    by_cases hnd : p.support.tail.Nodup
    · exact ⟨u, p, hodd, hge3, hnd⟩
    · have hsplit : ∀ {a b : V} (w : G.Walk a b), ¬ w.support.Nodup →
          ∃ (x : V) (p1 : G.Walk a x) (c : G.Walk x x) (p2 : G.Walk x b),
            1 ≤ c.length ∧ p1.length + c.length + p2.length = w.length := by
        intro a b w; induction w with
        | nil => intro h; exact False.elim (h (by simp))
        | @cons a _ _ hadj r ihw =>
          intro h; rw [Walk.support_cons, List.nodup_cons] at h
          by_cases ha : a ∈ r.support
          · refine ⟨a, .nil, Walk.cons hadj (r.takeUntil a ha), r.dropUntil a ha, by simp, ?_⟩
            have hspec := congrArg Walk.length (Walk.take_spec r ha)
            rw [Walk.length_append] at hspec; simp; omega
          · obtain ⟨x, p1, c, p2, hc1, hlen⟩ := ihw fun hr => h ⟨ha, hr⟩
            exact ⟨x, .cons hadj p1, c, p2, hc1, by simp; omega⟩
      cases p with
      | nil => simp at hodd
      | @cons _ _ _ hadj r =>
        simp only [Walk.support_cons, List.tail_cons] at hnd
        obtain ⟨x, p1, c, p2, hc1, hlen⟩ := hsplit r hnd
        let q : G.Walk u u := Walk.cons hadj (p1.append p2)
        have hql : q.length + c.length = n := by
          simp only [q, Walk.length_cons, Walk.length_append] at hn ⊢; omega
        have hq1 : 1 ≤ q.length := by simp [q]
        by_cases hco : c.length % 2 = 1
        · exact ih c.length (by omega) x c hco rfl
        · have hqo : q.length % 2 = 1 := by rw [hn] at hodd; omega
          exact ih q.length (by omega) u q hqo rfl

/-- Any non-bipartite finite graph contains an odd closed walk. -/
private theorem exists_odd_closed_walk_of_not_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnb : ¬ IsBipartite G) :
    ∃ (u : V) (p : G.Walk u u), p.length % 2 = 1 := by
  classical
  choose rep hrep using fun C : G.ConnectedComponent => C.exists_rep
  let col : V → Fin 2 := fun v =>
    ⟨G.dist (rep (G.connectedComponentMk v)) v % 2, Nat.mod_lt _ (by omega)⟩
  have hbad : ∃ u v : V, G.Adj u v ∧ col u = col v := by
    by_contra hall; push Not at hall
    exact hnb ⟨SimpleGraph.Coloring.mk col fun {u v} huv => hall u v huv⟩
  obtain ⟨u, v, huv, hcol⟩ := hbad
  have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.eq.mpr (Adj.reachable huv)
  let r := rep (G.connectedComponentMk u)
  have hru : G.Reachable r u := ConnectedComponent.exact (hrep (G.connectedComponentMk u))
  have hrv : G.Reachable r v := hru.trans (Adj.reachable huv)
  obtain ⟨wu, hwu⟩ := hru.exists_walk_length_eq_dist
  obtain ⟨wv, hwv⟩ := hrv.exists_walk_length_eq_dist
  have hmod : G.dist r u % 2 = G.dist r v % 2 := by
    have := congrArg Fin.val hcol; simpa [col, r, hC] using this
  refine ⟨r, wu.append (.cons huv wv.reverse), ?_⟩
  simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse, hwu, hwv]; omega

/-- Path subgraph on an injective sequence of adjacent vertices `f : Fin (m + 1) → V`. -/
private def pathSubgraph {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (f : Fin (m + 1) → V) (hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) :
    G.Subgraph where
  verts := Set.range f
  Adj x y := ∃ i : Fin m,
    (x = f i.castSucc ∧ y = f i.succ) ∨ (x = f i.succ ∧ y = f i.castSucc)
  adj_sub := by
    rintro _ _ ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exact hadj i; exact (hadj i).symm
  edge_vert := by rintro _ _ ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact ⟨_, rfl⟩
  symm := ⟨fun _ _ ⟨i, h⟩ =>
    ⟨i, h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩

private theorem pathSubgraph_isTree {V : Type*} [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (f : Fin (m + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) :
    (pathSubgraph G f hadj).verts.Nonempty ∧ (pathSubgraph G f hadj).coe.IsTree := by
  classical
  let S := pathSubgraph G f hadj
  have hreach : ∀ k : ℕ, (hk : k ≤ m) →
      S.coe.Reachable ⟨f 0, ⟨0, rfl⟩⟩ ⟨f ⟨k, by omega⟩, ⟨⟨k, by omega⟩, rfl⟩⟩ := by
    intro k; induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk; exact (ih (by omega)).trans (Adj.reachable ⟨⟨k, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩)
  refine ⟨⟨f 0, ⟨0, rfl⟩⟩, ?_, ?_⟩
  · have : Nonempty S.verts := ⟨⟨f 0, ⟨0, rfl⟩⟩⟩
    exact Connected.mk fun ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ =>
      (hreach i.val (by omega)).symm.trans (hreach j.val (by omega))
  · intro x c hc
    let idx : S.verts → ℕ := fun ⟨_, hv⟩ => (Classical.choose hv).val
    have hidx : ∀ i : Fin (m + 1), idx ⟨f i, ⟨i, rfl⟩⟩ = i.val := fun i =>
      congrArg Fin.val (hinj (Classical.choose_spec (show f i ∈ Set.range f from ⟨i, rfl⟩)))
    obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image c.support.toFinset idx
      ⟨x, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩
    obtain ⟨w₁, w₂, hne, ha₁, ha₂, hm₁, hm₂⟩ :=
      cycle_two_neighbors hc (List.mem_toFinset.mp hv)
    rcases v with ⟨_, i, rfl⟩; rcases w₁ with ⟨_, j₁, rfl⟩; rcases w₂ with ⟨_, j₂, rfl⟩
    have hle₁ := hvmax ⟨f j₁, ⟨j₁, rfl⟩⟩ (List.mem_toFinset.mpr hm₁)
    have hle₂ := hvmax ⟨f j₂, ⟨j₂, rfl⟩⟩ (List.mem_toFinset.mpr hm₂)
    rw [hidx, hidx] at hle₁ hle₂
    have hpred : ∀ j : Fin (m + 1), S.Adj (f i) (f j) → j.val ≤ i.val → j.val + 1 = i.val := by
      rintro j ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ hle <;>
        (have := congrArg Fin.val (hinj h1); have := congrArg Fin.val (hinj h2); simp at *; omega)
    exact hne (Subtype.ext (congrArg f (Fin.ext (by
      have := hpred j₁ ha₁ hle₁; have := hpred j₂ ha₂ hle₂; omega))))

/-- **`[KWY26]` Footnote 4:** Every non-bipartite finite graph contains a red-dominating
    `K_3`-model (`T_0 = v_0 - ... - v_{2q-2}` alternating red/blue, `T_1 = {v_{2q-1}}` red,
    `T_2 = {v_{2q}}` red). -/
theorem hasRedDomCliqueModel_three_of_not_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnb : ¬ IsBipartite G) : HasRedDomCliqueModel G 3 := by
  classical
  obtain ⟨u, p, hodd, hge3, hnd⟩ :=
    exists_nodup_odd_closed_walk (exists_odd_closed_walk_of_not_bipartite hnb)
  set n := p.length
  let q := (n - 1) / 2
  have hn_eq : n = 2 * q + 1 := by omega
  have hq : 1 ≤ q := by omega
  let v : Fin n → V := fun i => p.getVert i.val
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hnd_take : (p.support.take n).Nodup := by
      cases p with
      | nil => simp [n] at hge3
      | cons _ r =>
        have hlen_r : r.support.length = n := by simp [Walk.length_support, n]
        have htake_eq : (Walk.cons ‹_› r).support.take n = u :: r.support.dropLast := by
          simp [n, Walk.support_cons, List.take_succ_cons, List.dropLast_eq_take, hlen_r]
        have hlast : r.support = r.support.dropLast ++ [u] := by
          have := List.dropLast_append_getLast (Walk.support_ne_nil r)
          rw [Walk.getLast_support] at this; exact this.symm
        simp only [Walk.support_cons, List.tail_cons] at hnd
        rw [hlast, List.nodup_append] at hnd
        rw [htake_eq, List.nodup_cons]
        exact ⟨fun hu => hnd.2.2 u hu u (by simp) rfl, hnd.1⟩
    have hget_eq : ∀ {a b : V} (w : G.Walk a b) (k : ℕ) (hk : k ≤ w.length),
        w.support[k]'(by simp [Walk.length_support]; omega) = w.getVert k := by
      intro a b w; induction w with
      | nil => intro k hk; simp at hk; subst hk; rfl
      | cons _ r ih =>
        intro k hk; cases k with
        | zero => rfl
        | succ k => simp [Walk.support_cons, Walk.getVert_cons_succ, ih k (by simp at hk; omega)]
    have hlt_i : i.val < (p.support.take n).length := by simp [Walk.length_support, n]
    have hlt_j : j.val < (p.support.take n).length := by simp [Walk.length_support, n]
    have hgi : (p.support.take n)[i.val]'hlt_i = v i := by
      rw [List.getElem_take]; exact hget_eq p i.val (by omega)
    have hgj : (p.support.take n)[j.val]'hlt_j = v j := by
      rw [List.getElem_take]; exact hget_eq p j.val (by omega)
    have hget := (List.nodup_iff_injective_get.mp hnd_take)
      (show (p.support.take n).get ⟨i.val, hlt_i⟩ = (p.support.take n).get ⟨j.val, hlt_j⟩ from
        hgi.trans (hij.trans hgj.symm))
    exact Fin.ext (Fin.mk.inj hget)
  have hv_adj : ∀ i : ℕ, i < n → G.Adj (p.getVert i) (p.getVert (i + 1)) :=
    fun i hi => p.adj_getVert_succ hi
  let m0 := 2 * q - 2
  let f' : Fin (m0 + 1) → V := fun i => v ⟨i.val, by omega⟩
  have hf_inj : Function.Injective f' := fun a b h =>
    Fin.ext (Fin.mk.inj (hv_inj h))
  have hf_adj : ∀ i : Fin m0, G.Adj (f' i.castSucc) (f' i.succ) := fun i => hv_adj i.val (by omega)
  let T0 : G.Subgraph := pathSubgraph G f' hf_adj
  let vA : V := v ⟨2 * q - 1, by omega⟩
  let vB : V := v ⟨2 * q, by omega⟩
  let T : Fin 3 → G.Subgraph := ![T0, singletonSubgraph G vA, singletonSubgraph G vB]
  let σ : V → Bool := fun x =>
    if hx : ∃ i : Fin (m0 + 1), f' i = x then (Classical.choose hx).val % 2 == 0 else true
  have hσ_f : ∀ i : Fin (m0 + 1), σ (f' i) = (i.val % 2 == 0) := fun i => by
    have hex : ∃ j : Fin (m0 + 1), f' j = f' i := ⟨i, rfl⟩
    simp only [σ, hex, ↓reduceDIte, hf_inj (Classical.choose_spec hex)]
  have hvA_not : vA ∉ T0.verts := by
    rintro ⟨i, hi⟩; have := congrArg Fin.val (hv_inj hi); dsimp [f', m0] at this; omega
  have hvB_not : vB ∉ T0.verts := by
    rintro ⟨i, hi⟩; have := congrArg Fin.val (hv_inj hi); dsimp [f', m0] at this; omega
  have hvAB : vA ≠ vB := fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega
  have hσA : σ vA = true := by
    dsimp only [σ]; split_ifs with h; exact absurd h hvA_not; rfl
  have hσB : σ vB = true := by
    dsimp only [σ]; split_ifs with h; exact absurd h hvB_not; rfl
  refine ⟨T, σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro α; fin_cases α
    · exact pathSubgraph_isTree G f' hf_inj hf_adj
    · exact singletonSubgraph_isTree G vA
    · exact singletonSubgraph_isTree G vB
  · intro α β hne; fin_cases α <;> fin_cases β
    · exact absurd rfl hne
    · rw [Set.disjoint_right]; rintro _ rfl; exact hvA_not
    · rw [Set.disjoint_right]; rintro _ rfl; exact hvB_not
    · rw [Set.disjoint_left]; rintro _ rfl; exact hvA_not
    · exact absurd rfl hne
    · rw [Set.disjoint_left]; rintro _ rfl h; exact hvAB h
    · rw [Set.disjoint_left]; rintro _ rfl; exact hvB_not
    · rw [Set.disjoint_left]; rintro _ rfl h; exact hvAB h.symm
    · exact absurd rfl hne
  · intro α x y hxy; fin_cases α
    · rcases hxy with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (rw [hσ_f, hσ_f]; simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, beq_eq_beq]; omega)
    · exact hxy.elim
    · exact hxy.elim
  · intro α; fin_cases α
    · exact ⟨f' 0, ⟨0, rfl⟩, by rw [hσ_f]; simp⟩
    · exact ⟨vA, rfl, hσA⟩
    · exact ⟨vB, rfl, hσB⟩
  · intro α β hlt _ hx; fin_cases α <;> fin_cases β <;> try (exact absurd hlt (by decide))
    · rcases hx with rfl
      refine ⟨f' ⟨m0, by omega⟩, ⟨⟨m0, by omega⟩, rfl⟩, ?_, ?_⟩
      · rw [hσ_f]; dsimp [m0]; simp [show (2 * q - 2) % 2 = 0 by omega]
      · have h := hv_adj (2 * q - 2) (by omega)
        simpa [f', v, vA, m0, show 2 * q - 2 + 1 = 2 * q - 1 by omega] using h
    · rcases hx with rfl
      refine ⟨f' 0, ⟨0, rfl⟩, by rw [hσ_f]; simp, ?_⟩
      have h := hv_adj (2 * q) (by omega)
      rw [show 2 * q + 1 = n by omega, Walk.getVert_length] at h
      simpa [f', v, vB, Walk.getVert_zero] using h.symm
    · rcases hx with rfl
      refine ⟨vA, rfl, hσA, ?_⟩
      have h := hv_adj (2 * q - 1) (by omega)
      simpa [v, vA, vB, show 2 * q - 1 + 1 = 2 * q by omega] using h

end OddCycleBipartite

/-! ### 3. BFS Spanning Tree Lifting (`[KWY26]` Sec. 5 Prop. 22 & Footnotes 3, 5) -/

section BfsModelLifting

/-- Chosen BFS parent of `v ∈ S \ {r}` at distance `dist(r, v) - 1`. -/
private noncomputable def bfsPar {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hconn : (G.induce (S : Set V)).Connected) (r : V) (hr : r ∈ S)
    (v : V) : V :=
  if hv : v ∈ S ∧ v ≠ r then
    Classical.choose (bfsLayerOn_pred hconn hr hv.1
      (show bfsLayerOn G S r v = (bfsLayerOn G S r v - 1) + 1 by
        have := bfsLayerOn_pos hconn hr hv.1 hv.2; omega))
  else r

private theorem bfsPar_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) {r v : V}
    (hr : r ∈ S) (hv : v ∈ S) (hvr : v ≠ r) :
    let p := bfsPar G S hconn r hr v
    p ∈ S ∧ G.Adj p v ∧ bfsLayerOn G S r p + 1 = bfsLayerOn G S r v := by
  have hpos := bfsLayerOn_pos hconn hr hv hvr
  have hspec := Classical.choose_spec (bfsLayerOn_pred hconn hr hv
    (show bfsLayerOn G S r v = (bfsLayerOn G S r v - 1) + 1 by omega))
  have heq : bfsPar G S hconn r hr v = Classical.choose (bfsLayerOn_pred hconn hr hv
      (show bfsLayerOn G S r v = (bfsLayerOn G S r v - 1) + 1 by omega)) := by
    dsimp only [bfsPar]; split_ifs with h
    · rfl
    · exact absurd ⟨hv, hvr⟩ h
  dsimp only; rw [heq]
  exact ⟨hspec.1, hspec.2.1, by omega⟩

/-- Parent-pointer BFS spanning tree on `U_{<i} = {v ∈ S | bfsLayerOn G S r v < i}`. -/
private noncomputable def bfsSpanTree {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hconn : (G.induce (S : Set V)).Connected) (r : V) (hr : r ∈ S)
    (i : ℕ) : (G.induce (S : Set V)).Subgraph where
  verts := {x : (S : Set V) | bfsLayerOn G S r x.1 < i}
  Adj x y := bfsLayerOn G S r x.1 < i ∧ bfsLayerOn G S r y.1 < i ∧
    ((x.1 ≠ r ∧ bfsPar G S hconn r hr x.1 = y.1) ∨
     (y.1 ≠ r ∧ bfsPar G S hconn r hr y.1 = x.1))
  adj_sub := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, _, ⟨hxr, hpeq⟩ | ⟨hyr, hpeq⟩⟩
    · change G.Adj x y; have hs := bfsPar_spec hconn hr hx hxr
      dsimp at hpeq; rw [← hpeq]; exact hs.2.1.symm
    · change G.Adj x y; have hs := bfsPar_spec hconn hr hy hyr
      dsimp at hpeq; rw [← hpeq]; exact hs.2.1
  edge_vert := fun h => h.1
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩

private theorem bfsSpanTree_props {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hconn : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S)
    {i : ℕ} (hi : 1 ≤ i) :
    let T0 := bfsSpanTree G S hconn r hr i
    T0.verts.Nonempty ∧ T0.coe.IsTree ∧
    (∀ x y, T0.Adj x y →
      bfsLayerOn G S r x.1 + 1 = bfsLayerOn G S r y.1 ∨
      bfsLayerOn G S r y.1 + 1 = bfsLayerOn G S r x.1) := by
  classical
  dsimp only
  let T0 := bfsSpanTree G S hconn r hr i
  have hr0 : (⟨r, hr⟩ : (S : Set V)) ∈ T0.verts := by
    change bfsLayerOn G S r r < i; rw [bfsLayerOn_self hr]; omega
  have hstep : ∀ x y, T0.Adj x y →
      bfsLayerOn G S r x.1 + 1 = bfsLayerOn G S r y.1 ∨
      bfsLayerOn G S r y.1 + 1 = bfsLayerOn G S r x.1 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, _, ⟨hxr, hpeq⟩ | ⟨hyr, hpeq⟩⟩
    · right; dsimp only at hpeq ⊢; rw [← hpeq]; exact (bfsPar_spec hconn hr hx hxr).2.2
    · left; dsimp only at hpeq ⊢; rw [← hpeq]; exact (bfsPar_spec hconn hr hy hyr).2.2
  have hreach : ∀ d : ℕ, ∀ x : (S : Set V), (hx : x ∈ T0.verts) → bfsLayerOn G S r x.1 = d →
      T0.coe.Reachable ⟨x, hx⟩ ⟨⟨r, hr⟩, hr0⟩ := by
    intro d; induction d with
    | zero =>
      rintro ⟨x, hxS⟩ hx hd; dsimp only at hd
      have hxr : x = r := by
        by_contra hne; have := bfsLayerOn_pos hconn hr hxS hne; omega
      subst hxr; exact Reachable.refl _
    | succ d ih =>
      rintro ⟨x, hxS⟩ hx hd; dsimp only at hd
      have hxr : x ≠ r := fun h => by subst h; rw [bfsLayerOn_self hr] at hd; omega
      have hps := bfsPar_spec hconn hr hxS hxr
      let p := bfsPar G S hconn r hr x
      have hpd : bfsLayerOn G S r p + 1 = bfsLayerOn G S r x := hps.2.2
      have hpT : (⟨p, hps.1⟩ : (S : Set V)) ∈ T0.verts := by
        change bfsLayerOn G S r p < i; have : bfsLayerOn G S r x < i := hx; omega
      have hadj : T0.coe.Adj ⟨⟨x, hxS⟩, hx⟩ ⟨⟨p, hps.1⟩, hpT⟩ :=
        ⟨hx, hpT, Or.inl ⟨hxr, rfl⟩⟩
      exact (Adj.reachable hadj).trans (ih ⟨p, hps.1⟩ hpT (by dsimp only; omega))
  refine ⟨⟨⟨r, hr⟩, hr0⟩, ⟨?_, ?_⟩, hstep⟩
  · have : Nonempty T0.verts := ⟨⟨⟨r, hr⟩, hr0⟩⟩
    exact Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ =>
      (hreach _ u hu rfl).trans (hreach _ v hv rfl).symm
  · intro x c hc
    obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image c.support.toFinset
      (fun z : T0.verts => bfsLayerOn G S r z.1.1)
      ⟨x, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩
    obtain ⟨w₁, w₂, hne, ha₁, ha₂, hm₁, hm₂⟩ :=
      cycle_two_neighbors hc (List.mem_toFinset.mp hv)
    have hpar_eq : ∀ w : T0.verts, T0.Adj v.1 w.1 →
        bfsLayerOn G S r w.1.1 ≤ bfsLayerOn G S r v.1.1 →
        w.1.1 = bfsPar G S hconn r hr v.1.1 := by
      rintro w ⟨_, _, ⟨_, h1⟩ | ⟨hwr, h2⟩⟩ hle
      · exact h1.symm
      · have hs := (bfsPar_spec hconn hr w.1.2 hwr).2.2; rw [h2] at hs; omega
    exact hne (Subtype.ext (Subtype.ext
      ((hpar_eq w₁ ha₁ (hvmax w₁ (List.mem_toFinset.mpr hm₁))).trans
       (hpar_eq w₂ ha₂ (hvmax w₂ (List.mem_toFinset.mpr hm₂))).symm)))

/-- Prepend branch tree `T0` at index `0` before `T' : Fin t → Subgraph`. -/
private def prependTree {W : Type*} {H : SimpleGraph W} {t : ℕ}
    (T0 : H.Subgraph) (T' : Fin t → H.Subgraph) (α : Fin (t + 1)) : H.Subgraph :=
  if h : α.val = 0 then T0 else T' ⟨α.val - 1, by omega⟩

/-- **`[KWY26]` Section 5, Proposition 22:** Prepending the parity-`2`-colored BFS spanning
    tree `T₀` on `V_0 ∪ ... ∪ V_{i-1}` lifts any red-dominating `K_t`-model in `G[V_i]`
    (`i ≥ 1, t ≥ 1`) to a red-dominating `K_{t+1}`-model in `G[S]`. -/
theorem redDom_bfs_lift {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S)
    {i t : ℕ} (hi : 1 ≤ i) (ht : 1 ≤ t)
    (h : HasRedDomCliqueModel (G.induce (windowSet S (bfsLayerOn G S r) 1 i : Set V)) t) :
    HasRedDomCliqueModel (G.induce (S : Set V)) (t + 1) := by
  classical
  let Vi := windowSet S (bfsLayerOn G S r) 1 i
  have hVi_sub : Vi ⊆ S := windowSet_subset S _ 1 i
  have hVi_dist : ∀ v ∈ Vi, bfsLayerOn G S r v = i := fun v hv => by
    have := (mem_windowSet_iff.mp hv).2; omega
  let fInc : G.induce (Vi : Set V) →g G.induce (S : Set V) :=
    ⟨fun x => ⟨x.1, hVi_sub x.2⟩, fun h => h⟩
  have hfInc_inj : Function.Injective fInc := fun a b h =>
    Subtype.ext (congrArg (fun z : {x : V // x ∈ S} => z.1) h)
  obtain ⟨T', σ', htree', hdisj', hbich', hred', hdom'⟩ := h
  let T0 := bfsSpanTree G S hconn r hr i
  obtain ⟨hT0_ne, hT0_tree, hT0_step⟩ := bfsSpanTree_props G S hconn hr hi
  let σ0 : {x : V // x ∈ S} → Bool := fun x => (i - 1 - bfsLayerOn G S r x.1) % 2 == 0
  let σ : {x : V // x ∈ S} → Bool := fun x =>
    if x ∈ T0.verts then σ0 x else if hx : x.1 ∈ Vi then σ' ⟨x.1, hx⟩ else false
  let T := prependTree T0 (fun α => mapSubgraph fInc (T' α))
  have hnotT0 : ∀ (y : V) (hy : y ∈ Vi), (⟨y, hVi_sub hy⟩ : {x : V // x ∈ S}) ∉ T0.verts :=
    fun y hy h0 => by have : bfsLayerOn G S r y < i := h0; have := hVi_dist y hy; omega
  have hσ_vi : ∀ (x : {v : V // v ∈ Vi}), σ (fInc x) = σ' x := fun ⟨y, hy⟩ => by
    dsimp only [σ, fInc]
    split_ifs with h1 h2
    · exact absurd h1 (hnotT0 y hy)
    · rfl
    · exact absurd hy h2
  have hT_disj0 : ∀ β : Fin t, Disjoint T0.verts (mapSubgraph fInc (T' β)).verts := by
    intro β; rw [Set.disjoint_left]; rintro x hx0 ⟨⟨y, hy⟩, _, hxy⟩
    have hyx : y = x.1 := congrArg (fun z : {x : V // x ∈ S} => z.1) hxy
    have hlt : bfsLayerOn G S r x.1 < i := hx0; have heq := hVi_dist y hy; rw [hyx] at heq; omega
  have hpred_red : ∀ (v : V) (hv : v ∈ Vi),
      ∃ p ∈ T0.verts, σ p = true ∧ (G.induce (S : Set V)).Adj p ⟨v, hVi_sub hv⟩ := fun v hv => by
    obtain ⟨p, hpS, hpv, hpd⟩ := bfsLayerOn_pred hconn hr (hVi_sub hv)
      (show bfsLayerOn G S r v = (i - 1) + 1 by have := hVi_dist v hv; omega)
    have hp0 : (⟨p, hpS⟩ : {x : V // x ∈ S}) ∈ T0.verts := by
      change bfsLayerOn G S r p < i; omega
    refine ⟨⟨p, hpS⟩, hp0, ?_, hpv⟩
    simp only [σ, hp0, ↓reduceIte, σ0, hpd, Nat.sub_self]; rfl
  refine ⟨T, σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro α; by_cases hα : α.val = 0
    · have hTeq : T α = T0 := by simp [T, prependTree, hα]
      rw [hTeq]; exact ⟨hT0_ne, hT0_tree⟩
    · have hTeq : T α = mapSubgraph fInc (T' ⟨α.val - 1, by omega⟩) := by
        simp [T, prependTree, hα]
      rw [hTeq]
      exact ⟨(htree' _).1.image fInc, mapSubgraph_isTree fInc hfInc_inj _ (htree' _).2⟩
  · intro α β hne; by_cases h1 : α.val = 0 <;> by_cases h2 : β.val = 0 <;>
      simp only [T, prependTree, h1, h2, ↓reduceDIte]
    · exact absurd (Fin.ext (h1.trans h2.symm)) hne
    · exact hT_disj0 _
    · exact (hT_disj0 _).symm
    · exact Set.disjoint_image_of_injective hfInc_inj
        (hdisj' _ _ fun e => hne (Fin.ext (by have := Fin.mk.inj e; omega)))
  · intro α x y hxy; by_cases h1 : α.val = 0 <;>
      simp only [T, prependTree, h1, ↓reduceDIte] at hxy
    · have hx0 : x ∈ T0.verts := T0.edge_vert hxy
      have hy0 : y ∈ T0.verts := T0.edge_vert (T0.symm.symm _ _ hxy)
      simp only [σ, hx0, hy0, ↓reduceIte, σ0, ne_eq, beq_eq_beq]
      have : bfsLayerOn G S r x.1 < i := hx0; have : bfsLayerOn G S r y.1 < i := hy0
      rcases hT0_step x y hxy with h | h <;> omega
    · rcases hxy with ⟨a, b, hab, rfl, rfl⟩
      rw [hσ_vi a, hσ_vi b]; exact hbich' _ a b hab
  · intro α; by_cases h1 : α.val = 0 <;> simp only [T, prependTree, h1, ↓reduceDIte]
    · obtain ⟨⟨v, hv⟩, _⟩ := (htree' ⟨0, ht⟩).1
      obtain ⟨p, hp0, hpr, _⟩ := hpred_red v hv
      exact ⟨p, hp0, hpr⟩
    · obtain ⟨v, hvT, hvr⟩ := hred' _
      exact ⟨fInc v, ⟨v, hvT, rfl⟩, by rwa [hσ_vi]⟩
  · intro α β hlt x hx; by_cases h1 : α.val = 0 <;> by_cases h2 : β.val = 0 <;>
      simp only [T, prependTree, h1, h2, ↓reduceDIte] at hx ⊢
    · have : α.val < β.val := hlt; omega
    · rcases hx with ⟨⟨v, hv⟩, _, rfl⟩; exact hpred_red v hv
    · have : α.val < β.val := hlt; omega
    · rcases hx with ⟨v, hvT, rfl⟩
      have hlt' : (⟨α.val - 1, by omega⟩ : Fin t) < ⟨β.val - 1, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; have : α.val < β.val := hlt; omega)
      obtain ⟨u, huT, hur, huv⟩ := hdom' _ _ hlt' v hvT
      exact ⟨fInc u, ⟨u, huT, rfl⟩, by rwa [hσ_vi], huv⟩

/-- **`[KWY26]` Footnotes 3 & 5 (Singleton-Color Alignment):** In any odd `K_t`-model
    `(T, σ)`, all singleton branch trees share the same color; flipping `σ` globally if
    needed makes every branch tree contain a red (`true`) vertex. -/
theorem oddClique_singleton_align {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (h : HasOddCliqueModel G t) :
    ∃ (T : Fin t → G.Subgraph) (σ : V → Bool),
      (∀ α, (T α).verts.Nonempty ∧ (T α).coe.IsTree) ∧
      (∀ α β, α ≠ β → Disjoint (T α).verts (T β).verts) ∧
      (∀ α u v, (T α).Adj u v → σ u ≠ σ v) ∧
      (∀ α β, α ≠ β → ∃ u ∈ (T α).verts, ∃ v ∈ (T β).verts, G.Adj u v ∧ σ u = σ v) ∧
      (∀ α, ∃ v ∈ (T α).verts, σ v = true) := by
  classical
  obtain ⟨T, σ, htree, hdisj, hbich, hlink⟩ := h
  have htwo_colors : ∀ α (u v : V), u ∈ (T α).verts → v ∈ (T α).verts → u ≠ v →
      ∀ c : Bool, ∃ w ∈ (T α).verts, σ w = c := by
    intro α u v hu hv huv c
    obtain ⟨w⟩ := (htree α).2.1 ⟨u, hu⟩ ⟨v, hv⟩
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ z _ haz _ =>
      have hne := hbich α u z.1 haz
      cases hsu : σ u <;> cases hsz : σ z.1 <;> cases c
      · exact ⟨u, hu, hsu⟩
      · exact absurd (hsu.trans hsz.symm) hne
      · exact ⟨u, hu, hsu⟩
      · exact ⟨z.1, z.2, hsz⟩
      · exact ⟨z.1, z.2, hsz⟩
      · exact ⟨u, hu, hsu⟩
      · exact absurd (hsu.trans hsz.symm) hne
      · exact ⟨u, hu, hsu⟩
  by_cases hsing : ∃ (α : Fin t) (v : V), (T α).verts = {v} ∧ σ v = false
  · obtain ⟨α₀, v₀, hv₀, hσ₀⟩ := hsing
    refine ⟨T, fun x => !(σ x), htree, hdisj,
      fun α u v hab heq => hbich α u v hab (Bool.not_inj heq),
      fun α β hne => let ⟨u, hu, v, hv, ha, heq⟩ := hlink α β hne
        ⟨u, hu, v, hv, ha, congrArg Bool.not heq⟩,
      fun α => ?_⟩
    by_cases hα : α = α₀
    · subst hα; exact ⟨v₀, by rw [hv₀]; rfl, by simp [hσ₀]⟩
    · by_cases hsub : (T α).verts.Subsingleton
      · obtain ⟨u, hu, v, hv, _, heq⟩ := hlink α₀ α (Ne.symm hα)
        have hu0 : u = v₀ := by rw [hv₀] at hu; exact hu
        exact ⟨v, hv, by dsimp only; rw [← heq, hu0, hσ₀]; rfl⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hsub
        obtain ⟨w, hw, hsw⟩ := htwo_colors α u v hu hv huv false
        exact ⟨w, hw, by simp [hsw]⟩
  · push Not at hsing
    refine ⟨T, σ, htree, hdisj, hbich, hlink, fun α => ?_⟩
    by_cases hsub : (T α).verts.Subsingleton
    · obtain ⟨v, hv⟩ := (htree α).1
      have hseq : (T α).verts = {v} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun _ hx => hsub hx hv⟩
      have hnt := hsing α v hseq
      exact ⟨v, hv, by cases h : σ v <;> simp_all⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hsub
      exact htwo_colors α u v hu hv huv true

/-- Companion BFS lifting directly for `HasOddCliqueModel` via singleton-color alignment
    (**[KWY26]**, Prop. 22 + footnotes 3 & 5). -/
theorem oddClique_bfs_lift {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S)
    {i t : ℕ} (hi : 1 ≤ i)
    (h : HasOddCliqueModel (G.induce (windowSet S (bfsLayerOn G S r) 1 i : Set V)) t) :
    HasOddCliqueModel (G.induce (S : Set V)) (t + 1) := by
  classical
  let Vi := windowSet S (bfsLayerOn G S r) 1 i
  have hVi_sub : Vi ⊆ S := windowSet_subset S _ 1 i
  have hVi_dist : ∀ v ∈ Vi, bfsLayerOn G S r v = i := fun v hv => by
    have := (mem_windowSet_iff.mp hv).2; omega
  let fInc : G.induce (Vi : Set V) →g G.induce (S : Set V) :=
    ⟨fun x => ⟨x.1, hVi_sub x.2⟩, fun h => h⟩
  have hfInc_inj : Function.Injective fInc := fun a b h =>
    Subtype.ext (congrArg (fun z : {x : V // x ∈ S} => z.1) h)
  obtain ⟨T', σ', htree', hdisj', hbich', hlink', hred'⟩ := oddClique_singleton_align h
  let T0 := bfsSpanTree G S hconn r hr i
  obtain ⟨hT0_ne, hT0_tree, hT0_step⟩ := bfsSpanTree_props G S hconn hr hi
  let σ0 : {x : V // x ∈ S} → Bool := fun x => (i - 1 - bfsLayerOn G S r x.1) % 2 == 0
  let σ : {x : V // x ∈ S} → Bool := fun x =>
    if x ∈ T0.verts then σ0 x else if hx : x.1 ∈ Vi then σ' ⟨x.1, hx⟩ else false
  let T := prependTree T0 (fun α => mapSubgraph fInc (T' α))
  have hnotT0 : ∀ (y : V) (hy : y ∈ Vi), (⟨y, hVi_sub hy⟩ : {x : V // x ∈ S}) ∉ T0.verts :=
    fun y hy h0 => by have : bfsLayerOn G S r y < i := h0; have := hVi_dist y hy; omega
  have hσ_vi : ∀ (x : {v : V // v ∈ Vi}), σ (fInc x) = σ' x := fun ⟨y, hy⟩ => by
    dsimp only [σ, fInc]
    split_ifs with h1 h2
    · exact absurd h1 (hnotT0 y hy)
    · rfl
    · exact absurd hy h2
  have hT_disj0 : ∀ β : Fin t, Disjoint T0.verts (mapSubgraph fInc (T' β)).verts := by
    intro β; rw [Set.disjoint_left]; rintro x hx0 ⟨⟨y, hy⟩, _, hxy⟩
    have hyx : y = x.1 := congrArg (fun z : {x : V // x ∈ S} => z.1) hxy
    have hlt : bfsLayerOn G S r x.1 < i := hx0; have heq := hVi_dist y hy; rw [hyx] at heq; omega
  have hlink0 : ∀ β : Fin t, ∃ u ∈ T0.verts, ∃ v ∈ (mapSubgraph fInc (T' β)).verts,
      (G.induce (S : Set V)).Adj u v ∧ σ u = σ v := by
    intro β
    obtain ⟨⟨v, hv⟩, hvT, hvr⟩ := hred' β
    obtain ⟨p, hpS, hpv, hpd⟩ := bfsLayerOn_pred hconn hr (hVi_sub hv)
      (show bfsLayerOn G S r v = (i - 1) + 1 by have := hVi_dist v hv; omega)
    have hp0 : (⟨p, hpS⟩ : {x : V // x ∈ S}) ∈ T0.verts := by
      change bfsLayerOn G S r p < i; omega
    refine ⟨⟨p, hpS⟩, hp0, fInc ⟨v, hv⟩, ⟨⟨v, hv⟩, hvT, rfl⟩, hpv, ?_⟩
    rw [hσ_vi ⟨v, hv⟩, hvr]; simp only [σ, hp0, ↓reduceIte, σ0, hpd, Nat.sub_self]; rfl
  refine ⟨T, σ, ?_, ?_, ?_, ?_⟩
  · intro α; by_cases h1 : α.val = 0
    · have hTeq : T α = T0 := by simp [T, prependTree, h1]
      rw [hTeq]; exact ⟨hT0_ne, hT0_tree⟩
    · have hTeq : T α = mapSubgraph fInc (T' ⟨α.val - 1, by omega⟩) := by
        simp [T, prependTree, h1]
      rw [hTeq]
      exact ⟨(htree' _).1.image fInc, mapSubgraph_isTree fInc hfInc_inj _ (htree' _).2⟩
  · intro α β hne; by_cases h1 : α.val = 0 <;> by_cases h2 : β.val = 0 <;>
      simp only [T, prependTree, h1, h2, ↓reduceDIte]
    · exact absurd (Fin.ext (h1.trans h2.symm)) hne
    · exact hT_disj0 _
    · exact (hT_disj0 _).symm
    · exact Set.disjoint_image_of_injective hfInc_inj
        (hdisj' _ _ fun e => hne (Fin.ext (by have := Fin.mk.inj e; omega)))
  · intro α x y hxy; by_cases h1 : α.val = 0 <;>
      simp only [T, prependTree, h1, ↓reduceDIte] at hxy
    · have hx0 := T0.edge_vert hxy; have hy0 := T0.edge_vert (T0.symm.symm _ _ hxy)
      simp only [σ, hx0, hy0, ↓reduceIte, σ0, ne_eq, beq_eq_beq]
      have : bfsLayerOn G S r x.1 < i := hx0; have : bfsLayerOn G S r y.1 < i := hy0
      rcases hT0_step x y hxy with h | h <;> omega
    · rcases hxy with ⟨a, b, hab, rfl, rfl⟩
      rw [hσ_vi a, hσ_vi b]; exact hbich' _ a b hab
  · intro α β hne; by_cases h1 : α.val = 0 <;> by_cases h2 : β.val = 0 <;>
      simp only [T, prependTree, h1, h2, ↓reduceDIte]
    · exact absurd (Fin.ext (h1.trans h2.symm)) hne
    · exact hlink0 _
    · obtain ⟨u, hu, v, hv, ha, he⟩ := hlink0 _; exact ⟨v, hv, u, hu, ha.symm, he.symm⟩
    · obtain ⟨u, huT, v, hvT, ha, he⟩ := hlink' ⟨α.val - 1, by omega⟩ ⟨β.val - 1, by omega⟩
        (fun e => hne (Fin.ext (by have := Fin.mk.inj e; omega)))
      exact ⟨fInc u, ⟨u, huT, rfl⟩, fInc v, ⟨v, hvT, rfl⟩, ha, by rw [hσ_vi, hσ_vi, he]⟩

/-- Main upper bound via `had_rd` (`[KWY26]` Prop. 22 & fn. 4):
    for all `t ≥ 2`, `¬ HasRedDomCliqueModel G t → bfs*_1(G) ≤ t - 2 ∧ bfs_1(G) ≤ t - 1`. -/
theorem bfs_le_of_not_redDom_on : ∀ (t : ℕ), 2 ≤ t →
    ∀ {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V},
      ¬ HasRedDomCliqueModel (G.induce (S : Set V)) t →
      ParamLe G 1 true true S (t - 2) ∧ ParamLe G 1 false true S (t - 1)
  | 0, ht, _, _, _, _, _ => by omega
  | 1, ht, _, _, _, _, _ => by omega
  | 2, _, _, _, G, S, hno => by
      have hedg : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := fun u hu v hv ha =>
        edgeless_of_not_redDom_two hno ⟨u, hu⟩ ⟨v, hv⟩ ha
      exact ⟨(ParamLe.of_edgeless hedg).mono_k (by simp),
        (ParamLe.of_edgeless hedg).mono_k (by split_ifs <;> simp)⟩
  | 3, _, V, _, G, S, hno => by
      have hb : IsBipartite (G.induce (S : Set V)) := by
        by_contra hnb; exact hno (hasRedDomCliqueModel_three_of_not_bipartite hnb)
      have ⟨h1, h2⟩ := bfs_bipartite hb
      exact ⟨(paramLe_induce_univ_iff S 1).mp h1, (paramLe_induce_univ_iff S 2).mp h2⟩
  | t + 4, _, V, _, G, S, hno => by
      have hcomp : ∀ C : (G.induce (S : Set V)).ConnectedComponent,
          ParamLe G 1 true true (compFinset G S C) (t + 2) ∧
          ParamLe G 1 false true (compFinset G S C) (t + 3) := by
        intro C
        let T := compFinset G S C
        have hTsub : T ⊆ S := compFinset_subset G S C
        have hTne : T.Nonempty := compFinset_nonempty G S C
        have hTconn : (G.induce (T : Set V)).Connected := compFinset_connected G S C
        let fTS : G.induce (T : Set V) →g G.induce (S : Set V) :=
          ⟨fun x => ⟨x.1, hTsub x.2⟩, fun h => h⟩
        have hTno : ¬ HasRedDomCliqueModel (G.induce (T : Set V)) (t + 4) := fun h =>
          hno (hasRedDomCliqueModel_of_hom fTS
            (fun _ _ e => Subtype.ext (congrArg (fun z : {x : V // x ∈ S} => z.1) e)) h)
        by_cases hcl : IsCliqueOn G T
        · have hcard : T.card ≤ t + 3 := by
            by_contra hgt
            refine hTno (hasRedDomCliqueModel_of_clique (S := Finset.univ)
              (fun ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab => hcl a ha b hb fun e => hab (Subtype.ext e))
              (by simpa [Fintype.card_coe] using (show t + 4 ≤ T.card by omega)))
          exact ⟨ParamLe.clique hTne hcl (by simp), ParamLe.clique hTne hcl (by simpa using hcard)⟩
        · obtain ⟨r, hr⟩ := hTne
          have hprop : ∀ i : ℕ, (windowSet T (bfsLayerOn G T r) 1 i).card < T.card := by
            intro i
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨windowSet_subset _ _ _ _, fun heq => ?_⟩)
            by_cases hi : i = 0
            · subst hi
              have h3 := card_ge_three_of_connected_not_clique hTconn hcl
              obtain ⟨v, hv, hvr⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) r
              have hm : v ∈ windowSet T (bfsLayerOn G T r) 1 0 := by rw [heq]; exact hv
              have := (mem_windowSet_iff.mp hm).2
              have := bfsLayerOn_pos hTconn hr hv hvr; omega
            · have hm : r ∈ windowSet T (bfsLayerOn G T r) 1 i := by rw [heq]; exact hr
              have := (mem_windowSet_iff.mp hm).2; rw [bfsLayerOn_self hr] at this; omega
          have hw : ∀ i : ℕ, ParamLe G 1 true true (windowSet T (bfsLayerOn G T r) 1 i) (t + 1) ∧
              ParamLe G 1 false true (windowSet T (bfsLayerOn G T r) 1 i) (t + 2) := by
            intro i; cases i with
            | zero =>
              have hsub : windowSet T (bfsLayerOn G T r) 1 0 ⊆ {r} := fun x hx => by
                have ⟨hxT, _, hhi⟩ := mem_windowSet_iff.mp hx
                refine Finset.mem_singleton.mpr (by
                  by_contra hne; have := bfsLayerOn_pos hTconn hr hxT hne; omega)
              have hc1 : (windowSet T (bfsLayerOn G T r) 1 0).card ≤ 1 :=
                (Finset.card_le_card hsub).trans (by simp)
              have hr0 : r ∈ windowSet T (bfsLayerOn G T r) 1 0 :=
                mem_windowSet_iff.mpr ⟨hr, by rw [bfsLayerOn_self hr]; exact ⟨le_rfl, by omega⟩⟩
              exact ⟨ParamLe.clique ⟨r, hr0⟩ (isCliqueOn_of_card_le_one hc1) (by simp),
                ParamLe.clique ⟨r, hr0⟩ (isCliqueOn_of_card_le_one hc1) (by simp; omega)⟩
            | succ i =>
              have hno_i : ¬ HasRedDomCliqueModel
                  (G.induce (windowSet T (bfsLayerOn G T r) 1 (i + 1) : Set V)) (t + 3) :=
                fun h => hTno (redDom_bfs_lift hTconn hr (by omega) (by omega) h)
              exact bfs_le_of_not_redDom_on (t + 3) (by omega) hno_i
          exact ⟨ParamLe.lay hTconn hcl _ (isLayeringOn_bfsLayerOn G T r) hprop
              (fun _ => ⟨r, hr, fun _ _ => rfl⟩) (fun i => (hw i).1),
            ParamLe.lay hTconn hcl _ (isLayeringOn_bfsLayerOn G T r) hprop
              (fun _ => ⟨r, hr, fun _ _ => rfl⟩) (fun i => (hw i).2)⟩
      exact ⟨ParamLe.of_all_components fun C => (hcomp C).1,
        ParamLe.of_all_components fun C => (hcomp C).2⟩

theorem bfs_le_of_not_redDom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t) (hno : ¬ HasRedDomCliqueModel G t) :
    bfsStarLe G 1 (t - 2) ∧ bfsLe G 1 (t - 1) ∧ layLe G 1 (t - 1) := by
  have hnoU : ¬ HasRedDomCliqueModel (G.induce ((Finset.univ : Finset V) : Set V)) t :=
    fun h => hno (hasRedDomCliqueModel_of_hom ⟨Subtype.val, fun h => h⟩ Subtype.val_injective h)
  have ⟨h1, h2⟩ := bfs_le_of_not_redDom_on t ht hnoU
  exact ⟨h1, h2, h2.to_nonbfs⟩

end BfsModelLifting

/-! ### 4. Subtree Helly Property & Treewidth vs Clique Minors -/

section TreewidthHelly

/-- First entry point of a walk into a set `P` (assuming the endpoint is in `P`). -/
private theorem walk_first_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : V → Prop) [DecidablePred P] :
    ∀ {a b : V} (w : G.Walk a b), P b →
      ∃ (z : V) (hz : z ∈ w.support), P z ∧
        ∀ x ∈ (w.takeUntil z hz).support, x ≠ z → ¬ P x
  | a, _, .nil, ha => ⟨a, by simp, ha, fun x hx hne => by simp at hx; exact absurd hx hne⟩
  | a, _, .cons hadj r, hb => by
    by_cases ha : P a
    · exact ⟨a, by simp, ha, fun x hx hne => by simp at hx; exact absurd hx hne⟩
    · obtain ⟨z, hz, hPz, hmin⟩ := walk_first_mem P r hb
      refine ⟨z, List.mem_cons_of_mem _ hz, hPz, fun x hx hne => ?_⟩
      have hza : z ≠ a := fun h => ha (h ▸ hPz)
      have htu : (Walk.cons hadj r).takeUntil z (List.mem_cons_of_mem _ hz) =
          Walk.cons hadj (r.takeUntil z hz) := by
        dsimp only [Walk.takeUntil]
        split_ifs with heq
        · exact absurd heq.symm hza
        · rfl
      rw [htu, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact hmin x hx' hne

/-- In a tree `T`, if `F` is a connected `Finset` and `y ∈ F` minimizes `T.dist x₀ y`,
    then `y` lies on every simple path from `x₀` to any `z ∈ F`. -/
private theorem tree_min_dist_on_path {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (x₀ : V) {F : Finset V} (hFconn : (T.induce (F : Set V)).Connected)
    {y z : V} (hy : y ∈ F) (hz : z ∈ F) (hymin : ∀ w ∈ F, T.dist x₀ y ≤ T.dist x₀ w)
    (p : T.Walk x₀ z) (hp : p.IsPath) : y ∈ p.support := by
  classical
  obtain ⟨r0, hr0_len⟩ := (hT.1 x₀ y).exists_walk_length_eq_dist
  let r := r0.bypass
  have hr_isPath : r.IsPath := r0.bypass_isPath
  have hr_len : r.length = T.dist x₀ y :=
    le_antisymm ((Walk.length_bypass_le_length r0).trans hr0_len.le) (SimpleGraph.dist_le r)
  obtain ⟨q0⟩ := hFconn ⟨y, hy⟩ ⟨z, hz⟩
  let q := q0.bypass.map ⟨Subtype.val, fun h => h⟩
  have hq_path : q.IsPath := (Walk.isPath_def _).mpr (by
    rw [Walk.support_map]; exact q0.bypass_isPath.support_nodup.map Subtype.val_injective)
  have hq_sub : ∀ x ∈ q.support, x ∈ F := fun x hx => by
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := hx; exact hv
  obtain ⟨w, hw_r, hw_q, hfirst⟩ :=
    walk_first_mem (fun x => x ∈ q.support) r (Walk.start_mem_support q)
  have hpref_len : (r.takeUntil w hw_r).length ≤ r.length := by
    have := congrArg Walk.length (Walk.take_spec r hw_r); rw [Walk.length_append] at this; omega
  have hdw : T.dist x₀ y ≤ T.dist x₀ w := hymin w (hq_sub w hw_q)
  have hdw_le : T.dist x₀ w ≤ (r.takeUntil w hw_r).length := SimpleGraph.dist_le _
  have hdrop0 : (r.dropUntil w hw_r).length = 0 := by
    have := congrArg Walk.length (Walk.take_spec r hw_r); rw [Walk.length_append] at this; omega
  have hwy : w = y := Walk.eq_of_length_eq_zero hdrop0
  subst hwy
  have hr_path : (r.takeUntil w hw_r).IsPath := hr_isPath.takeUntil hw_r
  let comb := (r.takeUntil w hw_r).append q
  have hcomb_path : comb.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hr_path.support_nodup, hq_path.support_nodup.tail, fun a ha b hb hab => ?_⟩
    subst hab
    have hbq : a ∈ q.support := List.mem_of_mem_tail hb
    have hne : a ≠ w := by
      intro heq; subst heq
      cases hqq : q with
      | nil => simp [hqq] at hb
      | cons _ rest =>
        have hnd := hq_path.support_nodup; rw [hqq, Walk.support_cons, List.nodup_cons] at hnd
        rw [hqq, Walk.support_cons, List.tail_cons] at hb
        exact hnd.1 hb
    exact hfirst a ha hne hbq
  have heq : comb = p :=
    congrArg Subtype.val ((hT.2.subsingleton_path _ _).elim ⟨comb, hcomb_path⟩ ⟨p, hp⟩)
  rw [← heq, Walk.support_append]
  exact List.mem_append_left _ (Walk.end_mem_support _)

/-- Helly property for nonempty pairwise-intersecting connected vertex sets in a finite tree. -/
theorem subtree_helly {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : ℕ} (hr : 0 < r) (F : Fin r → Finset V)
    (hne : ∀ α, (F α).Nonempty)
    (hconn : ∀ α, (T.induce (F α : Set V)).Connected)
    (hint : ∀ α β, (F α ∩ F β).Nonempty) :
    ∃ x : V, ∀ α : Fin r, x ∈ F α := by
  classical
  obtain ⟨x₀⟩ := hT.1.nonempty
  choose top htop_mem htop_min using fun α =>
    Finset.exists_min_image (F α) (fun x => T.dist x₀ x) (hne α)
  obtain ⟨α₀, _, hα₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun α => T.dist x₀ (top α)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  refine ⟨top α₀, fun β => ?_⟩
  obtain ⟨z, hz⟩ := hint α₀ β
  obtain ⟨hzα, hzβ⟩ := Finset.mem_inter.mp hz
  obtain ⟨p, hp⟩ := (hT.1 x₀ z).exists_isPath
  have h1 : top α₀ ∈ p.support :=
    tree_min_dist_on_path hT x₀ (hconn α₀) (htop_mem α₀) hzα (htop_min α₀) p hp
  have h2 : top β ∈ p.support :=
    tree_min_dist_on_path hT x₀ (hconn β) (htop_mem β) hzβ (htop_min β) p hp
  have hd_eq : ∀ {y : V} (hy : y ∈ p.support), (p.takeUntil y hy).length = T.dist x₀ y := by
    intro y hy
    obtain ⟨w, hw⟩ := (hT.1 x₀ y).exists_walk_length_eq_dist
    have hwp : w.bypass = p.takeUntil y hy :=
      congrArg Subtype.val
        ((hT.2.subsingleton_path _ _).elim ⟨w.bypass, w.bypass_isPath⟩ ⟨_, hp.takeUntil hy⟩)
    have hle1 : (p.takeUntil y hy).length ≤ T.dist x₀ y := by
      rw [← hwp, ← hw]; exact Walk.length_bypass_le_length w
    exact le_antisymm hle1 (SimpleGraph.dist_le _)
  have h1_in_drop : top α₀ ∈ (p.dropUntil (top β) h2).support := by
    have hsup : p.support = (p.takeUntil (top β) h2).support ++
        (p.dropUntil (top β) h2).support.tail := by
      have := congrArg Walk.support (Walk.take_spec p h2); rw [Walk.support_append] at this
      exact this.symm
    rw [hsup, List.mem_append] at h1
    rcases h1 with hpre | htail
    · have hle : T.dist x₀ (top α₀) ≤ T.dist x₀ (top β) := by
        rw [← hd_eq h2]
        have := congrArg Walk.length (Walk.take_spec (p.takeUntil (top β) h2) hpre)
        rw [Walk.length_append] at this
        exact (SimpleGraph.dist_le ((p.takeUntil (top β) h2).takeUntil (top α₀) hpre)).trans
          (by omega)
      have hge := hα₀_max β (Finset.mem_univ β)
      have hdrop0 : ((p.takeUntil (top β) h2).dropUntil (top α₀) hpre).length = 0 := by
        have h1' := congrArg Walk.length (Walk.take_spec (p.takeUntil (top β) h2) hpre)
        rw [Walk.length_append] at h1'
        have h2' := hd_eq h2
        have h3' : T.dist x₀ (top α₀) ≤ ((p.takeUntil (top β) h2).takeUntil (top α₀) hpre).length :=
          SimpleGraph.dist_le _
        omega
      have heq : top α₀ = top β := Walk.eq_of_length_eq_zero hdrop0
      rw [heq]; exact Walk.start_mem_support _
    · exact List.mem_of_mem_tail htail
  obtain ⟨q0⟩ := (hconn β) ⟨top β, htop_mem β⟩ ⟨z, hzβ⟩
  let q := q0.bypass.map ⟨Subtype.val, fun h => h⟩
  have hq_path : q.IsPath := (Walk.isPath_def _).mpr (by
    rw [Walk.support_map]; exact q0.bypass_isPath.support_nodup.map Subtype.val_injective)
  have hq_eq : p.dropUntil (top β) h2 = q :=
    congrArg Subtype.val ((hT.2.subsingleton_path _ _).elim ⟨_, hp.dropUntil h2⟩ ⟨q, hq_path⟩)
  rw [hq_eq, Walk.support_map, List.mem_map] at h1_in_drop
  obtain ⟨⟨v, hv⟩, _, rfl⟩ := h1_in_drop; exact hv

/-- Every graph of treewidth `≤ k` is `K_{k+2}`-minor-free (`¬ HasCliqueModel G (k + 2)`). -/
theorem not_hasCliqueModel_of_treewidth {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (htw : HasTreewidthLe G k) : ¬ HasCliqueModel G (k + 2) := by
  classical
  obtain ⟨m, hm, T, hT, B, hcov, hedge, hsub, hbag⟩ := htw
  rintro ⟨M, hMtree, hMdisj, hMlink⟩
  let F : Fin (k + 2) → Finset (Fin m) := fun α =>
    Finset.univ.filter fun x => ∃ u ∈ (M α).verts, u ∈ B x
  have hFne : ∀ α, (F α).Nonempty := fun α => by
    obtain ⟨u, hu⟩ := (hMtree α).1; obtain ⟨x, hx⟩ := hcov u
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hx⟩⟩
  have hFconn : ∀ α, (T.induce (F α : Set (Fin m))).Connected := fun α => by
    have : Nonempty (F α : Set (Fin m)) := ⟨⟨(hFne α).choose, (hFne α).choose_spec⟩⟩
    have hsame_u : ∀ (u : V) (hu : u ∈ (M α).verts) (x y : Fin m)
        (hx : u ∈ B x) (hy : u ∈ B y),
        (T.induce (F α : Set (Fin m))).Reachable
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hx⟩⟩
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hy⟩⟩ := by
      intro u hu x y hx hy
      obtain ⟨w⟩ := hsub u ⟨x, hx⟩ ⟨y, hy⟩
      let fMap : T.induce {z | u ∈ B z} →g T.induce (F α : Set (Fin m)) :=
        ⟨fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, z.2⟩⟩, fun h => h⟩
      exact ⟨w.map fMap⟩
    refine Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
    obtain ⟨u, huM, huB⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨v, hvM, hvB⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨w⟩ := (hMtree α).2.1 ⟨u, huM⟩ ⟨v, hvM⟩
    have hstep : ∀ {a b : (M α).verts}, (M α).coe.Walk a b →
        ∀ {xa xb : Fin m} (hxa : a.1 ∈ B xa) (hxb : b.1 ∈ B xb),
          (T.induce (F α : Set (Fin m))).Reachable
            ⟨xa, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1, a.2, hxa⟩⟩
            ⟨xb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1, b.2, hxb⟩⟩ := by
      intro a b w; induction w with
      | @nil c => intro xa xb hxa hxb; exact hsame_u c.1 c.2 xa xb hxa hxb
      | @cons a c _ hac _ ih =>
        intro xa xb hxa hxb
        obtain ⟨xm, hma, hmc⟩ := hedge a.1 c.1 ((M α).adj_sub hac)
        exact (hsame_u a.1 a.2 xa xm hxa hma).trans (ih hmc hxb)
    exact hstep w huB hvB
  have hFint : ∀ α β, (F α ∩ F β).Nonempty := fun α β => by
    by_cases h : α = β
    · subst h; simpa using hFne α
    · obtain ⟨u, hu, v, hv, huv⟩ := hMlink α β h
      obtain ⟨x, hux, hvx⟩ := hedge u v huv
      exact ⟨x, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hux⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hvx⟩⟩⟩
  obtain ⟨x, hx⟩ := subtree_helly hT (by omega) F hFne hFconn hFint
  choose g hgM hgB using fun α => (Finset.mem_filter.mp (hx α)).2
  have hginj : Function.Injective g := fun α β heq => by
    by_contra hne
    exact Set.disjoint_left.mp (hMdisj α β hne) (hgM α) (heq ▸ hgM β)
  have hle : k + 2 ≤ (B x).card := by
    calc k + 2 = (Finset.univ : Finset (Fin (k + 2))).card := by simp
      _ ≤ (B x).card := Finset.card_le_card_of_injOn g (fun α _ => hgB α)
          (fun _ _ _ _ h => hginj h)
  have := hbag x; omega

end TreewidthHelly

/-! ### 5. Cut-Vertex Odd-Minor Closure & `sepGraph` Odd-`K_t`-Minor-Freeness -/

section OddMinorCutVertex

/-- Restrict a subgraph `S` of `G` to an induced vertex subset `A`. -/
def subgraphRestrict {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) (A : Set V) :
    (G.induce A).Subgraph where
  verts := {x : A | x.1 ∈ S.verts}
  Adj x y := S.Adj x.1 y.1
  adj_sub h := S.adj_sub h
  edge_vert h := S.edge_vert h
  symm := ⟨fun _ _ h => S.symm.symm _ _ h⟩

/-- Any walk from outside `A` into `A` across a single cut vertex `v ∈ A` visits `v`. -/
private theorem walk_hit_cut {V : Type*} {G : SimpleGraph V} {A : Set V} {v : V}
    (hcut : ∀ x y, G.Adj x y → x ∈ A → y ∉ A → x = v) :
    ∀ {a b : V} (w : G.Walk a b), a ∉ A → b ∈ A → v ∈ w.support
  | _, _, .nil, ha, hb => absurd hb ha
  | a, _, .cons (v := c) hadj r, ha, hb => by
    by_cases hc : c ∈ A
    · have hcv : c = v := hcut c a hadj.symm hc ha
      exact List.mem_cons_of_mem _ (hcv ▸ Walk.start_mem_support r)
    · exact List.mem_cons_of_mem _ (walk_hit_cut hcut r hc hb)

/-- A simple path in `G` with both endpoints in `A` cannot leave `A` through a single cut vertex. -/
private theorem walk_stay_in_cut {V : Type*} {G : SimpleGraph V} {A : Set V} {v : V}
    (hcut : ∀ x y, G.Adj x y → x ∈ A → y ∉ A → x = v) :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → a ∈ A → b ∈ A → ∀ z ∈ p.support, z ∈ A
  | _, _, .nil, _, ha, _, _, hz => by simp at hz; exact hz ▸ ha
  | a, _, .cons (v := c) hadj r, hp, ha, hb, z, hz => by
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzr
    · exact ha
    · by_cases hc : c ∈ A
      · exact walk_stay_in_cut hcut r hp.of_cons hc hb z hzr
      · have hav : a = v := hcut a c hadj ha hc
        have hv_r : v ∈ r.support := walk_hit_cut hcut r hc hb
        have hnd := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact absurd (hav ▸ hv_r) hnd.1

/-- Lift a walk in `S.coe` staying inside `A` to a walk in `(subgraphRestrict S A).coe`. -/
private def liftWalkRestrict {V : Type*} {G : SimpleGraph V} {S : G.Subgraph} {A : Set V} :
    ∀ {x y : S.verts} (w : S.coe.Walk x y),
      (∀ z ∈ w.support, z.1 ∈ A) → (hx : x.1 ∈ A) → (hy : y.1 ∈ A) →
      (subgraphRestrict S A).coe.Walk ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩
  | _, _, .nil, _, _, _ => .nil
  | x, _, .cons (v := c) hadj r, hsub, hx, hy =>
    have hc : c.1 ∈ A := hsub c (List.mem_cons_of_mem _ (Walk.start_mem_support r))
    have hadj' : (subgraphRestrict S A).coe.Adj ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨c.1, hc⟩, c.2⟩ := hadj
    .cons hadj' (liftWalkRestrict r (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) hc hy)

/-- Restricting a tree subgraph `S` across a single cut vertex `v` preserves `IsTree`
    whenever `S.verts ∩ A` is nonempty. -/
theorem subgraphRestrict_cut_isTree {V : Type*} {G : SimpleGraph V} {S : G.Subgraph}
    {A : Set V} {v : V} (hcut : ∀ x y, G.Adj x y → x ∈ A → y ∉ A → x = v)
    (hStree : S.coe.IsTree) (hne : (S.verts ∩ A).Nonempty) :
    (subgraphRestrict S A).coe.IsTree := by
  classical
  constructor
  · obtain ⟨w₀, hwS, hwA⟩ := hne
    have : Nonempty (subgraphRestrict S A).verts := ⟨⟨⟨w₀, hwA⟩, hwS⟩⟩
    refine Connected.mk fun ⟨⟨x, hxA⟩, hxS⟩ ⟨⟨y, hyA⟩, hyS⟩ => ?_
    obtain ⟨p, hp⟩ := (hStree.1 ⟨x, hxS⟩ ⟨y, hyS⟩).exists_isPath
    have hstay : ∀ z ∈ p.support, z.1 ∈ A := by
      let fS : S.coe →g G := ⟨Subtype.val, fun h => S.adj_sub h⟩
      have hpG : (p.map fS).IsPath := (Walk.isPath_def _).mpr (by
        rw [Walk.support_map]; exact hp.support_nodup.map Subtype.val_injective)
      intro z hz
      exact walk_stay_in_cut hcut (p.map fS) hpG hxA hyA z.1
        (by rw [Walk.support_map]; exact List.mem_map_of_mem hz)
    exact ⟨liftWalkRestrict p hstay hxA hyA⟩
  · intro x c hc
    let fR : (subgraphRestrict S A).coe →g S.coe := ⟨fun z => ⟨z.1.1, z.2⟩, fun h => h⟩
    have hfR_inj : Function.Injective fR := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : S.verts => z.1) h))
    exact hStree.2 (c.map fR) (hc.map hfR_inj)

/-- Helper: if every branch tree of an odd `K_t`-model hits `A` across a cut vertex `v`,
    restricting all branch trees to `A` yields an odd `K_t`-model in `G.induce A`. -/
private theorem hasOddCliqueModel_restrict_of_all_hit {V : Type*} {G : SimpleGraph V}
    {A : Set V} {v : V} (hv : v ∈ A) (hcut : ∀ x y, G.Adj x y → x ∈ A → y ∉ A → x = v)
    {t : ℕ} {T : Fin t → G.Subgraph} {σ : V → Bool}
    (htree : ∀ α, (T α).verts.Nonempty ∧ (T α).coe.IsTree)
    (hdisj : ∀ α β, α ≠ β → Disjoint (T α).verts (T β).verts)
    (hbich : ∀ α u w, (T α).Adj u w → σ u ≠ σ w)
    (hlink : ∀ α β, α ≠ β → ∃ u ∈ (T α).verts, ∃ w ∈ (T β).verts, G.Adj u w ∧ σ u = σ w)
    (hhit : ∀ α, ((T α).verts ∩ A).Nonempty) :
    HasOddCliqueModel (G.induce A) t := by
  have hcross_v : ∀ α u, u ∈ (T α).verts → u ∉ A → v ∈ (T α).verts := by
    intro α u huT huA
    obtain ⟨a, haT, haA⟩ := hhit α
    obtain ⟨w⟩ := (htree α).2.1 ⟨u, huT⟩ ⟨a, haT⟩
    let fT : (T α).coe →g G := ⟨Subtype.val, fun h => (T α).adj_sub h⟩
    have hmem := walk_hit_cut hcut (w.map fT) huA haA
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨⟨z, hzT⟩, _, rfl⟩ := hmem; exact hzT
  refine ⟨fun α => subgraphRestrict (T α) A, fun x => σ x.1, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨a, haT, haA⟩ := hhit α
    exact ⟨⟨⟨a, haA⟩, haT⟩, subgraphRestrict_cut_isTree hcut (htree α).2 ⟨a, haT, haA⟩⟩
  · intro α β hne; rw [Set.disjoint_left]
    rintro ⟨x, _⟩ hxα hxβ
    exact Set.disjoint_left.mp (hdisj α β hne) hxα hxβ
  · intro α x y hxy; exact hbich α x.1 y.1 hxy
  · intro α β hne
    obtain ⟨u, huT, w, hwT, huw, hσ⟩ := hlink α β hne
    have huA : u ∈ A := by
      by_contra huN
      have hvα : v ∈ (T α).verts := hcross_v α u huT huN
      have hwN : w ∉ A := fun hwA => by
        have hwv : w = v := hcut w u huw.symm hwA huN
        exact Set.disjoint_left.mp (hdisj α β hne) hvα (hwv ▸ hwT)
      exact Set.disjoint_left.mp (hdisj α β hne) hvα (hcross_v β w hwT hwN)
    have hwA : w ∈ A := by
      by_contra hwN
      have hvβ : v ∈ (T β).verts := hcross_v β w hwT hwN
      have huv : u = v := hcut u w huw huA hwN
      exact Set.disjoint_left.mp (hdisj α β hne) (huv ▸ huT) hvβ
    exact ⟨⟨u, huA⟩, huT, ⟨w, hwA⟩, hwT, huw, hσ⟩

/-- Cut-vertex closure of `¬ HasOddCliqueModel _ t`: if `A ∪ B = univ` meet only at `v`
    with no edges between `A \ {v}` and `B \ {v}`, any odd `K_t`-model lies inside `A` or `B`. -/
theorem hasOddCliqueModel_of_cutVertex {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {v : V} (hvA : v ∈ A) (hvB : v ∈ B)
    (hcov : ∀ x, x ∈ A ∨ x ∈ B) (hinter : ∀ x, x ∈ A → x ∈ B → x = v)
    (hcutA : ∀ x y, G.Adj x y → x ∈ A → y ∉ A → x = v)
    {t : ℕ} (h : HasOddCliqueModel G t) :
    HasOddCliqueModel (G.induce A) t ∨ HasOddCliqueModel (G.induce B) t := by
  classical
  have hcutB : ∀ x y, G.Adj x y → x ∈ B → y ∉ B → x = v := by
    intro x y hxy hxB hyB
    have hyA : y ∈ A := (hcov y).resolve_right hyB
    by_cases hxA : x ∈ A
    · exact hinter x hxA hxB
    · have hyv : y = v := hcutA y x hxy.symm hyA hxA
      exact absurd (hyv ▸ hvB) hyB
  obtain ⟨T, σ, htree, hdisj, hbich, hlink⟩ := h
  by_cases hall : ∀ α, ((T α).verts ∩ A).Nonempty
  · exact Or.inl (hasOddCliqueModel_restrict_of_all_hit hvA hcutA htree hdisj hbich hlink hall)
  · right
    push Not at hall
    obtain ⟨α₀, hα₀⟩ := hall
    have hhitB : ∀ β, ((T β).verts ∩ B).Nonempty := by
      intro β
      by_cases hβ : β = α₀
      · subst hβ; obtain ⟨u, hu⟩ := (htree β).1
        have huA : u ∉ A := fun h => Set.eq_empty_iff_forall_notMem.mp hα₀ u ⟨hu, h⟩
        exact ⟨u, hu, (hcov u).resolve_left huA⟩
      · obtain ⟨u, hu, w, hw, huw, _⟩ := hlink α₀ β (Ne.symm hβ)
        have huA : u ∉ A := fun h => Set.eq_empty_iff_forall_notMem.mp hα₀ u ⟨hu, h⟩
        have hwB : w ∈ B := by
          by_cases hwA : w ∈ A
          · exact (hcutA w u huw.symm hwA huA) ▸ hvB
          · exact (hcov w).resolve_left hwA
        exact ⟨w, hw, hwB⟩
    exact hasOddCliqueModel_restrict_of_all_hit hvB hcutB htree hdisj hbich hlink hhitB

/-- Deleting a single vertex drops the maximum odd-clique-model size by at most `1`. -/
theorem hasOddCliqueModel_delete_vertex {V : Type*} {G : SimpleGraph V} (v : V) {t : ℕ}
    (h : HasOddCliqueModel G (t + 1)) :
    HasOddCliqueModel (G.induce {x : V | x ≠ v}) t := by
  classical
  obtain ⟨T, σ, htree, hdisj, hbich, hlink⟩ := h
  have hpick : ∃ α₀ : Fin (t + 1), ∀ β : Fin t, v ∉ (T (α₀.succAbove β)).verts := by
    by_cases hv : ∃ α₀, v ∈ (T α₀).verts
    · obtain ⟨α₀, hα₀⟩ := hv
      exact ⟨α₀, fun β hβ =>
        Set.disjoint_left.mp (hdisj _ _ (Fin.succAbove_ne α₀ β)) hβ hα₀⟩
    · push Not at hv; exact ⟨0, fun β => hv _⟩
  obtain ⟨α₀, hmiss⟩ := hpick
  let A : Set V := {x : V | x ≠ v}
  have hsub_A : ∀ β : Fin t, ∀ x ∈ (T (α₀.succAbove β)).verts, x ∈ A :=
    fun β x hx heq => hmiss β (heq ▸ hx)
  refine ⟨fun β => subgraphRestrict (T (α₀.succAbove β)) A, fun x => σ x.1, ?_, ?_, ?_, ?_⟩
  · intro β
    obtain ⟨u, hu⟩ := (htree (α₀.succAbove β)).1
    refine ⟨⟨⟨u, hsub_A β u hu⟩, hu⟩, ?_⟩
    let S := T (α₀.succAbove β)
    let eS : (subgraphRestrict S A).coe ≃g S.coe := {
      toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, hsub_A β z.1 z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
    have htreeS := (htree (α₀.succAbove β)).2
    constructor
    · have : Nonempty (subgraphRestrict S A).verts := ⟨⟨⟨u, hsub_A β u hu⟩, hu⟩⟩
      exact Connected.mk fun x y => by
        obtain ⟨w⟩ := htreeS.1 (eS x) (eS y)
        exact ⟨(w.map eS.symm.toHom).copy rfl rfl⟩
    · intro x c hc
      exact htreeS.2 (c.map eS.toHom) (hc.map eS.injective)
  · intro β γ hne; rw [Set.disjoint_left]; rintro ⟨x, _⟩ h1 h2
    exact Set.disjoint_left.mp (hdisj _ _ fun e => hne (Fin.succAbove_right_injective e)) h1 h2
  · intro β x y hxy; exact hbich _ x.1 y.1 hxy
  · intro β γ hne
    obtain ⟨u, hu, w, hw, huw, hσ⟩ := hlink _ _
      (fun e => hne (Fin.succAbove_right_injective e))
    exact ⟨⟨u, hsub_A β u hu⟩, hu, ⟨w, hsub_A γ w hw⟩, hw, huw, hσ⟩

/-- Peeling hanging rays of length `D ≥ 1` off a graph `H` preserves odd-`K_s`-minor-freeness
    for all `s ≥ 3` (each individual ray is a path, hence bipartite). -/
private theorem hasOddCliqueModel_rays_off {VH : Type*} [Fintype VH] [DecidableEq VH]
    {H : SimpleGraph VH} {D s : ℕ} (hD : 1 ≤ D) (hs : 3 ≤ s)
    {G : SimpleGraph (VH × Fin D)}
    (hG : ∀ u v : VH, ∀ a b : Fin D, G.Adj (u, a) (v, b) →
      (u = v ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ∨
      (a.val + 1 = D ∧ b.val + 1 = D ∧ H.Adj u v))
    (hmod : HasOddCliqueModel G s) : HasOddCliqueModel H s := by
  classical
  let sTop : Fin D := ⟨D - 1, by omega⟩
  let keep (R : Finset VH) : Set (VH × Fin D) := {p | p.2.val + 1 = D ∨ p.1 ∈ R}
  have hpeel : ∀ n : ℕ, ∀ R : Finset VH, R.card = n →
      HasOddCliqueModel (G.induce (keep R)) s → HasOddCliqueModel (G.induce (keep ∅)) s := by
    intro n; induction n with
    | zero =>
      intro R hR h; rw [Finset.card_eq_zero.mp hR] at h; exact h
    | succ n ih =>
      intro R hR h
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      let v₀ : (keep R) := ⟨(u₀, sTop), Or.inl (by dsimp [sTop]; omega)⟩
      let A : Set (keep R) := {z | z.1.2.val + 1 = D ∨ z.1.1 ∈ R.erase u₀}
      let B : Set (keep R) := {z | z.1.1 = u₀}
      have hcut := hasOddCliqueModel_of_cutVertex (G := G.induce (keep R)) (A := A) (B := B)
        (v := v₀) (Or.inl (by dsimp [v₀, sTop]; omega)) rfl
        (fun ⟨⟨u, a⟩, hm⟩ => by
          by_cases hu : u = u₀
          · exact Or.inr hu
          · left; rcases hm with htop | huR
            · exact Or.inl htop
            · exact Or.inr (Finset.mem_erase.mpr ⟨hu, huR⟩))
        (fun ⟨⟨u, a⟩, _⟩ hA hB => by
          dsimp only [B] at hB; subst hB
          rcases hA with htop | hmem
          · dsimp only at htop
            exact Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp only [v₀, sTop]; omega)))
          · exact absurd (Finset.mem_erase.mp hmem).1 (not_not.mpr rfl))
        (fun ⟨⟨u, a⟩, _⟩ ⟨⟨w, b⟩, hwm⟩ hadj hA hB => by
          have hw : w = u₀ ∧ b.val + 1 ≠ D := by
            by_contra hneg; apply hB
            by_cases hb : b.val + 1 = D
            · exact Or.inl hb
            · right; exact Finset.mem_erase.mpr ⟨fun e => hneg ⟨e, hb⟩, hwm.resolve_left hb⟩
          rcases hG u w a b hadj with ⟨rfl, _⟩ | ⟨_, hbtop, _⟩
          · rcases hA with hatop | hmem
            · dsimp only at hatop
              exact Subtype.ext (Prod.ext hw.1 (Fin.ext (by dsimp only [v₀, sTop]; omega)))
            · exact absurd hw.1 (Finset.mem_erase.mp hmem).1
          · exact absurd hbtop hw.2)
        h
      rcases hcut with hAmod | hBmod
      · let fA : (G.induce (keep R)).induce A →g G.induce (keep (R.erase u₀)) :=
          ⟨fun z => ⟨z.1.1, z.2⟩, fun h => h⟩
        refine ih (R.erase u₀) (by rw [Finset.card_erase_of_mem hu₀]; omega)
          (hasOddCliqueModel_of_hom fA (fun _ _ e =>
            Subtype.ext (Subtype.ext (congrArg (fun z : keep (R.erase u₀) => z.1) e))) hAmod)
      · exfalso
        have hbip : IsBipartite ((G.induce (keep R)).induce B) := by
          refine ⟨SimpleGraph.Coloring.mk
            (fun z => ⟨z.1.1.2.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
          rintro ⟨⟨⟨u, a⟩, _⟩, hx⟩ ⟨⟨⟨w, b⟩, _⟩, hy⟩ hxy heq
          have hxu : u = u₀ := hx
          have hyw : w = u₀ := hy
          have hmod_eq : a.val % 2 = b.val % 2 := Fin.mk.inj heq
          rcases hG u w a b hxy with ⟨_, hstep | hstep⟩ | ⟨_, _, hH⟩
          · omega
          · omega
          · rw [hxu, hyw] at hH; exact H.loopless.irrefl u₀ hH
        exact not_hasOddCliqueModel_three_of_bipartite hbip (hasOddCliqueModel_mono hs hBmod)
  let fInit : G →g G.induce (keep Finset.univ) :=
    ⟨fun p => ⟨p, Or.inr (Finset.mem_univ p.1)⟩, fun h => h⟩
  have h0 := hpeel (Finset.univ : Finset VH).card Finset.univ rfl
    (hasOddCliqueModel_of_hom fInit (fun _ _ e => congrArg (fun z : keep Finset.univ => z.1) e) hmod)
  let fH : G.induce (keep ∅) →g H :=
    ⟨fun z => z.1.1, by
      rintro ⟨⟨u, a⟩, ha⟩ ⟨⟨w, b⟩, hb⟩ hxy
      have hx : a.val + 1 = D := ha.resolve_right (by simp)
      have hy : b.val + 1 = D := hb.resolve_right (by simp)
      rcases hG u w a b hxy with ⟨_, h1 | h1⟩ | ⟨_, _, hH⟩
      · omega
      · omega
      · exact hH⟩
  have hfH_inj : Function.Injective fH := by
    rintro ⟨⟨u, a⟩, ha⟩ ⟨⟨w, b⟩, hb⟩ heq
    have haD : a.val + 1 = D := ha.resolve_right (by simp)
    have hbD : b.val + 1 = D := hb.resolve_right (by simp)
    have heq_ab : a.val = b.val := by omega
    exact Subtype.ext (Prod.ext heq (Fin.ext heq_ab))
  exact hasOddCliqueModel_of_hom fH hfH_inj h0

/-- **`hubBlock` odd-`K_t`-minor closure (`t ≥ 4, D ≥ 1`):**
    any odd `K_t`-model in `hubBlock J a D H` gives either an odd `K_t`-model in `J`
    or an odd `K_{t-1}`-model in `H`. -/
theorem hasOddCliqueModel_hubBlock {VJ VH : Type*} [Fintype VH] [DecidableEq VH]
    {k D t : ℕ} (hD : 1 ≤ D) (ht : 4 ≤ t)
    {J : SimpleGraph VJ} {a : Fin k → VJ} {H : SimpleGraph VH}
    (h : HasOddCliqueModel (hubBlock J a D H) t) :
    HasOddCliqueModel J t ∨ HasOddCliqueModel H (t - 1) := by
  classical
  let keep (m : ℕ) : Set (HubVert VJ VH k D) :=
    {x | match x with | .inl _ => True | .inr (i, _, _) => i.val < m}
  have hpeel : ∀ m : ℕ, m ≤ k →
      HasOddCliqueModel ((hubBlock J a D H).induce (keep m)) t →
      HasOddCliqueModel J t ∨ HasOddCliqueModel H (t - 1) := by
    intro m; induction m with
    | zero =>
      intro _ hm
      left
      let fJ : (hubBlock J a D H).induce (keep 0) →g J :=
        ⟨fun z => match z with
          | ⟨.inl x, _⟩ => x
          | ⟨.inr (i, _, _), hi⟩ => absurd hi (by simp [keep]),
         fun {x y} hxy => by
           rcases x with ⟨x | ⟨i, _, _⟩, hx⟩ <;> rcases y with ⟨y | ⟨j, _, _⟩, hy⟩
           · exact hxy
           · simp [keep] at hy
           · simp [keep] at hx
           · simp [keep] at hx⟩
      have hfJ_inj : Function.Injective fJ := by
        rintro ⟨x | ⟨i, _, _⟩, hx⟩ ⟨y | ⟨j, _, _⟩, hy⟩ heq
        · exact Subtype.ext (congrArg Sum.inl heq)
        · simp [keep] at hy
        · simp [keep] at hx
        · simp [keep] at hx
      exact hasOddCliqueModel_of_hom fJ hfJ_inj hm
    | succ m ih =>
      intro hmk hm
      let i₀ : Fin k := ⟨m, by omega⟩
      let v₀ : keep (m + 1) := ⟨.inl (a i₀), trivial⟩
      let A : Set (keep (m + 1)) :=
        {z | match z.1 with | .inl _ => True | .inr (i, _, _) => i.val < m}
      let B : Set (keep (m + 1)) :=
        {z | z.1 = .inl (a i₀) ∨ ∃ u s, z.1 = .inr (i₀, u, s)}
      have hcut := hasOddCliqueModel_of_cutVertex
        (G := (hubBlock J a D H).induce (keep (m + 1))) (A := A) (B := B) (v := v₀)
        trivial (Or.inl rfl)
        (fun ⟨x, hx⟩ => by
          rcases x with y | ⟨i, u, s⟩
          · exact Or.inl trivial
          · dsimp [keep] at hx
            by_cases hi : i.val = m
            · exact Or.inr (Or.inr ⟨u, s, congrArg Sum.inr (Prod.ext (Fin.ext hi) rfl)⟩)
            · exact Or.inl (show i.val < m by omega))
        (fun ⟨x, _⟩ hA hB => by
          rcases hB with rfl | ⟨u, s, rfl⟩
          · rfl
          · change i₀.val < m at hA; dsimp only [i₀] at hA; omega)
        (fun ⟨x, hx⟩ ⟨y, hy⟩ hxy hA hyNA => by
          rcases y with y' | ⟨j, u, s⟩
          · exact absurd trivial hyNA
          · have hjm : j.val = m := by dsimp [keep] at hy; dsimp [A] at hyNA; omega
            rcases x with x' | ⟨i, u', s'⟩
            · have hxa : x' = a j := hxy.1
              have hji : j = i₀ := Fin.ext hjm
              exact Subtype.ext (congrArg Sum.inl (hxa.trans (congrArg a hji)))
            · have hij : i = j := hxy.1
              dsimp [A] at hA; omega)
        hm
      rcases hcut with hAmod | hBmod
      · let fA : ((hubBlock J a D H).induce (keep (m + 1))).induce A →g
            (hubBlock J a D H).induce (keep m) :=
          ⟨fun z => ⟨z.1.1, z.2⟩, fun h => h⟩
        exact ih (by omega) (hasOddCliqueModel_of_hom fA (fun _ _ e =>
          Subtype.ext (Subtype.ext (congrArg (fun z : keep m => z.1) e))) hAmod)
      · right
        let Bd := {z : B | z ≠ ⟨v₀, Or.inl rfl⟩}
        have hdel := hasOddCliqueModel_delete_vertex (⟨v₀, Or.inl rfl⟩ : B)
          (show HasOddCliqueModel (((hubBlock J a D H).induce (keep (m + 1))).induce B)
            ((t - 1) + 1) by rwa [show t - 1 + 1 = t by omega])
        have hB_inr : ∀ z : Bd, ∃ u s, z.1.1.1 = .inr (i₀, u, s) := fun z =>
          z.1.2.resolve_left fun h1 => z.2 (Subtype.ext (Subtype.ext h1))
        let fRay : SimpleGraph (VH × Fin D) :=
          (hubBlock J a D H).comap fun p => .inr (i₀, p.1, p.2)
        let gFun : Bd → VH × Fin D := fun z => ((hB_inr z).choose, (hB_inr z).choose_spec.choose)
        have hgEq : ∀ z : Bd, z.1.1.1 = .inr (i₀, (gFun z).1, (gFun z).2) :=
          fun z => (hB_inr z).choose_spec.choose_spec
        let gMap : (((hubBlock J a D H).induce (keep (m + 1))).induce B).induce Bd →g fRay :=
          ⟨gFun, fun {x y} hxy => by
            change (hubBlock J a D H).Adj (.inr (i₀, (gFun x).1, (gFun x).2))
              (.inr (i₀, (gFun y).1, (gFun y).2))
            rw [← hgEq x, ← hgEq y]; exact hxy⟩
        have hgInj : Function.Injective gMap := fun x y heq => by
          have h1 : x.1.1.1 = y.1.1.1 := by
            rw [hgEq x, hgEq y]; exact congrArg (fun p : VH × Fin D => Sum.inr (i₀, p.1, p.2)) heq
          exact Subtype.ext (Subtype.ext (Subtype.ext h1))
        exact hasOddCliqueModel_rays_off (G := fRay) hD (by omega)
          (fun u v sa sb (hab : (hubBlock J a D H).Adj (.inr (i₀, u, sa)) (.inr (i₀, v, sb))) => hab.2)
          (hasOddCliqueModel_of_hom gMap hgInj hdel)
  let fU : hubBlock J a D H →g (hubBlock J a D H).induce (keep k) :=
    ⟨fun x => ⟨x, match x with | .inl _ => trivial | .inr (i, _, _) => i.isLt⟩, fun h => h⟩
  exact hpeel k le_rfl (hasOddCliqueModel_of_hom fU (fun _ _ e => congrArg Subtype.val e) h)

/-- Every `sepGraph k ℓ g` (`k ≥ 1, g ≥ 2`) is odd-`K_{k+2}`-minor-free (`¬ HasOddCliqueModel _ (k + 2)`). -/
theorem sepGraph_not_oddCliqueModel : ∀ (k : ℕ), 1 ≤ k → ∀ (ℓ g : ℕ), 2 ≤ g →
    ¬ HasOddCliqueModel (sepGraph k ℓ g) (k + 2)
  | 0, hk, _, _, _ => by omega
  | 1, _, _, _, _ => not_hasOddCliqueModel_three_of_bipartite pathGraph3_bipartite
  | k + 2, _, ℓ, g, hg => fun h => by
      have hD : 1 ≤ sepD k ℓ g := by unfold sepD; omega
      rcases hasOddCliqueModel_hubBlock hD (by omega) h with hJ | hH
      · have hbip : IsBipartite (subdivBip (k + 1) (k + 2) (sepM ℓ g)) :=
          subdivBip_isBipartite (by simp [sepM])
        exact not_hasOddCliqueModel_three_of_bipartite hbip
          (hasOddCliqueModel_mono (by omega : 3 ≤ k + 4) hJ)
      · exact sepGraph_not_oddCliqueModel (k + 1) (by omega) ℓ g hg hH

end OddMinorCutVertex

/-! ### 6. Treewidth-`k` Extremal Family `T_k` (`tkGraph`) -/

section TreewidthFamily

/-- Vertex type of the recursive treewidth-`k` extremal family `T_k`
    (`|V(T_0)| = 1, |V(T_1)| = 3, |V(T_2)| = 8, |V(T_3)| = 27`). -/
@[reducible] def tkVert : ℕ → Type
  | 0 => Fin 1
  | 1 => Fin 3
  | k + 2 => HubVert (Fin (k + 2)) (tkVert (k + 1)) (k + 2) 1

instance instFintypeTkVert : (k : ℕ) → Fintype (tkVert k)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | 1 => inferInstanceAs (Fintype (Fin 3))
  | k + 2 =>
      letI := instFintypeTkVert (k + 1)
      inferInstanceAs (Fintype (HubVert (Fin (k + 2)) (tkVert (k + 1)) (k + 2) 1))

instance instDecEqTkVert : (k : ℕ) → DecidableEq (tkVert k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | 1 => inferInstanceAs (DecidableEq (Fin 3))
  | k + 2 =>
      letI := instDecEqTkVert (k + 1)
      inferInstanceAs (DecidableEq (HubVert (Fin (k + 2)) (tkVert (k + 1)) (k + 2) 1))

/-- Recursive treewidth-`k` extremal graph `T_k`: `T_0 = K_1`, `T_1 = P_3`,
    `T_{k+2} = K_{k+2} ⋈_1 T_{k+1}`. -/
def tkGraph : (k : ℕ) → SimpleGraph (tkVert k)
  | 0 => ⊥
  | 1 => pathGraph 3
  | k + 2 => hubBlock (⊤ : SimpleGraph (Fin (k + 2))) id 1 (tkGraph (k + 1))

/-- Transport `HasTreewidthLe` across a graph isomorphism. -/
theorem hasTreewidthLe_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) (htw : HasTreewidthLe G k) : HasTreewidthLe H k := by
  obtain ⟨m, hm, T, hT, B, hcov, hedge, hsub, hbag⟩ := htw
  refine ⟨m, hm, T, hT, fun x => (B x).map e.toEquiv.toEmbedding, ?_, ?_, ?_, ?_⟩
  · intro w; obtain ⟨x, hx⟩ := hcov (e.symm w)
    exact ⟨x, Finset.mem_map.mpr ⟨e.symm w, hx, e.apply_symm_apply w⟩⟩
  · intro u v huv; obtain ⟨x, hu, hv⟩ := hedge _ _ (e.symm.map_rel_iff.mpr huv)
    exact ⟨x, Finset.mem_map.mpr ⟨_, hu, e.apply_symm_apply u⟩,
      Finset.mem_map.mpr ⟨_, hv, e.apply_symm_apply v⟩⟩
  · intro w
    have hset : {x : Fin m | w ∈ (B x).map e.toEquiv.toEmbedding} =
        {x : Fin m | e.symm w ∈ B x} := by
      ext x; simp only [Set.mem_ofPred_eq, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, hu, huw⟩ => by subst huw; simpa using hu,
        fun h => ⟨e.symm w, h, e.apply_symm_apply w⟩⟩
    rw [hset]; exact hsub (e.symm w)
  · intro x; rw [Finset.card_map]; exact hbag x

/-- Re-index a finite tree decomposition on an arbitrary nonempty `Fintype ι` to `Fin |ι|`. -/
private theorem hasTreewidthLe_of_fintype {V ι : Type*} [Fintype ι] [Nonempty ι]
    {G : SimpleGraph V} {k : ℕ} {T : SimpleGraph ι} (hT : T.IsTree) (B : ι → Finset V)
    (hcov : ∀ v, ∃ x, v ∈ B x) (hedge : ∀ u v, G.Adj u v → ∃ x, u ∈ B x ∧ v ∈ B x)
    (hsub : ∀ v, (T.induce {x | v ∈ B x}).Connected) (hbag : ∀ x, (B x).card ≤ k + 1) :
    HasTreewidthLe G k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let T' : SimpleGraph (Fin (Fintype.card ι)) := T.comap e.symm
  let eG : T ≃g T' := ⟨e, by intro x y; simp [T']⟩
  refine ⟨Fintype.card ι, Fintype.card_pos, T', ⟨?_, ?_⟩, fun x => B (e.symm x), ?_, ?_, ?_, ?_⟩
  · exact Connected.mk fun x y => by
      obtain ⟨w⟩ := hT.1 (e.symm x) (e.symm y)
      exact ⟨(w.map eG.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩
  · intro x c hc
    exact hT.2 (c.map eG.symm.toHom) (hc.map eG.symm.injective)
  · intro v; obtain ⟨x, hx⟩ := hcov v; exact ⟨e x, by simpa using hx⟩
  · intro u v huv; obtain ⟨x, hu, hv⟩ := hedge u v huv; exact ⟨e x, by simpa using hu, by simpa using hv⟩
  · intro v
    obtain ⟨x₀, hx₀⟩ := hcov v
    have : Nonempty {x : Fin (Fintype.card ι) | v ∈ B (e.symm x)} :=
      ⟨⟨e x₀, by change v ∈ B (e.symm (e x₀)); rw [e.symm_apply_apply]; exact hx₀⟩⟩
    exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
      obtain ⟨w⟩ := hsub v ⟨e.symm x, hx⟩ ⟨e.symm y, hy⟩
      let f : T.induce {z | v ∈ B z} →g T'.induce {z | v ∈ B (e.symm z)} :=
        ⟨fun z => ⟨e z.1, by change v ∈ B (e.symm (e z.1)); rw [e.symm_apply_apply]; exact z.2⟩,
         fun h => by change T.Adj (e.symm (e _)) (e.symm (e _)); simpa using h⟩
      exact ⟨(w.map f).copy (Subtype.ext (e.apply_symm_apply x)) (Subtype.ext (e.apply_symm_apply y))⟩
  · intro x; exact hbag (e.symm x)

/-- Every `tkGraph k` has treewidth at most `k` (1-clique-sum of hub `K_{k+2}` with `k+2` copies
    of `tkGraph (k + 1)` augmented by their attachment vertex `.inl i`). -/
theorem tkGraph_treewidth : ∀ k : ℕ, HasTreewidthLe (tkGraph k) k
  | 0 => by
      refine ⟨1, by omega, ⊥, ⟨Connected.mk fun x y => by fin_cases x; fin_cases y; exact .refl _,
        fun _ c hc => by cases c with | nil => exact absurd hc.three_le_length (by simp) | cons h _ => exact h⟩,
        fun _ => {0}, fun v => ⟨0, by fin_cases v; simp⟩, fun _ _ h => absurd h id,
        fun v => by
          have : Nonempty {x : Fin 1 | v ∈ ({0} : Finset (Fin 1))} := ⟨⟨0, by fin_cases v; simp⟩⟩
          exact Connected.mk fun ⟨x, _⟩ ⟨y, _⟩ => by fin_cases x; fin_cases y; exact .refl _,
        fun _ => by simp⟩
  | 1 => by
      let T : SimpleGraph (Fin 2) := ⊤
      have hT : T.IsTree := ⟨Connected.mk fun x y => by
          by_cases h : x = y
          · subst h; exact .refl _
          · exact Adj.reachable h,
        fun u c hc => by
          have hge := hc.three_le_length
          have hcard : c.support.tail.toFinset.card ≤ 2 :=
            (Finset.card_le_univ _).trans (by simp)
          rw [List.toFinset_card_of_nodup hc.support_nodup] at hcard
          simp [Walk.length_support] at hcard; omega⟩
      let B : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {1, 2}
      refine ⟨2, by omega, T, hT, B, ?_, ?_, ?_, ?_⟩
      · intro v; fin_cases v
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
      · intro u v h
        fin_cases u <;> fin_cases v
        · exact absurd h (by simp [tkGraph, pathGraph])
        · exact ⟨0, by decide, by decide⟩
        · exact absurd h (by simp [tkGraph, pathGraph])
        · exact ⟨0, by decide, by decide⟩
        · exact absurd h (by simp [tkGraph, pathGraph])
        · exact ⟨1, by decide, by decide⟩
        · exact absurd h (by simp [tkGraph, pathGraph])
        · exact ⟨1, by decide, by decide⟩
        · exact absurd h (by simp [tkGraph, pathGraph])
      · intro v; fin_cases v
        · change (T.induce {x : Fin 2 | (0 : Fin 3) ∈ B x}).Connected
          have : Nonempty {x : Fin 2 | (0 : Fin 3) ∈ B x} := ⟨⟨0, by decide⟩⟩
          exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
            fin_cases x <;> fin_cases y <;> first | exact .refl _ | exact absurd hx (by decide) | exact absurd hy (by decide)
        · change (T.induce {x : Fin 2 | (1 : Fin 3) ∈ B x}).Connected
          have : Nonempty {x : Fin 2 | (1 : Fin 3) ∈ B x} := ⟨⟨0, by decide⟩⟩
          exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
            by_cases h : x = y
            · subst h; exact .refl _
            · exact Adj.reachable h
        · change (T.induce {x : Fin 2 | (2 : Fin 3) ∈ B x}).Connected
          have : Nonempty {x : Fin 2 | (2 : Fin 3) ∈ B x} := ⟨⟨1, by decide⟩⟩
          exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
            fin_cases x <;> fin_cases y <;> first | exact .refl _ | exact absurd hx (by decide) | exact absurd hy (by decide)
      · intro x; fin_cases x <;> decide
  | k + 2 => by
      classical
      obtain ⟨m, hm, T, hT, B, hcov, hedge, hsub, hbag⟩ := tkGraph_treewidth (k + 1)
      let x₀ : Fin m := ⟨0, hm⟩
      let ι := Unit ⊕ (Fin (k + 2) × Fin m)
      let adj' : ι → ι → Prop
        | .inl (), .inr (_, x) => x = x₀
        | .inr (_, x), .inl () => x = x₀
        | .inr (i, x), .inr (j, y) => i = j ∧ T.Adj x y
        | .inl (), .inl () => False
      let T' : SimpleGraph ι := {
        Adj := adj'
        symm := ⟨fun a b h => by
          rcases a with ⟨⟩ | ⟨i, x⟩ <;> rcases b with ⟨⟩ | ⟨j, y⟩
          · exact h
          · exact h
          · exact h
          · exact ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun a h => by
          rcases a with ⟨⟩ | ⟨i, x⟩
          · exact h
          · exact T.loopless.irrefl x h.2⟩ }
      have hcopy_walk : ∀ (i : Fin (k + 2)) {x y : Fin m}, T.Reachable x y →
          T'.Reachable (.inr (i, x)) (.inr (i, y)) := fun i {x y} hr => by
        obtain ⟨w⟩ := hr
        let f : T →g T' := ⟨fun z => .inr (i, z), fun h => ⟨rfl, h⟩⟩
        exact ⟨w.map f⟩
      have hstay : ∀ {a b : ι} (w : T'.Walk a b), .inl () ∉ w.support →
          ∀ (i : Fin (k + 2)) (x : Fin m), a = .inr (i, x) →
          ∀ z ∈ w.support, ∃ y : Fin m, z = .inr (i, y) := by
        intro a b w; induction w with
        | nil => intro _ i x hax z hz; simp at hz; exact ⟨x, hz.trans hax⟩
        | @cons a c _ hac r ih =>
          intro hno i x hax z hz
          subst hax
          rcases c with ⟨⟩ | ⟨j, y⟩
          · exact absurd (List.mem_cons_of_mem _ (Walk.start_mem_support r)) hno
          · obtain ⟨rfl, _⟩ := hac
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hzr
            · exact ⟨x, rfl⟩
            · exact ih (fun h => hno (List.mem_cons_of_mem _ h)) i y rfl z hzr
      have hT' : T'.IsTree := by
        constructor
        · have : Nonempty ι := ⟨.inl ()⟩
          have hto0 : ∀ z : ι, T'.Reachable z (.inl ()) := by
            rintro (⟨⟩ | ⟨i, x⟩)
            · exact .refl _
            · exact (hcopy_walk i (hT.1 x x₀)).trans (Adj.reachable rfl)
          exact Connected.mk fun a b => (hto0 a).trans (hto0 b).symm
        · intro u c hc
          by_cases hroot : (.inl () : ι) ∈ c.support
          · let c' := c.rotate (.inl ()) hroot
            have hc' : c'.IsCycle := hc.rotate hroot
            cases hce : c' with
            | nil => exact absurd hc'.three_le_length (by simp [hce])
            | @cons _ b _ h1 rest =>
              rcases b with ⟨⟩ | ⟨i, x⟩
              · exact h1
              · cases hrr : rest.reverse with
                | @cons _ d _ h2 body =>
                  rcases d with ⟨⟩ | ⟨j, y⟩
                  · exact h2
                  · have hrev_eq : rest = body.reverse.concat h2.symm := by
                      rw [← Walk.reverse_reverse rest, hrr, Walk.reverse_cons, Walk.concat_eq_append]
                    have hnd := hc'.support_nodup
                    rw [hce, Walk.support_cons, List.tail_cons] at hnd
                    have hno_root : (.inl () : ι) ∉ body.support := by
                      intro hmem
                      have hsup_rest : rest.support = body.reverse.support ++ [.inl ()] := by
                        rw [hrev_eq, Walk.support_concat]
                      have hm1 : (.inl () : ι) ∈ body.reverse.support := by
                        rwa [Walk.support_reverse, List.mem_reverse]
                      rw [hsup_rest, List.nodup_append] at hnd
                      exact hnd.2.2 _ hm1 _ (by simp) rfl
                    have ⟨_, heq_ij⟩ := hstay body hno_root j y rfl (.inr (i, x))
                      (Walk.end_mem_support body)
                    have hij : i = j := (Prod.mk.inj (Sum.inr.inj heq_ij)).1
                    have hxy : x = y := by
                      have hx0 : x = x₀ := h1; have hy0 : y = x₀ := h2; exact hx0.trans hy0.symm
                    have hlen_body : 1 ≤ body.length := by
                      have h3 := hc'.three_le_length; rw [hce, hrev_eq] at h3
                      simp [Walk.length_concat, Walk.length_reverse] at h3; omega
                    have hbd_ne : (.inr (i, x) : ι) ≠ .inr (j, y) := by
                      intro hbd; rw [hrev_eq, Walk.support_concat, List.nodup_append] at hnd
                      have hbr_nd := hnd.1
                      rw [Walk.support_reverse, List.nodup_reverse] at hbr_nd
                      cases hbe : body with
                      | nil => simp [hbe] at hlen_body
                      | cons _ btail =>
                        rw [hbe, Walk.support_cons, List.nodup_cons] at hbr_nd
                        exact hbr_nd.1 (hbd ▸ Walk.end_mem_support btail)
                    exact hbd_ne (congrArg Sum.inr (Prod.ext hij hxy))
          · rcases u with ⟨⟩ | ⟨i, x⟩
            · exact hroot (Walk.start_mem_support c)
            · have hall := hstay c hroot i x rfl
              let fEmb : T ↪g T' := ⟨⟨fun z => .inr (i, z),
                fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2⟩,
                fun {a b} => by change adj' (.inr (i, a)) (.inr (i, b)) ↔ T.Adj a b; simp [adj']⟩
              let cT := walkPullbackEmb fEmb c hall rfl rfl
              have hcT : cT.IsCycle := by
                have hcopy : (c.copy rfl rfl).IsCycle := by simpa using hc
                rw [← walkPullbackEmb_map fEmb c hall rfl rfl] at hcopy
                exact hcopy.of_map
              exact hT.2 cT hcT
      let B' : ι → Finset (tkVert (k + 2))
        | .inl () => Finset.univ.image Sum.inl
        | .inr (i, x) => insert (.inl i) ((B x).image fun u => .inr (i, u, 0))
      refine hasTreewidthLe_of_fintype (ι := ι) hT' B' ?_ ?_ ?_ ?_
      · rintro (i | ⟨i, u, s⟩)
        · exact ⟨.inl (), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        · obtain ⟨x, hx⟩ := hcov u
          refine ⟨.inr (i, x), Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hx, ?_⟩)⟩
          exact congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim 0 s)))
      · intro u v huv
        rcases u with i | ⟨i, u, s⟩ <;> rcases v with j | ⟨j, v, t⟩
        · exact ⟨.inl (), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
        · obtain ⟨hij, _⟩ := huv; subst hij; obtain ⟨x, hx⟩ := hcov v
          refine ⟨.inr (i, x), Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hx, ?_⟩)⟩
          exact congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim 0 t)))
        · obtain ⟨hij, _⟩ := huv; subst hij; obtain ⟨x, hx⟩ := hcov u
          refine ⟨.inr (j, x), Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hx, ?_⟩),
            Finset.mem_insert_self _ _⟩
          exact congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim 0 s)))
        · obtain ⟨rfl, ⟨_, hst | hst⟩ | ⟨_, _, hH⟩⟩ := huv
          · have := s.isLt; have := t.isLt; omega
          · have := s.isLt; have := t.isLt; omega
          · obtain ⟨x, hu, hv⟩ := hedge u v hH
            refine ⟨.inr (i, x),
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu,
                congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim 0 s)))⟩),
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hv,
                congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim 0 t)))⟩)⟩
      · rintro (i | ⟨i, u, s⟩)
        · have hi0 : (.inl i : tkVert (k + 2)) ∈ B' (.inl ()) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have : Nonempty {z : ι | .inl i ∈ B' z} := ⟨⟨.inl (), hi0⟩⟩
          have hto0 : ∀ z : {z : ι | .inl i ∈ B' z},
              (T'.induce {z : ι | .inl i ∈ B' z}).Reachable z ⟨.inl (), hi0⟩ := by
            rintro ⟨⟨⟩ | ⟨j, x⟩, hz⟩
            · exact .refl _
            · have hji : j = i := by
                rcases Finset.mem_insert.mp hz with heq | him
                · exact (Sum.inl.inj heq).symm
                · rcases Finset.mem_image.mp him with ⟨_, _, hc⟩; cases hc
              subst hji
              obtain ⟨w⟩ := hT.1 x x₀
              let f : T →g T'.induce {z : ι | .inl j ∈ B' z} :=
                ⟨fun y => ⟨.inr (j, y), Finset.mem_insert_self _ _⟩, fun h => ⟨rfl, h⟩⟩
              exact Reachable.trans ⟨w.map f⟩ (Adj.reachable rfl)
          exact Connected.mk fun a b => (hto0 a).trans (hto0 b).symm
        · obtain ⟨x, hx⟩ := hcov u
          have hs0 : s = 0 := Subsingleton.elim s 0; subst hs0
          have hmem_iff : ∀ z : ι, (.inr (i, u, 0) : tkVert (k + 2)) ∈ B' z ↔
              ∃ y : Fin m, z = .inr (i, y) ∧ u ∈ B y := by
            rintro (⟨⟩ | ⟨j, y⟩)
            · simp only [B', Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
              rintro ⟨_, h, _⟩; cases h
            · simp only [B', Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
                Sum.inr.injEq, Prod.mk.injEq, and_true]
              constructor
              · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨y, rfl, hw⟩
              · rintro ⟨_, h, hu⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
                exact ⟨u, hu, rfl, rfl⟩
          have : Nonempty {z : ι | (.inr (i, u, 0) : tkVert (k + 2)) ∈ B' z} :=
            ⟨⟨.inr (i, x), (hmem_iff _).mpr ⟨x, rfl, hx⟩⟩⟩
          exact Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
            obtain ⟨ya, rfl, hya⟩ := (hmem_iff a).mp ha
            obtain ⟨yb, rfl, hyb⟩ := (hmem_iff b).mp hb
            obtain ⟨w⟩ := hsub u ⟨ya, hya⟩ ⟨yb, hyb⟩
            let f : T.induce {y | u ∈ B y} →g
                T'.induce {z : ι | (.inr (i, u, 0) : tkVert (k + 2)) ∈ B' z} :=
              ⟨fun y => ⟨.inr (i, y.1), (hmem_iff _).mpr ⟨y.1, rfl, y.2⟩⟩, fun h => ⟨rfl, h⟩⟩
            exact ⟨w.map f⟩
      · rintro (⟨⟩ | ⟨i, x⟩)
        · exact (Finset.card_image_le).trans (by simp)
        · calc (B' (.inr (i, x))).card
              ≤ ((B x).image fun u => (.inr (i, u, 0) : tkVert (k + 2))).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ (B x).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ ≤ (k + 2) + 1 := Nat.add_le_add_right (hbag x) 1

theorem tkGraph_connected : ∀ k : ℕ, (tkGraph k).Connected
  | 0 => Connected.mk fun x y => by fin_cases x; fin_cases y; exact .refl _
  | 1 => pathGraph3_connected
  | k + 2 => hubBlock_connected (Connected.mk fun x y => by
      by_cases h : x = y
      · subst h; exact .refl _
      · exact Adj.reachable h)

theorem tkGraph_not_clique : ∀ k : ℕ, 1 ≤ k → ¬ IsCliqueOn (tkGraph k) Finset.univ
  | 0, hk => by omega
  | 1, _ => pathGraph3_not_clique
  | k + 2, _ => hubBlock_not_clique (by omega) (by omega) (tkGraph_not_clique (k + 1) (by omega))

theorem tkGraph_bfs_ge : ∀ k : ℕ, 1 ≤ k →
    k ≤ bfsStarVal (tkGraph k) 1 ∧ k + 1 ≤ bfsVal (tkGraph k) 1
  | 0, hk => by omega
  | 1, _ => pathGraph3_bfs_ge (by omega)
  | k + 2, _ => by
      have ⟨hs, hu⟩ := tkGraph_bfs_ge (k + 1) (by omega)
      exact ⟨hubBlock_bfsStar_step (by omega) (by omega) (by omega) (isKRobust_top (k + 2))
          (tkGraph_connected (k + 1)) (tkGraph_not_clique (k + 1) (by omega)) (by omega),
        hubBlock_bfs_step (by omega) (by omega) (by omega) (isKRobust_top (k + 2))
          (tkGraph_connected (k + 1)) (tkGraph_not_clique (k + 1) (by omega)) (by omega)⟩

/-- Exact values `bfs*_1(T_k) = k` and `bfs_1(T_k) = k + 1` for every `k : ℕ`. -/
theorem tkGraph_bfs_exact (k : ℕ) :
    bfsStarEq (tkGraph k) 1 k ∧ bfsEq (tkGraph k) 1 (k + 1) := by
  have hnoK : ¬ HasCliqueModel (tkGraph k) (k + 2) :=
    not_hasCliqueModel_of_treewidth (tkGraph_treewidth k)
  have hnoRD : ¬ HasRedDomCliqueModel (tkGraph k) (k + 2) := fun h => by
    have ⟨h1, h2, _, h4, _⟩ := cliqueModel_hierarchy (tkGraph k) (k + 2)
    exact hnoK (h4 (h2 (h1 h)))
  have ⟨hsLe, huLe, _⟩ := bfs_le_of_not_redDom (G := tkGraph k) (t := k + 2) (by omega) hnoRD
  simp only [Nat.add_sub_cancel] at hsLe
  have huLe' : bfsLe (tkGraph k) 1 (k + 1) := by simpa using huLe
  cases k with
  | zero =>
    refine ⟨⟨hsLe, Or.inl rfl⟩, ⟨huLe', Or.inr fun h0 => ?_⟩⟩
    have hemp := (paramLe_unstarred_zero_iff (G := tkGraph 0) (ℓ := 1) (bfs := true)
      (S := Finset.univ)).mp h0
    exact (Finset.univ_nonempty (α := Fin 1)).ne_empty hemp
  | succ k =>
    have ⟨hsGe, huGe⟩ := tkGraph_bfs_ge (k + 1) (by omega)
    refine ⟨⟨hsLe, Or.inr fun h => ?_⟩, ⟨huLe', Or.inr fun h => ?_⟩⟩
    · have hle := paramLe_iff_paramVal_le.mp h; unfold bfsStarVal at hsGe; omega
    · have hle := paramLe_iff_paramVal_le.mp h; unfold bfsVal at huGe; omega

end TreewidthFamily

/-! ### 7. Isomorphism `T_3 ≃g t3FinGraph` & Proof of `MainTheorem3Spec` -/

section MainTheorem3

private def tk3ToFin : tkVert 3 → Fin 27
  | .inl i => ⟨i.val, by have : i.val < 3 := i.isLt; omega⟩
  | .inr (i, .inl j, _) => ⟨3 + 8 * i.val + j.val, by
      have : i.val < 3 := i.isLt; have : j.val < 2 := j.isLt; omega⟩
  | .inr (i, .inr (j, u, _), _) => ⟨3 + 8 * i.val + 2 + 3 * j.val + u.val, by
      have : i.val < 3 := i.isLt; have : j.val < 2 := j.isLt; have : u.val < 3 := u.isLt; omega⟩

private def finToTk3 (v : Fin 27) : tkVert 3 :=
  if h0 : v.val < 3 then .inl ⟨v.val, h0⟩
  else
    let i : Fin 3 := ⟨(v.val - 3) / 8, by omega⟩
    let r := (v.val - 3) % 8
    if h1 : r < 2 then .inr (i, .inl ⟨r, h1⟩, 0)
    else .inr (i, .inr (⟨(r - 2) / 3, by omega⟩, ⟨(r - 2) % 3, by omega⟩, 0), 0)

private def tk3AdjB : tkVert 3 → tkVert 3 → Bool
  | .inl i, .inl j => i != j
  | .inl i, .inr (j, _, _) => i == j
  | .inr (i, _, _), .inl j => i == j
  | .inr (i, a, _), .inr (j, b, _) =>
      (i == j) && match a, b with
      | .inl x, .inl y => x != y
      | .inl x, .inr (y, _, _) => x == y
      | .inr (x, _, _), .inl y => x == y
      | .inr (x, u, _), .inr (y, v, _) =>
          (x == y) && (decide (u.val + 1 = v.val) || decide (v.val + 1 = u.val))

private theorem tkGraph3_adj_iff (p q : tkVert 3) :
    (tkGraph 3).Adj p q ↔ tk3AdjB p q = true := by
  rcases p with i | ⟨i, a, s1⟩ <;> rcases q with j | ⟨j, b, t1⟩
  · simp [tkGraph, hubBlock, hubBlockAdj, tk3AdjB]
  · simp [tkGraph, hubBlock, hubBlockAdj, tk3AdjB, Fin.eq_zero t1]
  · simp only [tkGraph, hubBlock, hubBlockAdj, tk3AdjB, id_eq, beq_iff_eq, Fin.eq_zero s1,
      Fin.val_zero, and_true]; exact eq_comm
  · have := Fin.eq_zero s1; subst this; have := Fin.eq_zero t1; subst this
    simp only [tkGraph, hubBlock, hubBlockAdj, tk3AdjB, Bool.and_eq_true, beq_iff_eq]
    rcases a with x | ⟨x, u, s2⟩ <;> rcases b with y | ⟨y, v, t2⟩
    · simp
    · simp [Fin.eq_zero t2]
    · have := Fin.eq_zero s2; subst this
      dsimp only; simp only [beq_iff_eq, id_eq]
      constructor
      · rintro ⟨rfl, ⟨_, h | h⟩ | ⟨_, _, h, _⟩⟩
        · omega
        · omega
        · exact ⟨rfl, h.symm⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · have := Fin.eq_zero s2; subst this; have := Fin.eq_zero t2; subst this
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨rfl, ⟨_, h | h⟩ | ⟨_, _, rfl, ⟨_, h | h⟩ | ⟨_, _, _, h⟩⟩⟩
        · omega
        · omega
        · omega
        · omega
        · exact ⟨rfl, rfl, h⟩
      · rintro ⟨rfl, rfl, h⟩
        exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl, fun e => by subst e; omega, h⟩⟩⟩

/-- Concrete graph isomorphism `tkGraph 3 ≃g t3FinGraph` (27 vertices, 60 edges). -/
theorem tk3_iso_t3Fin_exists : Nonempty (tkGraph 3 ≃g t3FinGraph) := by
  have hordB : t3Edges.all (fun e => decide (e.1.val < e.2.val)) = true := by decide
  have hord : ∀ e ∈ t3Edges, e.1.val < e.2.val := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp hordB e he)
  have hright : (List.finRange 27).all (fun v => tk3ToFin (finToTk3 v) == v) = true := by decide
  have hadjB : (List.finRange 27).all (fun v => (List.finRange 27).all fun w =>
      tk3AdjB (finToTk3 v) (finToTk3 w) ==
        (decide ((v, w) ∈ t3Edges) || decide ((w, v) ∈ t3Edges))) = true := by decide
  have hrinv : ∀ v : Fin 27, tk3ToFin (finToTk3 v) = v := fun v => by
    simpa [List.all_eq_true, beq_iff_eq] using List.all_eq_true.mp hright v (List.mem_finRange v)
  have hlinv : ∀ p : tkVert 3, finToTk3 (tk3ToFin p) = p := by
    rintro (i | ⟨i, j | ⟨j, u, s2⟩, s1⟩)
    · fin_cases i <;> rfl
    · have := Fin.eq_zero s1; subst this; fin_cases i <;> fin_cases j <;> rfl
    · have := Fin.eq_zero s1; subst this; have := Fin.eq_zero s2; subst this
      fin_cases i <;> fin_cases j <;> fin_cases u <;> rfl
  refine ⟨{
    toFun := tk3ToFin, invFun := finToTk3, left_inv := hlinv, right_inv := hrinv
    map_rel_iff' := fun {p q} => by
      have hp := hlinv p; have hq := hlinv q
      have hrow := List.all_eq_true.mp (List.all_eq_true.mp hadjB _ (List.mem_finRange (tk3ToFin p)))
        _ (List.mem_finRange (tk3ToFin q))
      simp only [beq_iff_eq, hp, hq] at hrow
      rw [tkGraph3_adj_iff, hrow]; unfold t3FinGraph; rw [graphOfEdges_adj_iff hord]
      simp [Bool.or_eq_true] }⟩

private theorem top_not_paramLe_unstarred {m k : ℕ} {bfs : Bool} (hm : 0 < m) (hkm : k < m) :
    ¬ ParamLe (⊤ : SimpleGraph (Fin m)) 1 false bfs Finset.univ k := by
  intro h
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hcl : IsCliqueOn (⊤ : SimpleGraph (Fin m)) Finset.univ := fun _ _ _ _ ne => ne
  have hconn : ((⊤ : SimpleGraph (Fin m)).induce ((Finset.univ : Finset (Fin m)) : Set _)).Connected := by
    have : Nonempty ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := ⟨⟨⟨0, hm⟩, Finset.mem_univ _⟩⟩
    exact Connected.mk fun ⟨x, _⟩ ⟨y, _⟩ => by
      by_cases e : x = y
      · subst e; exact .refl _
      · exact Adj.reachable e
  generalize hS : (Finset.univ : Finset (Fin m)) = S at h
  cases h.inv with
  | empty _ => exact hne.ne_empty hS
  | clique _ _ _ _ hk => subst hS; simp at hk; omega
  | disconn _ _ hnc _ _ => subst hS; exact hnc hconn
  | del _ _ hncl _ _ _ _ => subst hS; exact hncl hcl
  | lay _ _ hncl _ _ _ _ _ _ => subst hS; exact hncl hcl

/-- **Proof of `MainTheorem3Spec.{u}`** (all 11 conjuncts; upper-bound BFS tree prepending and
    singleton alignment explicitly credit `[KWY26]` Sec. 5 Prop. 22 & footnotes 3–5). -/
theorem mainTheorem3Spec_proved.{u} : MainTheorem3Spec.{u} := by
  refine ⟨fun G t => cliqueModel_hierarchy G t,
    fun G t ht hno => bfs_le_of_not_redDom ht hno,
    fun G t ht hno => bfs_le_of_not_redDom ht
      (fun h => hno ((cliqueModel_hierarchy G t).2.1 ((cliqueModel_hierarchy G t).1 h))),
    fun G t ht hno => bfs_le_of_not_redDom ht
      (fun h => hno ((cliqueModel_hierarchy G t).2.2.2.1
        ((cliqueModel_hierarchy G t).2.1 ((cliqueModel_hierarchy G t).1 h)))),
    fun G k htw => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnoK := not_hasCliqueModel_of_treewidth htw
    have ⟨hs, hu, _⟩ := bfs_le_of_not_redDom (G := G) (t := k + 2) (by omega)
      (fun h => hnoK ((cliqueModel_hierarchy G (k + 2)).2.2.2.1
        ((cliqueModel_hierarchy G (k + 2)).2.1 ((cliqueModel_hierarchy G (k + 2)).1 h))))
    exact ⟨hnoK, by simpa using hs, by simpa using hu⟩
  · intro t ht g hg
    let e := toFinGraphIso (sepGraph (t - 2) 2 g) (Fintype.equivFin _)
    have hno0 : ¬ HasOddCliqueModel (sepGraph (t - 2) 2 g) t := by
      simpa [show t - 2 + 2 = t by omega] using sepGraph_not_oddCliqueModel (t - 2) (by omega) 2 g hg
    have hno : ¬ HasOddCliqueModel (toFinGraph (sepGraph (t - 2) 2 g) (Fintype.equivFin _)) t :=
      fun h => hno0 (hasOddCliqueModel_of_hom e.symm.toHom e.symm.injective h)
    have ⟨hsLe, huLe, _⟩ := bfs_le_of_not_redDom
      (G := toFinGraph (sepGraph (t - 2) 2 g) (Fintype.equivFin _)) (t := t) (by omega)
      (fun h => hno ((cliqueModel_hierarchy _ t).2.1 ((cliqueModel_hierarchy _ t).1 h)))
    have ⟨hsGe, huGe⟩ := sepGraph_bfs_ge (t - 2) (by omega) (ℓ := 2) hg (r := 1) (by omega)
    refine ⟨_, toFinGraph (sepGraph (t - 2) 2 g) (Fintype.equivFin _), hno,
      hasGirthAtLeast_of_iso e (sepGraph_girth _ 2 g hg),
      isDegenerate_of_iso e (sepGraph_degenerate_two _ 2 g hg),
      ⟨hsLe, Or.inr fun h => ?_⟩, ⟨huLe, Or.inr fun h => ?_⟩⟩
    · have := paramLe_iff_paramVal_le.mp ((paramLe_iff_of_iso e).mpr h)
      unfold bfsStarVal at hsGe; omega
    · have := paramLe_iff_paramVal_le.mp ((paramLe_iff_of_iso e).mpr h)
      unfold bfsVal at huGe; omega
  · intro t ht
    let G : SimpleGraph (Fin (t - 1)) := ⊤
    have hnoK : ¬ HasCliqueModel G t := not_hasCliqueModel_of_card_lt (by simp; omega)
    have hno : ¬ HasOddCliqueModel G t := fun h => hnoK ((cliqueModel_hierarchy G t).2.2.2.1 h)
    have hne : (Finset.univ : Finset (Fin (t - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hcl : IsCliqueOn G Finset.univ := fun _ _ _ _ ne => ne
    refine ⟨t - 1, G, hno,
      ⟨ParamLe.clique hne hcl (by simp), Or.inr (top_not_paramLe_unstarred (by omega) (by omega))⟩,
      ⟨ParamLe.clique hne hcl (by simp), Or.inr (top_not_paramLe_unstarred (by omega) (by omega))⟩⟩
  · intro k
    let e := toFinGraphIso (tkGraph k) (Fintype.equivFin _)
    have htw := hasTreewidthLe_of_iso e (tkGraph_treewidth k)
    have ⟨hs, hu⟩ := tkGraph_bfs_exact k
    refine ⟨_, toFinGraph (tkGraph k) (Fintype.equivFin _), htw,
      not_hasCliqueModel_of_treewidth htw,
      ⟨(paramLe_iff_of_iso e).mp hs.1, hs.2.imp id fun h hn => h ((paramLe_iff_of_iso e).mpr hn)⟩,
      ⟨(paramLe_iff_of_iso e).mp hu.1, hu.2.imp id fun h hn => h ((paramLe_iff_of_iso e).mpr hn)⟩⟩
  · intro V _ _ G hno5
    have ⟨hs, hu, _⟩ := bfs_le_of_not_redDom (G := G) (t := 5) (by omega)
      (fun h => hno5 ((cliqueModel_hierarchy G 5).2.2.2.1
        ((cliqueModel_hierarchy G 5).2.1 ((cliqueModel_hierarchy G 5).1 h))))
    exact ⟨hs, hu⟩
  · let _ : DecidableEq (tkVert 3) := instDecEqTkVert 3
    let _ : Fintype (tkVert 3) := instFintypeTkVert 3
    obtain ⟨e⟩ := tk3_iso_t3Fin_exists
    have htw := hasTreewidthLe_of_iso e (tkGraph_treewidth 3)
    have ⟨hs, hu⟩ := tkGraph_bfs_exact 3
    exact ⟨t3FinGraph, t3Fin_planar, htw, not_hasCliqueModel_of_treewidth htw,
      ⟨(paramLe_iff_of_iso e).mp hs.1, hs.2.imp id fun h hn => h ((paramLe_iff_of_iso e).mpr hn)⟩,
      ⟨(paramLe_iff_of_iso e).mp hu.1, hu.2.imp id fun h hn => h ((paramLe_iff_of_iso e).mpr hn)⟩⟩
  · exact ⟨koGraph, ko_planar, ko_edgeCard, ko_bfs_exact.1, ko_bfs_exact.2⟩

end MainTheorem3

end IteratedLayerings
