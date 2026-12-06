import IteratedLayerings.IteratedLayeringOddMinors
import IteratedLayerings.IteratedLayeringDensityAndExtremal

/-!
# Iterated Layerings and Iterated BFS — Master Verification Barrel (`Master.lean`)

Thin verification barrel (9-module formalization) proving every top-level specification declared in the
proof-free specification module `IteratedLayeringStatement.lean` for:

- Freddie Illingworth, Nikolai Karol, Chun-Hung Liu, Piotr Micek, Bojan Mohar, Sergey Norin,
  Raphael Steiner, and David R. Wood (`[IKLMMNSW26]`),
  *"Iterated Treewidth"*, `arXiv:2612.04784v1` (`[math.CO, cs.DM]`, 3 Dec 2026;
  DOI `10.48550/arXiv.2612.04784`).

### Specifications Assembled (`IteratedLayeringMasterSpec.{u}`)

- `BasicsSpec.{u}` (`IteratedLayeringDefs.lean`),
- `MainTheorem1Spec.{u}` (`IteratedLayeringSeparation.lean` + `IteratedLayeringThresholds.lean`
  + `IteratedLayeringHubEngine.lean`) — resolves both `?` arrows in Figure 5 (`fig:tied`),
- `MainTheorem2Spec.{u}` (`IteratedLayeringSeparation.lean`) — resolves both `?` entries in
  Table 2 (`tab:layered`), row `chromatic number χ`,
- `MainTheorem3Spec.{u}` (`IteratedLayeringOddMinors.lean` + `IteratedLayeringPlanarWitnesses.lean`)
  — resolves both `?` entries in Table 2, row `odd-K_t-minor-free`, tightens `lay_1` from
  `O(t)` to exact `t - 1`, and determines exact `bfs*_1` maxima for `K_t`-minor-free,
  `treewidth k`, and planar witnesses (`T_3` 27v & octahedral Kleetope 14v),
- `MainTheorem4Spec.{u}` (`IteratedLayeringDensityAndExtremal.lean`) — resolves the explicit
  §3.5 open question after Lemma 3.16 (`BFS-AvgDeg`, exact supremum `2^{k - 2}`), companion
  Lemma 3.17 tightenings (general `ω` and triangle-free `2^{k - 1}`), exact
  `lay*_2(K_{2^m, N}) = m + 1` (Lemma 6.3 sharpening), and exact `bfs*_2(K_{a, b})`,
- `MainTheorem5Spec.{u}` (`IteratedLayeringDensityAndExtremal.lean`, reusing `splitCocktail`
  and `p3Blowup` from `IteratedLayeringThresholds.lean`) — exact `n`-vertex maximum
  `bfs*_1 = ⌊(n - 1) / 2⌋` (Table 2, row `n-vertex graphs`) and unbounded single-vertex
  non-heredity jumps (Proposition 6, contrasting with Lemmas 2.9 and 2.11),
- `NonVacuitySpec` (proved directly below).

### Prior-Art Attribution (`[KWY26]`)

All three upper-bound ingredients underlying `MainTheorem3Spec` explicitly credit
Kawarabayashi, Wood, and Yip (`[KWY26]`, *Independence number and odd dominating models*,
`arXiv:2611.11205v2`, Nov 2026):
1. Red-dominating clique models `had_rd(G)` (`Section 5`) and parity-2-colored BFS spanning-tree
   prepending `had_rd(G[L_i]) ≤ had_rd(G) - 1` (`Section 5, Proposition 22`, adapting Wagner 1964);
2. Singleton-color alignment in odd clique models (`footnotes 3 and 5`);
3. Bipartite characterization `had_od(G) ≤ 2 ↔ G` bipartite via alternating odd-cycle paths
   (`footnote 4`).

All theorem/table/figure labels follow the rendered PDF numbering of `arXiv:2612.04784v1`.
-/

namespace IteratedLayerings

open Finset SimpleGraph

private def singletonTreeSubgraph {V : Type*} (G : SimpleGraph V) (a : V) : G.Subgraph where
  verts := {a}
  Adj _ _ := False
  adj_sub h := False.elim h
  edge_vert h := False.elim h
  symm := ⟨fun _ _ h => False.elim h⟩

private theorem singletonTreeSubgraph_isTree {V : Type*} (G : SimpleGraph V) (a : V) :
    (singletonTreeSubgraph G a).coe.IsTree := by
  have : Nonempty (singletonTreeSubgraph G a).verts := ⟨⟨a, rfl⟩⟩
  refine ⟨Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, fun _ p hp => ?_⟩
  · have hx' : x = a := Set.mem_singleton_iff.mp hx
    have hy' : y = a := Set.mem_singleton_iff.mp hy
    subst hx'; subst hy'; exact Reachable.refl _
  · cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons ha _ => exact False.elim ha

/-- Proof of all six anti-vacuity checks declared in `NonVacuitySpec`. -/
theorem nonVacuitySpec_proved : NonVacuitySpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Empty graph `K_0` on `Fin 0`: all four parameters equal `0`.
    have he : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
    refine ⟨⟨by unfold layStarLe; rw [he]; exact .empty 0, Or.inl rfl⟩,
            ⟨by unfold layLe; rw [he]; exact .empty 0, Or.inl rfl⟩,
            ⟨by unfold bfsStarLe; rw [he]; exact .empty 0, Or.inl rfl⟩,
            ⟨by unfold bfsLe; rw [he]; exact .empty 0, Or.inl rfl⟩⟩
  · -- (2) Complete graph `K_3` on `Fin 3`: starred = `0`, unstarred = `3`.
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
    have hcl : IsCliqueOn (⊤ : SimpleGraph (Fin 3)) Finset.univ := fun _ _ _ _ hne' => hne'
    have hnot : ∀ bfs : Bool,
        ¬ ParamLe (⊤ : SimpleGraph (Fin 3)) 2 false bfs Finset.univ 2 := fun bfs h => by
      have hv := paramLe_iff_paramVal_le.mp h
      rw [paramVal_clique hne hcl] at hv
      simp at hv
    refine ⟨⟨ParamLe.clique hne hcl (by simp), Or.inl rfl⟩,
            ⟨ParamLe.clique hne hcl (by simp), Or.inr (hnot false)⟩,
            ⟨ParamLe.clique hne hcl (by simp), Or.inl rfl⟩,
            ⟨ParamLe.clique hne hcl (by simp), Or.inr (hnot true)⟩⟩
  · -- (3) Path graph `P_3`: `lay*_1 = bfs*_1 = 1` and `lay_1 = bfs_1 = 2`.
    have hbip := bfs_bipartite pathGraph3_bipartite
    have : Nonempty ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := ⟨⟨0, Finset.mem_univ _⟩⟩
    let fTo : pathGraph 3 →g (pathGraph 3).induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) :=
      ⟨fun x => ⟨x, Finset.mem_univ _⟩, fun h => h⟩
    have hconn : ((pathGraph 3).induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))).Connected :=
      Connected.mk fun ⟨u, _⟩ ⟨v, _⟩ => by
        obtain ⟨p⟩ := pathGraph3_connected u v
        exact ⟨p.map fTo⟩
    refine ⟨⟨hbip.1.to_nonbfs,
              Or.inr (ParamLe.not_zero_of_connected_not_clique hconn pathGraph3_not_clique)⟩,
            ⟨hbip.2.to_nonbfs,
              Or.inr (ParamLe.not_one_of_connected_not_clique_unstarred le_rfl
                hconn pathGraph3_not_clique)⟩,
            ⟨hbip.1,
              Or.inr (ParamLe.not_zero_of_connected_not_clique hconn pathGraph3_not_clique)⟩,
            ⟨hbip.2,
              Or.inr (ParamLe.not_one_of_connected_not_clique_unstarred le_rfl
                hconn pathGraph3_not_clique)⟩⟩
  · -- (4) Red-dominating `K_3`-model separates `K_3` from `P_3`.
    refine ⟨⟨fun α => singletonTreeSubgraph (⊤ : SimpleGraph (Fin 3)) α,
              fun _ => true,
              fun α => ⟨⟨α, rfl⟩, singletonTreeSubgraph_isTree _ α⟩,
              fun α β hne => Set.disjoint_singleton.mpr hne,
              fun _ _ _ h => False.elim h,
              fun α => ⟨α, rfl, rfl⟩,
              fun α β hlt v hv => by
                have hv' : v = β := Set.mem_singleton_iff.mp hv
                exact ⟨α, rfl, rfl, hv' ▸ hlt.ne⟩⟩,
            fun h => not_hasOddCliqueModel_three_of_bipartite pathGraph3_bipartite
              ((mainTheorem3Spec_proved.{0}.1 (pathGraph 3) 3).2.1
                ((mainTheorem3Spec_proved.{0}.1 (pathGraph 3) 3).1 h))⟩
  · -- (5) `P_3` has `treewidth ≤ 1` and no `K_3`-model.
    have htw : HasTreewidthLe (pathGraph 3) 1 := by
      let T : SimpleGraph (Fin 2) := ⊤
      have hTtree : T.IsTree := by
        refine ⟨Connected.mk fun x y => by
          by_cases h : x = y
          · subst h; exact Reachable.refl _
          · exact Adj.reachable h, ?_⟩
        intro u p hp
        have h3 := hp.three_le_length
        have hnd := hp.support_nodup
        have hlen := p.length_support
        have hsub : p.support.tail.toFinset.card ≤ 2 :=
          (Finset.card_le_univ _).trans (by simp)
        have hcard_eq : p.support.tail.toFinset.card = p.support.tail.length :=
          List.toFinset_card_of_nodup hnd
        have htl : p.support.tail.length = p.length := by
          cases hs : p.support with
          | nil => exact absurd (p.start_mem_support) (by simp [hs])
          | cons _ _ => simp [hs] at hlen ⊢; omega
        omega
      let B : Fin 2 → Finset (Fin 3) := fun x => if x = 0 then {0, 1} else {1, 2}
      refine ⟨2, by omega, T, hTtree, B, ?_, ?_, ?_, ?_⟩
      · intro v; fin_cases v
        · exact ⟨0, by simp [B]⟩
        · exact ⟨0, by simp [B]⟩
        · exact ⟨1, by simp [B]⟩
      · intro u v hadj
        fin_cases u <;> fin_cases v <;> simp [pathGraph] at hadj
        · exact ⟨0, by simp [B]⟩
        · exact ⟨0, by simp [B]⟩
        · exact ⟨1, by simp [B]⟩
        · exact ⟨1, by simp [B]⟩
      · intro v; fin_cases v <;> dsimp
        · have : Nonempty {x : Fin 2 | (0 : Fin 3) ∈ B x} := ⟨⟨0, by simp [B]⟩⟩
          exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
            fin_cases x <;> fin_cases y <;> simp [B] at hx hy ⊢
        · have : Nonempty {x : Fin 2 | (1 : Fin 3) ∈ B x} := ⟨⟨0, by simp [B]⟩⟩
          exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
            by_cases h : x = y
            · subst h; exact Reachable.refl _
            · exact Adj.reachable (show T.Adj x y from h)
        · have : Nonempty {x : Fin 2 | (2 : Fin 3) ∈ B x} := ⟨⟨1, by simp [B]⟩⟩
          exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
            fin_cases x <;> fin_cases y <;> simp [B] at hx hy ⊢
      · intro x; fin_cases x <;> decide
    exact ⟨htw, (mainTheorem3Spec_proved.{0}.2.2.2.2.1 (pathGraph 3) 1 htw).1⟩
  · -- (6) `P_3` is straight-line planar on `ℤ × ℤ`, and `K_5` contains a `K_5`-model.
    refine ⟨⟨fun i => ((i.val : ℤ), 0), ?_, ?_, ?_, ?_⟩,
            ⟨fun α => singletonTreeSubgraph (⊤ : SimpleGraph (Fin 5)) α,
              fun α => ⟨⟨α, rfl⟩, singletonTreeSubgraph_isTree _ α⟩,
              fun α β hne => Set.disjoint_singleton.mpr hne,
              fun α β hne => ⟨α, rfl, β, rfl, hne⟩⟩⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro u v w hadj hwu hwv
      fin_cases u <;> fin_cases v <;> fin_cases w <;>
        simp [pathGraph, onClosedSeg, orient2D] at hadj hwu hwv ⊢
    · intro w a b hwa hwb hab
      fin_cases w <;> fin_cases a <;> fin_cases b <;>
        simp [pathGraph, orient2D, dot2D] at hwa hwb hab ⊢
    · intro u v x y huv hxy hux huy hvx hvy
      fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;>
        simp [pathGraph] at huv hxy hux huy hvx hvy

/-- **Top-Level Bundled Master Theorem:** proves every definition-level and headline theorem
    specification in `IteratedLayeringStatement.lean` (`BasicsSpec`, `MainTheorem1Spec`–
    `MainTheorem5Spec`, and `NonVacuitySpec`). -/
theorem iteratedLayeringMaster_proved.{u} : IteratedLayeringMasterSpec.{u} :=
  ⟨basicsSpec_proved.{u},
   mainTheorem1Spec_proved.{u},
   mainTheorem2Spec_proved.{u},
   mainTheorem3Spec_proved.{u},
   mainTheorem4Spec_proved.{u},
   mainTheorem5Spec_proved.{u},
   nonVacuitySpec_proved⟩

/-- Standalone check matching `BasicsSpec.{u}`. -/
theorem iteratedLayering_basics.{u} : BasicsSpec.{u} := iteratedLayeringMaster_proved.{u}.1

/-- Standalone check matching `MainTheorem1Spec.{u}` (Figure 5 both `?` arrows & thresholds). -/
theorem iteratedLayering_mainTheorem1.{u} : MainTheorem1Spec.{u} := iteratedLayeringMaster_proved.{u}.2.1

/-- Standalone check matching `MainTheorem2Spec.{u}` (Table 2 `χ` both `?` entries). -/
theorem iteratedLayering_mainTheorem2.{u} : MainTheorem2Spec.{u} := iteratedLayeringMaster_proved.{u}.2.2.1

/-- Standalone check matching `MainTheorem3Spec.{u}` (Table 2 `odd-K_t` / `K_t` / `tw` / planar;
    upper-bound lifting credits `[KWY26]` Sec. 5 Prop. 22 & footnotes 3–5). -/
theorem iteratedLayering_mainTheorem3.{u} : MainTheorem3Spec.{u} := iteratedLayeringMaster_proved.{u}.2.2.2.1

/-- Standalone check matching `MainTheorem4Spec.{u}` (§3.5 Lemma 3.16 open Q, Lemma 3.17, `K_{a,b}`). -/
theorem iteratedLayering_mainTheorem4.{u} : MainTheorem4Spec.{u} := iteratedLayeringMaster_proved.{u}.2.2.2.2.1

/-- Standalone check matching `MainTheorem5Spec.{u}` (Table 2 `n`-vertex `bfs*_1` & Prop. 6). -/
theorem iteratedLayering_mainTheorem5.{u} : MainTheorem5Spec.{u} := iteratedLayeringMaster_proved.{u}.2.2.2.2.2.1

/-- Standalone check matching `NonVacuitySpec`. -/
theorem iteratedLayering_nonVacuity : NonVacuitySpec := iteratedLayeringMaster_proved.{0}.2.2.2.2.2.2

/-- Exact graph-level identities for the four named extremal families (`K_{2^{k - 2}, N}`,
    `K_{2^m, N}`, `K_{a, b}`, and `splitCocktail b a`), complementing the existential
    witness conjuncts in `MainTheorem4Spec` and `MainTheorem5Spec`. -/
theorem named_family_identities :
    (∀ (k N : ℕ), 2 ≤ k → 1 ≤ N →
      layLe (completeBipartite (2 ^ (k - 2)) N) 2 k ∧
      (2 ^ (k - 2) ≤ N → layEq (completeBipartite (2 ^ (k - 2)) N) 2 k)) ∧
    (∀ (m N : ℕ), 1 ≤ m → 2 ^ m ≤ N →
      layStarEq (completeBipartite (2 ^ m) N) 2 (m + 1)) ∧
    (∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      bfsStarEq (completeBipartite a b) 2 (if max a b ≤ 1 then 0 else min a b)) ∧
    (∀ (b a : ℕ),
      bfsStarEq (splitCocktail b a) 1 (splitCocktailBfsStar b a)) :=
  ⟨fun _ _ hk hN => completeBipartite_lay_exact hk hN,
   fun _ _ hm hN => completeBipartite_layStar_exact hm hN,
   fun _ _ ha hb => completeBipartite_bfsStarEq ha hb,
   splitCocktail_bfsStarEq⟩

end IteratedLayerings
