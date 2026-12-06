import IteratedLayerings.IteratedLayeringThresholds

/-!
# Iterated Layering Planar Witnesses (`T_3` and `Kleetope(oct)`)

Exact integer straight-line planar embeddings (`IsStraightLinePlanar` on `ℤ × ℤ`, verifying all
four clauses including vertex-off-nonincident-edge `onClosedSeg`) and exact kernel-checked BFS
layering values (`bfs*_1 = 3`, `bfs_1 = 4`, zero `native_decide`, zero `sorry`) for:

1. **`t3FinGraph`** (`27` vertices, `60` edges): concrete `Fin 27` realization of the treewidth-`3`
   extremal graph `T_3 = K_3 ⋈_1 T_2`, realizing `bfs*_1(G) = 3, bfs_1(G) = 4` among planar
   graphs of treewidth `3`.
2. **`koGraph`** (`14` vertices, `36` edges): the Kleetope of the octahedron (a maximal planar
   triangulation), showing `bfs*_1 = 3, bfs_1 = 4` is achieved already at `14` vertices.
-/

namespace IteratedLayerings

open SimpleGraph

/-! ### 1. Sound Edge-List Straight-Line Planarity & Edge-Count Checkers -/

section PlanarChecker

/-- Auxiliary `Bool` checker for all unordered distinct pairs `(x, y)` (`x` before `y`) in a list. -/
def allPairsB {α : Type*} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (p x) && allPairsB p xs

theorem allPairsB_iff {α : Type*} {p : α → α → Bool} :
    ∀ {l : List α}, allPairsB p l = true ↔
      ∀ x y, (∃ l₁ l₂ l₃, l = l₁ ++ x :: l₂ ++ y :: l₃) → p x y = true
  | [] => by simp [allPairsB]
  | a :: xs => by
      simp only [allPairsB, Bool.and_eq_true, List.all_eq_true, allPairsB_iff]
      constructor
      · rintro ⟨ha, hxs⟩ x y ⟨l₁, l₂, l₃, heq⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ha y (by simp)
        | cons b l₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact hxs x y ⟨l₁', l₂, l₃, heq.2⟩
      · intro h
        refine ⟨fun y hy => ?_, fun x y ⟨l₁, l₂, l₃, heq⟩ =>
          h x y ⟨a :: l₁, l₂, l₃, by simp [heq]⟩⟩
        obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hy
        exact h a y ⟨[], l₂, l₃, by simp⟩

theorem allPairsB_of_mem_ne {α : Type*} {p : α → α → Bool} {l : List α}
    (hp : allPairsB p l = true) (hsym : ∀ x y, p x y = true → p y x = true)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : p x y = true := by
  induction l with
  | nil => cases hx
  | cons a xs ih =>
    simp only [allPairsB, Bool.and_eq_true, List.all_eq_true] at hp
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact hp.1 y hy'
    · exact hsym y x (hp.1 x hx')
    · exact ih hp.2 hx' hy'

theorem nodup_of_allPairsB_ne {α : Type*} [DecidableEq α] {l : List α}
    (h : allPairsB (fun x y => decide (x ≠ y)) l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    simp only [allPairsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 a ha rfl, ih h.2⟩

private def intIsZero : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

private theorem intIsZero_eq_true_iff (a : ℤ) : intIsZero a = true ↔ a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | negSucc _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

private def intBle (a b : ℤ) : Bool :=
  match Int.sub b a with | .ofNat _ => true | .negSucc _ => false

private theorem intBle_eq_true_iff (a b : ℤ) : intBle a b = true ↔ a ≤ b := by
  unfold intBle
  cases h : Int.sub b a with
  | ofNat n =>
    simp only [true_iff]
    change b - a = Int.ofNat n at h
    rw [Int.ofNat_eq_natCast] at h; omega
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    change b - a = Int.negSucc n at h
    rw [Int.negSucc_eq] at h; omega

private def intBlt (a b : ℤ) : Bool := intBle (Int.add a 1) b

private theorem intBlt_eq_true_iff (a b : ℤ) : intBlt a b = true ↔ a < b := by
  unfold intBlt; rw [intBle_eq_true_iff]
  change a + 1 ≤ b ↔ a < b; omega

/-- `Bool` mirror of `onClosedSeg`. -/
def onClosedSegB (a b p : ℤ × ℤ) : Bool :=
  intIsZero (orient2D a b p) &&
  (intBle a.1 p.1 || intBle b.1 p.1) && (intBle p.1 a.1 || intBle p.1 b.1) &&
  (intBle a.2 p.2 || intBle b.2 p.2) && (intBle p.2 a.2 || intBle p.2 b.2)

theorem onClosedSegB_eq_true_iff (a b p : ℤ × ℤ) :
    onClosedSegB a b p = true ↔ onClosedSeg a b p := by
  simp [onClosedSegB, onClosedSeg, intIsZero_eq_true_iff, intBle_eq_true_iff, min_le_iff, le_max_iff, and_assoc]

/-- `Bool` mirror of `segsIntersect`. -/
def segsIntersectB (a b c d : ℤ × ℤ) : Bool :=
  (intBlt (Int.mul (orient2D a b c) (orient2D a b d)) 0 &&
   intBlt (Int.mul (orient2D c d a) (orient2D c d b)) 0) ||
  onClosedSegB a b c || onClosedSegB a b d || onClosedSegB c d a || onClosedSegB c d b

theorem segsIntersectB_eq_true_iff (a b c d : ℤ × ℤ) :
    segsIntersectB a b c d = true ↔ segsIntersect a b c d := by
  simp [segsIntersectB, segsIntersect, onClosedSegB_eq_true_iff, intBlt_eq_true_iff, or_assoc]

/-- Non-overlapping incident edges check (`orient2D ≠ 0 ∨ dot2D < 0`). -/
def incOkB (w a b : ℤ × ℤ) : Bool :=
  !intIsZero (orient2D w a b) || intBlt (dot2D w a b) 0

theorem incOkB_sound {w a b : ℤ × ℤ} (h : incOkB w a b = true) :
    orient2D w a b ≠ 0 ∨ dot2D w a b < 0 := by
  simp only [incOkB, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    intIsZero_eq_true_iff, intBlt_eq_true_iff] at h
  exact h

private theorem orient2D_swap23 (w a b : ℤ × ℤ) : orient2D w b a = - orient2D w a b := by
  unfold orient2D; ring

private theorem orient2D_swap12 (a b p : ℤ × ℤ) : orient2D b a p = - orient2D a b p := by
  unfold orient2D; ring

private theorem dot2D_swap23 (w a b : ℤ × ℤ) : dot2D w b a = dot2D w a b := by
  unfold dot2D; ring

private theorem onClosedSeg_symm {a b p : ℤ × ℤ} (h : onClosedSeg a b p) :
    onClosedSeg b a p := by
  rcases h with ⟨ho, h1, h2, h3, h4⟩
  refine ⟨by rw [orient2D_swap12, ho, neg_zero], ?_, ?_, ?_, ?_⟩
  · rwa [min_comm]
  · rwa [max_comm]
  · rwa [min_comm]
  · rwa [max_comm]

private theorem segsIntersect_swap12 {a b c d : ℤ × ℤ} (h : segsIntersect a b c d) :
    segsIntersect b a c d := by
  rcases h with ⟨h1, h2⟩ | h | h | h | h
  · left; refine ⟨?_, by rw [mul_comm]; exact h2⟩
    have : orient2D b a c * orient2D b a d = orient2D a b c * orient2D a b d := by
      rw [orient2D_swap12 a b c, orient2D_swap12 a b d]; ring
    rwa [this]
  · exact Or.inr (Or.inl (onClosedSeg_symm h))
  · exact Or.inr (Or.inr (Or.inl (onClosedSeg_symm h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

private theorem segsIntersect_comm {a b c d : ℤ × ℤ} (h : segsIntersect a b c d) :
    segsIntersect c d a b := by
  rcases h with ⟨h1, h2⟩ | h | h | h | h
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private theorem incOk_symm {w a b : ℤ × ℤ} (h : orient2D w a b ≠ 0 ∨ dot2D w a b < 0) :
    orient2D w b a ≠ 0 ∨ dot2D w b a < 0 := by
  rcases h with h | h
  · left; rw [orient2D_swap23]; exact neg_ne_zero.mpr h
  · right; rwa [dot2D_swap23]

private def finBeq {n : ℕ} (a b : Fin n) : Bool := Nat.beq a.val b.val

private theorem finBeq_eq_true_iff {n : ℕ} (a b : Fin n) : finBeq a b = true ↔ a = b := by
  unfold finBeq; rw [Nat.beq_eq, Fin.ext_iff]

/-- Pairwise check for two distinct ordered edges `(u, v)` and `(x, y)`. -/
def edgePairOkB {n : ℕ} (pos : Fin n → ℤ × ℤ) (e₁ e₂ : Fin n × Fin n) : Bool :=
  if finBeq e₁.1 e₂.1 then incOkB (pos e₁.1) (pos e₁.2) (pos e₂.2)
  else if finBeq e₁.1 e₂.2 then incOkB (pos e₁.1) (pos e₁.2) (pos e₂.1)
  else if finBeq e₁.2 e₂.1 then incOkB (pos e₁.2) (pos e₁.1) (pos e₂.2)
  else if finBeq e₁.2 e₂.2 then incOkB (pos e₁.2) (pos e₁.1) (pos e₂.1)
  else !segsIntersectB (pos e₁.1) (pos e₁.2) (pos e₂.1) (pos e₂.2)

private theorem edgePairOkB_symm {n : ℕ} (pos : Fin n → ℤ × ℤ) {e₁ e₂ : Fin n × Fin n}
    (ho₁ : e₁.1.val < e₁.2.val) (ho₂ : e₂.1.val < e₂.2.val) (hne : e₁ ≠ e₂)
    (h : edgePairOkB pos e₁ e₂ = true) : edgePairOkB pos e₂ e₁ = true := by
  rcases e₁ with ⟨u, v⟩; rcases e₂ with ⟨x, y⟩
  have hinc : ∀ a b c, incOkB a b c = true → incOkB a c b = true := fun a b c hc => by
    simp only [incOkB, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      intIsZero_eq_true_iff, intBlt_eq_true_iff] at hc ⊢
    exact incOk_symm hc
  unfold edgePairOkB at h ⊢; dsimp only at h ⊢
  by_cases h1 : u = x
  · subst h1; simp only [finBeq_eq_true_iff, ↓reduceIte] at h ⊢; exact hinc _ _ _ h
  · by_cases h2 : u = y
    · subst h2
      have hxv : x ≠ v := fun e => by subst e; dsimp at ho₁ ho₂; omega
      have hxu : x ≠ u := Ne.symm h1
      simp only [finBeq_eq_true_iff, h1, hxu, hxv, ↓reduceIte] at h ⊢
      exact hinc _ _ _ h
    · by_cases h3 : v = x
      · subst h3
        simp only [finBeq_eq_true_iff, h1, h2, Ne.symm h1, ↓reduceIte] at h ⊢
        exact hinc _ _ _ h
      · by_cases h4 : v = y
        · subst h4
          have hxu : x ≠ u := Ne.symm h1
          have hxv : x ≠ v := Ne.symm h3
          have hvu : v ≠ u := Ne.symm h2
          simp only [finBeq_eq_true_iff, h1, h2, h3, hxu, hxv, hvu, ↓reduceIte] at h ⊢
          exact hinc _ _ _ h
        · simp only [finBeq_eq_true_iff, h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
            ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            segsIntersectB_eq_true_iff] at h ⊢
          exact fun hs => h (segsIntersect_comm hs)

/-- Full straight-line planarity `Bool` verifier for an ordered, duplicate-free edge list. -/
def checkPlanarEdgesB (n : ℕ) (edges : List (Fin n × Fin n)) (pos : Fin n → ℤ × ℤ) : Bool :=
  edges.all (fun e => e.1.val.blt e.2.val) &&
  allPairsB (fun e₁ e₂ => !(finBeq e₁.1 e₂.1 && finBeq e₁.2 e₂.2)) edges &&
  allPairsB (fun u v => !(intIsZero (Int.sub (pos u).1 (pos v).1) && intIsZero (Int.sub (pos u).2 (pos v).2))) (List.finRange n) &&
  edges.all (fun e => (List.finRange n).all fun w =>
    finBeq w e.1 || finBeq w e.2 || !onClosedSegB (pos e.1) (pos e.2) (pos w)) &&
  allPairsB (edgePairOkB pos) edges

/-- Undirected `SimpleGraph` built from a list of strictly ordered pairs `(u, v)`. -/
def graphOfEdges (n : ℕ) (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ edges

theorem graphOfEdges_adj_iff {n : ℕ} {edges : List (Fin n × Fin n)}
    (hord : ∀ e ∈ edges, e.1.val < e.2.val) {u v : Fin n} :
    (graphOfEdges n edges).Adj u v ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges := by
  simp only [graphOfEdges, SimpleGraph.fromRel_adj, ne_eq, and_iff_right_iff_imp]
  rintro (h | h) rfl <;> (have := hord _ h; dsimp at this; omega)

/-- Soundness of `checkPlanarEdgesB` for `IsStraightLinePlanar (graphOfEdges n edges)`. -/
theorem isStraightLinePlanar_of_check {n : ℕ} {edges : List (Fin n × Fin n)}
    {pos : Fin n → ℤ × ℤ} (h : checkPlanarEdgesB n edges pos = true) :
    IsStraightLinePlanar (graphOfEdges n edges) := by
  simp only [checkPlanarEdgesB, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hord, hne_e⟩, hinjB⟩, hverts⟩, hpairs⟩ := h
  have hpair_sym : ∀ {e₁ e₂}, e₁ ∈ edges → e₂ ∈ edges → e₁ ≠ e₂ →
      edgePairOkB pos e₁ e₂ = true := by
    intro e₁ e₂ h1 h2 hne
    have hdir : ∀ l : List (Fin n × Fin n), (∀ e ∈ l, e.1.val < e.2.val) →
        allPairsB (edgePairOkB pos) l = true → ∀ a b, a ∈ l → b ∈ l → a ≠ b →
        edgePairOkB pos a b = true := by
      intro l; induction l with
      | nil => intro _ _ _ _ ha; cases ha
      | cons c xs ih =>
        intro ho hp a b ha hb hab
        simp only [allPairsB, Bool.and_eq_true, List.all_eq_true] at hp
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact hp.1 b hb'
        · exact edgePairOkB_symm pos (ho b (List.mem_cons_self ..)) (ho a (List.mem_cons_of_mem _ ha'))
            hab.symm (hp.1 a ha')
        · exact ih (fun e he => ho e (List.mem_cons_of_mem _ he)) hp.2 a b ha' hb' hab
    exact hdir edges hord hpairs e₁ e₂ h1 h2 hne
  refine ⟨pos, ?_, ?_, ?_, ?_⟩
  · intro u v heq; by_contra huv
    have hbad := allPairsB_of_mem_ne hinjB (fun a b hx => by
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
        intIsZero_eq_true_iff] at hx ⊢
      intro ⟨h1, h2⟩; apply hx
      change (pos b).1 - (pos a).1 = 0 at h1; change (pos b).2 - (pos a).2 = 0 at h2
      exact ⟨by change (pos a).1 - (pos b).1 = 0; omega,
             by change (pos a).2 - (pos b).2 = 0; omega⟩)
      (List.mem_finRange u) (List.mem_finRange v) huv
    simp only [heq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      intIsZero_eq_true_iff] at hbad
    exact hbad ⟨Int.sub_self _, Int.sub_self _⟩
  · intro u v w huv hwu hwv hseg
    rcases (graphOfEdges_adj_iff hord).mp huv with hmem | hmem
    · have hw := hverts (u, v) hmem w (List.mem_finRange w)
      simp only [Bool.or_eq_true, finBeq_eq_true_iff, hwu, hwv, false_or, Bool.not_eq_true'] at hw
      exact Bool.false_ne_true (hw.symm.trans ((onClosedSegB_eq_true_iff ..).mpr hseg))
    · have hw := hverts (v, u) hmem w (List.mem_finRange w)
      simp only [Bool.or_eq_true, finBeq_eq_true_iff, hwu, hwv, false_or, Bool.not_eq_true'] at hw
      exact Bool.false_ne_true (hw.symm.trans ((onClosedSegB_eq_true_iff ..).mpr (onClosedSeg_symm hseg)))
  · intro w a b hwa hwb hab
    rcases (graphOfEdges_adj_iff hord).mp hwa with h1 | h1 <;>
      rcases (graphOfEdges_adj_iff hord).mp hwb with h2 | h2
    · have hp := hpair_sym h1 h2 (fun e => hab (Prod.mk.inj e).2)
      simp only [edgePairOkB, finBeq_eq_true_iff, ↓reduceIte] at hp; exact incOkB_sound hp
    · have hwb' : w ≠ b := fun e => by subst e; have := hord _ h2; dsimp at this; omega
      have hp := hpair_sym h1 h2 (fun e => hwb' (Prod.mk.inj e).1)
      simp only [edgePairOkB, finBeq_eq_true_iff, hwb', ↓reduceIte] at hp; exact incOkB_sound hp
    · have haw : a ≠ w := fun e => by subst e; have := hord _ h1; dsimp at this; omega
      have hab' : a ≠ b := hab
      have hp := hpair_sym h1 h2 (fun e => haw (Prod.mk.inj e).1)
      simp only [edgePairOkB, finBeq_eq_true_iff, haw, hab', ↓reduceIte] at hp; exact incOkB_sound hp
    · have haw : a ≠ w := fun e => by subst e; have := hord _ h1; dsimp at this; omega
      have hwb' : w ≠ b := fun e => by subst e; have := hord _ h2; dsimp at this; omega
      have hp := hpair_sym h1 h2 (fun e => hab (Prod.mk.inj e).1)
      simp only [edgePairOkB, finBeq_eq_true_iff, hab, haw, hwb', ↓reduceIte] at hp; exact incOkB_sound hp
  · intro u v x y huv hxy hux huy hvx hvy hseg
    have hdisj : ∀ {a b c d : Fin n}, (a, b) ∈ edges → (c, d) ∈ edges →
        a ≠ c → a ≠ d → b ≠ c → b ≠ d → ¬ segsIntersect (pos a) (pos b) (pos c) (pos d) := by
      intro a b c d h1 h2 hac had hbc hbd hs
      have hp := hpair_sym h1 h2 (fun e => hac (Prod.mk.inj e).1)
      simp only [edgePairOkB, finBeq_eq_true_iff, hac, had, hbc, hbd, ↓reduceIte, Bool.not_eq_true'] at hp
      exact Bool.false_ne_true (hp.symm.trans ((segsIntersectB_eq_true_iff ..).mpr hs))
    rcases (graphOfEdges_adj_iff hord).mp huv with h1 | h1 <;>
      rcases (graphOfEdges_adj_iff hord).mp hxy with h2 | h2
    · exact hdisj h1 h2 hux huy hvx hvy hseg
    · exact hdisj h1 h2 huy hux hvy hvx (segsIntersect_comm (segsIntersect_swap12 (segsIntersect_comm hseg)))
    · exact hdisj h1 h2 hvx hvy hux huy (segsIntersect_swap12 hseg)
    · exact hdisj h1 h2 hvy hvx huy hux
        (segsIntersect_comm (segsIntersect_swap12 (segsIntersect_comm (segsIntersect_swap12 hseg))))

/-- Exact edge count `edgeCard (graphOfEdges n edges) = edges.length` for ordered distinct edges. -/
theorem edgeCard_graphOfEdges {n : ℕ} {edges : List (Fin n × Fin n)}
    (hord : edges.all (fun e => decide (e.1.val < e.2.val)) = true)
    (hnd : allPairsB (fun e₁ e₂ => decide (e₁ ≠ e₂)) edges = true) :
    edgeCard (graphOfEdges n edges) = edges.length := by
  classical
  have hord' : ∀ e ∈ edges, e.1.val < e.2.val := by simpa [List.all_eq_true] using hord
  have hnodup : edges.Nodup := nodup_of_allPairsB_ne hnd
  let f : Fin n × Fin n → Sym2 (Fin n) := fun p => s(p.1, p.2)
  have hmap_nd : (edges.map f).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb heq => ?_) hnodup
    rcases a with ⟨u, v⟩; rcases b with ⟨x, y⟩
    have huv : u.val < v.val := hord' (u, v) ha
    have hxy : x.val < y.val := hord' (x, y) hb
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans huv hxy) (lt_irrefl _)
  have hset : (edges.map f).toFinset = (graphOfEdges n edges).edgeFinset := by
    ext e; refine Sym2.ind (fun u v => ?_) e
    simp only [List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, graphOfEdges_adj_iff hord']
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hab
      · exact Or.inr hab
    · rintro (h | h)
      · exact ⟨(u, v), h, rfl⟩
      · exact ⟨(v, u), h, Sym2.eq_swap⟩
  rw [edgeCard, ← hset, List.toFinset_card_of_nodup hmap_nd, List.length_map]

end PlanarChecker

/-! ### 2. `T_3` (27 Vertices, 60 Edges) Straight-Line Planar Witness -/

section T3Witness

/-- Ordered 60-edge list of `T_3` on `Fin 27` (hub triangle `{0, 1, 2}` + 3 blocks of 8). -/
def t3Edges : List (Fin 27 × Fin 27) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10),
   (1, 2), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18),
   (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26),
   (3, 4), (3, 5), (3, 6), (3, 7), (4, 8), (4, 9), (4, 10), (5, 6), (6, 7), (8, 9), (9, 10),
   (11, 12), (11, 13), (11, 14), (11, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (16, 17), (17, 18),
   (19, 20), (19, 21), (19, 22), (19, 23), (20, 24), (20, 25), (20, 26), (21, 22), (22, 23), (24, 25), (25, 26)]

/-- Concrete `Fin 27` graph `T_3`. -/
def t3FinGraph : SimpleGraph (Fin 27) := graphOfEdges 27 t3Edges

/-- Exact `ℤ × ℤ` convex-parabolic straight-line planar drawing of `T_3`. -/
def t3Pos (v : Fin 27) : ℤ × ℤ :=
  match v.val with
  | 0 => (0, 100) | 1 => (-100, -100) | 2 => (100, -100)
  | 3 => (-1, 121) | 4 => (1, 121) | 5 => (-4, 136) | 6 => (-3, 129) | 7 => (-2, 124)
  | 8 => (2, 124) | 9 => (3, 129) | 10 => (4, 136)
  | 11 => (-121, -101) | 12 => (-121, -99) | 13 => (-136, -104) | 14 => (-129, -103) | 15 => (-124, -102)
  | 16 => (-124, -98) | 17 => (-129, -97) | 18 => (-136, -96)
  | 19 => (121, -101) | 20 => (121, -99) | 21 => (136, -104) | 22 => (129, -103) | 23 => (124, -102)
  | 24 => (124, -98) | 25 => (129, -97) | _ => (136, -96)

theorem t3Fin_planar : IsStraightLinePlanar t3FinGraph :=
  isStraightLinePlanar_of_check (pos := t3Pos) (by decide)

end T3Witness

/-! ### 3. `Kleetope(oct)` (14 Vertices, 36 Edges): Planarity & Exact `bfs*_1 = 3, bfs_1 = 4` -/

section KleetopeOctWitness

/-- Ordered 36-edge list of the Kleetope of the octahedron on `Fin 14`. -/
def koEdges : List (Fin 14 × Fin 14) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9),
   (1, 2), (1, 3), (1, 4), (1, 5), (1, 10), (1, 11), (1, 12), (1, 13),
   (2, 4), (2, 5), (2, 6), (2, 7), (2, 10), (2, 11),
   (3, 4), (3, 5), (3, 8), (3, 9), (3, 12), (3, 13),
   (4, 6), (4, 8), (4, 10), (4, 12), (5, 7), (5, 9), (5, 11), (5, 13)]

/-- Concrete `Fin 14` graph `Kleetope(oct)`. -/
def koGraph : SimpleGraph (Fin 14) := graphOfEdges 14 koEdges

/-- Exact `ℤ × ℤ` straight-line planar drawing of `Kleetope(oct)`. -/
def koPos : Fin 14 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (90, 30) | 2 => (144, 0) | 3 => (54, 30)
  | 4 => (72, 72) | 5 => (72, 12) | 6 => (72, 144) | 7 => (72, 4)
  | 8 => (42, 34) | 9 => (42, 14) | 10 => (102, 34) | 11 => (102, 14)
  | 12 => (72, 44) | 13 => (72, 24)

theorem ko_planar : IsStraightLinePlanar koGraph :=
  isStraightLinePlanar_of_check (pos := koPos) (by decide)

theorem ko_edgeCard : edgeCard koGraph = 36 :=
  edgeCard_graphOfEdges (by decide) (by decide)

/-- Fast 14-bit adjacency mask table for `koGraph`. -/
def koAdj : Fin 14 → ℕ
  | 0 => 1020 | 1 => 15420 | 2 => 3315 | 3 => 13107 | 4 => 5455 | 5 => 10895
  | 6 => 21 | 7 => 37 | 8 => 25 | 9 => 41 | 10 => 22 | 11 => 38 | 12 => 26 | 13 => 42

theorem koGraph_adj_iff_testBit (u v : Fin 14) :
    koGraph.Adj u v ↔ (koAdj u).testBit v.val = true := by
  have hordB : koEdges.all (fun e => decide (e.1.val < e.2.val)) = true := by decide
  have hord : ∀ e ∈ koEdges, e.1.val < e.2.val := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp hordB e he)
  unfold koGraph; rw [graphOfEdges_adj_iff hord]
  have h : (List.finRange 14).all (fun a => (List.finRange 14).all fun b =>
      decide (((a, b) ∈ koEdges ∨ (b, a) ∈ koEdges) ↔ (koAdj a).testBit b.val = true)) = true := by
    decide
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h u (List.mem_finRange u) v (List.mem_finRange v)

/-- Sound distance certificate: `d v = 0 ↔ v = r`, 1-Lipschitz on edges, and positive-depth
    predecessors imply `G[S]` is connected and `bfsLayerOn G S r v = d v` for all `v ∈ S`. -/
theorem bfsLayerOn_eq_of_cert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {r : V} (hr : r ∈ S) (d : V → ℕ)
    (hr0 : ∀ v ∈ S, d v = 0 ↔ v = r)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → d v ≤ d u + 1)
    (hpred : ∀ v ∈ S, 0 < d v → ∃ u ∈ S, G.Adj u v ∧ d u + 1 = d v) :
    (G.induce (S : Set V)).Connected ∧ ∀ v ∈ S, bfsLayerOn G S r v = d v := by
  have hwalk_le : ∀ {x y : (S : Set V)} (w : (G.induce (S : Set V)).Walk x y),
      d y.1 ≤ d x.1 + w.length := by
    intro x y w; induction w with
    | nil => simp
    | @cons a b _ hab _ ih =>
      have := hlip a.1 a.2 b.1 b.2 hab; simp only [Walk.length_cons]; omega
  have hreach_le : ∀ k : ℕ, ∀ v (hv : v ∈ S), d v = k →
      ∃ w : (G.induce (S : Set V)).Walk ⟨r, hr⟩ ⟨v, hv⟩, w.length = k := by
    intro k; induction k with
    | zero =>
      intro v hv hdv
      have hvr : v = r := (hr0 v hv).mp hdv
      subst hvr; exact ⟨.nil, rfl⟩
    | succ k ih =>
      intro v hv hdv
      obtain ⟨u, hu, huv, hdu⟩ := hpred v hv (by omega)
      obtain ⟨w, hw⟩ := ih u hu (by omega)
      have huv' : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact ⟨w.concat huv', by rw [Walk.length_concat]; omega⟩
  have hconn : (G.induce (S : Set V)).Connected := by
    have : Nonempty (S : Set V) := ⟨⟨r, hr⟩⟩
    exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
      obtain ⟨wx, _⟩ := hreach_le (d x) x hx rfl
      obtain ⟨wy, _⟩ := hreach_le (d y) y hy rfl
      exact Reachable.trans (Reachable.symm ⟨wx⟩) ⟨wy⟩
  refine ⟨hconn, fun v hv => ?_⟩
  rw [bfsLayerOn_of_mem hr hv]
  obtain ⟨w, hw⟩ := hreach_le (d v) v hv rfl
  have hle1 : (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨v, hv⟩ ≤ d v :=
    hw ▸ SimpleGraph.dist_le w
  obtain ⟨ws, hws⟩ := (hconn ⟨r, hr⟩ ⟨v, hv⟩).exists_walk_length_eq_dist
  have hle2 : d v ≤ (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨v, hv⟩ := by
    have h1 : d v ≤ d r + ws.length := hwalk_le ws
    have hdr : d r = 0 := (hr0 r hr).mpr rfl
    omega
  exact le_antisymm hle1 hle2

/-- Convert a 14-bit mask into a `Finset (Fin 14)`. -/
def maskToSet (m : ℕ) : Finset (Fin 14) :=
  Finset.univ.filter fun v => m.testBit v.val = true

theorem mem_maskToSet_iff {m : ℕ} {v : Fin 14} :
    v ∈ maskToSet m ↔ m.testBit v.val = true := by
  simp [maskToSet]

private theorem testBit_one_shl (a b : ℕ) :
    (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem testBit_false_of_lt14 {m w : ℕ} (hm : m < 16384) (hw : 14 ≤ w) :
    m.testBit w = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by
    calc (16384 : ℕ) = 2 ^ 14 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw))

private theorem exists_bit_of_ne_zero {m : ℕ} (hm : m < 16384) (hne : m ≠ 0) :
    ∃ v : Fin 14, m.testBit v.val = true := by
  by_contra hall; push Not at hall
  apply hne; apply Nat.eq_of_testBit_eq; intro w
  rw [Nat.zero_testBit]
  by_cases hw : w < 14
  · exact Bool.eq_false_iff.mpr (hall ⟨w, hw⟩)
  · exact testBit_false_of_lt14 hm (by omega)

private theorem koAdj_lt14 (u : Fin 14) : koAdj u < 16384 := by
  fin_cases u <;> decide

theorem maskToSet_xor_single {m : ℕ} {r : Fin 14} (hr : m.testBit r.val = true) :
    maskToSet (m ^^^ (1 <<< r.val)) = (maskToSet m).erase r := by
  ext v; simp only [mem_maskToSet_iff, Finset.mem_erase, Nat.testBit_xor, testBit_one_shl]
  by_cases hv : v = r
  · subst hv; simp [hr]
  · have hne : r.val ≠ v.val := fun e => hv (Fin.ext e.symm)
    simp [hv, hne]

/-- Bitwise BFS layer generator on `koGraph` restricted to `mask`, starting from `r` (`≤ 14` fuel). -/
def koBfsAux : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, mask, vis, cur =>
      if cur == 0 then []
      else
        let nxt := ((List.finRange 14).foldl
          (fun acc u => if cur.testBit u.val then acc ||| koAdj u else acc) 0) &&& mask
        let fresh := nxt - (nxt &&& vis)
        cur :: koBfsAux fuel mask (vis ||| fresh) fresh

def koBfsLayers (mask : ℕ) (r : Fin 14) : List ℕ :=
  koBfsAux 14 mask (1 <<< r.val) (1 <<< r.val)

/-- First layer index containing `v` (`ls.length` if absent). -/
def layerDepth (ls : List ℕ) (v : Fin 14) : ℕ :=
  match ls with
  | [] => 0
  | l :: rest => if l.testBit v.val then 0 else 1 + layerDepth rest v

/-- Certificate verifying that `ls` is the exact BFS partition of `koGraph[mask]` from `r`. -/
def checkBfsAux (mask : ℕ) (prev vis : ℕ) : List ℕ → Bool
  | [] => vis == mask
  | cur :: rest =>
      (cur != 0) &&
      ((cur &&& vis) == 0) &&
      ((cur &&& mask) == cur) &&
      ((List.finRange 14).all fun v =>
        !cur.testBit v.val ||
        (prev == 0 || (koAdj v &&& prev) != 0) &&
        let reach := vis ||| cur ||| rest.headD 0
        ((koAdj v &&& mask) &&& reach) == (koAdj v &&& mask)) &&
      checkBfsAux mask cur (vis ||| cur) rest

def checkBfsCert (mask : ℕ) (r : Fin 14) (ls : List ℕ) : Bool :=
  (mask < 16384) && mask.testBit r.val &&
  match ls with
  | [] => false
  | l0 :: rest => (l0 == (1 <<< r.val)) && checkBfsAux mask 0 0 (l0 :: rest)

private theorem checkBfsAux_sound {mask : ℕ} (hm : mask < 16384) :
    ∀ (ls : List ℕ) (prev vis : ℕ),
      checkBfsAux mask prev vis ls = true →
      (∀ v : Fin 14, prev.testBit v.val = true → vis.testBit v.val = true) →
      (∀ v : Fin 14, vis.testBit v.val = true → mask.testBit v.val = true) →
      (∀ v : Fin 14, mask.testBit v.val = true → vis.testBit v.val = false →
        ∃ i < ls.length, (ls.getD i 0).testBit v.val = true) ∧
      (∀ i < ls.length, ∀ v : Fin 14, (ls.getD i 0).testBit v.val = true →
        mask.testBit v.val = true ∧ vis.testBit v.val = false ∧ layerDepth ls v = i) ∧
      (∀ (u v : Fin 14), (ls.getD 0 0).testBit u.val = true → mask.testBit v.val = true →
        koGraph.Adj u v → vis.testBit v.val = true ∨ (ls.getD 0 0).testBit v.val = true ∨
          (ls.getD 1 0).testBit v.val = true) ∧
      (∀ i < ls.length, ∀ v : Fin 14, (ls.getD i 0).testBit v.val = true →
        (i = 0 → prev ≠ 0 → ∃ u : Fin 14, prev.testBit u.val = true ∧ koGraph.Adj u v) ∧
        (0 < i → ∃ u : Fin 14, (ls.getD (i - 1) 0).testBit u.val = true ∧ koGraph.Adj u v)) ∧
      (∀ i < ls.length, ∀ u v : Fin 14, (ls.getD i 0).testBit u.val = true →
        mask.testBit v.val = true → koGraph.Adj u v →
        vis.testBit v.val = true ∨ layerDepth ls v ≤ i + 1)
  | [], prev, vis, hck, _, _ => by
      simp only [checkBfsAux, beq_iff_eq] at hck; subst hck
      exact ⟨fun _ hm1 hm0 => by simp [hm1] at hm0,
        fun _ hi => absurd hi (by simp), fun _ _ hu => by simp [List.getD] at hu,
        fun _ hi => absurd hi (by simp), fun _ hi => absurd hi (by simp)⟩
  | cur :: rest, prev, vis, hck, hpv, hvm => by
      simp only [checkBfsAux, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hck
      obtain ⟨⟨⟨⟨hcur_nz, hdisj⟩, hsub⟩, hverts⟩, hrest⟩ := hck
      have hcur_sub : ∀ v : Fin 14, cur.testBit v.val = true → mask.testBit v.val = true := by
        intro v hv; have := congrArg (fun x => x.testBit v.val) hsub
        rw [Nat.testBit_and, hv, Bool.true_and] at this; exact this
      have hcur_disj : ∀ v : Fin 14, cur.testBit v.val = true → vis.testBit v.val = false := by
        intro v hv; have := congrArg (fun x => x.testBit v.val) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit, hv, Bool.true_and] at this; exact this
      have ⟨ih_cov, ih_dep, _, ih_pred, ih_lip⟩ := checkBfsAux_sound hm rest cur (vis ||| cur) hrest
        (fun v hv => by rw [Nat.testBit_or, hv, Bool.or_true])
        (fun v hv => by
          rw [Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with h1 | h2; exact hvm v h1; exact hcur_sub v h2)
      have hstep0 : ∀ u v : Fin 14, cur.testBit u.val = true → mask.testBit v.val = true →
          koGraph.Adj u v → vis.testBit v.val = true ∨ cur.testBit v.val = true ∨
            (rest.headD 0).testBit v.val = true := by
        intro u v hu hvm' huv
        have hinfo := (hverts u (List.mem_finRange u)).resolve_left (by simp [hu])
        have hbit := congrArg (fun x => x.testBit v.val) hinfo.2
        have hadj : (koAdj u).testBit v.val = true := (koGraph_adj_iff_testBit u v).mp huv
        simp only [Nat.testBit_and, Nat.testBit_or, hadj, hvm', Bool.and_self,
          Bool.true_and, Bool.or_eq_true] at hbit
        tauto
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v hmv hv0
        cases hcv : cur.testBit v.val
        · obtain ⟨i, hi, hit⟩ := ih_cov v hmv (by rw [Nat.testBit_or, hv0, hcv]; rfl)
          exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, by simpa [List.getD] using hit⟩
        · exact ⟨0, by simp, by simpa [List.getD] using hcv⟩
      · intro i hi v hv; cases i with
        | zero =>
          have hcv : cur.testBit v.val = true := by simpa [List.getD] using hv
          exact ⟨hcur_sub v hcv, hcur_disj v hcv, by simp [layerDepth, hcv]⟩
        | succ i =>
          have hv' : (rest.getD i 0).testBit v.val = true := by simpa [List.getD] using hv
          have ⟨h1, h2, h3⟩ := ih_dep i (by simpa using hi) v hv'
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at h2
          exact ⟨h1, h2.1, by simp [layerDepth, h2.2, h3]; omega⟩
      · intro u v hu hv huv
        have h' := hstep0 u v (by simpa [List.getD] using hu) hv huv
        cases rest <;> simpa [List.getD] using h'
      · intro i hi v hv; cases i with
        | zero =>
          refine ⟨fun _ hprev => ?_, fun h => by omega⟩
          have hcv : cur.testBit v.val = true := by simpa [List.getD] using hv
          have hinfo := (hverts v (List.mem_finRange v)).resolve_left (by simp [hcv])
          have hnz : (koAdj v &&& prev) ≠ 0 := hinfo.1.resolve_left hprev
          have hlt : koAdj v &&& prev < 16384 :=
            lt_of_le_of_lt Nat.and_le_left (koAdj_lt14 v)
          obtain ⟨u, hu⟩ := exists_bit_of_ne_zero hlt hnz
          rw [Nat.testBit_and, Bool.and_eq_true] at hu
          exact ⟨u, hu.2, ((koGraph_adj_iff_testBit v u).mpr hu.1).symm⟩
        | succ i =>
          refine ⟨fun h => by omega, fun _ => ?_⟩
          have hv' : (rest.getD i 0).testBit v.val = true := by simpa [List.getD] using hv
          have hpi := ih_pred i (by simpa using hi) v hv'
          cases i with
          | zero =>
            obtain ⟨u, hu, huv⟩ := hpi.1 rfl hcur_nz
            exact ⟨u, by simpa [List.getD] using hu, huv⟩
          | succ i =>
            obtain ⟨u, hu, huv⟩ := hpi.2 (by omega)
            exact ⟨u, by simpa [List.getD] using hu, huv⟩
      · intro i hi u v hu hmv huv; cases i with
        | zero =>
          rcases hstep0 u v (by simpa [List.getD] using hu) hmv huv with h1 | h2 | h3
          · exact Or.inl h1
          · right; simp [layerDepth, h2]
          · right; cases hcv : cur.testBit v.val
            · simp only [layerDepth, hcv, Bool.false_eq_true, ↓reduceIte]
              cases rest with
              | nil => simp at h3
              | cons l1 _ => simp at h3; simp [layerDepth, h3]
            · simp [layerDepth, hcv]
        | succ i =>
          have hu' : (rest.getD i 0).testBit u.val = true := by simpa [List.getD] using hu
          rcases ih_lip i (by simpa using hi) u v hu' hmv huv with h1 | h2
          · rw [Nat.testBit_or, Bool.or_eq_true] at h1
            rcases h1 with hv' | hc'
            · exact Or.inl hv'
            · right; simp [layerDepth, hc']
          · right; cases hcv : cur.testBit v.val
            · simp [layerDepth, hcv]; omega
            · simp [layerDepth, hcv]

/-- Soundness of `checkBfsCert`: certifies connectedness AND exact BFS layers of `koGraph[mask]`. -/
theorem checkBfsCert_sound {mask : ℕ} {r : Fin 14} {ls : List ℕ}
    (h : checkBfsCert mask r ls = true) :
    (koGraph.induce (maskToSet mask : Set (Fin 14))).Connected ∧
    (∀ i : ℕ, windowSet (maskToSet mask) (bfsLayerOn koGraph (maskToSet mask) r) 1 i =
      maskToSet (ls.getD i 0)) := by
  cases ls with
  | nil => simp [checkBfsCert] at h
  | cons l0 rest =>
    simp only [checkBfsCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hm, hr⟩, rfl, haux⟩ := h
    have ⟨hcov, hdep, _, hpred, hlip⟩ := checkBfsAux_sound hm ((1 <<< r.val) :: rest) 0 0 haux
      (fun _ h0 => by simp at h0) (fun _ h0 => by simp at h0)
    have hcert := bfsLayerOn_eq_of_cert (G := koGraph) (S := maskToSet mask) (r := r)
      (mem_maskToSet_iff.mpr hr) (layerDepth ((1 <<< r.val) :: rest))
      (fun v _ => by
        simp only [layerDepth, testBit_one_shl]
        by_cases hvr : r.val = v.val
        · simp [hvr, Fin.ext hvr.symm]
        · have hne : v ≠ r := fun e => hvr (congrArg Fin.val e.symm)
          simp [hvr, hne])
      (fun u hu v hv huv => by
        obtain ⟨i, hi, hiu⟩ := hcov u (mem_maskToSet_iff.mp hu) (by simp)
        have hdu := (hdep i hi u hiu).2.2
        rcases hlip i hi u v hiu (mem_maskToSet_iff.mp hv) huv with h0 | hle
        · simp at h0
        · omega)
      (fun v hv hpos => by
        obtain ⟨i, hi, hiv⟩ := hcov v (mem_maskToSet_iff.mp hv) (by simp)
        have hdv := (hdep i hi v hiv).2.2
        have hipos : 0 < i := by omega
        obtain ⟨u, hiu, huv⟩ := (hpred i hi v hiv).2 hipos
        have hi1 : i - 1 < ((1 <<< r.val) :: rest).length := by omega
        have ⟨hum, _, hdu⟩ := hdep (i - 1) hi1 u hiu
        exact ⟨u, mem_maskToSet_iff.mpr hum, huv, by omega⟩)
    refine ⟨hcert.1, fun i => ?_⟩
    ext v; simp only [mem_windowSet_iff, mem_maskToSet_iff]
    constructor
    · rintro ⟨hvm, hlo, hhi⟩
      rw [hcert.2 v (mem_maskToSet_iff.mpr hvm)] at hlo hhi
      obtain ⟨j, hj, hjv⟩ := hcov v hvm (by simp)
      have hdv := (hdep j hj v hjv).2.2
      have hji : j = i := by omega
      rwa [← hji]
    · intro hvi
      by_cases hi : i < ((1 <<< r.val) :: rest).length
      · have ⟨hvm, _, hdv⟩ := hdep i hi v hvi
        refine ⟨hvm, ?_⟩
        rw [hcert.2 v (mem_maskToSet_iff.mpr hvm), hdv]; omega
      · have hge : ((1 <<< r.val) :: rest).length ≤ i := Nat.le_of_not_lt hi
        have hzero : ((1 <<< r.val) :: rest).getD i 0 = 0 := by
          simp [List.getD, List.getElem?_eq_none hge]
        rw [hzero, Nat.zero_testBit] at hvi; cases hvi

/-- Induced `P_3` predicate on a `Finset V`. -/
def HasInducedP3 {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ u v w : V, u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ ¬ G.Adj u w

/-- Fast `O(14)` bitmask test for an induced `P_3` inside `koGraph[mask]`. -/
def hasP3MaskB (mask : ℕ) : Bool :=
  (List.finRange 14).any fun v =>
    mask.testBit v.val &&
    let nv := koAdj v &&& mask
    (List.finRange 14).any fun u =>
      nv.testBit u.val && ((nv &&& (koAdj u ||| (1 <<< u.val))) != nv)

theorem hasP3MaskB_sound {mask : ℕ} (h : hasP3MaskB mask = true) :
    HasInducedP3 koGraph (maskToSet mask) := by
  simp only [hasP3MaskB, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨v, _, hvm, u, _, huv, hne⟩ := h
  have hlt_nv : koAdj v &&& mask < 16384 := lt_of_le_of_lt Nat.and_le_left (koAdj_lt14 v)
  have hdiff : ∃ w : Fin 14, (koAdj v &&& mask).testBit w.val = true ∧
      (koAdj u ||| (1 <<< u.val)).testBit w.val = false := by
    by_contra hall; push Not at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 14
    · cases hbk : (koAdj v &&& mask).testBit k
      · simp
      · have htrue : (koAdj u ||| (1 <<< u.val)).testBit k = true :=
          Bool.eq_true_of_not_eq_false (hall ⟨k, hk⟩ hbk)
        simp [htrue]
    · have h0 : (koAdj v &&& mask).testBit k = false := testBit_false_of_lt14 hlt_nv (by omega)
      rw [h0]; rfl
  obtain ⟨w, hvw, huw⟩ := hdiff
  rw [Nat.testBit_and, Bool.and_eq_true] at huv hvw
  rw [Nat.testBit_or, Bool.or_eq_false_iff, testBit_one_shl] at huw
  have hne_uw : u ≠ w := fun e => by subst e; simp at huw
  refine ⟨u, v, w, mem_maskToSet_iff.mpr huv.2, mem_maskToSet_iff.mpr hvm,
    mem_maskToSet_iff.mpr hvw.2, ((koGraph_adj_iff_testBit v u).mpr huv.1).symm,
    (koGraph_adj_iff_testBit v w).mpr hvw.1, hne_uw, fun ha => ?_⟩
  exact Bool.false_ne_true (huw.1.symm.trans ((koGraph_adj_iff_testBit u w).mp ha))

/-- An induced `P_3` rules out both `bfs*_1 ≤ 0` and `bfs_1 ≤ 1`. -/
theorem not_paramLe_of_hasInducedP3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (h : HasInducedP3 G S) :
    ¬ ParamLe G 1 true true S 0 ∧ ¬ ParamLe G 1 false true S 1 := by
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, hne, hnuw⟩ := h
  constructor
  · intro h0
    have hcl := (paramLe_star_zero_iff.mp h0)
      ((G.induce (S : Set V)).connectedComponentMk ⟨u, hu⟩)
    have hreach : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
      Reachable.trans (Adj.reachable (show (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))
        (Adj.reachable (show (G.induce (S : Set V)).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw))
    have hcu : u ∈ compFinset G S ((G.induce (S : Set V)).connectedComponentMk ⟨u, hu⟩) :=
      mem_compFinset_iff.mpr ⟨hu, rfl⟩
    have hcw : w ∈ compFinset G S ((G.induce (S : Set V)).connectedComponentMk ⟨u, hu⟩) :=
      mem_compFinset_iff.mpr ⟨hw, ConnectedComponent.eq.mpr hreach.symm⟩
    exact hnuw (hcl u hcu w hcw hne)
  · intro h1
    exact (paramLe_unstarred_one_iff (by omega)).mp h1 u hu v hv huv

/-- Unified Level-1 checker: `C` contains an induced `P_3`, and for every `r ∈ C`, `(C, r)` has
    a verified connected BFS partition, `C \ {r}` has a `P_3`, and some BFS layer has a `P_3`. -/
def isLevel1B (C : ℕ) : Bool :=
  hasP3MaskB C &&
  (List.finRange 14).all fun r =>
    !C.testBit r.val ||
    (let ls := koBfsLayers C r
     checkBfsCert C r ls &&
     hasP3MaskB (C ^^^ (1 <<< r.val)) &&
     ls.any hasP3MaskB)

theorem not_paramLe_of_isLevel1B {C : ℕ} (h : isLevel1B C = true) :
    ¬ ParamLe koGraph 1 true true (maskToSet C) 1 ∧
    ¬ ParamLe koGraph 1 false true (maskToSet C) 2 := by
  simp only [isLevel1B, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨hp3, hall⟩ := h
  have hP3C := hasP3MaskB_sound hp3
  obtain ⟨u₀, _, w₀, hu₀, _, hw₀, _, _, hne₀, hnuw₀⟩ := hP3C
  have hncl : ¬ IsCliqueOn koGraph (maskToSet C) := fun hcl => hnuw₀ (hcl u₀ hu₀ w₀ hw₀ hne₀)
  have hu₀_info := (hall u₀ (List.mem_finRange u₀)).resolve_left
    (by simp [mem_maskToSet_iff.mp hu₀])
  have hconn := (checkBfsCert_sound hu₀_info.1.1).1
  have hstep : ∀ (st : Bool) (k : ℕ),
      (∀ T : Finset (Fin 14), HasInducedP3 koGraph T → ¬ ParamLe koGraph 1 st true T k) →
      ¬ ParamLe koGraph 1 st true (maskToSet C) (k + 1) := by
    intro st k hbase hle
    rw [paramLe_iff_paramVal_le, paramVal_conn_not_clique_le_succ_iff hconn hncl k] at hle
    rcases hle with ⟨r, hr, hdel⟩ | ⟨layer, _, _, hbfs, hlay⟩
    · have hrb := mem_maskToSet_iff.mp hr
      have hri := (hall r (List.mem_finRange r)).resolve_left (by simp [hrb])
      have hp := hasP3MaskB_sound hri.1.2
      rw [maskToSet_xor_single hrb] at hp
      exact hbase _ hp (paramLe_iff_paramVal_le.mpr hdel)
    · obtain ⟨r, hr, hreq⟩ := hbfs rfl
      have hrb := mem_maskToSet_iff.mp hr
      have hri := (hall r (List.mem_finRange r)).resolve_left (by simp [hrb])
      have hls_eq := (checkBfsCert_sound hri.1.1).2
      rw [List.any_eq_true] at hri
      obtain ⟨L, hLmem, hLp3⟩ := hri.2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hLmem
      have hwi : windowSet (maskToSet C) layer 1 i =
          maskToSet ((koBfsLayers C r).getD i 0) := by
        rw [← hls_eq i]; ext x; simp only [mem_windowSet_iff]
        constructor
        · rintro ⟨hx, h1, h2⟩; rw [hreq x hx] at h1 h2; exact ⟨hx, h1, h2⟩
        · rintro ⟨hx, h1, h2⟩; rw [← hreq x hx] at h1 h2; exact ⟨hx, h1, h2⟩
      have hget : (koBfsLayers C r).getD i 0 = (koBfsLayers C r)[i] := by
        simp [List.getD, List.getElem?_eq_getElem hi]
      rw [hget] at hwi
      exact hbase _ (hasP3MaskB_sound hLp3) (hwi ▸ paramLe_iff_paramVal_le.mpr (hlay i))
  exact ⟨hstep true 0 (fun _ hp => (not_paramLe_of_hasInducedP3 hp).1),
    hstep false 1 (fun _ hp => (not_paramLe_of_hasInducedP3 hp).2)⟩

/-- Exact Level-2 `Bool` certificate for `koGraph` (`ALL = 16383`): for all `r : Fin 14`,
    both `ko - r` and BFS layer `if r < 6 then 1 else 2` satisfy `isLevel1B`. -/
def koLevel2CertB : Bool :=
  (List.finRange 14).all fun r =>
    let ls := koBfsLayers 16383 r
    let j := if r.val < 6 then 1 else 2
    checkBfsCert 16383 r ls &&
    isLevel1B (16383 ^^^ (1 <<< r.val)) &&
    isLevel1B (ls.getD j 0)

private theorem maskToSet_all : maskToSet 16383 = Finset.univ := by
  ext v; simp only [mem_maskToSet_iff, Finset.mem_univ, iff_true]
  fin_cases v <;> decide

/-- Upper bound `bfs*_1(koGraph) ≤ 3 ∧ bfs_1(koGraph) ≤ 4` via 2-level explicit BFS (`r = 0`, then `r = 2`). -/
theorem ko_bfs_upper : bfsStarLe koGraph 1 3 ∧ bfsLe koGraph 1 4 := by
  have hb0 : checkBfsCert 16383 0 [1, 1020, 15362] = true := by decide
  have hb1 : checkBfsCert 1020 2 [4, 240, 776] = true := by decide
  obtain ⟨hconn0, hlay0⟩ := checkBfsCert_sound hb0
  obtain ⟨hconn1, hlay1⟩ := checkBfsCert_sound hb1
  have hbip_mask : ∀ (m : ℕ) (col : Fin 14 → Fin 2),
      ((List.finRange 14).all fun u => !m.testBit u.val ||
        (List.finRange 14).all fun v => !m.testBit v.val ||
          !(koAdj u).testBit v.val || (col u != col v)) = true →
      ParamLe koGraph 1 true true (maskToSet m) 1 ∧
      ParamLe koGraph 1 false true (maskToSet m) 2 := by
    intro m col hck
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hck
    have hbip : IsBipartite (koGraph.induce (maskToSet m : Set (Fin 14))) := by
      refine ⟨SimpleGraph.Coloring.mk (fun x => col x.1) fun {x y} hxy => ?_⟩
      have hx := mem_maskToSet_iff.mp x.2
      have hy := mem_maskToSet_iff.mp y.2
      have ha := (koGraph_adj_iff_testBit x.1 y.1).mp hxy
      have h1 := (hck x.1 (List.mem_finRange x.1)).resolve_left (by simp [hx])
      rcases h1 y.1 (List.mem_finRange y.1) with hny | hcol
      · rcases hny with hny' | hna
        · exact absurd hy (by simp [hny'])
        · exact absurd ha (by simp [hna])
      · exact hcol
    have ⟨hs, hu⟩ := bfs_bipartite hbip
    exact ⟨(paramLe_induce_univ_iff _ 1).mp hs, (paramLe_induce_univ_iff _ 2).mp hu⟩
  have h1020 : ParamLe koGraph 1 true true (maskToSet 1020) 2 ∧
      ParamLe koGraph 1 false true (maskToSet 1020) 3 := by
    have hncl1 : ¬ IsCliqueOn koGraph (maskToSet 1020) := fun h => by
      have ha := h 2 (by decide) 3 (by decide) (by decide)
      exact absurd ((koGraph_adj_iff_testBit 2 3).mp ha) (by decide)
    have hprop1 : ∀ i, (windowSet (maskToSet 1020) (bfsLayerOn koGraph (maskToSet 1020) 2) 1 i).card <
        (maskToSet 1020).card := by
      intro i; rw [hlay1 i]
      match i with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | i + 3 =>
        have : ([4, 240, 776] : List ℕ).getD (i + 3) 0 = 0 := rfl
        rw [this]; decide
    have hw1 : ∀ i, ParamLe koGraph 1 true true
          (windowSet (maskToSet 1020) (bfsLayerOn koGraph (maskToSet 1020) 2) 1 i) 1 ∧
        ParamLe koGraph 1 false true
          (windowSet (maskToSet 1020) (bfsLayerOn koGraph (maskToSet 1020) 2) 1 i) 2 := by
      intro i; rw [hlay1 i]
      match i with
      | 0 =>
        have h1 : (maskToSet 4).card ≤ 1 := by decide
        have hne : (maskToSet 4).Nonempty := ⟨2, by decide⟩
        exact ⟨ParamLe.clique hne (isCliqueOn_of_card_le_one h1) (by simp),
          ParamLe.clique hne (isCliqueOn_of_card_le_one h1) (by simp; omega)⟩
      | 1 => exact hbip_mask 240 (fun x => if x.val < 6 then 0 else 1) (by decide)
      | 2 => exact hbip_mask 776 (fun x => if x = 3 then 1 else 0) (by decide)
      | i + 3 =>
        have : ([4, 240, 776] : List ℕ).getD (i + 3) 0 = 0 := rfl
        rw [this]
        have hemp : maskToSet 0 = ∅ := by ext x; simp [mem_maskToSet_iff]
        rw [hemp]; exact ⟨ParamLe.empty _, ParamLe.empty _⟩
    exact ⟨ParamLe.lay hconn1 hncl1 _ (isLayeringOn_bfsLayerOn _ _ _) hprop1
        (fun _ => ⟨2, by decide, fun _ _ => rfl⟩) (fun i => (hw1 i).1),
      ParamLe.lay hconn1 hncl1 _ (isLayeringOn_bfsLayerOn _ _ _) hprop1
        (fun _ => ⟨2, by decide, fun _ _ => rfl⟩) (fun i => (hw1 i).2)⟩
  have hncl0 : ¬ IsCliqueOn koGraph (maskToSet 16383) := fun h => by
    have ha := h 0 (by decide) 1 (by decide) (by decide)
    exact absurd ((koGraph_adj_iff_testBit 0 1).mp ha) (by decide)
  have hprop0 : ∀ i, (windowSet (maskToSet 16383) (bfsLayerOn koGraph (maskToSet 16383) 0) 1 i).card <
      (maskToSet 16383).card := by
    intro i; rw [hlay0 i]
    match i with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | i + 3 =>
      have : ([1, 1020, 15362] : List ℕ).getD (i + 3) 0 = 0 := rfl
      rw [this]; decide
  have hw0 : ∀ i, ParamLe koGraph 1 true true
        (windowSet (maskToSet 16383) (bfsLayerOn koGraph (maskToSet 16383) 0) 1 i) 2 ∧
      ParamLe koGraph 1 false true
        (windowSet (maskToSet 16383) (bfsLayerOn koGraph (maskToSet 16383) 0) 1 i) 3 := by
    intro i; rw [hlay0 i]
    match i with
    | 0 =>
      have h1 : (maskToSet 1).card ≤ 1 := by decide
      have hne : (maskToSet 1).Nonempty := ⟨0, by decide⟩
      exact ⟨ParamLe.clique hne (isCliqueOn_of_card_le_one h1) (by simp),
        ParamLe.clique hne (isCliqueOn_of_card_le_one h1) (by simp; omega)⟩
    | 1 => exact h1020
    | 2 =>
      have ⟨hs, hu⟩ := hbip_mask 15362 (fun x => if x = 1 then 1 else 0) (by decide)
      exact ⟨hs.mono_k (by omega), hu.mono_k (by omega)⟩
    | i + 3 =>
      have : ([1, 1020, 15362] : List ℕ).getD (i + 3) 0 = 0 := rfl
      rw [this]
      have hemp : maskToSet 0 = ∅ := by ext x; simp [mem_maskToSet_iff]
      rw [hemp]; exact ⟨ParamLe.empty _, ParamLe.empty _⟩
  rw [bfsStarLe, bfsLe, ← maskToSet_all]
  exact ⟨ParamLe.lay hconn0 hncl0 _ (isLayeringOn_bfsLayerOn _ _ _) hprop0
      (fun _ => ⟨0, by decide, fun _ _ => rfl⟩) (fun i => (hw0 i).1),
    ParamLe.lay hconn0 hncl0 _ (isLayeringOn_bfsLayerOn _ _ _) hprop0
      (fun _ => ⟨0, by decide, fun _ _ => rfl⟩) (fun i => (hw0 i).2)⟩

/-- Lower bound `¬ bfs*_1(koGraph) ≤ 2 ∧ ¬ bfs_1(koGraph) ≤ 3` via unified 2-ply certificate. -/
theorem ko_bfs_lower : ¬ bfsStarLe koGraph 1 2 ∧ ¬ bfsLe koGraph 1 3 := by
  have hcert : koLevel2CertB = true := by decide
  simp only [koLevel2CertB, List.all_eq_true, Bool.and_eq_true] at hcert
  have hconn : (koGraph.induce (maskToSet 16383 : Set (Fin 14))).Connected :=
    (checkBfsCert_sound (hcert 0 (List.mem_finRange 0)).1.1).1
  have hncl : ¬ IsCliqueOn koGraph (maskToSet 16383) := fun h => by
    have ha := h 0 (by decide) 1 (by decide) (by decide)
    exact absurd ((koGraph_adj_iff_testBit 0 1).mp ha) (by decide)
  have hstep : ∀ (st : Bool) (k : ℕ),
      (∀ C, isLevel1B C = true → ¬ ParamLe koGraph 1 st true (maskToSet C) k) →
      ¬ ParamLe koGraph 1 st true (maskToSet 16383) (k + 1) := by
    intro st k hbase hle
    rw [paramLe_iff_paramVal_le, paramVal_conn_not_clique_le_succ_iff hconn hncl k] at hle
    rcases hle with ⟨r, hr, hdel⟩ | ⟨layer, _, _, hbfs, hlay⟩
    · have hrb := mem_maskToSet_iff.mp hr
      have hri := hcert r (List.mem_finRange r)
      have heq := maskToSet_xor_single hrb
      exact hbase _ hri.1.2 (heq.symm ▸ paramLe_iff_paramVal_le.mpr hdel)
    · obtain ⟨r, _, hreq⟩ := hbfs rfl
      have hri := hcert r (List.mem_finRange r)
      have hls := (checkBfsCert_sound hri.1.1).2
      let j := if r.val < 6 then 1 else 2
      have hwi : windowSet (maskToSet 16383) layer 1 j =
          maskToSet ((koBfsLayers 16383 r).getD j 0) := by
        rw [← hls j]; ext x; simp only [mem_windowSet_iff]
        constructor
        · rintro ⟨hx, h1, h2⟩; rw [hreq x hx] at h1 h2; exact ⟨hx, h1, h2⟩
        · rintro ⟨hx, h1, h2⟩; rw [← hreq x hx] at h1 h2; exact ⟨hx, h1, h2⟩
      exact hbase _ hri.2 (hwi ▸ paramLe_iff_paramVal_le.mpr (hlay j))
  rw [bfsStarLe, bfsLe, ← maskToSet_all]
  exact ⟨hstep true 1 (fun _ hl => (not_paramLe_of_isLevel1B hl).1),
    hstep false 2 (fun _ hl => (not_paramLe_of_isLevel1B hl).2)⟩

/-- Exact BFS layering values for `Kleetope(oct)`: `bfs*_1 = 3` and `bfs_1 = 4`. -/
theorem ko_bfs_exact : bfsStarEq koGraph 1 3 ∧ bfsEq koGraph 1 4 :=
  ⟨⟨ko_bfs_upper.1, Or.inr ko_bfs_lower.1⟩, ⟨ko_bfs_upper.2, Or.inr ko_bfs_lower.2⟩⟩

end KleetopeOctWitness

end IteratedLayerings
