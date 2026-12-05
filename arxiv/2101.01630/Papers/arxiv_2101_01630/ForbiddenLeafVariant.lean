module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Shank, Devon Vukovich, "Partisan
   Combinatorial Game of Edge and Vertex Removal on Graphs", arXiv:2101.01630,
   https://arxiv.org/abs/2101.01630. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01630.GraphIsoLemmas

/-!
# Forbidden Leaf Variant (Shank–Vukovich)

Formalizes the Forbidden Leaf Variant (`d:FL:FLRules`) of Shank and Vukovich (`arXiv:2101.01630`,
§3.2) on top of `Papers.arxiv_2101_01630.GraphIsoLemmas` (under standard Lean axioms):

1. Hereditary Right-bias (`p:FL:RightBias`) and exclusion of positive integer and positive dyadic
   rational path positions (`c:FL:NoPosInt`).
2. Right always wins on `pathGraph n` for `8 ≤ n`, `n ≠ 11` (`t:FL:Paths`).
3. Right always wins on `cycleGraph n` for `8 ≤ n`, `n ≠ 11` (`t:FL:Cycles`).
4. Left wins `completeGraph (Fin 4)` moving second and `completeGraph (Fin n)` for `5 ≤ n`
   regardless of who moves first (`t:FL:Completes`).
-/

public section

namespace Papers.arxiv_2101_01630

open SimpleGraph SetTheory

universe u

/-! ### 1. Hereditary Right-bias and dyadic upper bounds (`p:FL:RightBias`, `c:FL:NoPosInt`) -/

section RightBias

private inductive RightBiased : PGame.{u} → Prop
  | mk {x : PGame.{u}}
      (hLR : Nonempty x.LeftMoves → Nonempty x.RightMoves)
      (hL : ∀ i, RightBiased (x.moveLeft i))
      (hR : ∀ j, RightBiased (x.moveRight j)) : RightBiased x

private theorem RightBiased.nonempty_right {x : PGame.{u}} (hx : RightBiased x) :
    Nonempty x.LeftMoves → Nonempty x.RightMoves := by
  cases hx with | mk hLR _ _ => exact hLR

private theorem RightBiased.moveLeft {x : PGame.{u}} (hx : RightBiased x) (i : x.LeftMoves) :
    RightBiased (x.moveLeft i) := by
  cases hx with | mk _ hL _ => exact hL i

private theorem RightBiased.moveRight {x : PGame.{u}} (hx : RightBiased x) (j : x.RightMoves) :
    RightBiased (x.moveRight j) := by
  cases hx with | mk _ _ hR => exact hR j

private theorem rightBiased_mk_iff {xl xr : Type u} (xL : xl → PGame.{u})
    (xR : xr → PGame.{u}) :
    RightBiased (PGame.mk xl xr xL xR) ↔
      (Nonempty xl → Nonempty xr) ∧ (∀ i, RightBiased (xL i)) ∧
        (∀ j, RightBiased (xR j)) :=
  ⟨fun h ↦ ⟨h.nonempty_right, h.moveLeft, h.moveRight⟩, fun ⟨hLR, hL, hR⟩ ↦ .mk hLR hL hR⟩

private theorem measure_deleteVertex_lt {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Fintype.card {w : V // w ≠ v} + (deleteVertex G v).edgeFinset.card <
      Fintype.card V + G.edgeFinset.card := by
  have hV := Fintype.card_subtype_lt (p := fun w ↦ w ≠ v) (x := v) (fun h ↦ h rfl)
  have hE : (deleteVertex G v).edgeFinset.card ≤ G.edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    let emb : deleteVertex G v ↪g G :=
      ⟨Function.Embedding.subtype _, fun {_ _} ↦ (deleteVertex_adj G v _ _).symm⟩
    exact Fintype.card_le_of_injective emb.mapEdgeSet
      (SimpleGraph.Embedding.mapEdgeSet _).injective
  omega

private theorem measure_deleteEdge_lt {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Fintype.card V + (deleteEdge G e).edgeFinset.card <
      Fintype.card V + G.edgeFinset.card := by
  have hE : (deleteEdge G e).edgeFinset.card < G.edgeFinset.card := by
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [SimpleGraph.mem_edgeFinset, deleteEdge_def, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff] at hx
      exact SimpleGraph.mem_edgeFinset.mpr hx.1
    · have hm := hsub (SimpleGraph.mem_edgeFinset.mpr he)
      simp [SimpleGraph.mem_edgeFinset, deleteEdge_def, SimpleGraph.edgeSet_deleteEdges] at hm
  omega

private theorem forbiddenLeafPGame_rightBiased {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    RightBiased (forbiddenLeafPGame G) := by
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = n → RightBiased (forbiddenLeafPGame H) from
    h _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    intro W _ _ H _ hk
    subst hk
    rw [forbiddenLeafPGame_eq, rightBiased_mk_iff]
    refine ⟨fun ⟨⟨v, hv⟩⟩ ↦ ?_,
      fun v ↦ ih _ (measure_deleteVertex_lt H v.1) (deleteVertex H v.1) rfl,
      fun e ↦ ih _ (measure_deleteEdge_lt H
        ((classicRightLegal_iff H e.1).mp ((forbiddenLeafRightLegal_iff H e.1).mp e.2)).1)
        (deleteEdge H e.1) rfl⟩
    obtain ⟨e, he⟩ := exists_forbiddenLeafRightLegal_of_forbiddenLeafLeftLegal hv
    exact ⟨⟨e, he⟩⟩

private theorem not_le_zero_implies_nonempty_leftMoves {x : PGame.{u}} (hx : ¬ x ≤ 0) :
    Nonempty x.LeftMoves := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hx (PGame.le_of_forall_lf isEmptyElim isEmptyElim)

private theorem rightBiased_lt_powHalf :
    ∀ (j : ℕ) (x : PGame.{u}), RightBiased x → x ≤ PGame.powHalf j ∧ ¬ PGame.powHalf j ≤ x
  | 0 => fun x hx ↦ by
    refine PGame.Subsequent.induction x (C := fun y ↦ RightBiased y →
      y ≤ PGame.powHalf 0 ∧ ¬ PGame.powHalf 0 ≤ y) (fun y ih hy ↦ ?_) hx
    rw [PGame.powHalf_zero]
    refine ⟨PGame.le_of_forall_lf (fun i ↦ ?_) isEmptyElim, fun hle ↦ ?_⟩
    · exact PGame.lf_iff_not_ge.mpr (by
        rw [← PGame.powHalf_zero]
        exact (ih _ (PGame.Subsequent.moveLeft y i) (hy.moveLeft i)).2)
    · have hnot0 : ¬ y ≤ 0 := by
        have h := PGame.lf_iff_not_ge.mp
          (PGame.moveLeft_lf_of_le hle (default : (1 : PGame.{u}).LeftMoves))
        rwa [PGame.one_moveLeft] at h
      obtain ⟨r⟩ := hy.nonempty_right (not_le_zero_implies_nonempty_leftMoves hnot0)
      exact PGame.lf_iff_not_ge.mp (PGame.lf_moveRight_of_le hle r) (by
        rw [← PGame.powHalf_zero]
        exact (ih _ (PGame.Subsequent.moveRight y r) (hy.moveRight r)).1)
  | j + 1 => fun x hx ↦ by
    have ihj := rightBiased_lt_powHalf j
    refine PGame.Subsequent.induction x (C := fun y ↦ RightBiased y →
      y ≤ PGame.powHalf (j + 1) ∧ ¬ PGame.powHalf (j + 1) ≤ y) (fun y ih hy ↦ ?_) hx
    refine ⟨?_, fun hle ↦ ?_⟩
    · rw [PGame.powHalf_succ]
      refine PGame.le_of_forall_lf (fun i ↦ ?_) (fun _ ↦ ?_)
      · exact PGame.lf_iff_not_ge.mpr (by
          rw [← PGame.powHalf_succ]
          exact (ih _ (PGame.Subsequent.moveLeft y i) (hy.moveLeft i)).2)
      · exact PGame.lf_iff_not_ge.mpr (ihj y hy).2
    · rw [PGame.powHalf_succ] at hle
      have hnot0 : ¬ y ≤ 0 := PGame.lf_iff_not_ge.mp (PGame.moveLeft_lf_of_le hle
        (PUnit.unit :
          (PGame.mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ PGame.powHalf j)).LeftMoves))
      obtain ⟨r⟩ := hy.nonempty_right (not_le_zero_implies_nonempty_leftMoves hnot0)
      exact PGame.lf_iff_not_ge.mp (PGame.lf_moveRight_of_le hle r) (by
        rw [← PGame.powHalf_succ]
        exact (ih _ (PGame.Subsequent.moveRight y r) (hy.moveRight r)).1)

/-- In the Forbidden Leaf Variant, every graph position `forbiddenLeafGame G` is strictly below
every unit dyadic power `Game.powHalf j` (`p:FL:RightBias`). -/
theorem forbiddenLeafGame_lt_powHalf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    forbiddenLeafGame G < Game.powHalf j := by
  rw [forbiddenLeafGame_def, ← Game.mk_powHalf, Game.mk_lt_mk, lt_iff_le_not_ge]
  exact rightBiased_lt_powHalf j _ (forbiddenLeafPGame_rightBiased G)

/-- No path position `forbiddenLeafGame (pathGraph n)` has a positive integer value
(`c:FL:NoPosInt`). -/
theorem forbiddenLeafGame_pathGraph_ne_pos_int (n : ℕ) {k : ℤ} (hk : 0 < k) :
    forbiddenLeafGame (pathGraph n) ≠ (k : Game) := by
  have hlt := forbiddenLeafGame_lt_powHalf (pathGraph n) 0
  rw [Game.powHalf_zero] at hlt
  have hle : (1 : Game) ≤ (k : Game) := by
    simpa only [Int.cast_one] using Game.intCast_le_intCast_iff.mpr (by omega : (1 : ℤ) ≤ k)
  exact (hlt.trans_le hle).ne

/-- No path position `forbiddenLeafGame (pathGraph n)` equals a positive integer multiple of a
unit dyadic power (`c:FL:NoPosInt`). -/
theorem forbiddenLeafGame_pathGraph_ne_pos_dyadic (n : ℕ) {q : ℤ} (hq : 0 < q) (j : ℕ) :
    forbiddenLeafGame (pathGraph n) ≠ q • Game.powHalf j := by
  have hlt := forbiddenLeafGame_lt_powHalf (pathGraph n) j
  lift q to ℕ using hq.le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hle : Game.powHalf j ≤ ((m + 1 : ℕ) : ℤ) • (Game.powHalf j : Game) := by
    rw [natCast_zsmul, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg (Game.zero_lt_powHalf j).le m)
  exact (hlt.trans_le hle).ne

/-- Adding `-1` (`forbiddenLeafGame (pathGraph 4)`) to any Forbidden Leaf game yields a strictly
negative position (`< 0`). -/
theorem forbiddenLeafGame_neg_one_add_lt_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (-1 : Game) + forbiddenLeafGame G < 0 := by
  have hlt := forbiddenLeafGame_lt_powHalf G 0
  rw [Game.powHalf_zero] at hlt
  simpa using add_lt_add_left hlt (-1 : Game)

end RightBias

/-! ### 2. Path graphs (`t:FL:Paths`) -/

section Paths

private theorem two_le_degree_of_adj_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a : V} (b x : V) (hab : G.Adj a b) (hax : G.Adj a x) (hxb : x ≠ b) :
    2 ≤ G.degree a := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hxb.symm]
  refine Finset.card_le_card fun z hz ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, hab, hax]

private def deleteEdgeSumInlIso {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (ed : Sym2 V₁) :
    deleteEdge (G₁ ⊕g G₂) (ed.map Sum.inl) ≃g (deleteEdge G₁ ed) ⊕g G₂ where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    induction ed with | h a b => rintro (u | u) (v | v) <;> simp [Sym2.map_mk]

private theorem forbiddenLeaf_path_rightWinsFirst {m : ℕ} (hm : 4 ≤ m) :
    ¬ 0 ≤ forbiddenLeafGame (pathGraph m) := by
  rcases eq_or_ne m 4 with rfl | hm4
  · rw [forbiddenLeafGame_pathGraph_four]
    simpa only [Int.cast_zero, Int.cast_neg, Int.cast_one] using
      mt Game.intCast_le_intCast_iff.mp (by decide : ¬ (0 : ℤ) ≤ -1)
  · rcases eq_or_ne m 5 with rfl | hm5
    · rw [forbiddenLeafGame_pathGraph_five]
      exact Game.not_zero_le_star
    · have hm6 : 6 ≤ m := by omega
      have ha : 3 + 1 < m := by omega
      rw [zero_le_forbiddenLeafGame_iff]
      push Not
      refine ⟨s(⟨3, by omega⟩, ⟨4, ha⟩), (forbiddenLeafRightLegal_iff _ _).mpr
        ((classicRightLegal_pathGraph_mk_iff _ _).mpr (.inl (by dsimp; omega))), ?_⟩
      have hval : forbiddenLeafGame (deleteEdge (pathGraph m) s(⟨3, by omega⟩, ⟨4, ha⟩)) =
          (-1 : Game) + forbiddenLeafGame (pathGraph (m - 3 - 1)) := by
        rw [forbiddenLeafGame_congr (deleteEdgePathAtIso (n := m) (a := 3) ha),
          forbiddenLeafGame_sum, forbiddenLeafGame_pathGraph_four]
      rw [hval]
      exact (forbiddenLeafGame_neg_one_add_lt_zero (pathGraph (m - 3 - 1))).le

private theorem not_zero_le_forbiddenLeafGame_path_sum_left {a b : ℕ} (ha : 6 ≤ a) :
    ¬ 0 ≤ forbiddenLeafGame (pathGraph a) + forbiddenLeafGame (pathGraph b) := by
  rw [← forbiddenLeafGame_sum (pathGraph a) (pathGraph b), zero_le_forbiddenLeafGame_iff]
  push Not
  have ha' : 3 + 1 < a := by omega
  let u : Fin a := ⟨3, by omega⟩
  let v : Fin a := ⟨4, ha'⟩
  have he : ForbiddenLeafRightLegal (pathGraph a ⊕g pathGraph b) s(.inl u, .inl v) := by
    rw [forbiddenLeafRightLegal_iff, classicRightLegal_mk_iff]
    refine ⟨by simp [u, v, pathGraph_adj], ?_, ?_⟩
    · exact two_le_degree_of_adj_ne (pathGraph a ⊕g pathGraph b) (.inl ⟨2, by omega⟩) (.inl v)
        (by simp [u, pathGraph_adj]) (by simp [u, v, pathGraph_adj])
        (by simp [v, Fin.ext_iff])
    · exact two_le_degree_of_adj_ne (pathGraph a ⊕g pathGraph b) (.inl u) (.inl ⟨5, by omega⟩)
        (by simp [u, v, pathGraph_adj]) (by simp [v, pathGraph_adj])
        (by simp [u, Fin.ext_iff])
  refine ⟨s(.inl u, .inl v), he, ?_⟩
  have hsum : forbiddenLeafGame (deleteEdge (pathGraph a ⊕g pathGraph b) s(.inl u, .inl v)) =
      (-1 : Game) + forbiddenLeafGame (pathGraph (a - 3 - 1) ⊕g pathGraph b) := by
    have hed : (s(u, v) : Sym2 (Fin a)).map (Sum.inl : Fin a → Fin a ⊕ Fin b) =
        s(.inl u, .inl v) := by simp [Sym2.map_mk]
    have φ := (deleteEdgeSumInlIso (pathGraph a) (pathGraph b) s(u, v)).trans
      (SimpleGraph.Iso.sumCongr (deleteEdgePathAtIso (n := a) (a := 3) ha')
        SimpleGraph.Iso.refl)
    rw [hed] at φ
    rw [forbiddenLeafGame_congr φ, forbiddenLeafGame_sum, forbiddenLeafGame_sum,
      forbiddenLeafGame_pathGraph_four, add_assoc, forbiddenLeafGame_sum]
  rw [hsum]
  exact (forbiddenLeafGame_neg_one_add_lt_zero (pathGraph (a - 3 - 1) ⊕g pathGraph b)).le

private theorem not_zero_le_forbiddenLeafGame_path_sum_of_cases {a b : ℕ}
    (ha : a ≤ 4 ∨ 6 ≤ a) (hab : 2 ≤ a) (hsum : 7 ≤ a + b) :
    ¬ 0 ≤ forbiddenLeafGame (pathGraph a) + forbiddenLeafGame (pathGraph b) := by
  rcases ha with ha4 | ha6
  · have : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases this with rfl | rfl | rfl
    · rw [forbiddenLeafGame_pathGraph_le_three (by decide), zero_add]
      exact forbiddenLeaf_path_rightWinsFirst (by omega)
    · rw [forbiddenLeafGame_pathGraph_le_three (by decide), zero_add]
      exact forbiddenLeaf_path_rightWinsFirst (by omega)
    · rw [forbiddenLeafGame_pathGraph_four]
      exact (forbiddenLeafGame_neg_one_add_lt_zero (pathGraph b)).not_ge
  · exact not_zero_le_forbiddenLeafGame_path_sum_left ha6

/-- Right always wins the Forbidden Leaf Variant on `pathGraph n` for `8 ≤ n` and `n ≠ 11`
(`t:FL:Paths`). -/
theorem forbiddenLeaf_pathGraph_rightAlwaysWins {n : ℕ} (hn : 8 ≤ n) (hne : n ≠ 11) :
    RightAlwaysWins (forbiddenLeafGame (pathGraph n)) := by
  rw [rightAlwaysWins_iff]
  refine ⟨forbiddenLeaf_path_rightWinsFirst (by omega), ?_⟩
  rw [forbiddenLeafGame_le_zero_iff]
  intro v hv
  obtain ⟨a, b, ha, hb, hab, hval⟩ := forbiddenLeafLeftLegal_pathGraph_deleteVertex hv
  rw [hval]
  by_cases ha5 : a = 5
  · subst ha5
    have hb' : b ≤ 4 ∨ 6 ≤ b := by
      by_cases hb4 : b ≤ 4 <;> [exact .inl hb4; exact .inr (by omega)]
    rw [add_comm]
    exact not_zero_le_forbiddenLeafGame_path_sum_of_cases hb' hb (by omega)
  · have ha' : a ≤ 4 ∨ 6 ≤ a := by
      by_cases ha4 : a ≤ 4 <;> [exact .inl ha4; exact .inr (by omega)]
    exact not_zero_le_forbiddenLeafGame_path_sum_of_cases ha' ha (by omega)

end Paths

/-! ### 3. Cycle graphs (`t:FL:Cycles`) -/

section Cycles

/-- Right always wins the Forbidden Leaf Variant on `cycleGraph n` for `8 ≤ n` and `n ≠ 11`
(`t:FL:Cycles`). -/
theorem forbiddenLeaf_cycleGraph_rightAlwaysWins {n : ℕ} (hn : 8 ≤ n) (hne : n ≠ 11) :
    RightAlwaysWins (forbiddenLeafGame (cycleGraph n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
  rw [rightAlwaysWins_iff]
  refine ⟨?_, ?_⟩
  · rw [zero_le_forbiddenLeafGame_iff]
    push Not
    have hadj : (cycleGraph (m + 3)).Adj 0 1 := by simp [cycleGraph_adj]
    refine ⟨s(0, 1), (forbiddenLeafRightLegal_iff _ _).mpr
      ((classicRightLegal_cycleGraph_iff 0 1).mpr hadj), ?_⟩
    rw [forbiddenLeafGame_congr (deleteEdgeCycleIso m hadj)]
    exact ((rightAlwaysWins_iff _).mp (forbiddenLeaf_pathGraph_rightAlwaysWins hn hne)).2
  · rw [forbiddenLeafGame_le_zero_iff]
    intro v _
    rw [forbiddenLeafGame_congr (deleteVertexCycleIso (m + 2) v)]
    exact forbiddenLeaf_path_rightWinsFirst (by omega : 4 ≤ m + 2)

end Cycles

/-! ### 4. Complete graphs (`t:FL:Completes`) -/

section Completes

private theorem exists_third_fin4 (a b : Fin 4) : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
  revert a b; decide

/-- Right loses moving first on `completeGraph (Fin 4)` in the Forbidden Leaf Variant
(`0 ≤ forbiddenLeafGame (completeGraph (Fin 4))`) (`t:FL:Completes`). -/
theorem forbiddenLeaf_completeGraph_four_nonneg :
    0 ≤ forbiddenLeafGame (completeGraph (Fin 4)) := by
  rw [zero_le_forbiddenLeafGame_iff]
  intro e he
  induction e with | h a b =>
  have hab : a ≠ b :=
    (classicRightLegal_completeGraph_iff (n := 1) a b).mp
      ((forbiddenLeafRightLegal_iff _ _).mp he)
  obtain ⟨c, hca, hcb⟩ := exists_third_fin4 a b
  rw [forbiddenLeafGame_le_zero_iff]
  push Not
  refine ⟨c, forbiddenLeafLeftLegal_deleteEdge_completeGraph (n := 0) s(a, b) c, ?_⟩
  rw [forbiddenLeafGame_congr (deleteVertex_deleteEdge_complete4_iso hab hca hcb),
    forbiddenLeafGame_pathGraph_le_three (by decide)]

private theorem forbiddenLeaf_completeGraph_ge_four_nonneg :
    ∀ k : ℕ, 0 ≤ forbiddenLeafGame (completeGraph (Fin (k + 4)))
  | 0 => forbiddenLeaf_completeGraph_four_nonneg
  | k + 1 => by
    have ih := forbiddenLeaf_completeGraph_ge_four_nonneg k
    rw [zero_le_forbiddenLeafGame_iff]
    intro e he
    induction e with | h a b =>
    have hab : a ≠ b :=
      (classicRightLegal_completeGraph_iff (n := k + 2) a b).mp
        ((forbiddenLeafRightLegal_iff _ _).mp he)
    rw [forbiddenLeafGame_le_zero_iff]
    push Not
    refine ⟨a, forbiddenLeafLeftLegal_deleteEdge_completeGraph (n := k + 1) s(a, b) a, ?_⟩
    rw [forbiddenLeafGame_congr (deleteVertex_deleteEdge_completeIso (n := k + 4) hab)]
    exact ih

/-- Left always wins the Forbidden Leaf Variant on `completeGraph (Fin n)` for `5 ≤ n`
(`t:FL:Completes`). -/
theorem forbiddenLeaf_completeGraph_leftAlwaysWins {n : ℕ} (hn : 5 ≤ n) :
    LeftAlwaysWins (forbiddenLeafGame (completeGraph (Fin n))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [leftAlwaysWins_iff]
  refine ⟨?_, forbiddenLeaf_completeGraph_ge_four_nonneg (k + 1)⟩
  rw [forbiddenLeafGame_le_zero_iff]
  push Not
  refine ⟨0, forbiddenLeafLeftLegal_completeGraph (n := k + 2) 0, ?_⟩
  rw [forbiddenLeafGame_congr (deleteVertexCompleteIso (k + 4) 0)]
  exact forbiddenLeaf_completeGraph_ge_four_nonneg k

end Completes

end Papers.arxiv_2101_01630
