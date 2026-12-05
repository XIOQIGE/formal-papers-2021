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

import Mathlib.Tactic.FinCases

/-!
# Classic Variant of the Graph Edge-and-Vertex Deletion Game (Shank–Vukovich)

Formalizes Section 3.1 (the Mixed Deletion Game / Classic Variant) of Shank and Vukovich
(`arXiv:2101.01630`) on top of `Papers.arxiv_2101_01630.GraphIsoLemmas` (under standard Lean
axioms):

1. Hereditary Left-bias (`p:Cl:LeftBias` -> `c:Cl:NoNegInt`): `classicGame_neg_powHalf_lt`,
   `classicGame_pathGraph_ne_neg_int`, `classicGame_pathGraph_ne_neg_dyadic`, and
   `classicGame_pathGraph_add_one_pos`.
2. Path graphs (`t:Paths`): `classicGame_pathGraph_five_eq_ofLists` and
   `classic_pathGraph_leftAlwaysWins` (`5 ≤ n`).
3. Cycle graphs (`t:Cl:Cycles`): `classic_cycleGraph_leftAlwaysWins` (`3 ≤ n`, `n ≠ 5`).
4. Wheel graphs (`t:Cl:Wheels`): `classicGame_fan3_nonneg` and `classic_wheelGraph_leftAlwaysWins`
   (`3 ≤ n`, `n ≠ 5`).
5. Complete graphs (`t:Cl:Completes`): `classic_completeGraph_leftAlwaysWins` (`3 ≤ n`).
-/

public section

namespace Papers.arxiv_2101_01630

open SimpleGraph SetTheory

universe u

/-! ### 1. Hereditary Left-bias and absence of negative dyadic paths -/

section LeftBias

private inductive LeftBiased : PGame.{u} → Prop
  | mk {x : PGame.{u}}
      (hLR : Nonempty x.RightMoves → Nonempty x.LeftMoves)
      (hL : ∀ i, LeftBiased (x.moveLeft i))
      (hR : ∀ j, LeftBiased (x.moveRight j)) : LeftBiased x

private theorem measure_dv_lt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Fintype.card {w : V // w ≠ v} + (deleteVertex G v).edgeFinset.card <
      Fintype.card V + G.edgeFinset.card := by
  have hV := Fintype.card_subtype_lt (p := fun w ↦ w ≠ v) (x := v) (fun h ↦ h rfl)
  have hE : (deleteVertex G v).edgeFinset.card ≤ G.edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    refine Fintype.card_le_of_injective
      (fun ⟨e, he⟩ ↦ ⟨e.map Subtype.val, ?_⟩) fun a b h ↦ ?_
    · induction e with | h x y => simpa [Sym2.map_mk] using he
    · rcases a with ⟨ea, _⟩; rcases b with ⟨eb, _⟩
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h))
  omega

private theorem measure_de_lt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Fintype.card V + (deleteEdge G e).edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
  have hE : (deleteEdge G e).edgeFinset.card < G.edgeFinset.card := by
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [SimpleGraph.mem_edgeFinset, deleteEdge_def, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff] at hx
      exact SimpleGraph.mem_edgeFinset.mpr hx.1
    · have hm := hsub (SimpleGraph.mem_edgeFinset.mpr he)
      simp [SimpleGraph.mem_edgeFinset, deleteEdge_def, SimpleGraph.edgeSet_deleteEdges] at hm
  omega

private theorem classicPGame_leftBiased_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V + G.edgeFinset.card = n → LeftBiased (classicPGame G) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ _ G _ hk
    subst hk
    rw [classicPGame_eq G]
    refine LeftBiased.mk (fun ⟨e⟩ ↦ ?_) (fun v ↦ ?_) (fun e ↦ ?_)
    · obtain ⟨v, hv⟩ := exists_classicLeftLegal_of_classicRightLegal e.2
      exact ⟨⟨v, hv⟩⟩
    · exact ih _ (measure_dv_lt G v.1) (deleteVertex G v.1) rfl
    · exact ih _ (measure_de_lt G ((classicRightLegal_iff G e.1).mp e.2).1)
        (deleteEdge G e.1) rfl

private theorem classicPGame_leftBiased {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : LeftBiased (classicPGame G) :=
  classicPGame_leftBiased_aux _ G rfl

private theorem leftBiased_zero_le_and_not_le_zero :
    ∀ j : ℕ, ∀ {x : PGame.{u}}, LeftBiased x →
      (0 : PGame.{u}) ≤ x + PGame.powHalf j ∧ ¬ (x + PGame.powHalf j ≤ 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ihj =>
    intro x hx
    induction hx with
    | @mk x hLR hL hR ihL ihR =>
      refine ⟨?_, ?_⟩
      · rw [PGame.zero_le_iff, PGame.forall_rightMoves_add]
        refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
        · rw [PGame.add_moveRight_inl, PGame.lf_iff_not_ge]
          exact (ihR r).2
        · cases j with
          | zero =>
            rw [PGame.powHalf_zero] at r
            exact isEmptyElim r
          | succ m =>
            rw [PGame.add_moveRight_inr, PGame.lf_iff_not_ge]
            exact (ihj m (Nat.lt_succ_self m) (LeftBiased.mk hLR hL hR)).2
      · rw [PGame.le_zero_iff]
        simp only [PGame.lf_iff_not_ge]
        push Not
        classical
        by_cases hne : Nonempty x.LeftMoves
        · obtain ⟨i⟩ := hne
          refine ⟨PGame.toLeftMovesAdd.symm (.inl i), ?_⟩
          rw [PGame.add_moveLeft_inl]
          exact (ihL i).1
        · have hR_empty : IsEmpty x.RightMoves := not_nonempty_iff.mp fun h ↦ hne (hLR h)
          have hx0 : (0 : PGame.{u}) ≤ x := PGame.zero_le_iff.mpr isEmptyElim
          have ⟨l, hl⟩ : ∃ l : (PGame.powHalf j : PGame.{u}).LeftMoves,
              (PGame.powHalf j).moveLeft l = 0 := by
            cases j with
            | zero =>
              refine ⟨cast (congrArg PGame.LeftMoves PGame.powHalf_zero.symm)
                (default : (1 : PGame.{u}).LeftMoves), ?_⟩
              simp [PGame.powHalf_zero, PGame.one_moveLeft]
            | succ m => exact ⟨PUnit.unit, rfl⟩
          refine ⟨PGame.toLeftMovesAdd.symm (.inr l), ?_⟩
          rw [PGame.add_moveLeft_inr, hl]
          exact hx0.trans (PGame.add_zero_equiv x).symm.le

/-- Every Classic Variant graph game strictly exceeds `-2⁻ʲ` for all `j : ℕ`. -/
theorem classicGame_neg_powHalf_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) : -(Game.powHalf j) < classicGame G := by
  rw [neg_lt_iff_pos_add, classicGame_def, ← Game.mk_powHalf, ← Game.mk_add, ← Game.mk_zero,
    Game.mk_lt_mk, PGame.lt_iff_le_and_lf, PGame.lf_iff_not_ge]
  exact leftBiased_zero_le_and_not_le_zero j (classicPGame_leftBiased G)

/-- No path graph `pathGraph n` has a negative integer value in the Classic Variant. -/
theorem classicGame_pathGraph_ne_neg_int (n : ℕ) {k : ℤ} (hk : k < 0) :
    classicGame (pathGraph n) ≠ (k : Game) := by
  have hle : (k : Game) ≤ -(Game.powHalf 0) := by
    rw [Game.powHalf_zero, ← Int.cast_one, ← Int.cast_neg, Game.intCast_le_intCast_iff]
    omega
  exact ne_of_gt (lt_of_le_of_lt hle (classicGame_neg_powHalf_lt (pathGraph n) 0))

/-- No path graph `pathGraph n` equals a negative dyadic multiple `q • 2⁻ʲ` (`q < 0`). -/
theorem classicGame_pathGraph_ne_neg_dyadic (n : ℕ) {q : ℤ} (hq : q < 0) (j : ℕ) :
    classicGame (pathGraph n) ≠ q • Game.powHalf j := by
  have hq' : q = -(((-q).natAbs : ℕ) : ℤ) := by omega
  have h1 : (1 : ℕ) ≤ (-q).natAbs := by omega
  have hle : q • Game.powHalf j ≤ -(Game.powHalf j) := by
    rw [hq', neg_zsmul, natCast_zsmul, neg_le_neg_iff]
    simpa only [one_nsmul] using nsmul_le_nsmul_left (Game.zero_lt_powHalf j).le h1
  exact ne_of_gt (lt_of_le_of_lt hle (classicGame_neg_powHalf_lt (pathGraph n) j))

/-- Adding `1` to `classicGame (pathGraph n)` yields a strictly positive game. -/
theorem classicGame_pathGraph_add_one_pos (n : ℕ) :
    (0 : Game) < 1 + classicGame (pathGraph n) := by
  rw [add_comm, ← neg_lt_iff_pos_add, ← Game.powHalf_zero]
  exact classicGame_neg_powHalf_lt (pathGraph n) 0

end LeftBias

/-! ### 2. Path graphs -/

section PathGraphs

private theorem classicGame_pathGraph_le_two_zero_add {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) :
    classicGame (pathGraph a) + classicGame (pathGraph b) = 0 := by
  rw [classicGame_pathGraph_le_two ha, classicGame_pathGraph_le_two hb, zero_add]

/-- Explicit option presentation of `classicGame (pathGraph 5)`. -/
theorem classicGame_pathGraph_five_eq_ofLists :
    classicGame (pathGraph 5) =
      Game.ofLists [classicGame (pathGraph 4), 0] [classicGame (pathGraph 3)] := by
  refine classicGame_eq_ofLists (pathGraph 5) (fun _ hv ↦ ?_) (fun _ hg ↦ ?_)
    (fun _ he ↦ ?_) (fun _ hg ↦ ?_)
  · rcases classicLeftLegal_pathGraph_deleteVertex hv with ⟨_, h⟩ | ⟨a, b, _, _, _, h⟩
    · simp [h]
    · rw [h, classicGame_pathGraph_le_two_zero_add (by omega) (by omega)]
      simp
  · rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨0, (classicLeftLegal_pathGraph_iff 0).mpr ⟨by omega, .inl rfl⟩, ?_⟩
      exact classicGame_congr (deleteVertexPathZeroIso 4)
    · rw [List.mem_singleton.mp hg]
      refine ⟨2, (classicLeftLegal_pathGraph_iff 2).mpr ⟨by omega, .inr (.inr (by decide))⟩, ?_⟩
      exact ((classicGame_congr (deleteVertexPathMidIso 2 2)).trans (classicGame_sum _ _)).trans
        (classicGame_pathGraph_le_two_zero_add (by decide) (by decide))
  · obtain ⟨a, b, ha, hb, hab, h⟩ := classicRightLegal_pathGraph_deleteEdge he
    rcases (by omega : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h, classicGame_pathGraph_le_two (n := 2) (by decide), zero_add]
      simp
    · rw [h, classicGame_pathGraph_le_two (n := 2) (by decide), add_zero]
      simp
  · rw [List.mem_singleton.mp hg]
    refine ⟨s(1, 2), (classicRightLegal_pathGraph_mk_iff 1 2).mpr (.inl (by decide)), ?_⟩
    exact ((classicGame_congr (deleteEdgePathIso 1 2)).trans (classicGame_sum _ _)).trans
      (by rw [classicGame_pathGraph_le_two (n := 2) (by decide), zero_add])

private theorem not_ofLists_cons_add_le_zero {x : Game.{u}} {L R : List Game.{u}} {y : Game.{u}}
    (hxy : 0 ≤ x + y) : ¬ Game.ofLists (x :: L) R + y ≤ 0 := by
  induction y using Game.ind with | h py =>
  rw [Game.ofLists_def, ← Game.mk_add, ← Game.mk_zero, Game.mk_le_mk, PGame.le_zero_iff]
  intro hle
  have h1 := (PGame.forall_leftMoves_add.mp hle).1
  simp only [PGame.add_moveLeft_inl, PGame.lf_iff_not_ge, ← Game.mk_le_mk,
    Game.mk_zero, Game.mk_add] at h1
  have hL := h1 (ULift.up ⟨0, Nat.succ_pos _⟩)
  rw [PGame.moveLeft_mk, Fin.getElem_fin, List.getElem_cons_zero] at hL
  have hqx : Game.mk (Quotient.out x) = x := by
    rw [Game.mk_def]
    exact Quotient.out_eq x
  rw [hqx] at hL
  exact hL hxy

private theorem not_classicGame_pathGraph_le_zero {m : ℕ} (hm : 3 ≤ m) :
    ¬ classicGame (pathGraph m) ≤ 0 := by
  rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m) with rfl | rfl | rfl | hm6
  · rw [classicGame_pathGraph_three, ← Int.cast_one, ← Int.cast_zero,
      Game.intCast_le_intCast_iff]
    omega
  · rw [classicGame_pathGraph_four, not_ofLists_le_zero_iff]
    refine ⟨1, List.mem_singleton.mpr rfl, ?_⟩
    rw [← Int.cast_zero, ← Int.cast_one, Game.intCast_le_intCast_iff]
    omega
  · rw [classicGame_pathGraph_five_eq_ofLists, not_ofLists_le_zero_iff]
    exact ⟨0, by simp, le_rfl⟩
  · rw [classicGame_le_zero_iff]
    push Not
    refine ⟨⟨3, by omega⟩, (classicLeftLegal_pathGraph_iff _).mpr
      ⟨by omega, .inr (.inr (by dsimp; omega))⟩, ?_⟩
    rw [classicGame_congr (deleteVertexPathMidAtIso (n := m) (k := 3) (by omega)),
      classicGame_sum, classicGame_pathGraph_three]
    exact (classicGame_pathGraph_add_one_pos (m - 3 - 1)).le

/-- Left always wins `classicGame (pathGraph n)` for all `n ≥ 5`. -/
theorem classic_pathGraph_leftAlwaysWins {n : ℕ} (hn : 5 ≤ n) :
    LeftAlwaysWins (classicGame (pathGraph n)) := by
  suffices h : ∀ k : ℕ, 5 ≤ k → LeftAlwaysWins (classicGame (pathGraph k)) from h n hn
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [leftAlwaysWins_iff]
    refine ⟨not_classicGame_pathGraph_le_zero (by omega),
      (zero_le_classicGame_iff _).mpr fun e he ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, heq⟩ := classicRightLegal_pathGraph_deleteEdge he
    rw [heq]
    rcases Nat.lt_trichotomy a 4 with ha4 | rfl | ha4
    · rcases (by omega : a = 2 ∨ a = 3) with rfl | rfl
      · rw [classicGame_pathGraph_le_two (n := 2) (by decide), zero_add]
        exact not_classicGame_pathGraph_le_zero (by omega)
      · rw [classicGame_pathGraph_three]
        exact (classicGame_pathGraph_add_one_pos b).not_ge
    · rw [classicGame_pathGraph_four]
      exact not_ofLists_cons_add_le_zero (classicGame_pathGraph_add_one_pos b).le
    · rcases Nat.lt_trichotomy b 4 with hb4 | rfl | hb4
      · rcases (by omega : b = 2 ∨ b = 3) with rfl | rfl
        · rw [classicGame_pathGraph_le_two (n := 2) (by decide), add_zero]
          exact not_classicGame_pathGraph_le_zero (by omega)
        · rw [classicGame_pathGraph_three, add_comm]
          exact (classicGame_pathGraph_add_one_pos a).not_ge
      · rw [add_comm, classicGame_pathGraph_four]
        exact not_ofLists_cons_add_le_zero (classicGame_pathGraph_add_one_pos a).le
      · obtain ⟨ha1, ha2⟩ := (leftAlwaysWins_iff _).mp (ih a (by omega) (by omega))
        obtain ⟨hb1, hb2⟩ := (leftAlwaysWins_iff _).mp (ih b (by omega) (by omega))
        exact (add_pos (lt_of_le_not_ge ha2 ha1) (lt_of_le_not_ge hb2 hb1)).not_ge

end PathGraphs

/-! ### 3. Cycle graphs -/

section CycleGraphs

/-- Left always wins `classicGame (cycleGraph n)` for all `n ≥ 3` with `n ≠ 5`. -/
theorem classic_cycleGraph_leftAlwaysWins {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 5) :
    LeftAlwaysWins (classicGame (cycleGraph n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [leftAlwaysWins_iff]
  refine ⟨?_, (zero_le_classicGame_iff _).mpr fun e he ↦ ?_⟩
  · rw [classicGame_le_zero_iff]
    push Not
    refine ⟨0, classicLeftLegal_cycleGraph 0, ?_⟩
    rw [classicGame_congr (deleteVertexCycleIso (m + 2) 0)]
    rcases (by omega : m = 0 ∨ m = 1 ∨ 3 ≤ m) with rfl | rfl | hm3
    · rw [classicGame_pathGraph_le_two (n := 2) (by decide)]
    · rw [classicGame_pathGraph_three, ← Int.cast_zero, ← Int.cast_one,
        Game.intCast_le_intCast_iff]
      omega
    · exact ((leftAlwaysWins_iff _).mp
        (classic_pathGraph_leftAlwaysWins (n := m + 2) (by omega))).2
  · induction e with | h a b =>
    have hadj := (classicRightLegal_cycleGraph_iff a b).mp he
    rw [classicGame_congr (deleteEdgeCycleIso m hadj)]
    exact not_classicGame_pathGraph_le_zero (by omega)

end CycleGraphs

/-! ### 4. Fan `F_3` and wheel graphs -/

section WheelGraphs

private def deleteEdgeFan3MiddleIso :
    deleteEdge fan3 s(none, some 1) ≃g cycleGraph 4 where
  toFun
    | none => 0
    | some 0 => 1
    | some 1 => 2
    | some 2 => 3
  invFun
    | 0 => none
    | 1 => some 0
    | 2 => some 1
    | 3 => some 2
  left_inv x := by
    rcases x with _ | i
    · rfl
    · fin_cases i <;> rfl
  right_inv j := by fin_cases j <;> rfl
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j <;>
      first | decide | (fin_cases i <;> decide) | (fin_cases j <;> decide) |
        (fin_cases i <;> fin_cases j <;> decide)

private def deleteVertexDeleteEdgeFan3ZeroIso (e : Sym2 (Option (Fin 3)))
    (he : e = s(none, some 0) ∨ e = s(some 0, some 1)) :
    deleteVertex (deleteEdge fan3 e) (some 0) ≃g cycleGraph 3 :=
  SimpleGraph.Iso.symm
    { toFun
        | 0 => ⟨none, by simp⟩
        | 1 => ⟨some 1, by simp⟩
        | 2 => ⟨some 2, by simp⟩
      invFun x := match hx : x.1 with
        | none => 0
        | some 0 => absurd hx x.2
        | some 1 => 1
        | some 2 => 2
      left_inv j := by fin_cases j <;> rfl
      right_inv x := by
        rcases x with ⟨_ | i, h⟩
        · rfl
        · fin_cases i
          · exact absurd rfl h
          · rfl
          · rfl
      map_rel_iff' {a b} := by
        rcases he with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
          simp only [deleteVertex_adj] <;> decide }

private def deleteVertexDeleteEdgeFan3TwoIso (e : Sym2 (Option (Fin 3)))
    (he : e = s(none, some 2) ∨ e = s(some 1, some 2)) :
    deleteVertex (deleteEdge fan3 e) (some 2) ≃g cycleGraph 3 :=
  SimpleGraph.Iso.symm
    { toFun
        | 0 => ⟨none, by simp⟩
        | 1 => ⟨some 0, by simp⟩
        | 2 => ⟨some 1, by simp⟩
      invFun x := match hx : x.1 with
        | none => 0
        | some 0 => 1
        | some 1 => 2
        | some 2 => absurd hx x.2
      left_inv j := by fin_cases j <;> rfl
      right_inv x := by
        rcases x with ⟨_ | i, h⟩
        · rfl
        · fin_cases i
          · rfl
          · rfl
          · exact absurd rfl h
      map_rel_iff' {a b} := by
        rcases he with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
          simp only [deleteVertex_adj] <;> decide }

private theorem not_classicGame_deleteEdge_fan3_le_zero (x y : Option (Fin 3))
    (he : ClassicRightLegal fan3 s(x, y)) : ¬ classicGame (deleteEdge fan3 s(x, y)) ≤ 0 := by
  have hC4 : ¬ classicGame (cycleGraph 4) ≤ 0 :=
    ((leftAlwaysWins_iff _).mp (classic_cycleGraph_leftAlwaysWins (n := 4)
      (by decide) (by decide))).1
  have hC3 : 0 ≤ classicGame (cycleGraph 3) :=
    ((leftAlwaysWins_iff _).mp (classic_cycleGraph_leftAlwaysWins (n := 3)
      (by decide) (by decide))).2
  have h0 : ∀ e : Sym2 (Option (Fin 3)), e = s(none, some 0) ∨ e = s(some 0, some 1) →
      ¬ classicGame (deleteEdge fan3 e) ≤ 0 := fun e heq ↦ by
    rw [classicGame_le_zero_iff]
    push Not
    refine ⟨some 0, ?_, ?_⟩
    · rw [classicLeftLegal_iff]
      rcases heq with rfl | rfl
      · refine ⟨fun h ↦ h (some 1) (by decide), ?_⟩
        rintro (_ | k) hk
        · exact absurd hk (by decide)
        · fin_cases k <;> [exact absurd hk (by decide); decide; exact absurd hk (by decide)]
      · refine ⟨fun h ↦ h none (by decide), ?_⟩
        rintro (_ | k) hk
        · decide
        · fin_cases k <;> exact absurd hk (by decide)
    · rw [classicGame_congr (deleteVertexDeleteEdgeFan3ZeroIso e heq)]
      exact hC3
  have h2 : ∀ e : Sym2 (Option (Fin 3)), e = s(none, some 2) ∨ e = s(some 1, some 2) →
      ¬ classicGame (deleteEdge fan3 e) ≤ 0 := fun e heq ↦ by
    rw [classicGame_le_zero_iff]
    push Not
    refine ⟨some 2, ?_, ?_⟩
    · rw [classicLeftLegal_iff]
      rcases heq with rfl | rfl
      · refine ⟨fun h ↦ h (some 1) (by decide), ?_⟩
        rintro (_ | k) hk
        · exact absurd hk (by decide)
        · fin_cases k <;> [exact absurd hk (by decide); decide; exact absurd hk (by decide)]
      · refine ⟨fun h ↦ h none (by decide), ?_⟩
        rintro (_ | k) hk
        · decide
        · fin_cases k <;> exact absurd hk (by decide)
    · rw [classicGame_congr (deleteVertexDeleteEdgeFan3TwoIso e heq)]
      exact hC3
  rcases x with _ | i <;> rcases y with _ | j
  · rw [classicRightLegal_mk_iff] at he; exact absurd he.1 (by decide)
  · fin_cases j
    · exact h0 _ (.inl rfl)
    · change ¬ classicGame (deleteEdge fan3 s(none, some 1)) ≤ 0
      rw [classicGame_congr deleteEdgeFan3MiddleIso]; exact hC4
    · exact h2 _ (.inl rfl)
  · fin_cases i
    · rw [Sym2.eq_swap]; exact h0 _ (.inl rfl)
    · change ¬ classicGame (deleteEdge fan3 s(some 1, none)) ≤ 0
      rw [Sym2.eq_swap, classicGame_congr deleteEdgeFan3MiddleIso]; exact hC4
    · rw [Sym2.eq_swap]; exact h2 _ (.inl rfl)
  · fin_cases i <;> fin_cases j
    · rw [classicRightLegal_mk_iff] at he; exact absurd he.1 (by decide)
    · exact h0 _ (.inr rfl)
    · rw [classicRightLegal_mk_iff] at he; exact absurd he.1 (by decide)
    · rw [Sym2.eq_swap]; exact h0 _ (.inr rfl)
    · rw [classicRightLegal_mk_iff] at he; exact absurd he.1 (by decide)
    · exact h2 _ (.inr rfl)
    · rw [classicRightLegal_mk_iff] at he; exact absurd he.1 (by decide)
    · rw [Sym2.eq_swap]; exact h2 _ (.inr rfl)
    · rw [classicRightLegal_mk_iff] at he; exact absurd he.1 (by decide)

/-- The fan graph `fan3` is a second-player non-losing position (`0 ≤ classicGame fan3`). -/
theorem classicGame_fan3_nonneg : 0 ≤ classicGame fan3 :=
  (zero_le_classicGame_iff fan3).mpr
    (Sym2.ind fun x y he ↦ not_classicGame_deleteEdge_fan3_le_zero x y he)

/-- Left always wins `classicGame (wheelGraph n)` for all `n ≥ 3` with `n ≠ 5`. -/
theorem classic_wheelGraph_leftAlwaysWins {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 5) :
    LeftAlwaysWins (classicGame (wheelGraph n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [leftAlwaysWins_iff]
  refine ⟨?_, (zero_le_classicGame_iff _).mpr fun e he ↦ ?_⟩
  · rw [classicGame_le_zero_iff]
    push Not
    refine ⟨none, classicLeftLegal_wheelGraph_hub, ?_⟩
    rw [classicGame_congr (deleteVertexWheelHubIso (m + 3))]
    exact ((leftAlwaysWins_iff _).mp (classic_cycleGraph_leftAlwaysWins hn hne)).2
  · induction e with | h x y =>
    have hadj : (wheelGraph (m + 3)).Adj x y := ((classicRightLegal_mk_iff _ _ _).mp he).1
    have hspoke : ∀ i : Fin (m + 3),
        ¬ classicGame (deleteEdge (wheelGraph (m + 3)) s(none, some i)) ≤ 0 := fun i ↦ by
      rw [classicGame_le_zero_iff]
      push Not
      refine ⟨none, classicLeftLegal_deleteEdge_wheelGraph _ none, ?_⟩
      rw [classicGame_congr (deleteEdgeWheelSpoke_deleteHubIso m i)]
      exact ((leftAlwaysWins_iff _).mp (classic_cycleGraph_leftAlwaysWins hn hne)).2
    rcases x with _ | i <;> rcases y with _ | j
    · exact absurd hadj (wheelGraph_adj_none_none (m + 3))
    · exact hspoke j
    · rw [Sym2.eq_swap]; exact hspoke i
    · rw [wheelGraph_adj_some_some] at hadj
      rw [classicGame_le_zero_iff]
      push Not
      rcases (by omega : m = 0 ∨ m = 1 ∨ 3 ≤ m) with rfl | rfl | hm3
      · refine ⟨none, classicLeftLegal_deleteEdge_wheelGraph _ none, ?_⟩
        rw [classicGame_congr (deleteEdgeWheelRim_deleteHubIso 0 hadj),
          classicGame_pathGraph_three, ← Int.cast_zero, ← Int.cast_one,
          Game.intCast_le_intCast_iff]
        omega
      · refine ⟨some i, classicLeftLegal_deleteEdge_wheel4_some _, ?_⟩
        rw [classicGame_congr (deleteVertex_deleteEdge_wheel4_rim_iso hadj)]
        exact classicGame_fan3_nonneg
      · refine ⟨none, classicLeftLegal_deleteEdge_wheelGraph _ none, ?_⟩
        rw [classicGame_congr (deleteEdgeWheelRim_deleteHubIso m hadj)]
        exact ((leftAlwaysWins_iff _).mp
          (classic_pathGraph_leftAlwaysWins (n := m + 3) (by omega))).2

end WheelGraphs

/-! ### 5. Complete graphs -/

section CompleteGraphs

private theorem two_le_degree_of_adj_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v x y : V} (hx : G.Adj v x) (hy : G.Adj v y) (hxy : x ≠ y) :
    2 ≤ G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hxy]
  refine Finset.card_le_card fun z hz ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, hx, hy]

private theorem classicLeftLegal_deleteEdge_complete3 {a b : Fin 3} (hab : a ≠ b) :
    ClassicLeftLegal (deleteEdge (completeGraph (Fin 3)) s(a, b)) a := by
  let c : Fin 3 := ⟨3 - (a.1 + b.1), by omega⟩
  have hca : c ≠ a := Fin.ne_of_val_ne (by dsimp [c]; omega)
  have hcb : c ≠ b := Fin.ne_of_val_ne (by dsimp [c]; omega)
  have hac : (deleteEdge (completeGraph (Fin 3)) s(a, b)).Adj a c := by
    rw [deleteEdge_adj, completeGraph_eq_top, top_adj]
    refine ⟨hca.symm, fun h ↦ ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hcb h2; exact hab h1]
  rw [classicLeftLegal_iff]
  refine ⟨fun hiso ↦ hiso c hac, fun w hw ↦ ?_⟩
  rw [deleteEdge_adj, completeGraph_eq_top, top_adj] at hw
  have hwb : w ≠ b := fun h ↦ hw.2 (by rw [h])
  have hwc : w = c := Fin.ext (by have := hw.1; have := Fin.val_ne_of_ne hab; dsimp [c]; omega)
  subst hwc
  refine two_le_degree_of_adj_ne hac.symm ?_ hab
  rw [deleteEdge_adj, completeGraph_eq_top, top_adj]
  refine ⟨hcb, fun h ↦ ?_⟩
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hca h1; exact hcb h1]

/-- Left always wins `classicGame (completeGraph (Fin n))` for all `n ≥ 3`. -/
theorem classic_completeGraph_leftAlwaysWins {n : ℕ} (hn : 3 ≤ n) :
    LeftAlwaysWins (classicGame (completeGraph (Fin n))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [leftAlwaysWins_iff]
    refine ⟨?_, (zero_le_classicGame_iff _).mpr fun e he ↦ ?_⟩
    · rw [classicGame_le_zero_iff]
      push Not
      refine ⟨0, classicLeftLegal_completeGraph 0, ?_⟩
      rw [classicGame_congr (deleteVertexCompleteIso 2 0),
        classicGame_completeGraph_one_two (by decide)]
    · induction e with | h a b =>
      have hab := (classicRightLegal_completeGraph_iff a b).mp he
      rw [classicGame_le_zero_iff]
      push Not
      refine ⟨a, classicLeftLegal_deleteEdge_complete3 hab, ?_⟩
      rw [classicGame_congr (deleteVertex_deleteEdge_completeIso hab),
        classicGame_completeGraph_one_two (by decide)]
  | succ k ih =>
    rw [leftAlwaysWins_iff]
    refine ⟨?_, (zero_le_classicGame_iff _).mpr fun e he ↦ ?_⟩
    · rw [classicGame_le_zero_iff]
      push Not
      refine ⟨0, classicLeftLegal_completeGraph 0, ?_⟩
      rw [classicGame_congr (deleteVertexCompleteIso (k + 3) 0)]
      exact ((leftAlwaysWins_iff _).mp (ih (by omega))).2
    · induction e with | h a b =>
      have hab := (classicRightLegal_completeGraph_iff a b).mp he
      rw [classicGame_le_zero_iff]
      push Not
      refine ⟨a, classicLeftLegal_deleteEdge_completeGraph s(a, b) a, ?_⟩
      rw [classicGame_congr (deleteVertex_deleteEdge_completeIso hab)]
      exact ((leftAlwaysWins_iff _).mp (ih (by omega))).2

end CompleteGraphs

end Papers.arxiv_2101_01630
