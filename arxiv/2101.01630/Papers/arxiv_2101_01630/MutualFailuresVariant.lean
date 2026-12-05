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
public import PaperLib.SetTheory.Game.AtomicWeight

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Rat.Floor
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.FinCases

import all Papers.arxiv_2101_01630.GraphDeletionGame

/-!
# Mutual Failures Variant of the Mixed Deletion Game (Shank–Vukovich)

Formalizes Section 3.3 (*The Mutual Failures Variant*, `arXiv:2101.01630`) on canonical
`SimpleGraph` and `SetTheory.Game` carriers under standard Lean axioms:

1. All-small and short instances for `mutualFailuresPGame` and `mutualFailuresGame`
   (`d:MF:MFRules`).
2. Path option-list presentation and small path evaluations (`ex:MF:BaseCases`).
3. Far-star comparison (`t:MF:FarStarCompare`): `0 < P_n + *m` for `n ≥ 5, m ≥ 2` and
   `FarStarGT P_n`.
4. Exact atomic weight `⌈n / 4⌉ - 1` for path graphs (`t:MF:AWofPn`, `ex:MF:BaseCases`,
   `table:BaseCases`).
5. Winning strategies (`LeftAlwaysWins`) for paths `P_n` (`n ≥ 9`, `t:MF:Paths`), cycles `C_n`
   (`n ≥ 10`, `t:MF:Cycles`), wheels `W_n` (`n ≥ 10`, `t:MF:Wheels`), and complete graphs `K_n`
   (`n ≥ 5`, `t:FL:Completes` at L635, plus `0 ≤ K_4`).
-/

public section

namespace Papers.arxiv_2101_01630

open SimpleGraph SetTheory

universe u

/-! ### 1. All-small and short instances -/

private theorem isAllSmall_pgameFinSum :
    ∀ {n : ℕ} {f : Fin n → PGame.{u}},
      (∀ i, PGame.IsAllSmall (f i)) → PGame.IsAllSmall (pgameFinSum f)
  | 0, _f, _ => PGame.instIsAllSmallZero
  | _ + 1, _f, hf =>
      @PGame.instIsAllSmallAdd _ _ (isAllSmall_pgameFinSum fun i ↦ hf i.castSucc)
        (hf (Fin.last _))

private theorem isAllSmall_pgameSum {α : Type*} [Finite α] {f : α → PGame.{u}}
    (hf : ∀ a, PGame.IsAllSmall (f a)) : PGame.IsAllSmall (pgameSum f) :=
  isAllSmall_pgameFinSum fun _ ↦ hf _

private theorem isAllSmall_rulePGameFix_mutualFailures (s : FinGraph.{u}) :
    PGame.IsAllSmall (rulePGameFix mutualFailuresRule s) := by
  suffices h : ∀ n : ℕ, ∀ t : FinGraph.{u},
      t.measure = n → PGame.IsAllSmall (rulePGameFix mutualFailuresRule t) from h _ s rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind k ih =>
    rintro ⟨W, fW, dW, H, dH⟩ hk; subst hk
    rw [rulePGameFix_eq]; dsimp only [mutualFailuresRule]
    refine PGame.isAllSmall_mk_iff.mpr ⟨?_, ?_, ?_⟩
    · refine ⟨fun ⟨⟨v, hex, _⟩⟩ ↦ ⟨⟨hex.choose, ?_, hex.choose_spec⟩⟩,
        fun ⟨⟨e, hex, he⟩⟩ ↦ ⟨⟨hex.choose, ?_, hex.choose_spec⟩⟩⟩
      · exact exists_classicLeftLegal_of_classicRightLegal hex.choose_spec
      · exact ⟨e, he⟩
    · intro v
      exact isAllSmall_pgameSum fun C ↦ ih _
        (Nat.lt_of_le_of_lt (measure_componentFinGraph_le _ C) (measure_deleteVertex_lt H v.1))
        _ rfl
    · intro e
      exact isAllSmall_pgameSum fun C ↦ ih _
        (Nat.lt_of_le_of_lt (measure_componentFinGraph_le _ C)
          (measure_deleteEdge_lt H e.2.2.1)) _ rfl

/-- Every Mutual Failures pre-game `mutualFailuresPGame G` is all-small. -/
theorem isAllSmall_mutualFailuresPGame {V : Type*} [Finite V] (G : SimpleGraph V) :
    PGame.IsAllSmall (mutualFailuresPGame G) := by
  rw [mutualFailuresPGame_def]
  exact isAllSmall_pgameSum fun C ↦ isAllSmall_rulePGameFix_mutualFailures (componentFinGraph C)

/-- Every Mutual Failures game `mutualFailuresGame G` is all-small. -/
instance instIsAllSmallMutualFailuresGame {V : Type*} [Finite V] (G : SimpleGraph V) :
    Game.IsAllSmall (mutualFailuresGame G) := by
  rw [mutualFailuresGame_def]; exact Game.isAllSmall_mk (isAllSmall_mutualFailuresPGame G)

/-- Every Mutual Failures game `mutualFailuresGame G` is short. -/
instance instIsShortMutualFailuresGame {V : Type*} [Finite V] (G : SimpleGraph V) :
    Game.IsShort (mutualFailuresGame G) := by
  rw [mutualFailuresGame_def]; exact Game.isShort_mk (isShort_mutualFailuresPGame G)

/-! ### 2. Path option-list presentation and small evaluations -/

private theorem connected_pathGraph_add_one (n : ℕ) : (pathGraph (n + 1)).Connected := ⟨fun x y ↦ by
  have h0 : ∀ k (hk : k < n + 1), (pathGraph (n + 1)).Reachable 0 ⟨k, hk⟩ := fun k ↦ Nat.rec
    (fun _ ↦ .rfl) (fun _ ih _ ↦ (ih (by omega)).trans (Adj.reachable (pathGraph_adj.mpr
      (.inl rfl)))) k
  exact (h0 x.1 x.2).symm.trans (h0 y.1 y.2)⟩

private noncomputable def mfPathLeftOpts (n : ℕ) : List Game :=
  mutualFailuresGame (pathGraph (n - 1)) ::
    (((List.range n).filter fun k ↦ decide (2 ≤ k ∧ k + 2 < n)).map fun k ↦
      mutualFailuresGame (pathGraph k) + mutualFailuresGame (pathGraph (n - k - 1)))

private noncomputable def mfPathRightOpts (n : ℕ) : List Game :=
  ((List.range n).filter fun a ↦ decide (1 ≤ a ∧ a + 2 < n)).map fun a ↦
    mutualFailuresGame (pathGraph (a + 1)) + mutualFailuresGame (pathGraph (n - a - 1))

private theorem mem_mfPathLeftOpts_of_split {n k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 2 < n) :
    mutualFailuresGame (pathGraph k) + mutualFailuresGame (pathGraph (n - k - 1)) ∈
      mfPathLeftOpts n :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hk1, hk2⟩⟩, rfl⟩)

private theorem mem_mfPathRightOpts_of_split {n a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 2 < n) :
    mutualFailuresGame (pathGraph (a + 1)) + mutualFailuresGame (pathGraph (n - a - 1)) ∈
      mfPathRightOpts n :=
  List.mem_map.mpr ⟨a,
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨ha1, ha2⟩⟩, rfl⟩

private theorem mutualFailuresGame_pathGraph_eq_ofLists {n : ℕ} (hn : 4 ≤ n) :
    mutualFailuresGame (pathGraph n) =
      Game.ofLists (mfPathLeftOpts n) (mfPathRightOpts n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine mutualFailuresGame_eq_ofLists (pathGraph (m + 4)) (connected_pathGraph_add_one (m + 3))
    (fun v hv ↦ ?_) (fun g hg ↦ ?_) (fun e he ↦ ?_) (fun g hg ↦ ?_)
  · rcases mutualFailuresLeftLegal_pathGraph_deleteVertex hv with ⟨_, h⟩ | ⟨a, b, ha, hb, hab, h⟩
    · rw [h]; exact List.mem_cons_self
    · rw [h, show b = m + 4 - a - 1 by omega]; exact mem_mfPathLeftOpts_of_split ha (by omega)
  · rcases List.mem_cons.mp hg with rfl | hmem
    · refine ⟨0, (mutualFailuresLeftLegal_pathGraph_iff 0).mpr ⟨by omega, .inl rfl⟩, ?_⟩
      exact (mutualFailuresGame_congr (deleteVertexPathZeroIso (m + 3))).trans rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      refine ⟨⟨k, hk.1⟩, (mutualFailuresLeftLegal_pathGraph_iff _).mpr
        ⟨by omega, .inr (.inr hk.2)⟩, ?_⟩
      exact (mutualFailuresGame_congr (deleteVertexPathMidAtIso hk.1)).trans
        (mutualFailuresGame_sum _ _)
  · obtain ⟨a, b, ha, hb, hab, h⟩ := mutualFailuresRightLegal_pathGraph_deleteEdge he
    rw [h, show a = (a - 1) + 1 by omega, show b = m + 4 - (a - 1) - 1 by omega]
    exact mem_mfPathRightOpts_of_split (by omega) (by omega)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
    refine ⟨s(⟨a, by omega⟩, ⟨a + 1, by omega⟩),
      (classicRightLegal_pathGraph_mk_iff _ _).mpr (.inl ⟨rfl, ha.2.1, ha.2.2⟩), ?_⟩
    exact (mutualFailuresGame_congr (deleteEdgePathAtIso (by omega))).trans
      (mutualFailuresGame_sum _ _)

private theorem mfP2 : mutualFailuresGame (pathGraph 2) = 0 :=
  mutualFailuresGame_pathGraph_le_three (by decide)

private theorem mfP3 : mutualFailuresGame (pathGraph 3) = 0 :=
  mutualFailuresGame_pathGraph_le_three (by decide)

/-- Option-list presentation of `P_6 = {P_5, 0 | P_4, 0}`. -/
theorem mutualFailuresGame_pathGraph_six_eq_ofLists :
    mutualFailuresGame (pathGraph 6) =
      Game.ofLists [mutualFailuresGame (pathGraph 5), 0]
        [mutualFailuresGame (pathGraph 4), 0] := by
  rw [mutualFailuresGame_pathGraph_eq_ofLists (by decide)]
  refine Game.ofLists_congr (fun g ↦ ?_) (fun g ↦ ?_)
  · simp only [mfPathLeftOpts, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.not_mem_nil, or_false]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨k, ⟨_, hk1, hk2⟩, rfl⟩)
      · exact .inl rfl
      · rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> exact .inr (by simp [mfP2, mfP3])
    · rintro (rfl | rfl)
      · exact .inl rfl
      · exact .inr ⟨2, by decide, by simp [mfP2, mfP3]⟩
  · simp only [mfPathRightOpts, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨_, ha1, ha2⟩, rfl⟩
      rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;>
        [exact .inl (by simp [mfP2]); exact .inr (by simp [mfP3]); exact .inl (by simp [mfP2])]
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, by simp [mfP2]⟩
      · exact ⟨2, by decide, by simp [mfP3]⟩

/-- In the Mutual Failures Variant, `P_5 + * = up`. -/
theorem mutualFailures_pathGraph_five_add_star :
    mutualFailuresGame (pathGraph 5) + Game.star = Game.up := by
  rw [mutualFailuresGame_pathGraph_five, add_assoc, Game.star_add_star, add_zero]

/-- In the Mutual Failures Variant, `P_7 = up`. -/
theorem mutualFailuresGame_pathGraph_seven : mutualFailuresGame (pathGraph 7) = Game.up := by
  have h7 : mutualFailuresGame (pathGraph 7) =
      Game.ofLists [mutualFailuresGame (pathGraph 6), Game.star, 0]
        [mutualFailuresGame (pathGraph 5), Game.star] := by
    rw [mutualFailuresGame_pathGraph_eq_ofLists (by decide)]
    refine Game.ofLists_congr (fun g ↦ ?_) (fun g ↦ ?_)
    · simp only [mfPathLeftOpts, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq, List.not_mem_nil, or_false]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨k, ⟨_, hk1, hk2⟩, rfl⟩)
        · exact .inl rfl
        · rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl <;>
            simp [mfP2, mfP3, mutualFailuresGame_pathGraph_four]
      · rintro (rfl | rfl | rfl)
        · exact .inl rfl
        · exact .inr ⟨2, by decide, by simp [mfP2, mutualFailuresGame_pathGraph_four]⟩
        · exact .inr ⟨3, by decide, by simp [mfP3]⟩
    · simp only [mfPathRightOpts, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ⟨_, ha1, ha2⟩, rfl⟩
        rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl <;>
          simp [mfP2, mfP3, mutualFailuresGame_pathGraph_four]
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, by simp [mfP2]⟩
        · exact ⟨2, by decide, by simp [mfP3, mutualFailuresGame_pathGraph_four]⟩
  have hup1 : Game.ofLists [Game.star, 0] [Game.star] = Game.up := by
    refine (Game.ofLists_cons_left_eq_iff.mpr ?_).trans Game.up_eq_ofLists.symm
    rw [← Game.up_eq_ofLists, ← Game.upSum_one]; exact Game.not_upSum_le_star_of_pos le_rfl
  have hup2 : Game.ofLists [mutualFailuresGame (pathGraph 6), Game.star, 0] [Game.star] =
      Game.up := by
    refine (Game.ofLists_cons_left_eq_iff.mpr fun hle ↦ ?_).trans hup1
    rw [hup1, mutualFailuresGame_pathGraph_six_eq_ofLists] at hle
    exact Game.not_le_ofLists_of_mem_right (by simp) (Game.zero_lt_up.le.trans hle)
  refine h7.trans ((Game.ofLists_cons_right_eq_iff.mpr fun hle ↦ ?_).trans hup2)
  rw [hup2, mutualFailuresGame_pathGraph_five, add_le_iff_nonpos_right] at hle
  exact Game.not_star_le_zero (by simpa [Game.neg_star] using hle)

/-! ### 3. Far-star comparison for paths -/

private theorem two_le_xor_one {m : ℕ} (hm : 2 ≤ m) : 2 ≤ m ^^^ 1 := by
  by_contra hlt
  have hcancel : (m ^^^ 1) ^^^ 1 = m := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rcases (by omega : m ^^^ 1 = 0 ∨ m ^^^ 1 = 1) with h0 | h1
  · have h' := congrArg (· ^^^ 1) h0; rw [hcancel] at h'; simp at h'; omega
  · have h' := congrArg (· ^^^ 1) h1; rw [hcancel] at h'; simp at h'; omega

private theorem up_add_nim_pos {m : ℕ} (hm : 2 ≤ m) :
    (0 : Game) < Game.up + Game.nim (m : Ordinal) := by
  rw [← sub_pos, sub_zero, show Game.up + Game.nim (m : Ordinal) =
    Game.up - Game.nim (m : Ordinal) by rw [sub_eq_add_neg, Game.neg_nim]]
  rw [sub_pos, ← Game.mk_nim, ← Game.mk_up, Game.mk_lt_mk, PGame.lt_iff_le_and_lf]
  have h0up : PGame.nim (0 : Ordinal) ≤ PGame.up :=
    PGame.nim_zero_equiv.le.trans (Game.mk_lt_mk.mp Game.zero_lt_up).le
  let mkR {c : ℕ} (k : ℕ) (hk : k < c) := (PGame.toRightMovesNim (c : Ordinal)).symm
    ⟨k, Set.mem_Iio.mpr (Nat.cast_lt.mpr hk)⟩
  have hmr {c k : ℕ} (hk : k < c) : (PGame.nim (c : Ordinal)).moveRight (mkR k hk) =
      PGame.nim (k : Ordinal) := PGame.nim_moveRight _
  refine ⟨PGame.le_of_forall_lf (fun i ↦ ?_) (fun _ ↦ ?_), fun hup ↦ ?_⟩
  · rw [PGame.nim_moveLeft']
    obtain ⟨b, hbm⟩ := Ordinal.eq_natCast_of_le_natCast (PGame.toLeftMovesNim _ i).2.le
    rcases Nat.eq_zero_or_pos b with rfl | hb <;> rw [hbm]
    · exact PGame.lf_of_le_moveLeft (i := PUnit.unit) PGame.nim_zero_equiv.le
    · exact PGame.lf_of_moveRight_le (j := mkR 0 hb) (by rw [hmr hb, Nat.cast_zero]; exact h0up)
  · exact PGame.lf_of_moveRight_le (j := mkR 1 (by omega))
      (by rw [hmr (by omega), Nat.cast_one]; exact PGame.nim_one_equiv.le)
  · have hlf := PGame.lf_moveRight_of_le hup (mkR 0 (by omega))
    rw [hmr (by omega), Nat.cast_zero] at hlf; exact hlf h0up

private theorem not_nim_add_nim_le_zero {a b : ℕ} (hne : a ≠ b) :
    ¬ Game.nim (a : Ordinal) + Game.nim (b : Ordinal) ≤ 0 := by
  rw [Game.nim_add_nim_natCast, ← Game.nim_zero]
  refine Game.not_nim_le_nim_of_ne (Nat.cast_ne_zero.mpr fun h ↦ hne ?_)
  have h' := congrArg (· ^^^ b) h
  rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h'

private theorem nim_natCast_lt_ofLists {L R : List Game} {m : ℕ}
    (hnot : ¬ Game.ofLists L R ≤ Game.nim (m : Ordinal))
    (hL : ∀ b : ℕ, b < m → ¬ Game.ofLists L R ≤ Game.nim (b : Ordinal))
    (hR : ∀ r ∈ R, ¬ r ≤ Game.nim (m : Ordinal)) :
    Game.nim (m : Ordinal) < Game.ofLists L R := by
  refine lt_iff_le_not_ge.mpr ⟨?_, hnot⟩
  rw [← Game.mk_nim, Game.ofLists_def, Game.mk_le_mk, PGame.le_iff_forall_lf]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [PGame.nim_moveLeft']
    obtain ⟨b, hbm⟩ := Ordinal.eq_natCast_of_le_natCast (PGame.toLeftMovesNim _ i).2.le
    have hlt : b < m := Nat.cast_lt.mp (Set.mem_Iio.mp (hbm ▸ (PGame.toLeftMovesNim _ i).2))
    rw [hbm, PGame.lf_iff_not_ge, ← Game.mk_le_mk, Game.mk_nim, ← Game.ofLists_def]
    exact hL b hlt
  · rw [PGame.lf_iff_not_ge, ← Game.mk_le_mk, Game.mk_nim]
    have hmk : Game.mk ((PGame.mk (ULift (Fin L.length)) (ULift (Fin R.length))
        (fun i ↦ Quotient.out L[i.down]) (fun j ↦ Quotient.out R[j.down])).moveRight j) =
        R[j.down] := Quotient.out_eq _
    rw [hmk]
    exact hR R[j.down] (List.getElem_mem _)

private theorem zero_lt_ofLists_add_nim {L R : List Game} {m : ℕ}
    (hnot : ¬ Game.ofLists L R ≤ Game.nim (m : Ordinal))
    (hL : ∀ b : ℕ, b < m → ¬ Game.ofLists L R ≤ Game.nim (b : Ordinal))
    (hR : ∀ r ∈ R, ¬ r + Game.nim (m : Ordinal) ≤ 0) :
    (0 : Game) < Game.ofLists L R + Game.nim (m : Ordinal) := by
  rw [← sub_pos, show Game.ofLists L R + Game.nim (m : Ordinal) - 0 =
    Game.ofLists L R - Game.nim (m : Ordinal) by rw [sub_zero, sub_eq_add_neg, Game.neg_nim],
    sub_pos]
  refine nim_natCast_lt_ofLists hnot hL fun r hr hle ↦ hR r hr ?_
  rwa [← sub_nonpos, sub_eq_add_neg, Game.neg_nim] at hle

private theorem not_ofLists_le_nim_of_left {L R : List Game} {l : Game} {b : ℕ}
    (hl : l ∈ L) (hbl : Game.nim (b : Ordinal) ≤ l) :
    ¬ Game.ofLists L R ≤ Game.nim (b : Ordinal) :=
  fun h ↦ Game.not_ofLists_le_of_mem_left hl (h.trans hbl)

private theorem nim_le_of_add_nim_nonneg {g : Game} {b : ℕ}
    (h : 0 ≤ g + Game.nim (b : Ordinal)) : Game.nim (b : Ordinal) ≤ g := by
  rwa [← sub_nonneg, sub_eq_add_neg, Game.neg_nim]

private theorem add_nim_pos_five {m : ℕ} (hm : 2 ≤ m) :
    (0 : Game) < mutualFailuresGame (pathGraph 5) + Game.nim (m : Ordinal) := by
  rw [mutualFailuresGame_pathGraph_five, add_assoc, ← Game.nim_one, ← Nat.cast_one (R := Ordinal),
    Game.nim_add_nim_natCast, Nat.xor_comm]
  exact up_add_nim_pos (two_le_xor_one hm)

private theorem add_nim_pos_six {m : ℕ} (hm : 2 ≤ m) :
    (0 : Game) < mutualFailuresGame (pathGraph 6) + Game.nim (m : Ordinal) := by
  rw [mutualFailuresGame_pathGraph_six_eq_ofLists]
  have hP5_1 : Game.nim ((1 : ℕ) : Ordinal) ≤ mutualFailuresGame (pathGraph 5) :=
    nim_le_of_add_nim_nonneg (by
      rw [Nat.cast_one, Game.nim_one, mutualFailures_pathGraph_five_add_star]
      exact Game.zero_lt_up.le)
  have hP5_ge : ∀ b : ℕ, 2 ≤ b → Game.nim (b : Ordinal) ≤ mutualFailuresGame (pathGraph 5) :=
    fun _ hb ↦ nim_le_of_add_nim_nonneg (add_nim_pos_five hb).le
  refine zero_lt_ofLists_add_nim
    (not_ofLists_le_nim_of_left (by simp) (hP5_ge m hm))
    (fun b _ ↦ ?_) (fun r hr hle ↦ ?_)
  · rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | hb2
    · exact not_ofLists_le_nim_of_left (l := 0) (by simp) (by simp)
    · exact not_ofLists_le_nim_of_left (l := mutualFailuresGame (pathGraph 5)) (by simp) hP5_1
    · exact not_ofLists_le_nim_of_left (l := mutualFailuresGame (pathGraph 5)) (by simp)
        (hP5_ge b hb2)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [mutualFailuresGame_pathGraph_four, ← Game.nim_one, ← Nat.cast_one (R := Ordinal)] at hle
      exact not_nim_add_nim_le_zero (by omega : 1 ≠ m) hle
    · rw [zero_add, ← Game.nim_zero] at hle
      exact Game.not_nim_le_nim_of_ne (Nat.cast_ne_zero.mpr (by omega)) hle

private theorem add_nim_pos_seven {m : ℕ} (hm : 2 ≤ m) :
    (0 : Game) < mutualFailuresGame (pathGraph 7) + Game.nim (m : Ordinal) := by
  rw [mutualFailuresGame_pathGraph_seven]; exact up_add_nim_pos hm

private theorem zero_le_pathGraph_ten : 0 ≤ mutualFailuresGame (pathGraph 10) := by
  have h5 : Game.FarStarGT (mutualFailuresGame (pathGraph 5)) :=
    Game.farStarGT_iff.mpr (Filter.eventually_atTop.mpr ⟨2, fun _ hm ↦ add_nim_pos_five hm⟩)
  have hnot8 : ¬ mutualFailuresGame (pathGraph 8) ≤ 0 := by
    rw [mutualFailuresGame_pathGraph_eq_ofLists (by decide), ofLists_le_zero_iff]
    exact fun h ↦ h _ List.mem_cons_self
      (by rw [mutualFailuresGame_pathGraph_seven]; exact Game.zero_lt_up.le)
  have hnotstar6 : ¬ Game.star + mutualFailuresGame (pathGraph 6) ≤ 0 := by
    intro hle
    have h6 : mutualFailuresGame (pathGraph 6) ≤ Game.star := by
      rwa [← sub_nonpos, sub_eq_add_neg, Game.neg_star, add_comm]
    rw [mutualFailuresGame_pathGraph_six_eq_ofLists, ← Game.nim_one,
      ← Nat.cast_one (R := Ordinal)] at h6
    exact not_ofLists_le_nim_of_left (l := mutualFailuresGame (pathGraph 5)) (by simp)
      (nim_le_of_add_nim_nonneg (by
        rw [Nat.cast_one, Game.nim_one, mutualFailures_pathGraph_five_add_star]
        exact Game.zero_lt_up.le)) h6
  rw [mutualFailuresGame_pathGraph_eq_ofLists (by decide), zero_le_ofLists_iff]
  intro r hr hle
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
  rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mfP2, zero_add] at hle; exact hnot8 hle
  · rw [mfP3, zero_add, mutualFailuresGame_pathGraph_seven] at hle
    exact Game.zero_lt_up.not_ge hle
  · rw [mutualFailuresGame_pathGraph_four] at hle; exact hnotstar6 hle
  · have hpos55 := h5.add_nim_pos h5 0
    rw [Nat.cast_zero, Game.nim_zero, add_zero] at hpos55; exact hpos55.not_ge hle
  · rw [mutualFailuresGame_pathGraph_four, add_comm] at hle; exact hnotstar6 hle
  · rw [mfP3, add_zero, mutualFailuresGame_pathGraph_seven] at hle
    exact Game.zero_lt_up.not_ge hle
  · rw [mfP2, add_zero] at hle; exact hnot8 hle

/-- For `n ≥ 5` and `m ≥ 2`, `0 < P_n + *m` in the Mutual Failures Variant. -/
theorem mutualFailures_pathGraph_add_nim_pos {n m : ℕ} (hn : 5 ≤ n) (hm : 2 ≤ m) :
    (0 : Game) < mutualFailuresGame (pathGraph n) + Game.nim (m : Ordinal) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases (by omega : n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n) with rfl | rfl | rfl | hn8
    · exact add_nim_pos_five hm
    · exact add_nim_pos_six hm
    · exact add_nim_pos_seven hm
    · have ih_far : ∀ k, 5 ≤ k → k < n → Game.FarStarGT (mutualFailuresGame (pathGraph k)) :=
        fun k hk hkn ↦ Game.farStarGT_iff.mpr
          (Filter.eventually_atTop.mpr ⟨2, fun _ hm' ↦ ih k hkn hk hm'⟩)
      rw [mutualFailuresGame_pathGraph_eq_ofLists (by omega)]
      have hPn1 : mutualFailuresGame (pathGraph (n - 1)) ∈ mfPathLeftOpts n := List.mem_cons_self
      refine zero_lt_ofLists_add_nim
        (not_ofLists_le_nim_of_left hPn1
          (nim_le_of_add_nim_nonneg (ih (n - 1) (by omega) (by omega) hm).le))
        (fun b _ ↦ ?_) (fun r hr hle ↦ ?_)
      · rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | hb2
        · rcases (by omega : n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n) with rfl | rfl | rfl | hn11
          · exact not_ofLists_le_nim_of_left hPn1
              (by simpa [mutualFailuresGame_pathGraph_seven] using Game.zero_lt_up.le)
          · exact not_ofLists_le_nim_of_left (mem_mfPathLeftOpts_of_split (n := 9) (k := 4)
              (by decide) (by decide)) (by simp [mutualFailuresGame_pathGraph_four])
          · have h27 : Game.up ∈ mfPathLeftOpts 10 := by
              simpa [mfP2, mutualFailuresGame_pathGraph_seven] using
                mem_mfPathLeftOpts_of_split (n := 10) (k := 2) (by decide) (by decide)
            exact not_ofLists_le_nim_of_left h27 (by simpa using Game.zero_lt_up.le)
          · have h5 := ih_far 5 (by decide) (by omega)
            have hn6 := ih_far (n - 6) (by omega) (by omega)
            have hP5n6 : mutualFailuresGame (pathGraph 5) +
                mutualFailuresGame (pathGraph (n - 6)) ∈ mfPathLeftOpts n := by
              rw [show n - 6 = n - 5 - 1 by omega]
              exact mem_mfPathLeftOpts_of_split (n := n) (k := 5) (by decide) (by omega)
            exact not_ofLists_le_nim_of_left hP5n6 (by
              simpa only [Nat.cast_zero, Game.nim_zero, add_zero] using (h5.add_nim_pos hn6 0).le)
        · rcases (by omega : n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n) with rfl | rfl | rfl | hn11
          · have h25 : mutualFailuresGame (pathGraph 5) ∈ mfPathLeftOpts 8 := by
              simpa [mfP2] using
                mem_mfPathLeftOpts_of_split (n := 8) (k := 2) (by decide) (by decide)
            exact not_ofLists_le_nim_of_left h25 (nim_le_of_add_nim_nonneg (by
              rw [Nat.cast_one, Game.nim_one, mutualFailures_pathGraph_five_add_star]
              exact Game.zero_lt_up.le))
          · have h35 : mutualFailuresGame (pathGraph 5) ∈ mfPathLeftOpts 9 := by
              simpa [mfP3] using
                mem_mfPathLeftOpts_of_split (n := 9) (k := 3) (by decide) (by decide)
            exact not_ofLists_le_nim_of_left h35 (nim_le_of_add_nim_nonneg (by
              rw [Nat.cast_one, Game.nim_one, mutualFailures_pathGraph_five_add_star]
              exact Game.zero_lt_up.le))
          · intro hle
            rw [← mutualFailuresGame_pathGraph_eq_ofLists (by decide), Nat.cast_one,
              Game.nim_one] at hle
            exact Game.not_zero_le_star (zero_le_pathGraph_ten.trans hle)
          · have h5 := ih_far 5 (by decide) (by omega)
            have hn6 := ih_far (n - 6) (by omega) (by omega)
            have hP5n6 : mutualFailuresGame (pathGraph 5) +
                mutualFailuresGame (pathGraph (n - 6)) ∈ mfPathLeftOpts n := by
              rw [show n - 6 = n - 5 - 1 by omega]
              exact mem_mfPathLeftOpts_of_split (n := n) (k := 5) (by decide) (by omega)
            exact not_ofLists_le_nim_of_left hP5n6 (nim_le_of_add_nim_nonneg
              (by simpa only [Nat.cast_one, Game.nim_one] using (h5.add_nim_pos hn6 1).le))
        · exact not_ofLists_le_nim_of_left hPn1
            (nim_le_of_add_nim_nonneg (ih (n - 1) (by omega) (by omega) hb2).le)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
        have split_right : ∀ u v : ℕ, 2 ≤ u → 2 ≤ v → u + v = n →
            ¬ mutualFailuresGame (pathGraph u) + mutualFailuresGame (pathGraph v) +
              Game.nim (m : Ordinal) ≤ 0 := fun u v hu hv huv hle' ↦ by
          rcases (by omega : u ≤ 3 ∨ v ≤ 3 ∨ (u = 4 ∧ v = 4) ∨ (u = 4 ∧ 5 ≤ v) ∨
              (5 ≤ u ∧ v = 4) ∨ (5 ≤ u ∧ 5 ≤ v)) with
            hu3 | hv3 | ⟨rfl, rfl⟩ | ⟨rfl, hv5⟩ | ⟨hu5, rfl⟩ | ⟨hu5, hv5⟩
          · rw [mutualFailuresGame_pathGraph_le_three hu3, zero_add] at hle'
            exact (ih v (by omega) (by omega) hm).not_ge hle'
          · rw [mutualFailuresGame_pathGraph_le_three hv3, add_zero] at hle'
            exact (ih u (by omega) (by omega) hm).not_ge hle'
          · rw [mutualFailuresGame_pathGraph_four, Game.star_add_star, zero_add,
              ← Game.nim_zero] at hle'
            exact Game.not_nim_le_nim_of_ne (Nat.cast_ne_zero.mpr (by omega)) hle'
          · rw [mutualFailuresGame_pathGraph_four, add_comm Game.star, add_assoc, ← Game.nim_one,
              ← Nat.cast_one (R := Ordinal), Game.nim_add_nim_natCast, Nat.xor_comm] at hle'
            exact (ih v (by omega) (by omega) (two_le_xor_one hm)).not_ge hle'
          · rw [mutualFailuresGame_pathGraph_four, add_assoc, ← Game.nim_one,
              ← Nat.cast_one (R := Ordinal), Game.nim_add_nim_natCast, Nat.xor_comm] at hle'
            exact (ih u (by omega) (by omega) (two_le_xor_one hm)).not_ge hle'
          · exact ((ih_far u hu5 (by omega)).add_nim_pos (ih_far v hv5 (by omega)) m).not_ge hle'
        exact split_right (a + 1) (n - a - 1) (by omega) (by omega) (by omega) hle

/-- Every path position `P_n` (`n ≥ 5`) strictly dominates far star: `FarStarGT P_n`. -/
theorem mutualFailures_pathGraph_farStarGT {n : ℕ} (hn : 5 ≤ n) :
    Game.FarStarGT (mutualFailuresGame (pathGraph n)) :=
  Game.farStarGT_iff.mpr
    (Filter.eventually_atTop.mpr ⟨2, fun _ hm ↦ mutualFailures_pathGraph_add_nim_pos hn hm⟩)

/-! ### 4. Atomic weight of path graphs -/

private def mfPathWeight (n : ℕ) : ℤ := ((n - 1 : ℕ) / 4 : ℤ)

private theorem int_ceil_nat_div_four {n : ℕ} (hn : 1 ≤ n) :
    Int.ceil ((n : ℚ) / 4) - 1 = mfPathWeight n := by
  suffices h : Int.ceil ((n : ℚ) / 4) = mfPathWeight n + 1 by omega
  rw [Int.ceil_eq_iff]
  have h4 : (0 : ℚ) < 4 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ h4]
    exact_mod_cast (by dsimp [mfPathWeight]; omega : (mfPathWeight n + 1 - 1) * 4 < (n : ℤ))
  · rw [div_le_iff₀ h4]
    exact_mod_cast (by dsimp [mfPathWeight]; omega : (n : ℤ) ≤ (mfPathWeight n + 1) * 4)

private theorem hasIntAtomicWeight_pathGraph_aux :
    ∀ n : ℕ, 1 ≤ n → Game.HasIntAtomicWeight (mutualFailuresGame (pathGraph n)) (mfPathWeight n)
  | n, hn => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases (by omega : n ≤ 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with hn3 | rfl | rfl | hn6
      · rw [mutualFailuresGame_pathGraph_le_three hn3]
        have hw : mfPathWeight n = 0 := by dsimp [mfPathWeight]; omega
        rw [hw]; exact Game.hasIntAtomicWeight_zero
      · rw [mutualFailuresGame_pathGraph_four]
        have hw : mfPathWeight 4 = 0 := by decide
        rw [hw]; exact Game.hasIntAtomicWeight_star
      · rw [mutualFailuresGame_pathGraph_five]
        have hw : mfPathWeight 5 = 1 := by decide
        rw [hw]; exact Game.hasIntAtomicWeight_up_add_star
      · have hL_prop : ∀ l ∈ mfPathLeftOpts n,
            Game.IsShort l ∧ Game.HasIntAtomicWeight l (Game.atomicWeight l) ∧
              Game.atomicWeight l ≤ mfPathWeight n := fun l hl ↦ by
          rcases List.mem_cons.mp hl with rfl | hmem
          · have hw := ih (n - 1) (by omega) (by omega)
            have haw := Game.atomicWeight_eq_of_hasIntAtomicWeight hw
            refine ⟨inferInstance, haw.symm ▸ hw, ?_⟩
            rw [haw]; dsimp [mfPathWeight]; omega
          · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
            have hw1 := ih k (by omega) (by omega)
            have hw2 := ih (n - k - 1) (by omega) (by omega)
            have hw := hw1.add hw2
            have haw := Game.atomicWeight_eq_of_hasIntAtomicWeight hw
            refine ⟨inferInstance, haw.symm ▸ hw, ?_⟩
            rw [haw]; dsimp [mfPathWeight]; omega
        have hR_prop : ∀ r ∈ mfPathRightOpts n,
            Game.IsShort r ∧ Game.HasIntAtomicWeight r (Game.atomicWeight r) ∧
              mfPathWeight n ≤ Game.atomicWeight r + 1 := fun r hr ↦ by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
          have hw1 := ih (a + 1) (by omega) (by omega)
          have hw2 := ih (n - a - 1) (by omega) (by omega)
          have hw := hw1.add hw2
          have haw := Game.atomicWeight_eq_of_hasIntAtomicWeight hw
          refine ⟨inferInstance, haw.symm ▸ hw, ?_⟩
          rw [haw]; dsimp [mfPathWeight]; omega
        let a₀ : ℕ := if n = 6 then 1 else if n = 7 then 2 else 3
        have ha₀1 : 1 ≤ a₀ := by dsimp [a₀]; split_ifs <;> omega
        have ha₀2 : a₀ + 2 < n := by dsimp [a₀]; split_ifs <;> omega
        let r₀ : Game := mutualFailuresGame (pathGraph (a₀ + 1)) +
          mutualFailuresGame (pathGraph (n - a₀ - 1))
        have hr₀_mem : r₀ ∈ mfPathRightOpts n := mem_mfPathRightOpts_of_split ha₀1 ha₀2
        have hr₀_aw : Game.atomicWeight r₀ + 1 = mfPathWeight n := by
          have hw1 := ih (a₀ + 1) (by omega) (by omega)
          have hw2 := ih (n - a₀ - 1) (by omega) (by omega)
          have haw := Game.atomicWeight_eq_of_hasIntAtomicWeight (hw1.add hw2)
          change Game.atomicWeight r₀ = _ at haw
          rw [haw]; dsimp [mfPathWeight, a₀]; split_ifs <;> omega
        have hLne : mfPathLeftOpts n ≠ [] := List.cons_ne_nil _ _
        have hRne : mfPathRightOpts n ≠ [] := List.ne_nil_of_mem hr₀_mem
        have hz : ∃ z : ℤ, Game.ofLists ((mfPathLeftOpts n).map fun l ↦
              ((Game.atomicWeight l - 2 : ℤ) : Game))
            ((mfPathRightOpts n).map fun r ↦ ((Game.atomicWeight r + 2 : ℤ) : Game)) =
              (z : Game) := by
          rw [show ((mfPathLeftOpts n).map fun l ↦ ((Game.atomicWeight l - 2 : ℤ) : Game)) =
              ((mfPathLeftOpts n).map fun l ↦ Game.atomicWeight l - 2).map Int.cast by
            simp only [List.map_map, Function.comp_def],
            show ((mfPathRightOpts n).map fun r ↦ ((Game.atomicWeight r + 2 : ℤ) : Game)) =
              ((mfPathRightOpts n).map fun r ↦ Game.atomicWeight r + 2).map Int.cast by
            simp only [List.map_map, Function.comp_def],
            Game.exists_intCast_ofLists_iff
              (mt List.map_eq_nil_iff.mp hLne) (mt List.map_eq_nil_iff.mp hRne)]
          intro a ha b hb
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
          have hl' := (hL_prop l hl).2.2
          have hr' := (hR_prop r hr).2.2
          omega
        obtain ⟨m, hm, hmGT, _, _⟩ := Game.HasIntAtomicWeight.of_ofLists_int hLne hRne
          (fun l hl ↦ ⟨(hL_prop l hl).1, (hL_prop l hl).2.1⟩)
          (fun r hr ↦ ⟨(hR_prop r hr).1, (hR_prop r hr).2.1⟩) hz
        have hgt : Game.FarStarGT (Game.ofLists (mfPathLeftOpts n) (mfPathRightOpts n)) := by
          rw [← mutualFailuresGame_pathGraph_eq_ofLists (by omega)]
          exact mutualFailures_pathGraph_farStarGT (by omega)
        obtain ⟨hmR, r₁, hr₁, hmr₁⟩ := hmGT hgt
        have hle1 : m ≤ mfPathWeight n := hr₀_aw ▸ hmR r₀ hr₀_mem
        have hle2 : mfPathWeight n ≤ m := hmr₁ ▸ (hR_prop r₁ hr₁).2.2
        have hmeq : m = mfPathWeight n := le_antisymm hle1 hle2
        rw [mutualFailuresGame_pathGraph_eq_ofLists (by omega), ← hmeq]
        exact hm

/-- Every path position `P_n` (`n ≥ 1`) has integer atomic weight `⌈n / 4⌉ - 1`. -/
theorem mutualFailures_pathGraph_hasIntAtomicWeight {n : ℕ} (hn : 1 ≤ n) :
    Game.HasIntAtomicWeight (mutualFailuresGame (pathGraph n)) (Int.ceil ((n : ℚ) / 4) - 1) := by
  rw [int_ceil_nat_div_four hn]; exact hasIntAtomicWeight_pathGraph_aux n hn

/-- For `n ≥ 5`, `atomicWeight (P_n) = ⌈n / 4⌉ - 1`. -/
theorem mutualFailures_pathGraph_atomicWeight {n : ℕ} (hn : 5 ≤ n) :
    Game.atomicWeight (mutualFailuresGame (pathGraph n)) = Int.ceil ((n : ℚ) / 4) - 1 :=
  Game.atomicWeight_eq_of_hasIntAtomicWeight
    (mutualFailures_pathGraph_hasIntAtomicWeight (by omega))

/-- For `n ≥ 5`, `1 ≤ atomicWeight (P_n)`. -/
theorem mutualFailures_pathGraph_one_le_atomicWeight {n : ℕ} (hn : 5 ≤ n) :
    1 ≤ Game.atomicWeight (mutualFailuresGame (pathGraph n)) := by
  rw [mutualFailures_pathGraph_atomicWeight hn, int_ceil_nat_div_four (by omega)]
  dsimp [mfPathWeight]; omega

/-- `P_5` has integer atomic weight `1`. -/
theorem mutualFailures_pathGraph_five_atomicWeight :
    Game.HasIntAtomicWeight (mutualFailuresGame (pathGraph 5)) 1 := by
  simpa only [int_ceil_nat_div_four (by decide : 1 ≤ 5), show mfPathWeight 5 = 1 from rfl] using
    mutualFailures_pathGraph_hasIntAtomicWeight (n := 5) (by decide)

/-- `P_6` has integer atomic weight `1`. -/
theorem mutualFailures_pathGraph_six_atomicWeight :
    Game.HasIntAtomicWeight (mutualFailuresGame (pathGraph 6)) 1 := by
  simpa only [int_ceil_nat_div_four (by decide : 1 ≤ 6), show mfPathWeight 6 = 1 from rfl] using
    mutualFailures_pathGraph_hasIntAtomicWeight (n := 6) (by decide)

/-- Base-case atomic weights for `P_2` through `P_{12}`. -/
theorem mutualFailures_pathGraph_table_baseCases :
    (∀ n ∈ [2, 3, 4], Game.HasIntAtomicWeight (mutualFailuresGame (pathGraph n)) 0) ∧
    (∀ n ∈ [5, 6, 7, 8], Game.HasIntAtomicWeight (mutualFailuresGame (pathGraph n)) 1) ∧
    (∀ n ∈ [9, 10, 11, 12], Game.HasIntAtomicWeight (mutualFailuresGame (pathGraph n)) 2) := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  · have : 1 ≤ n ∧ mfPathWeight n = 0 := by
      rcases hn with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    exact this.2 ▸ hasIntAtomicWeight_pathGraph_aux n this.1
  · have : 1 ≤ n ∧ mfPathWeight n = 1 := by
      rcases hn with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    exact this.2 ▸ hasIntAtomicWeight_pathGraph_aux n this.1
  · have : 1 ≤ n ∧ mfPathWeight n = 2 := by
      rcases hn with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    exact this.2 ▸ hasIntAtomicWeight_pathGraph_aux n this.1

/-! ### 5. Winning strategies for paths, cycles, wheels, and complete graphs -/

/-- Left always wins `P_n` in the Mutual Failures Variant for `n ≥ 9`. -/
theorem mutualFailures_pathGraph_leftAlwaysWins {n : ℕ} (hn : 9 ≤ n) :
    LeftAlwaysWins (mutualFailuresGame (pathGraph n)) :=
  (hasIntAtomicWeight_pathGraph_aux n (by omega)).two_le_pos (by dsimp [mfPathWeight]; omega)

/-- Left always wins `C_n` in the Mutual Failures Variant for `n ≥ 10`. -/
theorem mutualFailures_cycleGraph_leftAlwaysWins {n : ℕ} (hn : 10 ≤ n) :
    LeftAlwaysWins (mutualFailuresGame (cycleGraph n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc : (cycleGraph (m + 10)).Connected := ⟨SimpleGraph.preconnected_cycleGraph⟩
  refine (leftAlwaysWins_iff _).mpr ⟨?_, ?_⟩
  · rw [mutualFailuresGame_le_zero_iff _ hc]; push Not
    refine ⟨0, mutualFailuresLeftLegal_cycleGraph 0, ?_⟩
    rw [mutualFailuresGame_congr (deleteVertexCycleIso (m + 9) 0)]
    exact (mutualFailures_pathGraph_leftAlwaysWins (n := m + 9) (by omega)).le
  · rw [zero_le_mutualFailuresGame_iff _ hc]
    refine Sym2.ind fun a b he ↦ ?_
    have hab := (classicRightLegal_cycleGraph_iff (n := m + 7) a b).mp he
    rw [mutualFailuresGame_congr (deleteEdgeCycleIso (m + 7) hab)]
    exact (mutualFailures_pathGraph_leftAlwaysWins (n := m + 10) (by omega)).not_ge

private theorem connected_deleteEdge_wheelGraph {n : ℕ} (e : Sym2 (Option (Fin (n + 3)))) :
    (deleteEdge (wheelGraph (n + 3)) e).Connected := by
  induction e with | h a b =>
  have hnone : ∀ x : Option (Fin (n + 3)),
      (deleteEdge (wheelGraph (n + 3)) s(a, b)).Reachable x none := fun x ↦ by
    rcases x with _ | i
    · exact Reachable.rfl
    · by_cases hs : s(some i, none) = s(a, b)
      · let j : Fin (n + 3) := i + 1
        have hne : j ≠ i := fun h ↦ by
          have h1 := congrArg Fin.val h; dsimp [j] at h1; rw [Fin.val_add, Fin.val_one] at h1
          rcases eq_or_ne (i.1 + 1) (n + 3) with htop | hlt
          · rw [htop, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hij : (cycleGraph (n + 3)).Adj i j := by rw [cycleGraph_adj]; right; simp [j]
        have hs1 : s(some i, some j) ≠ s(a, b) := fun h ↦ by
          rw [← hs, Sym2.eq_iff] at h; simp at h
        have hs2 : s(some j, none) ≠ s(a, b) := fun h ↦ by
          rw [← hs, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne (Option.some.inj h1)
          · exact Option.some_ne_none j h1
        exact (Adj.reachable ((deleteEdge_adj _ _ _ _).mpr
          ⟨(wheelGraph_adj_some_some _ _ _).mpr hij, hs1⟩)).trans
          (Adj.reachable ((deleteEdge_adj _ _ _ _).mpr ⟨wheelGraph_adj_some_none _ j, hs2⟩))
      · exact Adj.reachable ((deleteEdge_adj _ _ _ _).mpr ⟨wheelGraph_adj_some_none _ i, hs⟩)
  exact ⟨fun x y ↦ (hnone x).trans (hnone y).symm⟩

/-- Left always wins `W_n` in the Mutual Failures Variant for `n ≥ 10`. -/
theorem mutualFailures_wheelGraph_leftAlwaysWins {n : ℕ} (hn : 10 ≤ n) :
    LeftAlwaysWins (mutualFailuresGame (wheelGraph n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc := connected_wheelGraph (m + 10)
  refine (leftAlwaysWins_iff _).mpr ⟨?_, ?_⟩
  · rw [mutualFailuresGame_le_zero_iff _ hc]; push Not
    refine ⟨none, mutualFailuresLeftLegal_wheelGraph_hub (n := m + 7), ?_⟩
    rw [mutualFailuresGame_congr (deleteVertexWheelHubIso (m + 10))]
    exact (mutualFailures_cycleGraph_leftAlwaysWins (n := m + 10) (by omega)).le
  · rw [zero_le_mutualFailuresGame_iff _ hc]
    refine Sym2.ind fun x y he ↦ ?_
    have hc_e := connected_deleteEdge_wheelGraph (n := m + 7) s(x, y)
    rw [mutualFailuresGame_le_zero_iff _ hc_e]; push Not
    refine ⟨none, mutualFailuresLeftLegal_deleteEdge_wheelGraph_hub (n := m + 6) s(x, y), ?_⟩
    have hadj := ((classicRightLegal_mk_iff _ _ _).mp he).1
    rcases x with _ | i <;> rcases y with _ | j
    · exact (wheelGraph_adj_none_none _ hadj).elim
    · rw [mutualFailuresGame_congr (deleteEdgeWheelSpoke_deleteHubIso (m + 7) j)]
      exact (mutualFailures_cycleGraph_leftAlwaysWins (n := m + 10) (by omega)).le
    · rw [Sym2.eq_swap, mutualFailuresGame_congr (deleteEdgeWheelSpoke_deleteHubIso (m + 7) i)]
      exact (mutualFailures_cycleGraph_leftAlwaysWins (n := m + 10) (by omega)).le
    · rw [wheelGraph_adj_some_some] at hadj
      rw [mutualFailuresGame_congr (deleteEdgeWheelRim_deleteHubIso (m + 7) hadj)]
      exact (mutualFailures_pathGraph_leftAlwaysWins (n := m + 10) (by omega)).le

private theorem connected_deleteEdge_completeGraph {n : ℕ} (e : Sym2 (Fin (n + 4))) :
    (deleteEdge (completeGraph (Fin (n + 4))) e).Connected := by
  induction e with | h a b =>
  have hlt : ({a, b} : Finset (Fin (n + 4))).card <
      (Finset.univ : Finset (Fin (n + 4))).card := by
    have := (Finset.card_le_two : ({a, b} : Finset (Fin (n + 4))).card ≤ 2)
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hrc : ∀ x : Fin (n + 4),
      (deleteEdge (completeGraph (Fin (n + 4))) s(a, b)).Reachable x c := fun x ↦ by
    rcases eq_or_ne x c with rfl | hxc
    · exact Reachable.rfl
    · refine Adj.reachable ((deleteEdge_adj _ _ _ _).mpr ⟨hxc, fun hs ↦ ?_⟩)
      rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hc.2 h2; exact hc.1 h2]
  exact ⟨fun x y ↦ (hrc x).trans (hrc y).symm⟩

/-- In the Mutual Failures Variant, `0 ≤ K_4`. -/
theorem mutualFailures_completeGraph_four_nonneg :
    0 ≤ mutualFailuresGame (completeGraph (Fin 4)) := by
  rw [zero_le_mutualFailuresGame_iff _ SimpleGraph.connected_top]
  refine Sym2.ind fun a b he ↦ ?_
  have hab : a ≠ b := (classicRightLegal_completeGraph_iff (n := 1) a b).mp he
  have hlt : ({a, b} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    have := (Finset.card_le_two : ({a, b} : Finset (Fin 4)).card ≤ 2)
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rw [mutualFailuresGame_le_zero_iff _
    (by simpa using connected_deleteEdge_completeGraph (n := 0) s(a, b))]
  push Not
  refine ⟨c, mutualFailuresLeftLegal_deleteEdge_completeGraph (n := 0) s(a, b) c, ?_⟩
  rw [mutualFailuresGame_congr (deleteVertex_deleteEdge_complete4_iso hab hc.1 hc.2),
    mutualFailuresGame_pathGraph_le_three (by decide)]

private theorem completeGraph_step (k : ℕ)
    (h4 : 0 ≤ mutualFailuresGame (completeGraph (Fin (k + 4)))) :
    LeftAlwaysWins (mutualFailuresGame (completeGraph (Fin (k + 5)))) := by
  refine (leftAlwaysWins_iff _).mpr ⟨?_, ?_⟩
  · rw [mutualFailuresGame_le_zero_iff _ SimpleGraph.connected_top]; push Not
    refine ⟨0, mutualFailuresLeftLegal_completeGraph (n := k + 2) 0, ?_⟩
    rwa [mutualFailuresGame_congr (deleteVertexCompleteIso (k + 4) 0)]
  · rw [zero_le_mutualFailuresGame_iff _ SimpleGraph.connected_top]
    refine Sym2.ind fun a b he ↦ ?_
    have hab : a ≠ b := (classicRightLegal_completeGraph_iff (n := k + 2) a b).mp he
    rw [mutualFailuresGame_le_zero_iff _
      (connected_deleteEdge_completeGraph (n := k + 1) s(a, b))]
    push Not
    refine ⟨a, mutualFailuresLeftLegal_deleteEdge_completeGraph (n := k + 1) s(a, b) a, ?_⟩
    rwa [mutualFailuresGame_congr (deleteVertex_deleteEdge_completeIso hab)]

/-- Left always wins `K_n` in the Mutual Failures Variant for `n ≥ 5`. -/
theorem mutualFailures_completeGraph_leftAlwaysWins {n : ℕ} (hn : 5 ≤ n) :
    LeftAlwaysWins (mutualFailuresGame (completeGraph (Fin n))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  suffices h : ∀ k : ℕ, 0 ≤ mutualFailuresGame (completeGraph (Fin (k + 4))) ∧
      LeftAlwaysWins (mutualFailuresGame (completeGraph (Fin (k + 5)))) from (h m).2
  intro k; induction k with
  | zero => exact ⟨mutualFailures_completeGraph_four_nonneg, completeGraph_step 0
      mutualFailures_completeGraph_four_nonneg⟩
  | succ k ih => exact ⟨ih.2.le, completeGraph_step (k + 1) ih.2.le⟩

end Papers.arxiv_2101_01630
