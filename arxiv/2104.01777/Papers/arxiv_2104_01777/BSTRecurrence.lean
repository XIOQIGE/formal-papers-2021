module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.BranchingSearchTree
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BST Optimality Recurrence, Bridge Discovery, and Constant-Time Step 3

Formalization of:
1. The exact optimality recurrence of `bstBranches` (Section 2, `main.tex:360-388`) and exact
   triangle base-case weights (`subOptWeight_triple`).
2. The $O(n^2)$ clockwise bridge-scanning algorithm (`findBridgesAndTables`, Section 3,
   `main.tex:540-587`) in `Cslib.Algorithms.Lean.TimeM ℕ`, which finds all bridges, populates the
   $n \times n$ minimum-interior table `S`, and charges $n + 1$ ticks per bridge to initialize the
   accessed entries of the 3D memoization table `D`.
3. Constant-time Step 3 lookup theorems (`main.tex:588-608`), showing that `S` identifies the 3rd
   and 4th smallest-weight vertices of any cone in $O(1)$ operations.

## Main definitions

- `subOptWeight0`, `branchWeight`: optimal weight of a sub-polygon (0 if `< 3` vertices) and
  total optimal weight of a decomposition branch `B ∈ bstBranches w S hS`.
- `BridgeTableSpec`: specification of the $n \times n$ table `S` mapping each bridge `(u, v)` to
  the unique minimum-weight vertex in `strictArc u v`, and non-bridges to `none`.
- `findBridgesAndTables`: executable clockwise bridge scan in `TimeM ℕ`.

## Main results

- `subOptWeight_triple`: on any 3-vertex subset `{a, b, c}`, `subOptWeight` equals
  `f.val (w a) (w b) (w c)`.
- `bstBranches_card_bounds`, `bstBranches_optimal_recurrence`: every branch decomposes `S` into
  strictly smaller sub-polygons (`3 ≤ S'.card < S.card`), every branch bounds `subOptWeight` from
  above, and at least one branch attains equality.
- `findBridgesAndTables_spec`, `findBridgesAndTables_time_le`: `findBridgesAndTables` satisfies
  `BridgeTableSpec` and runs in at most `2 * n ^ 2` steps.
- `step3_degenerate_third`, `step3_degenerate_fourth_left`, `step3_degenerate_fourth_right`,
  `step3_apex_fourth`: $O(1)$ extraction of 3rd and 4th smallest vertices of any cone via `S`.
-/

public section

namespace Papers.arxiv_2104_01777

open Cslib.Algorithms.Lean

/-! ### Section 1: Triangle Base-Case Weight -/

/-- Symmetry helper: `f.val` is invariant under any permutation of 3 distinct elements. -/
private theorem triangleWeightFn_eq_of_triple {α : Type*} (f : TriangleWeightFn) (g : α → ℝ)
    {x₀ x₁ x₂ a b c : α} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hm0 : x₀ = a ∨ x₀ = b ∨ x₀ = c)
    (hm1 : x₁ = a ∨ x₁ = b ∨ x₁ = c)
    (hm2 : x₂ = a ∨ x₂ = b ∨ x₂ = c) :
    f.val (g x₀) (g x₁) (g x₂) = f.val (g a) (g b) (g c) := by
  rcases hm0 with rfl | rfl | rfl <;>
  rcases hm1 with h1 | h1 | h1 <;>
  rcases hm2 with h2 | h2 | h2
  all_goals first
    | exact absurd h1.symm h01
    | exact absurd h2.symm h02
    | exact absurd (h1.trans h2.symm) h12
    | (subst h1; subst h2; first
        | rfl
        | exact f.symm₂₃ _ _ _
        | exact f.symm₁₂ _ _ _
        | exact f.symm₁₃ _ _ _
        | exact (f.symm_cyc _ _ _).symm
        | exact f.symm_cyc _ _ _)

/-- On a 3-gon, every triangulation has weight `f.val (g 0) (g 1) (g 2)`. -/
theorem optWeight_three (f : TriangleWeightFn) (g : Fin 3 → ℝ) :
    optWeight f g (by omega) = f.val (g 0) (g 1) (g 2) := by
  obtain ⟨T, hT⟩ := exists_isOptimal f g (by omega)
  rw [← (isOptimal_iff_weight_eq f g (by omega) T).mp hT]
  rw [triangulationWeight_eq_sum]
  have htri : T.triangles = {(0, 1, 2)} := by
    ext ⟨a, b, c⟩
    simp only [Triangulation.mem_triangles_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hbc, _, _, _⟩
      have ha : a = 0 := by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      have hb : b = 1 := by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      have hc : c = 2 := by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      exact ⟨ha, hb, hc⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;>
        exact Triangulation.isEdge_iff.mpr (Or.inl (by
          rw [isBoundaryAdj_iff]; first | left; decide | right; decide))
  rw [htri, Finset.sum_singleton]

/-- On any 3-vertex subset `S = {a, b, c}` (`a, b, c` distinct), `subOptWeight f w S` equals
`f.val (w a) (w b) (w c)`. -/
theorem subOptWeight_triple {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) {a b c : Fin n} (hEq : S = {a, b, c}) :
    subOptWeight f w S hS = f.val (w a) (w b) (w c) := by
  have hcard : S.card = 3 := by
    have hle : S.card ≤ 3 := by
      rw [hEq]
      calc ({a, b, c} : Finset (Fin n)).card
          ≤ ({b, c} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c} : Finset (Fin n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    omega
  rw [subOptWeight_eq]
  obtain ⟨T, hT⟩ := exists_isOptimal f (subWeight w S) hS
  rw [← (isOptimal_iff_weight_eq f (subWeight w S) hS T).mp hT, triangulationWeight_eq_sum]
  let i0 : Fin S.card := ⟨0, by omega⟩
  let i1 : Fin S.card := ⟨1, by omega⟩
  let i2 : Fin S.card := ⟨2, by omega⟩
  have htri : T.triangles = {(i0, i1, i2)} := by
    ext ⟨x, y, z⟩
    simp only [Triangulation.mem_triangles_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hyz, _, _, _⟩
      have hx : x.val < y.val := hxy
      have hy : y.val < z.val := hyz
      have hz : z.val < 3 := by omega
      exact ⟨Fin.ext (by dsimp [i0]; omega), Fin.ext (by dsimp [i1]; omega),
        Fin.ext (by dsimp [i2]; omega)⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨Fin.lt_def.mpr (by dsimp [i0, i1]; omega),
        Fin.lt_def.mpr (by dsimp [i1, i2]; omega), ?_, ?_, ?_⟩
      · exact Triangulation.isEdge_iff.mpr (Or.inl (by
          rw [isBoundaryAdj_iff]; left
          rw [cwDist_of_le (Fin.le_def.mpr (by dsimp [i0, i1]; omega))]
          dsimp [i0, i1]))
      · exact Triangulation.isEdge_iff.mpr (Or.inl (by
          rw [isBoundaryAdj_iff]; left
          rw [cwDist_of_le (Fin.le_def.mpr (by dsimp [i1, i2]; omega))]
          dsimp [i1, i2]))
      · exact Triangulation.isEdge_iff.mpr (Or.inl (by
          rw [isBoundaryAdj_iff]; right
          rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by dsimp [i0, i2]; omega))]
          dsimp [i0, i2]; omega))
  rw [htri, Finset.sum_singleton, subWeight_apply, subWeight_apply, subWeight_apply]
  have hmem : ∀ i : Fin S.card, subEmb S i = a ∨ subEmb S i = b ∨ subEmb S i = c := by
    intro i
    have hm : subEmb S i ∈ ({a, b, c} : Finset (Fin n)) := hEq ▸ subEmb_mem S i
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  exact triangleWeightFn_eq_of_triple f w
    ((subEmb S).injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
    ((subEmb S).injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
    ((subEmb S).injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)
    (hmem i0) (hmem i1) (hmem i2)

/-! ### Section 2: Optimality Recurrence of `bstBranches` (`main.tex:360-388`) -/

/-- Optimal weight of a sub-polygon `S`, totalized to `0` when `S.card < 3`. -/
noncomputable def subOptWeight0 {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  if h : 3 ≤ S.card then subOptWeight f w S h else 0

theorem subOptWeight0_eq {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    subOptWeight0 f w S = subOptWeight f w S hS := by
  unfold subOptWeight0; simp [hS]

/-- Total optimal weight of a branch decomposition `B` of a sub-polygon. -/
noncomputable def branchWeight {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (B : List (Finset (Fin n))) : ℝ :=
  (B.map (subOptWeight0 f w)).sum

theorem branchWeight_pair {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (A B : Finset (Fin n)) :
    branchWeight f w [A, B] = subOptWeight0 f w A + subOptWeight0 f w B := by
  unfold branchWeight; simp

theorem branchWeight_triple {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (A B C : Finset (Fin n)) :
    branchWeight f w [A, B, C] =
      subOptWeight0 f w A + subOptWeight0 f w B + subOptWeight0 f w C := by
  unfold branchWeight; simp; ring

/-- Helper for Case C: splitting `S` by two non-crossing chords `(r₁, p)` and `(r₁, q)` with
`InStrictArc r₁ q p`. -/
private theorem caseC_split_bounds {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : 4 ≤ S.card) (r₁ rp rq : Fin S.card)
    (h1p : IsInternalEdge s(r₁, rp)) (h1q : IsInternalEdge s(r₁, rq))
    (harc : InStrictArc (subEmb S r₁) (subEmb S rq) (subEmb S rp)) :
    let v₁ := subEmb S r₁
    let vp := subEmb S rp
    let vq := subEmb S rq
    let S₁ := S ∩ cwArc v₁ vp
    let S₂ := insert v₁ (S ∩ cwArc vp vq)
    let S₃ := S ∩ cwArc vq v₁
    ∃ (h₁ : 3 ≤ S₁.card) (h₂ : 3 ≤ S₂.card) (h₃ : 3 ≤ S₃.card),
      S₁.card < S.card ∧ S₂.card < S.card ∧ S₃.card < S.card ∧
      subOptWeight f w S (by omega) ≤
        subOptWeight f w S₁ h₁ + subOptWeight f w S₂ h₂ + subOptWeight f w S₃ h₃ ∧
      ∀ T : Triangulation S.card,
        f.IsMonotonicOn (Set.range w) → Function.Injective w →
        IsMinVert (subWeight w S) r₁ →
        (IsSecondMinVert (subWeight w S) r₁ rp ∧ IsThirdMinVert (subWeight w S) r₁ rp rq ∨
         IsSecondMinVert (subWeight w S) r₁ rq ∧ IsThirdMinVert (subWeight w S) r₁ rq rp) →
        IsOptimal f (subWeight w S) T →
        subOptWeight f w S₁ h₁ + subOptWeight f w S₂ h₂ + subOptWeight f w S₃ h₃ ≤
          triangulationWeight f (subWeight w S) T := by
  intro v₁ vp vq S₁ S₂ S₃
  change InStrictArc v₁ vq vp at harc
  obtain ⟨h₁, hR_ge3, h₁_lt, hR_lt, hle_first, hsplit_first⟩ :=
    subOptWeight_split_bounds f w S hS r₁ rp h1p
  set SR := S ∩ cwArc vp v₁
  have hv1_ne_vp : v₁ ≠ vp := (subEmb S).injective.ne (isInternalEdge_mk_iff.mp h1p).1
  have hv1_ne_vq : v₁ ≠ vq := (subEmb S).injective.ne (isInternalEdge_mk_iff.mp h1q).1
  have hvp_ne_vq : vp ≠ vq := inStrictArc_ne_right harc
  have hq_in_p1 : InStrictArc vp v₁ vq := by
    have h1 := cwDist_add_of_inStrictArc harc
    have h2 := cwDist_add_symm hv1_ne_vp
    have h3 := cwDist_add_symm hv1_ne_vq
    have hpq_pos : 0 < cwDist vp vq :=
      Nat.pos_of_ne_zero fun h ↦ hvp_ne_vq (cwDist_eq_zero_iff.mp h)
    have hq1_pos : 0 < cwDist vq v₁ :=
      Nat.pos_of_ne_zero fun h ↦ hv1_ne_vq.symm (cwDist_eq_zero_iff.mp h)
    exact inStrictArc_iff.mpr ⟨hpq_pos, by omega⟩
  have h1_mem_SR : v₁ ∈ SR := Finset.mem_inter.mpr ⟨subEmb_mem S r₁, by rw [mem_cwArc]⟩
  have hp_mem_SR : vp ∈ SR := Finset.mem_inter.mpr ⟨subEmb_mem S rp, by
    rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _⟩
  have hq_mem_SR : vq ∈ SR :=
    Finset.mem_inter.mpr ⟨subEmb_mem S rq, mem_cwArc_of_inStrictArc hq_in_p1⟩
  obtain ⟨i₁, hi₁⟩ := subEmb_surj h1_mem_SR
  obtain ⟨ip, hip⟩ := subEmb_surj hp_mem_SR
  obtain ⟨iq, hiq⟩ := subEmb_surj hq_mem_SR
  have hSR_card4 : 4 ≤ SR.card := by
    have h1q_i := isInternalEdge_mk_iff.mp h1q
    let j : Fin S.card := cwShift 1 rq
    have hj_arc : InStrictArc rq r₁ j := by
      rw [inStrictArc_iff, cwDist_cwShift_self rq (by have := cwDist_lt rq r₁; omega)]
      omega
    have hj_arc_n : InStrictArc vq v₁ (subEmb S j) :=
      (inStrictArc_orderEmb (subEmb S) rq r₁ j).mpr hj_arc
    have hj_SR : subEmb S j ∈ SR := Finset.mem_inter.mpr
      ⟨subEmb_mem S j, mem_cwArc_of_inStrictArc (inStrictArc_trans_right hq_in_p1 hj_arc_n)⟩
    have hsub4 : ({v₁, vp, vq, subEmb S j} : Finset (Fin n)) ⊆ SR := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hne_j1 : subEmb S j ≠ v₁ := inStrictArc_ne_right hj_arc_n
    have hne_jq : subEmb S j ≠ vq := inStrictArc_ne_left hj_arc_n
    have hne_jp : subEmb S j ≠ vp := fun h ↦ by
      have hp_in : InStrictArc vq v₁ vp := h ▸ hj_arc_n
      exact not_inStrictArc_of_mem_cwArc hv1_ne_vq (mem_cwArc_of_inStrictArc harc) hp_in
    have h4 : ({v₁, vp, vq, subEmb S j} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hv1_ne_vp, hv1_ne_vq, hne_j1.symm]),
        Finset.card_insert_of_notMem (by simp [hvp_ne_vq, hne_jp.symm]),
        Finset.card_insert_of_notMem (by simp [hne_jq.symm]), Finset.card_singleton]
    exact h4 ▸ Finset.card_le_card hsub4
  have hi1_ne_iq : i₁ ≠ iq := fun h ↦ hv1_ne_vq (by rw [← hi₁, h, hiq])
  have h1q_SR : IsInternalEdge s(i₁, iq) := by
    rw [isInternalEdge_mk_iff]
    have hnot_adj : ¬ IsBoundaryAdj i₁ iq := by
      rw [isBoundaryAdj_subEmb_iff SR i₁ iq hi1_ne_iq, hi₁, hiq]
      rintro (hL | hR)
      · have hmem : vp ∈ SR ∩ strictArc v₁ vq :=
          Finset.mem_inter.mpr ⟨hp_mem_SR, mem_strictArc.mpr harc⟩
        rw [hL] at hmem; exact Finset.notMem_empty _ hmem
      · have h1q_i := isInternalEdge_mk_iff.mp h1q
        let j : Fin S.card := cwShift 1 rq
        have hj_arc : InStrictArc rq r₁ j := by
          rw [inStrictArc_iff, cwDist_cwShift_self rq (by have := cwDist_lt rq r₁; omega)]
          omega
        have hj_arc_n : InStrictArc vq v₁ (subEmb S j) :=
          (inStrictArc_orderEmb (subEmb S) rq r₁ j).mpr hj_arc
        have hj_SR : subEmb S j ∈ SR := Finset.mem_inter.mpr
          ⟨subEmb_mem S j, mem_cwArc_of_inStrictArc (inStrictArc_trans_right hq_in_p1 hj_arc_n)⟩
        have hmem : subEmb S j ∈ SR ∩ strictArc vq v₁ :=
          Finset.mem_inter.mpr ⟨hj_SR, mem_strictArc.mpr hj_arc_n⟩
        rw [hR] at hmem; exact Finset.notMem_empty _ hmem
    have hpos1 : 0 < cwDist i₁ iq := Nat.pos_of_ne_zero fun h ↦ hi1_ne_iq (cwDist_eq_zero_iff.mp h)
    have hpos2 : 0 < cwDist iq i₁ :=
      Nat.pos_of_ne_zero fun h ↦ hi1_ne_iq.symm (cwDist_eq_zero_iff.mp h)
    rw [isBoundaryAdj_iff] at hnot_adj; push Not at hnot_adj
    exact ⟨hi1_ne_iq, by omega, by omega⟩
  obtain ⟨h2', h3', h2_lt, h3_lt, hle_second, hsplit_second⟩ :=
    subOptWeight_split_bounds f w SR hSR_card4 i₁ iq h1q_SR
  have hSR_left : SR ∩ cwArc (subEmb SR i₁) (subEmb SR iq) = S₂ := by
    rw [hi₁, hiq]
    ext x
    simp only [SR, S₂, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hxS, hxp1⟩, hx1q⟩
      by_cases hx1 : x = v₁
      · exact Or.inl hx1
      · right
        refine ⟨hxS, ?_⟩
        rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hq_in_p1 hxp1 with hL | hR
        · exact hL
        · by_cases hxq : x = vq
          · rw [hxq, mem_cwArc]
          · exfalso
            have hx_in := inStrictArc_of_mem_cwArc_ne hR hxq hx1
            exact not_inStrictArc_of_mem_cwArc hv1_ne_vq hx1q hx_in
    · rintro (rfl | ⟨hxS, hxpq⟩)
      · exact ⟨⟨subEmb_mem S r₁, by rw [mem_cwArc]⟩,
          by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _⟩
      · exact ⟨⟨hxS, (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hq_in_p1).symm ▸ hxpq)).1⟩,
          (Finset.mem_inter.mp ((cwArc_inter_cwArc_right harc).symm ▸ hxpq)).1⟩
  have hSR_right : SR ∩ cwArc (subEmb SR iq) (subEmb SR i₁) = S₃ := by
    rw [hi₁, hiq]
    ext x
    simp only [SR, S₃, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hxS, _⟩, hxq1⟩; exact ⟨hxS, hxq1⟩
    · rintro ⟨hxS, hxq1⟩
      exact ⟨⟨hxS, (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hq_in_p1).symm ▸ hxq1)).1⟩, hxq1⟩
  have h₂ : 3 ≤ S₂.card := hSR_left ▸ h2'
  have h₃ : 3 ≤ S₃.card := hSR_right ▸ h3'
  have h2_lt' : S₂.card < S.card := lt_trans (hSR_left ▸ h2_lt) hR_lt
  have h3_lt' : S₃.card < S.card := lt_trans (hSR_right ▸ h3_lt) hR_lt
  have hle_second' : subOptWeight f w SR hR_ge3 ≤
      subOptWeight f w S₂ h₂ + subOptWeight f w S₃ h₃ := by
    simpa only [hSR_left, hSR_right] using hle_second
  refine ⟨h₁, h₂, h₃, h₁_lt, h2_lt', h3_lt', ?_, ?_⟩
  · linarith
  · intro T hf hw hr1 hr23 hopt
    have hfS : f.IsMonotonicOn (Set.range (subWeight w S)) :=
      hf.mono (by rintro _ ⟨i, rfl⟩; exact ⟨subEmb S i, (subWeight_apply w S i).symm⟩)
    have hwS : Function.Injective (subWeight w S) := subWeight_injective hw S
    have h1p_diag : s(r₁, rp) ∈ T.diags := by
      have hth : T.isEdge r₁ rp ∧ T.isEdge r₁ rq := by
        rcases hr23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact theorem_1_1 (by omega) hfS hwS hr1 h2 h3 hopt
        · exact (theorem_1_1 (by omega) hfS hwS hr1 h2 h3 hopt).symm
      rcases Triangulation.isEdge_iff.mp hth.1 with hbd | hd
      · exfalso
        have hi := isInternalEdge_mk_iff.mp h1p
        rw [isBoundaryAdj_iff] at hbd; omega
      · exact hd
    have hT1 := hsplit_first T h1p_diag
    obtain ⟨TR, hTR⟩ := exists_isOptimal f (subWeight w SR) (by omega)
    have hfSR : f.IsMonotonicOn (Set.range (subWeight w SR)) :=
      hf.mono (by rintro _ ⟨i, rfl⟩; exact ⟨subEmb SR i, (subWeight_apply w SR i).symm⟩)
    have hwSR : Function.Injective (subWeight w SR) := subWeight_injective hw SR
    have hSR_sub : SR ⊆ S := Finset.inter_subset_left
    have hi1_min : IsMinVert (subWeight w SR) i₁ := isMinVert_iff.mpr fun x hx ↦ by
      simp only [subWeight_apply, hi₁]
      obtain ⟨j, hj⟩ := subEmb_surj (hSR_sub (subEmb_mem SR x))
      have hj_ne : j ≠ r₁ := fun h ↦ hx ((subEmb SR).injective (by rw [← hj, h, hi₁]))
      have hmin := isMinVert_iff.mp hr1 j hj_ne
      simp only [subWeight_apply] at hmin; rwa [hj] at hmin
    have h1q_TR : s(i₁, iq) ∈ TR.diags := by
      have hEdge : TR.isEdge i₁ iq := by
        rcases hr23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · have hip_sec : IsSecondMinVert (subWeight w SR) i₁ ip :=
            isSecondMinVert_iff.mpr ⟨fun h ↦ hv1_ne_vp (by rw [← hi₁, ← h, hip]), fun x hx1 hxp ↦ by
              simp only [subWeight_apply, hip]
              obtain ⟨j, hj⟩ := subEmb_surj (hSR_sub (subEmb_mem SR x))
              have hj1 : j ≠ r₁ := fun h ↦ hx1 ((subEmb SR).injective (by rw [← hj, h, hi₁]))
              have hjp : j ≠ rp := fun h ↦ hxp ((subEmb SR).injective (by rw [← hj, h, hip]))
              have hsec := (isSecondMinVert_iff.mp h2).2 j hj1 hjp
              simp only [subWeight_apply] at hsec; rwa [hj] at hsec⟩
          have hiq_th : IsThirdMinVert (subWeight w SR) i₁ ip iq :=
            isThirdMinVert_iff.mpr ⟨fun h ↦ hv1_ne_vq (by rw [← hi₁, ← h, hiq]),
              fun h ↦ hvp_ne_vq (by rw [← hip, ← h, hiq]), fun x hx1 hxp hxq ↦ by
              simp only [subWeight_apply, hiq]
              obtain ⟨j, hj⟩ := subEmb_surj (hSR_sub (subEmb_mem SR x))
              have hj1 : j ≠ r₁ := fun h ↦ hx1 ((subEmb SR).injective (by rw [← hj, h, hi₁]))
              have hjp : j ≠ rp := fun h ↦ hxp ((subEmb SR).injective (by rw [← hj, h, hip]))
              have hjq : j ≠ rq := fun h ↦ hxq ((subEmb SR).injective (by rw [← hj, h, hiq]))
              have hth := (isThirdMinVert_iff.mp h3).2.2 j hj1 hjp hjq
              simp only [subWeight_apply] at hth; rwa [hj] at hth⟩
          exact (theorem_1_1 (by omega) hfSR hwSR hi1_min hip_sec hiq_th hTR).2
        · have hiq_sec : IsSecondMinVert (subWeight w SR) i₁ iq :=
            isSecondMinVert_iff.mpr ⟨fun h ↦ hv1_ne_vq (by rw [← hi₁, ← h, hiq]), fun x hx1 hxq ↦ by
              simp only [subWeight_apply, hiq]
              obtain ⟨j, hj⟩ := subEmb_surj (hSR_sub (subEmb_mem SR x))
              have hj1 : j ≠ r₁ := fun h ↦ hx1 ((subEmb SR).injective (by rw [← hj, h, hi₁]))
              have hjq : j ≠ rq := fun h ↦ hxq ((subEmb SR).injective (by rw [← hj, h, hiq]))
              have hsec := (isSecondMinVert_iff.mp h2).2 j hj1 hjq
              simp only [subWeight_apply] at hsec; rwa [hj] at hsec⟩
          have hip_th : IsThirdMinVert (subWeight w SR) i₁ iq ip :=
            isThirdMinVert_iff.mpr ⟨fun h ↦ hv1_ne_vp (by rw [← hi₁, ← h, hip]),
              fun h ↦ hvp_ne_vq.symm (by rw [← hiq, ← h, hip]), fun x hx1 hxq hxp ↦ by
              simp only [subWeight_apply, hip]
              obtain ⟨j, hj⟩ := subEmb_surj (hSR_sub (subEmb_mem SR x))
              have hj1 : j ≠ r₁ := fun h ↦ hx1 ((subEmb SR).injective (by rw [← hj, h, hi₁]))
              have hjq : j ≠ rq := fun h ↦ hxq ((subEmb SR).injective (by rw [← hj, h, hiq]))
              have hjp : j ≠ rp := fun h ↦ hxp ((subEmb SR).injective (by rw [← hj, h, hip]))
              have hth := (isThirdMinVert_iff.mp h3).2.2 j hj1 hjq hjp
              simp only [subWeight_apply] at hth; rwa [hj] at hth⟩
          exact (theorem_1_1 (by omega) hfSR hwSR hi1_min hiq_sec hip_th hTR).1
      rcases Triangulation.isEdge_iff.mp hEdge with hbd | hd
      · exfalso
        have hi := isInternalEdge_mk_iff.mp h1q_SR
        rw [isBoundaryAdj_iff] at hbd; omega
      · exact hd
    have hT2 := hsplit_second TR h1q_TR
    have hTR_eq : triangulationWeight f (subWeight w SR) TR = subOptWeight f w SR hR_ge3 := by
      rw [subOptWeight_eq, (isOptimal_iff_weight_eq f (subWeight w SR) (by omega) TR).mp hTR]
    have hT2' : subOptWeight f w S₂ h₂ + subOptWeight f w S₃ h₃ ≤ subOptWeight f w SR hR_ge3 := by
      rw [← hTR_eq]; simpa only [hSR_left, hSR_right] using hT2
    linarith

/-- Every sub-polygon `S'` appearing in any branch `B ∈ bstBranches w S hS` satisfies
`3 ≤ S'.card` and `S'.card < S.card`. -/
theorem bstBranches_card_bounds {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    (S : Finset (Fin n)) (hS : 4 ≤ S.card) {B : List (Finset (Fin n))}
    (hB : B ∈ bstBranches w S hS) {S' : Finset (Fin n)} (hS' : S' ∈ B) :
    3 ≤ S'.card ∧ S'.card < S.card := by
  let wS := subWeight w S
  have hwS : Function.Injective wS := subWeight_injective hw S
  let r₁ := rankVert wS ⟨0, by omega⟩
  let r₂ := rankVert wS ⟨1, by omega⟩
  let r₃ := rankVert wS ⟨2, by omega⟩
  let r₄ := rankVert wS ⟨3, by omega⟩
  have h12_ne : r₁ ≠ r₂ := (isSecondMinVert_iff.mp (rankVert_isSecondMinVert (by omega) hwS)).1.symm
  have h13_ne : r₁ ≠ r₃ := (isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)).1.symm
  have h23_ne : r₂ ≠ r₃ := (isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)).2.1.symm
  have h14_ne : r₁ ≠ r₄ := (isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS hwS)).1.symm
  have h24_ne : r₂ ≠ r₄ := (isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS hwS)).2.1.symm
  have h34_ne : r₃ ≠ r₄ := (isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS hwS)).2.2.1.symm
  have hmk_int : ∀ a b : Fin S.card, a ≠ b → ¬ IsBoundaryAdj a b → IsInternalEdge s(a, b) := by
    intro a b hab hna
    rw [isInternalEdge_mk_iff]
    have h1 : 0 < cwDist a b := Nat.pos_of_ne_zero fun h ↦ hab (cwDist_eq_zero_iff.mp h)
    have h2 : 0 < cwDist b a := Nat.pos_of_ne_zero fun h ↦ hab.symm (cwDist_eq_zero_iff.mp h)
    rw [isBoundaryAdj_iff] at hna; push Not at hna
    exact ⟨hab, by omega, by omega⟩
  by_cases h12 : IsBoundaryAdj r₁ r₂
  · by_cases h13 : IsBoundaryAdj r₁ r₃
    · rw [bstBranches_caseA w S hS rfl rfl rfl rfl h12 h13] at hB
      have h23_int : IsInternalEdge s(r₂, r₃) := by
        apply hmk_int r₂ r₃ h23_ne
        intro hadj
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h12 with h2 | h2 <;>
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h13 with h3 | h3
        · exact h23_ne (h2.trans h3.symm)
        · have hd := Triangulation.cwDist_prev_next (by omega) r₁
          rw [h2, h3, isBoundaryAdj_iff] at hadj
          have hs := cwDist_add_symm
            (show cwPrev r₁ ≠ cwNext r₁ by rw [← h2, ← h3]; exact h23_ne.symm)
          omega
        · have hd := Triangulation.cwDist_prev_next (by omega) r₁
          rw [h2, h3, isBoundaryAdj_iff] at hadj
          have hs := cwDist_add_symm (show cwPrev r₁ ≠ cwNext r₁ by rw [← h2, ← h3]; exact h23_ne)
          omega
        · exact h23_ne (h2.trans h3.symm)
      have h14_int : IsInternalEdge s(r₁, r₄) := by
        apply hmk_int r₁ r₄ h14_ne
        intro hadj
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h12 with h2 | h2 <;>
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h13 with h3 | h3 <;>
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp hadj with h4 | h4
        · exact h23_ne (h2.trans h3.symm)
        · exact h23_ne (h2.trans h3.symm)
        · exact h24_ne (h2.trans h4.symm)
        · exact h34_ne (h3.trans h4.symm)
        · exact h34_ne (h3.trans h4.symm)
        · exact h24_ne (h2.trans h4.symm)
        · exact h23_ne (h2.trans h3.symm)
        · exact h23_ne (h2.trans h3.symm)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · obtain ⟨h₁, h₂, hlt1, hlt2, _, _⟩ :=
          subOptWeight_split_bounds additiveWeight w S hS r₂ r₃ h23_int
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
        rcases hS' with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      · obtain ⟨h₁, h₂, hlt1, hlt2, _, _⟩ :=
          subOptWeight_split_bounds additiveWeight w S hS r₁ r₄ h14_int
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
        rcases hS' with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    · rw [bstBranches_caseB1 w S hS rfl rfl rfl h12 h13] at hB
      have h13_int : IsInternalEdge s(r₁, r₃) := hmk_int r₁ r₃ h13_ne h13
      obtain ⟨h₁, h₂, hlt1, hlt2, _, _⟩ :=
        subOptWeight_split_bounds additiveWeight w S hS r₁ r₃ h13_int
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      subst hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
      rcases hS' with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  · by_cases h13 : IsBoundaryAdj r₁ r₃
    · rw [bstBranches_caseB2 w S hS rfl rfl rfl h12 h13] at hB
      have h12_int : IsInternalEdge s(r₁, r₂) := hmk_int r₁ r₂ h12_ne h12
      obtain ⟨h₁, h₂, hlt1, hlt2, _, _⟩ :=
        subOptWeight_split_bounds additiveWeight w S hS r₁ r₂ h12_int
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      subst hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
      rcases hS' with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    · have h12_int : IsInternalEdge s(r₁, r₂) := hmk_int r₁ r₂ h12_ne h12
      have h13_int : IsInternalEdge s(r₁, r₃) := hmk_int r₁ r₃ h13_ne h13
      by_cases h23 : InStrictArc (subEmb S r₁) (subEmb S r₃) (subEmb S r₂)
      · rw [(bstBranches_caseC w S hS rfl rfl rfl h12 h13).1 h23] at hB
        obtain ⟨h₁, h₂, h₃, l1, l2, l3, _, _⟩ :=
          caseC_split_bounds additiveWeight w S hS r₁ r₂ r₃ h12_int h13_int h23
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        subst hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
        rcases hS' with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      · rw [(bstBranches_caseC w S hS rfl rfl rfl h12 h13).2 h23] at hB
        have h32 : InStrictArc (subEmb S r₁) (subEmb S r₂) (subEmb S r₃) := by
          have hv12 : subEmb S r₁ ≠ subEmb S r₂ := (subEmb S).injective.ne h12_ne
          have hv13 : subEmb S r₁ ≠ subEmb S r₃ := (subEmb S).injective.ne h13_ne
          have hv23 : subEmb S r₂ ≠ subEmb S r₃ := (subEmb S).injective.ne h23_ne
          rcases mem_cwArc_or_inStrictArc hv12 (subEmb S r₃) with h | h
          · exact inStrictArc_of_mem_cwArc_ne h hv13.symm hv23.symm
          · exfalso; apply h23
            have h1 := cwDist_add_of_inStrictArc h
            have h2 := cwDist_add_symm hv12
            have h3 := cwDist_add_symm hv13
            have h23_pos : 0 < cwDist (subEmb S r₂) (subEmb S r₃) :=
              Nat.pos_of_ne_zero fun h0 ↦ hv23 (cwDist_eq_zero_iff.mp h0)
            have h12_pos : 0 < cwDist (subEmb S r₁) (subEmb S r₂) :=
              Nat.pos_of_ne_zero fun h0 ↦ hv12 (cwDist_eq_zero_iff.mp h0)
            exact inStrictArc_iff.mpr ⟨h12_pos, by omega⟩
        obtain ⟨h₁, h₂, h₃, l1, l2, l3, _, _⟩ :=
          caseC_split_bounds additiveWeight w S hS r₁ r₃ r₂ h13_int h12_int h32
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        subst hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
        rcases hS' with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

/-- **Exact Optimality Recurrence of the Branching Search Tree (`main.tex:360-388`)**:
For any monotonic `f` on `Set.range w`, injective `w`, and sub-polygon `S` with `4 ≤ S.card`:
1. Every branch `B ∈ bstBranches w S hS` has `subOptWeight f w S ≤ branchWeight f w B`;
2. Some branch `B ∈ bstBranches w S hS` attains equality `branchWeight f w B = subOptWeight f w S`.
Thus `subOptWeight f w S` equals the minimum of `branchWeight f w B` over the 1 or 2 branches
`B ∈ bstBranches w S hS`. -/
theorem bstBranches_optimal_recurrence {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w)
    (S : Finset (Fin n)) (hS : 4 ≤ S.card) :
    (∀ B ∈ bstBranches w S hS, subOptWeight f w S (by omega) ≤ branchWeight f w B) ∧
    (∃ B ∈ bstBranches w S hS, branchWeight f w B = subOptWeight f w S (by omega)) := by
  let wS := subWeight w S
  have hwS : Function.Injective wS := subWeight_injective hw S
  have hfS : f.IsMonotonicOn (Set.range wS) :=
    hf.mono (by rintro _ ⟨i, rfl⟩; exact ⟨subEmb S i, (subWeight_apply w S i).symm⟩)
  let r₁ := rankVert wS ⟨0, by omega⟩
  let r₂ := rankVert wS ⟨1, by omega⟩
  let r₃ := rankVert wS ⟨2, by omega⟩
  let r₄ := rankVert wS ⟨3, by omega⟩
  have h12_ne : r₁ ≠ r₂ := (isSecondMinVert_iff.mp (rankVert_isSecondMinVert (by omega) hwS)).1.symm
  have h13_ne : r₁ ≠ r₃ := (isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)).1.symm
  have h23_ne : r₂ ≠ r₃ := (isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hwS)).2.1.symm
  have h14_ne : r₁ ≠ r₄ := (isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS hwS)).1.symm
  have h24_ne : r₂ ≠ r₄ := (isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS hwS)).2.1.symm
  have h34_ne : r₃ ≠ r₄ := (isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS hwS)).2.2.1.symm
  have hmk_int : ∀ a b : Fin S.card, a ≠ b → ¬ IsBoundaryAdj a b → IsInternalEdge s(a, b) := by
    intro a b hab hna
    rw [isInternalEdge_mk_iff]
    have h1 : 0 < cwDist a b := Nat.pos_of_ne_zero fun h ↦ hab (cwDist_eq_zero_iff.mp h)
    have h2 : 0 < cwDist b a := Nat.pos_of_ne_zero fun h ↦ hab.symm (cwDist_eq_zero_iff.mp h)
    rw [isBoundaryAdj_iff] at hna; push Not at hna
    exact ⟨hab, by omega, by omega⟩
  obtain ⟨T, hT⟩ := exists_isOptimal f wS (by omega)
  have hT_wt : triangulationWeight f wS T = subOptWeight f w S (by omega) := by
    rw [subOptWeight_eq, (isOptimal_iff_weight_eq f wS (by omega) T).mp hT]
  by_cases h12 : IsBoundaryAdj r₁ r₂
  · by_cases h13 : IsBoundaryAdj r₁ r₃
    · rw [bstBranches_caseA w S hS rfl rfl rfl rfl h12 h13]
      have h23_int : IsInternalEdge s(r₂, r₃) := by
        apply hmk_int r₂ r₃ h23_ne
        intro hadj
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h12 with h2 | h2 <;>
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h13 with h3 | h3
        · exact h23_ne (h2.trans h3.symm)
        · have hd := Triangulation.cwDist_prev_next (by omega) r₁
          have hs := cwDist_add_symm
            (show cwPrev r₁ ≠ cwNext r₁ by rw [← h2, ← h3]; exact h23_ne.symm)
          rw [h2, h3, isBoundaryAdj_iff] at hadj; omega
        · have hd := Triangulation.cwDist_prev_next (by omega) r₁
          have hs := cwDist_add_symm (show cwPrev r₁ ≠ cwNext r₁ by rw [← h2, ← h3]; exact h23_ne)
          rw [h2, h3, isBoundaryAdj_iff] at hadj; omega
        · exact h23_ne (h2.trans h3.symm)
      have h14_int : IsInternalEdge s(r₁, r₄) := by
        apply hmk_int r₁ r₄ h14_ne
        intro hadj
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h12 with h2 | h2 <;>
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h13 with h3 | h3 <;>
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp hadj with h4 | h4
        · exact h23_ne (h2.trans h3.symm)
        · exact h23_ne (h2.trans h3.symm)
        · exact h24_ne (h2.trans h4.symm)
        · exact h34_ne (h3.trans h4.symm)
        · exact h34_ne (h3.trans h4.symm)
        · exact h24_ne (h2.trans h4.symm)
        · exact h23_ne (h2.trans h3.symm)
        · exact h23_ne (h2.trans h3.symm)
      obtain ⟨h1a, h2a, _, _, hle_a, hsp_a⟩ := subOptWeight_split_bounds f w S hS r₂ r₃ h23_int
      obtain ⟨h1b, h2b, _, _, hle_b, hsp_b⟩ := subOptWeight_split_bounds f w S hS r₁ r₄ h14_int
      have hbw_a : branchWeight f w [S ∩ cwArc (subEmb S r₂) (subEmb S r₃),
          S ∩ cwArc (subEmb S r₃) (subEmb S r₂)] =
          subOptWeight f w _ h1a + subOptWeight f w _ h2a := by
        simp [branchWeight, subOptWeight0_eq f w h1a, subOptWeight0_eq f w h2a]
      have hbw_b : branchWeight f w [S ∩ cwArc (subEmb S r₁) (subEmb S r₄),
          S ∩ cwArc (subEmb S r₄) (subEmb S r₁)] =
          subOptWeight f w _ h1b + subOptWeight f w _ h2b := by
        simp [branchWeight, subOptWeight0_eq f w h1b, subOptWeight0_eq f w h2b]
      constructor
      · intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl
        · rwa [hbw_a]
        · rwa [hbw_b]
      · rcases corollary_1_1_rankVert hS hfS hwS h12 h13 hT with hd23 | hd14
        · refine ⟨_, List.mem_cons_self, ?_⟩
          have h1 := hsp_a T hd23; rw [hT_wt] at h1; linarith
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          have h1 := hsp_b T hd14; rw [hT_wt] at h1; linarith
    · rw [bstBranches_caseB1 w S hS rfl rfl rfl h12 h13]
      have h13_int : IsInternalEdge s(r₁, r₃) := hmk_int r₁ r₃ h13_ne h13
      obtain ⟨h1a, h2a, _, _, hle_a, hsp_a⟩ := subOptWeight_split_bounds f w S hS r₁ r₃ h13_int
      have hbw : branchWeight f w [S ∩ cwArc (subEmb S r₁) (subEmb S r₃),
          S ∩ cwArc (subEmb S r₃) (subEmb S r₁)] =
          subOptWeight f w _ h1a + subOptWeight f w _ h2a := by
        simp [branchWeight, subOptWeight0_eq f w h1a, subOptWeight0_eq f w h2a]
      have hd13 : s(r₁, r₃) ∈ T.diags := by
        have hth := (theorem_1_1_rankVert (by omega) hfS hwS hT).2
        rcases Triangulation.isEdge_iff.mp hth with hbd | hd
        · exact absurd hbd h13
        · exact hd
      constructor
      · intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        subst hB; rwa [hbw]
      · refine ⟨_, List.mem_cons_self, ?_⟩
        have h1 := hsp_a T hd13; rw [hT_wt] at h1; linarith
  · by_cases h13 : IsBoundaryAdj r₁ r₃
    · rw [bstBranches_caseB2 w S hS rfl rfl rfl h12 h13]
      have h12_int : IsInternalEdge s(r₁, r₂) := hmk_int r₁ r₂ h12_ne h12
      obtain ⟨h1a, h2a, _, _, hle_a, hsp_a⟩ := subOptWeight_split_bounds f w S hS r₁ r₂ h12_int
      have hbw : branchWeight f w [S ∩ cwArc (subEmb S r₁) (subEmb S r₂),
          S ∩ cwArc (subEmb S r₂) (subEmb S r₁)] =
          subOptWeight f w _ h1a + subOptWeight f w _ h2a := by
        simp [branchWeight, subOptWeight0_eq f w h1a, subOptWeight0_eq f w h2a]
      have hd12 : s(r₁, r₂) ∈ T.diags := by
        have hth := (theorem_1_1_rankVert (by omega) hfS hwS hT).1
        rcases Triangulation.isEdge_iff.mp hth with hbd | hd
        · exact absurd hbd h12
        · exact hd
      constructor
      · intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        subst hB; rwa [hbw]
      · refine ⟨_, List.mem_cons_self, ?_⟩
        have h1 := hsp_a T hd12; rw [hT_wt] at h1; linarith
    · have h12_int : IsInternalEdge s(r₁, r₂) := hmk_int r₁ r₂ h12_ne h12
      have h13_int : IsInternalEdge s(r₁, r₃) := hmk_int r₁ r₃ h13_ne h13
      by_cases h23 : InStrictArc (subEmb S r₁) (subEmb S r₃) (subEmb S r₂)
      · rw [(bstBranches_caseC w S hS rfl rfl rfl h12 h13).1 h23]
        obtain ⟨h1a, h2a, h3a, _, _, _, hle_a, hsp_a⟩ :=
          caseC_split_bounds f w S hS r₁ r₂ r₃ h12_int h13_int h23
        have hbw : branchWeight f w [S ∩ cwArc (subEmb S r₁) (subEmb S r₂),
            insert (subEmb S r₁) (S ∩ cwArc (subEmb S r₂) (subEmb S r₃)),
            S ∩ cwArc (subEmb S r₃) (subEmb S r₁)] =
            subOptWeight f w _ h1a + subOptWeight f w _ h2a + subOptWeight f w _ h3a := by
          simp only [branchWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            subOptWeight0_eq f w h1a, subOptWeight0_eq f w h2a, subOptWeight0_eq f w h3a, add_zero]
          ring
        constructor
        · intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          subst hB; rwa [hbw]
        · refine ⟨_, List.mem_cons_self, ?_⟩
          have h1 := hsp_a T hf hw (rankVert_isMinVert (by omega) hwS)
            (Or.inl ⟨rankVert_isSecondMinVert (by omega) hwS,
              rankVert_isThirdMinVert (by omega) hwS⟩) hT
          rw [hT_wt] at h1; linarith
      · rw [(bstBranches_caseC w S hS rfl rfl rfl h12 h13).2 h23]
        have h32 : InStrictArc (subEmb S r₁) (subEmb S r₂) (subEmb S r₃) := by
          have hv12 : subEmb S r₁ ≠ subEmb S r₂ := (subEmb S).injective.ne h12_ne
          have hv13 : subEmb S r₁ ≠ subEmb S r₃ := (subEmb S).injective.ne h13_ne
          have hv23 : subEmb S r₂ ≠ subEmb S r₃ := (subEmb S).injective.ne h23_ne
          rcases mem_cwArc_or_inStrictArc hv12 (subEmb S r₃) with h | h
          · exact inStrictArc_of_mem_cwArc_ne h hv13.symm hv23.symm
          · exfalso; apply h23
            have h1 := cwDist_add_of_inStrictArc h
            have h2 := cwDist_add_symm hv12
            have h3 := cwDist_add_symm hv13
            have h23_pos : 0 < cwDist (subEmb S r₂) (subEmb S r₃) :=
              Nat.pos_of_ne_zero fun h0 ↦ hv23 (cwDist_eq_zero_iff.mp h0)
            have h12_pos : 0 < cwDist (subEmb S r₁) (subEmb S r₂) :=
              Nat.pos_of_ne_zero fun h0 ↦ hv12 (cwDist_eq_zero_iff.mp h0)
            exact inStrictArc_iff.mpr ⟨h12_pos, by omega⟩
        obtain ⟨h1a, h2a, h3a, _, _, _, hle_a, hsp_a⟩ :=
          caseC_split_bounds f w S hS r₁ r₃ r₂ h13_int h12_int h32
        have hbw : branchWeight f w [S ∩ cwArc (subEmb S r₁) (subEmb S r₃),
            insert (subEmb S r₁) (S ∩ cwArc (subEmb S r₃) (subEmb S r₂)),
            S ∩ cwArc (subEmb S r₂) (subEmb S r₁)] =
            subOptWeight f w _ h1a + subOptWeight f w _ h2a + subOptWeight f w _ h3a := by
          simp only [branchWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            subOptWeight0_eq f w h1a, subOptWeight0_eq f w h2a, subOptWeight0_eq f w h3a, add_zero]
          ring
        constructor
        · intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          subst hB; rwa [hbw]
        · refine ⟨_, List.mem_cons_self, ?_⟩
          have h1 := hsp_a T hf hw (rankVert_isMinVert (by omega) hwS)
            (Or.inr ⟨rankVert_isSecondMinVert (by omega) hwS,
              rankVert_isThirdMinVert (by omega) hwS⟩) hT
          rw [hT_wt] at h1; linarith

/-! ### Section 3: Clockwise Bridge Scan & Table `S` in $O(n^2)$ Time (`main.tex:565-587`) -/

/-- Specification of the `n × n` bridge table `S`: for every bridge `(u, v)`, `S u v = some x`
where `x` is the unique minimum-weight vertex in `strictArc u v`, else `S u v = none`. -/
def BridgeTableSpec {n : ℕ} (w : Fin n → ℝ) (S : Fin n → Fin n → Option (Fin n)) : Prop :=
  ∀ u v : Fin n,
    (IsBridge w u v → ∃ x : Fin n, S u v = some x ∧ InStrictArc u v x ∧
      ∀ y : Fin n, InStrictArc u v y → y ≠ x → w x < w y) ∧
    (¬ IsBridge w u v → S u v = none)

theorem BridgeTableSpec.of_isBridge {n : ℕ} {w : Fin n → ℝ}
    {S : Fin n → Fin n → Option (Fin n)} (hS : BridgeTableSpec w S) {u v : Fin n}
    (hbr : IsBridge w u v) :
    ∃ x : Fin n, S u v = some x ∧ InStrictArc u v x ∧
      ∀ y : Fin n, InStrictArc u v y → y ≠ x → w x < w y :=
  (hS u v).1 hbr

/-- Inner clockwise scan loop from vertex `u`, stepping `d = start, start + 1, ..., start + rem - 1`
with running interior minimum `s` (`main.tex:569-576`).
Whenever `w v < w s` (`v = cwShift d u`), `(u, v)` is detected as a bridge: `S u v := some s` is
recorded, `n + 1` ticks are charged to initialize `D(u, v, k)` for `k ∈ Option (Fin n)`, and `s` is
updated to `v`. The walk terminates early if `w v < w u`. -/
noncomputable def scanBridgeLoop {n : ℕ} (w : Fin n → ℝ) (u : Fin n) :
    ℕ → ℕ → Fin n → (Fin n → Option (Fin n)) → TimeM ℕ (Fin n → Option (Fin n))
  | 0, _, _, row => pure row
  | rem + 1, d, s, row =>
    let _ : Decidable (w (cwShift d u) < w s) := Classical.propDecidable _
    let _ : Decidable (w (cwShift d u) < w u) := Classical.propDecidable _
    let v := cwShift d u
    do
      TimeM.tick 1
      if w v < w s then
        TimeM.tick (n + 1)
        let row' := fun x ↦ if x = v then some s else row x
        if w v < w u then
          pure row'
        else
          scanBridgeLoop w u rem (d + 1) v row'
      else
        scanBridgeLoop w u rem (d + 1) s row

/-- Clockwise bridge scan starting from a single vertex `u` (`main.tex:569-576`). -/
noncomputable def scanFromVertex {n : ℕ} (w : Fin n → ℝ) (u : Fin n) :
    TimeM ℕ (Fin n → Option (Fin n)) :=
  if _hn : n ≤ 2 then
    pure (fun _ ↦ none)
  else
    let _ : Decidable (w (cwShift 1 u) < w u) := Classical.propDecidable _
    do
      TimeM.tick 1
      if w (cwShift 1 u) < w u then
        pure (fun _ ↦ none)
      else
        scanBridgeLoop w u (n - 2) 2 (cwShift 1 u) (fun _ ↦ none)

/-- Helper scanning vertices `0, 1, ..., k - 1` sequentially in `TimeM ℕ`. -/
noncomputable def scanAllLoop {n : ℕ} (w : Fin n → ℝ) :
    (k : ℕ) → k ≤ n → (Fin n → Fin n → Option (Fin n)) →
    TimeM ℕ (Fin n → Fin n → Option (Fin n))
  | 0, _, S => pure S
  | k + 1, hk, S => do
      let S' ← scanAllLoop w k (by omega) S
      let u : Fin n := ⟨k, by omega⟩
      let row ← scanFromVertex w u
      pure (fun x y ↦ if x = u then row y else S' x y)

/-- Complete $O(n^2)$ preprocessing algorithm (`main.tex:565-576`): scans clockwise from every
vertex `u : Fin n` to find all bridges, populate `S(u, v)`, and charge `n + 1` ticks per bridge
to initialize `D(u, v, k)` for all `k : Option (Fin n)`. -/
noncomputable def findBridgesAndTables {n : ℕ} (w : Fin n → ℝ) :
    TimeM ℕ (Fin n → Fin n → Option (Fin n)) :=
  scanAllLoop w n le_rfl (fun _ _ ↦ none)

/-- Loop invariant for `scanBridgeLoop`: exact bridge detection + exact `S` entries + exact time
bound `rem + (n + 1) * |{(u, v) ∈ bridges w | d ≤ cwDist u v < d + rem}|`. -/
private theorem scanBridgeLoop_spec_and_time {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    (u : Fin n) (rem d : ℕ) (hd_lo : 2 ≤ d) (hd_hi : d + rem ≤ n)
    (s : Fin n) (row : Fin n → Option (Fin n))
    (hs_dist : 1 ≤ cwDist u s ∧ cwDist u s < d)
    (hs_gt_u : w u < w s)
    (hs_min : ∀ j : ℕ, 1 ≤ j → j < d → cwShift j u ≠ s → w s < w (cwShift j u))
    (hrow_lt : ∀ v : Fin n, cwDist u v < d →
      (IsBridge w u v → ∃ x, row v = some x ∧ InStrictArc u v x ∧
        ∀ y, InStrictArc u v y → y ≠ x → w x < w y) ∧
      (¬ IsBridge w u v → row v = none))
    (hrow_ge : ∀ v : Fin n, d ≤ cwDist u v → row v = none) :
    let res := scanBridgeLoop w u rem d s row
    (∀ v : Fin n, cwDist u v < d + rem →
      (IsBridge w u v → ∃ x, res.ret v = some x ∧ InStrictArc u v x ∧
        ∀ y, InStrictArc u v y → y ≠ x → w x < w y) ∧
      (¬ IsBridge w u v → res.ret v = none)) ∧
    (∀ v : Fin n, d + rem ≤ cwDist u v → res.ret v = none) ∧
    res.time ≤ rem + (n + 1) *
      ((bridges w).filter fun p : Fin n × Fin n ↦
        p.1 = u ∧ d ≤ cwDist u p.2 ∧ cwDist u p.2 < d + rem).card := by
  classical
  induction rem generalizing d s row with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro v hv; exact hrow_lt v (by simpa using hv)
    · intro v hv; exact hrow_ge v (by simpa using hv)
    · simp [scanBridgeLoop]
  | succ rem ih =>
    dsimp only [scanBridgeLoop]
    set v := cwShift d u
    have hdv : cwDist u v = d := cwDist_cwShift_self u (by omega)
    have hs_in_uv : InStrictArc u v s := by rw [inStrictArc_iff, hdv]; omega
    have hu_lt_arc : ∀ y : Fin n, InStrictArc u v y → w u < w y := by
      intro y hy
      rw [inStrictArc_iff, hdv] at hy
      by_cases hys : y = s
      · rwa [hys]
      · have hsh : cwShift (cwDist u y) u = y := cwShift_cwDist u y
        have := hs_min (cwDist u y) hy.1 hy.2 (by rwa [hsh])
        rw [hsh] at this; exact lt_trans hs_gt_u this
    have hs_min_arc : ∀ y : Fin n, InStrictArc u v y → y ≠ s → w s < w y := by
      intro y hy hys
      rw [inStrictArc_iff, hdv] at hy
      have hsh : cwShift (cwDist u y) u = y := cwShift_cwDist u y
      have := hs_min (cwDist u y) hy.1 hy.2 (by rwa [hsh])
      rwa [hsh] at this
    have hbr_iff : IsBridge w u v ↔ w v < w s := by
      rw [isBridge_iff]
      constructor
      · intro h; exact (h.2 s hs_in_uv).2
      · intro hvs
        refine ⟨by omega, fun y hy ↦ ⟨hu_lt_arc y hy, ?_⟩⟩
        by_cases hys : y = s
        · rwa [hys]
        · exact lt_trans hvs (hs_min_arc y hy hys)
    let F_all := (bridges w).filter fun p : Fin n × Fin n ↦
      p.1 = u ∧ d ≤ cwDist u p.2 ∧ cwDist u p.2 < d + (rem + 1)
    let F_rest := (bridges w).filter fun p : Fin n × Fin n ↦
      p.1 = u ∧ d + 1 ≤ cwDist u p.2 ∧ cwDist u p.2 < d + 1 + rem
    split_ifs with hvs hvu
    · have hbr_v : IsBridge w u v := hbr_iff.mpr hvs
      have hno_later : ∀ x : Fin n, d < cwDist u x → ¬ IsBridge w u x := by
        intro x hdx hbrx
        have hv_in_ux : InStrictArc u x v := by rw [inStrictArc_iff, hdv]; omega
        have := ((isBridge_iff.mp hbrx).2 v hv_in_ux).1
        linarith
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        by_cases hxv : x = v
        · subst hxv
          refine ⟨fun _ ↦ ⟨s, ?_, hs_in_uv, hs_min_arc⟩, fun h ↦ absurd hbr_v h⟩
          simp [TimeM.ret_bind]
        · have hdx_ne : cwDist u x ≠ d := fun h ↦ hxv (by rw [← cwShift_cwDist u x, h])
          by_cases hdx_lt : cwDist u x < d
          · simpa [TimeM.ret_bind, hxv] using hrow_lt x hdx_lt
          · refine ⟨fun h ↦ absurd h (hno_later x (by omega)), fun _ ↦ ?_⟩
            simp [TimeM.ret_bind, hxv, hrow_ge x (by omega)]
      · intro x hx
        have hxv : x ≠ v := fun h ↦ by rw [h, hdv] at hx; omega
        simp [TimeM.ret_bind, hxv, hrow_ge x (by omega)]
      · have hv_mem : (u, v) ∈ F_all := by
          simp only [F_all, Finset.mem_filter, mem_bridges_iff, hdv]
          exact ⟨hbr_v, trivial, le_rfl, by omega⟩
        have hpos : 1 ≤ F_all.card := Finset.one_le_card.mpr ⟨(u, v), hv_mem⟩
        have hmul : n + 1 ≤ (n + 1) * F_all.card := Nat.le_mul_of_pos_right _ hpos
        change (do TimeM.tick 1; TimeM.tick (n + 1); pure _).time ≤ rem + 1 + (n + 1) * F_all.card
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        omega
    · have hbr_v : IsBridge w u v := hbr_iff.mpr hvs
      have huv_lt : w u < w v := lt_of_le_of_ne (le_of_not_gt hvu) (hw.ne fun h ↦ by
        have := hdv; rw [← h, cwDist_self] at this; omega)
      let row' : Fin n → Option (Fin n) := fun x ↦ if x = v then some s else row x
      have hih := ih (d + 1) (by omega) (by omega) v row'
        ⟨by omega, by omega⟩ huv_lt
        (fun j hj1 hjd hjne ↦ by
          by_cases hjd' : j = d
          · exact absurd (by rw [hjd']) hjne
          · by_cases hjs : cwShift j u = s
            · rwa [hjs]
            · exact lt_trans hvs (hs_min j hj1 (by omega) hjs))
        (fun x hx ↦ by
          by_cases hxv : x = v
          · subst hxv
            exact ⟨fun _ ↦ ⟨s, by simp [row'], hs_in_uv, hs_min_arc⟩, fun h ↦ absurd hbr_v h⟩
          · have hdx_ne : cwDist u x ≠ d := fun h ↦ hxv (by rw [← cwShift_cwDist u x, h])
            simpa [row', hxv] using hrow_lt x (by omega))
        (fun x hx ↦ by
          have hxv : x ≠ v := fun h ↦ by rw [h, hdv] at hx; omega
          simp [row', hxv, hrow_ge x (by omega)])
      have hF_eq : F_all = insert (u, v) F_rest := by
        ext ⟨a, x⟩
        simp only [F_all, F_rest, Finset.mem_insert, Finset.mem_filter, mem_bridges_iff,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hbr, rfl, h1, h2⟩
          by_cases hxv : x = v
          · exact Or.inl ⟨rfl, hxv⟩
          · have hne : cwDist a x ≠ d := fun h ↦ hxv (by rw [← cwShift_cwDist a x, h])
            exact Or.inr ⟨hbr, rfl, by omega, by omega⟩
        · rintro (⟨rfl, rfl⟩ | ⟨hbr, rfl, h1, h2⟩)
          · exact ⟨hbr_v, rfl, by omega, by omega⟩
          · exact ⟨hbr, rfl, by omega, by omega⟩
      have hv_not : (u, v) ∉ F_rest := by
        simp only [F_rest, Finset.mem_filter, hdv]; omega
      have hcard_eq : F_all.card = F_rest.card + 1 := by
        rw [hF_eq, Finset.card_insert_of_notMem hv_not]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simpa [TimeM.ret_bind] using hih.1 x (by omega)
      · intro x hx
        simpa [TimeM.ret_bind] using hih.2.1 x (by omega)
      · have ht : (scanBridgeLoop w u rem (d + 1) v row').time ≤ rem + (n + 1) * F_rest.card :=
          hih.2.2
        change (do TimeM.tick 1; TimeM.tick (n + 1); scanBridgeLoop w u rem (d + 1) v row').time ≤
          rem + 1 + (n + 1) * F_all.card
        rw [hcard_eq, Nat.mul_add, Nat.mul_one]
        simp only [TimeM.time_bind, TimeM.time_tick]
        omega
    · have hnot_br_v : ¬ IsBridge w u v := fun h ↦ hvs (hbr_iff.mp h)
      have hsv_lt : w s < w v := lt_of_le_of_ne (le_of_not_gt hvs) (hw.ne fun h ↦ by
        have := hs_dist.2; rw [h, hdv] at this; omega)
      have hih := ih (d + 1) (by omega) (by omega) s row
        ⟨hs_dist.1, by omega⟩ hs_gt_u
        (fun j hj1 hjd hjne ↦ by
          by_cases hjd' : j = d
          · rwa [hjd']
          · exact hs_min j hj1 (by omega) hjne)
        (fun x hx ↦ by
          by_cases hxv : x = v
          · subst hxv
            exact ⟨fun h ↦ absurd h hnot_br_v, fun _ ↦ hrow_ge v (by omega)⟩
          · have hdx_ne : cwDist u x ≠ d := fun h ↦ hxv (by rw [← cwShift_cwDist u x, h])
            exact hrow_lt x (by omega))
        (fun x hx ↦ hrow_ge x (by omega))
      have hF_eq : F_all = F_rest := by
        ext ⟨a, x⟩
        simp only [F_all, F_rest, Finset.mem_filter, mem_bridges_iff]
        constructor
        · rintro ⟨hbr, rfl, h1, h2⟩
          have hne : cwDist a x ≠ d := fun h ↦ hnot_br_v (by
            have : x = v := by rw [← cwShift_cwDist a x, h]
            rwa [← this])
          exact ⟨hbr, rfl, by omega, by omega⟩
        · rintro ⟨hbr, rfl, h1, h2⟩
          exact ⟨hbr, rfl, by omega, by omega⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x hx; simpa [TimeM.ret_bind] using hih.1 x (by omega)
      · intro x hx; simpa [TimeM.ret_bind] using hih.2.1 x (by omega)
      · have ht : (scanBridgeLoop w u rem (d + 1) s row).time ≤ rem + (n + 1) * F_rest.card :=
          hih.2.2
        change (do TimeM.tick 1; scanBridgeLoop w u rem (d + 1) s row).time ≤
          rem + 1 + (n + 1) * F_all.card
        rw [hF_eq]
        simp only [TimeM.time_bind, TimeM.time_tick]; omega

/-- Correctness and time bound for a single vertex scan `scanFromVertex`. -/
private theorem scanFromVertex_spec_and_time {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    (u : Fin n) :
    let res := scanFromVertex w u
    (∀ v : Fin n,
      (IsBridge w u v → ∃ x : Fin n, res.ret v = some x ∧ InStrictArc u v x ∧
        ∀ y : Fin n, InStrictArc u v y → y ≠ x → w x < w y) ∧
      (¬ IsBridge w u v → res.ret v = none)) ∧
    res.time ≤ n + (n + 1) * ((bridges w).filter fun p : Fin n × Fin n ↦ p.1 = u).card := by
  classical
  unfold scanFromVertex
  split_ifs with hn hlt
  · refine ⟨fun v ↦ ⟨fun hbr ↦ ?_, fun _ ↦ rfl⟩, by simp⟩
    exfalso; have := (isBridge_iff.mp hbr).1; have := cwDist_lt u v; omega
  · have hno : ∀ v : Fin n, ¬ IsBridge w u v := fun v hbr ↦ by
      have h1 := (isBridge_iff.mp hbr).1
      have h1_in : InStrictArc u v (cwShift 1 u) := by
        rw [inStrictArc_iff, cwDist_cwShift_self u (by omega)]; omega
      have := ((isBridge_iff.mp hbr).2 _ h1_in).1; linarith
    refine ⟨fun v ↦ ⟨fun h ↦ absurd h (hno v), fun _ ↦ by simp⟩, ?_⟩
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]; omega
  · have hgt : w u < w (cwShift 1 u) := lt_of_le_of_ne (le_of_not_gt hlt) (hw.ne fun h ↦ by
      have h1 : cwDist u (cwShift 1 u) = 1 := cwDist_cwShift_self u (by omega)
      rw [← h, cwDist_self] at h1; omega)
    have hloop := scanBridgeLoop_spec_and_time hw u (n - 2) 2 (by omega) (by omega)
      (cwShift 1 u) (fun _ ↦ none)
      ⟨by rw [cwDist_cwShift_self u (by omega)], by rw [cwDist_cwShift_self u (by omega)]; omega⟩
      hgt
      (fun j hj1 hj2 hjne ↦ absurd (congrArg (fun k ↦ cwShift k u) (show j = 1 by omega)) hjne)
      (fun v hv ↦ ⟨fun hbr ↦ by have := (isBridge_iff.mp hbr).1; omega, fun _ ↦ rfl⟩)
      (fun _ _ ↦ rfl)
    refine ⟨fun v ↦ ?_, ?_⟩
    · simpa [TimeM.ret_bind] using hloop.1 v (by have := cwDist_lt u v; omega)
    · simp only [TimeM.time_bind, TimeM.time_tick]
      have hsub : ((bridges w).filter fun p : Fin n × Fin n ↦
          p.1 = u ∧ 2 ≤ cwDist u p.2 ∧ cwDist u p.2 < 2 + (n - 2)) ⊆
          ((bridges w).filter fun p : Fin n × Fin n ↦ p.1 = u) := by
        intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
      have hcard := Finset.card_le_card hsub
      have ht := hloop.2.2
      have hmul := Nat.mul_le_mul_left (n + 1) hcard
      omega

private theorem scanAllLoop_spec_and_time {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    (k : ℕ) (hk : k ≤ n) (S₀ : Fin n → Fin n → Option (Fin n)) :
    let res := scanAllLoop w k hk S₀
    (∀ u v : Fin n, u.val < k →
      (IsBridge w u v → ∃ x : Fin n, res.ret u v = some x ∧ InStrictArc u v x ∧
        ∀ y : Fin n, InStrictArc u v y → y ≠ x → w x < w y) ∧
      (¬ IsBridge w u v → res.ret u v = none)) ∧
    res.time ≤ k * n + (n + 1) *
      ((bridges w).filter fun p : Fin n × Fin n ↦ p.1.val < k).card := by
  classical
  induction k with
  | zero =>
    refine ⟨fun u _ hu ↦ by omega, by simp [scanAllLoop]⟩
  | succ k ih =>
    dsimp only [scanAllLoop]
    have hih := ih (by omega)
    let u₀ : Fin n := ⟨k, by omega⟩
    have hrow := scanFromVertex_spec_and_time hw u₀
    refine ⟨fun u v hu ↦ ?_, ?_⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      by_cases hu0 : u = u₀
      · subst hu0; simpa [u₀] using hrow.1 v
      · have hlt : u.val < k := by
          have : u.val ≠ k := fun h ↦ hu0 (Fin.ext h)
          omega
        simpa [u₀, hu0] using hih.1 u v hlt
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have hcard_split :
          ((bridges w).filter fun p : Fin n × Fin n ↦ p.1.val < k + 1).card =
          ((bridges w).filter fun p : Fin n × Fin n ↦ p.1.val < k).card +
          ((bridges w).filter fun p : Fin n × Fin n ↦ p.1 = u₀).card := by
        let A := (bridges w).filter fun p : Fin n × Fin n ↦ p.1.val < k
        let B := (bridges w).filter fun p : Fin n × Fin n ↦ p.1 = u₀
        have hU : ((bridges w).filter fun p : Fin n × Fin n ↦ p.1.val < k + 1) = A ∪ B := by
          ext ⟨x, y⟩
          simp only [A, B, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hbr, hlt⟩
            by_cases hxk : x.val < k
            · exact Or.inl ⟨hbr, hxk⟩
            · exact Or.inr ⟨hbr, Fin.ext (by dsimp [u₀]; omega)⟩
          · rintro (⟨hbr, h1⟩ | ⟨hbr, h1⟩)
            · exact ⟨hbr, by omega⟩
            · exact ⟨hbr, by rw [h1]; dsimp [u₀]; omega⟩
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro ⟨x, y⟩ hxA hxB
          simp only [A, B, Finset.mem_filter] at hxA hxB
          have := congrArg Fin.val hxB.2; dsimp [u₀] at this; omega
        rw [hU, Finset.card_union_of_disjoint hdisj]
      rw [hcard_split, Nat.succ_mul, Nat.mul_add]
      have ht1 := hih.2
      have ht2 := hrow.2
      dsimp only [u₀] at ht2 ⊢; omega

/-- **Correctness of `findBridgesAndTables` (`main.tex:565-576`)**: on any `P(n, w)` with distinct
weights `w`, the returned table `S` satisfies `BridgeTableSpec w S`. -/
theorem findBridgesAndTables_spec {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w) :
    BridgeTableSpec w (findBridgesAndTables w).ret := by
  intro u v
  exact (scanAllLoop_spec_and_time hw n le_rfl (fun _ _ ↦ none)).1 u v u.isLt

/-- **Quadratic Time Bound of `findBridgesAndTables` (`main.tex:565-576`)**: finding all bridges,
populating `S`, and initializing `D(u, v, k)` for every bridge takes at most `2 * n ^ 2` steps. -/
theorem findBridgesAndTables_time_le {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) :
    (findBridgesAndTables w).time ≤ 2 * n ^ 2 := by
  have ht := (scanAllLoop_spec_and_time hw n le_rfl (fun _ _ ↦ none)).2
  have hbridge_card :
      ((bridges w).filter fun p : Fin n × Fin n ↦ p.1.val < n).card ≤ n - 2 := by
    have heq : ((bridges w).filter fun p : Fin n × Fin n ↦ p.1.val < n) = bridges w := by
      ext ⟨u, v⟩; simp
    rw [heq]
    exact card_bridges_le hn hw
  have h1 : (n + 1) * (n - 2) ≤ n * n := by
    have hsub : n - 2 + 2 = n := by omega
    nlinarith
  have hmul := Nat.mul_le_mul_left (n + 1) hbridge_card
  have hsq : n ^ 2 = n * n := sq n
  dsimp only [findBridgesAndTables]
  omega

/-! ### Section 4: Constant-Time Step 3 Lookup via Table `S` (`main.tex:588-608`) -/

/-- Helper: in a degenerate cone `c` (`c.apex = none`) with `w c.u < w c.v`, the two smallest
vertices of `c.subpolygon` are `c.u` and `c.v` (in that order). -/
private theorem rankVert_zero_one_degenerate_lt {n : ℕ} {w : Fin n → ℝ}
    (hw : Function.Injective w) (c : Cone w) (h_apex : c.apex = none)
    (hcard : 4 ≤ c.subpolygon.card) (huv : w c.u < w c.v) :
    subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨0, by omega⟩) = c.u ∧
    subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨1, by omega⟩) = c.v := by
  set P := c.subpolygon
  have hPeq : P = cwArc c.u c.v := c.subpolygon_none h_apex
  have hbr := isBridge_iff.mp c.isBridge
  have huv_ne : c.u ≠ c.v := c.isBridge.ne
  have hwP : Function.Injective (subWeight w P) := subWeight_injective hw P
  obtain ⟨iu, hiu⟩ :=
    subEmb_surj (show c.u ∈ P by rw [hPeq, mem_cwArc, cwDist_self]; exact Nat.zero_le _)
  obtain ⟨iv, hiv⟩ := subEmb_surj (show c.v ∈ P by rw [hPeq, mem_cwArc])
  have h_other : ∀ y ∈ P, y ≠ c.u → y ≠ c.v → InStrictArc c.u c.v y := fun y hy hyu hyv ↦
    inStrictArc_of_mem_cwArc_ne (hPeq ▸ hy) hyu hyv
  have hr0 : rankVert (subWeight w P) ⟨0, by omega⟩ = iu :=
    rankVert_zero_eq_of_isMin (by omega) hwP (isMinVert_iff.mpr fun i hi ↦ by
      simp only [subWeight_apply, hiu]
      have hne_u : subEmb P i ≠ c.u := fun h ↦ hi ((subEmb P).injective (h.trans hiu.symm))
      by_cases hyv : subEmb P i = c.v
      · rwa [hyv]
      · exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_u hyv)).1)
  have hr1 : rankVert (subWeight w P) ⟨1, by omega⟩ = iv :=
    rankVert_one_eq_of_isSecond (by omega) hwP hr0
      (isSecondMinVert_iff.mpr ⟨fun h ↦ huv_ne (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 ↦ by
        simp only [subWeight_apply, hiv]
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi1 ((subEmb P).injective (h.trans hiu.symm))
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi2 ((subEmb P).injective (h.trans hiv.symm))
        exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_u hne_v)).2⟩)
  exact ⟨by rw [hr0, hiu], by rw [hr1, hiv]⟩

/-- Helper: in a degenerate cone `c` (`c.apex = none`) with `w c.v < w c.u`, the two smallest
vertices of `c.subpolygon` are `c.v` and `c.u` (in that order). -/
private theorem rankVert_zero_one_degenerate_gt {n : ℕ} {w : Fin n → ℝ}
    (hw : Function.Injective w) (c : Cone w) (h_apex : c.apex = none)
    (hcard : 4 ≤ c.subpolygon.card) (hvu : w c.v < w c.u) :
    subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨0, by omega⟩) = c.v ∧
    subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨1, by omega⟩) = c.u := by
  set P := c.subpolygon
  have hPeq : P = cwArc c.u c.v := c.subpolygon_none h_apex
  have hbr := isBridge_iff.mp c.isBridge
  have huv_ne : c.u ≠ c.v := c.isBridge.ne
  have hwP : Function.Injective (subWeight w P) := subWeight_injective hw P
  obtain ⟨iu, hiu⟩ :=
    subEmb_surj (show c.u ∈ P by rw [hPeq, mem_cwArc, cwDist_self]; exact Nat.zero_le _)
  obtain ⟨iv, hiv⟩ := subEmb_surj (show c.v ∈ P by rw [hPeq, mem_cwArc])
  have h_other : ∀ y ∈ P, y ≠ c.u → y ≠ c.v → InStrictArc c.u c.v y := fun y hy hyu hyv ↦
    inStrictArc_of_mem_cwArc_ne (hPeq ▸ hy) hyu hyv
  have hr0 : rankVert (subWeight w P) ⟨0, by omega⟩ = iv :=
    rankVert_zero_eq_of_isMin (by omega) hwP (isMinVert_iff.mpr fun i hi ↦ by
      simp only [subWeight_apply, hiv]
      have hne_v : subEmb P i ≠ c.v := fun h ↦ hi ((subEmb P).injective (h.trans hiv.symm))
      by_cases hyu : subEmb P i = c.u
      · rwa [hyu]
      · exact (hbr.2 _ (h_other _ (subEmb_mem P i) hyu hne_v)).2)
  have hr1 : rankVert (subWeight w P) ⟨1, by omega⟩ = iu :=
    rankVert_one_eq_of_isSecond (by omega) hwP hr0
      (isSecondMinVert_iff.mpr ⟨fun h ↦ huv_ne (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 ↦ by
        simp only [subWeight_apply, hiu]
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi1 ((subEmb P).injective (h.trans hiv.symm))
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi2 ((subEmb P).injective (h.trans hiu.symm))
        exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_u hne_v)).1⟩)
  exact ⟨by rw [hr0, hiv], by rw [hr1, hiu]⟩

/-- **Step 3 (`k = 0`, third smallest vertex, `main.tex:596-600`)**: for a degenerate cone `c`
(`c.apex = none`, `4 ≤ c.subpolygon.card`), `S c.u c.v = some v₃` where `v₃` is the 3rd smallest
vertex of `c.subpolygon`. -/
theorem step3_degenerate_third {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    {S : Fin n → Fin n → Option (Fin n)} (hS_spec : BridgeTableSpec w S)
    (c : Cone w) (h_apex : c.apex = none) (hcard : 4 ≤ c.subpolygon.card) :
    S c.u c.v = some (subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨2, by omega⟩)) := by
  obtain ⟨x, hxS, hx_arc, hx_min⟩ := (hS_spec c.u c.v).1 c.isBridge
  rw [hxS]; congr 1
  set P := c.subpolygon
  have hPeq : P = cwArc c.u c.v := c.subpolygon_none h_apex
  have hwP : Function.Injective (subWeight w P) := subWeight_injective hw P
  obtain ⟨ix, hix⟩ := subEmb_surj (hPeq.symm ▸ mem_cwArc_of_inStrictArc hx_arc)
  have h_other : ∀ y ∈ P, y ≠ c.u → y ≠ c.v → InStrictArc c.u c.v y := fun y hy hyu hyv ↦
    inStrictArc_of_mem_cwArc_ne (hPeq ▸ hy) hyu hyv
  rcases lt_or_gt_of_ne (hw.ne c.isBridge.ne) with huv | hvu
  · obtain ⟨h0, h1⟩ := rankVert_zero_one_degenerate_lt hw c h_apex hcard huv
    set r0 := rankVert (subWeight w P) ⟨0, by omega⟩
    set r1 := rankVert (subWeight w P) ⟨1, by omega⟩
    have hr2 : rankVert (subWeight w P) ⟨2, by omega⟩ = ix :=
      rankVert_two_eq_of_isThird (by omega) hwP rfl rfl
        (isThirdMinVert_iff.mpr ⟨fun h ↦ inStrictArc_ne_left hx_arc (by rw [← hix, h, h0]),
          fun h ↦ inStrictArc_ne_right hx_arc (by rw [← hix, h, h1]), fun i hi1 hi2 hi3 ↦ by
          simp only [subWeight_apply, hix]
          have hne_u : subEmb P i ≠ c.u := fun h ↦ hi1 ((subEmb P).injective (h.trans h0.symm))
          have hne_v : subEmb P i ≠ c.v := fun h ↦ hi2 ((subEmb P).injective (h.trans h1.symm))
          have hne_x : subEmb P i ≠ x := fun h ↦ hi3 ((subEmb P).injective (h.trans hix.symm))
          exact hx_min _ (h_other _ (subEmb_mem P i) hne_u hne_v) hne_x⟩)
    rw [hr2, hix]
  · obtain ⟨h0, h1⟩ := rankVert_zero_one_degenerate_gt hw c h_apex hcard hvu
    set r0 := rankVert (subWeight w P) ⟨0, by omega⟩
    set r1 := rankVert (subWeight w P) ⟨1, by omega⟩
    have hr2 : rankVert (subWeight w P) ⟨2, by omega⟩ = ix :=
      rankVert_two_eq_of_isThird (by omega) hwP rfl rfl
        (isThirdMinVert_iff.mpr ⟨fun h ↦ inStrictArc_ne_right hx_arc (by rw [← hix, h, h0]),
          fun h ↦ inStrictArc_ne_left hx_arc (by rw [← hix, h, h1]), fun i hi1 hi2 hi3 ↦ by
          simp only [subWeight_apply, hix]
          have hne_v : subEmb P i ≠ c.v := fun h ↦ hi1 ((subEmb P).injective (h.trans h0.symm))
          have hne_u : subEmb P i ≠ c.u := fun h ↦ hi2 ((subEmb P).injective (h.trans h1.symm))
          have hne_x : subEmb P i ≠ x := fun h ↦ hi3 ((subEmb P).injective (h.trans hix.symm))
          exact hx_min _ (h_other _ (subEmb_mem P i) hne_u hne_v) hne_x⟩)
    rw [hr2, hix]

/-- Uniqueness helper for the 4th smallest vertex. -/
theorem rankVert_three_eq_of_isFourth {m : ℕ} (hm : 4 ≤ m) {g : Fin m → ℝ}
    (hg : Function.Injective g) {a b c d : Fin m} (ha : rankVert g ⟨0, by omega⟩ = a)
    (hb : rankVert g ⟨1, by omega⟩ = b) (hc : rankVert g ⟨2, by omega⟩ = c)
    (hd : IsFourthMinVert g a b c d) :
    rankVert g ⟨3, by omega⟩ = d := by
  by_contra hne
  have h1' := isFourthMinVert_iff.mp (rankVert_isFourthMinVert hm hg)
  rw [ha, hb, hc] at h1'
  have hd' := isFourthMinVert_iff.mp hd
  have h1 := h1'.2.2.2 d hd'.1 hd'.2.1 hd'.2.2.1 (Ne.symm hne)
  have h2 := hd'.2.2.2 (rankVert g ⟨3, by omega⟩) h1'.1 h1'.2.1 h1'.2.2.1 hne
  linarith

/-- **Step 3 (`k = 0`, 4th smallest vertex, `w u < w v`, `v₃ = cwNext u`, `main.tex:601-603`)**:
`(cwNext u, v)` is a bridge and `S (cwNext u) v = some v₄` gives the 4th smallest vertex of `c`. -/
theorem step3_degenerate_fourth_left {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    {S : Fin n → Fin n → Option (Fin n)} (hS_spec : BridgeTableSpec w S)
    (c : Cone w) (h_apex : c.apex = none) (hcard : 4 ≤ c.subpolygon.card)
    (huv : w c.u < w c.v)
    (hv3 : subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨2, by omega⟩) = cwNext c.u) :
    IsBridge w (cwNext c.u) c.v ∧
    S (cwNext c.u) c.v =
      some (subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨3, by omega⟩)) := by
  set P := c.subpolygon
  have hPeq : P = cwArc c.u c.v := c.subpolygon_none h_apex
  have hbr := isBridge_iff.mp c.isBridge
  have hcw_ge3 : 3 ≤ cwDist c.u c.v := by
    have : P.card = cwDist c.u c.v + 1 := by rw [hPeq, card_cwArc]
    omega
  have hn_ge4 : 4 ≤ n := by have := cwDist_lt c.u c.v; omega
  have hS_uv := step3_degenerate_third hw hS_spec c h_apex hcard
  obtain ⟨v₃, hv3_S, hv3_arc, hv3_min⟩ := (hS_spec c.u c.v).1 c.isBridge
  have hv3_eq : v₃ = cwNext c.u := by rw [hv3_S] at hS_uv; exact (Option.some.inj hS_uv).trans hv3
  subst hv3_eq
  have hd_un : cwDist c.u (cwNext c.u) = 1 := cwDist_cwNext (by omega) c.u
  have hsum := cwDist_add_of_inStrictArc hv3_arc
  have hbr_nv : IsBridge w (cwNext c.u) c.v := by
    rw [isBridge_iff]
    refine ⟨by omega, fun y hy ↦ ?_⟩
    have hy_uv := inStrictArc_trans_right hv3_arc hy
    exact ⟨hv3_min y hy_uv (inStrictArc_ne_left hy), (hbr.2 y hy_uv).2⟩
  refine ⟨hbr_nv, ?_⟩
  obtain ⟨x, hxS, hx_arc, hx_min⟩ := (hS_spec (cwNext c.u) c.v).1 hbr_nv
  rw [hxS]; congr 1
  obtain ⟨h0, h1⟩ := rankVert_zero_one_degenerate_lt hw c h_apex hcard huv
  have hx_uv := inStrictArc_trans_right hv3_arc hx_arc
  obtain ⟨ix, hix⟩ := subEmb_surj (hPeq.symm ▸ mem_cwArc_of_inStrictArc hx_uv)
  have hr3 : rankVert (subWeight w P) ⟨3, by omega⟩ = ix :=
    rankVert_three_eq_of_isFourth hcard (subWeight_injective hw P) rfl rfl rfl
      (isFourthMinVert_iff.mpr ⟨fun h ↦ inStrictArc_ne_left hx_uv (by rw [← hix, h, h0]),
        fun h ↦ inStrictArc_ne_right hx_uv (by rw [← hix, h, h1]),
        fun h ↦ inStrictArc_ne_left hx_arc (by rw [← hix, h, hv3]), fun i hi1 hi2 hi3 hi4 ↦ by
        simp only [subWeight_apply, hix]
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi1 ((subEmb P).injective (h.trans h0.symm))
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi2 ((subEmb P).injective (h.trans h1.symm))
        have hne_n : subEmb P i ≠ cwNext c.u :=
          fun h ↦ hi3 ((subEmb P).injective (h.trans hv3.symm))
        have hne_x : subEmb P i ≠ x := fun h ↦ hi4 ((subEmb P).injective (h.trans hix.symm))
        have hy_uv := inStrictArc_of_mem_cwArc_ne (hPeq ▸ subEmb_mem P i) hne_u hne_v
        have hy_gt1 : 1 < cwDist c.u (subEmb P i) := by
          have hpos := (inStrictArc_iff.mp hy_uv).1
          have hne1 : cwDist c.u (subEmb P i) ≠ 1 := fun h ↦ hne_n (by
            rw [← cwShift_cwDist c.u (subEmb P i), h, ← hd_un, cwShift_cwDist])
          omega
        exact hx_min _ (inStrictArc_right_of_lt_cwDist hv3_arc hy_uv (by omega)) hne_x⟩)
  rw [hr3, hix]

/-- **Step 3 (`k = 0`, symmetric case `w v < w u` and `v₃ = cwPrev v`, `main.tex:596-603`)**:
`(u, cwPrev v)` is a bridge and `S u (cwPrev v) = some v₄` gives the 4th smallest vertex of `c`. -/
theorem step3_degenerate_fourth_right {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    {S : Fin n → Fin n → Option (Fin n)} (hS_spec : BridgeTableSpec w S)
    (c : Cone w) (h_apex : c.apex = none) (hcard : 4 ≤ c.subpolygon.card)
    (hvu : w c.v < w c.u)
    (hv3 : subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨2, by omega⟩) = cwPrev c.v) :
    IsBridge w c.u (cwPrev c.v) ∧
    S c.u (cwPrev c.v) =
      some (subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨3, by omega⟩)) := by
  set P := c.subpolygon
  have hPeq : P = cwArc c.u c.v := c.subpolygon_none h_apex
  have hbr := isBridge_iff.mp c.isBridge
  have hcw_ge3 : 3 ≤ cwDist c.u c.v := by
    have : P.card = cwDist c.u c.v + 1 := by rw [hPeq, card_cwArc]
    omega
  have hn_ge4 : 4 ≤ n := by have := cwDist_lt c.u c.v; omega
  have hS_uv := step3_degenerate_third hw hS_spec c h_apex hcard
  obtain ⟨v₃, hv3_S, hv3_arc, hv3_min⟩ := (hS_spec c.u c.v).1 c.isBridge
  have hv3_eq : v₃ = cwPrev c.v := by rw [hv3_S] at hS_uv; exact (Option.some.inj hS_uv).trans hv3
  subst hv3_eq
  have hd_pv : cwDist (cwPrev c.v) c.v = 1 := cwDist_cwPrev_self (by omega) c.v
  have hsum := cwDist_add_of_inStrictArc hv3_arc
  have hbr_up : IsBridge w c.u (cwPrev c.v) := by
    rw [isBridge_iff]
    refine ⟨by omega, fun y hy ↦ ?_⟩
    have hy_uv := inStrictArc_trans_left hv3_arc hy
    exact ⟨(hbr.2 y hy_uv).1, hv3_min y hy_uv (inStrictArc_ne_right hy)⟩
  refine ⟨hbr_up, ?_⟩
  obtain ⟨x, hxS, hx_arc, hx_min⟩ := (hS_spec c.u (cwPrev c.v)).1 hbr_up
  rw [hxS]; congr 1
  obtain ⟨h0, h1⟩ := rankVert_zero_one_degenerate_gt hw c h_apex hcard hvu
  have hx_uv := inStrictArc_trans_left hv3_arc hx_arc
  obtain ⟨ix, hix⟩ := subEmb_surj (hPeq.symm ▸ mem_cwArc_of_inStrictArc hx_uv)
  have hr3 : rankVert (subWeight w P) ⟨3, by omega⟩ = ix :=
    rankVert_three_eq_of_isFourth hcard (subWeight_injective hw P) rfl rfl rfl
      (isFourthMinVert_iff.mpr ⟨fun h ↦ inStrictArc_ne_right hx_uv (by rw [← hix, h, h0]),
        fun h ↦ inStrictArc_ne_left hx_uv (by rw [← hix, h, h1]),
        fun h ↦ inStrictArc_ne_right hx_arc (by rw [← hix, h, hv3]), fun i hi1 hi2 hi3 hi4 ↦ by
        simp only [subWeight_apply, hix]
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi1 ((subEmb P).injective (h.trans h0.symm))
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi2 ((subEmb P).injective (h.trans h1.symm))
        have hne_p : subEmb P i ≠ cwPrev c.v :=
          fun h ↦ hi3 ((subEmb P).injective (h.trans hv3.symm))
        have hne_x : subEmb P i ≠ x := fun h ↦ hi4 ((subEmb P).injective (h.trans hix.symm))
        have hy_uv := inStrictArc_of_mem_cwArc_ne (hPeq ▸ subEmb_mem P i) hne_u hne_v
        have hy_sum := cwDist_add_of_inStrictArc hy_uv
        have hy_v_pos : 0 < cwDist (subEmb P i) c.v :=
          Nat.pos_of_ne_zero fun h ↦ hne_v (cwDist_eq_zero_iff.mp h)
        have hne1 : cwDist (subEmb P i) c.v ≠ 1 := fun h ↦ hne_p (by
          have h1 := cwDist_add_symm hne_v
          have h2 := cwDist_add_symm (inStrictArc_ne_right hv3_arc)
          have : cwDist c.v (subEmb P i) = cwDist c.v (cwPrev c.v) := by omega
          rw [← cwShift_cwDist c.v (subEmb P i), this, cwShift_cwDist])
        exact hx_min _ (inStrictArc_iff.mpr ⟨(inStrictArc_iff.mp hy_uv).1, by omega⟩) hne_x⟩)
  rw [hr3, hix]

/-- **Step 3 (`k > 0`, apex cone, `main.tex:605-608`)**: for any apex cone `c` (`c.apex = some z`),
`S c.u c.v = some v₄` where `v₄` is the 4th smallest vertex of `c.subpolygon`. -/
theorem step3_apex_fourth {n : ℕ} {w : Fin n → ℝ} (hw : Function.Injective w)
    {S : Fin n → Fin n → Option (Fin n)} (hS_spec : BridgeTableSpec w S)
    (c : Cone w) {z : Fin n} (h_apex : c.apex = some z) (hcard : 4 ≤ c.subpolygon.card) :
    S c.u c.v = some (subEmb c.subpolygon (rankVert (subWeight w c.subpolygon) ⟨3, by omega⟩)) := by
  obtain ⟨x, hxS, hx_arc, hx_min⟩ := (hS_spec c.u c.v).1 c.isBridge
  rw [hxS]; congr 1
  set P := c.subpolygon
  have hPeq : P = insert z (cwArc c.u c.v) := c.subpolygon_some h_apex
  obtain ⟨hz_arc, hzu, hzv⟩ := c.apex_valid z h_apex
  have huv_ne : c.u ≠ c.v := c.isBridge.ne
  have hbr := isBridge_iff.mp c.isBridge
  have hz_not : z ∉ cwArc c.u c.v := not_mem_cwArc_of_inStrictArc huv_ne hz_arc
  have hwP : Function.Injective (subWeight w P) := subWeight_injective hw P
  obtain ⟨iz, hiz⟩ := subEmb_surj (hPeq.symm ▸ Finset.mem_insert_self z _)
  obtain ⟨iu, hiu⟩ := subEmb_surj (hPeq.symm ▸ Finset.mem_insert_of_mem
    (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _))
  obtain ⟨iv, hiv⟩ := subEmb_surj (hPeq.symm ▸ Finset.mem_insert_of_mem (by rw [mem_cwArc]))
  obtain ⟨ix, hix⟩ := subEmb_surj
    (hPeq.symm ▸ Finset.mem_insert_of_mem (mem_cwArc_of_inStrictArc hx_arc))
  have h_other : ∀ y ∈ P, y ≠ z → y ≠ c.u → y ≠ c.v → InStrictArc c.u c.v y :=
    fun y hy hyz hyu hyv ↦
    inStrictArc_of_mem_cwArc_ne ((Finset.mem_insert.mp (hPeq ▸ hy)).resolve_left hyz) hyu hyv
  have hr0 : rankVert (subWeight w P) ⟨0, by omega⟩ = iz :=
    rankVert_zero_eq_of_isMin (by omega) hwP (isMinVert_iff.mpr fun i hi ↦ by
      simp only [subWeight_apply, hiz]
      have hne_z : subEmb P i ≠ z := fun h ↦ hi ((subEmb P).injective (h.trans hiz.symm))
      by_cases hyu : subEmb P i = c.u
      · rwa [hyu]
      · by_cases hyv : subEmb P i = c.v
        · rwa [hyv]
        · exact lt_trans hzu (hbr.2 _ (h_other _ (subEmb_mem P i) hne_z hyu hyv)).1)
  have hne_xz : x ≠ z := fun h ↦ hz_not (h ▸ mem_cwArc_of_inStrictArc hx_arc)
  rcases lt_or_gt_of_ne (hw.ne huv_ne) with huv | hvu
  · have hr1 : rankVert (subWeight w P) ⟨1, by omega⟩ = iu :=
      rankVert_one_eq_of_isSecond (by omega) hwP hr0 (isSecondMinVert_iff.mpr ⟨fun h ↦ hz_not (by
        have : c.u = z := by rw [← hiu, h, hiz]
        rw [← this, mem_cwArc, cwDist_self]; exact Nat.zero_le _), fun i hi1 hi2 ↦ by
        simp only [subWeight_apply, hiu]
        have hne_z : subEmb P i ≠ z := fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi2 ((subEmb P).injective (h.trans hiu.symm))
        by_cases hyv : subEmb P i = c.v
        · rwa [hyv]
        · exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_z hne_u hyv)).1⟩)
    have hr2 : rankVert (subWeight w P) ⟨2, by omega⟩ = iv :=
      rankVert_two_eq_of_isThird (by omega) hwP hr0 hr1 (isThirdMinVert_iff.mpr ⟨fun h ↦ hz_not (by
        have : c.v = z := by rw [← hiv, h, hiz]
        rw [← this, mem_cwArc]),
        fun h ↦ huv_ne (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 hi3 ↦ by
        simp only [subWeight_apply, hiv]
        have hne_z : subEmb P i ≠ z := fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi2 ((subEmb P).injective (h.trans hiu.symm))
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi3 ((subEmb P).injective (h.trans hiv.symm))
        exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_z hne_u hne_v)).2⟩)
    have hr3 : rankVert (subWeight w P) ⟨3, by omega⟩ = ix :=
      rankVert_three_eq_of_isFourth hcard hwP hr0 hr1 hr2 (isFourthMinVert_iff.mpr
        ⟨fun h ↦ hne_xz (by rw [← hix, h, hiz]),
         fun h ↦ inStrictArc_ne_left hx_arc (by rw [← hix, h, hiu]),
         fun h ↦ inStrictArc_ne_right hx_arc (by rw [← hix, h, hiv]), fun i hi1 hi2 hi3 hi4 ↦ by
        simp only [subWeight_apply, hix]
        have hne_z : subEmb P i ≠ z := fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi2 ((subEmb P).injective (h.trans hiu.symm))
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi3 ((subEmb P).injective (h.trans hiv.symm))
        have hne_x : subEmb P i ≠ x := fun h ↦ hi4 ((subEmb P).injective (h.trans hix.symm))
        exact hx_min _ (h_other _ (subEmb_mem P i) hne_z hne_u hne_v) hne_x⟩)
    rw [hr3, hix]
  · have hr1 : rankVert (subWeight w P) ⟨1, by omega⟩ = iv :=
      rankVert_one_eq_of_isSecond (by omega) hwP hr0 (isSecondMinVert_iff.mpr ⟨fun h ↦ hz_not (by
        have : c.v = z := by rw [← hiv, h, hiz]
        rw [← this, mem_cwArc]), fun i hi1 hi2 ↦ by
        simp only [subWeight_apply, hiv]
        have hne_z : subEmb P i ≠ z := fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi2 ((subEmb P).injective (h.trans hiv.symm))
        by_cases hyu : subEmb P i = c.u
        · rwa [hyu]
        · exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_z hyu hne_v)).2⟩)
    have hr2 : rankVert (subWeight w P) ⟨2, by omega⟩ = iu :=
      rankVert_two_eq_of_isThird (by omega) hwP hr0 hr1 (isThirdMinVert_iff.mpr ⟨fun h ↦ hz_not (by
        have : c.u = z := by rw [← hiu, h, hiz]
        rw [← this, mem_cwArc, cwDist_self]; exact Nat.zero_le _),
        fun h ↦ huv_ne (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 hi3 ↦ by
        simp only [subWeight_apply, hiu]
        have hne_z : subEmb P i ≠ z := fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi2 ((subEmb P).injective (h.trans hiv.symm))
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi3 ((subEmb P).injective (h.trans hiu.symm))
        exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_z hne_u hne_v)).1⟩)
    have hr3 : rankVert (subWeight w P) ⟨3, by omega⟩ = ix :=
      rankVert_three_eq_of_isFourth hcard hwP hr0 hr1 hr2 (isFourthMinVert_iff.mpr
        ⟨fun h ↦ hne_xz (by rw [← hix, h, hiz]),
         fun h ↦ inStrictArc_ne_right hx_arc (by rw [← hix, h, hiv]),
         fun h ↦ inStrictArc_ne_left hx_arc (by rw [← hix, h, hiu]), fun i hi1 hi2 hi3 hi4 ↦ by
        simp only [subWeight_apply, hix]
        have hne_z : subEmb P i ≠ z := fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
        have hne_v : subEmb P i ≠ c.v := fun h ↦ hi2 ((subEmb P).injective (h.trans hiv.symm))
        have hne_u : subEmb P i ≠ c.u := fun h ↦ hi3 ((subEmb P).injective (h.trans hiu.symm))
        have hne_x : subEmb P i ≠ x := fun h ↦ hi4 ((subEmb P).injective (h.trans hix.symm))
        exact hx_min _ (h_other _ (subEmb_mem P i) hne_z hne_u hne_v) hne_x⟩)
    rw [hr3, hix]

end Papers.arxiv_2104_01777
