/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Guanyang Wang, Jun Yan, "On the
   minimax spherical designs", arXiv:2102.04599, https://arxiv.org/abs/2102.04599, DOI:
   https://doi.org/10.1002/rsa.21087. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04599.Case3Exclusions
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Minimax Spherical Designs: Case 3 Classification ($n = 4, p = 3$) and Exact Designs

Classification of the remaining Case-2 branch of local minima on $(S^2)^4$ into triangular-pyramid
configurations, the full Case-3 theorem ($\mathcal{E}_{4,3} = \sqrt{5}$ with global minimizers of
triangular-pyramid type), and the combined summary theorem for all known exact minimax spherical
designs.

## Main declarations

- `Papers.«arxiv-2102.04599».isCubeType_or_isTriangularPyramidType_of_isLocalMin`: classification of
  non-degenerate local minima of `discreteEnergySq` on $(S^2)^4$ as cube type or triangular
  pyramid type (`prop: case3`).
- `Papers.«arxiv-2102.04599».five_le_discreteEnergySq_fin_four_three`,
  `Papers.«arxiv-2102.04599».discreteEnergySq_eq_five_iff_isTriangularPyramidType`,
  `Papers.«arxiv-2102.04599».minimalEnergy_four_three`,
  `Papers.«arxiv-2102.04599».isMinimaxSphericalDesign_four_three_iff`: global optimality of
  triangular-pyramid configurations in $(S^2)^4$ with $\mathcal{E}_{4,3} = \sqrt{5}$.
- `Papers.«arxiv-2102.04599».exact_minimax_spherical_designs`: combined classification of exact
  minimax spherical designs (`thm: exact design`).

## Source correspondence

References `journal_submission.tex` (`arXiv:2102.04599`):
- Section 2.3 (`\label{prop: case3}`, lines 767–945):
  `isCubeType_or_isTriangularPyramidType_of_isLocalMin`,
  `five_le_discreteEnergySq_fin_four_three`,
  `discreteEnergySq_eq_five_iff_isTriangularPyramidType`, `minimalEnergy_four_three`,
  `isMinimaxSphericalDesign_four_three_iff`.
- Section 2.3 (`\label{thm: exact design}`, lines 948–960): `exact_minimax_spherical_designs`.

## Formalization notes

See `README.md#formalization-notes`: `thm: exact design` (line 955) writes
$\mathcal{E}_{3,4} = \sqrt{5}$ instead of $\mathcal{E}_{4,3} = \sqrt{5}$ (for $n = 3, p = 4$,
Proposition `prop:case1` gives $\mathcal{E}_{3,4} = \sqrt{3}$); formalized here with the repaired
$n = 4, p = 3$ indices matching the stated $p = 3, n = 4$ case.
-/

public section

noncomputable section

open Metric
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2102_04599

private lemma s1111_def : s1111 = sign4 true true true true := rfl
private lemma s11mm_def : s11mm = sign4 true true false false := rfl
private lemma s1m1m_def : s1m1m = sign4 true false true false := rfl
private lemma s1mm1_def : s1mm1 = sign4 true false false true := rfl
private lemma s1mmm_def : s1mmm = sign4 true false false false := rfl
private lemma s1m11_def : s1m11 = sign4 true false true true := rfl
private lemma s11m1_def : s11m1 = sign4 true true false true := rfl
private lemma s111m_def : s111m = sign4 true true true false := rfl

/-! ### Exclusion of Incompatible Cardinality-4 Case-2 Branch (`{s1111, s11mm, s1mmm, s1m1m}`) -/

private lemma not_card_four_s1m1m_descent {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    {M : Finset (SignVec 4)} (hM : IsHalfMaxSignSet v M)
    (hall_mem : ∀ γ : M, γ.1 = s1111 ∨ γ.1 = s11mm ∨ γ.1 = s1mmm ∨ γ.1 = s1m1m)
    {r : ℝ} (hr_sq : r ^ 2 - r - 3 = 0) (hr_le : r ≤ 0)
    (hv0_eq : (v 0).1 = (v 1).1 + (v 2).1 + r • (v 3).1)
    (hg01_val : ⟪(v 0).1, (v 1).1⟫_ℝ = -r / 6) (hg02_val : ⟪(v 0).1, (v 2).1⟫_ℝ = -r / 6)
    (hg03_val : ⟪(v 0).1, (v 3).1⟫_ℝ = r / 3) (hg12_val : ⟪(v 1).1, (v 2).1⟫_ℝ = r / 6)
    (hg13_val : ⟪(v 1).1, (v 3).1⟫_ℝ = -r / 3) (hg23_val : ⟪(v 2).1, (v 3).1⟫_ℝ = -r / 3) :
    False := by
  have hg10 : ⟪(v 1).1, (v 0).1⟫_ℝ = -r / 6 := (real_inner_comm (v 0).1 (v 1).1).trans hg01_val
  have hg20 : ⟪(v 2).1, (v 0).1⟫_ℝ = -r / 6 := (real_inner_comm (v 0).1 (v 2).1).trans hg02_val
  have hg30 : ⟪(v 3).1, (v 0).1⟫_ℝ = r / 3 := (real_inner_comm (v 0).1 (v 3).1).trans hg03_val
  have hg21 : ⟪(v 2).1, (v 1).1⟫_ℝ = r / 6 := (real_inner_comm (v 1).1 (v 2).1).trans hg12_val
  have hg31 : ⟪(v 3).1, (v 1).1⟫_ℝ = -r / 3 := (real_inner_comm (v 1).1 (v 3).1).trans hg13_val
  have hg32 : ⟪(v 3).1, (v 2).1⟫_ℝ = -r / 3 := (real_inner_comm (v 2).1 (v 3).1).trans hg23_val
  let tVec : Fin 4 → EuclideanSpace ℝ (Fin 3)
    | 0 => 0
    | 1 => -(v 1).1 - (2 : ℝ) • (v 2).1 - r • (v 3).1
    | 2 => (-2 : ℝ) • (v 1).1 - (v 2).1 - r • (v 3).1
    | 3 => (3 : ℝ) • (v 1).1 + (3 : ℝ) • (v 2).1 + (2 * r) • (v 3).1
  have htV0 : tVec 0 = 0 := rfl
  have htV1 : tVec 1 = -(v 1).1 - (2 : ℝ) • (v 2).1 - r • (v 3).1 := rfl
  have htV2 : tVec 2 = (-2 : ℝ) • (v 1).1 - (v 2).1 - r • (v 3).1 := rfl
  have htV3 : tVec 3 = (3 : ℝ) • (v 1).1 + (3 : ℝ) • (v 2).1 + (2 * r) • (v 3).1 := rfl
  let t : ∀ i : Fin 4, ambientTangent (v i) := fun i ↦ ⟨tVec i, by
    rw [mem_ambientTangent_iff]
    fin_cases i
    · change ⟪(v 0).1, tVec 0⟫_ℝ = 0; rw [htV0, inner_zero_right]
    · change ⟪(v 1).1, tVec 1⟫_ℝ = 0
      rw [htV1, inner_sub_right, inner_sub_right, inner_neg_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v 1), one_pow,
        hg12_val, hg13_val]
      linear_combination hr_sq / 3
    · change ⟪(v 2).1, tVec 2⟫_ℝ = 0
      rw [htV2, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v 2), one_pow, hg21, hg23_val]
      linear_combination hr_sq / 3
    · change ⟪(v 3).1, tVec 3⟫_ℝ = 0
      rw [htV3, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v 3), one_pow,
        hg31, hg32]
      linarith⟩
  have hV_1111 :
      signedSum v s1111 = (2 : ℝ) • (v 1).1 + (2 : ℝ) • (v 2).1 + (r + 1) • (v 3).1 := by
    rw [signedSum_def, Fin.sum_univ_four, hv0_eq]
    simp only [s1111_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, one_smul]
    module
  have hV_11mm : signedSum v s11mm = (2 : ℝ) • (v 1).1 + (r - 1) • (v 3).1 := by
    rw [signedSum_def, Fin.sum_univ_four, hv0_eq]
    simp only [s11mm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false,
      one_smul, neg_one_smul]
    module
  have hV_1mmm : signedSum v s1mmm = (r - 1) • (v 3).1 := by
    rw [signedSum_def, Fin.sum_univ_four, hv0_eq]
    simp only [s1mmm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false,
      one_smul, neg_one_smul]
    module
  have hV_1m1m : signedSum v s1m1m = (2 : ℝ) • (v 2).1 + (r - 1) • (v 3).1 := by
    rw [signedSum_def, Fin.sum_univ_four, hv0_eq]
    simp only [s1m1m_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false,
      one_smul, neg_one_smul]
    module
  have hT_sum : ∀ α : SignVec 4, ∑ j : Fin 4, α.1 j • (t j).1 =
      (-α.1 1 - 2 * α.1 2 + 3 * α.1 3) • (v 1).1 +
        (-2 * α.1 1 - α.1 2 + 3 * α.1 3) • (v 2).1 +
        (-r * α.1 1 - r * α.1 2 + 2 * r * α.1 3) • (v 3).1 := fun α ↦ by
    rw [Fin.sum_univ_four]
    change α.1 0 • tVec 0 + α.1 1 • tVec 1 + α.1 2 • tVec 2 + α.1 3 • tVec 3 = _
    rw [htV0, htV1, htV2, htV3]
    module
  have hv_self : ∀ i : Fin 4, ⟪(v i).1, (v i).1⟫_ℝ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  refine not_isLocalMin_of_second_order_descent hM t ?_ ?_ hv
  · intro ⟨α, hα⟩
    rw [hT_sum α]
    rcases hall_mem ⟨α, hα⟩ with rfl | rfl | rfl | rfl
    · rw [hV_1111]
      simp only [s1111_def, sign4_one, sign4_two, sign4_three, sgn4_true, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv_self,
        hg12_val, hg13_val, hg23_val, hg21, hg31, hg32]
      ring
    · rw [hV_11mm]
      simp only [s11mm_def, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hv_self, hg12_val, hg13_val, hg31, hg32]
      linear_combination (4 / 3 : ℝ) * hr_sq
    · rw [hV_1mmm]
      simp only [s1mmm_def, sign4_one, sign4_two, sign4_three, sgn4_false, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv_self, hg31, hg32]
      ring
    · rw [hV_1m1m]
      simp only [s1m1m_def, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hv_self, hg23_val, hg21, hg31, hg32]
      linear_combination (4 / 3 : ℝ) * hr_sq
  · intro ⟨α, hα⟩
    have ht0_norm : ‖(t 0).1‖ ^ 2 = 0 := by
      change ‖tVec 0‖ ^ 2 = 0; rw [htV0, norm_zero]; norm_num
    have ht1_norm : ‖(t 1).1‖ ^ 2 = 2 - r / 3 := by
      change ‖tVec 1‖ ^ 2 = 2 - r / 3
      rw [← real_inner_self_eq_norm_sq, htV1]
      simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv_self, hg12_val, hg13_val,
        hg23_val, hg21, hg31, hg32]
      linear_combination -hr_sq
    have ht2_norm : ‖(t 2).1‖ ^ 2 = 2 - r / 3 := by
      change ‖tVec 2‖ ^ 2 = 2 - r / 3
      rw [← real_inner_self_eq_norm_sq, htV2]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hv_self, hg12_val, hg13_val, hg23_val, hg21, hg31, hg32]
      linear_combination -hr_sq
    have ht3_norm : ‖(t 3).1‖ ^ 2 = 6 - r := by
      change ‖tVec 3‖ ^ 2 = 6 - r
      rw [← real_inner_self_eq_norm_sq, htV3]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hv_self, hg12_val, hg13_val, hg23_val, hg21, hg31, hg32]
      linear_combination -4 * hr_sq
    have hW_eval : ∀ j : Fin 4, ⟪signedSum v α, (v j).1⟫_ℝ =
        (α.1 0 * ⟪(v 0).1, (v j).1⟫_ℝ + α.1 1 * ⟪(v 1).1, (v j).1⟫_ℝ +
          α.1 2 * ⟪(v 2).1, (v j).1⟫_ℝ + α.1 3 * ⟪(v 3).1, (v j).1⟫_ℝ) := fun j ↦ by
      rw [signedSum_def, Fin.sum_univ_four]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [hT_sum α, Fin.sum_univ_four, ht0_norm, ht1_norm, ht2_norm, ht3_norm,
      hW_eval 0, hW_eval 1, hW_eval 2, hW_eval 3,
      hv_self 0, hv_self 1, hv_self 2, hv_self 3,
      hg01_val, hg02_val, hg03_val, hg10, hg20, hg30,
      hg12_val, hg13_val, hg23_val, hg21, hg31, hg32,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hv_self, hg12_val, hg13_val, hg23_val, hg21, hg31, hg32]
    rcases hall_mem ⟨α, hα⟩ with rfl | rfl | rfl | rfl
    · simp only [s1111_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true]
      nlinarith [hr_sq, hr_le]
    · simp only [s11mm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hr_sq, hr_le]
    · simp only [s1mmm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hr_sq, hr_le]
    · simp only [s1m1m_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hr_sq, hr_le]

private lemma not_card_four_s1m1m {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (hM_eq : halfMaxSignSet (by decide) v = {s1111, s11mm, s1mmm, s1m1m}) :
    False := by
  have hM := isHalfMaxSignSet_halfMaxSignSet (by decide : 1 ≤ 4) v
  obtain ⟨c, hc_ne, hpar⟩ := exists_coeff_linearComb_parallel_of_isLocalMin
    (by decide : 1 ≤ 4) hv hM
  have h1 : s1111 ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h2 : s11mm ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h3 : s1mmm ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h4 : s1m1m ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  set x := c ⟨s1111, h1⟩
  set y := c ⟨s11mm, h2⟩
  set z := c ⟨s1mmm, h3⟩
  set w := c ⟨s1m1m, h4⟩
  let A : Fin 4 → Fin 4 → ℝ := fun i j ↦ ∑ γ : halfMaxSignSet (by decide) v,
    c γ * γ.1.1 i * γ.1.1 j
  have hA : ∀ i : Fin 4, ∃ μ : ℝ, ∑ j : Fin 4, A i j • (v j).1 = μ • (v i).1 := fun i ↦ by
    obtain ⟨μ, hμ⟩ := hpar i
    exact ⟨μ, by simpa only [A, kkt_sum_eq_matrix] using hμ⟩
  obtain ⟨p, hp_ne, hp_sum, huniq⟩ := unique_kernel_rel hspan
  have hfac := kkt_row_factor huniq hA
  have h12 : s1111 ≠ s11mm := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 2) h; norm_num at h'
  have h13 : s1111 ≠ s1mmm := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h'
  have h14 : s1111 ≠ s1m1m := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h'
  have h23 : s11mm ≠ s1mmm := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h'
  have h24 : s11mm ≠ s1m1m := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h'
  have h34 : s1mmm ≠ s1m1m := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 2) h; norm_num at h'
  have hM_sum : ∀ i j : Fin 4,
      A i j = x * s1111.1 i * s1111.1 j + y * s11mm.1 i * s11mm.1 j +
        z * s1mmm.1 i * s1mmm.1 j + w * s1m1m.1 i * s1m1m.1 j := fun i j ↦ by
    have huniv : (Finset.univ : Finset (halfMaxSignSet (by decide) v)) =
        {⟨s1111, h1⟩, ⟨s11mm, h2⟩, ⟨s1mmm, h3⟩, ⟨s1m1m, h4⟩} := by
      ext ⟨γ, hγ⟩; rw [hM_eq] at hγ; simp at hγ ⊢; tauto
    dsimp only [A]
    rw [huniv, Finset.sum_insert (by simp [Subtype.ext_iff, h12, h13, h14]),
      Finset.sum_insert (by simp [Subtype.ext_iff, h23, h24]),
      Finset.sum_pair (by simp [Subtype.ext_iff, h34])]
    ring
  have hA01 : A 0 1 = x + y - z - w := by rw [hM_sum]; norm_num; ring
  have hA02 : A 0 2 = x - y - z + w := by rw [hM_sum]; norm_num; ring
  have hA03 : A 0 3 = x - y - z - w := by rw [hM_sum]; norm_num; ring
  have hA10 : A 1 0 = x + y - z - w := by rw [hM_sum]; norm_num; ring
  have hA12 : A 1 2 = x - y + z - w := by rw [hM_sum]; norm_num; ring
  have hA13 : A 1 3 = x - y + z + w := by rw [hM_sum]; norm_num; ring
  have hA21 : A 2 1 = x - y + z - w := by rw [hM_sum]; norm_num; ring
  have hA23 : A 2 3 = x + y + z - w := by rw [hM_sum]; norm_num; ring
  have hcr1 := kkt_cross_ratio hfac (i := 0) (k := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide)
  have hcr2 := kkt_cross_ratio hfac (i := 0) (k := 2) (j := 1) (l := 3)
    (by decide) (by decide) (by decide) (by decide)
  rw [hA02, hA13, hA03, hA12] at hcr1
  rw [hA01, hA23, hA03, hA21] at hcr2
  have hxwy : (x - w) * y = 0 := by linarith
  have hxyw : (x - y) * w = 0 := by linarith
  have htwo : ∀ {α β : SignVec 4}, α ∈ halfMaxSignSet (by decide) v →
      β ∈ halfMaxSignSet (by decide) v → α ≠ β →
      (∀ γ : halfMaxSignSet (by decide) v, γ.1 ≠ α → γ.1 ≠ β → c γ = 0) → False :=
    fun ha hb hab hz ↦ not_kkt_of_coeff_zero_except hspan hneq hM hc_ne hpar ha hb hab hz
  have hall_mem : ∀ γ : halfMaxSignSet (by decide) v,
      γ.1 = s1111 ∨ γ.1 = s11mm ∨ γ.1 = s1mmm ∨ γ.1 = s1m1m := fun γ ↦ by
    have hmem : γ.1 ∈ ({s1111, s11mm, s1mmm, s1m1m} : Finset (SignVec 4)) := hM_eq ▸ γ.2
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, zero_sub, neg_mul, neg_eq_zero] at hxwy
    rcases mul_eq_zero.mp hxwy with hw0 | hy0
    · refine htwo h2 h3 h23 fun γ ha hb ↦ ?_
      rcases hall_mem γ with hc | hc | hc | hc
      · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hx0
      · exact absurd hc ha
      · exact absurd hc hb
      · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hw0
    · refine htwo h3 h4 h34 fun γ ha hb ↦ ?_
      rcases hall_mem γ with hc | hc | hc | hc
      · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hx0
      · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hy0
      · exact absurd hc ha
      · exact absurd hc hb
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    rw [hy0, sub_zero] at hxyw
    rcases mul_eq_zero.mp hxyw with hx0 | hw0
    · exact hx_ne hx0
    · refine htwo h1 h3 h13 fun γ ha hb ↦ ?_
      rcases hall_mem γ with hc | hc | hc | hc
      · exact absurd hc ha
      · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hy0
      · exact absurd hc hb
      · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hw0
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, sub_zero] at hxwy
    rcases mul_eq_zero.mp hxwy with hx0 | hy0
    · exact hx_ne hx0
    · exact hy_ne hy0
  have hy_eq : y = x := by
    have h0 := (mul_eq_zero.mp hxyw).resolve_right hw_ne
    linarith
  have hw_eq : w = x := by
    have h0 := (mul_eq_zero.mp hxwy).resolve_right hy_ne
    linarith
  rw [hy_eq, hw_eq] at hA01 hA02 hA03 hA10 hA12 hA13
  have hA01' : A 0 1 = x - z := by linarith
  have hA02' : A 0 2 = x - z := by linarith
  have hA03' : A 0 3 = -(x + z) := by linarith
  have hA10' : A 1 0 = x - z := by linarith
  have hA12' : A 1 2 = -(x - z) := by linarith
  have hA13' : A 1 3 = x + z := by linarith
  obtain ⟨t0, ht0⟩ := hfac 0
  obtain ⟨t1, ht1⟩ := hfac 1
  have hsum0 : p 0 • (v 0).1 + p 1 • (v 1).1 + p 2 • (v 2).1 + p 3 • (v 3).1 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hp_sum
  by_cases hxz : x - z = 0
  · have hxz_ne : x + z ≠ 0 := by
      have : z = x := by linarith
      rw [this]; intro h0; exact hx_ne (by linarith)
    have ht0_ne : t0 ≠ 0 := fun h0 ↦ by
      have h := ht0 3 (by decide)
      rw [h0, zero_mul, hA03'] at h
      exact hxz_ne (by linarith)
    have ht1_ne : t1 ≠ 0 := fun h0 ↦ by
      have h := ht1 3 (by decide)
      rw [h0, zero_mul, hA13'] at h
      exact hxz_ne (by linarith)
    have hp1_0 : p 1 = 0 := mul_left_cancel₀ ht0_ne (by
      rw [← ht0 1 (by decide), hA01', hxz, mul_zero])
    have hp2_0 : p 2 = 0 := mul_left_cancel₀ ht0_ne (by
      rw [← ht0 2 (by decide), hA02', hxz, mul_zero])
    have hp0_0 : p 0 = 0 := mul_left_cancel₀ ht1_ne (by
      rw [← ht1 0 (by decide), hA10', hxz, mul_zero])
    rw [hp0_0, hp1_0, hp2_0] at hsum0
    simp only [zero_smul, add_zero, zero_add] at hsum0
    have hp3_0 : p 3 = 0 := (smul_eq_zero.mp hsum0).resolve_right fun h0 ↦ by
      have hn := norm_eq_of_mem_sphere (v 3); rw [h0, norm_zero] at hn; norm_num at hn
    apply hp_ne; ext i; fin_cases i <;> assumption
  · have ht0_ne : t0 ≠ 0 := fun h0 ↦ hxz (by
      have h := ht0 1 (by decide); rw [h0, zero_mul, hA01'] at h; exact h)
    have ht1_ne : t1 ≠ 0 := fun h0 ↦ hxz (by
      have h := ht1 0 (by decide); rw [h0, zero_mul, hA10'] at h; exact h)
    have hp1_ne : p 1 ≠ 0 := fun h0 ↦ hxz (by
      have h := ht0 1 (by decide); rw [h0, mul_zero, hA01'] at h; exact h)
    have hp2_eq : p 2 = p 1 := mul_left_cancel₀ ht0_ne (by
      rw [← ht0 2 (by decide), ← ht0 1 (by decide), hA02', hA01'])
    have hp0_eq : p 0 = -p 1 := mul_left_cancel₀ ht1_ne (by
      have h0 := ht1 0 (by decide)
      have h2 := ht1 2 (by decide)
      rw [hA10'] at h0
      rw [hA12', hp2_eq] at h2
      linarith)
    set r := p 3 / p 1
    have hp3_eq : p 3 = r * p 1 := (div_mul_cancel₀ (p 3) hp1_ne).symm
    have hv0_eq : (v 0).1 = (v 1).1 + (v 2).1 + r • (v 3).1 := by
      have h' : p 1 • ((v 1).1 + (v 2).1 + r • (v 3).1 - (v 0).1) = 0 := by
        calc
          p 1 • ((v 1).1 + (v 2).1 + r • (v 3).1 - (v 0).1)
            = p 0 • (v 0).1 + p 1 • (v 1).1 + p 2 • (v 2).1 + p 3 • (v 3).1 := by
              rw [hp0_eq, hp2_eq, hp3_eq]; module
          _ = 0 := hsum0
      exact (sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hp1_ne)).symm
    clear_value r
    have hM1 := ((isHalfMaxSignSet_def v _).mp hM).1
    have hs1 := (mem_maxSignSet_iff v s1111).mp (hM1 s1111 h1)
    have hs2 := (mem_maxSignSet_iff v s11mm).mp (hM1 s11mm h2)
    have hs3 := (mem_maxSignSet_iff v s1mmm).mp (hM1 s1mmm h3)
    have hs4 := (mem_maxSignSet_iff v s1m1m).mp (hM1 s1m1m h4)
    rw [norm_signedSum_sq_eq_sum] at hs1 hs2 hs3 hs4
    simp only [s1111_def, s11mm_def, s1mmm_def, s1m1m_def, sign4_zero, sign4_one, sign4_two,
      sign4_three, sgn4_true, sgn4_false] at hs1 hs2 hs3 hs4
    norm_num at hs1 hs2 hs3 hs4
    have hg01_d : ⟪(v 0).1, (v 1).1⟫_ℝ = 1 + ⟪(v 1).1, (v 2).1⟫_ℝ + r * ⟪(v 1).1, (v 3).1⟫_ℝ := by
      rw [hv0_eq, inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v 1), one_pow,
        real_inner_comm (v 2).1 (v 1).1, real_inner_comm (v 3).1 (v 1).1]
    have hg02_d : ⟪(v 0).1, (v 2).1⟫_ℝ = ⟪(v 1).1, (v 2).1⟫_ℝ + 1 + r * ⟪(v 2).1, (v 3).1⟫_ℝ := by
      rw [hv0_eq, inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v 2), one_pow,
        real_inner_comm (v 3).1 (v 2).1]
    have hg03_d : ⟪(v 0).1, (v 3).1⟫_ℝ = ⟪(v 1).1, (v 3).1⟫_ℝ + ⟪(v 2).1, (v 3).1⟫_ℝ + r := by
      rw [hv0_eq, inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v 3), one_pow, mul_one]
    have hv0_norm : 1 = 2 + r ^ 2 + 2 * ⟪(v 1).1, (v 2).1⟫_ℝ +
        2 * r * ⟪(v 1).1, (v 3).1⟫_ℝ + 2 * r * ⟪(v 2).1, (v 3).1⟫_ℝ := by
      have hn : ‖(v 0).1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere (v 0), one_pow]
      rw [← real_inner_self_eq_norm_sq, hv0_eq] at hn
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at hn
      rw [real_inner_comm (v 1).1 (v 2).1, real_inner_comm (v 1).1 (v 3).1,
        real_inner_comm (v 2).1 (v 3).1] at hn
      linarith [show r * (r * 1) = r ^ 2 by ring]
    have hg01_k : ⟪(v 0).1, (v 1).1⟫_ℝ = ⟪(v 1).1, (v 2).1⟫_ℝ + ⟪(v 1).1, (v 3).1⟫_ℝ := by
      linarith
    have hg02_k : ⟪(v 0).1, (v 2).1⟫_ℝ = ⟪(v 1).1, (v 2).1⟫_ℝ + ⟪(v 2).1, (v 3).1⟫_ℝ := by
      linarith
    have hr13 : (r - 1) * ⟪(v 1).1, (v 3).1⟫_ℝ = -1 := by linarith
    have hr23 : (r - 1) * ⟪(v 2).1, (v 3).1⟫_ℝ = -1 := by linarith
    have hr_ne1 : r - 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hr13; norm_num at hr13
    have hg23_eq : ⟪(v 2).1, (v 3).1⟫_ℝ = ⟪(v 1).1, (v 3).1⟫_ℝ :=
      mul_left_cancel₀ hr_ne1 (hr23.trans hr13.symm)
    have hg12_rel : 2 * ⟪(v 1).1, (v 2).1⟫_ℝ + 4 * ⟪(v 1).1, (v 3).1⟫_ℝ + r = 0 := by linarith
    have hr_sq : r ^ 2 - r - 3 = 0 := by linarith
    have hg13_val : ⟪(v 1).1, (v 3).1⟫_ℝ = -r / 3 := by
      have hmul : (r - 1) * (3 * ⟪(v 1).1, (v 3).1⟫_ℝ + r) = 0 := by
        calc
          (r - 1) * (3 * ⟪(v 1).1, (v 3).1⟫_ℝ + r)
            = 3 * ((r - 1) * ⟪(v 1).1, (v 3).1⟫_ℝ) + (r ^ 2 - r) := by ring
          _ = 3 * (-1) + 3 := by rw [hr13]; linarith
          _ = 0 := by norm_num
      have h0 := (mul_eq_zero.mp hmul).resolve_left hr_ne1
      linarith
    have hg23_val : ⟪(v 2).1, (v 3).1⟫_ℝ = -r / 3 := hg23_eq.trans hg13_val
    have hg12_val : ⟪(v 1).1, (v 2).1⟫_ℝ = r / 6 := by linarith
    have hg01_val : ⟪(v 0).1, (v 1).1⟫_ℝ = -r / 6 := by linarith
    have hg02_val : ⟪(v 0).1, (v 2).1⟫_ℝ = -r / 6 := by linarith
    have hg03_val : ⟪(v 0).1, (v 3).1⟫_ℝ = r / 3 := by linarith
    have hr_le : r ≤ 0 := by linarith [four_le_discreteEnergySq v]
    exact not_card_four_s1m1m_descent hv hM hall_mem hr_sq hr_le hv0_eq
      hg01_val hg02_val hg03_val hg12_val hg13_val hg23_val

/-! ### Perp-Pair Branch: Classification into Triangular Pyramid Type -/

private lemma inner_ortho3 {e0 e1 e2 : EuclideanSpace ℝ (Fin 3)}
    (h : Orthonormal ℝ ![e0, e1, e2]) (a0 a1 a2 b0 b1 b2 : ℝ) :
    ⟪a0 • e0 + a1 • e1 + a2 • e2, b0 • e0 + b1 • e1 + b2 • e2⟫_ℝ =
      a0 * b0 + a1 * b1 + a2 * b2 := by
  have h00 : ⟪e0, e0⟫_ℝ = 1 := by simpa using orthonormal_iff_ite.mp h 0 0
  have h11 : ⟪e1, e1⟫_ℝ = 1 := by simpa using orthonormal_iff_ite.mp h 1 1
  have h22 : ⟪e2, e2⟫_ℝ = 1 := by simpa using orthonormal_iff_ite.mp h 2 2
  have h01 : ⟪e0, e1⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp h 0 1
  have h10 : ⟪e1, e0⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp h 1 0
  have h02 : ⟪e0, e2⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp h 0 2
  have h20 : ⟪e2, e0⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp h 2 0
  have h12 : ⟪e1, e2⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp h 1 2
  have h21 : ⟪e2, e1⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp h 2 1
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h00, h11, h22, h01, h10, h02, h20, h12, h21]
  ring

private lemma norm_sq_ortho3 {e0 e1 e2 : EuclideanSpace ℝ (Fin 3)}
    (h : Orthonormal ℝ ![e0, e1, e2]) (a0 a1 a2 : ℝ) :
    ‖a0 • e0 + a1 • e1 + a2 • e2‖ ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ortho3 h]
  ring

private lemma perp_pair_not_eq_ab {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    {e2 : EuclideanSpace ℝ (Fin 3)} (hon : Orthonormal ℝ ![(v 0).1, (v 1).1, e2])
    (hg01 : ⟪(v 0).1, (v 1).1⟫_ℝ = 0) (hg10 : ⟪(v 1).1, (v 0).1⟫_ℝ = 0)
    {a x : ℝ} (ha_pos : 0 < a) (hx_pos : 0 < x)
    (hv2_coord : (v 2).1 = a • (v 0).1 + a • (v 1).1 + x • e2)
    (hv3_coord : (v 3).1 = (-a) • (v 0).1 + (-a) • (v 1).1 + x • e2)
    (hV_ortho : ∀ γ : SignVec 4,
      signedSum v γ =
        (γ.1 0 + a * (γ.1 2 - γ.1 3)) • (v 0).1 +
          (γ.1 1 + a * (γ.1 2 - γ.1 3)) • (v 1).1 +
          (x * (γ.1 2 + γ.1 3)) • e2)
    (hall : ∀ γ ∈ halfMaxSignSet (by decide) v,
      γ = s1111 ∨ γ = s11mm ∨ γ = s1mmm ∨ γ = s1m11 ∨ γ = s111m) :
    False := by
  have hM_half := isHalfMaxSignSet_halfMaxSignSet (by decide : 1 ≤ 4) v
  have ht_mem : ∀ i : Fin 4,
      (![(v 1).1, -(v 0).1, (1 / 2 : ℝ) • ((v 0).1 - (v 1).1),
        (1 / 2 : ℝ) • (-(v 0).1 + (v 1).1)] : Fin 4 → EuclideanSpace ℝ (Fin 3)) i ∈
        ambientTangent (v i) := fun i ↦ by
    rw [mem_ambientTangent_iff]; fin_cases i
    · exact hg01
    · change ⟪(v 1).1, -(v 0).1⟫_ℝ = 0
      rw [inner_neg_right, hg10, neg_zero]
    · change ⟪(v 2).1, (1 / 2 : ℝ) • ((v 0).1 - (v 1).1)⟫_ℝ = 0
      rw [show (1 / 2 : ℝ) • ((v 0).1 - (v 1).1) =
        (1 / 2 : ℝ) • (v 0).1 + (-1 / 2 : ℝ) • (v 1).1 + (0 : ℝ) • e2 by module,
        hv2_coord, inner_ortho3 hon]; ring
    · change ⟪(v 3).1, (1 / 2 : ℝ) • (-(v 0).1 + (v 1).1)⟫_ℝ = 0
      rw [show (1 / 2 : ℝ) • (-(v 0).1 + (v 1).1) =
        (-1 / 2 : ℝ) • (v 0).1 + (1 / 2 : ℝ) • (v 1).1 + (0 : ℝ) • e2 by module,
        hv3_coord, inner_ortho3 hon]; ring
  let t_eq : ∀ i : Fin 4, ambientTangent (v i) := fun i ↦ ⟨_, ht_mem i⟩
  have ht_sum : ∀ γ : SignVec 4, ∑ j : Fin 4, γ.1 j • (t_eq j).1 =
      (-γ.1 1 + (1 / 2 : ℝ) * (γ.1 2 - γ.1 3)) • (v 0).1 +
        (γ.1 0 - (1 / 2 : ℝ) * (γ.1 2 - γ.1 3)) • (v 1).1 + (0 : ℝ) • e2 := fun γ ↦ by
    rw [Fin.sum_univ_four]
    change γ.1 0 • (v 1).1 + γ.1 1 • (-(v 0).1) +
      γ.1 2 • ((1 / 2 : ℝ) • ((v 0).1 - (v 1).1)) +
      γ.1 3 • ((1 / 2 : ℝ) • (-(v 0).1 + (v 1).1)) = _
    module
  refine not_isLocalMin_of_second_order_descent hM_half t_eq ?_ ?_ hv
  · intro ⟨γ, hγ⟩
    rw [hV_ortho γ, ht_sum γ, inner_ortho3 hon]
    rcases hall γ hγ with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp; ring
  · intro ⟨γ, hγ⟩
    have hn0 : ‖(t_eq 0).1‖ ^ 2 = 1 := by simp [t_eq, norm_eq_of_mem_sphere (v 1)]
    have hn1 : ‖(t_eq 1).1‖ ^ 2 = 1 := by simp [t_eq, norm_neg, norm_eq_of_mem_sphere (v 0)]
    have hn2 : ‖(t_eq 2).1‖ ^ 2 = 1 / 2 := by
      change ‖(1 / 2 : ℝ) • ((v 0).1 - (v 1).1)‖ ^ 2 = 1 / 2
      rw [show (1 / 2 : ℝ) • ((v 0).1 - (v 1).1) =
        (1 / 2 : ℝ) • (v 0).1 + (-1 / 2 : ℝ) • (v 1).1 + (0 : ℝ) • e2 by module,
        norm_sq_ortho3 hon]; norm_num
    have hn3 : ‖(t_eq 3).1‖ ^ 2 = 1 / 2 := by
      change ‖(1 / 2 : ℝ) • (-(v 0).1 + (v 1).1)‖ ^ 2 = 1 / 2
      rw [show (1 / 2 : ℝ) • (-(v 0).1 + (v 1).1) =
        (-1 / 2 : ℝ) • (v 0).1 + (1 / 2 : ℝ) • (v 1).1 + (0 : ℝ) • e2 by module,
        norm_sq_ortho3 hon]; norm_num
    have hv0_o : (v 0).1 = (1 : ℝ) • (v 0).1 + (0 : ℝ) • (v 1).1 + (0 : ℝ) • e2 := by simp
    have hv1_o : (v 1).1 = (0 : ℝ) • (v 0).1 + (1 : ℝ) • (v 1).1 + (0 : ℝ) • e2 := by simp
    rw [ht_sum γ, norm_sq_ortho3 hon, Fin.sum_univ_four, hn0, hn1, hn2, hn3, hV_ortho γ]
    have hi0 : ⟪(γ.1 0 + a * (γ.1 2 - γ.1 3)) • (v 0).1 +
        (γ.1 1 + a * (γ.1 2 - γ.1 3)) • (v 1).1 + (x * (γ.1 2 + γ.1 3)) • e2, (v 0).1⟫_ℝ =
        γ.1 0 + a * (γ.1 2 - γ.1 3) := by nth_rw 2 [hv0_o]; rw [inner_ortho3 hon]; ring
    have hi1 : ⟪(γ.1 0 + a * (γ.1 2 - γ.1 3)) • (v 0).1 +
        (γ.1 1 + a * (γ.1 2 - γ.1 3)) • (v 1).1 + (x * (γ.1 2 + γ.1 3)) • e2, (v 1).1⟫_ℝ =
        γ.1 1 + a * (γ.1 2 - γ.1 3) := by nth_rw 2 [hv1_o]; rw [inner_ortho3 hon]; ring
    have hi2 : ⟪(γ.1 0 + a * (γ.1 2 - γ.1 3)) • (v 0).1 +
        (γ.1 1 + a * (γ.1 2 - γ.1 3)) • (v 1).1 + (x * (γ.1 2 + γ.1 3)) • e2, (v 2).1⟫_ℝ =
        (γ.1 0 + a * (γ.1 2 - γ.1 3)) * a + (γ.1 1 + a * (γ.1 2 - γ.1 3)) * a +
          (x * (γ.1 2 + γ.1 3)) * x := by rw [hv2_coord, inner_ortho3 hon]
    have hi3 : ⟪(γ.1 0 + a * (γ.1 2 - γ.1 3)) • (v 0).1 +
        (γ.1 1 + a * (γ.1 2 - γ.1 3)) • (v 1).1 + (x * (γ.1 2 + γ.1 3)) • e2, (v 3).1⟫_ℝ =
        (γ.1 0 + a * (γ.1 2 - γ.1 3)) * (-a) + (γ.1 1 + a * (γ.1 2 - γ.1 3)) * (-a) +
          (x * (γ.1 2 + γ.1 3)) * x := by rw [hv3_coord, inner_ortho3 hon]
    rw [hi0, hi1, hi2, hi3]
    rcases hall γ hγ with rfl | rfl | rfl | rfl | rfl
    · simp only [s1111_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true]
      nlinarith [hx_pos]
    · simp only [s11mm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos]
    · simp only [s1mmm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos]
    · simp only [s1m11_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos]
    · simp only [s111m_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [ha_pos]

private lemma perp_pair_ab_half_zero {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    {e2 : EuclideanSpace ℝ (Fin 3)} (hon : Orthonormal ℝ ![(v 0).1, (v 1).1, e2])
    (hg01 : ⟪(v 0).1, (v 1).1⟫_ℝ = 0) (hg10 : ⟪(v 1).1, (v 0).1⟫_ℝ = 0)
    {a b x : ℝ} (ha_nonneg : 0 ≤ a) (hb_nonneg : 0 ≤ b) (hb_le_a : b ≤ a)
    (ha_def : ⟪(v 2).1, (v 0).1⟫_ℝ = a) (ha0 : ⟪(v 3).1, (v 0).1⟫_ℝ = -a)
    (hx_pos : 0 < x) (hx_sq : a ^ 2 + b ^ 2 + x ^ 2 = 1)
    (hv2_coord : (v 2).1 = a • (v 0).1 + b • (v 1).1 + x • e2)
    (hv3_coord : (v 3).1 = (-a) • (v 0).1 + (-b) • (v 1).1 + x • e2)
    (hV_ortho : ∀ γ : SignVec 4,
      signedSum v γ =
        (γ.1 0 + a * (γ.1 2 - γ.1 3)) • (v 0).1 +
          (γ.1 1 + b * (γ.1 2 - γ.1 3)) • (v 1).1 +
          (x * (γ.1 2 + γ.1 3)) • e2)
    (hbound : 2 * (a ^ 2 + b ^ 2) + (a + b) ≤ 1)
    (hall_max : ∀ γ ∈ halfMaxSignSet (by decide) v,
      γ = s1111 ∨ γ = s11mm ∨ γ = s1mmm ∨ γ = s1m11 ∨
        (a = 1 / 2 ∧ b = 0) ∨
        (γ = s111m ∧ 2 * (a ^ 2 + b ^ 2) + (a + b) = 1)) :
    a = 1 / 2 ∧ b = 0 := by
  by_contra hnot_tp
  have hM_half := isHalfMaxSignSet_halfMaxSignSet (by decide : 1 ≤ 4) v
  have hu_mem : ∀ i : Fin 4,
      (![0, 0, x • ((v 0).1 + (v 1).1) - (a + b) • e2,
         -x • ((v 0).1 + (v 1).1) - (a + b) • e2] :
        Fin 4 → EuclideanSpace ℝ (Fin 3)) i ∈ ambientTangent (v i) := fun i ↦ by
    rw [mem_ambientTangent_iff]; fin_cases i
    · exact inner_zero_right _
    · exact inner_zero_right _
    · change ⟪(v 2).1, x • ((v 0).1 + (v 1).1) - (a + b) • e2⟫_ℝ = 0
      rw [show x • ((v 0).1 + (v 1).1) - (a + b) • e2 =
        x • (v 0).1 + x • (v 1).1 + (-(a + b)) • e2 by module, hv2_coord, inner_ortho3 hon]; ring
    · change ⟪(v 3).1, -x • ((v 0).1 + (v 1).1) - (a + b) • e2⟫_ℝ = 0
      rw [show -x • ((v 0).1 + (v 1).1) - (a + b) • e2 =
        (-x) • (v 0).1 + (-x) • (v 1).1 + (-(a + b)) • e2 by module,
        hv3_coord, inner_ortho3 hon]; ring
  let u_tan : ∀ i : Fin 4, ambientTangent (v i) := fun i ↦ ⟨_, hu_mem i⟩
  have hu_sum : ∀ γ : SignVec 4, ∑ j : Fin 4, γ.1 j • (u_tan j).1 =
      (x * (γ.1 2 - γ.1 3)) • (v 0).1 + (x * (γ.1 2 - γ.1 3)) • (v 1).1 +
        (-(a + b) * (γ.1 2 + γ.1 3)) • e2 := fun γ ↦ by
    rw [Fin.sum_univ_four]
    change γ.1 0 • (0 : EuclideanSpace ℝ (Fin 3)) + γ.1 1 • 0 +
      γ.1 2 • (x • ((v 0).1 + (v 1).1) - (a + b) • e2) +
      γ.1 3 • (-x • ((v 0).1 + (v 1).1) - (a + b) • e2) = _
    module
  by_cases hab0 : a = 0 ∧ b = 0
  · obtain ⟨ha_z, hb_z⟩ := hab0
    have hx1 : x = 1 := by nlinarith
    have ht0_mem : ∀ i : Fin 4,
        (![0, 0, (v 0).1, -(v 0).1] : Fin 4 → EuclideanSpace ℝ (Fin 3)) i ∈
          ambientTangent (v i) := fun i ↦ by
      rw [mem_ambientTangent_iff]; fin_cases i
      · exact inner_zero_right _
      · exact inner_zero_right _
      · exact ha_def.trans ha_z
      · change ⟪(v 3).1, -(v 0).1⟫_ℝ = 0
        rw [inner_neg_right, ha0, ha_z]; ring
    let t0 : ∀ i : Fin 4, ambientTangent (v i) := fun i ↦ ⟨_, ht0_mem i⟩
    have ht0_sum : ∀ γ : SignVec 4, ∑ j : Fin 4, γ.1 j • (t0 j).1 =
        (γ.1 2 - γ.1 3) • (v 0).1 + (0 : ℝ) • (v 1).1 + (0 : ℝ) • e2 := fun γ ↦ by
      rw [Fin.sum_univ_four]
      change γ.1 0 • (0 : EuclideanSpace ℝ (Fin 3)) + γ.1 1 • 0 +
        γ.1 2 • (v 0).1 + γ.1 3 • (-(v 0).1) = _
      module
    refine not_isLocalMin_of_second_order_descent hM_half t0 ?_ ?_ hv
    · intro ⟨γ, hγ⟩
      rw [hV_ortho γ, ht0_sum γ, inner_ortho3 hon]
      rcases hall_max γ hγ with rfl | rfl | rfl | rfl | htp | ⟨_, h1eq⟩
      · simp
      · simp
      · simp
      · simp
      · exact absurd htp hnot_tp
      · exfalso; rw [ha_z, hb_z] at h1eq; norm_num at h1eq
    · intro ⟨γ, hγ⟩
      have hn0 : ‖(t0 0).1‖ ^ 2 = 0 := by simp [t0]
      have hn1 : ‖(t0 1).1‖ ^ 2 = 0 := by simp [t0]
      have hn2 : ‖(t0 2).1‖ ^ 2 = 1 := by simp [t0, norm_eq_of_mem_sphere (v 0)]
      have hn3 : ‖(t0 3).1‖ ^ 2 = 1 := by simp [t0, norm_neg, norm_eq_of_mem_sphere (v 0)]
      have hv2_e : (v 2).1 = (0 : ℝ) • (v 0).1 + (0 : ℝ) • (v 1).1 + (1 : ℝ) • e2 := by
        rw [hv2_coord, ha_z, hb_z, hx1]
      have hv3_e : (v 3).1 = (0 : ℝ) • (v 0).1 + (0 : ℝ) • (v 1).1 + (1 : ℝ) • e2 := by
        rw [hv3_coord, ha_z, hb_z, hx1, neg_zero]
      rw [ht0_sum γ, norm_sq_ortho3 hon, Fin.sum_univ_four, hn0, hn1, hn2, hn3]
      simp only [mul_zero, zero_mul, zero_add]
      rw [hV_ortho γ, hv2_e, hv3_e, inner_ortho3 hon]
      rcases hall_max γ hγ with rfl | rfl | rfl | rfl | htp | ⟨_, h1eq⟩
      · simp only [s1111_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
        hx1]; norm_num
      · simp only [s11mm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
        sgn4_false, hx1]
        norm_num
      · simp only [s1mmm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
        sgn4_false, hx1]
        norm_num
      · simp only [s1m11_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
        sgn4_false, hx1]
        norm_num
      · exact absurd htp hnot_tp
      · exfalso; rw [ha_z, hb_z] at h1eq; norm_num at h1eq
  have hab_pos : 0 < a + b := by
    rcases eq_or_lt_of_le ha_nonneg with ha_z | ha_p
    · exfalso; exact hab0 ⟨ha_z.symm, by linarith⟩
    · linarith
  by_cases hlt1 : 2 * (a ^ 2 + b ^ 2) + (a + b) < 1
  · refine not_mem_range_energyDerivMap_of_forall_neg (by decide : 1 ≤ 4) hv hM_half
      (y := energyDerivMap v _ u_tan) (fun ⟨γ, hγ⟩ ↦ ?_) ⟨u_tan, rfl⟩
    rw [energyDerivMap_apply, hV_ortho γ, hu_sum γ, inner_ortho3 hon]
    rcases hall_max γ hγ with rfl | rfl | rfl | rfl | htp | ⟨_, h1eq⟩
    · simp only [s1111_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true]
      nlinarith [hx_pos, hab_pos]
    · simp only [s11mm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos, hab_pos]
    · simp only [s1mmm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos, hab_pos]
    · simp only [s1m11_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos, hab_pos]
    · exact absurd htp hnot_tp
    · exfalso; linarith
  have heq1 : 2 * (a ^ 2 + b ^ 2) + (a + b) = 1 := le_antisymm hbound (not_lt.mp hlt1)
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb_nonneg with hb_z | hb_p
    · exfalso
      have ha_q : (2 * a - 1) * (a + 1) = 0 := by nlinarith
      have ha_h : a = 1 / 2 := by rcases mul_eq_zero.mp ha_q with h | h <;> linarith
      exact hnot_tp ⟨ha_h, hb_z.symm⟩
    · exact hb_p
  rcases lt_or_eq_of_le hb_le_a with hba | hab
  · have ht_mem : ∀ i : Fin 4,
        (![(v 1).1, -(v 0).1, b • (v 0).1 - a • (v 1).1, (-b) • (v 0).1 + a • (v 1).1] :
          Fin 4 → EuclideanSpace ℝ (Fin 3)) i ∈ ambientTangent (v i) := fun i ↦ by
      rw [mem_ambientTangent_iff]; fin_cases i
      · exact hg01
      · change ⟪(v 1).1, -(v 0).1⟫_ℝ = 0
        rw [inner_neg_right, hg10, neg_zero]
      · change ⟪(v 2).1, b • (v 0).1 - a • (v 1).1⟫_ℝ = 0
        rw [show b • (v 0).1 - a • (v 1).1 =
          b • (v 0).1 + (-a) • (v 1).1 + (0 : ℝ) • e2 by module, hv2_coord, inner_ortho3 hon]; ring
      · change ⟪(v 3).1, (-b) • (v 0).1 + a • (v 1).1⟫_ℝ = 0
        rw [show (-b) • (v 0).1 + a • (v 1).1 =
          (-b) • (v 0).1 + a • (v 1).1 + (0 : ℝ) • e2 by module, hv3_coord, inner_ortho3 hon]; ring
    let t_rot : ∀ i : Fin 4, ambientTangent (v i) := fun i ↦ ⟨_, ht_mem i⟩
    have ht_sum : ∀ γ : SignVec 4, ∑ j : Fin 4, γ.1 j • (t_rot j).1 =
        (-γ.1 1 + b * (γ.1 2 - γ.1 3)) • (v 0).1 +
          (γ.1 0 - a * (γ.1 2 - γ.1 3)) • (v 1).1 + (0 : ℝ) • e2 := fun γ ↦ by
      rw [Fin.sum_univ_four]
      change γ.1 0 • (v 1).1 + γ.1 1 • (-(v 0).1) +
        γ.1 2 • (b • (v 0).1 - a • (v 1).1) + γ.1 3 • ((-b) • (v 0).1 + a • (v 1).1) = _
      module
    let K : ℝ := 4 * (a - b)
    have hK_pos : 0 < K := by dsimp [K]; linarith
    let c : ℝ := 4 * x * (1 + a + b) / K + 1
    let t_comb : ∀ i : Fin 4, ambientTangent (v i) := fun i ↦ u_tan i + c • t_rot i
    refine not_mem_range_energyDerivMap_of_forall_neg (by decide : 1 ≤ 4) hv hM_half
      (y := energyDerivMap v _ t_comb) (fun ⟨γ, hγ⟩ ↦ ?_) ⟨t_comb, rfl⟩
    have hcomb_sum : ∑ j : Fin 4, γ.1 j • (t_comb j).1 =
        (∑ j : Fin 4, γ.1 j • (u_tan j).1) + c • (∑ j : Fin 4, γ.1 j • (t_rot j).1) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change γ.1 j • ((u_tan j).1 + c • (t_rot j).1) = _
      module
    have hlin : energyDerivMap v _ t_comb ⟨γ, hγ⟩ =
        ⟪signedSum v γ, ∑ j : Fin 4, γ.1 j • (u_tan j).1⟫_ℝ +
          c * ⟪signedSum v γ, ∑ j : Fin 4, γ.1 j • (t_rot j).1⟫_ℝ := by
      rw [energyDerivMap_apply, hcomb_sum, inner_add_right, inner_smul_right]
    rw [hlin, hV_ortho γ, hu_sum γ, ht_sum γ, inner_ortho3 hon, inner_ortho3 hon]
    rcases hall_max γ hγ with rfl | rfl | rfl | rfl | htp | ⟨rfl, _⟩
    · simp only [s1111_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true]
      nlinarith [hx_pos, hab_pos]
    · simp only [s11mm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos, hab_pos]
    · simp only [s1mmm_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos, hab_pos]
    · simp only [s1m11_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      nlinarith [hx_pos, hab_pos]
    · exact absurd htp hnot_tp
    · simp only [s111m_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true, sgn4_false]
      have hcK : c * K = 4 * x * (1 + a + b) + K := by dsimp [c]; field_simp [hK_pos.ne']
      have hid : (1 + a * (1 - -1)) * (x * (1 - -1)) + (1 + b * (1 - -1)) * (x * (1 - -1)) +
          x * (1 + -1) * (-(a + b) * (1 + -1)) +
          c * ((1 + a * (1 - -1)) * (-1 + b * (1 - -1)) +
            (1 + b * (1 - -1)) * (1 - a * (1 - -1)) + x * (1 + -1) * 0) =
          4 * x * (1 + a + b) - c * K := by dsimp [K]; ring
      rw [hid]
      linarith [hcK, hK_pos]
  · subst hab
    exact perp_pair_not_eq_ab hv hon hg01 hg10 hb_pos hx_pos hv2_coord hv3_coord hV_ortho
      fun γ hγ ↦ by
        rcases hall_max γ hγ with h | h | h | h | htp | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact absurd htp hnot_tp
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private lemma triangularPyramid_of_perp_pair_ordered {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (h1 : s1111 ∈ maxSignSet v) (h2 : s11mm ∈ maxSignSet v)
    (h3 : s1mmm ∈ maxSignSet v) (h4 : s1m11 ∈ maxSignSet v)
    (ha_nonneg : 0 ≤ ⟪(v 2).1, (v 0).1⟫_ℝ)
    (hb_nonneg : 0 ≤ ⟪(v 2).1, (v 1).1⟫_ℝ)
    (hb_le_a : ⟪(v 2).1, (v 1).1⟫_ℝ ≤ ⟪(v 2).1, (v 0).1⟫_ℝ) :
    IsTriangularPyramidType v := by
  have hs1 := (mem_maxSignSet_iff v s1111).mp h1
  have hs2 := (mem_maxSignSet_iff v s11mm).mp h2
  have hs3 := (mem_maxSignSet_iff v s1mmm).mp h3
  have hs4 := (mem_maxSignSet_iff v s1m11).mp h4
  rw [norm_signedSum_sq_eq_sum] at hs1 hs2 hs3 hs4
  simp only [s1111_def, s11mm_def, s1mmm_def, s1m11_def, sign4_zero, sign4_one, sign4_two,
    sign4_three, sgn4_true, sgn4_false] at hs1 hs2 hs3 hs4
  norm_num at hs1 hs2 hs3 hs4
  have hg01 : ⟪(v 0).1, (v 1).1⟫_ℝ = 0 := by linarith
  have hg10 : ⟪(v 1).1, (v 0).1⟫_ℝ = 0 := (real_inner_comm _ _).trans hg01
  have h23_sum0 : ⟪(v 0).1, (v 2).1 + (v 3).1⟫_ℝ = 0 := by rw [inner_add_right]; linarith
  have h23_sum1 : ⟪(v 1).1, (v 2).1 + (v 3).1⟫_ℝ = 0 := by rw [inner_add_right]; linarith
  set a := ⟪(v 2).1, (v 0).1⟫_ℝ
  set b := ⟪(v 2).1, (v 1).1⟫_ℝ
  have ha0 : ⟪(v 3).1, (v 0).1⟫_ℝ = -a := by
    rw [real_inner_comm]; linarith [real_inner_comm (v 2).1 (v 0).1]
  have hb0 : ⟪(v 3).1, (v 1).1⟫_ℝ = -b := by
    rw [real_inner_comm]; linarith [real_inner_comm (v 2).1 (v 1).1]
  have h23_sq : ‖(v 2).1 + (v 3).1‖ ^ 2 = 2 + 2 * ⟪(v 2).1, (v 3).1⟫_ℝ := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere (v 2), norm_eq_of_mem_sphere (v 3)]; ring
  have hg23_nonneg : 0 ≤ ⟪(v 2).1, (v 3).1⟫_ℝ := by linarith [four_le_discreteEnergySq v]
  have h23_pos : 0 < ‖(v 2).1 + (v 3).1‖ := by
    nlinarith [norm_nonneg ((v 2).1 + (v 3).1), h23_sq, hg23_nonneg]
  set e2 : EuclideanSpace ℝ (Fin 3) := ‖(v 2).1 + (v 3).1‖⁻¹ • ((v 2).1 + (v 3).1)
  have he2_norm : ‖e2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h23_pos), inv_mul_cancel₀ h23_pos.ne']
  have he2_0 : ⟪(v 0).1, e2⟫_ℝ = 0 := by rw [inner_smul_right, h23_sum0, mul_zero]
  have he2_1 : ⟪(v 1).1, e2⟫_ℝ = 0 := by rw [inner_smul_right, h23_sum1, mul_zero]
  have he2_0' : ⟪e2, (v 0).1⟫_ℝ = 0 := (real_inner_comm (v 0).1 e2).trans he2_0
  have he2_1' : ⟪e2, (v 1).1⟫_ℝ = 0 := (real_inner_comm (v 1).1 e2).trans he2_1
  have hon : Orthonormal ℝ ![(v 0).1, (v 1).1, e2] := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [norm_eq_of_mem_sphere, he2_norm, hg01, hg10, he2_0, he2_1, he2_0', he2_1']
  have hexp : ∀ w : EuclideanSpace ℝ (Fin 3),
      w = ⟪w, (v 0).1⟫_ℝ • (v 0).1 + ⟪w, (v 1).1⟫_ℝ • (v 1).1 + ⟪w, e2⟫_ℝ • e2 := fun w ↦ by
    have htop : Submodule.span ℝ (Set.range ![(v 0).1, (v 1).1, e2]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hon.linearIndependent).trans (by simp))
    have hrng : LinearMap.range (Fintype.linearCombination ℝ ![(v 0).1, (v 1).1, e2]) = ⊤ :=
      (Fintype.range_linearCombination ℝ _).trans htop
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (hrng ▸ Submodule.mem_top (x := w))
    rw [Fintype.linearCombination_apply, Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have hc0 : c 0 = ⟪w, (v 0).1⟫_ℝ := by
      rw [← hc]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, hg10, he2_0']
      ring
    have hc1 : c 1 = ⟪w, (v 1).1⟫_ℝ := by
      rw [← hc]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, hg01, he2_1']
      ring
    have hc2 : c 2 = ⟪w, e2⟫_ℝ := by
      rw [← hc]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        he2_norm, he2_0, he2_1]
      ring
    rw [← hc0, ← hc1, ← hc2, hc]
  set x := ⟪(v 2).1, e2⟫_ℝ
  have hv2_coord : (v 2).1 = a • (v 0).1 + b • (v 1).1 + x • e2 := hexp (v 2).1
  have hv3_coord : (v 3).1 = (-a) • (v 0).1 + (-b) • (v 1).1 + ⟪(v 3).1, e2⟫_ℝ • e2 := by
    simpa [ha0, hb0] using hexp (v 3).1
  have hsum_e2 : x + ⟪(v 3).1, e2⟫_ℝ = ‖(v 2).1 + (v 3).1‖ := by
    change ⟪(v 2).1, e2⟫_ℝ + ⟪(v 3).1, e2⟫_ℝ = _
    rw [← inner_add_left, show e2 = ‖(v 2).1 + (v 3).1‖⁻¹ • ((v 2).1 + (v 3).1) from rfl,
      inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ h23_pos.ne', one_mul]
  have hx_sq : a ^ 2 + b ^ 2 + x ^ 2 = 1 := by
    have hn : ‖(v 2).1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere (v 2), one_pow]
    rwa [hv2_coord, norm_sq_ortho3 hon] at hn
  have hv3_e2 : ⟪(v 3).1, e2⟫_ℝ = x := by
    have hn : ‖(v 3).1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere (v 3), one_pow]
    rw [hv3_coord, norm_sq_ortho3 hon] at hn
    have hdiff : (x - ⟪(v 3).1, e2⟫_ℝ) * (x + ⟪(v 3).1, e2⟫_ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · exfalso; linarith [h23_pos]
  have hx_pos : 0 < x := by linarith
  have ha_def : ⟪(v 2).1, (v 0).1⟫_ℝ = a := rfl
  have hb_def : ⟪(v 2).1, (v 1).1⟫_ℝ = b := rfl
  clear_value a b e2 x
  clear hs1 hs2 hs3 hs4 h23_sum0 h23_sum1 h23_sq hg23_nonneg h23_pos hexp hsum_e2
  have hg23 : ⟪(v 2).1, (v 3).1⟫_ℝ = x ^ 2 - a ^ 2 - b ^ 2 := by
    rw [hv2_coord, hv3_coord, hv3_e2, inner_ortho3 hon]; ring
  have hV_ortho : ∀ γ : SignVec 4,
      signedSum v γ =
        (γ.1 0 + a * (γ.1 2 - γ.1 3)) • (v 0).1 +
          (γ.1 1 + b * (γ.1 2 - γ.1 3)) • (v 1).1 +
          (x * (γ.1 2 + γ.1 3)) • e2 := fun γ ↦ by
    rw [signedSum_def, Fin.sum_univ_four, hv2_coord, hv3_coord, hv3_e2]; module
  have hE_val : discreteEnergySq v = 2 + 4 * x ^ 2 := by
    have h := (mem_maxSignSet_iff v s1111).mp h1
    rw [hV_ortho s1111, norm_sq_ortho3 hon] at h
    simp only [s1111_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true] at h
    linarith
  have hbound : 2 * (a ^ 2 + b ^ 2) + (a + b) ≤ 1 := by
    have hle := norm_signedSum_sq_le_discreteEnergySq v s111m
    rw [hV_ortho s111m, norm_sq_ortho3 hon, hE_val] at hle
    simp only [s111m_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
      sgn4_false] at hle
    linarith [hx_sq]
  have hall_max : ∀ γ ∈ halfMaxSignSet (by decide) v,
      γ = s1111 ∨ γ = s11mm ∨ γ = s1mmm ∨ γ = s1m11 ∨
        (a = 1 / 2 ∧ b = 0) ∨
        (γ = s111m ∧ 2 * (a ^ 2 + b ^ 2) + (a + b) = 1) := by
    intro γ hγ
    obtain ⟨hγm, h0⟩ := (mem_halfMaxSignSet_iff (by decide) v γ).mp hγ
    have hsq := ((mem_maxSignSet_iff v γ).mp hγm).trans hE_val
    rw [hV_ortho γ, norm_sq_ortho3 hon] at hsq
    rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · simp only [s1m1m_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
      sgn4_false] at hsq
      have hb_z : b = 0 := by linarith [hx_sq]
      have ha_q : (2 * a - 1) * (a + 1) = 0 := by nlinarith [hx_sq]
      have ha_h : a = 1 / 2 := by rcases mul_eq_zero.mp ha_q with h | h <;> linarith
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha_h, hb_z⟩))))
    · simp only [s1mm1_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
      sgn4_false] at hsq
      exfalso; nlinarith [hx_sq]
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [s11m1_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
      sgn4_false] at hsq
      exfalso; nlinarith [hx_sq]
    · simp only [s111m_def, sign4_zero, sign4_one, sign4_two, sign4_three, sgn4_true,
      sgn4_false] at hsq
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by linarith [hx_sq]⟩))))
  have htp_ab : a = 1 / 2 ∧ b = 0 :=
    perp_pair_ab_half_zero hv hon hg01 hg10 ha_nonneg hb_nonneg hb_le_a ha_def ha0
      hx_pos hx_sq hv2_coord (hv3_e2 ▸ hv3_coord) hV_ortho hbound hall_max
  obtain ⟨ha_val, hb_zero⟩ := htp_ab
  have hx_val : x ^ 2 = 3 / 4 := by rw [ha_val, hb_zero] at hx_sq; linarith
  have hg02 : ⟪(v 0).1, (v 2).1⟫_ℝ = 1 / 2 :=
    (real_inner_comm (v 2).1 (v 0).1).trans (ha_def.trans ha_val)
  have hg03 : ⟪(v 0).1, (v 3).1⟫_ℝ = -1 / 2 := by
    rw [real_inner_comm (v 3).1 (v 0).1]; linarith [ha0]
  have hg12 : ⟪(v 1).1, (v 2).1⟫_ℝ = 0 :=
    (real_inner_comm (v 2).1 (v 1).1).trans (hb_def.trans hb_zero)
  have hg13 : ⟪(v 1).1, (v 3).1⟫_ℝ = 0 := by
    rw [real_inner_comm (v 3).1 (v 1).1]; linarith [hb0, hb_zero]
  have hg23_val : ⟪(v 2).1, (v 3).1⟫_ℝ = 1 / 2 := by linarith [hx_val]
  have hg20 : ⟪(v 2).1, (v 0).1⟫_ℝ = 1 / 2 := ha_def.trans ha_val
  have hg30 : ⟪(v 3).1, (v 0).1⟫_ℝ = -1 / 2 := by linarith [ha0]
  have hg21 : ⟪(v 2).1, (v 1).1⟫_ℝ = 0 := hb_def.trans hb_zero
  have hg31 : ⟪(v 3).1, (v 1).1⟫_ℝ = 0 := by linarith [hb0, hb_zero]
  have hg32 : ⟪(v 3).1, (v 2).1⟫_ℝ = 1 / 2 := (real_inner_comm (v 2).1 (v 3).1).trans hg23_val
  refine (isTriangularPyramidType_iff_gram v).mpr ⟨Equiv.swap 0 1, default, ?_⟩
  ext i j
  rw [Matrix.gram_apply, triangularPyramidGramMatrix_def]
  have hdef : (default : SignVec 4).1 = fun _ ↦ 1 := rfl
  rw [hdef]
  simp only [one_smul, Equiv.swap_apply_def]
  fin_cases i <;> fin_cases j <;>
    simp [norm_eq_of_mem_sphere, hg01, hg10, hg02, hg20, hg03, hg30, hg12, hg21, hg13, hg31,
      hg23_val, hg32]

private lemma mem_maxSignSet_of_eq_two_three {v : Fin 4 → UnitSphere 3}
    (h1 : s1111 ∈ maxSignSet v) (h2 : s11mm ∈ maxSignSet v)
    (h3 : s1mmm ∈ maxSignSet v) (h4 : s1m11 ∈ maxSignSet v) :
    ∀ γ : SignVec 4, γ.1 2 = γ.1 3 → γ ∈ maxSignSet v := by
  have hall0 : ∀ γ : SignVec 4, γ.1 0 = 1 → γ.1 2 = γ.1 3 → γ ∈ maxSignSet v :=
    fun γ h0 h23 ↦ by
      rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        first | assumption | (exfalso; norm_num [s1m1m_def, s1mm1_def, s11m1_def, s111m_def] at h23)
  intro γ h23
  rcases γ.2 0 with h0 | h0
  · exact hall0 γ h0 h23
  · exact (neg_mem_maxSignSet_iff v γ).mp (hall0 (-γ) (by simp [h0]) (by simp [h23]))

private lemma triangularPyramid_of_perp_pair {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (h1 : s1111 ∈ maxSignSet v) (h2 : s11mm ∈ maxSignSet v)
    (h3 : s1mmm ∈ maxSignSet v) (h4 : s1m11 ∈ maxSignSet v) :
    IsTriangularPyramidType v := by
  have hall := mem_maxSignSet_of_eq_two_three h1 h2 h3 h4
  classical
  let δ : SignVec 4 :=
    ⟨![if 0 ≤ ⟪(v 2).1, (v 0).1⟫_ℝ then 1 else -1,
       if 0 ≤ ⟪(v 2).1, (v 1).1⟫_ℝ then 1 else -1, 1, 1],
     fun i ↦ by fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val] <;> split_ifs <;> simp⟩
  let v' : Fin 4 → UnitSphere 3 := signFlip δ (v ∘ Equiv.refl _)
  have hv' : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v' :=
    isLocalMin_discreteEnergySq_signFlip (isLocalMin_discreteEnergySq_comp_perm hv _) δ
  have hδ0 : δ.1 0 = if 0 ≤ ⟪(v 2).1, (v 0).1⟫_ℝ then 1 else -1 := rfl
  have hδ1 : δ.1 1 = if 0 ≤ ⟪(v 2).1, (v 1).1⟫_ℝ then 1 else -1 := rfl
  have hδ2 : δ.1 2 = 1 := rfl
  have hδ3 : δ.1 3 = 1 := rfl
  have hall' : ∀ γ : SignVec 4, γ.1 2 = γ.1 3 → γ ∈ maxSignSet v' := fun γ h23 ↦
    mem_maxSignSet_signFlip_comp_perm.mpr (hall _ (by simp [hδ2, hδ3, h23]))
  have ha' : 0 ≤ ⟪(v' 2).1, (v' 0).1⟫_ℝ := by
    dsimp only [v']
    rw [coe_signFlip_apply, coe_signFlip_apply, Function.comp_apply, Function.comp_apply,
      Equiv.refl_apply, Equiv.refl_apply, hδ2, hδ0, one_smul]
    split_ifs with h <;> simp [inner_neg_right] <;> linarith
  have hb' : 0 ≤ ⟪(v' 2).1, (v' 1).1⟫_ℝ := by
    dsimp only [v']
    rw [coe_signFlip_apply, coe_signFlip_apply, Function.comp_apply, Function.comp_apply,
      Equiv.refl_apply, Equiv.refl_apply, hδ2, hδ1, one_smul]
    split_ifs with h <;> simp [inner_neg_right] <;> linarith
  suffices IsTriangularPyramidType v' from (isTriangularPyramidType_signFlip_comp_perm δ _).mp this
  rcases le_total ⟪(v' 2).1, (v' 1).1⟫_ℝ ⟪(v' 2).1, (v' 0).1⟫_ℝ with hba | hab
  · exact triangularPyramid_of_perp_pair_ordered hv'
      (hall' s1111 rfl) (hall' s11mm rfl) (hall' s1mmm rfl) (hall' s1m11 rfl) ha' hb' hba
  · let v'' : Fin 4 → UnitSphere 3 := signFlip default (v' ∘ Equiv.swap 0 1)
    have hv'' : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v'' :=
      isLocalMin_discreteEnergySq_signFlip (isLocalMin_discreteEnergySq_comp_perm hv' _) default
    have hdef : ∀ k : Fin 4, (default : SignVec 4).1 k = 1 := fun _ ↦ rfl
    have hall'' : ∀ γ : SignVec 4, γ.1 2 = γ.1 3 → γ ∈ maxSignSet v'' := fun γ h23 ↦
      mem_maxSignSet_signFlip_comp_perm.mpr
        (hall' _ (by simp [hdef, Equiv.symm_swap, Equiv.swap_apply_def, h23]))
    refine (isTriangularPyramidType_signFlip_comp_perm default (Equiv.swap 0 1)).mp
      (triangularPyramid_of_perp_pair_ordered hv''
        (hall'' s1111 rfl) (hall'' s11mm rfl) (hall'' s1mmm rfl) (hall'' s1m11 rfl) ?_ ?_ ?_)
    · simpa [v'', coe_signFlip_apply, hdef, Equiv.swap_apply_def] using hb'
    · simpa [v'', coe_signFlip_apply, hdef, Equiv.swap_apply_def] using ha'
    · simpa [v'', coe_signFlip_apply, hdef, Equiv.swap_apply_def] using hab

/-! ### Symmetry Reduction of Case 3 and Global Optimality -/

private lemma triangularPyramid_of_pair_rel {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    {i j : Fin 4} (hij : i ≠ j) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hmax : ∀ γ : SignVec 4, γ.1 0 = 1 → γ.1 j = s * γ.1 i → γ ∈ maxSignSet v) :
    IsTriangularPyramidType v := by
  have hall : ∀ γ : SignVec 4, γ.1 j = s * γ.1 i → γ ∈ maxSignSet v := fun γ hrel ↦ by
    rcases γ.2 0 with h0 | h0
    · exact hmax γ h0 hrel
    · exact (neg_mem_maxSignSet_iff v γ).mp (hmax (-γ) (by simp [h0]) (by simp [hrel]))
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 2 i
  have hj' : σ₁.symm j ≠ 2 := fun h2 ↦
    hij.symm (by simpa [σ₁] using (Equiv.apply_symm_apply σ₁ j).symm.trans (congrArg σ₁ h2))
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 3 (σ₁.symm j)).trans σ₁
  have hσ2 : σ.symm i = 2 := by
    apply σ.injective; rw [Equiv.apply_symm_apply, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) hj'.symm, Equiv.swap_apply_left]
  have hσ3 : σ.symm j = 3 := by apply σ.injective; simp [σ, σ₁]
  let δ : SignVec 4 := ⟨fun k ↦ if k = 3 then s else 1, fun k ↦ by
    dsimp only; split_ifs; exacts [hs, Or.inl rfl]⟩
  have hmem' : ∀ γ : SignVec 4, γ.1 2 = γ.1 3 → γ ∈ maxSignSet (signFlip δ (v ∘ σ)) :=
    fun γ h23 ↦ mem_maxSignSet_signFlip_comp_perm.mpr <| hall _ <| by
      simp [hσ2, hσ3, δ, h23]
  exact (isTriangularPyramidType_signFlip_comp_perm δ σ).mp
    (triangularPyramid_of_perp_pair
      (isLocalMin_discreteEnergySq_signFlip (isLocalMin_discreteEnergySq_comp_perm hv σ) δ)
      (hmem' s1111 rfl) (hmem' s11mm rfl) (hmem' s1mmm rfl) (hmem' s1m11 rfl))

private lemma mem_halfMax_swap23 {v : Fin 4 → UnitSphere 3} (γ : SignVec 4) :
    γ ∈ halfMaxSignSet (by decide) (signFlip default (v ∘ Equiv.swap 2 3)) ↔
      transformSign default (Equiv.swap 2 3) γ ∈ halfMaxSignSet (by decide) v := by
  have hdef : ∀ k : Fin 4, (default : SignVec 4).1 k = 1 := fun _ ↦ rfl
  rw [mem_halfMaxSignSet_iff, mem_halfMaxSignSet_iff, mem_maxSignSet_signFlip_comp_perm]
  exact and_congr_right' (by simp [hdef, Equiv.symm_swap, Equiv.swap_apply_def])

private lemma swap23_sign4 (b0 b1 b2 b3 : Bool) :
    transformSign default (Equiv.swap 2 3) (sign4 b0 b1 b2 b3) = sign4 b0 b1 b3 b2 := by
  have hdef : ∀ k : Fin 4, (default : SignVec 4).1 k = 1 := fun _ ↦ rfl
  ext i; fin_cases i <;> simp [hdef, Equiv.swap_apply_def]

private lemma mixed_std_classify {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (h1 : s1111 ∈ halfMaxSignSet (by decide) v)
    (h2 : s11mm ∈ halfMaxSignSet (by decide) v)
    (h3 : s1mmm ∈ halfMaxSignSet (by decide) v) :
    IsTriangularPyramidType v := by
  set M := halfMaxSignSet (by decide) v
  have hM1 : ∀ α ∈ M, α ∈ maxSignSet v := halfMaxSignSet_subset (by decide) v
  have hdef : ∀ k : Fin 4, (default : SignVec 4).1 k = 1 := fun _ ↦ rfl
  by_cases hm_m11 : s1m11 ∈ M
  · exact triangularPyramid_of_perp_pair hv (hM1 _ h1) (hM1 _ h2) (hM1 _ h3) (hM1 _ hm_m11)
  by_cases hm_1m1 : s11m1 ∈ M
  · by_cases hm_11m : s111m ∈ M
    · refine triangularPyramid_of_pair_rel hv (i := 0) (j := 1) (by decide) (Or.inl rfl)
        fun γ h0 hrel ↦ hM1 γ ?_
      rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        first | assumption | (exfalso; norm_num [s1m1m_def, s1mm1_def, s1mmm_def,
          s1m11_def] at hrel)
    · by_cases hm_m1m : s1m1m ∈ M
      · refine triangularPyramid_of_pair_rel hv (i := 1) (j := 3) (by decide) (Or.inl rfl)
          fun γ h0 hrel ↦ hM1 γ ?_
        rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
          first | assumption | (exfalso; norm_num [s11mm_def, s1mm1_def, s1m11_def,
            s111m_def] at hrel)
      · by_cases hm_mm1 : s1mm1 ∈ M
        · refine triangularPyramid_of_pair_rel hv (i := 0) (j := 2) (by decide) (Or.inr rfl)
            fun γ h0 hrel ↦ hM1 γ ?_
          rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
            first | assumption |
              (exfalso; norm_num [s1111_def, s1m1m_def, s1m11_def, s111m_def] at hrel)
        · exfalso
          refine not_card_four_s111m
            (isLocalMin_discreteEnergySq_signFlip
              (isLocalMin_discreteEnergySq_comp_perm hv (Equiv.swap 2 3)) default)
            (neq_signFlip_comp_perm hneq _ _) ((span_signFlip_comp_perm _ _).trans hspan) ?_
          ext γ; rw [mem_halfMax_swap23]; simp only [Finset.mem_insert, Finset.mem_singleton]
          have h0_iff : (transformSign default (Equiv.swap 2 3) γ).1 0 = 1 ↔ γ.1 0 = 1 := by
            simp [hdef, Equiv.symm_swap, Equiv.swap_apply_def]
          constructor
          · intro hγM
            have h0 := h0_iff.mp ((mem_halfMaxSignSet_iff (by decide) v _).mp hγM).2
            rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
              (dsimp only [s1111_def, s11mm_def, s1m1m_def, s1mm1_def, s1mmm_def, s1m11_def,
                s11m1_def, s111m_def] at hγM ⊢;
               rw [swap23_sign4] at hγM;
               change _ ∈ M at hγM;
               first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                 exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
                 exact absurd hγM hm_mm1 | exact absurd hγM hm_m1m |
                 exact absurd hγM hm_m11 | exact absurd hγM hm_11m)
          · rintro (rfl | rfl | rfl | rfl)
            · dsimp only [s1111_def]; rw [swap23_sign4]; exact h1
            · dsimp only [s11mm_def]; rw [swap23_sign4]; exact h2
            · dsimp only [s1mmm_def]; rw [swap23_sign4]; exact h3
            · dsimp only [s111m_def]; rw [swap23_sign4]; exact hm_1m1
  by_cases hm_11m : s111m ∈ M
  · by_cases hm_m1m : s1m1m ∈ M
    · refine triangularPyramid_of_pair_rel hv (i := 0) (j := 3) (by decide) (Or.inr rfl)
        fun γ h0 hrel ↦ hM1 γ ?_
      rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        first | assumption | (exfalso; norm_num [s1111_def, s1mm1_def, s1m11_def,
          s11m1_def] at hrel)
    · by_cases hm_mm1 : s1mm1 ∈ M
      · refine triangularPyramid_of_pair_rel hv (i := 1) (j := 2) (by decide) (Or.inl rfl)
          fun γ h0 hrel ↦ hM1 γ ?_
        rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
          first | assumption |
            (exfalso; norm_num [s11mm_def, s1m1m_def, s1m11_def, s11m1_def] at hrel)
      · exfalso; refine not_card_four_s111m hv hneq hspan (by
          ext γ; simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hγ ↦ ?_, fun hγ ↦ by rcases hγ with rfl | rfl | rfl | rfl <;> assumption⟩
          rcases sign4_cases γ ((mem_halfMaxSignSet_iff (by decide) v γ).mp hγ).2 with
            (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
            first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
              exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
              exact absurd hγ hm_m1m | exact absurd hγ hm_mm1 |
              exact absurd hγ hm_m11 | exact absurd hγ hm_1m1)
  by_cases hm_m1m : s1m1m ∈ M
  · by_cases hm_mm1 : s1mm1 ∈ M
    · exact False.elim (not_all_four_even_maxSignSet v
        ⟨hM1 _ h1, hM1 _ h2, hM1 _ hm_m1m, hM1 _ hm_mm1⟩)
    · exfalso; refine not_card_four_s1m1m hv hneq hspan (by
        ext γ; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hγ ↦ ?_, fun hγ ↦ by rcases hγ with rfl | rfl | rfl | rfl <;> assumption⟩
        rcases sign4_cases γ ((mem_halfMaxSignSet_iff (by decide) v γ).mp hγ).2 with
          (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
            exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
            exact absurd hγ hm_mm1 | exact absurd hγ hm_m11 |
            exact absurd hγ hm_1m1 | exact absurd hγ hm_11m)
  by_cases hm_mm1 : s1mm1 ∈ M
  · exfalso
    refine not_card_four_s1m1m
      (isLocalMin_discreteEnergySq_signFlip
        (isLocalMin_discreteEnergySq_comp_perm hv (Equiv.swap 2 3)) default)
      (neq_signFlip_comp_perm hneq _ _) ((span_signFlip_comp_perm _ _).trans hspan) ?_
    ext γ; rw [mem_halfMax_swap23]; simp only [Finset.mem_insert, Finset.mem_singleton]
    have h0_iff : (transformSign default (Equiv.swap 2 3) γ).1 0 = 1 ↔ γ.1 0 = 1 := by
      simp [hdef, Equiv.symm_swap, Equiv.swap_apply_def]
    constructor
    · intro hγM
      have h0 := h0_iff.mp ((mem_halfMaxSignSet_iff (by decide) v _).mp hγM).2
      rcases sign4_cases γ h0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        (dsimp only [s1111_def, s11mm_def, s1m1m_def, s1mm1_def, s1mmm_def, s1m11_def, s11m1_def,
          s111m_def] at hγM ⊢;
         rw [swap23_sign4] at hγM;
         change _ ∈ M at hγM;
         first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
           exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
           exact absurd hγM hm_m1m | exact absurd hγM hm_m11 |
           exact absurd hγM hm_11m | exact absurd hγM hm_1m1)
    · rintro (rfl | rfl | rfl | rfl)
      · dsimp only [s1111_def]; rw [swap23_sign4]; exact h1
      · dsimp only [s11mm_def]; rw [swap23_sign4]; exact h2
      · dsimp only [s1mmm_def]; rw [swap23_sign4]; exact h3
      · dsimp only [s1m1m_def]; rw [swap23_sign4]; exact hm_mm1
  · exfalso; refine not_card_three_case2 hv hneq hspan (by
      ext γ; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hγ ↦ ?_, fun hγ ↦ by rcases hγ with rfl | rfl | rfl <;> assumption⟩
      rcases sign4_cases γ ((mem_halfMaxSignSet_iff (by decide) v γ).mp hγ).2 with
        (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact absurd hγ hm_m1m | exact absurd hγ hm_mm1 |
          exact absurd hγ hm_m11 | exact absurd hγ hm_1m1 | exact absurd hγ hm_11m)

private lemma mixed_two_classify {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (h1 : s1111 ∈ halfMaxSignSet (by decide) v)
    (h3 : s1mmm ∈ halfMaxSignSet (by decide) v) :
    IsTriangularPyramidType v := by
  set M := halfMaxSignSet (by decide) v
  have hM1 : ∀ α ∈ M, α ∈ maxSignSet v := halfMaxSignSet_subset (by decide) v
  have hdef : ∀ k : Fin 4, (default : SignVec 4).1 k = 1 := fun _ ↦ rfl
  have hcard : 3 ≤ M.card :=
    three_le_card_halfMaxSignSet_of_isLocalMin hv hspan hneq
      (isHalfMaxSignSet_halfMaxSignSet (by decide) v)
  have hnot_sub : ¬ M ⊆ {s1111, s1mmm} := fun hsub ↦ by
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp only [Finset.card_singleton] at hle; omega
  obtain ⟨γ, hγM, hγ_not⟩ := Finset.not_subset.mp hnot_sub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ_not
  have htr : ∀ (δ : SignVec 4) (σ : Equiv.Perm (Fin 4)),
      transformSign δ σ s1111 ∈ maxSignSet v →
      transformSign δ σ s11mm ∈ maxSignSet v →
      transformSign δ σ s1mmm ∈ maxSignSet v →
      IsTriangularPyramidType v := fun δ σ g1 g2 g3 ↦
    (isTriangularPyramidType_signFlip_comp_perm δ σ).mp
      (mixed_std_classify
        (isLocalMin_discreteEnergySq_signFlip (isLocalMin_discreteEnergySq_comp_perm hv σ) δ)
        (neq_signFlip_comp_perm hneq δ σ) ((span_signFlip_comp_perm δ σ).trans hspan)
        ((mem_halfMaxSignSet_iff (by decide) _ _).mpr
          ⟨mem_maxSignSet_signFlip_comp_perm.mpr g1, rfl⟩)
        ((mem_halfMaxSignSet_iff (by decide) _ _).mpr
          ⟨mem_maxSignSet_signFlip_comp_perm.mpr g2, rfl⟩)
        ((mem_halfMaxSignSet_iff (by decide) _ _).mpr
          ⟨mem_maxSignSet_signFlip_comp_perm.mpr g3, rfl⟩))
  rcases sign4_cases γ ((mem_halfMaxSignSet_iff (by decide) v γ).mp hγM).2 with
    (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact absurd rfl hγ_not.1
  · exact mixed_std_classify hv hneq hspan h1 hγM h3
  · refine htr default (Equiv.swap 1 2)
      (by convert hM1 _ h1 using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
      (by convert hM1 _ hγM using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
      (by convert hM1 _ h3 using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
  · refine htr default (Equiv.swap 1 3)
      (by convert hM1 _ h1 using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
      (by convert hM1 _ hγM using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
      (by convert hM1 _ h3 using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
  · exact absurd rfl hγ_not.2
  · refine htr s1mmm (Equiv.refl _)
      (by convert hM1 _ h3 using 2; ext i; fin_cases i <;>
        simp)
      (by convert hM1 _ hγM using 2; ext i; fin_cases i <;>
        simp)
      (by convert hM1 _ h1 using 2; ext i; fin_cases i <;>
        simp)
  · refine htr s1mmm (Equiv.swap 1 2)
      (by convert hM1 _ h3 using 2; ext i; fin_cases i <;>
        simp [Equiv.swap_apply_def])
      (by convert hM1 _ hγM using 2; ext i; fin_cases i <;>
        simp [Equiv.swap_apply_def])
      (by convert hM1 _ h1 using 2; ext i; fin_cases i <;>
        simp [Equiv.swap_apply_def])
  · refine htr s1mmm (Equiv.swap 1 3)
      (by convert hM1 _ h3 using 2; ext i; fin_cases i <;>
        simp [Equiv.swap_apply_def])
      (by convert hM1 _ hγM using 2; ext i; fin_cases i <;>
        simp [Equiv.swap_apply_def])
      (by convert hM1 _ h1 using 2; ext i; fin_cases i <;>
        simp [Equiv.swap_apply_def])

/-- **Proposition `prop: case3` (Local-Minima Classification)**: every spanning local minimum of
`discreteEnergySq` on $(S^2)^4$ without equal or antipodal vector pairs is either of cube type
(`IsCubeType`) or of triangular-pyramid type (`IsTriangularPyramidType`). -/
theorem isCubeType_or_isTriangularPyramidType_of_isLocalMin {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤) :
    IsCubeType v ∨ IsTriangularPyramidType v := by
  set M := halfMaxSignSet (by decide) v
  have hM1 : ∀ α ∈ M, α ∈ maxSignSet v := halfMaxSignSet_subset (by decide) v
  have hdef : ∀ k : Fin 4, (default : SignVec 4).1 k = 1 := fun _ ↦ rfl
  by_cases hall_even : ∀ α ∈ M, α = s1111 ∨ α = s11mm ∨ α = s1m1m ∨ α = s1mm1
  · exact Or.inl (cube_of_even_halfMaxSignSet hv hspan hneq hall_even)
  by_cases hall_odd : ∀ α ∈ M, α = s1mmm ∨ α = s1m11 ∨ α = s11m1 ∨ α = s111m
  · refine Or.inl ((isCubeType_signFlip_comp_perm s111m (Equiv.refl _)).mp
      (cube_of_even_halfMaxSignSet
        (isLocalMin_discreteEnergySq_signFlip (isLocalMin_discreteEnergySq_comp_perm hv _) s111m)
        ((span_signFlip_comp_perm _ _).trans hspan) (neq_signFlip_comp_perm hneq _ _)
        fun γ hγ ↦ ?_))
    obtain ⟨hγm, h0⟩ := (mem_halfMaxSignSet_iff (by decide) _ γ).mp hγ
    rw [mem_maxSignSet_signFlip_comp_perm] at hγm
    have htrM : transformSign s111m (Equiv.refl _) γ ∈ M :=
      (mem_halfMaxSignSet_iff (by decide) v _).mpr
        ⟨hγm, by
          change s111m.1 0 * γ.1 0 = 1
          have hγ0 : γ.1 0 = 1 := h0
          simp [hγ0]⟩
    rcases sign4_cases γ h0 with h_ev | (rfl | rfl | rfl | rfl)
    · exact h_ev
    all_goals
      exfalso
      rcases hall_odd _ htrM with hq | hq | hq | hq <;>
        exact absurd (congrArg (fun d : SignVec 4 ↦ (d.1 1, d.1 2, d.1 3)) hq)
          (by norm_num [s1111_def, s11mm_def, s1m1m_def, s1mm1_def, s1mmm_def, s1m11_def,
            s11m1_def, s111m_def])
  push Not at hall_even hall_odd
  obtain ⟨α_o, hαo_M, hαo_not⟩ := hall_even
  obtain ⟨α_e, hαe_M, hαe_not⟩ := hall_odd
  have hαe_ev : α_e = s1111 ∨ α_e = s11mm ∨ α_e = s1m1m ∨ α_e = s1mm1 := by
    rcases sign4_cases α_e ((mem_halfMaxSignSet_iff (by decide) v α_e).mp hαe_M).2 with h | h
    · exact h
    · exfalso; tauto
  have hαo_od : α_o = s1mmm ∨ α_o = s1m11 ∨ α_o = s11m1 ∨ α_o = s111m := by
    rcases sign4_cases α_o ((mem_halfMaxSignSet_iff (by decide) v α_o).mp hαo_M).2 with h | h
    · exfalso; tauto
    · exact h
  right
  let v₁ := signFlip α_e (v ∘ Equiv.refl _)
  have hv₁ : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v₁ :=
    isLocalMin_discreteEnergySq_signFlip (isLocalMin_discreteEnergySq_comp_perm hv _) α_e
  have hneq₁ := neq_signFlip_comp_perm hneq α_e (Equiv.refl _)
  have hspan₁ := (span_signFlip_comp_perm α_e (Equiv.refl _)).trans hspan
  suffices IsTriangularPyramidType v₁ from
    (isTriangularPyramidType_signFlip_comp_perm α_e (Equiv.refl _)).mp this
  have hs1 : s1111 ∈ halfMaxSignSet (by decide) v₁ := by
    refine (mem_halfMaxSignSet_iff (by decide) v₁ s1111).mpr
      ⟨mem_maxSignSet_signFlip_comp_perm.mpr ?_, rfl⟩
    convert hM1 _ hαe_M using 2
    ext i; fin_cases i <;> simp
  let β_o := transformSign α_e (Equiv.refl _) α_o
  have hβ_M : β_o ∈ halfMaxSignSet (by decide) v₁ := by
    refine (mem_halfMaxSignSet_iff (by decide) v₁ β_o).mpr
      ⟨mem_maxSignSet_signFlip_comp_perm.mpr ?_, ?_⟩
    · convert hM1 _ hαo_M using 2
      ext i
      change α_e.1 i * (α_e.1 i * α_o.1 i) = α_o.1 i
      rw [← mul_assoc, signVec_mul_self, one_mul]
    · rcases hαe_ev with rfl | rfl | rfl | rfl <;> rcases hαo_od with rfl | rfl | rfl | rfl <;>
        simp [β_o]
  have hβ_od : β_o = s1mmm ∨ β_o = s1m11 ∨ β_o = s11m1 ∨ β_o = s111m := by
    have hsgn : ∀ b c : Bool, sgn4 b * sgn4 c = sgn4 (b == c) := fun b c ↦ by
      cases b <;> cases c <;> simp
    have hmul : ∀ a0 a1 a2 a3 c0 c1 c2 c3 : Bool,
        transformSign (sign4 a0 a1 a2 a3) (Equiv.refl _) (sign4 c0 c1 c2 c3) =
          sign4 (a0 == c0) (a1 == c1) (a2 == c2) (a3 == c3) := fun a0 a1 a2 a3 c0 c1 c2 c3 ↦ by
      ext i; fin_cases i <;> simp [hsgn]
    rcases hαe_ev with rfl | rfl | rfl | rfl <;> rcases hαo_od with rfl | rfl | rfl | rfl <;>
      (dsimp only [β_o, s1111_def, s11mm_def, s1m1m_def, s1mm1_def, s1mmm_def, s1m11_def,
        s11m1_def, s111m_def];
       rw [hmul];
       first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
         exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
  have hM1' : ∀ α ∈ halfMaxSignSet (by decide) v₁, α ∈ maxSignSet v₁ :=
    halfMaxSignSet_subset (by decide) v₁
  have htr₁ : ∀ σ : Equiv.Perm (Fin 4),
      transformSign default σ s1111 ∈ maxSignSet v₁ →
      transformSign default σ s1mmm ∈ maxSignSet v₁ →
      IsTriangularPyramidType v₁ := fun σ g1 g3 ↦
    (isTriangularPyramidType_signFlip_comp_perm default σ).mp
      (mixed_two_classify
        (isLocalMin_discreteEnergySq_signFlip (isLocalMin_discreteEnergySq_comp_perm hv₁ σ) _)
        (neq_signFlip_comp_perm hneq₁ _ σ) ((span_signFlip_comp_perm _ σ).trans hspan₁)
        ((mem_halfMaxSignSet_iff (by decide) _ _).mpr
          ⟨mem_maxSignSet_signFlip_comp_perm.mpr g1, rfl⟩)
        ((mem_halfMaxSignSet_iff (by decide) _ _).mpr
          ⟨mem_maxSignSet_signFlip_comp_perm.mpr g3, rfl⟩))
  rcases hβ_od with hβ | hβ | hβ | hβ
  · exact mixed_two_classify hv₁ hneq₁ hspan₁ hs1 (hβ ▸ hβ_M)
  · refine htr₁ (Equiv.swap 0 1)
      (by convert hM1' _ hs1 using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
      (by convert (neg_mem_maxSignSet_iff v₁ s1m11).mpr (hM1' _ (hβ ▸ hβ_M)) using 2
          ext i; fin_cases i <;>
            simp [hdef, Equiv.swap_apply_def])
  · refine htr₁ (Equiv.swap 0 2)
      (by convert hM1' _ hs1 using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
      (by convert (neg_mem_maxSignSet_iff v₁ s11m1).mpr (hM1' _ (hβ ▸ hβ_M)) using 2
          ext i; fin_cases i <;>
            simp [hdef, Equiv.swap_apply_def])
  · refine htr₁ (Equiv.swap 0 3)
      (by convert hM1' _ hs1 using 2; ext i; fin_cases i <;>
        simp [hdef, Equiv.swap_apply_def])
      (by convert (neg_mem_maxSignSet_iff v₁ s111m).mpr (hM1' _ (hβ ▸ hβ_M)) using 2
          ext i; fin_cases i <;>
            simp [hdef, Equiv.swap_apply_def])

/-- **Proposition `prop: case3` (Global Lower Bound)**: every 4-point configuration on $S^2$
satisfies `5 ≤ discreteEnergySq v`. -/
theorem five_le_discreteEnergySq_fin_four_three (v : Fin 4 → UnitSphere 3) :
    5 ≤ discreteEnergySq v := by
  obtain ⟨v₀, hv₀_min⟩ := exists_maxEnergy_eq_minimalEnergy (n := 4) (by decide : 1 ≤ 3)
  have hv₀_le : ∀ w : Fin 4 → UnitSphere 3, discreteEnergySq v₀ ≤ discreteEnergySq w := fun w ↦ by
    rw [← maxEnergy_sq_eq_discreteEnergySq (by decide : 1 ≤ 3) v₀,
      ← maxEnergy_sq_eq_discreteEnergySq (by decide : 1 ≤ 3) w, hv₀_min]
    exact pow_le_pow_left₀ (minimalEnergy_nonneg 4 3) (minimalEnergy_le_maxEnergy w) 2
  have hv₀_loc : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v₀ :=
    Filter.Eventually.of_forall hv₀_le
  refine le_trans ?_ (hv₀_le v)
  by_cases hcol : ∃ i j : Fin 4, i ≠ j ∧ ((v₀ i).1 = (v₀ j).1 ∨ (v₀ i).1 = -(v₀ j).1)
  · linarith [six_le_discreteEnergySq_of_collinear hcol]
  by_cases hspan :
      Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v₀ i : EuclideanSpace ℝ (Fin 3))) = ⊤
  · push Not at hcol
    rcases isCubeType_or_isTriangularPyramidType_of_isLocalMin hv₀_loc hcol hspan with hc | hp
    · linarith [discreteEnergySq_of_isCubeType hc]
    · linarith [discreteEnergySq_of_isTriangularPyramidType hp]
  · exact (five_lt_discreteEnergySq_of_not_span hspan).le

/-- Non-vacuity witness: `standardTriangularPyramidConfig` is a spanning, non-collinear local
minimum of `discreteEnergySq` on $(S^2)^4$. -/
theorem isLocalMin_standardTriangularPyramidConfig :
    IsLocalMin (discreteEnergySq (n := 4) (p := 3)) standardTriangularPyramidConfig ∧
      (∀ i j : Fin 4, i ≠ j →
        (standardTriangularPyramidConfig i).1 ≠ (standardTriangularPyramidConfig j).1 ∧
          (standardTriangularPyramidConfig i).1 ≠ -(standardTriangularPyramidConfig j).1) ∧
      Submodule.span ℝ
        (Set.range fun i : Fin 4 ↦ (standardTriangularPyramidConfig i : EuclideanSpace ℝ (Fin 3)))
        = ⊤ := by
  have h5 := discreteEnergySq_of_isTriangularPyramidType
    isTriangularPyramidType_standardTriangularPyramidConfig
  refine ⟨Filter.Eventually.of_forall fun w ↦ h5 ▸ five_le_discreteEnergySq_fin_four_three w,
    fun i j hij ↦ ⟨fun heq ↦ ?_, fun hneg ↦ ?_⟩, ?_⟩
  · linarith [(six_le_discreteEnergySq_of_collinear ⟨i, j, hij, Or.inl heq⟩)]
  · linarith [(six_le_discreteEnergySq_of_collinear ⟨i, j, hij, Or.inr hneg⟩)]
  · by_contra hnot
    linarith [five_lt_discreteEnergySq_of_not_span hnot]

/-- **Proposition `prop: case3` (Minimizer Characterization)**: on $(S^2)^4$,
`discreteEnergySq v = 5` iff `IsTriangularPyramidType v`. -/
theorem discreteEnergySq_eq_five_iff_isTriangularPyramidType (v : Fin 4 → UnitSphere 3) :
    discreteEnergySq v = 5 ↔ IsTriangularPyramidType v := by
  refine ⟨fun h5 ↦ ?_, discreteEnergySq_of_isTriangularPyramidType⟩
  have hv_loc : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v :=
    Filter.Eventually.of_forall fun w ↦ h5 ▸ five_le_discreteEnergySq_fin_four_three w
  have hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1 := fun i j hij ↦
    ⟨fun heq ↦ by linarith [(six_le_discreteEnergySq_of_collinear ⟨i, j, hij, Or.inl heq⟩)],
     fun hneg ↦ by linarith [(six_le_discreteEnergySq_of_collinear ⟨i, j, hij, Or.inr hneg⟩)]⟩
  have hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤ :=
    by
      by_contra hnot
      linarith [five_lt_discreteEnergySq_of_not_span hnot]
  rcases isCubeType_or_isTriangularPyramidType_of_isLocalMin hv_loc hneq hspan with hc | hp
  · linarith [discreteEnergySq_of_isCubeType hc]
  · exact hp

/-- **Proposition `prop: case3` (Exact Energy)**: $\mathcal{E}_{4,3} = \sqrt{5}$. -/
@[simp, grind =]
theorem minimalEnergy_four_three : minimalEnergy 4 3 = Real.sqrt 5 := by
  refine le_antisymm ?_ ((le_minimalEnergy_iff (by decide : 1 ≤ 3)).mpr fun v ↦ ?_)
  · exact (minimalEnergy_le_maxEnergy standardTriangularPyramidConfig).trans_eq
      (maxEnergy_of_isTriangularPyramidType
        isTriangularPyramidType_standardTriangularPyramidConfig)
  · exact Real.sqrt_le_iff.mpr ⟨maxEnergy_nonneg v,
      (maxEnergy_sq_eq_discreteEnergySq (by decide : 1 ≤ 3) v).symm ▸
        five_le_discreteEnergySq_fin_four_three v⟩

/-- Source Erratum #1 witness (`thm: exact design`, line 955): for $n = 3, p = 4$,
$\mathcal{E}_{3,4} = \sqrt{3} \ne \sqrt{5}$ (the paper writes $\mathcal{E}_{3,4}$ for
$\mathcal{E}_{4,3}$). -/
theorem minimalEnergy_three_four_ne_sqrt_five : minimalEnergy 3 4 ≠ Real.sqrt 5 := by
  rw [(minimalEnergy_eq_sqrt_iff_le (by decide : 1 ≤ 4)).mpr (by decide : 3 ≤ 4)]
  intro h
  have hsq := congrArg (· ^ 2) h
  rw [Nat.cast_ofNat, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Proposition `prop: case3` (Minimax Design Characterization)**: for `v : Fin 4 → UnitSphere 3`,
`IsMinimaxSphericalDesign v` holds iff `IsTriangularPyramidType v`. -/
theorem isMinimaxSphericalDesign_four_three_iff (v : Fin 4 → UnitSphere 3) :
    IsMinimaxSphericalDesign v ↔ IsTriangularPyramidType v := by
  rw [isMinimaxSphericalDesign_def, minimalEnergy_four_three,
    ← sq_eq_sq₀ (maxEnergy_nonneg v) (Real.sqrt_nonneg 5),
    maxEnergy_sq_eq_discreteEnergySq (by decide : 1 ≤ 3), Real.sq_sqrt (by norm_num),
    discreteEnergySq_eq_five_iff_isTriangularPyramidType]

/-- **Theorem `thm: exact design`**: complete classification of exact minimax spherical designs
across the four solved regimes ($p = 1$; $1 \le p$ with $n \le p$; $p = 2$ with $1 \le n$; and
$n = 4, p = 3$). -/
theorem exact_minimax_spherical_designs :
    (∀ (n : ℕ) (u : Fin n → UnitSphere 1),
      minimalEnergy n 1 = n ∧ IsMinimaxSphericalDesign u) ∧
    (∀ {n p : ℕ}, 1 ≤ p → n ≤ p → ∀ u : Fin n → UnitSphere p,
      minimalEnergy n p = Real.sqrt n ∧
        (IsMinimaxSphericalDesign u ↔
          Pairwise fun i j ↦
            ⟪(u i : EuclideanSpace ℝ (Fin p)), (u j : EuclideanSpace ℝ (Fin p))⟫_ℝ = 0)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ u : Fin n → UnitSphere 2,
      minimalEnergy n 2 = (Real.sin (Real.pi / (2 * n)))⁻¹ ∧
        (IsMinimaxSphericalDesign u ↔
          ∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
            LinearMap.det U.toLinearMap = 1 ∧
              antipodalSet u = U.unitSphereEquiv '' standardCircleRoots n)) ∧
    (∀ u : Fin 4 → UnitSphere 3,
      minimalEnergy 4 3 = Real.sqrt 5 ∧
        (IsMinimaxSphericalDesign u ↔ IsTriangularPyramidType u)) :=
  ⟨fun n u ↦ ⟨minimalEnergy_one_right n, by
      rw [isMinimaxSphericalDesign_def, maxEnergy_one_right, minimalEnergy_one_right]⟩,
   fun hp hnp u ↦ ⟨(minimalEnergy_eq_sqrt_iff_le hp).mpr hnp,
      isMinimaxSphericalDesign_iff_pairwise_ortho_of_le hp hnp u⟩,
   fun hn u ↦ ⟨minimalEnergy_two_right hn, isMinimaxSphericalDesign_two_iff_so2 hn u⟩,
   fun u ↦ ⟨minimalEnergy_four_three, isMinimaxSphericalDesign_four_three_iff u⟩⟩

end Papers.arxiv_2102_04599
