module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00951.QuadcopterModel
public import Papers.arxiv_2111_00951.FlatnessConeAndReduced
public import Papers.arxiv_2111_00951.BSplineVCP
public import Papers.arxiv_2111_00951.BSplineCalculusBridge
public import Papers.arxiv_2111_00951.TrajectoryPlanning
public import Papers.arxiv_2111_00951.SafetyTrackingQP
public import Papers.arxiv_2111_00951.SafetyTracking

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Example 1 Verification (`\label{example:vcp}`, Tables 1–2)

This module formalizes Example 1 in Section VI of Freire and Xu (`arXiv:2111.00951v1`) on
genuine paper carriers:

1. **`example1_nondegenerate_witness`**: explicit non-constant, nonzero-acceleration, nonzero-jerk
   `d = 4` clamped uniform B-spline jointly inhabiting `FlatSocpFeasible`, `thm1`,
   `thm1_extremes`, `CBF_QP_Feasibility`, and `input_safeguard_prop` with `a₁ = 6, a₂ = 8, δ = 0.1`.
2. **`example1_table_params`**: exact Table 1 and Table 2 parameter check (`N = 40, d = 5, τ_v = 30,
   δ = 0.1, a₁ = 6, a₂ = 8`) yielding `IsClampedUniform`, `N - d + 1 = 36`, `2 δ a₂ / a₁ = 4 / 15`,
   and full planning/tracking guarantees for any Table 1/2 feasible `(P, ζ)` of `(FLAT-SOCP)`.
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_00951

private lemma vcp_zero_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N : ℕ} {P : ℕ → E} {j : ℕ} (h : j ≤ N) :
    vcp τ d N P 0 j = P j := by
  rw [vcp_zero]
  split_ifs
  rfl

private lemma vcp_succ_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N : ℕ} {P : ℕ → E} {r j : ℕ} (h1 : r + 1 ≤ j) (h2 : j ≤ N) :
    vcp τ d N P (r + 1) j =
      (((d - r : ℕ) : ℝ) / (τ (j + d - r) - τ j)) •
        (vcp τ d N P r j - vcp τ d N P r (j - 1)) := by
  rw [vcp_succ]
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h2⟩ h

/-- Control points for the non-degenerate `d = 4` witness trajectory in Example 1. -/
noncomputable def ex1P (j : ℕ) : Vec3 :=
  if j = 4 then vec3 0.2 0 0 else vec3 (((j : ℝ) ^ 2) / 100) 0 0

private lemma ex1P_val (j : ℕ) :
    ex1P j = if j = 4 then vec3 0.2 0 0 else vec3 (((j : ℝ) ^ 2) / 100) 0 0 := rfl

/-- **Example 1**: Non-degenerate, non-constant, nonzero-acceleration,
nonzero-jerk `d = 4` clamped uniform B-spline jointly inhabiting `FlatSocpFeasible`, `thm1`,
`thm1_extremes`, `CBF_QP_Feasibility`, and `input_safeguard_prop` with `a₁ = 6, a₂ = 8, δ = 0.1`. -/
theorem example1_nondegenerate_witness :
    let g : ℝ := 9.81
    let d : ℕ := 4
    let N : ℕ := 4
    let τ : ℕ → ℝ := BSpline.clampedUniformKnot N d 0 16
    let Kp : Set Vec3 := Metric.closedBall 0 1
    let vMax : ℝ := 0.5
    let εPlan : ℝ := 1.75 * π / 180
    let TMin : ℝ := 9.7
    let TMaxPlan : ℝ := 9.9
    let ωMax : ℝ := 1.5 * π / 180
    let ζ : Fin (N - d + 1) → ℝ := fun _ ↦ 9.81
    let p0 : Fin 1 → Vec3 := fun _ ↦ 0
    let pf : Fin 1 → Vec3 := fun _ ↦ vec3 0.2 0 0
    let tWp : Fin 1 → ℝ := fun _ ↦ 0
    let pWp : Fin 1 → Vec3 := fun _ ↦ 0
    let δ : ℝ := 0.1
    let a₁ : ℝ := 6
    let a₂ : ℝ := 8
    let TMaxTrack : ℝ := 20
    let εTrack : ℝ := π / 3
    let rRef := bsplineCurve τ d N ex1P
    let rRef' := bsplineDerivCurve τ d N ex1P 1
    let rRef'' := bsplineDerivCurve τ d N ex1P 2
    IsClampedUniform τ d N ∧
      vcp τ d N ex1P 2 4 ≠ 0 ∧
      vcp τ d N ex1P 3 4 ≠ 0 ∧
      FlatSocpFeasible g τ d N Kp vMax εPlan TMin TMaxPlan ωMax 0.05 1 tWp pWp 0 0 p0 pf ex1P ζ ∧
      ContDiffOn ℝ (d - 1) rRef (Set.Ico (0 : ℝ) 16) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 16,
        (bsplineStateInput g τ d N ex1P t).1 ∈ safeStateSet Kp vMax εPlan ∧
        (bsplineStateInput g τ d N ex1P t).2 ∈ safeInputSet TMin TMaxPlan ωMax) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 16, ∀ μStar ∈ cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' t
        (mkReducedState (rRef t) (rRef' t)), ∀ ψ : ℝ,
        safeFilteredInput g μStar ψ ∈ safeReducedInputSet TMaxTrack εTrack ∧
          psiMap g (safeFilteredInput g μStar ψ) = μStar) := by
  intro g d N τ Kp vMax εPlan TMin TMaxPlan ωMax ζ p0 pf tWp pWp δ a₁ a₂ TMaxTrack εTrack
    rRef rRef' rRef''
  have hτ : IsClampedUniform τ d N :=
    isClampedUniform_clampedUniformKnot (by decide) (by decide) (by norm_num : (0 : ℝ) < 16)
  have hτ_0 : τ 0 = 0 := BSpline.clampedUniformKnot_of_le N d 0 16 (by decide)
  have hτ_1 : τ 1 = 0 := BSpline.clampedUniformKnot_of_le N d 0 16 (by decide)
  have hτ_2 : τ 2 = 0 := BSpline.clampedUniformKnot_of_le N d 0 16 (by decide)
  have hτ_3 : τ 3 = 0 := BSpline.clampedUniformKnot_of_le N d 0 16 (by decide)
  have hτ_4 : τ 4 = 0 := BSpline.clampedUniformKnot_of_le N d 0 16 (by decide)
  have hτ_5 : τ 5 = 16 := BSpline.clampedUniformKnot_of_ge (by decide : d ≤ N) 0 16 (by decide)
  have hτ_6 : τ 6 = 16 := BSpline.clampedUniformKnot_of_ge (by decide : d ≤ N) 0 16 (by decide)
  have hτ_7 : τ 7 = 16 := BSpline.clampedUniformKnot_of_ge (by decide : d ≤ N) 0 16 (by decide)
  have hτ_8 : τ 8 = 16 := BSpline.clampedUniformKnot_of_ge (by decide : d ≤ N) 0 16 (by decide)
  have hτ_9 : τ 9 = 16 := BSpline.clampedUniformKnot_of_ge (by decide : d ≤ N) 0 16 (by decide)
  have hv1_1 : vcp τ d N ex1P 1 1 = vec3 (1 / 400) 0 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), vcp_zero_eq (by decide), vcp_zero_eq (by decide),
      hτ_5, hτ_1]
    ext i; (fin_cases i <;> simp [ex1P]); norm_num
  have hv1_2 : vcp τ d N ex1P 1 2 = vec3 (3 / 400) 0 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), vcp_zero_eq (by decide), vcp_zero_eq (by decide),
      hτ_6, hτ_2]
    ext i; (fin_cases i <;> simp [ex1P]); norm_num
  have hv1_3 : vcp τ d N ex1P 1 3 = vec3 (5 / 400) 0 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), vcp_zero_eq (by decide), vcp_zero_eq (by decide),
      hτ_7, hτ_3]
    ext i; (fin_cases i <;> simp [ex1P]); norm_num
  have hv1_4 : vcp τ d N ex1P 1 4 = vec3 (11 / 400) 0 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), vcp_zero_eq (by decide), vcp_zero_eq (by decide),
      hτ_8, hτ_4]
    ext i; (fin_cases i <;> simp [ex1P]); norm_num
  have hv2_2 : vcp τ d N ex1P 2 2 = vec3 (3 / 3200) 0 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), hv1_2, hv1_1, hτ_5, hτ_2]
    ext i; (fin_cases i <;> simp); norm_num
  have hv2_3 : vcp τ d N ex1P 2 3 = vec3 (3 / 3200) 0 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), hv1_3, hv1_2, hτ_6, hτ_3]
    ext i; (fin_cases i <;> simp); norm_num
  have hv2_4 : vcp τ d N ex1P 2 4 = vec3 (9 / 3200) 0 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), hv1_4, hv1_3, hτ_7, hτ_4]
    ext i; (fin_cases i <;> simp); norm_num
  have hv3_3 : vcp τ d N ex1P 3 3 = 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), hv2_3, hv2_2, sub_self, smul_zero]
  have hv3_4 : vcp τ d N ex1P 3 4 = vec3 (3 / 12800) 0 0 := by
    dsimp only [d, N]
    rw [vcp_succ_eq (by decide) (by decide), hv2_4, hv2_3, hτ_6, hτ_4]
    ext i; (fin_cases i <;> simp); norm_num
  have hv2_ne : vcp τ d N ex1P 2 4 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : Vec3 ↦ v 0) h
    rw [hv2_4] at h0; simp at h0
  have hv3_ne : vcp τ d N ex1P 3 4 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : Vec3 ↦ v 0) h
    rw [hv3_4] at h0; simp at h0
  have hB1 : ∀ j (hj : j ∈ Finset.Icc 1 N),
      (∑ i : Fin (N + 1), BMat τ d N 1 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • ex1P i.1) =
        vcp τ d N ex1P 1 j := fun j hj ↦
    (vcp_eq_sum_BMat τ d N ex1P (by omega) (by omega)
      ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩).symm
  have hB2 : ∀ j (hj : j ∈ Finset.Icc 2 N),
      (∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • ex1P i.1) =
        vcp τ d N ex1P 2 j := fun j hj ↦
    (vcp_eq_sum_BMat τ d N ex1P (by omega) (by omega)
      ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩).symm
  have hB3 : ∀ j (hj : j ∈ Finset.Icc 3 N),
      (∑ i : Fin (N + 1), BMat τ d N 3 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • ex1P i.1) =
        vcp τ d N ex1P 3 j := fun j hj ↦
    (vcp_eq_sum_BMat τ d N ex1P (by omega) (by omega)
      ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩).symm
  have hpos : ∀ j ≤ N, ex1P j ∈ Kp := fun j hj ↦ by
    simp only [Kp, Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
      simp [ex1P, Fin.sum_univ_three, vec3_def] <;> norm_num
  have hvel : ∀ j (hj : j ∈ Finset.Icc 1 N),
      ‖∑ i : Fin (N + 1), BMat τ d N 1 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • ex1P i.1‖ ≤ vMax :=
    fun j hj ↦ by
      rw [hB1 j hj]
      have hj' := Finset.mem_Icc.mp hj
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;>
        [rw [hv1_1]; rw [hv1_2]; rw [hv1_3]; rw [hv1_4]] <;>
        · rw [PiLp.norm_eq_of_L2]
          simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
          dsimp [vMax]; norm_num
  have hcot_eps : |cos εPlan / sin εPlan| ≤ 40 := by
    have hlo : 0.03 < εPlan := by have := pi_gt_d2; dsimp [εPlan]; linarith
    have hhi : εPlan < 0.04 := by have := pi_lt_d2; dsimp [εPlan]; linarith
    have hsin_gt : 0.029 < sin εPlan := by
      have hbd := Real.sin_gt_sub_cube (by positivity : 0 < εPlan)
      nlinarith [pow_two εPlan]
    have hcos_pos : 0 < cos εPlan :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_d2]⟩
    have hcos_le : cos εPlan ≤ 1 := cos_le_one _
    rw [abs_of_pos (div_pos hcos_pos (by linarith))]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hang : ∀ j (hj : j ∈ Finset.Icc 2 N),
      ‖coneMatrixAMul εPlan (∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • ex1P i.1)‖ ≤
        g + inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
          ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • ex1P i.1) :=
    fun j hj ↦ by
      rw [hB2 j hj]
      have hj' := Finset.mem_Icc.mp hj
      have hinner : inner ℝ zW (vcp τ d N ex1P 2 j) = 0 := by
        rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
          [rw [hv2_2]; rw [hv2_3]; rw [hv2_4]] <;> rw [inner_vec3] <;> simp
      have hnorm_le : ‖coneMatrixAMul εPlan (vcp τ d N ex1P 2 j)‖ ≤ 40 * (9 / 3200) := by
        have h0 : |vcp τ d N ex1P 2 j 0| ≤ 9 / 3200 := by
          rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
            [rw [hv2_2]; rw [hv2_3]; rw [hv2_4]] <;> simp <;> norm_num
        have h1 : vcp τ d N ex1P 2 j 1 = 0 := by
          rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
            [rw [hv2_2]; rw [hv2_3]; rw [hv2_4]] <;> simp
        rw [coneMatrixAMul_apply, h1, mul_zero, PiLp.norm_eq_of_L2]
        simp only [Fin.sum_univ_three, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
          Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
          abs_mul, abs_abs]
        exact mul_le_mul hcot_eps h0 (abs_nonneg _) (by norm_num)
      rw [hinner, add_zero]
      exact hnorm_le.trans (by norm_num [g])
  have hTmax : ∀ j (hj : j ∈ Finset.Icc 2 N),
      ‖(∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • ex1P i.1) + g • zW‖ ≤
        TMaxPlan := fun j hj ↦ by
    rw [hB2 j hj]
    have hj' := Finset.mem_Icc.mp hj
    have hsq : ‖vcp τ d N ex1P 2 j + g • zW‖ ^ 2 ≤ TMaxPlan ^ 2 := by
      rw [norm_sq_vec3]
      rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
        [rw [hv2_2]; rw [hv2_3]; rw [hv2_4]] <;> simp [g, TMaxPlan] <;> norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num [TMaxPlan])).mp hsq
  have hTmin : ∀ j (hj : j ∈ Finset.Icc 2 N),
      TMin - g ≤ inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
        ⟨j, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (by omega)⟩ • ex1P i.1) :=
    fun j hj ↦ by
      rw [hB2 j hj]
      have hj' := Finset.mem_Icc.mp hj
      have hinner : inner ℝ zW (vcp τ d N ex1P 2 j) = 0 := by
        rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
          [rw [hv2_2]; rw [hv2_3]; rw [hv2_4]] <;> rw [inner_vec3] <;> simp
      rw [hinner]; dsimp [TMin, g]; norm_num
  have hζpos : ∀ k : Fin (N - d + 1), 0 < ζ k := fun _ ↦ by dsimp [ζ]; norm_num
  have hωT : ∀ l (hl : l ∈ Finset.Icc d N), ∀ j (hj : j ∈ Finset.Icc (l - d + 2) l),
      ζ ⟨l - d, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Finset.mem_Icc.mp hl).2 d)⟩ - g ≤
        inner ℝ zW (∑ i : Fin (N + 1), BMat τ d N 2 i
          ⟨j, Nat.lt_of_le_of_lt ((Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hl).2)
            (by omega)⟩ • ex1P i.1) := by
    intro l hl j hj
    have hl' := Finset.mem_Icc.mp hl
    have hj' := Finset.mem_Icc.mp hj
    rw [hB2 j (Finset.mem_Icc.mpr ⟨by omega, hj'.2.trans hl'.2⟩)]
    have hinner : inner ℝ zW (vcp τ d N ex1P 2 j) = 0 := by
      rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
        [rw [hv2_2]; rw [hv2_3]; rw [hv2_4]] <;> rw [inner_vec3] <;> simp
    rw [hinner]; dsimp [ζ, g]; norm_num
  have hωJ : ∀ l (hl : l ∈ Finset.Icc d N), ∀ j (hj : j ∈ Finset.Icc (l - d + 3) l),
      ‖∑ i : Fin (N + 1), BMat τ d N 3 i
        ⟨j, Nat.lt_of_le_of_lt ((Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hl).2)
          (by omega)⟩ • ex1P i.1‖ ≤
        ωMax * ζ ⟨l - d,
          Nat.lt_succ_of_le (Nat.sub_le_sub_right (Finset.mem_Icc.mp hl).2 d)⟩ := by
    intro l hl j hj
    have hl' := Finset.mem_Icc.mp hl
    have hj' := Finset.mem_Icc.mp hj
    rw [hB3 j (Finset.mem_Icc.mpr ⟨by omega, hj'.2.trans hl'.2⟩)]
    have hω_lo : 0.025 < ωMax := by have := pi_gt_d2; dsimp [ωMax]; linarith
    have hnorm : ‖vcp τ d N ex1P 3 j‖ ≤ 3 / 12800 := by
      rcases (by omega : j = 3 ∨ j = 4) with rfl | rfl
      · rw [hv3_3, norm_zero]; norm_num
      · rw [hv3_4, PiLp.norm_eq_of_L2]
        simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]; norm_num
    dsimp [ζ]
    calc
      ‖vcp τ d N ex1P 3 j‖ ≤ 3 / 12800 := hnorm
      _ ≤ ωMax * 9.81 := by nlinarith
  have hwp : ∀ i : Fin 1, ‖bsplineCurve τ d N ex1P (tWp i) - pWp i‖ ≤ 0.05 := fun i ↦ by
    have h0 : bsplineCurve τ d N ex1P (τ 0) = ex1P 0 := bsplineCurve_left_endpoint hτ ex1P
    rw [hτ_0] at h0
    have hP0 : ex1P 0 = 0 := by ext k; fin_cases k <;> simp [ex1P]
    simp only [tWp, pWp, h0, hP0, sub_self, norm_zero]
    norm_num
  have hp0 : ∀ r : Fin 1, ∑ j : Fin (N + r.1 + 1), BSpline.basis τ (d - r.1) j.1 (τ 0) •
      (∑ i : Fin (N + 1), BMat τ d N r.1 i j • ex1P i.1) = p0 r := fun r ↦ by
    rcases r with ⟨r, hr⟩
    obtain rfl : r = 0 := by omega
    dsimp only [N]
    rw [left_endpoint_BMat_sum_eq_vcp hτ (by decide : (0 : ℕ) ≤ 4) ex1P, vcp_zero_eq (by decide)]
    ext i
    fin_cases i <;> simp [ex1P, p0, vec3_def]
  have hpf : ∀ r : Fin 1, ∑ j : Fin (N + r.1 + 1), BSpline.clampedBasis τ (d - r.1) N j.1
      (τ (N + d + 1)) • (∑ i : Fin (N + 1), BMat τ d N r.1 i j • ex1P i.1) = pf r := fun r ↦ by
    rcases r with ⟨r, hr⟩
    obtain rfl : r = 0 := by omega
    dsimp only [N, d]
    rw [clamped_right_endpoint_eq_vcp hτ (by decide : (0 : ℕ) ≤ 4) ex1P, vcp_zero_eq (by decide)]
    change ex1P 4 = pf ⟨0, hr⟩
    simp [ex1P, pf]
  have hfeas : FlatSocpFeasible g τ d N Kp vMax εPlan TMin TMaxPlan ωMax 0.05 1 tWp pWp
      0 0 p0 pf ex1P ζ :=
    ⟨hpos, hvel, hang, hTmax, hTmin, hζpos, hωT, hωJ, hwp, hp0, hpf⟩
  have hε0 : 0 < εPlan := by dsimp [εPlan]; positivity
  have hεpi : εPlan < π / 2 := by dsimp [εPlan]; linarith [pi_pos]
  obtain ⟨hsmooth, -, hsafe, -⟩ :=
    thm1 hε0 hεpi hτ (by decide : 4 ≤ d) (convex_closedBall (0 : Vec3) 1) hfeas
  have hIco : Set.Ico (τ 0) (τ (N + d + 1)) = Set.Ico (0 : ℝ) 16 := by
    dsimp only [N, d]; rw [hτ_0, hτ_9]
  have hIoo : Set.Ioo (τ 0) (τ (N + d + 1)) = Set.Ioo (0 : ℝ) 16 := by
    dsimp only [N, d]; rw [hτ_0, hτ_9]
  have hsmooth' : ContDiffOn ℝ (d - 1) rRef (Set.Ico (0 : ℝ) 16) := by
    rw [hIco] at hsmooth
    exact hsmooth
  have hsafe' : ∀ t ∈ Set.Ico (0 : ℝ) 16,
      (bsplineStateInput g τ d N ex1P t).1 ∈ safeStateSet Kp vMax εPlan ∧
      (bsplineStateInput g τ d N ex1P t).2 ∈ safeInputSet TMin TMaxPlan ωMax := fun t ht ↦
    hsafe t (hIco.symm ▸ ht)
  let S_acc : Set Vec3 := {p | |p 0| ≤ 9 / 3200 ∧ p 1 = 0 ∧ p 2 = 0}
  have hS_acc_conv : Convex ℝ S_acc := fun x hx y hy u v hu hv huv ↦ by
    simp only [S_acc, Set.mem_ofPred_eq] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        |u * x 0 + v * y 0| ≤ |u * x 0| + |v * y 0| := abs_add_le _ _
        _ = u * |x 0| + v * |y 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * (9 / 3200) + v * (9 / 3200) := by gcongr; exacts [hx.1, hy.1]
        _ = 9 / 3200 := by linear_combination (9 / 3200 : ℝ) * huv
    · simp [PiLp.add_apply, PiLp.smul_apply, hx.2.1, hy.2.1]
    · simp [PiLp.add_apply, PiLp.smul_apply, hx.2.2, hy.2.2]
  have hacc_mem : ∀ t ∈ Set.Ico (0 : ℝ) 16, rRef'' t ∈ S_acc := fun t ht ↦ by
    refine (inclusion_prop hτ.1 (by omega : 2 ≤ d) ex1P hS_acc_conv).1 (fun j hj ↦ ?_) t
      (hIco.symm ▸ ht)
    rw [Finset.mem_Icc] at hj
    rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl <;>
      [rw [hv2_2]; rw [hv2_3]; rw [hv2_4]] <;> simp [S_acc] <;> norm_num
  have hrR_c : ContinuousOn rRef (Set.Ico (0 : ℝ) 16) := by
    have heq : rRef = bsplineDerivCurve τ d N ex1P 0 :=
      funext fun t ↦ (bsplineDerivCurve_zero τ d N ex1P t).symm
    rw [heq, ← hIco]
    exact continuousOn_bsplineDerivCurve hτ (by omega : 0 < d) ex1P
  have hrR'_c : ContinuousOn rRef' (Set.Ico (0 : ℝ) 16) := by
    dsimp only [rRef']
    rw [← hIco]
    exact continuousOn_bsplineDerivCurve hτ (by omega : 1 < d) ex1P
  have hrR_d : ∀ s ∈ Set.Ico (0 : ℝ) 16, HasDerivWithinAt rRef (rRef' s) (Set.Ici s) s := by
    intro s hs
    have heq : rRef = bsplineDerivCurve τ d N ex1P 0 :=
      funext fun t ↦ (bsplineDerivCurve_zero τ d N ex1P t).symm
    rw [heq]
    dsimp only [rRef']
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [← hτ_0]; exact hasDerivWithinAt_Ici_bsplineDerivCurve hτ.1 (by omega : 0 < d) ex1P (τ 0)
    · have hs' : s ∈ Set.Ioo (τ 0) (τ (N + d + 1)) := hIoo.symm ▸ ⟨hgt, hs.2⟩
      exact (hasDerivAt_bsplineDerivCurve_Ioo hτ (by omega : 0 + 1 < d) ex1P hs').hasDerivWithinAt
  have hrR'_d : ∀ s ∈ Set.Ico (0 : ℝ) 16, HasDerivWithinAt rRef' (rRef'' s) (Set.Ici s) s := by
    intro s hs
    dsimp only [rRef', rRef'']
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [← hτ_0]; exact hasDerivWithinAt_Ici_bsplineDerivCurve hτ.1 (by omega : 1 < d) ex1P (τ 0)
    · have hs' : s ∈ Set.Ioo (τ 0) (τ (N + d + 1)) := hIoo.symm ▸ ⟨hgt, hs.2⟩
      exact (hasDerivAt_bsplineDerivCurve_Ioo hτ (by omega : 1 + 1 < d) ex1P hs').hasDerivWithinAt
  have hμ_feas : ∀ s ∈ Set.Ico (0 : ℝ) 16,
      rRef'' s ∈
        cbfFeasibleSet a₁ a₂ δ rRef rRef' rRef'' s (mkReducedState (rRef s) (rRef' s)) := by
    intro s _
    rw [mem_cbfFeasibleSet_iff]
    intro q
    simp only [cbfLow_def, cbfHigh_def, reducedPos_mkReducedState, reducedVel_mkReducedState,
      sub_self, mul_zero, add_zero, zero_sub, mem_Icc]
    constructor <;> dsimp [a₂, δ] <;> norm_num
  have hT_ref : ∀ t ∈ Set.Ico (0 : ℝ) 16,
      flatThrust g (rRef'' t) ≤ TMaxTrack - 4 * √3 * δ * a₂ := fun t ht ↦ by
    obtain ⟨h0, h1, h2⟩ := hacc_mem t ht
    have hsq : flatThrust g (rRef'' t) ^ 2 ≤ 10 ^ 2 := by
      rw [flatThrust_def, Real.sq_sqrt (by positivity), h1, h2]
      have h0sq : rRef'' t 0 ^ 2 ≤ (9 / 3200) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
      dsimp [g]; nlinarith
    have hT10 : flatThrust g (rRef'' t) ≤ 10 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have h3 : √3 < 1.74 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    have hmargin : 4 * √3 * δ * a₂ = 3.2 * √3 := by dsimp [δ, a₂]; ring
    have h10 : (10 : ℝ) ≤ TMaxTrack - 3.2 * √3 := by dsimp [TMaxTrack]; linarith
    rw [hmargin]
    exact hT10.trans h10
  have heul_ref : ∀ t ∈ Set.Ico (0 : ℝ) 16,
      ‖coneMatrixAMul εTrack (rRef'' t)‖ ≤
        rRef'' t 2 + g - 4 * δ * a₂ * (1 + |cos εTrack / sin εTrack| * √2) := fun t ht ↦ by
    obtain ⟨h0, h1, h2⟩ := hacc_mem t ht
    have hcot : |cos εTrack / sin εTrack| = 1 / √3 := by
      dsimp [εTrack]
      rw [cos_pi_div_three, sin_pi_div_three, abs_of_pos (by positivity)]
      field_simp
    have hcone_le : ‖coneMatrixAMul εTrack (rRef'' t)‖ ≤ 9 / 3200 := by
      have hsq3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
      have hinv : 1 / √3 ≤ 1 := div_le_one_of_le₀ hsq3 (Real.sqrt_nonneg _)
      have habs : |(1 / √3) * rRef'' t 0| ≤ 9 / 3200 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul hinv h0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      rw [coneMatrixAMul_apply, h1, mul_zero, PiLp.norm_eq_of_L2]
      simpa [Fin.sum_univ_three, vec3_def, Real.sqrt_sq_eq_abs, hcot] using habs
    have h2b : √2 < 1.5 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
    have h3b : 1.7 < √3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hfrac : 1 / √3 < 0.6 := (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    have hmul : 1 / √3 * √2 < 0.6 * 1.5 :=
      mul_lt_mul' hfrac.le h2b (Real.sqrt_nonneg _) (by positivity)
    have hmargin : 4 * δ * a₂ * (1 + (1 / √3) * √2) = 3.2 + 3.2 * ((1 / √3) * √2) := by
      dsimp [δ, a₂]; ring
    rw [hcot, hmargin, h2]; dsimp [g]; linarith
  have htrack := input_safeguard_prop (by norm_num : (0 : ℝ) < a₁) (by norm_num : (0 : ℝ) < a₂)
    (by norm_num : (0 : ℝ) < δ) (show (2 : ℝ) + 4 = a₁ by dsimp [a₁]; norm_num)
    (show (2 : ℝ) * 4 = a₂ by dsimp [a₂]; norm_num)
    (by dsimp [εTrack]; positivity) (by dsimp [εTrack]; linarith [pi_pos])
    hrR_c hrR'_c hrR_c hrR'_c hrR_d hrR'_d hrR_d hrR'_d hμ_feas
    (fun q ↦ by dsimp [δ]; norm_num) (fun q ↦ by dsimp [δ]; norm_num)
    (fun q ↦ by dsimp [a₁, a₂, δ]; norm_num) hT_ref heul_ref
  exact ⟨hτ, hv2_ne, hv3_ne, hfeas, hsmooth', hsafe', htrack⟩

/-- **Example 1 Tables 1–2 parameters**: `N = 40, d = 5, τ₀ = 0, τ_v = 30, δ = 0.1, a₁ = 6,
a₂ = 8` satisfies `IsClampedUniform`, `N - d + 1 = 36` (`ζ ∈ ℝ³⁶`), exact tracking velocity
error bound `2 δ a₂ / a₁ = 4 / 15`, and continuous-time safety for any feasible `(P, ζ)` of
`\eqref{FLAT-SOCP}`. -/
theorem example1_table_params :
    let g : ℝ := 9.81
    let d : ℕ := 5
    let N : ℕ := 40
    let τ : ℕ → ℝ := BSpline.clampedUniformKnot N d 0 30
    let Kp : Set Vec3 := Set.univ
    let vMax : ℝ := 0.5
    let ε : ℝ := 1.75 * π / 180
    let TMin : ℝ := 9.7
    let TMax : ℝ := 9.9
    let ωMax : ℝ := 1.5 * π / 180
    let dWp : ℝ := 0.05
    let tWp : Fin 8 → ℝ := ![4.5, 7.8, 12.6, 15.3, 18, 21, 24, 27]
    let pWp : Fin 8 → Vec3 :=
      ![vec3 (-0.15) 0.25 0.25, vec3 (-0.75) 0.6 0.5, vec3 0.65 (-0.65) 0.25,
        vec3 0.65 0.5 0.25, vec3 (-0.5) 0.5 0.75, vec3 (-0.6) (-0.6) 0.5,
        vec3 0.4 (-0.4) 0.4, vec3 0.25 0.25 0.25]
    let p0 : Fin 5 → Vec3 := fun _ ↦ 0
    let pf : Fin 5 → Vec3 := fun _ ↦ 0
    let δ : ℝ := 0.1
    let a₁ : ℝ := 6
    let a₂ : ℝ := 8
    IsClampedUniform τ d N ∧
      N - d + 1 = 36 ∧
      (∀ i : Fin 8, tWp i ∈ Set.Ioo (0 : ℝ) 30) ∧
      (2 * δ * a₂ / a₁ = 4 / 15 ∧ 4 * δ * a₂ = 16 / 5) ∧
      (∀ (P : ℕ → Vec3) (ζ : Fin (N - d + 1) → ℝ),
        FlatSocpFeasible g τ d N Kp vMax ε TMin TMax ωMax dWp 8 tWp pWp 4 4 p0 pf P ζ →
        ContDiffOn ℝ 4 (bsplineCurve τ d N P) (Set.Ico (0 : ℝ) 30) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 30,
          (bsplineStateInput g τ d N P t).1 ∈ safeStateSet Kp vMax ε ∧
          (bsplineStateInput g τ d N P t).2 ∈ safeInputSet TMin TMax ωMax)) := by
  intro g d N τ Kp vMax ε TMin TMax ωMax dWp tWp pWp p0 pf δ a₁ a₂
  have hτ := isClampedUniform_clampedUniformKnot (by decide : 0 < d) (by decide : d ≤ N)
    (by norm_num : (0 : ℝ) < 30)
  have hτ0 : τ 0 = 0 := BSpline.clampedUniformKnot_of_le N d 0 30 (by decide)
  have hτv : τ (N + d + 1) = 30 :=
    BSpline.clampedUniformKnot_of_ge (by decide : d ≤ N) 0 30 (by decide)
  refine ⟨hτ, rfl, fun i ↦ ?_, ⟨by norm_num [δ, a₁, a₂], by norm_num [δ, a₂]⟩,
    fun P ζ hfeas ↦ ?_⟩
  · fin_cases i <;> simp [tWp] <;> norm_num
  · have hε0 : 0 < ε := by dsimp [ε]; positivity
    have hεpi : ε < π / 2 := by dsimp [ε]; linarith [pi_pos]
    obtain ⟨hsmooth, -, hsafe, -⟩ := thm1 hε0 hεpi hτ (by decide : 4 ≤ d) convex_univ hfeas
    have hIco : Set.Ico (τ 0) (τ (N + d + 1)) = Set.Ico (0 : ℝ) 30 := by rw [hτ0, hτv]
    have hsmooth' : ContDiffOn ℝ 4 (bsplineCurve τ d N P) (Set.Ico (0 : ℝ) 30) := by
      rw [hIco] at hsmooth
      exact hsmooth
    exact ⟨hsmooth', fun t ht ↦ hsafe t (hIco.symm ▸ ht)⟩

end Papers.arxiv_2111_00951
