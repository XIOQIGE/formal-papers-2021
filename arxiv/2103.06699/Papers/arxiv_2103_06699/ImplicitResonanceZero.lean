module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2103_06699.DMatrix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Implicit Function Persistence of `𝒟±`-Zeros and Coupled Resonance Matrices

This module formalizes in Lean under standard Lean axioms the implicit function theorem
persistence arguments and coupled `2 × 2` Jacobian `𝒟±`-matrix criteria used in Section 4 of
A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded solutions to a system of coupled asymmetric
oscillators at resonance* (`arXiv:2103.06699v1`).

## Main declarations

- **Diagonal invertibility and partial Jacobian calculus**:
  - `planarJacobian_neg_apply`: sign reversal
    `planarJacobian (fun θ ↦ -L θ) ω = -planarJacobian L ω`.
  - `isInvertible_toEuclideanCLM_diagonal`: invertibility of `Matrix.toEuclideanCLM (diagonal d)`
    whenever `d 0 ≠ 0` and `d 1 ≠ 0`.
  - `fderiv_comp_inr_eq_toEuclideanCLM_planarJacobian`, `planarJacobian_snd_apply`,
    `continuous_planarJacobian_snd`: partial Fréchet derivative slicing and joint continuity of
    `(v, θ) ↦ planarJacobian (fun θ' ↦ H (v, θ')) θ` for `C¹` maps `H`.
- **2D Implicit Function Theorem persistence of `𝒟±`-zeros (`\label{cor-piccolo}`)**:
  - `exists_zero_and_isDPlus_of_contDiff_diag_neg`: for a `C¹` map `H` vanishing at `(0, ω₀)`
    with negative diagonal partial Jacobian at `(0, ω₀)`, all sufficiently small `v` admit a zero
    `ω` with `IsDPlus` partial Jacobian.
  - `exists_zero_and_isDMinus_of_contDiff_diag_pos`: dual statement for positive diagonal partial
    Jacobian producing `IsDMinus`.
- **Coupled `𝒟±`-matrix criteria (`\label{cor-coeffnullo}`, `\label{cor-noJo}`)**:
  - `IsDPlus.smul`, `IsDMinus.smul`: positive scalar invariance of `IsDPlus` and `IsDMinus`.
  - `isDPlus_of_offDiag_neg_diag`, `isDMinus_of_offDiag_neg_diag`: dominance criterion when
    `A 0 1 = -A 0 0` and `|A 1 0| < |A 1 1|`.
  - `symmetricCoupledMatrix`, `isDPlus_symmetricCoupledMatrix`,
    `isDMinus_symmetricCoupledMatrix`, `isDPlus_of_symmetricCoupledEntries`,
    `isDMinus_of_symmetricCoupledEntries`, `sqrt_two_div_half_eq_inv_sqrt_two_mul`: exact `3 / 16`
    threshold bounds for the symmetric coupled case, with positive and sharpness benchmarks.

## Source correspondence

- Corollary 4.3 (`\label{cor-piccolo}`) and following dual remark:
  `exists_zero_and_isDPlus_of_contDiff_diag_neg`, `exists_zero_and_isDMinus_of_contDiff_diag_pos`.
- Corollary 4.6 (`\label{cor-coeffnullo}`): `isDPlus_of_offDiag_neg_diag`,
  `isDMinus_of_offDiag_neg_diag`.
- Corollary 4.7 (`\label{cor-noJo}`): `symmetricCoupledMatrix`,
  `isDPlus_symmetricCoupledMatrix`, `isDMinus_symmetricCoupledMatrix`,
  `isDPlus_of_symmetricCoupledEntries`, `isDMinus_of_symmetricCoupledEntries`.
-/

public section

namespace Papers.arxiv_2103_06699

open scoped Topology

/-! ### Diagonal invertibility and partial Jacobian calculus -/

/-- Negating a planar map pointwise negates its `2 × 2` Jacobian matrix. -/
theorem planarJacobian_neg_apply
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    planarJacobian (fun θ ↦ -L θ) ω = -planarJacobian L ω := by
  ext i j
  change planarJacobian (-L) ω i j = -planarJacobian L ω i j
  simp [planarJacobian_apply, fderiv_neg]

/-- The continuous linear endomorphism on `EuclideanSpace ℝ (Fin 2)` associated with a
`2 × 2` diagonal matrix with nonzero diagonal entries is invertible. -/
theorem isInvertible_toEuclideanCLM_diagonal {d : Fin 2 → ℝ}
    (hd0 : d 0 ≠ 0) (hd1 : d 1 ≠ 0) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)).IsInvertible := by
  let dInv : Fin 2 → ℝ := fun i ↦ (d i)⁻¹
  have hmul : Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dInv, hd0, hd1]
  have hmul' : Matrix.diagonal dInv * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dInv, hd0, hd1]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal dInv)) ?_ ?_
  · rw [← ContinuousLinearMap.mul_def, ← map_mul, hmul, map_one]
    rfl
  · rw [← ContinuousLinearMap.mul_def, ← map_mul, hmul', map_one]
    rfl

/-- At a point `(v, θ)` of differentiability of `H`, the second partial Fréchet derivative
`fderiv ℝ H (v, θ) ∘L ContinuousLinearMap.inr ...` coincides with
`Matrix.toEuclideanCLM (planarJacobian (fun θ' ↦ H (v, θ')) θ)`. -/
theorem fderiv_comp_inr_eq_toEuclideanCLM_planarJacobian
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v θ : EuclideanSpace ℝ (Fin 2)} (hH : DifferentiableAt ℝ H (v, θ)) :
    fderiv ℝ H (v, θ) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (planarJacobian (fun θ' ↦ H (v, θ')) θ) := by
  have hslice :
      HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ (v, θ'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) θ := by
    change HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ (v, θ'))
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) θ
    exact (hasFDerivAt_const v θ).prodMk (hasFDerivAt_id θ)
  have hcomp :
      HasFDerivAt (fun θ' ↦ H (v, θ'))
        (fderiv ℝ H (v, θ) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) θ :=
    hH.hasFDerivAt.comp θ hslice
  rw [toEuclideanCLM_planarJacobian, hcomp.fderiv]

/-- Entrywise formula for the second partial `planarJacobian` of a differentiable bivariate
map. -/
theorem planarJacobian_snd_apply
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v θ : EuclideanSpace ℝ (Fin 2)} (hH : DifferentiableAt ℝ H (v, θ)) (i j : Fin 2) :
    planarJacobian (fun θ' ↦ H (v, θ')) θ i j =
      (fderiv ℝ H (v, θ) (0, EuclideanSpace.single j 1)) i := by
  have hclm :
      fderiv ℝ (fun θ' ↦ H (v, θ')) θ =
        fderiv ℝ H (v, θ) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := by
    rw [← toEuclideanCLM_planarJacobian, fderiv_comp_inr_eq_toEuclideanCLM_planarJacobian hH]
  rw [planarJacobian_apply, hclm]
  rfl

/-- If `H` is `C¹` on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`, then the second
partial Jacobian `(v, θ) ↦ planarJacobian (fun θ' ↦ H (v, θ')) θ` is jointly continuous. -/
theorem continuous_planarJacobian_snd
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hH : ContDiff ℝ 1 H) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarJacobian (fun θ' ↦ H (p.1, θ')) p.2 := by
  have hdiff : Differentiable ℝ H := hH.differentiable_one
  have hfderiv : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  refine continuous_matrix fun i j ↦ ?_
  have hfun :
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          planarJacobian (fun θ' ↦ H (p.1, θ')) p.2 i j) =
        fun p ↦ (fderiv ℝ H p (0, EuclideanSpace.single j 1)) i := by
    ext p
    exact planarJacobian_snd_apply (hdiff p) i j
  rw [hfun]
  exact (PiLp.continuous_apply 2 _ i).comp (hfderiv.clm_apply continuous_const)

/-! ### Implicit function persistence of `𝒟±`-zeros -/

private lemma norm_lt_of_abs_lt_half {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hv0 : |v 0| < r / 2) (hv1 : |v 1| < r / 2) :
    ‖v‖ < r := by
  have hnorm_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have h0_sq : (v 0) ^ 2 < (r / 2) ^ 2 := by
    simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (v 0)]) hv0
  have h1_sq : (v 1) ^ 2 < (r / 2) ^ 2 := by
    simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (v 1)]) hv1
  have hsq_lt : ‖v‖ ^ 2 < r ^ 2 := by
    rw [hnorm_sq]
    nlinarith [sq_pos_of_pos hr]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq_lt

/-- 2D implicit function persistence of zeros with `𝒟⁺` Jacobian: if `H` is `C¹`, `H (0, ω₀) = 0`,
and the second partial Jacobian of `H` at `(0, ω₀)` is diagonal with strictly negative entries,
then for all sufficiently small `v`, there exists `ω` with `H (v, ω) = 0` and
`IsDPlus (planarJacobian (fun θ ↦ H (v, θ)) ω)`. -/
theorem exists_zero_and_isDPlus_of_contDiff_diag_neg
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω₀ : EuclideanSpace ℝ (Fin 2)} {d : Fin 2 → ℝ}
    (hH_c1 : ContDiff ℝ 1 H)
    (hH_zero : H (0, ω₀) = 0)
    (hH_jac : planarJacobian (fun θ ↦ H (0, θ)) ω₀ = Matrix.diagonal d)
    (hd0 : d 0 < 0) (hd1 : d 1 < 0) :
    ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin 2), |v 0| < δ → |v 1| < δ →
      ∃ ω : EuclideanSpace ℝ (Fin 2),
        H (v, ω) = 0 ∧ IsDPlus (planarJacobian (fun θ ↦ H (v, θ)) ω) := by
  have hH_at : ContDiffAt ℝ 1 H (0, ω₀) := hH_c1.contDiffAt
  have hinv :
      (fderiv ℝ H (0, ω₀) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).IsInvertible := by
    rw [fderiv_comp_inr_eq_toEuclideanCLM_planarJacobian (hH_c1.differentiable_one (0, ω₀)),
      hH_jac]
    exact isInvertible_toEuclideanCLM_diagonal hd0.ne hd1.ne
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    hH_at.implicitFunction one_ne_zero hinv
  have hψ0 : ψ 0 = ω₀ := hH_at.implicitFunction_apply_self one_ne_zero hinv
  have hψ_zero : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), H (v, ψ v) = 0 := by
    filter_upwards [hH_at.eventually_apply_implicitFunction one_ne_zero hinv] with v hv
    exact hv.trans hH_zero
  have hψ_cont : ContinuousAt ψ 0 :=
    (hH_at.contDiffAt_implicitFunction one_ne_zero hinv).continuousAt
  have hJ_cont :
      ContinuousAt (fun v ↦ planarJacobian (fun θ ↦ H (v, θ)) (ψ v)) 0 :=
    (continuous_planarJacobian_snd hH_c1).continuousAt.comp (continuousAt_id.prodMk hψ_cont)
  have hJ0_dplus : IsDPlus (planarJacobian (fun θ ↦ H (0, θ)) (ψ 0)) := by
    rw [hψ0, hH_jac, isDPlus_diagonal_iff]
    exact ⟨hd0, hd1⟩
  have hψ_dplus :
      ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        IsDPlus (planarJacobian (fun θ ↦ H (v, θ)) (ψ v)) :=
    hJ_cont.eventually_mem (isOpen_setOf_isDPlus.mem_nhds hJ0_dplus)
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff_ball.mp (hψ_zero.and hψ_dplus)
  refine ⟨r / 2, half_pos hr_pos, fun v hv0 hv1 ↦ ⟨ψ v, ?_⟩⟩
  refine hr_mem v ?_
  rw [Metric.mem_ball, dist_zero_right]
  exact norm_lt_of_abs_lt_half hr_pos hv0 hv1

/-- Dual 2D implicit function persistence of zeros with `𝒟⁻` Jacobian: if `H` is `C¹`,
`H (0, ω₀) = 0`, and the second partial Jacobian of `H` at `(0, ω₀)` is diagonal with strictly
positive entries, then for all sufficiently small `v`, there exists `ω` with `H (v, ω) = 0` and
`IsDMinus (planarJacobian (fun θ ↦ H (v, θ)) ω)`. -/
theorem exists_zero_and_isDMinus_of_contDiff_diag_pos
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω₀ : EuclideanSpace ℝ (Fin 2)} {d : Fin 2 → ℝ}
    (hH_c1 : ContDiff ℝ 1 H)
    (hH_zero : H (0, ω₀) = 0)
    (hH_jac : planarJacobian (fun θ ↦ H (0, θ)) ω₀ = Matrix.diagonal d)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) :
    ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin 2), |v 0| < δ → |v 1| < δ →
      ∃ ω : EuclideanSpace ℝ (Fin 2),
        H (v, ω) = 0 ∧ IsDMinus (planarJacobian (fun θ ↦ H (v, θ)) ω) := by
  let Hneg : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ -H p
  have hHneg_c1 : ContDiff ℝ 1 Hneg := hH_c1.neg
  have hHneg_zero : Hneg (0, ω₀) = 0 := by simp [Hneg, hH_zero]
  have hHneg_jac : planarJacobian (fun θ ↦ Hneg (0, θ)) ω₀ = Matrix.diagonal (-d) := by
    rw [show (fun θ ↦ Hneg (0, θ)) = fun θ ↦ -(H (0, θ)) from rfl,
      planarJacobian_neg_apply, hH_jac]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_zero_and_isDPlus_of_contDiff_diag_neg
    hHneg_c1 hHneg_zero hHneg_jac (neg_lt_zero.mpr hd0) (neg_lt_zero.mpr hd1)
  refine ⟨δ, hδ_pos, fun v hv0 hv1 ↦ ?_⟩
  obtain ⟨ω, hω_zero, hω_dplus⟩ := hδ v hv0 hv1
  refine ⟨ω, neg_eq_zero.mp hω_zero, ?_⟩
  rw [show (fun θ ↦ Hneg (v, θ)) = fun θ ↦ -(H (v, θ)) from rfl,
    planarJacobian_neg_apply, isDPlus_neg_iff] at hω_dplus
  exact hω_dplus

/-! ### Coupled Jacobian `𝒟±`-matrix criteria -/

/-- Positive scalar multiplication preserves `IsDPlus`. -/
theorem IsDPlus.smul {A : Matrix (Fin 2) (Fin 2) ℝ} {α : ℝ}
    (hA : IsDPlus A) (hα : 0 < α) : IsDPlus (α • A) := by
  rw [isDPlus_iff] at hA ⊢
  obtain ⟨h00, h11, hcouple⟩ := hA
  refine ⟨mul_neg_of_pos_of_neg hα h00, mul_neg_of_pos_of_neg hα h11, ?_⟩
  have hLHS :
      (α • A) 0 1 * (α • A) 1 1 + (α • A) 0 0 * (α • A) 1 0 =
        α ^ 2 * (A 0 1 * A 1 1 + A 0 0 * A 1 0) := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hRHS : 2 * (α • A) 0 0 * (α • A) 1 1 = α ^ 2 * (2 * A 0 0 * A 1 1) := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hLHS, hRHS, abs_mul, abs_of_pos (sq_pos_of_pos hα)]
  exact mul_lt_mul_of_pos_left hcouple (sq_pos_of_pos hα)

/-- Positive scalar multiplication preserves `IsDMinus`. -/
theorem IsDMinus.smul {A : Matrix (Fin 2) (Fin 2) ℝ} {α : ℝ}
    (hA : IsDMinus A) (hα : 0 < α) : IsDMinus (α • A) := by
  rw [← isDPlus_neg_iff, ← smul_neg]
  exact hA.neg.smul hα

/-- Row-skew dominance criterion for `IsDPlus`: if `A 0 0 < 0`, `A 1 1 < 0`, `A 0 1 = -A 0 0`,
and `|A 1 0| < |A 1 1|`, then `IsDPlus A`. -/
theorem isDPlus_of_offDiag_neg_diag {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 < 0) (h11 : A 1 1 < 0) (h01 : A 0 1 = -A 0 0) (h10 : |A 1 0| < |A 1 1|) :
    IsDPlus A := by
  rw [isDPlus_iff]
  refine ⟨h00, h11, ?_⟩
  have hLHS : A 0 1 * A 1 1 + A 0 0 * A 1 0 = (-A 0 0) * (A 1 1 - A 1 0) := by
    rw [h01]
    ring
  have ha0 : 0 < -A 0 0 := neg_pos.mpr h00
  have h11_abs : |A 1 1| = -A 1 1 := abs_of_neg h11
  have hsub : |A 1 1 - A 1 0| < 2 * (-A 1 1) := by
    calc
      |A 1 1 - A 1 0| ≤ |A 1 1| + |A 1 0| := abs_sub _ _
      _ < |A 1 1| + |A 1 1| := by linarith
      _ = 2 * (-A 1 1) := by rw [h11_abs]; ring
  calc
    |A 0 1 * A 1 1 + A 0 0 * A 1 0|
        = |(-A 0 0) * (A 1 1 - A 1 0)| := by rw [hLHS]
    _ = (-A 0 0) * |A 1 1 - A 1 0| := by rw [abs_mul, abs_of_pos ha0]
    _ < (-A 0 0) * (2 * (-A 1 1)) := mul_lt_mul_of_pos_left hsub ha0
    _ = 2 * A 0 0 * A 1 1 := by ring

/-- Dual row-skew dominance criterion for `IsDMinus`: if `0 < A 0 0`, `0 < A 1 1`,
`A 0 1 = -A 0 0`, and `|A 1 0| < |A 1 1|`, then `IsDMinus A`. -/
theorem isDMinus_of_offDiag_neg_diag {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 < A 0 0) (h11 : 0 < A 1 1) (h01 : A 0 1 = -A 0 0) (h10 : |A 1 0| < |A 1 1|) :
    IsDMinus A := by
  rw [← isDPlus_neg_iff]
  refine isDPlus_of_offDiag_neg_diag (neg_lt_zero.mpr h00) (neg_lt_zero.mpr h11) ?_ ?_
  · simp [h01]
  · simpa [Matrix.neg_apply, abs_neg] using h10

/-- The coupled `2 × 2` Jacobian matrix `α • [[s * 2 * φ₁, -(s * 2 * φ₁)], [s * 2 * φ₂,
σ * (P / 2) - s * 2 * φ₂]]` arising in the symmetric resonance case (`a₁ = b₁ = a₂ = b₂ = n²`,
`\widehat{p}_{1,n} = 0`). -/
noncomputable def symmetricCoupledMatrix (α s σ φ₁ φ₂ P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  α • Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => s * 2 * φ₁
    | 0, 1 => -(s * 2 * φ₁)
    | 1, 0 => s * 2 * φ₂
    | 1, 1 => σ * (P / 2) - s * 2 * φ₂

/-- Definitional expansion of `symmetricCoupledMatrix`. -/
theorem symmetricCoupledMatrix_def (α s σ φ₁ φ₂ P : ℝ) :
    symmetricCoupledMatrix α s σ φ₁ φ₂ P =
      α • Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => s * 2 * φ₁
        | 0, 1 => -(s * 2 * φ₁)
        | 1, 0 => s * 2 * φ₂
        | 1, 1 => σ * (P / 2) - s * 2 * φ₂ := by
  rfl

@[simp, grind =]
theorem symmetricCoupledMatrix_zero_zero (α s σ φ₁ φ₂ P : ℝ) :
    symmetricCoupledMatrix α s σ φ₁ φ₂ P 0 0 = α * (s * 2 * φ₁) := by
  rfl

@[simp, grind =]
theorem symmetricCoupledMatrix_zero_one (α s σ φ₁ φ₂ P : ℝ) :
    symmetricCoupledMatrix α s σ φ₁ φ₂ P 0 1 = α * (-(s * 2 * φ₁)) := by
  rfl

@[simp, grind =]
theorem symmetricCoupledMatrix_one_zero (α s σ φ₁ φ₂ P : ℝ) :
    symmetricCoupledMatrix α s σ φ₁ φ₂ P 1 0 = α * (s * 2 * φ₂) := by
  rfl

@[simp, grind =]
theorem symmetricCoupledMatrix_one_one (α s σ φ₁ φ₂ P : ℝ) :
    symmetricCoupledMatrix α s σ φ₁ φ₂ P 1 1 = α * (σ * (P / 2) - s * 2 * φ₂) := by
  rfl

/-- Negating `symmetricCoupledMatrix` reverses the sign parameters `s` and `σ`. -/
theorem neg_symmetricCoupledMatrix (α s σ φ₁ φ₂ P : ℝ) :
    -symmetricCoupledMatrix α s σ φ₁ φ₂ P =
      symmetricCoupledMatrix α (-s) (-σ) φ₁ φ₂ P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

private lemma abs_unit_sign_eq_one {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Sharp `3 / 16` coupling criterion for `IsDPlus` in the symmetric resonance case: when `0 < α`,
`s = ±1`, `s * φ₁ < 0`, `0 < P`, and `|φ₂| < (3 / 16 : ℝ) * P`, the matrix
`symmetricCoupledMatrix α s (-1) φ₁ φ₂ P` is a `𝒟⁺`-matrix. -/
theorem isDPlus_symmetricCoupledMatrix {α s φ₁ φ₂ P : ℝ}
    (hα : 0 < α) (hs : s = 1 ∨ s = -1) (hφ₁ : s * φ₁ < 0)
    (hP : 0 < P) (hφ₂ : |φ₂| < (3 / 16 : ℝ) * P) :
    IsDPlus (symmetricCoupledMatrix α s (-1) φ₁ φ₂ P) := by
  have h1 : IsDPlus (symmetricCoupledMatrix 1 s (-1) φ₁ φ₂ P) := by
    rw [isDPlus_iff]
    simp only [symmetricCoupledMatrix_zero_zero, symmetricCoupledMatrix_zero_one,
      symmetricCoupledMatrix_one_zero, symmetricCoupledMatrix_one_one, one_mul]
    have hs_abs : |s| = 1 := abs_unit_sign_eq_one hs
    have h00 : s * 2 * φ₁ < 0 := by linarith
    have h_abs2 : |s * 2 * φ₂| < (3 / 8 : ℝ) * P := by
      calc
        |s * 2 * φ₂| = |s| * 2 * |φ₂| := by
          rw [abs_mul, abs_mul, abs_two]
        _ = 2 * |φ₂| := by rw [hs_abs, one_mul]
        _ < 2 * ((3 / 16 : ℝ) * P) := by linarith
        _ = (3 / 8 : ℝ) * P := by ring
    have h11 : -1 * (P / 2) - s * 2 * φ₂ < 0 := by
      have hle : -(s * 2 * φ₂) < (3 / 8 : ℝ) * P := (neg_le_abs _).trans_lt h_abs2
      linarith
    refine ⟨h00, h11, ?_⟩
    have hLHS :
        (-(s * 2 * φ₁)) * (-1 * (P / 2) - s * 2 * φ₂) + (s * 2 * φ₁) * (s * 2 * φ₂) =
          -( -(s * φ₁) * (P + s * 8 * φ₂) ) := by
      ring
    have hRHS :
        2 * (s * 2 * φ₁) * (-1 * (P / 2) - s * 2 * φ₂) =
          -(s * φ₁) * (2 * P + s * 8 * φ₂) := by
      ring
    have hu : 0 < -(s * φ₁) := neg_pos.mpr hφ₁
    have h_abs8 : |s * 8 * φ₂| < (3 / 2 : ℝ) * P := by
      calc
        |s * 8 * φ₂| = |s| * 8 * |φ₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        _ = 8 * |φ₂| := by rw [hs_abs, one_mul]
        _ < 8 * ((3 / 16 : ℝ) * P) := by linarith
        _ = (3 / 2 : ℝ) * P := by ring
    have hlo : -(3 / 2 : ℝ) * P < s * 8 * φ₂ := by
      linarith [(abs_lt.mp h_abs8).1]
    have hcore : |P + s * 8 * φ₂| < 2 * P + s * 8 * φ₂ :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [hLHS, hRHS, abs_neg, abs_mul, abs_of_pos hu]
    exact mul_lt_mul_of_pos_left hcore hu
  have hsmul :
      symmetricCoupledMatrix α s (-1) φ₁ φ₂ P =
        α • symmetricCoupledMatrix 1 s (-1) φ₁ φ₂ P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsmul]
  exact h1.smul hα

/-- Dual sharp `3 / 16` coupling criterion for `IsDMinus` in the symmetric resonance case: when
`0 < α`, `s = ±1`, `0 < s * φ₁`, `0 < P`, and `|φ₂| < (3 / 16 : ℝ) * P`, the matrix
`symmetricCoupledMatrix α s 1 φ₁ φ₂ P` is a `𝒟⁻`-matrix. -/
theorem isDMinus_symmetricCoupledMatrix {α s φ₁ φ₂ P : ℝ}
    (hα : 0 < α) (hs : s = 1 ∨ s = -1) (hφ₁ : 0 < s * φ₁)
    (hP : 0 < P) (hφ₂ : |φ₂| < (3 / 16 : ℝ) * P) :
    IsDMinus (symmetricCoupledMatrix α s 1 φ₁ φ₂ P) := by
  rw [← isDPlus_neg_iff, neg_symmetricCoupledMatrix]
  have hns : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl
    · right; rfl
    · left; ring
  have hnφ₁ : (-s) * φ₁ < 0 := by linarith
  simpa using isDPlus_symmetricCoupledMatrix hα hns hnφ₁ hP hφ₂

/-- Entrywise `IsDPlus` criterion for an arbitrary `2 × 2` matrix matching
`symmetricCoupledMatrix α s (-1) φ₁ φ₂ P`. -/
theorem isDPlus_of_symmetricCoupledEntries {A : Matrix (Fin 2) (Fin 2) ℝ}
    {α s φ₁ φ₂ P : ℝ} (hα : 0 < α) (hs : s = 1 ∨ s = -1) (hφ₁ : s * φ₁ < 0)
    (hP : 0 < P) (hφ₂ : |φ₂| < (3 / 16 : ℝ) * P)
    (h00 : A 0 0 = α * (s * 2 * φ₁)) (h01 : A 0 1 = -A 0 0)
    (h10 : A 1 0 = α * (s * 2 * φ₂)) (h11 : A 1 1 = α * (-(P / 2) - s * 2 * φ₂)) :
    IsDPlus A := by
  have hEq : A = symmetricCoupledMatrix α s (-1) φ₁ φ₂ P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  rw [hEq]
  exact isDPlus_symmetricCoupledMatrix hα hs hφ₁ hP hφ₂

/-- Entrywise `IsDMinus` criterion for an arbitrary `2 × 2` matrix matching
`symmetricCoupledMatrix α s 1 φ₁ φ₂ P`. -/
theorem isDMinus_of_symmetricCoupledEntries {A : Matrix (Fin 2) (Fin 2) ℝ}
    {α s φ₁ φ₂ P : ℝ} (hα : 0 < α) (hs : s = 1 ∨ s = -1) (hφ₁ : 0 < s * φ₁)
    (hP : 0 < P) (hφ₂ : |φ₂| < (3 / 16 : ℝ) * P)
    (h00 : A 0 0 = α * (s * 2 * φ₁)) (h01 : A 0 1 = -A 0 0)
    (h10 : A 1 0 = α * (s * 2 * φ₂)) (h11 : A 1 1 = α * (P / 2 - s * 2 * φ₂)) :
    IsDMinus A := by
  have hEq : A = symmetricCoupledMatrix α s 1 φ₁ φ₂ P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  rw [hEq]
  exact isDMinus_symmetricCoupledMatrix hα hs hφ₁ hP hφ₂

/-- Scaling identity `Real.sqrt (2 / n) / 2 = 1 / Real.sqrt (2 * n)` for `0 < n`, linking the
diagonal forcing coefficient `1 / √(2n)` with the coupling factor `√(2/n)`. -/
theorem sqrt_two_div_half_eq_inv_sqrt_two_mul {n : ℕ} (hn : 0 < n) :
    Real.sqrt (2 / (n : ℝ)) / 2 = 1 / Real.sqrt (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hprod : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) = 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : (2 / (n : ℝ)) * (2 * (n : ℝ)) = 2 ^ 2 := by
      field_simp [hnR.ne']
    rw [hmul, Real.sqrt_sq zero_le_two]
  rw [eq_div_iff hsqrt_pos.ne']
  linarith

/-- Concrete positive benchmark for `isDPlus_symmetricCoupledMatrix` at
`|φ₂| = 1 / 8 < 3 / 16`. -/
theorem isDPlus_symmetricCoupledMatrix_benchmark :
    IsDPlus (symmetricCoupledMatrix 1 (-1) (-1) 1 (1 / 8) 1) :=
  isDPlus_symmetricCoupledMatrix zero_lt_one (Or.inr rfl) (by norm_num) zero_lt_one
    (by norm_num)

/-- Sharpness benchmark: the strict inequality `|φ₂| < (3 / 16) * P` cannot be weakened to `≤`,
since at `φ₂ = 3 / 16, P = 1` both sides of the third `𝒟⁺`-condition equal `1 / 2`. -/
theorem not_isDPlus_symmetricCoupledMatrix_threshold :
    ¬ IsDPlus (symmetricCoupledMatrix 1 (-1) (-1) 1 (3 / 16) 1) := by
  simp only [isDPlus_iff, symmetricCoupledMatrix_zero_zero, symmetricCoupledMatrix_zero_one,
    symmetricCoupledMatrix_one_zero, symmetricCoupledMatrix_one_one]
  norm_num

end Papers.arxiv_2103_06699

end
