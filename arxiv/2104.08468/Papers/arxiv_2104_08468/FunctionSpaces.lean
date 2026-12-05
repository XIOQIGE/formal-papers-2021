module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Fourier Transform, Logarithmic Weights, and Weighted `L^{1,κ}` Spaces

Foundational Fourier-analytic definitions and Lemma 2.6 (``) for the dissipative
logarithmic-Laplacian plate equation on `EuclideanSpace ℝ (Fin n)` (`arXiv:2104.08468`):

- Logarithmic frequency weights `logWeight` ($\log(1 + |\xi|^2)$) and `shiftedLogWeight`
  ($1 + \log(1 + |\xi|^2)$).
- Unnormalized Fourier transform `paperFourier` and its `L²` Plancherel isomorphism
  `paperFourierLp` scaled from `MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace`.
- Bounded `L²` pointwise and Fourier multiplier operators `mulLp`, `mulLpCLM`, `fourierMulCLM`.
- Weighted spaces `L^{1,κ}(ℝⁿ)`, the decomposition $\hat{f} = A_f - i B_f + P_f$, and Lemma 2.6.

## Main declarations

- **Weights**: `logWeight`, `shiftedLogWeight`, `logWeight_le_norm_sq`,
  `one_le_logWeight_of_sqrt_exp_sub_one_le`, `shiftedLogWeight_le_two_mul_logWeight`.
- **Fourier transform & multipliers**: `paperFourier`, `l1Norm`, `paperFourierLp`,
  `norm_paperFourierLp`, `norm_paperFourierLp_sq`, `norm_paperFourierLp_symm`,
  `inner_paperFourierLp`, `integral_norm_sq_paperFourierLp`, `integral_norm_sq_eq_norm_sq`,
  `coeFn_paperFourierLp_toLp`, `coeFn_paperFourierLp_of_integrable`, `mulLp`, `mulLpCLM`,
  `fourierMulCLM`.
- **Weighted `L^{1,κ}` & Lemma 2.6**: `MemL1Weighted`, `l1WeightedNorm`, `fourierMass`,
  `fourierCosDiff`, `fourierSinPart`, `paperFourier_decomp`, `norm_fourierCosDiff_le`,
  `norm_fourierSinPart_le`, `norm_fourierCosDiff_le_rpow`, `norm_fourierSinPart_le_rpow`,
  `exists_fourierDecomp_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Fourier transform $\hat{f}(\xi)$ (Section 1, line 98) and total mass $P_j$ (line 200):
    `paperFourier`, `paperFourierLp`, `fourierMass`.
  - Weighted space $L^{1,\kappa}(\mathbb{R}^n)$ (lines 283, 366–367), Fourier decomposition
    `\eqref{decompo}` (lines 355–363), and Lemma 2.6 (``, lines 370–379):
    `MemL1Weighted`, `l1WeightedNorm`, `fourierCosDiff`, `fourierSinPart`,
    `paperFourier_decomp`, `exists_fourierDecomp_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2104_08468

/-! ### Logarithmic frequency weights -/

/-- The logarithmic symbol $\log(1 + |\xi|^2)$ on `EuclideanSpace ℝ (Fin n)`. -/
def logWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (1 + ‖ξ‖ ^ 2)

/-- Definitional unfolding of `logWeight`. -/
theorem logWeight_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    logWeight ξ = Real.log (1 + ‖ξ‖ ^ 2) :=
  rfl

/-- The shifted logarithmic weight $1 + \log(1 + |\xi|^2)$ on `EuclideanSpace ℝ (Fin n)`. -/
def shiftedLogWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + Real.log (1 + ‖ξ‖ ^ 2)

/-- Definitional unfolding of `shiftedLogWeight`. -/
theorem shiftedLogWeight_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    shiftedLogWeight ξ = 1 + Real.log (1 + ‖ξ‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem logWeight_zero (n : ℕ) : logWeight (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [logWeight]

@[simp, grind =]
theorem shiftedLogWeight_zero (n : ℕ) : shiftedLogWeight (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  simp [shiftedLogWeight]

/-- `logWeight ξ` is nonnegative for all `ξ`. -/
theorem logWeight_nonneg {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ logWeight ξ :=
  Real.log_nonneg (by linarith [sq_nonneg ‖ξ‖])

/-- `logWeight ξ` is strictly positive whenever `ξ ≠ 0`. -/
theorem logWeight_pos {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    0 < logWeight ξ := by
  rw [logWeight_def]
  exact Real.log_pos (by nlinarith [norm_pos_iff.2 hξ])

/-- Elementary bound $\log(1 + |\xi|^2) \le |\xi|^2$. -/
theorem logWeight_le_norm_sq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    logWeight ξ ≤ ‖ξ‖ ^ 2 := by
  rw [logWeight_def]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ‖ξ‖ ^ 2 by positivity)
  linarith

/-- `1 ≤ shiftedLogWeight ξ` for all `ξ`. -/
theorem one_le_shiftedLogWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    1 ≤ shiftedLogWeight ξ := by
  have h := logWeight_nonneg ξ
  rw [logWeight_def] at h
  rw [shiftedLogWeight_def]
  linarith

/-- `shiftedLogWeight ξ` is strictly positive for all `ξ`. -/
theorem shiftedLogWeight_pos {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    0 < shiftedLogWeight ξ :=
  zero_lt_one.trans_le (one_le_shiftedLogWeight ξ)

/-- `logWeight ξ ≤ shiftedLogWeight ξ` for all `ξ`. -/
theorem logWeight_le_shiftedLogWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    logWeight ξ ≤ shiftedLogWeight ξ := by
  rw [logWeight_def, shiftedLogWeight_def]
  linarith

/-- `shiftedLogWeight ξ ≤ 1 + ‖ξ‖ ^ 2` for all `ξ`. -/
theorem shiftedLogWeight_le_one_add_norm_sq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    shiftedLogWeight ξ ≤ 1 + ‖ξ‖ ^ 2 := by
  have h := logWeight_le_norm_sq ξ
  rw [logWeight_def] at h
  rw [shiftedLogWeight_def]
  linarith

/-- Continuity of `logWeight`. -/
theorem continuous_logWeight (n : ℕ) : Continuous (logWeight (n := n)) := by
  unfold logWeight
  refine Continuous.log (by fun_prop) fun ξ ↦ by positivity

/-- Continuity of `shiftedLogWeight`. -/
theorem continuous_shiftedLogWeight (n : ℕ) : Continuous (shiftedLogWeight (n := n)) := by
  unfold shiftedLogWeight
  exact continuous_const.add (continuous_logWeight n)

/-- For `‖ξ‖ ≥ √(e - 1)`, `1 ≤ logWeight ξ`. -/
theorem one_le_logWeight_of_sqrt_exp_sub_one_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) : 1 ≤ logWeight ξ := by
  have he : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsq : Real.exp 1 - 1 ≤ ‖ξ‖ ^ 2 := by
    calc
      Real.exp 1 - 1 = (Real.sqrt (Real.exp 1 - 1)) ^ 2 := (Real.sq_sqrt he).symm
      _ ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (Real.exp 1 - 1)]) hξ
  rw [logWeight_def, Real.le_log_iff_exp_le (by positivity)]
  linarith

/-- For `‖ξ‖ ≥ √(e - 1)`, `shiftedLogWeight ξ ≤ 2 * logWeight ξ`. -/
theorem shiftedLogWeight_le_two_mul_logWeight {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖) :
    shiftedLogWeight ξ ≤ 2 * logWeight ξ := by
  have h1 := one_le_logWeight_of_sqrt_exp_sub_one_le hξ
  rw [shiftedLogWeight_def, logWeight_def] at *
  linarith

/-! ### Paper Fourier transform and Plancherel isomorphism -/

/-- The unnormalized Fourier transform
$\hat{f}(\xi) = \int_{\mathbb{R}^n} e^{-i x\cdot\xi} f(x)\,dx$ from `main.tex:98`. -/
def paperFourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f x

/-- Definitional unfolding of `paperFourier`. -/
theorem paperFourier_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier f ξ =
      ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f x :=
  rfl

/-- `paperFourier` equals `(2π)^{n/2}` times the unitary `MeasureTheory.bochnerFourier`. -/
theorem paperFourier_eq_smul_bochnerFourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier f ξ =
      ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) • MeasureTheory.bochnerFourier f ξ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin, smul_smul,
    ← Real.rpow_add h2pi]
  have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_smul, paperFourier_def]
  rfl

@[simp, grind =]
theorem paperFourier_zero (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ = 0 := by
  simp [paperFourier]

/-- The `L¹` norm $\int_{\mathbb{R}^n} |f(x)|\,dx$ of a complex-valued function on `ℝⁿ`. -/
def l1Norm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    l1Norm f = ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ :=
  rfl

/-- `l1Norm f` is nonnegative. -/
theorem l1Norm_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) : 0 ≤ l1Norm f :=
  integral_nonneg fun _ ↦ norm_nonneg _

@[simp, grind =]
theorem l1Norm_zero (n : ℕ) : l1Norm (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  simp [l1Norm]

/-- Pointwise `L∞`-`L¹` bound `‖paperFourier f ξ‖ ≤ l1Norm f`. -/
theorem norm_paperFourier_le_l1Norm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖paperFourier f ξ‖ ≤ l1Norm f := by
  rw [paperFourier_def, l1Norm_def]
  calc
    ‖∫ x, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f x‖
      ≤ ∫ x, ‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul, show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The `L²` Fourier transform `paperFourierLp n : L²(ℝⁿ, ℂ) ≃L[ℂ] L²(ℝⁿ, ℂ)` obtained by
scaling `MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ n` by `(2π)^{n/2}`. -/
def paperFourierLp (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  let c : ℂ := ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ)
  have hc : c ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  (Lp.bochnerPlancherelEquivEuclideanSpace ℂ n).toContinuousLinearEquiv.trans
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℂ _ c hc
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }

/-- Evaluation formula for `paperFourierLp n`. -/
theorem paperFourierLp_apply {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    paperFourierLp n f =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        Lp.bochnerPlancherelEquivEuclideanSpace ℂ n f :=
  rfl

/-- Evaluation formula for `(paperFourierLp n).symm`. -/
theorem paperFourierLp_symm_apply {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (paperFourierLp n).symm g =
      (Lp.bochnerPlancherelEquivEuclideanSpace ℂ n).symm
        ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ • g) :=
  rfl

/-- Plancherel norm identity `‖paperFourierLp n f‖ = (2π)^{n/2} * ‖f‖`. -/
theorem norm_paperFourierLp {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖paperFourierLp n f‖ = (2 * Real.pi) ^ ((n : ℝ) / 2) * ‖f‖ := by
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  rw [paperFourierLp_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    LinearIsometryEquiv.norm_map]

/-- Squared Plancherel norm identity `‖paperFourierLp n f‖ ^ 2 = (2π)^n * ‖f‖ ^ 2`. -/
theorem norm_paperFourierLp_sq {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖paperFourierLp n f‖ ^ 2 = (2 * Real.pi) ^ n * ‖f‖ ^ 2 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [norm_paperFourierLp, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ ((n : ℝ) / 2)) 2,
    ← Real.rpow_mul h2pi]
  have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

/-- Plancherel norm identity for the inverse Fourier transform:
`‖(paperFourierLp n).symm g‖ = (2π)^{-n/2} * ‖g‖`. -/
theorem norm_paperFourierLp_symm {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖(paperFourierLp n).symm g‖ = (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖g‖ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  rw [paperFourierLp_symm_apply, LinearIsometryEquiv.norm_map, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, ← Real.rpow_neg h2pi.le, neg_div]

/-- Squared Plancherel norm identity for the inverse Fourier transform:
`‖(paperFourierLp n).symm g‖ ^ 2 = (2π)^{-n} * ‖g‖ ^ 2`. -/
theorem norm_paperFourierLp_symm_sq {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖(paperFourierLp n).symm g‖ ^ 2 = ((2 * Real.pi) ^ n)⁻¹ * ‖g‖ ^ 2 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [norm_paperFourierLp_symm, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ (-(n : ℝ) / 2)) 2,
    ← Real.rpow_mul h2pi]
  have hexp : -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg h2pi, Real.rpow_natCast]

/-- Plancherel inner-product identity:
`⟪paperFourierLp n f, paperFourierLp n g⟫_ℂ = (2π)^n * ⟪f, g⟫_ℂ`. -/
theorem inner_paperFourierLp {n : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⟪paperFourierLp n f, paperFourierLp n g⟫_ℂ =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * ⟪f, g⟫_ℂ := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [paperFourierLp_apply, paperFourierLp_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, LinearIsometryEquiv.inner_map_map, ← mul_assoc]
  congr 1
  norm_cast
  rw [← sq, ← Real.rpow_natCast ((2 * Real.pi) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul h2pi]
  have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

/-- For any `f : Lp ℂ 2 volume`, the squared norm `x ↦ ‖f x‖ ^ 2` is integrable. -/
theorem integrable_norm_sq_lp {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖f x‖ ^ 2) :=
  (Lp.memLp f).norm.integrable_sq

/-- Integral expression for the squared `L²` norm of any `f : Lp ℂ 2 volume`. -/
theorem integral_norm_sq_eq_norm_sq {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def f f)
  rw [← integral_re (L2.integrable_inner f f), ← norm_sq_eq_re_inner (𝕜 := ℂ) f] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact norm_sq_eq_re_inner (𝕜 := ℂ) (f x)

/-- Integral Plancherel identity `∫ ξ, ‖paperFourierLp n f ξ‖ ^ 2 = (2π)^n * ‖f‖ ^ 2`. -/
theorem integral_norm_sq_paperFourierLp {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n f ξ‖ ^ 2) =
      (2 * Real.pi) ^ n * ‖f‖ ^ 2 := by
  rw [integral_norm_sq_eq_norm_sq, norm_paperFourierLp_sq]

/-- For `f ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, `paperFourierLp n (hf₂.toLp f)` agrees almost everywhere with
the Bochner-integral Fourier transform `paperFourier f`. -/
theorem coeFn_paperFourierLp_toLp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    (⇑(paperFourierLp n (hf₂.toLp f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      paperFourier f := by
  have h1 := MeasureTheory.Integrable.coeFn_bochnerPlancherelEquiv_toLp hf hf₂
  rw [paperFourierLp_apply]
  filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
    (Lp.bochnerPlancherelEquivEuclideanSpace ℂ n (hf₂.toLp f)), h1] with ξ hξ₁ hξ₂
  rw [hξ₁, Pi.smul_apply, hξ₂, paperFourier_eq_smul_bochnerFourier, Complex.real_smul]
  rfl

/-- For an `L²` element whose representative is integrable, `paperFourierLp n f` agrees a.e.
with `paperFourier (f : _ → ℂ)`. -/
theorem coeFn_paperFourierLp_of_integrable {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ)) :
    (⇑(paperFourierLp n f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      paperFourier (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hf₂ : MemLp (f : EuclideanSpace ℝ (Fin n) → ℂ) 2 := Lp.memLp f
  have heq : hf₂.toLp (f : EuclideanSpace ℝ (Fin n) → ℂ) = f := Lp.toLp_coeFn f hf₂
  simpa only [heq] using coeFn_paperFourierLp_toLp hf hf₂

/-! ### Bounded pointwise multipliers and Fourier multipliers on `L²` -/

/-- Multiplying an `L²` function by an a.e. bounded measurable function stays in `L²`. -/
theorem memLp_mul_of_ae_norm_le {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ ↦ m ξ * g ξ) 2 volume := by
  refine ((Lp.memLp g).norm.const_mul (max C 0)).mono' (hm.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [hC] with ξ hξ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hξ.trans (le_max_left _ _)) (norm_nonneg _)

/-- Pointwise multiplication of an `L²` function by a bounded measurable multiplier `m`. -/
def mulLp {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (C : ℝ)
    (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_mul_of_ae_norm_le hm hC g).toLp (fun ξ ↦ m ξ * g ξ)

/-- Almost-everywhere evaluation of `mulLp`. -/
theorem coeFn_mulLp {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(mulLp m C hm hC g) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * g ξ :=
  MemLp.coeFn_toLp (memLp_mul_of_ae_norm_le hm hC g)

/-- Norm bound `‖mulLp m C hm hC g‖ ≤ C * ‖g‖` for `0 ≤ C`. -/
theorem norm_mulLp_le {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ}
    (hC0 : 0 ≤ C) (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖mulLp m C hm hC g‖ ≤ C * ‖g‖ := by
  have hsq : ‖mulLp m C hm hC g‖ ^ 2 ≤ (C * ‖g‖) ^ 2 := by
    rw [← integral_norm_sq_eq_norm_sq, mul_pow, ← integral_norm_sq_eq_norm_sq,
      ← integral_const_mul]
    have hint_g : Integrable (fun ξ ↦ C ^ 2 * ‖g ξ‖ ^ 2) :=
      (integrable_norm_sq_lp g).const_mul (C ^ 2)
    have hint_m : Integrable (fun ξ ↦ ‖mulLp m C hm hC g ξ‖ ^ 2) :=
      integrable_norm_sq_lp _
    refine integral_mono_ae hint_m hint_g ?_
    filter_upwards [coeFn_mulLp hm hC g, hC] with ξ hξ₁ hξ₂
    rw [hξ₁, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (m ξ)]) hξ₂) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC0 (norm_nonneg _))

/-- Continuous linear map on `L²(ℝⁿ, ℂ)` given by pointwise multiplication by a bounded
measurable multiplier `m`. -/
def mulLpCLM {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := mulLp m C hm hC
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [coeFn_mulLp hm hC (f + g), coeFn_mulLp hm hC f, coeFn_mulLp hm hC g,
          Lp.coeFn_add f g, Lp.coeFn_add (mulLp m C hm hC f) (mulLp m C hm hC g)]
          with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h1, h4, h5, h2, h3, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [coeFn_mulLp hm hC (c • f), coeFn_mulLp hm hC f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (mulLp m C hm hC f)] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
        rw [h1, h3, h4, h2]
        ring }
    C (norm_mulLp_le hC0 hm hC)

/-- Almost-everywhere evaluation of `mulLpCLM`. -/
theorem coeFn_mulLpCLM {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(mulLpCLM m C hC0 hm hC g) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * g ξ :=
  coeFn_mulLp hm hC g

/-- Fourier multiplier continuous linear map $\mathcal{F}^{-1}(m \cdot \mathcal{F} f)$ on `L²`. -/
def fourierMulCLM {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (paperFourierLp n).symm.toContinuousLinearMap.comp
    ((mulLpCLM m C hC0 hm hC).comp (paperFourierLp n).toContinuousLinearMap)

/-- Fourier-side evaluation of `fourierMulCLM`. -/
theorem paperFourierLp_fourierMulCLM {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ}
    (hC0 : 0 ≤ C) (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    paperFourierLp n (fourierMulCLM m C hC0 hm hC f) =
      mulLpCLM m C hC0 hm hC (paperFourierLp n f) := by
  simp [fourierMulCLM]

/-- Almost-everywhere Fourier-side evaluation of `fourierMulCLM`. -/
theorem coeFn_paperFourierLp_fourierMulCLM {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ}
    (hC0 : 0 ≤ C) (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(paperFourierLp n (fourierMulCLM m C hC0 hm hC f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * paperFourierLp n f ξ := by
  rw [paperFourierLp_fourierMulCLM]
  exact coeFn_mulLpCLM hC0 hm hC _

/-- Norm bound `‖fourierMulCLM m C hC0 hm hC f‖ ≤ C * ‖f‖`. -/
theorem norm_fourierMulCLM_le {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ}
    (hC0 : 0 ≤ C) (hm : AEStronglyMeasurable m volume) (hC : ∀ᵐ ξ, ‖m ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖fourierMulCLM m C hC0 hm hC f‖ ≤ C * ‖f‖ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc
    ‖fourierMulCLM m C hC0 hm hC f‖
      = (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖mulLpCLM m C hC0 hm hC (paperFourierLp n f)‖ := by
          exact norm_paperFourierLp_symm _
    _ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * (C * ‖paperFourierLp n f‖) := by
          exact mul_le_mul_of_nonneg_left (norm_mulLp_le hC0 hm hC _) (by positivity)
    _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) * (C * ((2 * Real.pi) ^ ((n : ℝ) / 2) * ‖f‖)) := by
          rw [norm_paperFourierLp]
    _ = C * (((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2)) * ‖f‖) := by ring
    _ = C * ‖f‖ := by
          rw [← Real.rpow_add h2pi, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring,
            Real.rpow_zero, one_mul]

/-! ### Weighted `L^{1,κ}` spaces and Lemma 2.6 -/

/-- Membership in the weighted space $L^{1,\kappa}(\mathbb{R}^n)$:
$f \in L^1(\mathbb{R}^n)$ and $\int (1 + |x|^\kappa) |f(x)|\,dx < \infty$. -/
def MemL1Weighted {n : ℕ} (κ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  Integrable f ∧ Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ κ) * ‖f x‖)

/-- Characterization of `MemL1Weighted`. -/
@[simp, grind =]
theorem memL1Weighted_iff {n : ℕ} {κ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℂ} :
    MemL1Weighted κ f ↔
      Integrable f ∧ Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ κ) * ‖f x‖) :=
  Iff.rfl

/-- Weighted `L^{1,κ}` norm $\int_{\mathbb{R}^n} (1 + |x|^\kappa) |f(x)|\,dx$. -/
def l1WeightedNorm {n : ℕ} (κ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖ ^ κ) * ‖f x‖

/-- Definitional unfolding of `l1WeightedNorm`. -/
theorem l1WeightedNorm_def {n : ℕ} (κ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    l1WeightedNorm κ f = ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖ ^ κ) * ‖f x‖ :=
  rfl

/-- `l1WeightedNorm κ f` is nonnegative for all `κ` and `f`. -/
theorem l1WeightedNorm_nonneg {n : ℕ} (κ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ l1WeightedNorm κ f :=
  integral_nonneg fun x ↦ mul_nonneg (by positivity) (norm_nonneg _)

@[simp, grind =]
theorem l1WeightedNorm_zero (n : ℕ) (κ : ℝ) :
    l1WeightedNorm κ (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  simp [l1WeightedNorm]

/-- `l1Norm f ≤ l1WeightedNorm κ f` whenever `MemL1Weighted κ f`. -/
theorem l1Norm_le_l1WeightedNorm {n : ℕ} {κ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemL1Weighted κ f) : l1Norm f ≤ l1WeightedNorm κ f := by
  rw [l1Norm_def, l1WeightedNorm_def]
  refine integral_mono hf.1.norm hf.2 fun x ↦ ?_
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ κ := by linarith [Real.rpow_nonneg (norm_nonneg x) κ]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (f x))

/-- The total mass $P_f = \int_{\mathbb{R}^n} f(x)\,dx$. -/
def fourierMass {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin n), f x

/-- Definitional unfolding of `fourierMass`. -/
theorem fourierMass_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    fourierMass f = ∫ x : EuclideanSpace ℝ (Fin n), f x :=
  rfl

@[simp, grind =]
theorem fourierMass_zero (n : ℕ) : fourierMass (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  simp [fourierMass]

/-- `‖fourierMass f‖ ≤ l1Norm f`. -/
theorem norm_fourierMass_le_l1Norm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    ‖fourierMass f‖ ≤ l1Norm f :=
  norm_integral_le_integral_norm f

/-- Cosine remainder $A_f(\xi) = \int_{\mathbb{R}^n} (\cos(x\cdot\xi) - 1) f(x)\,dx$. -/
def fourierCosDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin n), ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * f x

/-- Sine remainder $B_f(\xi) = \int_{\mathbb{R}^n} \sin(x\cdot\xi) f(x)\,dx$. -/
def fourierSinPart {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (Real.sin ⟪x, ξ⟫_ℝ : ℂ) * f x

/-- Decomposition `\eqref{decompo}`: $\hat{f}(\xi) = A_f(\xi) - i B_f(\xi) + P_f$ for
$f \in L^1(\mathbb{R}^n)$. -/
theorem paperFourier_decomp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier f ξ =
      fourierCosDiff f ξ - Complex.I * fourierSinPart f ξ + fourierMass f := by
  have hint_cos : Integrable (fun x ↦ ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * f x) := by
    refine (hf.norm.const_mul 2).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := Real.neg_one_le_cos ⟪x, ξ⟫_ℝ
      have h2 := Real.cos_le_one ⟪x, ξ⟫_ℝ
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hint_sin : Integrable (fun x ↦ (Real.sin ⟪x, ξ⟫_ℝ : ℂ) * f x) := by
    refine hf.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)
  rw [paperFourier_def, fourierCosDiff, fourierSinPart, fourierMass, ← integral_const_mul]
  have hsub : (∫ x, ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * f x) -
      ∫ x, Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * f x) =
      ∫ x, (((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * f x -
        Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * f x)) :=
    (integral_sub hint_cos (hint_sin.const_mul Complex.I)).symm
  have hadd : (∫ x, (((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * f x -
        Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * f x))) + ∫ x, f x =
      ∫ x, ((((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * f x -
        Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * f x)) + f x) :=
    (integral_add (hint_cos.sub (hint_sin.const_mul Complex.I)) hf).symm
  rw [hsub, hadd]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hexp : Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) =
      (Real.cos ⟪x, ξ⟫_ℝ : ℂ) - Complex.I * (Real.sin ⟪x, ξ⟫_ℝ : ℂ) := by
    rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hexp]
  push_cast
  ring

/-- Lemma 2.6(i), cosine part: $|A_f(\xi)| \le 2 \|f\|_{L^1}$. -/
theorem norm_fourierCosDiff_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖fourierCosDiff f ξ‖ ≤ 2 * l1Norm f := by
  rw [fourierCosDiff, l1Norm_def, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ?_ (hf.norm.const_mul 2) fun x ↦ ?_)
  · refine (hf.norm.const_mul 2).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable).norm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := Real.neg_one_le_cos ⟪x, ξ⟫_ℝ
    have h2 := Real.cos_le_one ⟪x, ξ⟫_ℝ
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (norm_nonneg _)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := Real.neg_one_le_cos ⟪x, ξ⟫_ℝ
    have h2 := Real.cos_le_one ⟪x, ξ⟫_ℝ
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (norm_nonneg _)

/-- Lemma 2.6(i), sine part: $|B_f(\xi)| \le \|f\|_{L^1}$. -/
theorem norm_fourierSinPart_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖fourierSinPart f ξ‖ ≤ l1Norm f := by
  rw [fourierSinPart, l1Norm_def]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hf.norm fun x ↦ ?_)
  · refine hf.norm.mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable).norm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)

private lemma abs_sin_le_rpow {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (t : ℝ) :
    |Real.sin t| ≤ |t| ^ κ := by
  by_cases ht : |t| ≤ 1
  · calc
      |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
      _ = |t| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |t| ^ κ := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) ht hκ₀.le hκ₁
  · push Not at ht
    calc
      |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
      _ ≤ |t| ^ κ := Real.one_le_rpow ht.le hκ₀.le

private lemma abs_cos_sub_one_le_rpow {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (t : ℝ) :
    |Real.cos t - 1| ≤ 2 * |t| ^ κ := by
  have hhalf : Real.cos t - 1 = -2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul' (t / 2)
    rw [mul_div_cancel₀ t two_ne_zero] at h
    have hpy := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  rw [hhalf, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_pow]
  have h1 : |Real.sin (t / 2)| ^ 2 ≤ |Real.sin (t / 2)| := by
    nlinarith [abs_nonneg (Real.sin (t / 2)), Real.abs_sin_le_one (t / 2)]
  have h2 : |Real.sin (t / 2)| ≤ |t / 2| ^ κ := abs_sin_le_rpow hκ₀ hκ₁ (t / 2)
  have h3 : |t / 2| ^ κ ≤ |t| ^ κ := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hκ₀.le
    have h2abs : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    rw [abs_div, h2abs]
    linarith [abs_nonneg t]
  linarith

/-- Lemma 2.6(ii), cosine part: for `0 < κ ≤ 1` and `f ∈ L^{1,κ}(ℝⁿ)`,
$|A_f(\xi)| \le 2 |\xi|^\kappa \|f\|_{1,\kappa}$. -/
theorem norm_fourierCosDiff_le_rpow {n : ℕ} {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemL1Weighted κ f)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖fourierCosDiff f ξ‖ ≤ 2 * ‖ξ‖ ^ κ * l1WeightedNorm κ f := by
  rw [fourierCosDiff, l1WeightedNorm_def, ← integral_const_mul]
  have hdom : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * f x‖ ≤
        (2 * ‖ξ‖ ^ κ) * ((1 + ‖x‖ ^ κ) * ‖f x‖) := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs : |⟪x, ξ⟫_ℝ| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
    have hrpow : |⟪x, ξ⟫_ℝ| ^ κ ≤ ‖x‖ ^ κ * ‖ξ‖ ^ κ :=
      (Real.rpow_le_rpow (abs_nonneg _) hcs hκ₀.le).trans_eq
        (Real.mul_rpow (norm_nonneg x) (norm_nonneg ξ))
    have hcos : |Real.cos ⟪x, ξ⟫_ℝ - 1| ≤ 2 * ‖ξ‖ ^ κ * (1 + ‖x‖ ^ κ) := by
      calc
        |Real.cos ⟪x, ξ⟫_ℝ - 1| ≤ 2 * |⟪x, ξ⟫_ℝ| ^ κ := abs_cos_sub_one_le_rpow hκ₀ hκ₁ _
        _ ≤ 2 * (‖x‖ ^ κ * ‖ξ‖ ^ κ) := mul_le_mul_of_nonneg_left hrpow zero_le_two
        _ ≤ 2 * ((1 + ‖x‖ ^ κ) * ‖ξ‖ ^ κ) := by
            have hnn : 0 ≤ ‖ξ‖ ^ κ := Real.rpow_nonneg (norm_nonneg ξ) κ
            nlinarith
        _ = 2 * ‖ξ‖ ^ κ * (1 + ‖x‖ ^ κ) := by ring
    calc
      |Real.cos ⟪x, ξ⟫_ℝ - 1| * ‖f x‖ ≤ (2 * ‖ξ‖ ^ κ * (1 + ‖x‖ ^ κ)) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hcos (norm_nonneg _)
      _ = (2 * ‖ξ‖ ^ κ) * ((1 + ‖x‖ ^ κ) * ‖f x‖) := by ring
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ?_ (hf.2.const_mul (2 * ‖ξ‖ ^ κ)) hdom)
  refine (hf.2.const_mul (2 * ‖ξ‖ ^ κ)).mono'
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.1.aestronglyMeasurable).norm)
    (Eventually.of_forall fun x ↦ by simpa only [norm_norm] using hdom x)

/-- Lemma 2.6(ii), sine part: for `0 < κ ≤ 1` and `f ∈ L^{1,κ}(ℝⁿ)`,
$|B_f(\xi)| \le |\xi|^\kappa \|f\|_{1,\kappa}$. -/
theorem norm_fourierSinPart_le_rpow {n : ℕ} {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemL1Weighted κ f)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖fourierSinPart f ξ‖ ≤ ‖ξ‖ ^ κ * l1WeightedNorm κ f := by
  rw [fourierSinPart, l1WeightedNorm_def, ← integral_const_mul]
  have hdom : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(Real.sin ⟪x, ξ⟫_ℝ : ℂ) * f x‖ ≤ ‖ξ‖ ^ κ * ((1 + ‖x‖ ^ κ) * ‖f x‖) := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs : |⟪x, ξ⟫_ℝ| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
    have hrpow : |⟪x, ξ⟫_ℝ| ^ κ ≤ ‖x‖ ^ κ * ‖ξ‖ ^ κ :=
      (Real.rpow_le_rpow (abs_nonneg _) hcs hκ₀.le).trans_eq
        (Real.mul_rpow (norm_nonneg x) (norm_nonneg ξ))
    have hsin : |Real.sin ⟪x, ξ⟫_ℝ| ≤ ‖ξ‖ ^ κ * (1 + ‖x‖ ^ κ) := by
      calc
        |Real.sin ⟪x, ξ⟫_ℝ| ≤ |⟪x, ξ⟫_ℝ| ^ κ := abs_sin_le_rpow hκ₀ hκ₁ _
        _ ≤ ‖x‖ ^ κ * ‖ξ‖ ^ κ := hrpow
        _ ≤ (1 + ‖x‖ ^ κ) * ‖ξ‖ ^ κ := by
            have hnn : 0 ≤ ‖ξ‖ ^ κ := Real.rpow_nonneg (norm_nonneg ξ) κ
            nlinarith
        _ = ‖ξ‖ ^ κ * (1 + ‖x‖ ^ κ) := by ring
    calc
      |Real.sin ⟪x, ξ⟫_ℝ| * ‖f x‖ ≤ (‖ξ‖ ^ κ * (1 + ‖x‖ ^ κ)) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hsin (norm_nonneg _)
      _ = ‖ξ‖ ^ κ * ((1 + ‖x‖ ^ κ) * ‖f x‖) := by ring
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ?_ (hf.2.const_mul (‖ξ‖ ^ κ)) hdom)
  refine (hf.2.const_mul (‖ξ‖ ^ κ)).mono'
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.1.aestronglyMeasurable).norm)
    (Eventually.of_forall fun x ↦ by simpa only [norm_norm] using hdom x)

/-- Lemma 2.6 (``): existence of positive constants `L, N, K, M` bounding the
cosine and sine parts of the Fourier decomposition in `L¹` and `L^{1,κ}`. -/
theorem exists_fourierDecomp_bounds (n : ℕ) {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ L > 0, ∃ N > 0, ∃ K > 0, ∃ M > 0,
      (∀ (f : EuclideanSpace ℝ (Fin n) → ℂ), Integrable f →
        ∀ ξ, ‖fourierCosDiff f ξ‖ ≤ L * l1Norm f ∧ ‖fourierSinPart f ξ‖ ≤ N * l1Norm f) ∧
      (∀ (f : EuclideanSpace ℝ (Fin n) → ℂ), MemL1Weighted κ f →
        ∀ ξ, ‖fourierCosDiff f ξ‖ ≤ K * ‖ξ‖ ^ κ * l1WeightedNorm κ f ∧
          ‖fourierSinPart f ξ‖ ≤ M * ‖ξ‖ ^ κ * l1WeightedNorm κ f) := by
  refine ⟨2, zero_lt_two, 1, zero_lt_one, 2, zero_lt_two, 1, zero_lt_one, ?_, ?_⟩
  · intro f hf ξ
    exact ⟨norm_fourierCosDiff_le hf ξ, by simpa only [one_mul] using norm_fourierSinPart_le hf ξ⟩
  · intro f hf ξ
    exact ⟨norm_fourierCosDiff_le_rpow hκ₀ hκ₁ hf ξ,
      by simpa only [one_mul] using norm_fourierSinPart_le_rpow hκ₀ hκ₁ hf ξ⟩

end Papers.arxiv_2104_08468
