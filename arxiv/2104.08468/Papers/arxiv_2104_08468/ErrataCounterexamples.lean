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

public import «Papers».arxiv_2104_08468.HighFrequency
public import «Papers».arxiv_2104_08468.LowMidFrequency

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Intended-Domain Non-Vacuity and Source-Errata Counterexamples

Concrete Euclidean Gaussian initial data witnessing joint satisfiability of all main-theorem
hypotheses on `EuclideanSpace ℝ (Fin n)`, together with compiling genuine-carrier disproofs of the
un-repaired statements in `arXiv:2104.08468`:

1. **Concrete intended-domain initial data**: the Euclidean Gaussian
   `gaussianInit n x = exp(-‖x‖²)` and its `L²` class `gaussianInitLp n`, satisfying
   `MemL1Weighted 1`, `MemY δ` for every `δ ≥ 0`, `fourierMass = π^{n/2} ≠ 0`, and
   `0 < initialDataNorm l` (`exists_intended_domain_initial_data`).
2. **Counterexamples to un-repaired middle-frequency estimates**: Lemma 4.2
   (``, `main.tex:1156-1164`) and display `(4.14)`
   (`main.tex:1190`) omit the Cauchy--Schwarz factor `3` and the Plancherel factor `(2π)^n`; we
   disprove both literal statements on `Lp ℂ 2 volume` for every `n ≥ 1` (and every `C_η : ℝ` in
   Lemma 4.2), in both Fourier `L²` norm and spatial `L²` norm.
3. **Counterexamples to un-repaired quadratic `I_{0,l}^2` scaling**: Theorems 1.1, 1.2, and 1.3
   (`main.tex:203-235`) write `C I_{0,l}^2 t^{-γ}` after taking the `L²` square root of
   `\eqref{28}`--`\eqref{30}` (`main.tex:1605-1620`), where linear homogeneity requires
   `C I_{0,l} t^{-γ}`; we disprove the un-repaired `initialDataNorm l u₀ u₁ ^ 2` bounds on genuine
   Gaussian initial pairs in `(L^{1,1}(ℝⁿ) ∩ Y^{l+1}) × (L^{1,1}(ℝⁿ) ∩ Y^l)` for every valid
   dimension `n` and regularity index `l`.
4. **Counterexamples to un-repaired low-frequency `φ₂` estimates**:
   `\eqref{varphi_2baixafrequencia}` (`main.tex:1409-1414`, `t ≥ 0`) and
   `\eqref{estimatevarphi_2low}` (`main.tex:1570-1572`, `t > 0`) omit the Plancherel factor
   `(2π)^n`, and `main.tex:1411-1412` shrinks the second integral domain from `|ξ| ≤ √(e - 1)`
   to `|ξ| ≤ 1 < √(e - 1)`; we disprove all three literal statements on `Lp ℂ 2 volume` for
   every `n ≥ 1`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Function spaces $L^{1,1}(\mathbb{R}^n)$, $Y^\delta$, total mass $P_j$, and combined norm
    $I_{0,l}$ (Section 1, lines 189--201): `gaussianInit`, `gaussianInitLp`,
    `exists_intended_domain_initial_data`.
  - Un-repaired low-middle frequency estimate Lemma 4.2 (``,
    Section 4.1(ii), lines 1156--1164) and high-middle display `(4.14)` (Section 4.2(i),
    line 1190): `counterexample_lemma_lowMidFrequency_unrepaired_fourier`,
    `counterexample_lemma_lowMidFrequency_unrepaired`,
    `counterexample_highMidFrequency_unrepaired_fourier`,
    `counterexample_highMidFrequency_unrepaired`.
  - Un-repaired `I_{0,l}^2` factor in Theorems 1.1, 1.2, and 1.3 (``, ``,
    ``, Section 1, lines 203--235):
    `counterexample_profilePhi1_sq_initialDataNorm`,
    `counterexample_profilePhi2_sq_initialDataNorm`,
    `counterexample_profilePhi_sq_initialDataNorm`,
    `counterexample_theorem_1_1_branch1_unrepaired`,
    `counterexample_theorem_1_1_branch2_unrepaired`,
    `counterexample_theorem_1_2_branch1_unrepaired`,
    `counterexample_theorem_1_2_branch2_unrepaired`,
    `counterexample_theorem_1_3_unrepaired`.
  - Un-repaired `\eqref{varphi_2baixafrequencia}` and `\eqref{estimatevarphi_2low}` (Section 4.3,
    lines 1409--1414, 1570--1572): `counterexample_varphi2_lowFreq_domain_shrink`,
    `counterexample_varphi2_lowFreq_unrepaired_ge_zero`,
    `counterexample_varphi2_lowFreq_unrepaired_pos`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2104_08468

/-! ### 1. Concrete Euclidean Gaussian initial data and joint non-vacuity -/

/-- Concrete complex-valued Euclidean Gaussian $g_n(x) = e^{-\|x\|^2}$ on
`EuclideanSpace ℝ (Fin n)`. -/
def gaussianInit (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-(‖x‖ ^ 2 : ℂ))

/-- Unapplied definitional unfolding of `gaussianInit`. -/
theorem gaussianInit_def (n : ℕ) :
    gaussianInit n = fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(‖x‖ ^ 2 : ℂ)) := by
  unfold gaussianInit
  rfl

/-- Pointwise evaluation of `gaussianInit`. -/
@[simp, grind =]
theorem gaussianInit_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianInit n x = Complex.exp (-(‖x‖ ^ 2 : ℂ)) := by
  unfold gaussianInit
  rfl

/-- `gaussianInit n x` equals the real Gaussian `Real.exp (-‖x‖ ^ 2)` coerced to `ℂ`. -/
theorem gaussianInit_eq_ofReal_exp (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianInit n x = ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [gaussianInit_apply, Complex.ofReal_exp]
  push_cast
  rfl

/-- Pointwise norm of `gaussianInit`: `‖gaussianInit n x‖ = Real.exp (-‖x‖ ^ 2)`. -/
theorem norm_gaussianInit (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gaussianInit n x‖ = Real.exp (-‖x‖ ^ 2) := by
  rw [gaussianInit_eq_ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Continuity of `gaussianInit n`. -/
theorem continuous_gaussianInit (n : ℕ) : Continuous (gaussianInit n) := by
  rw [gaussianInit_def]
  fun_prop

/-- `gaussianInit n` is integrable on `EuclideanSpace ℝ (Fin n)` for every `n : ℕ`. -/
theorem integrable_gaussianInit (n : ℕ) : Integrable (gaussianInit n) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin n) (b := 1) (by simp) 0 0
  simpa [gaussianInit_def] using h

/-- `gaussianInit n` belongs to `L²(ℝⁿ, ℂ)` for every `n : ℕ`. -/
theorem memLp_gaussianInit (n : ℕ) : MemLp (gaussianInit n) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_gaussianInit n).aestronglyMeasurable]
  refine (integrable_gaussianInit n).norm.mono'
    (((continuous_gaussianInit n).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_gaussianInit]
  have hle : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x‖])
  nlinarith [Real.exp_pos (-‖x‖ ^ 2)]

/-- The Euclidean Gaussian `gaussianInit n` packaged as an element of `Lp ℂ 2 volume`. -/
def gaussianInitLp (n : ℕ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_gaussianInit n).toLp (gaussianInit n)

/-- Definitional unfolding of `gaussianInitLp`. -/
theorem gaussianInitLp_def (n : ℕ) :
    gaussianInitLp n = (memLp_gaussianInit n).toLp (gaussianInit n) := by
  unfold gaussianInitLp
  rfl

/-- Almost-everywhere evaluation of `gaussianInitLp n`. -/
theorem coeFn_gaussianInitLp (n : ℕ) :
    (⇑(gaussianInitLp n) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] gaussianInit n := by
  rw [gaussianInitLp_def]
  exact MemLp.coeFn_toLp (memLp_gaussianInit n)

/-- Any representative of `gaussianInitLp n` is integrable on `ℝⁿ`. -/
theorem integrable_gaussianInitLp (n : ℕ) :
    Integrable (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ) :=
  (integrable_gaussianInit n).congr (coeFn_gaussianInitLp n).symm

/-- `gaussianInit n` belongs to the first-moment weighted space `L^{1,1}(ℝⁿ)`. -/
theorem memL1Weighted_one_gaussianInit (n : ℕ) : MemL1Weighted 1 (gaussianInit n) := by
  rw [memL1Weighted_iff]
  refine ⟨integrable_gaussianInit n, ?_⟩
  have hdom_c : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 +
        0 * (⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ))) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin n) (b := 1 / 2) (by norm_num) 0 0
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      2 * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) := by
    refine (hdom_c.norm.const_mul 2).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hexp : -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 +
        0 * (⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ) =
        ((-(1 / 2) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ (1 : ℝ)) * ‖gaussianInit n x‖) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖x‖ ^ (1 : ℝ)) * ‖gaussianInit n x‖) := by
      simp_rw [Real.rpow_one, norm_gaussianInit]
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ (1 + ‖x‖ ^ (1 : ℝ)) * ‖gaussianInit n x‖ :=
    mul_nonneg (by positivity) (norm_nonneg _)
  rw [Real.norm_of_nonneg hnn, Real.rpow_one, norm_gaussianInit]
  have h1 : 1 + ‖x‖ ≤ 2 * Real.exp ((1 / 2) * ‖x‖ ^ 2) := by
    have ha := Real.add_one_le_exp ((1 / 2) * ‖x‖ ^ 2)
    nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  calc
    (1 + ‖x‖) * Real.exp (-‖x‖ ^ 2)
      ≤ (2 * Real.exp ((1 / 2) * ‖x‖ ^ 2)) * Real.exp (-‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * (Real.exp ((1 / 2) * ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2)) := by ring
    _ = 2 * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- `gaussianInitLp n` belongs to `L^{1,1}(ℝⁿ)`. -/
theorem memL1Weighted_one_gaussianInitLp (n : ℕ) :
    MemL1Weighted 1 (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ) := by
  rw [memL1Weighted_iff]
  refine ⟨integrable_gaussianInitLp n, ?_⟩
  refine (memL1Weighted_one_gaussianInit n).2.congr ?_
  filter_upwards [coeFn_gaussianInitLp n] with x hx
  rw [hx]

/-- Explicit unnormalized Fourier transform of `gaussianInit n`:
`paperFourier (gaussianInit n) ξ = π^{n/2} e^{-‖ξ‖² / 4}`. -/
theorem paperFourier_gaussianInit (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (gaussianInit n) ξ =
      ((Real.pi ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [paperFourier_def]
  have hint : (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * gaussianInit n x) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2 + (-Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) := by
    ext x
    rw [gaussianInit_apply, ← Complex.exp_add, real_inner_comm]
    congr 1
    ring
  rw [hint, GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin n) (b := 1) (by simp) (-Complex.I) ξ]
  simp only [Fintype.card_fin, div_one]
  have hpow : (Real.pi : ℂ) ^ ((n : ℂ) / 2) = ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have hexp : Complex.exp ((-Complex.I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * 1)) =
      ((Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hI : (-Complex.I) ^ 2 = -1 := by simp [Complex.I_sq]
    rw [hI]
    push_cast
    ring
  rw [hpow, hexp]
  push_cast
  rfl

/-- Total mass of `gaussianInit n`: `fourierMass (gaussianInit n) = π^{n/2}`. -/
theorem fourierMass_gaussianInit (n : ℕ) :
    fourierMass (gaussianInit n) = ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have h0 := paperFourier_gaussianInit n 0
  rw [paperFourier_def] at h0
  simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, mul_one] at h0
  rwa [← fourierMass_def] at h0

/-- Total mass of `gaussianInitLp n`: `fourierMass (gaussianInitLp n) = π^{n/2}`. -/
theorem fourierMass_gaussianInitLp (n : ℕ) :
    fourierMass (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ) =
      ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  rw [fourierMass_def, integral_congr_ae (coeFn_gaussianInitLp n), ← fourierMass_def,
    fourierMass_gaussianInit]

/-- `fourierMass (gaussianInitLp n)` is nonzero for every `n : ℕ`. -/
theorem fourierMass_gaussianInitLp_ne_zero (n : ℕ) :
    fourierMass (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ) ≠ 0 := by
  rw [fourierMass_gaussianInitLp]
  exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos Real.pi_pos _).ne'

/-- Squared `L²` norm of `gaussianInitLp n`: `‖gaussianInitLp n‖ ^ 2 = (π / 2)^{n/2}`. -/
theorem norm_sq_gaussianInitLp (n : ℕ) :
    ‖gaussianInitLp n‖ ^ 2 = (Real.pi / 2) ^ ((n : ℝ) / 2) := by
  rw [← integral_norm_sq_eq_norm_sq]
  have hcongr : (∫ x : EuclideanSpace ℝ (Fin n), ‖gaussianInitLp n x‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-2 * ‖x‖ ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianInitLp n] with x hx
    rw [hx, norm_gaussianInit, sq, ← Real.exp_add]
    congr 1
    ring
  rw [hcongr, GaussianFourier.integral_rexp_neg_mul_sq_norm (b := 2) two_pos,
    finrank_euclideanSpace_fin]

/-- `0 < ‖gaussianInitLp n‖` for every `n : ℕ`. -/
theorem norm_gaussianInitLp_pos (n : ℕ) : 0 < ‖gaussianInitLp n‖ := by
  have hsq : 0 < ‖gaussianInitLp n‖ ^ 2 := by
    rw [norm_sq_gaussianInitLp]
    exact Real.rpow_pos_of_pos (div_pos Real.pi_pos two_pos) _
  nlinarith [norm_nonneg (gaussianInitLp n)]

/-- `gaussianInitLp n ≠ 0` for every `n : ℕ`. -/
theorem gaussianInitLp_ne_zero (n : ℕ) : gaussianInitLp n ≠ 0 :=
  norm_pos_iff.1 (norm_gaussianInitLp_pos n)

/-- Almost-everywhere formula for `paperFourierLp n (gaussianInitLp n)`. -/
theorem coeFn_paperFourierLp_gaussianInitLp (n : ℕ) :
    (⇑(paperFourierLp n (gaussianInitLp n)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.pi ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ) := by
  filter_upwards [coeFn_paperFourierLp_toLp (integrable_gaussianInit n) (memLp_gaussianInit n)]
    with ξ hξ
  rw [← gaussianInitLp_def, paperFourier_gaussianInit] at hξ
  exact hξ

private lemma aestronglyMeasurable_shiftedLogWeight_rpow (n : ℕ) (δ : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ shiftedLogWeight ξ ^ δ) volume :=
  (Continuous.rpow_const (continuous_shiftedLogWeight n) fun ξ ↦
    Or.inl (shiftedLogWeight_pos ξ).ne').aestronglyMeasurable

/-- `gaussianInitLp n` belongs to the logarithmic Sobolev space `Y^δ` for every `δ ≥ 0`. -/
theorem memY_gaussianInit (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : MemY δ (gaussianInitLp n) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact memY_zero (gaussianInitLp n)
  · have hdom_c : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(1 / 4 : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          0 * (⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫_ℝ : ℂ))) :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
        (ι := Fin n) (b := 1 / 4) (by norm_num) 0 0
    set C : ℝ := Real.pi ^ (n : ℝ) * (4 : ℝ) ^ δ * Real.exp (1 / 4) * (δ / Real.exp 1) ^ δ
    have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ C * Real.exp (-‖ξ‖ ^ 2 / 4)) := by
      refine (hdom_c.norm.const_mul C).congr (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      have hexp : -(1 / 4 : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          0 * (⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫_ℝ : ℂ) =
          ((-‖ξ‖ ^ 2 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    refine hdom.mono' ((aestronglyMeasurable_shiftedLogWeight_rpow n δ).mul
      ((Lp.aestronglyMeasurable (paperFourierLp n (gaussianInitLp n))).norm.pow 2)) ?_
    filter_upwards [coeFn_paperFourierLp_gaussianInitLp n] with ξ hξ
    have hnn : 0 ≤ shiftedLogWeight ξ ^ δ * ‖paperFourierLp n (gaussianInitLp n) ξ‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _) (sq_nonneg _)
    have hlog_le : shiftedLogWeight ξ ≤ 1 + ‖ξ‖ ^ 2 := by
      rw [shiftedLogWeight_def]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖ξ‖ ^ 2)]
    have hrpow_le : shiftedLogWeight ξ ^ δ ≤ (1 + ‖ξ‖ ^ 2) ^ δ :=
      Real.rpow_le_rpow (shiftedLogWeight_pos ξ).le hlog_le hδ_pos.le
    rw [Real.norm_of_nonneg hnn, hξ, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast (Real.pi ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul Real.pi_pos.le,
      show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by norm_num, sq (Real.exp _), ← Real.exp_add]
    set s : ℝ := (1 + ‖ξ‖ ^ 2) / 4
    have hs : 0 < s := by dsimp only [s]; positivity
    have h4s : (1 + ‖ξ‖ ^ 2) ^ δ = (4 : ℝ) ^ δ * s ^ δ := by
      rw [show (1 + ‖ξ‖ ^ 2 : ℝ) = 4 * s by dsimp only [s]; ring,
        Real.mul_rpow (by norm_num) hs.le]
    have hexp_split : Real.exp (-‖ξ‖ ^ 2 / 4 + -‖ξ‖ ^ 2 / 4) =
        Real.exp (1 / 4) * Real.exp (-s) * Real.exp (-‖ξ‖ ^ 2 / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s]; ring
    rw [hexp_split]
    calc
      shiftedLogWeight ξ ^ δ *
          (Real.pi ^ (n : ℝ) * (Real.exp (1 / 4) * Real.exp (-s) * Real.exp (-‖ξ‖ ^ 2 / 4)))
        ≤ (1 + ‖ξ‖ ^ 2) ^ δ *
            (Real.pi ^ (n : ℝ) * (Real.exp (1 / 4) * Real.exp (-s) * Real.exp (-‖ξ‖ ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_right hrpow_le (by positivity)
      _ = (Real.pi ^ (n : ℝ) * (4 : ℝ) ^ δ * Real.exp (1 / 4) * Real.exp (-‖ξ‖ ^ 2 / 4)) *
            (s ^ δ * Real.exp (-s)) := by rw [h4s]; ring
      _ ≤ (Real.pi ^ (n : ℝ) * (4 : ℝ) ^ δ * Real.exp (1 / 4) * Real.exp (-‖ξ‖ ^ 2 / 4)) *
            (δ / Real.exp 1) ^ δ :=
          mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le hδ_pos hs.le) (by positivity)
      _ = C * Real.exp (-‖ξ‖ ^ 2 / 4) := by dsimp only [C]; ring

/-- Strict positivity of `initialDataNorm l (gaussianInitLp n) 0` for `l ≥ 0`. -/
theorem initialDataNorm_gaussianInit_pos (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    0 < initialDataNorm l (gaussianInitLp n) 0 := by
  have hy_pos : 0 < yNormSq (l + 1) (gaussianInitLp n) := by
    have h1 := two_pi_pow_mul_norm_sq_le_yNormSq (by linarith : 0 ≤ l + 1)
      (memY_gaussianInit n (by linarith))
    have h2 : 0 < (2 * Real.pi) ^ n * ‖gaussianInitLp n‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_gaussianInitLp_pos n))
    exact h2.trans_le h1
  rw [initialDataNorm_def]
  refine Real.sqrt_pos.2 ?_
  have hnn1 : 0 ≤ l1WeightedNorm 1 (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 :=
    sq_nonneg _
  have hnn2 : 0 ≤ l1WeightedNorm 1
      ((0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ yNormSq l (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    yNormSq_nonneg l 0
  linarith

/-- Strict positivity of `initialDataNorm l (gaussianInitLp n) (gaussianInitLp n)` for `l ≥ 0`. -/
theorem initialDataNorm_gaussianInit_both_pos (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    0 < initialDataNorm l (gaussianInitLp n) (gaussianInitLp n) := by
  have hy_pos : 0 < yNormSq (l + 1) (gaussianInitLp n) := by
    have h1 := two_pi_pow_mul_norm_sq_le_yNormSq (by linarith : 0 ≤ l + 1)
      (memY_gaussianInit n (by linarith))
    have h2 : 0 < (2 * Real.pi) ^ n * ‖gaussianInitLp n‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_gaussianInitLp_pos n))
    exact h2.trans_le h1
  rw [initialDataNorm_def]
  refine Real.sqrt_pos.2 ?_
  have hnn1 : 0 ≤ l1WeightedNorm 1 (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 :=
    sq_nonneg _
  have hnn2 : 0 ≤ yNormSq l (gaussianInitLp n) := yNormSq_nonneg l (gaussianInitLp n)
  linarith

/-- Joint non-vacuity of all main-theorem hypotheses: for every dimension `n : ℕ` and every
regularity index `l ≥ 0`, the concrete Gaussian pair `(gaussianInitLp n, gaussianInitLp n)` has
both components nonzero, belongs to `(L^{1,1}(ℝⁿ) ∩ Y^{l+1}) × (L^{1,1}(ℝⁿ) ∩ Y^l)`, has nonzero
combined total mass `P₀ + P₁ ≠ 0`, and has strictly positive `initialDataNorm`. -/
theorem exists_intended_domain_initial_data (n : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    ∃ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ∧
      MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ∧
      MemY (l + 1) u₀ ∧ MemY l u₁ ∧
      fourierMass (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) +
        fourierMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ≠ 0 ∧
      0 < initialDataNorm l u₀ u₁ := by
  refine ⟨gaussianInitLp n, gaussianInitLp n,
    gaussianInitLp_ne_zero n, gaussianInitLp_ne_zero n,
    memL1Weighted_one_gaussianInitLp n, memL1Weighted_one_gaussianInitLp n,
    memY_gaussianInit n (by linarith), memY_gaussianInit n hl, ?_,
    initialDataNorm_gaussianInit_both_pos n hl⟩
  rw [fourierMass_gaussianInitLp]
  have hpos : (0 : ℝ) < 2 * Real.pi ^ ((n : ℝ) / 2) :=
    mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _)
  have heq : (((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) +
      ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ)) =
      ((2 * Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [heq]
  exact Complex.ofReal_ne_zero.2 hpos.ne'

/-! ### 2. Counterexamples to un-repaired middle-frequency bounds (`main.tex:1156-1164, 1190`) -/

private lemma logWeight_le_one_of_le_sqrt_exp_sub_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)) : logWeight ξ ≤ 1 := by
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsq : ‖ξ‖ ^ 2 ≤ Real.exp 1 - 1 := by
    calc
      ‖ξ‖ ^ 2 ≤ Real.sqrt (Real.exp 1 - 1) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ξ]) hξ
      _ = Real.exp 1 - 1 := Real.sq_sqrt he
  calc
    logWeight ξ = Real.log (1 + ‖ξ‖ ^ 2) := logWeight_def ξ
    _ ≤ Real.log (Real.exp 1) := Real.log_le_log (by positivity) (by linarith)
    _ = 1 := Real.log_exp 1

private lemma one_add_half_mul_le_solMult_sum_sq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 6) :
    1 + t / 2 ≤ (solMult0 t ξ + solMult1 t ξ) ^ 2 := by
  have hA_pos : 0 < charA ξ := charA_pos ξ
  have hA_le : charA ξ ≤ 1 / 2 := charA_le_half ξ
  have hexp_ge : 1 - t / 2 ≤ Real.exp (-charA ξ * t) := by
    have h1 : 1 - t / 2 ≤ Real.exp (-t / 2) := by
      linarith [Real.add_one_le_exp (-t / 2)]
    have h2 : Real.exp (-t / 2) ≤ Real.exp (-charA ξ * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact h1.trans h2
  have hbase : (1 - t / 2) * (1 + t - t ^ 2) ≤ solMult0 t ξ + solMult1 t ξ := by
    by_cases hlt : ‖ξ‖ < freqDelta
    · rw [solMult0_of_lt_freqDelta hlt, solMult1_of_lt_freqDelta hlt, ← mul_add]
      have hC_pos : 0 < charC ξ := charC_pos_of_lt_freqDelta hlt
      have hcosh : 1 ≤ Real.cosh (charC ξ * t) := Real.one_le_cosh _
      have hsinh : t ≤ Real.sinh (charC ξ * t) / charC ξ := by
        rw [le_div_iff₀ hC_pos, mul_comm]
        exact Real.self_le_sinh_iff.2 (mul_nonneg hC_pos.le ht₀)
      have hinner : 1 + t - t ^ 2 ≤ Real.cosh (charC ξ * t) +
          charA ξ * (Real.sinh (charC ξ * t) / charC ξ) +
          Real.sinh (charC ξ * t) / charC ξ := by
        nlinarith [sq_nonneg t]
      exact mul_le_mul hexp_ge hinner (by nlinarith) (Real.exp_pos _).le
    · by_cases heq : ‖ξ‖ = freqDelta
      · rw [solMult0_of_eq_freqDelta heq, solMult1_of_eq_freqDelta heq, ← add_mul,
          mul_comm (1 - t / 2)]
        have hinner : 1 + t - t ^ 2 ≤ 1 + charA ξ * t + t := by nlinarith [sq_nonneg t]
        exact mul_le_mul hinner hexp_ge (by nlinarith) (by positivity)
      · have hgt : freqDelta < ‖ξ‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
        rw [solMult0_of_freqDelta_lt hgt, solMult1_of_freqDelta_lt hgt, ← mul_add]
        have hB_pos : 0 < charB ξ := charB_pos_of_freqDelta_lt hgt
        have hB_le : charB ξ ≤ 1 := by
          calc
            charB ξ ≤ Real.sqrt (logWeight ξ) := charB_le_sqrt_logWeight hgt.le
            _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (logWeight_le_one_of_le_sqrt_exp_sub_one hξ)
            _ = 1 := Real.sqrt_one
        have hcos : 1 - t ^ 2 / 2 ≤ Real.cos (charB ξ * t) := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := charB ξ * t)
          have hsq : (charB ξ * t) ^ 2 ≤ t ^ 2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg t) (by nlinarith)
          linarith
        have hsin : t - t ^ 2 / 2 ≤ Real.sin (charB ξ * t) / charB ξ := by
          have h1 := Real.sin_ge_sub_cube (mul_nonneg hB_pos.le ht₀)
          have hdiv : t - charB ξ ^ 2 * t ^ 3 / 6 ≤ Real.sin (charB ξ * t) / charB ξ := by
            rw [le_div_iff₀ hB_pos]
            nlinarith
          have hB_sq : charB ξ ^ 2 ≤ 1 := by nlinarith
          have hc : charB ξ ^ 2 * t ^ 3 / 6 ≤ t ^ 2 / 2 := by
            have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
            nlinarith [sq_nonneg t]
          linarith
        have hsin_nn : 0 ≤ Real.sin (charB ξ * t) / charB ξ := by nlinarith
        have hinner : 1 + t - t ^ 2 ≤ Real.cos (charB ξ * t) +
            charA ξ * (Real.sin (charB ξ * t) / charB ξ) +
            Real.sin (charB ξ * t) / charB ξ := by
          nlinarith
        exact mul_le_mul hexp_ge hinner (by nlinarith) (Real.exp_pos _).le
  have hlin : 1 + t / 4 ≤ (1 - t / 2) * (1 + t - t ^ 2) := by
    nlinarith [sq_nonneg t]
  have hsum : 1 + t / 4 ≤ solMult0 t ξ + solMult1 t ξ := hlin.trans hbase
  have hsq : (1 + t / 4) ^ 2 ≤ (solMult0 t ξ + solMult1 t ξ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hsum 2
  nlinarith [sq_nonneg t]

private def freqShell (n : ℕ) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}

private lemma measurableSet_freqShell (n : ℕ) (r₁ r₂ : ℝ) : MeasurableSet (freqShell n r₁ r₂) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

private lemma volume_freqShell_lt_top (n : ℕ) (r₁ r₂ : ℝ) : volume (freqShell n r₁ r₂) < ⊤ := by
  have hsub : freqShell n r₁ r₂ ⊆ Metric.closedBall 0 r₂ := by
    intro ξ hξ
    simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

private lemma shell_u0_data {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (V : ℝ),
      0 < V ∧
      volume.real (freqShell n r₁ r₂) = V ∧
      ‖paperFourierLp n u₀‖ ^ 2 = V ∧
      ‖u₀‖ ^ 2 = ((2 * Real.pi) ^ n)⁻¹ * V ∧
      (∀ᵐ ξ ∂volume,
        paperFourierLp n u₀ ξ = (freqShell n r₁ r₂).indicator (fun _ ↦ (1 : ℂ)) ξ) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := freqShell n r₁ r₂
  have hS_meas : MeasurableSet S := measurableSet_freqShell n r₁ r₂
  have hS_lt_top : volume S < ⊤ := volume_freqShell_lt_top n r₁ r₂
  let g_raw : EuclideanSpace ℝ (Fin n) → ℂ := S.indicator fun _ ↦ 1
  have hg_mem : MemLp g_raw 2 volume :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet 1 (Or.inr hS_lt_top.ne)
  let gLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hg_mem.toLp g_raw
  let u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := (paperFourierLp n).symm gLp
  set V : ℝ := volume.real S
  have hV_eq : (∫ _ in S, (1 : ℝ)) = V := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hV_pos : 0 < V := by
    rw [← hV_eq]
    change 0 < ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}, (fun _ ↦ (1 : ℝ)) ‖ξ‖
    rw [setIntegral_radial_norm_Icc_rpow hn hr₁.le (fun _ ↦ (1 : ℝ))]
    refine mul_pos (MvPolynomial.sphereSurfaceArea_pos hn) ?_
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlo : IntegrableOn (fun _ : ℝ ↦ r₁ ^ ((n : ℝ) - 1)) (Set.Icc r₁ r₂) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have hhi : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * (1 : ℝ)) (Set.Icc r₁ r₂) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      exact (ContinuousOn.rpow_const (s := Set.Icc r₁ r₂) continuousOn_id
        fun r hr ↦ Or.inl (hr₁.trans_le hr.1).ne').mul continuousOn_const
    have hmono := setIntegral_mono_on hlo hhi measurableSet_Icc fun r hr ↦ by
      rw [mul_one]
      exact Real.rpow_le_rpow hr₁.le hr.1 hn1
    rw [setIntegral_const, Real.volume_real_Icc_of_le hr₁₂.le, smul_eq_mul] at hmono
    have hpos_const : 0 < (r₂ - r₁) * r₁ ^ ((n : ℝ) - 1) :=
      mul_pos (sub_pos.2 hr₁₂) (Real.rpow_pos_of_pos hr₁ _)
    exact hpos_const.trans_le hmono
  have hhat_eq : paperFourierLp n u₀ = gLp :=
    ContinuousLinearEquiv.apply_symm_apply (paperFourierLp n) gLp
  have hnorm_hat : ‖paperFourierLp n u₀‖ ^ 2 = V := by
    rw [hhat_eq, ← integral_norm_sq_eq_norm_sq]
    have hcongr : (∫ ξ : EuclideanSpace ℝ (Fin n), ‖gLp ξ‖ ^ 2) =
        ∫ ξ : EuclideanSpace ℝ (Fin n), S.indicator (fun _ ↦ (1 : ℝ)) ξ := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hg_mem] with ξ hξ
      rw [hξ]
      dsimp only [g_raw]
      by_cases hm : ξ ∈ S <;> simp [hm]
    rw [hcongr, integral_indicator hS_meas, hV_eq]
  have hnorm_u₀ : ‖u₀‖ ^ 2 = ((2 * Real.pi) ^ n)⁻¹ * V := by
    rw [norm_paperFourierLp_symm_sq gLp, ← hhat_eq, hnorm_hat]
  have hae_hat : ∀ᵐ ξ ∂volume,
      paperFourierLp n u₀ ξ = S.indicator (fun _ ↦ (1 : ℂ)) ξ := by
    rw [hhat_eq]
    exact MemLp.coeFn_toLp hg_mem
  exact ⟨u₀, V, hV_pos, rfl, hnorm_hat, hnorm_u₀, hae_hat⟩

private lemma shell_counterexample_data {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ Real.sqrt (Real.exp 1 - 1)) :
    ∃ (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (V : ℝ),
      0 < V ∧
      ‖paperFourierLp n u₀‖ ^ 2 = V ∧
      ‖u₀‖ ^ 2 ≤ V ∧
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 6 →
        (1 + t / 2) * V ≤
          ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂},
            ‖paperFourierLp n (plateSolution u₀ u₀ t) ξ‖ ^ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := freqShell n r₁ r₂
  have hS_meas : MeasurableSet S := measurableSet_freqShell n r₁ r₂
  have hS_lt_top : volume S < ⊤ := volume_freqShell_lt_top n r₁ r₂
  obtain ⟨u₀, V, hV_pos, hV_eq, hnorm_hat, hnorm_u₀, hae_hat⟩ := shell_u0_data hn hr₁ hr₁₂
  have hnorm_le : ‖u₀‖ ^ 2 ≤ V := by
    have hinv_le : ((2 * Real.pi) ^ n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.two_le_pi]))
    rw [hnorm_u₀]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_le hV_pos.le
  refine ⟨u₀, V, hV_pos, hnorm_hat, hnorm_le, fun {t} ht₀ ht₁ ↦ ?_⟩
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ 1 + t / 2) S :=
    integrableOn_const hS_lt_top.ne
  have hint_sol : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖paperFourierLp n (plateSolution u₀ u₀ t) ξ‖ ^ 2) S :=
    (integrable_norm_sq_lp _).integrableOn
  have hae : ∀ᵐ ξ ∂(volume.restrict S),
      1 + t / 2 ≤ ‖paperFourierLp n (plateSolution u₀ u₀ t) ξ‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (coeFn_paperFourierLp_plateSolution u₀ u₀ t),
      ae_restrict_of_ae hae_hat, ae_restrict_mem hS_meas] with ξ hsol hg hξS
    have hhat_ξ : paperFourierLp n u₀ ξ = 1 := by
      rw [hg, Set.indicator_of_mem hξS]
    have hfsol : fourierSol (1 : ℂ) (1 : ℂ) t ξ = ((solMult0 t ξ + solMult1 t ξ : ℝ) : ℂ) := by
      change (solMult0 t ξ : ℂ) * 1 + (solMult1 t ξ : ℂ) * 1 = _; push_cast; ring
    rw [hsol, hhat_ξ, hfsol, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact one_add_half_mul_le_solMult_sum_sq (hξS.2.trans hr₂) ht₀ ht₁
  have hmono := integral_mono_ae hint_const hint_sol hae
  rw [setIntegral_const, hV_eq, smul_eq_mul, mul_comm] at hmono
  exact hmono

private lemma norm_sq_le_norm_paperFourierLp_sq {n : ℕ}
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖u‖ ^ 2 ≤ ‖paperFourierLp n u‖ ^ 2 := by
  have h2pi_gt : 1 ≤ (2 * Real.pi) ^ n :=
    one_le_pow₀ (by linarith [Real.two_le_pi])
  rw [norm_paperFourierLp_sq]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h2pi_gt (sq_nonneg ‖u‖)

private lemma lowMid_shell_contradiction {n : ℕ} (hn : 1 ≤ n) (C_η : ℝ)
    (N : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) → ℝ)
    (hN_le : ∀ u, N u ≤ ‖paperFourierLp n u‖ ^ 2)
    (hbound : ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ t : ℝ, 0 < t →
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ freqDelta},
          ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
          Real.exp (-cDelta * t) * N u₀ +
            C_η * t ^ 2 * Real.exp (-cDelta * t) * N u₀ +
            t ^ 2 * Real.exp (-cDelta * t) * N u₁) : False := by
  obtain ⟨u₀, V, hV_pos, hnorm_hat, _, hlow⟩ :=
    shell_counterexample_data hn freqEta_pos freqEta_lt_freqDelta freqDelta_lt_sqrt_exp_sub_one.le
  set M : ℝ := |C_η| + 1
  have hM_pos : 0 < M := by positivity
  set t : ℝ := min (1 / 6) (1 / (4 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_sixth : t ≤ 1 / 6 := min_le_left _ _
  have hlo := hlow ht_pos.le ht_le_sixth
  have hhi := hbound u₀ u₀ t ht_pos
  have hexp_le : Real.exp (-cDelta * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [cDelta_pos])
  have hMt : M * t ≤ 1 / 4 := by
    calc
      M * t ≤ M * (1 / (4 * M)) :=
        mul_le_mul_of_nonneg_left (min_le_right (1 / 6) (1 / (4 * M))) hM_pos.le
      _ = 1 / 4 := by field_simp [hM_pos.ne']
  have hMt2 : M * t ^ 2 ≤ t / 4 := by
    calc
      M * t ^ 2 = (M * t) * t := by ring
      _ ≤ (1 / 4) * t := mul_le_mul_of_nonneg_right hMt ht_pos.le
      _ = t / 4 := by ring
  have hN_V : N u₀ ≤ V := (hN_le u₀).trans_eq hnorm_hat
  have hc1 : C_η + 1 ≤ M := by dsimp only [M]; linarith [le_abs_self C_η]
  have hc2 : -M ≤ C_η + 1 := by dsimp only [M]; linarith [neg_abs_le C_η]
  have hcoef : 0 ≤ 1 + (C_η + 1) * t ^ 2 := by
    have h1 : -M * t ^ 2 ≤ (C_η + 1) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg t)
    linarith
  have hrhs_le : Real.exp (-cDelta * t) * N u₀ +
      C_η * t ^ 2 * Real.exp (-cDelta * t) * N u₀ +
      t ^ 2 * Real.exp (-cDelta * t) * N u₀ ≤ (1 + M * t ^ 2) * V := by
    rw [show Real.exp (-cDelta * t) * N u₀ + C_η * t ^ 2 * Real.exp (-cDelta * t) * N u₀ +
        t ^ 2 * Real.exp (-cDelta * t) * N u₀ =
        ((1 + (C_η + 1) * t ^ 2) * Real.exp (-cDelta * t)) * N u₀ by ring]
    have h3 : (1 + (C_η + 1) * t ^ 2) * Real.exp (-cDelta * t) ≤ 1 + M * t ^ 2 :=
      (mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg t)])
        (Real.exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _))
    exact (mul_le_mul_of_nonneg_left hN_V (mul_nonneg hcoef (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_right h3 hV_pos.le)
  have hstrict : (1 + M * t ^ 2) * V < (1 + t / 2) * V :=
    mul_lt_mul_of_pos_right (by linarith) hV_pos
  linarith

/-- Disproof of the Fourier-norm version of un-repaired low-middle frequency decay: for every
`n ≥ 1`, there does not exist any constant `C_η : ℝ` such that the low-middle frequency integral
is bounded by `e^{-cDelta t} ‖û₀‖² + C_η t² e^{-cDelta t} ‖û₀‖² + t² e^{-cDelta t} ‖û₁‖²` for
all `u₀, u₁ ∈ L²(ℝⁿ)` and `t > 0` (the Cauchy--Schwarz factor `3` cannot be omitted). -/
theorem counterexample_lemma_lowMidFrequency_unrepaired_fourier {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ C_η : ℝ,
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∀ t : ℝ, 0 < t →
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ freqDelta},
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
            Real.exp (-cDelta * t) * ‖paperFourierLp n u₀‖ ^ 2 +
              C_η * t ^ 2 * Real.exp (-cDelta * t) * ‖paperFourierLp n u₀‖ ^ 2 +
              t ^ 2 * Real.exp (-cDelta * t) * ‖paperFourierLp n u₁‖ ^ 2 := by
  rintro ⟨C_η, hbound⟩
  exact lowMid_shell_contradiction hn C_η (fun u ↦ ‖paperFourierLp n u‖ ^ 2)
    (fun _ ↦ le_rfl) hbound

/-- Disproof of the literal spatial-norm low-middle frequency estimate: for every `n ≥ 1`, there
does not exist any constant `C_η : ℝ` such that the low-middle frequency integral is bounded by
`e^{-cDelta t} ‖u₀‖² + C_η t² e^{-cDelta t} ‖u₀‖² + t² e^{-cDelta t} ‖u₁‖²` for all
`u₀, u₁ ∈ L²(ℝⁿ)` and `t > 0`. -/
theorem counterexample_lemma_lowMidFrequency_unrepaired {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ C_η : ℝ,
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        ∀ t : ℝ, 0 < t →
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ freqDelta},
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
            Real.exp (-cDelta * t) * ‖u₀‖ ^ 2 +
              C_η * t ^ 2 * Real.exp (-cDelta * t) * ‖u₀‖ ^ 2 +
              t ^ 2 * Real.exp (-cDelta * t) * ‖u₁‖ ^ 2 := by
  rintro ⟨C_η, hbound⟩
  exact lowMid_shell_contradiction hn C_η (fun u ↦ ‖u‖ ^ 2)
    norm_sq_le_norm_paperFourierLp_sq hbound

/-- Disproof of the Fourier-norm version of un-repaired high-middle frequency decay: for every
`n ≥ 1`, the inequality
`∫_{δ ≤ ‖ξ‖ ≤ √(e-1)} ‖û(t, ξ)‖² ≤ e^{-t/2} ‖û₀‖² + (1/4) t² e^{-t/2} ‖û₀‖² + t² e^{-t/2} ‖û₁‖²`
fails for suitable `u₀, u₁ ∈ L²(ℝⁿ)` and `t > 0`. -/
theorem counterexample_highMidFrequency_unrepaired_fourier {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ t : ℝ, 0 < t →
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) |
            freqDelta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
          ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
          Real.exp (-t / 2) * ‖paperFourierLp n u₀‖ ^ 2 +
            (1 / 4) * t ^ 2 * Real.exp (-t / 2) * ‖paperFourierLp n u₀‖ ^ 2 +
            t ^ 2 * Real.exp (-t / 2) * ‖paperFourierLp n u₁‖ ^ 2 := by
  intro hbound
  obtain ⟨u₀, V, hV_pos, hnorm_hat, _, hlow⟩ :=
    shell_counterexample_data hn freqDelta_pos freqDelta_lt_sqrt_exp_sub_one le_rfl
  have hlo := hlow (t := 1 / 6) (by norm_num) le_rfl
  have hhi := hbound u₀ u₀ (1 / 6) (by norm_num)
  rw [hnorm_hat] at hhi
  have hexp_le : Real.exp (-(1 / 6 : ℝ) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hrhs : Real.exp (-(1 / 6 : ℝ) / 2) * V +
      (1 / 4) * (1 / 6 : ℝ) ^ 2 * Real.exp (-(1 / 6 : ℝ) / 2) * V +
      (1 / 6 : ℝ) ^ 2 * Real.exp (-(1 / 6 : ℝ) / 2) * V ≤ (149 / 144) * V := by
    have h1 : Real.exp (-(1 / 6 : ℝ) / 2) * V +
        (1 / 4) * (1 / 6 : ℝ) ^ 2 * Real.exp (-(1 / 6 : ℝ) / 2) * V +
        (1 / 6 : ℝ) ^ 2 * Real.exp (-(1 / 6 : ℝ) / 2) * V =
        (149 / 144) * Real.exp (-(1 / 6 : ℝ) / 2) * V := by ring
    rw [h1]
    nlinarith
  have hlt : (149 / 144 : ℝ) * V < (1 + (1 / 6 : ℝ) / 2) * V := by nlinarith
  linarith

/-- Disproof of the literal spatial-norm high-middle frequency inequality: for every `n ≥ 1`,
`∫_{δ ≤ ‖ξ‖ ≤ √(e-1)} ‖û(t, ξ)‖² ≤ e^{-t/2} ‖u₀‖² + (1/4) t² e^{-t/2} ‖u₀‖² + t² e^{-t/2} ‖u₁‖²`
fails for suitable `u₀, u₁ ∈ L²(ℝⁿ)` and `t > 0`. -/
theorem counterexample_highMidFrequency_unrepaired {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ t : ℝ, 0 < t →
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) |
            freqDelta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
          ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
          Real.exp (-t / 2) * ‖u₀‖ ^ 2 +
            (1 / 4) * t ^ 2 * Real.exp (-t / 2) * ‖u₀‖ ^ 2 +
            t ^ 2 * Real.exp (-t / 2) * ‖u₁‖ ^ 2 := by
  intro hbound
  refine counterexample_highMidFrequency_unrepaired_fourier hn fun u₀ u₁ t ht ↦
    (hbound u₀ u₁ t ht).trans ?_
  have h0 := norm_sq_le_norm_paperFourierLp_sq u₀
  have h1 := norm_sq_le_norm_paperFourierLp_sq u₁
  have ha : 0 ≤ Real.exp (-t / 2) := (Real.exp_pos _).le
  have hb : 0 ≤ (1 / 4) * t ^ 2 * Real.exp (-t / 2) := by positivity
  have hc : 0 ≤ t ^ 2 * Real.exp (-t / 2) := by positivity
  linarith [mul_le_mul_of_nonneg_left h0 ha, mul_le_mul_of_nonneg_left h0 hb,
    mul_le_mul_of_nonneg_left h1 hc]

/-! ### 3. Counterexamples to un-repaired `I_{0,l}^2` scaling in main profile theorems -/

private lemma charA_zero_eq (n : ℕ) :
    charA (0 : EuclideanSpace ℝ (Fin n)) = 1 / 2 := by
  have h : charA (0 : EuclideanSpace ℝ (Fin n)) =
      1 / (2 * shiftedLogWeight (0 : EuclideanSpace ℝ (Fin n))) := rfl
  rw [h, shiftedLogWeight_zero, mul_one]

private lemma charC_zero_eq (n : ℕ) :
    charC (0 : EuclideanSpace ℝ (Fin n)) = 1 / 2 := by
  have h : charC (0 : EuclideanSpace ℝ (Fin n)) =
      Real.sqrt (charDisc (0 : EuclideanSpace ℝ (Fin n))) /
        (2 * shiftedLogWeight (0 : EuclideanSpace ℝ (Fin n))) := rfl
  rw [h, charDisc_eq_charDiscReal, norm_zero, charDiscReal_zero, Real.sqrt_one,
    shiftedLogWeight_zero, mul_one]

private lemma solMult0_at_zero (n : ℕ) (t : ℝ) :
    solMult0 t (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ < freqDelta := by simp [freqDelta_pos]
  rw [solMult0_of_lt_freqDelta h0, charA_zero_eq, charC_zero_eq,
    mul_div_cancel₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.cosh_eq, Real.sinh_eq]
  have hring : Real.exp (-(1 / 2 : ℝ) * t) *
      ((Real.exp ((1 / 2 : ℝ) * t) + Real.exp (-((1 / 2 : ℝ) * t))) / 2 +
        (Real.exp ((1 / 2 : ℝ) * t) - Real.exp (-((1 / 2 : ℝ) * t))) / 2) =
      Real.exp (-(t / 2)) * Real.exp (t / 2) := by
    rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring, show (1 / 2 : ℝ) * t = t / 2 by ring]
    ring
  rw [hring, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma solMult1_at_zero (n : ℕ) (t : ℝ) :
    solMult1 t (0 : EuclideanSpace ℝ (Fin n)) = 1 - Real.exp (-t) := by
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ < freqDelta := by simp [freqDelta_pos]
  rw [solMult1_of_lt_freqDelta h0, charA_zero_eq, charC_zero_eq, Real.sinh_eq]
  have hring : Real.exp (-(1 / 2 : ℝ) * t) *
      (((Real.exp ((1 / 2 : ℝ) * t) - Real.exp (-((1 / 2 : ℝ) * t))) / 2) / (1 / 2)) =
      Real.exp (-(t / 2)) * Real.exp (t / 2) -
        Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
    rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring, show (1 / 2 : ℝ) * t = t / 2 by ring]
    ring
  rw [hring, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  congr 2
  ring

private lemma norm_sub_ge_three (a₀ b₀ a b : ℂ) :
    ‖a₀ - b₀‖ - ‖a - a₀‖ - ‖b - b₀‖ ≤ ‖a - b‖ := by
  have hsplit : a₀ - b₀ = (a - b) + (a₀ - a) + (b - b₀) := by ring
  have h1 := norm_add_le ((a - b) + (a₀ - a)) (b - b₀)
  have h2 := norm_add_le (a - b) (a₀ - a)
  rw [← hsplit] at h1
  rw [norm_sub_rev a₀ a] at h2
  linarith

private lemma norm_sub_ge_two (a₀ a b : ℂ) :
    ‖a₀‖ - ‖a - a₀‖ - ‖b‖ ≤ ‖a - b‖ := by
  simpa using norm_sub_ge_three a₀ 0 a b

private lemma norm_sub_ge_four (a₀ b₀ a b c : ℂ) :
    ‖a₀ - b₀‖ - ‖a - a₀‖ - ‖b - b₀‖ - ‖c‖ ≤ ‖a - (b + c)‖ := by
  have hsplit : a₀ - b₀ = (a - (b + c)) + (a₀ - a) + (b - b₀) + c := by ring
  have h1 := norm_add_le ((a - (b + c)) + (a₀ - a) + (b - b₀)) c
  have h2 := norm_add_le ((a - (b + c)) + (a₀ - a)) (b - b₀)
  have h3 := norm_add_le (a - (b + c)) (a₀ - a)
  rw [← hsplit] at h1
  rw [norm_sub_rev a₀ a] at h3
  linarith

private lemma norm_profilePhi2_gaussian_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    {ξ : EuclideanSpace ℝ (Fin n)}
    (hhat : paperFourierLp n (gaussianInitLp n) ξ =
      ((Real.pi ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ)) :
    ‖profilePhi2 (gaussianInitLp n) (gaussianInitLp n) t ξ‖ ≤
      2 * (t + 1) * Real.pi ^ ((n : ℝ) / 2) / t * ‖ξ‖ ^ 2 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [profilePhi2_of_ne_zero _ _ hξ, hhat]
    set P : ℝ := Real.pi ^ ((n : ℝ) / 2)
    have hP_pos : 0 < P := Real.rpow_pos_of_pos Real.pi_pos _
    have hw_pos : 0 < logWeight ξ := logWeight_pos hξ
    have hsq_pos : 0 < Real.sqrt (logWeight ξ) := Real.sqrt_pos.2 hw_pos
    have hsin_div : |Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)| ≤ t := by
      rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
      exact Real.abs_sin_le_abs.trans_eq
        (by rw [abs_of_nonneg (mul_nonneg hsq_pos.le ht.le), mul_comm])
    have hexp_log : Real.exp (-t / (2 * logWeight ξ)) ≤ 2 * ‖ξ‖ ^ 2 / t := by
      have hu : 0 < t / (2 * logWeight ξ) := by positivity
      rw [show -t / (2 * logWeight ξ) = -(t / (2 * logWeight ξ)) by ring, Real.exp_neg]
      exact (inv_anti₀ hu (by linarith [Real.add_one_le_exp (t / (2 * logWeight ξ))])).trans
        ((inv_div _ _).trans_le
          (div_le_div_of_nonneg_right (by linarith [logWeight_le_norm_sq ξ]) ht.le))
    have hcomb : (((Real.exp (-t / (2 * logWeight ξ)) *
          (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) : ℝ) : ℂ) *
          ((P * Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ) +
        ((Real.exp (-t / (2 * logWeight ξ)) *
          Real.cos (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) *
          ((P * Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ)) =
        ((Real.exp (-t / (2 * logWeight ξ)) *
          (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ) +
            Real.cos (Real.sqrt (logWeight ξ) * t)) *
          (P * Real.exp (-‖ξ‖ ^ 2 / 4)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcomb, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (mul_pos hP_pos (Real.exp_pos _))]
    have hsum_abs :
        |Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ) +
          Real.cos (Real.sqrt (logWeight ξ) * t)| ≤ t + 1 :=
      (abs_add_le _ _).trans (add_le_add hsin_div (Real.abs_cos_le_one _))
    have hPg : P * Real.exp (-‖ξ‖ ^ 2 / 4) ≤ P :=
      mul_le_of_le_one_right hP_pos.le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖ξ‖]))
    exact (mul_le_mul (mul_le_mul hexp_log hsum_abs (abs_nonneg _) (by positivity))
      hPg (by positivity) (by positivity)).trans_eq (by ring)

private lemma gaussian_profile_diffs_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht
    0 < ‖plateSolution (gaussianInitLp n) (gaussianInitLp n) t -
        (paperFourierLp n).symm
          (profilePhi1Lp hn (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ)
            (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ) ht)‖ ∧
    0 < ‖plateSolution (gaussianInitLp n) (gaussianInitLp n) t -
        (paperFourierLp n).symm
          (profilePhi2Lp (gaussianInitLp n) (gaussianInitLp n) ht_pos.le)‖ ∧
    0 < ‖plateSolution (gaussianInitLp n) (gaussianInitLp n) t -
        (paperFourierLp n).symm
          (profilePhi1Lp hn (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ)
              (gaussianInitLp n : EuclideanSpace ℝ (Fin n) → ℂ) ht +
            profilePhi2Lp (gaussianInitLp n) (gaussianInitLp n) ht_pos.le)‖ := by
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := gaussianInitLp n
  set P : ℝ := Real.pi ^ ((n : ℝ) / 2)
  have hP_pos : 0 < P := Real.rpow_pos_of_pos Real.pi_pos _
  let F_low : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    (((Real.exp (-charA ξ * t) *
        (Real.cosh (charC ξ * t) + charA ξ * (Real.sinh (charC ξ * t) / charC ξ)) +
      Real.exp (-charA ξ * t) * (Real.sinh (charC ξ * t) / charC ξ)) *
      (P * Real.exp (-‖ξ‖ ^ 2 / 4)) : ℝ) : ℂ)
  have hF_cont : ContinuousAt F_low 0 := by
    have hC0 : charC (0 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      rw [charC_zero_eq]; norm_num
    have hA : ContinuousAt (charA (n := n)) 0 := (continuous_charA n).continuousAt
    have hC : ContinuousAt (charC (n := n)) 0 := (continuous_charC n).continuousAt
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    refine ContinuousAt.mul ?_ (by fun_prop)
    refine ContinuousAt.add ?_ ?_
    · refine (Real.continuous_exp.continuousAt.comp (hA.neg.mul continuousAt_const)).mul ?_
      refine (Real.continuous_cosh.continuousAt.comp (hC.mul continuousAt_const)).add ?_
      exact hA.mul
        ((Real.continuous_sinh.continuousAt.comp (hC.mul continuousAt_const)).div hC hC0)
    · exact (Real.continuous_exp.continuousAt.comp (hA.neg.mul continuousAt_const)).mul
        ((Real.continuous_sinh.continuousAt.comp (hC.mul continuousAt_const)).div hC hC0)
  have hF_zero : F_low 0 = (((2 - Real.exp (-t)) * P : ℝ) : ℂ) := by
    dsimp only [F_low]
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ < freqDelta := by simp [freqDelta_pos]
    rw [← solMult0_of_lt_freqDelta h0, ← solMult1_of_lt_freqDelta h0,
      solMult0_at_zero, solMult1_at_zero, norm_zero]
    congr 1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    ring
  let Φ₁ : EuclideanSpace ℝ (Fin n) → ℂ :=
    profilePhi1 (g : EuclideanSpace ℝ (Fin n) → ℂ) (g : EuclideanSpace ℝ (Fin n) → ℂ) t
  have hΦ₁_cont : ContinuousAt Φ₁ 0 := (continuous_profilePhi1 _ _ t).continuousAt
  have hΦ₁_zero : Φ₁ 0 = ((2 * P : ℝ) : ℂ) := by
    dsimp only [Φ₁]
    rw [profilePhi1_def, fourierMass_gaussianInitLp, logWeight_zero, mul_zero, zero_mul,
      Real.exp_zero]
    push_cast
    ring
  set ε : ℝ := min (Real.exp (-t) * P / 4) (P / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.continuousAt_iff.1 hF_cont ε hε_pos
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    Metric.continuousAt_iff.1 hΦ₁_cont ε hε_pos
  set K₂ : ℝ := 2 * (t + 1) * P / t + 1
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  set r₃ : ℝ := Real.sqrt (ε / K₂)
  have hr₃_pos : 0 < r₃ := Real.sqrt_pos.2 (div_pos hε_pos hK₂_pos)
  set r : ℝ := min (min freqDelta r₁) (min r₂ r₃)
  have hr_pos : 0 < r := lt_min (lt_min freqDelta_pos hr₁_pos) (lt_min hr₂_pos hr₃_pos)
  have hr_δ : r ≤ freqDelta := (min_le_left _ _).trans (min_le_left _ _)
  have hr_1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_3 : r ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r
  have hB_pos : 0 < volume.real B := by
    rw [Measure.real]
    exact ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hr_pos)).ne'
      measure_ball_lt_top.ne
  have hball_lt_top : volume B < ⊤ := measure_ball_lt_top
  have h_l2_pos : ∀ ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      (∀ᵐ ξ ∂(volume.restrict B), ε ≤ ‖paperFourierLp n (plateSolution g g t) ξ - ψ ξ‖) →
      0 < ‖plateSolution g g t - (paperFourierLp n).symm ψ‖ := by
    intro ψ hψ
    rw [show plateSolution g g t - (paperFourierLp n).symm ψ =
        (paperFourierLp n).symm (paperFourierLp n (plateSolution g g t) - ψ) by
      rw [map_sub, ContinuousLinearEquiv.symm_apply_apply], norm_paperFourierLp_symm]
    refine mul_pos (by positivity) ?_
    have hsq_pos : 0 < ‖paperFourierLp n (plateSolution g g t) - ψ‖ ^ 2 := by
      rw [← integral_norm_sq_eq_norm_sq]
      have hint_tot := integrable_norm_sq_lp (paperFourierLp n (plateSolution g g t) - ψ)
      have hae_sq : ∀ᵐ ξ ∂(volume.restrict B),
          ε ^ 2 ≤ ‖(paperFourierLp n (plateSolution g g t) - ψ) ξ‖ ^ 2 := by
        filter_upwards [hψ, ae_restrict_of_ae
          (Lp.coeFn_sub (paperFourierLp n (plateSolution g g t)) ψ)] with ξ h1 h2
        rw [h2, Pi.sub_apply]; exact pow_le_pow_left₀ hε_pos.le h1 2
      have hlo := integral_mono_ae (integrableOn_const hball_lt_top.ne) hint_tot.integrableOn hae_sq
      rw [setIntegral_const, smul_eq_mul] at hlo
      exact (mul_pos hB_pos (sq_pos_of_pos hε_pos)).trans_le
        (hlo.trans (setIntegral_le_integral hint_tot (Eventually.of_forall fun _ ↦ sq_nonneg _)))
    nlinarith [norm_nonneg (paperFourierLp n (plateSolution g g t) - ψ)]
  have hae_common : ∀ᵐ ξ ∂(volume.restrict B),
      paperFourierLp n (plateSolution g g t) ξ = F_low ξ ∧
      ‖F_low ξ - F_low 0‖ < ε ∧ ‖Φ₁ ξ - Φ₁ 0‖ < ε ∧ ‖profilePhi2 g g t ξ‖ ≤ ε := by
    filter_upwards [ae_restrict_of_ae (coeFn_paperFourierLp_plateSolution g g t),
      ae_restrict_of_ae (coeFn_paperFourierLp_gaussianInitLp n),
      ae_restrict_mem measurableSet_ball] with ξ hsol hhat hξB
    have hnorm_lt : ‖ξ‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hξB
    have hF_eq : paperFourierLp n (plateSolution g g t) ξ = F_low ξ := by
      rw [hsol, hhat]
      change (solMult0 t ξ : ℂ) * ((P * Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ) +
        (solMult1 t ξ : ℂ) * ((P * Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ) = F_low ξ
      dsimp only [F_low]
      rw [solMult0_of_lt_freqDelta (hnorm_lt.trans_le hr_δ),
        solMult1_of_lt_freqDelta (hnorm_lt.trans_le hr_δ)]
      push_cast; ring
    have hF_close : ‖F_low ξ - F_low 0‖ < ε := by
      simpa [dist_eq_norm] using hr₁ (by simpa [dist_zero_right] using hnorm_lt.trans_le hr_1)
    have hΦ₁_close : ‖Φ₁ ξ - Φ₁ 0‖ < ε := by
      simpa [dist_eq_norm] using hr₂ (by simpa [dist_zero_right] using hnorm_lt.trans_le hr_2)
    have hΦ₂_small : ‖profilePhi2 g g t ξ‖ ≤ ε := by
      have hsq : ‖ξ‖ ^ 2 ≤ ε / K₂ :=
        (sq_le_sq' (by linarith [norm_nonneg ξ]) (hnorm_lt.le.trans hr_3)).trans_eq
          (Real.sq_sqrt (div_pos hε_pos hK₂_pos).le)
      exact (norm_profilePhi2_gaussian_le ht_pos hhat).trans
        ((mul_le_mul (by dsimp only [K₂]; linarith) hsq (sq_nonneg _) hK₂_pos.le).trans_eq
          (mul_div_cancel₀ ε hK₂_pos.ne'))
    exact ⟨hF_eq, hF_close, hΦ₁_close, hΦ₂_small⟩
  have hgap1 : 4 * ε ≤ ‖F_low 0 - Φ₁ 0‖ := by
    have hdiff : F_low 0 - Φ₁ 0 = ((-Real.exp (-t) * P : ℝ) : ℂ) := by
      rw [hF_zero, hΦ₁_zero]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_pos hP_pos]
    linarith [min_le_left (Real.exp (-t) * P / 4) (P / 4)]
  have hgap2 : 4 * ε ≤ ‖F_low 0‖ := by
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht_pos)
    rw [hF_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by linarith) hP_pos)]
    have hP_le : P ≤ (2 - Real.exp (-t)) * P := by nlinarith
    linarith [min_le_right (Real.exp (-t) * P / 4) (P / 4)]
  refine ⟨?_, ?_, ?_⟩
  · refine h_l2_pos _ ?_
    filter_upwards [hae_common,
      ae_restrict_of_ae (coeFn_profilePhi1Lp hn (g : _ → ℂ) (g : _ → ℂ) ht)]
      with ξ ⟨hFeq, hFc, hΦ₁c, _⟩ hco1
    rw [hFeq, hco1]
    linarith [norm_sub_ge_three (F_low 0) (Φ₁ 0) (F_low ξ) (Φ₁ ξ)]
  · refine h_l2_pos _ ?_
    filter_upwards [hae_common,
      ae_restrict_of_ae (coeFn_profilePhi2Lp g g ht_pos.le)]
      with ξ ⟨hFeq, hFc, _, hΦ₂s⟩ hco2
    rw [hFeq, hco2]
    linarith [norm_sub_ge_two (F_low 0) (F_low ξ) (profilePhi2 g g t ξ)]
  · refine h_l2_pos _ ?_
    filter_upwards [hae_common,
      ae_restrict_of_ae (Lp.coeFn_add
        (profilePhi1Lp hn (g : _ → ℂ) (g : _ → ℂ) ht) (profilePhi2Lp g g ht_pos.le)),
      ae_restrict_of_ae (coeFn_profilePhi1Lp hn (g : _ → ℂ) (g : _ → ℂ) ht),
      ae_restrict_of_ae (coeFn_profilePhi2Lp g g ht_pos.le)]
      with ξ ⟨hFeq, hFc, hΦ₁c, hΦ₂s⟩ hadd hco1 hco2
    rw [hFeq, hadd, Pi.add_apply, hco1, hco2]
    linarith [norm_sub_ge_four (F_low 0) (Φ₁ 0) (F_low ξ) (Φ₁ ξ) (profilePhi2 g g t ξ)]

private lemma memL1Weighted_one_smul_lp {n : ℕ} (c : ℂ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : MemL1Weighted 1 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :
    MemL1Weighted 1 (((c • f : Lp ℂ 2 _) : EuclideanSpace ℝ (Fin n) → ℂ)) := by
  rw [memL1Weighted_iff] at hf ⊢
  refine ⟨?_, ?_⟩
  · refine (hf.1.const_mul c).congr ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  · refine (hf.2.const_mul ‖c‖).congr ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul]
    ring

private lemma initialDataNorm_sq_smul_real {n : ℕ} (l : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    initialDataNorm l ((α : ℂ) • u₀) ((α : ℂ) • u₁) ^ 2 =
      α ^ 2 * initialDataNorm l u₀ u₁ ^ 2 := by
  have hl1 : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      l1WeightedNorm 1 ((((α : ℂ) • f : Lp ℂ 2 _) : EuclideanSpace ℝ (Fin n) → ℂ)) =
        α * l1WeightedNorm 1 (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
    intro f
    rw [l1WeightedNorm_def, l1WeightedNorm_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (α : ℂ) f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
    ring
  have hy : ∀ (δ : ℝ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      yNormSq δ ((α : ℂ) • f) = α ^ 2 * yNormSq δ f := by
    intro δ f
    rw [yNormSq_def, yNormSq_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hsm : paperFourierLp n ((α : ℂ) • f) = (α : ℂ) • paperFourierLp n f := map_smul _ _ _
    rw [hsm]
    filter_upwards [Lp.coeFn_smul (α : ℂ) (paperFourierLp n f)] with ξ hξ
    rw [hξ, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
    ring
  rw [initialDataNorm_sq, initialDataNorm_sq, hl1 u₀, hl1 u₁, hy (l + 1) u₀, hy l u₁]
  ring

private lemma profilePhi1Lp_smul {n : ℕ} (hn : 1 ≤ n) (c : ℂ)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    profilePhi1Lp hn (((c • u₀ : Lp ℂ 2 _) : EuclideanSpace ℝ (Fin n) → ℂ))
        (((c • u₁ : Lp ℂ 2 _) : EuclideanSpace ℝ (Fin n) → ℂ)) ht =
      c • profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht := by
  have hmass : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      fourierMass (((c • f : Lp ℂ 2 _) : EuclideanSpace ℝ (Fin n) → ℂ)) =
        c * fourierMass (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
    intro f
    rw [fourierMass_def, fourierMass_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  apply Lp.ext
  filter_upwards [coeFn_profilePhi1Lp hn (((c • u₀ : Lp ℂ 2 _) : _ → ℂ))
      (((c • u₁ : Lp ℂ 2 _) : _ → ℂ)) ht,
    Lp.coeFn_smul c (profilePhi1Lp hn (u₀ : _ → ℂ) (u₁ : _ → ℂ) ht),
    coeFn_profilePhi1Lp hn (u₀ : _ → ℂ) (u₁ : _ → ℂ) ht] with ξ h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, profilePhi1_def, profilePhi1_def,
    hmass u₀, hmass u₁]
  ring

private lemma profilePhi2Lp_smul {n : ℕ} (c : ℂ)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    profilePhi2Lp (c • u₀) (c • u₁) ht = c • profilePhi2Lp u₀ u₁ ht := by
  apply Lp.ext
  have h0 : (⇑(paperFourierLp n (c • u₀)) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ c * paperFourierLp n u₀ ξ := by
    rw [map_smul]; exact Lp.coeFn_smul c _
  have h1 : (⇑(paperFourierLp n (c • u₁)) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ c * paperFourierLp n u₁ ξ := by
    rw [map_smul]; exact Lp.coeFn_smul c _
  filter_upwards [coeFn_profilePhi2Lp (c • u₀) (c • u₁) ht,
    Lp.coeFn_smul c (profilePhi2Lp u₀ u₁ ht),
    coeFn_profilePhi2Lp u₀ u₁ ht, h0, h1] with ξ ha hb hc hu₀ hu₁
  rw [ha, hb, Pi.smul_apply, hc, smul_eq_mul]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [profilePhi2_of_ne_zero _ _ hξ, profilePhi2_of_ne_zero _ _ hξ, hu₀, hu₁]
    ring

private lemma no_quadratic_initialDataNorm_bound {n : ℕ} {l : ℝ} (hl : 0 ≤ l)
    (C T₀ γ : ℝ)
    (E : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →
      ∀ (t : ℝ), (n : ℝ) / 4 < t → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hE_smul : ∀ (α : ℝ) (t : ℝ) (ht : (n : ℝ) / 4 < t),
      E ((α : ℂ) • gaussianInitLp n) ((α : ℂ) • gaussianInitLp n) t ht =
        (α : ℂ) • E (gaussianInitLp n) (gaussianInitLp n) t ht)
    (hE_pos : ∀ (t : ℝ) (ht : (n : ℝ) / 4 < t),
      0 < ‖E (gaussianInitLp n) (gaussianInitLp n) t ht‖)
    (hbound : ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
      MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
      MemY (l + 1) u₀ → MemY l u₁ →
      ∀ (t : ℝ) (ht : (n : ℝ) / 4 < t), T₀ ≤ t →
        ‖E u₀ u₁ t ht‖ ≤ C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-γ)) : False := by
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := gaussianInitLp n
  set t : ℝ := max T₀ ((n : ℝ) / 4) + 1
  have ht_T₀ : T₀ ≤ t := by dsimp only [t]; linarith [le_max_left T₀ ((n : ℝ) / 4)]
  have ht_n4 : (n : ℝ) / 4 < t := by dsimp only [t]; linarith [le_max_right T₀ ((n : ℝ) / 4)]
  set d : ℝ := ‖E g g t ht_n4‖
  have hd_pos : 0 < d := hE_pos t ht_n4
  set K : ℝ := max C 0 * initialDataNorm l g g ^ 2 * t ^ (-γ) + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  set α : ℝ := d / (2 * K)
  have hα_pos : 0 < α := div_pos hd_pos (mul_pos two_pos hK_pos)
  have hineq := hbound ((α : ℂ) • g) ((α : ℂ) • g)
    (memL1Weighted_one_smul_lp (α : ℂ) (memL1Weighted_one_gaussianInitLp n))
    (memL1Weighted_one_smul_lp (α : ℂ) (memL1Weighted_one_gaussianInitLp n))
    (memY_smul (α : ℂ) (memY_gaussianInit n (by linarith)))
    (memY_smul (α : ℂ) (memY_gaussianInit n hl))
    t ht_n4 ht_T₀
  rw [hE_smul α t ht_n4, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
    initialDataNorm_sq_smul_real l hα_pos.le] at hineq
  have hrhs : C * (α ^ 2 * initialDataNorm l g g ^ 2) * t ^ (-γ) ≤ α ^ 2 * K := by
    have h1 : C * ((α ^ 2 * initialDataNorm l g g ^ 2) * t ^ (-γ)) ≤
        max C 0 * ((α ^ 2 * initialDataNorm l g g ^ 2) * t ^ (-γ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    dsimp only [K]
    nlinarith [sq_nonneg α]
  have hαK : α * K = d / 2 := by dsimp only [α]; field_simp [hK_pos.ne']
  have hle : α * d ≤ α * (d / 2) :=
    hineq.trans (hrhs.trans_eq (by rw [sq, mul_assoc, hαK]))
  linarith [le_of_mul_le_mul_left hle hα_pos]

/-- Master disproof of quadratic `initialDataNorm l u₀ u₁ ^ 2` bounds for the low-frequency
asymptotic profile `φ₁`: for every `n ≥ 1`, `l ≥ 0`, and decay exponent `γ : ℝ`, no constants
`C, T₀ : ℝ` can bound `‖u(t, ·) - 𝓕⁻¹(φ₁(t, ·))‖_{L²}` by `C * I_{0,l}^2 * t^{-γ}` for all
initial pairs in `(L^{1,1}(ℝⁿ) ∩ Y^{l+1}) × (L^{1,1}(ℝⁿ) ∩ Y^l)` and large `t`. -/
theorem counterexample_profilePhi1_sq_initialDataNorm {n : ℕ} (hn : 1 ≤ n)
    {l : ℝ} (hl : 0 ≤ l) (γ : ℝ) :
    ¬ ∃ C : ℝ, ∃ T₀ : ℝ,
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY (l + 1) u₀ → MemY l u₁ →
        ∀ (t : ℝ) (ht : (n : ℝ) / 4 < t), T₀ ≤ t →
          ‖plateSolution u₀ u₁ t -
              (paperFourierLp n).symm
                (profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
                  (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht)‖ ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-γ) := by
  rintro ⟨C, T₀, hbound⟩
  exact no_quadratic_initialDataNorm_bound hl C T₀ γ
    (fun u₀ u₁ t ht ↦ plateSolution u₀ u₁ t -
      (paperFourierLp n).symm (profilePhi1Lp hn (u₀ : _ → ℂ) (u₁ : _ → ℂ) ht))
    (fun α t ht ↦ by rw [plateSolution_smul, profilePhi1Lp_smul, map_smul, smul_sub])
    (fun t ht ↦ (gaussian_profile_diffs_pos hn ht).1)
    hbound

/-- Master disproof of quadratic `initialDataNorm l u₀ u₁ ^ 2` bounds for the high-frequency
asymptotic profile `φ₂`: for every `n ≥ 1`, `l ≥ 0`, and decay exponent `γ : ℝ`, no constants
`C, T₀ : ℝ` can bound `‖u(t, ·) - 𝓕⁻¹(φ₂(t, ·))‖_{L²}` by `C * I_{0,l}^2 * t^{-γ}` for all
initial pairs in `(L^{1,1}(ℝⁿ) ∩ Y^{l+1}) × (L^{1,1}(ℝⁿ) ∩ Y^l)` and large `t`. -/
theorem counterexample_profilePhi2_sq_initialDataNorm {n : ℕ} (hn : 1 ≤ n)
    {l : ℝ} (hl : 0 ≤ l) (γ : ℝ) :
    ¬ ∃ C : ℝ, ∃ T₀ : ℝ,
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY (l + 1) u₀ → MemY l u₁ →
        ∀ (t : ℝ) (ht : 0 ≤ t), T₀ ≤ t →
          ‖plateSolution u₀ u₁ t -
              (paperFourierLp n).symm (profilePhi2Lp u₀ u₁ ht)‖ ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-γ) := by
  rintro ⟨C, T₀, hbound⟩
  exact no_quadratic_initialDataNorm_bound hl C T₀ γ
    (fun u₀ u₁ t ht ↦ plateSolution u₀ u₁ t -
      (paperFourierLp n).symm (profilePhi2Lp u₀ u₁ (lt_of_le_of_lt (by positivity) ht).le))
    (fun α t _ ↦ by rw [plateSolution_smul, profilePhi2Lp_smul, map_smul, smul_sub])
    (fun t ht ↦ (gaussian_profile_diffs_pos hn ht).2.1)
    (fun u₀ u₁ hu₀ hu₁ hy₀ hy₁ t ht htT ↦
      hbound u₀ u₁ hu₀ hu₁ hy₀ hy₁ t (lt_of_le_of_lt (by positivity) ht).le htT)

/-- Master disproof of quadratic `initialDataNorm l u₀ u₁ ^ 2` bounds for the combined critical
asymptotic profile `φ = φ₁ + φ₂`: for every `n ≥ 1`, `l ≥ 0`, and decay exponent `γ : ℝ`, no
constants `C, T₀ : ℝ` can bound `‖u(t, ·) - 𝓕⁻¹((φ₁ + φ₂)(t, ·))‖_{L²}` by
`C * I_{0,l}^2 * t^{-γ}` for all initial pairs in
`(L^{1,1}(ℝⁿ) ∩ Y^{l+1}) × (L^{1,1}(ℝⁿ) ∩ Y^l)` and large `t`. -/
theorem counterexample_profilePhi_sq_initialDataNorm {n : ℕ} (hn : 1 ≤ n)
    {l : ℝ} (hl : 0 ≤ l) (γ : ℝ) :
    ¬ ∃ C : ℝ, ∃ T₀ : ℝ,
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY (l + 1) u₀ → MemY l u₁ →
        ∀ (t : ℝ) (ht : (n : ℝ) / 4 < t), T₀ ≤ t →
          ‖plateSolution u₀ u₁ t -
              (paperFourierLp n).symm
                (profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
                    (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht +
                  profilePhi2Lp u₀ u₁ (lt_of_le_of_lt (by positivity) ht).le)‖ ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-γ) := by
  rintro ⟨C, T₀, hbound⟩
  exact no_quadratic_initialDataNorm_bound hl C T₀ γ
    (fun u₀ u₁ t ht ↦ plateSolution u₀ u₁ t -
      (paperFourierLp n).symm
        (profilePhi1Lp hn (u₀ : _ → ℂ) (u₁ : _ → ℂ) ht +
          profilePhi2Lp u₀ u₁ (lt_of_le_of_lt (by positivity) ht).le))
    (fun α t ht ↦ by
      rw [plateSolution_smul, profilePhi1Lp_smul, profilePhi2Lp_smul, ← smul_add, map_smul,
        smul_sub])
    (fun t ht ↦ (gaussian_profile_diffs_pos hn ht).2.2)
    hbound

/-- Disproof of the un-repaired `C * I_{0,l}^2 * t^{-(n+2)/4}` bound in the first diffusive
asymptotic-profile branch for every `n ≥ 1` and `l ≥ 1`. -/
theorem counterexample_theorem_1_1_branch1_unrepaired {n : ℕ} (hn : 1 ≤ n)
    {l : ℝ} (hl : 1 ≤ l) :
    ¬ ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : (n : ℝ) / 4 < T₀),
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY (l + 1) u₀ → MemY l u₁ →
        ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              (paperFourierLp n).symm
                (profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
                  (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (lt_of_lt_of_le hT₀ ht))‖ ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-((n : ℝ) + 2) / 4) := by
  rintro ⟨C, _, T₀, hT₀, hbound⟩
  exact counterexample_profilePhi1_sq_initialDataNorm hn (zero_le_one.trans hl)
    (((n : ℝ) + 2) / 4) ⟨C, T₀, fun u₀ u₁ hu₀ hu₁ hy₀ hy₁ t _ ht ↦
      (hbound u₀ u₁ hu₀ hu₁ hy₀ hy₁ t ht).trans_eq (by rw [neg_div])⟩

/-- Disproof of the un-repaired `C * I_{0,l}^2 * t^{-(l+1)/2}` bound in the second diffusive
asymptotic-profile branch for every `n ≥ 1` and `l ≥ 1`. -/
theorem counterexample_theorem_1_1_branch2_unrepaired {n : ℕ} (hn : 1 ≤ n)
    {l : ℝ} (hl : 1 ≤ l) :
    ¬ ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : (n : ℝ) / 4 < T₀),
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY (l + 1) u₀ → MemY l u₁ →
        ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              (paperFourierLp n).symm
                (profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
                  (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (lt_of_lt_of_le hT₀ ht))‖ ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 1) / 2) := by
  rintro ⟨C, _, T₀, hT₀, hbound⟩
  exact counterexample_profilePhi1_sq_initialDataNorm hn (zero_le_one.trans hl)
    ((l + 1) / 2) ⟨C, T₀, fun u₀ u₁ hu₀ hu₁ hy₀ hy₁ t _ ht ↦
      (hbound u₀ u₁ hu₀ hu₁ hy₀ hy₁ t ht).trans_eq (by rw [neg_div])⟩

/-- Disproof of the un-repaired `C * I_{0,l}^2 * t^{-n/4}` bound in the first wave-like
asymptotic-profile branch for every `n ≥ 5` and `l ≥ 1`. -/
theorem counterexample_theorem_1_2_branch1_unrepaired {n : ℕ} (hn : 5 ≤ n)
    {l : ℝ} (hl : 1 ≤ l) :
    ¬ ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : 0 < T₀),
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY (l + 1) u₀ → MemY l u₁ →
        ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              (paperFourierLp n).symm (profilePhi2Lp u₀ u₁ (hT₀.trans_le ht).le)‖ ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(n : ℝ) / 4) := by
  rintro ⟨C, _, T₀, hT₀, hbound⟩
  exact counterexample_profilePhi2_sq_initialDataNorm (by omega) (zero_le_one.trans hl)
    ((n : ℝ) / 4) ⟨C, T₀, fun u₀ u₁ hu₀ hu₁ hy₀ hy₁ t _ ht ↦
      (hbound u₀ u₁ hu₀ hu₁ hy₀ hy₁ t ht).trans_eq (by rw [neg_div])⟩

/-- Disproof of the un-repaired `C * I_{0,l}^2 * t^{-(l+3)/2}` bound in the second wave-like
asymptotic-profile branch for every `n > 8` and `l ≥ 1`. -/
theorem counterexample_theorem_1_2_branch2_unrepaired {n : ℕ} (hn : 8 < n)
    {l : ℝ} (hl : 1 ≤ l) :
    ¬ ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : 0 < T₀),
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY (l + 1) u₀ → MemY l u₁ →
        ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              (paperFourierLp n).symm (profilePhi2Lp u₀ u₁ (hT₀.trans_le ht).le)‖ ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 3) / 2) := by
  rintro ⟨C, _, T₀, hT₀, hbound⟩
  exact counterexample_profilePhi2_sq_initialDataNorm (by omega) (zero_le_one.trans hl)
    ((l + 3) / 2) ⟨C, T₀, fun u₀ u₁ hu₀ hu₁ hy₀ hy₁ t _ ht ↦
      (hbound u₀ u₁ hu₀ hu₁ hy₀ hy₁ t ht).trans_eq (by rw [neg_div])⟩

/-- Disproof of the un-repaired `C * I_{0,l}^2 * t^{-(n+2)/4}` bound in the critical regularity
case `n ≥ 4` and `l = n / 2 - 1`. -/
theorem counterexample_theorem_1_3_unrepaired {n : ℕ} (hn : 4 ≤ n)
    {l : ℝ} (hl : l = (n : ℝ) / 2 - 1) :
    ¬ ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : (n : ℝ) / 4 < T₀),
      ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY (l + 1) u₀ → MemY l u₁ →
        ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              (paperFourierLp n).symm
                (profilePhi1Lp (by omega : 1 ≤ n) (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
                    (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (lt_of_lt_of_le hT₀ ht) +
                  profilePhi2Lp u₀ u₁
                    (lt_of_le_of_lt (by positivity) (lt_of_lt_of_le hT₀ ht)).le)‖ ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-((n : ℝ) + 2) / 4) := by
  rintro ⟨C, _, T₀, hT₀, hbound⟩
  have hl_nn : 0 ≤ l := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact counterexample_profilePhi_sq_initialDataNorm (by omega) hl_nn
    (((n : ℝ) + 2) / 4) ⟨C, T₀, fun u₀ u₁ hu₀ hu₁ hy₀ hy₁ t _ ht ↦
      (hbound u₀ u₁ hu₀ hu₁ hy₀ hy₁ t ht).trans_eq (by rw [neg_div])⟩

/-! ### 4. Counterexamples to `\eqref{varphi_2baixafrequencia}` and `\eqref{estimatevarphi_2low}`
(`main.tex:1409-1414, 1570-1572`) -/

private lemma varphi2_shell_lower {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1 / 10) :
    ∃ (u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (V : ℝ),
      0 < V ∧ ‖u₀‖ ^ 2 = ((2 * Real.pi) ^ n)⁻¹ * V ∧
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ 1}, ‖paperFourierLp n u₀ ξ‖ ^ 2) = 0 ∧
      (1 / 2 : ℝ) * V ≤
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
          ‖profilePhi2 u₀ 0 t ξ‖ ^ 2 := by
  let r₂ : ℝ := Real.sqrt (Real.exp 1 - 1)
  let r₁ : ℝ := (1 + r₂) / 2
  have hr2 : 1 < r₂ := Real.lt_sqrt_of_sq_lt (by linarith [Real.exp_one_gt_d9])
  have hr1 : 1 < r₁ := by dsimp only [r₁]; linarith
  have hr12 : r₁ < r₂ := by dsimp only [r₁]; linarith
  let S : Set (EuclideanSpace ℝ (Fin n)) := freqShell n r₁ r₂
  have hS_meas : MeasurableSet S := measurableSet_freqShell n r₁ r₂
  have hS_lt_top : volume S < ⊤ := volume_freqShell_lt_top n r₁ r₂
  obtain ⟨u₀, V, hV_pos, hV_eq, _, hnorm_u₀, hae_hat⟩ := shell_u0_data hn (by linarith) hr12
  refine ⟨u₀, V, hV_pos, hnorm_u₀, ?_, ?_⟩
  · have hzero : (fun ξ ↦ ‖paperFourierLp n u₀ ξ‖ ^ 2) =ᵐ[volume.restrict {ξ | ‖ξ‖ ≤ 1}]
        fun _ ↦ 0 := by
      filter_upwards [ae_restrict_of_ae hae_hat,
        ae_restrict_mem (measurableSet_le continuous_norm.measurable measurable_const)]
        with ξ hξ (hB1 : ‖ξ‖ ≤ 1)
      have hnotS : ξ ∉ freqShell n r₁ r₂ := fun hS ↦ by linarith [hS.1]
      rw [hξ, Set.indicator_of_notMem hnotS]
      simp
    rw [integral_congr_ae hzero, integral_zero]
  · have hint_phi : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖profilePhi2 u₀ 0 t ξ‖ ^ 2) {ξ | ‖ξ‖ ≤ r₂} :=
      (memLp_profilePhi2 u₀ 0 ht₀).norm.integrable_sq.integrableOn
    have hzero_u₁ :
        (⇑(paperFourierLp n (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
          EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 := by
      rw [map_zero]
      exact Lp.coeFn_zero ℂ 2 volume
    have hae_phi : ∀ᵐ ξ ∂(volume.restrict S), (1 / 2 : ℝ) ≤ ‖profilePhi2 u₀ 0 t ξ‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae hzero_u₁,
        ae_restrict_of_ae hae_hat, ae_restrict_mem hS_meas] with ξ h0 hu₀ hξS
      have hξ_ne : ξ ≠ 0 := norm_pos_iff.1 (by have := hξS.1; linarith)
      have hlog_lo : 1 / 2 ≤ logWeight ξ := by
        rw [logWeight_def]
        exact le_trans (by linarith [Real.log_two_gt_d9])
          (Real.log_le_log zero_lt_two (by have := hξS.1; nlinarith))
      have hlog_hi : logWeight ξ ≤ 1 := logWeight_le_one_of_le_sqrt_exp_sub_one hξS.2
      have hexp_lo : 4 / 5 ≤ Real.exp (-t / logWeight ξ) := by
        have hdiv : t / logWeight ξ ≤ 2 * t := by rw [div_le_iff₀ (by linarith)]; nlinarith
        have hexp1 : 1 - 2 * t ≤ Real.exp (-2 * t) := by
          linarith [Real.add_one_le_exp (-2 * t)]
        have hneg : -2 * t ≤ -t / logWeight ξ := by
          linarith [show -t / logWeight ξ = -(t / logWeight ξ) by ring]
        exact (by linarith : (4 / 5 : ℝ) ≤ 1 - 2 * t).trans
          (hexp1.trans (Real.exp_le_exp.2 hneg))
      have hcos_lo : 9 / 10 ≤ Real.cos (Real.sqrt (logWeight ξ) * t) ^ 2 := by
        have hsq : (Real.sqrt (logWeight ξ) * t) ^ 2 ≤ t ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg t]
        have hc : 199 / 200 ≤ Real.cos (Real.sqrt (logWeight ξ) * t) := by
          nlinarith [Real.one_sub_sq_div_two_le_cos (x := Real.sqrt (logWeight ξ) * t), sq_nonneg t]
        nlinarith
      have hhat1 : paperFourierLp n u₀ ξ = 1 := by
        rw [hu₀, Set.indicator_of_mem hξS]
      rw [profilePhi2_of_ne_zero _ _ hξ_ne, h0, Pi.zero_apply, hhat1,
        mul_zero, zero_add, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        sq (Real.exp _), ← Real.exp_add,
        show -t / (2 * logWeight ξ) + -t / (2 * logWeight ξ) = -t / logWeight ξ by ring]
      nlinarith
    have hS_le := integral_mono_ae (integrableOn_const hS_lt_top.ne)
      (hint_phi.mono_set fun _ h ↦ h.2) hae_phi
    rw [setIntegral_const, hV_eq, smul_eq_mul, mul_comm] at hS_le
    exact hS_le.trans (setIntegral_mono_set hint_phi (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ h ↦ h.2))

private lemma inv_two_pi_pow_lt_one_sixth {n : ℕ} (hn : 1 ≤ n) :
    ((2 * Real.pi) ^ n)⁻¹ < (1 / 6 : ℝ) := by
  have h6 : (6 : ℝ) < (2 * Real.pi) ^ n :=
    (by linarith [Real.pi_gt_three] : (6 : ℝ) < 2 * Real.pi).trans_le
      (le_self_pow₀ (by linarith [Real.pi_gt_three]) (by omega))
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
  linarith

/-- Disproof of the domain-shrink step `|\xi| \le 1` in `\eqref{varphi_2baixafrequencia}`
(`main.tex:1411-1412`) for every `n ≥ 1`. -/
theorem counterexample_varphi2_lowFreq_domain_shrink {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 ≤ t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
        ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      2 * t ^ 2 * Real.exp (-t) *
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
            ‖paperFourierLp n u₁ ξ‖ ^ 2) +
        2 * Real.exp (-t) *
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ 1},
            ‖paperFourierLp n u₀ ξ‖ ^ 2) := by
  intro hbound
  obtain ⟨u₀, V, hV_pos, _, hzero, hlo⟩ := varphi2_shell_lower hn le_rfl (by norm_num)
  have hhi := hbound u₀ 0 0 le_rfl
  rw [hzero] at hhi
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    add_zero] at hhi
  linarith

/-- Disproof of the literal spatial-norm bound `\eqref{varphi_2baixafrequencia}` (`t ≥ 0`,
`main.tex:1409-1414`) for every `n ≥ 1` (omits the Plancherel factor `(2π)^n`). -/
theorem counterexample_varphi2_lowFreq_unrepaired_ge_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 ≤ t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
        ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      2 * t ^ 2 * Real.exp (-t) * ‖u₁‖ ^ 2 + 2 * Real.exp (-t) * ‖u₀‖ ^ 2 := by
  intro hbound
  obtain ⟨u₀, V, hV_pos, hnorm_u₀, _, hlo⟩ := varphi2_shell_lower hn le_rfl (by norm_num)
  have hhi := hbound u₀ 0 0 le_rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, norm_zero,
    neg_zero, Real.exp_zero, mul_one, zero_add] at hhi
  rw [hnorm_u₀] at hhi
  nlinarith [inv_two_pi_pow_lt_one_sixth hn]

/-- Disproof of the literal spatial-norm bound `\eqref{estimatevarphi_2low}` (`t > 0`,
`main.tex:1570-1572`) for every `n ≥ 1` (omits the Plancherel factor `(2π)^n`). -/
theorem counterexample_varphi2_lowFreq_unrepaired_pos {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 < t →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
        ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      2 * t ^ 2 * Real.exp (-t) * ‖u₁‖ ^ 2 + 2 * Real.exp (-t) * ‖u₀‖ ^ 2 := by
  intro hbound
  obtain ⟨u₀, V, hV_pos, hnorm_u₀, _, hlo⟩ := varphi2_shell_lower hn (by norm_num) le_rfl
  have hhi := hbound u₀ 0 (1 / 10) (by norm_num)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hhi
  have hexp : Real.exp (-(1 / 10 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [hnorm_u₀] at hhi
  have hle : 2 * Real.exp (-(1 / 10 : ℝ)) * (((2 * Real.pi) ^ n)⁻¹ * V) ≤
      2 * 1 * (((2 * Real.pi) ^ n)⁻¹ * V) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)
  nlinarith [inv_two_pi_pow_lt_one_sixth hn]

end Papers.arxiv_2104_08468
