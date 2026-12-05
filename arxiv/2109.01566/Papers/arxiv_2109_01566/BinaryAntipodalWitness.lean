module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Barletta, Alex Dytso, "Scalar Gaussian
   Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
   Distribution", arXiv:2109.01566 (v1), https://arxiv.org/abs/2109.01566. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01566.KKTConditions

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Binary Antipodal Input Distribution and Capacity-Achieving Non-Vacuity Witness

This module formalizes the symmetric two-point binary antipodal input distribution
$P_A = \frac{1}{2}\delta_{-A} + \frac{1}{2}\delta_A$, closed-form expressions for its output
density and conditional relative entropy, convexity of its KKT potential $\Xi_{P_A}$ in the
small-amplitude regime $0 < A \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$, and the proof
that $P_A$ achieves `secrecyCapacity σ₁ σ₂ A` in that regime, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_01566.binaryAntipodalMeasure`: symmetric binary antipodal probability
  measure $\frac{1}{2}\delta_{-A} + \frac{1}{2}\delta_A$.
- `Papers.arxiv_2109_01566.support_binaryAntipodalMeasure`,
  `Papers.arxiv_2109_01566.support_ncard_binaryAntipodalMeasure`,
  `Papers.arxiv_2109_01566.isAmplitudeConstrained_binaryAntipodalMeasure`,
  `Papers.arxiv_2109_01566.integral_binaryAntipodalMeasure`: support, cardinality, amplitude
  constraint, and integration rule for `binaryAntipodalMeasure A`.
- `Papers.arxiv_2109_01566.wiretapOutputPDF_binaryAntipodalMeasure_of_pos`,
  `Papers.arxiv_2109_01566.condOutputKL_binaryAntipodalMeasure_of_pos`,
  `Papers.arxiv_2109_01566.kktFunctionXi_binaryAntipodalMeasure_neg`: closed-form formulas and
  even symmetry of the KKT potential.
- `Papers.arxiv_2109_01566.convexOn_kktFunctionXi_binaryAntipodalMeasure`,
  `Papers.arxiv_2109_01566.kktFunctionXi_binaryAntipodalMeasure_le`,
  `Papers.arxiv_2109_01566.isSecrecyCapacityAchieving_binaryAntipodalMeasure`: convexity of
  $\Xi_{P_A}$ and optimality of `binaryAntipodalMeasure A` for
  $0 < A \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$.

## Source correspondence

- Supports non-vacuity and explicit counterexamples for Section II
  (`arxiv.tex`, Lemma 1 `\label{lem:KKT}` and Theorem 1
  `\label{thm:Main_Results}`), Section III-B (Lemma 4 `\label{lem:moduls_upper_bound}`), and
  Section IV (eq. `\label{eq:Step_2}`).

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2109_01566

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Real Topology

section BinaryAntipodalWitness

/-- Symmetric binary antipodal input distribution
$P_A = \frac{1}{2}\delta_{-A} + \frac{1}{2}\delta_A$ supported on $\{-A, A\}$. -/
@[expose] noncomputable def binaryAntipodalMeasure (A : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-A) + (1 / 2 : ℝ≥0∞) • Measure.dirac A

/-- Definitional unfolding of `binaryAntipodalMeasure`. -/
lemma binaryAntipodalMeasure_def (A : ℝ) : binaryAntipodalMeasure A =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-A) + (1 / 2 : ℝ≥0∞) • Measure.dirac A := rfl

private lemma one_half_ennreal_eq_ofReal : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- The binary antipodal distribution is a probability measure for every $A \in \mathbb{R}$. -/
instance isProbabilityMeasure_binaryAntipodalMeasure (A : ℝ) :
    IsProbabilityMeasure (binaryAntipodalMeasure A) := by
  refine ⟨?_⟩; rw [binaryAntipodalMeasure_def, one_half_ennreal_eq_ofReal]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- The topological support of `binaryAntipodalMeasure A` is $\{-A, A\}$. -/
@[simp, grind =]
theorem support_binaryAntipodalMeasure (A : ℝ) : (binaryAntipodalMeasure A).support = {-A, A} := by
  have hne : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  rw [binaryAntipodalMeasure_def, Measure.support_add, support_smul_of_ne_zero hne,
    support_smul_of_ne_zero hne, support_dirac, support_dirac, Set.singleton_union]

/-- For $A > 0$, the topological support of `binaryAntipodalMeasure A` has cardinality $2$. -/
theorem support_ncard_binaryAntipodalMeasure {A : ℝ} (hA : 0 < A) :
    (binaryAntipodalMeasure A).support.ncard = 2 := by
  rw [support_binaryAntipodalMeasure, Set.ncard_pair (by linarith)]

/-- For $A > 0$, `binaryAntipodalMeasure A` satisfies `IsAmplitudeConstrained` with bound $A$. -/
theorem isAmplitudeConstrained_binaryAntipodalMeasure {A : ℝ} (hA : 0 < A) :
    IsAmplitudeConstrained (binaryAntipodalMeasure A) A := by
  refine ⟨inferInstance, ?_⟩
  rw [support_binaryAntipodalMeasure, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩

/-- Integration against the symmetric two-point measure `binaryAntipodalMeasure A`. -/
theorem integral_binaryAntipodalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : ℝ) (f : ℝ → E) :
    ∫ x : ℝ, f x ∂(binaryAntipodalMeasure A) = (1 / 2 : ℝ) • f (-A) + (1 / 2 : ℝ) • f A := by
  have hint₁ : Integrable f (Measure.dirac (-A)) := integrable_dirac (by simp)
  have hint₂ : Integrable f (Measure.dirac A) := integrable_dirac (by simp)
  rw [binaryAntipodalMeasure_def, one_half_ennreal_eq_ofReal,
    integral_add_measure (hint₁.smul_measure ENNReal.ofReal_ne_top)
      (hint₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_dirac, integral_dirac]

/-- Closed-form wiretap output density of `binaryAntipodalMeasure A` for $\sigma > 0$. -/
theorem wiretapOutputPDF_binaryAntipodalMeasure_of_pos (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    wiretapOutputPDF (binaryAntipodalMeasure A) σ y =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y ^ 2 + A ^ 2) / (2 * σ ^ 2)) *
        Real.cosh (A * y / σ ^ 2) := by
  rw [binaryAntipodalMeasure_def, one_half_ennreal_eq_ofReal,
    wiretapOutputPDF_smul_add_smul (Measure.dirac (-A)) (Measure.dirac A)
      (by norm_num) (by norm_num) hσ y, wiretapOutputPDF_dirac, wiretapOutputPDF_dirac,
    gaussianPDF_of_pos hσ (y - -A), gaussianPDF_of_pos hσ (y - A), Real.cosh_eq]
  have h1 : -(y - -A) ^ 2 / (2 * σ ^ 2) =
      -(y ^ 2 + A ^ 2) / (2 * σ ^ 2) + -(A * y / σ ^ 2) := by
    field_simp [hσ.ne']; ring
  have h2 : -(y - A) ^ 2 / (2 * σ ^ 2) =
      -(y ^ 2 + A ^ 2) / (2 * σ ^ 2) + A * y / σ ^ 2 := by
    field_simp [hσ.ne']; ring
  rw [h1, h2, Real.exp_add, Real.exp_add]; ring

private lemma log_cosh_bounds (u : ℝ) :
    0 ≤ Real.log (Real.cosh u) ∧ Real.log (Real.cosh u) ≤ |u| := by
  have h1 : 1 ≤ Real.cosh u := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u, sq_nonneg (Real.sinh u)]
  have h2 : Real.cosh u ≤ Real.exp |u| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self u), Real.exp_le_exp.mpr (neg_le_abs u)]
  exact ⟨Real.log_nonneg h1, (Real.log_le_log (Real.cosh_pos u) h2).trans_eq (Real.log_exp |u|)⟩

private lemma integrable_gaussianPDF_mul_log_cosh {σ : ℝ} (hσ : 0 < σ) (A x : ℝ) :
    Integrable (fun z ↦ gaussianPDF σ z * Real.log (Real.cosh (A * (x + z) / σ ^ 2))) volume := by
  set C := |A| / σ ^ 2 * (1 + |x|); have hcont : Continuous (fun z ↦
      gaussianPDF σ z * Real.log (Real.cosh (A * (x + z) / σ ^ 2))) := by
    have hc1 : Continuous (fun z ↦ gaussianPDF σ z) := by
      simp only [gaussianPDF_apply, gaussianPDFReal_def]; fun_prop
    have hc2 : Continuous (fun z ↦ Real.cosh (A * (x + z) / σ ^ 2)) := by fun_prop
    exact hc1.mul (hc2.log fun z ↦ (Real.cosh_pos _).ne')
  refine ((integrable_one_add_sq_mul_gaussianPDF_sub hσ 0).const_mul C).mono'
    hcont.measurable.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hb := log_cosh_bounds (A * (x + z) / σ ^ 2)
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDF_nonneg _ _) hb.1), sub_zero]
  have habs : |A * (x + z) / σ ^ 2| ≤ C * (1 + z ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hσ)]
    have hz : |x + z| ≤ (1 + |x|) * (1 + z ^ 2) :=
      (abs_add_le x z).trans (by nlinarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg x])
    calc |A| * |x + z| / σ ^ 2 ≤ |A| * ((1 + |x|) * (1 + z ^ 2)) / σ ^ 2 := by gcongr
      _ = C * (1 + z ^ 2) := by dsimp [C]; ring
  exact (mul_le_mul_of_nonneg_left (hb.2.trans habs) (gaussianPDF_nonneg _ _)).trans_eq (by ring)

/-- Closed-form integral representation of `condOutputKL (binaryAntipodalMeasure A) σ x` for
$\sigma > 0$. -/
theorem condOutputKL_binaryAntipodalMeasure_of_pos (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    condOutputKL (binaryAntipodalMeasure A) σ x = (x ^ 2 + A ^ 2) / (2 * σ ^ 2) -
        ∫ z, gaussianPDF σ z * Real.log (Real.cosh (A * (x + z) / σ ^ 2)) := by
  have h2π : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have h_shift := (integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦
      gaussianPDF σ (y - x) * Real.log (gaussianPDF σ (y - x) /
        wiretapOutputPDF (binaryAntipodalMeasure A) σ y)) x).symm
  rw [condOutputKL_def, h_shift]
  have h_pt : (fun z : ℝ ↦ gaussianPDF σ (z + x - x) *
        Real.log (gaussianPDF σ (z + x - x) /
          wiretapOutputPDF (binaryAntipodalMeasure A) σ (z + x))) =
      fun z ↦ ((x ^ 2 + A ^ 2) / (2 * σ ^ 2) * gaussianPDF σ z +
        (x / σ ^ 2) * (z * gaussianPDF σ z)) -
        gaussianPDF σ z * Real.log (Real.cosh (A * (x + z) / σ ^ 2)) := by
    ext z; rw [add_sub_cancel_right, add_comm z x,
      wiretapOutputPDF_binaryAntipodalMeasure_of_pos A hσ (x + z), gaussianPDF_of_pos hσ z,
      show ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-z ^ 2 / (2 * σ ^ 2))) /
          ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
            Real.exp (-((x + z) ^ 2 + A ^ 2) / (2 * σ ^ 2)) *
            Real.cosh (A * (x + z) / σ ^ 2)) =
        (Real.exp (-z ^ 2 / (2 * σ ^ 2)) / Real.exp (-((x + z) ^ 2 + A ^ 2) / (2 * σ ^ 2))) /
          Real.cosh (A * (x + z) / σ ^ 2) by
        field_simp [(Real.sqrt_pos.mpr h2π).ne'],
      ← Real.exp_sub, Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp,
      ← gaussianPDF_of_pos hσ z]; field_simp [hσ.ne']; ring
  have h_int1 : Integrable (fun z ↦ (x ^ 2 + A ^ 2) / (2 * σ ^ 2) * gaussianPDF σ z) volume := by
    simpa [sub_zero] using (integrable_gaussianPDF_sub hσ 0).const_mul _
  have h_int_z : Integrable (fun z ↦ z * gaussianPDF σ z) volume := by
    refine (integrable_one_add_sq_mul_gaussianPDF_sub hσ 0).mono'
      (by simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _), sub_zero]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|z| - 1), sq_abs z])
      (gaussianPDF_nonneg _ _)
  have h_zero_z : ∫ z, z * gaussianPDF σ z = 0 := by
    have hneg := integral_neg_eq_self (fun z : ℝ ↦ z * gaussianPDF σ z) volume
    have hodd : (fun z : ℝ ↦ -z * gaussianPDF σ (-z)) = fun z ↦ -(z * gaussianPDF σ z) := by
      ext z; rw [gaussianPDF_neg]; ring
    rw [hodd, integral_neg] at hneg; linarith
  have h_int2 : Integrable (fun z ↦ (x / σ ^ 2) * (z * gaussianPDF σ z)) volume :=
    h_int_z.const_mul _
  have h_int3 := integrable_gaussianPDF_mul_log_cosh hσ A x
  rw [h_pt, integral_sub (f := fun z ↦ (x ^ 2 + A ^ 2) / (2 * σ ^ 2) * gaussianPDF σ z +
      (x / σ ^ 2) * (z * gaussianPDF σ z)) (h_int1.add h_int2) h_int3,
    integral_add h_int1 h_int2, integral_const_mul, integral_const_mul,
    integral_gaussianPDF_eq_one hσ, h_zero_z]; ring

/-- Even symmetry $\Xi_{P_A}(-x) = \Xi_{P_A}(x)$ of the KKT potential under
`binaryAntipodalMeasure A` for $\sigma_1, \sigma_2 > 0$. -/
theorem kktFunctionXi_binaryAntipodalMeasure_neg (A : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (x : ℝ) : kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ (-x) =
      kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ x := by
  have h_even : ∀ {σ : ℝ} (hσ : 0 < σ), condOutputKL (binaryAntipodalMeasure A) σ (-x) =
        condOutputKL (binaryAntipodalMeasure A) σ x := fun {σ} hσ ↦ by
    rw [condOutputKL_binaryAntipodalMeasure_of_pos A hσ (-x),
      condOutputKL_binaryAntipodalMeasure_of_pos A hσ x, neg_sq]; congr 1
    rw [← integral_neg_eq_self
      (fun z ↦ gaussianPDF σ z * Real.log (Real.cosh (A * (-x + z) / σ ^ 2))) volume]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [gaussianPDF_neg, show A * (-x + -z) / σ ^ 2 = -(A * (x + z) / σ ^ 2) by ring,
      Real.cosh_neg]
  rw [kktFunctionXi_def, kktFunctionXi_def, h_even hσ₁, h_even hσ₂]

private lemma hasDerivAt_cosh_affine (c z x : ℝ) :
    HasDerivAt (fun u ↦ Real.cosh (c * (u + z))) (Real.sinh (c * (x + z)) * c) x := by
  have h_aff : HasDerivAt (fun u ↦ c * (u + z)) c x := by
    simpa using ((hasDerivAt_id x).add_const z).const_mul c
  simp only [Real.cosh_eq, Real.sinh_eq]
  exact (((h_aff.exp).add (h_aff.neg.exp)).div_const 2).congr_deriv
    (by dsimp only [Pi.neg_apply]; ring)

private lemma hasDerivAt_sinh_affine (c z x : ℝ) :
    HasDerivAt (fun u ↦ Real.sinh (c * (u + z))) (Real.cosh (c * (x + z)) * c) x := by
  have h_aff : HasDerivAt (fun u ↦ c * (u + z)) c x := by
    simpa using ((hasDerivAt_id x).add_const z).const_mul c
  simp only [Real.sinh_eq, Real.cosh_eq]
  exact (((h_aff.exp).sub (h_aff.neg.exp)).div_const 2).congr_deriv
    (by dsimp only [Pi.neg_apply]; ring)

private lemma hasDerivAt_log_cosh_affine (c z x : ℝ) :
    HasDerivAt (fun u ↦ Real.log (Real.cosh (c * (u + z))))
      (c * (Real.sinh (c * (x + z)) / Real.cosh (c * (x + z)))) x :=
  ((hasDerivAt_cosh_affine c z x).log (Real.cosh_pos _).ne').congr_deriv (by ring)

private lemma hasDerivAt_tanh_affine (c z x : ℝ) :
    HasDerivAt (fun u ↦ c * (Real.sinh (c * (u + z)) / Real.cosh (c * (u + z))))
      (c ^ 2 / Real.cosh (c * (x + z)) ^ 2) x := by
  refine (((hasDerivAt_sinh_affine c z x).div (hasDerivAt_cosh_affine c z x)
    (Real.cosh_pos _).ne').const_mul c).congr_deriv ?_
  have h_id : Real.cosh (c * (x + z)) * Real.cosh (c * (x + z)) -
      Real.sinh (c * (x + z)) * Real.sinh (c * (x + z)) = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq (c * (x + z))
  calc c * ((Real.cosh (c * (x + z)) * c * Real.cosh (c * (x + z)) -
          Real.sinh (c * (x + z)) * (Real.sinh (c * (x + z)) * c)) /
          Real.cosh (c * (x + z)) ^ 2)
      = c ^ 2 * (Real.cosh (c * (x + z)) * Real.cosh (c * (x + z)) -
          Real.sinh (c * (x + z)) * Real.sinh (c * (x + z))) /
          Real.cosh (c * (x + z)) ^ 2 := by ring
    _ = c ^ 2 / Real.cosh (c * (x + z)) ^ 2 := by rw [h_id, mul_one]

private lemma convexOn_log_cosh_affine (c z : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ Real.log (Real.cosh (c * (x + z)))) := by
  set f : ℝ → ℝ := fun x ↦ Real.log (Real.cosh (c * (x + z)))
  set f' : ℝ → ℝ := fun x ↦ c * (Real.sinh (c * (x + z)) / Real.cosh (c * (x + z)))
  have hf_diff : Differentiable ℝ f := fun x ↦ (hasDerivAt_log_cosh_affine c z x).differentiableAt
  have hf_deriv : deriv f = f' := funext fun x ↦ (hasDerivAt_log_cosh_affine c z x).deriv
  have hf'_diff : Differentiable ℝ f' := fun x ↦ (hasDerivAt_tanh_affine c z x).differentiableAt
  have h_mono : Monotone (deriv f) := by
    rw [hf_deriv]; refine monotone_of_deriv_nonneg hf'_diff fun x ↦ ?_
    rw [(hasDerivAt_tanh_affine c z x).deriv]; positivity
  exact h_mono.convexOn_univ_of_deriv hf_diff

private lemma convexOn_quad_sub_log_cosh_affine {α c : ℝ} (hα : c ^ 2 ≤ α) (A z : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ α / 2 * (x ^ 2 + A ^ 2) - Real.log (Real.cosh (c * (x + z)))) := by
  set f : ℝ → ℝ := fun x ↦ α / 2 * (x ^ 2 + A ^ 2) - Real.log (Real.cosh (c * (x + z)))
  set f' : ℝ → ℝ := fun x ↦ α * x - c * (Real.sinh (c * (x + z)) / Real.cosh (c * (x + z)))
  have h_f : ∀ x, HasDerivAt f (f' x) x := fun x ↦
    ((((hasDerivAt_pow 2 x).add_const (A ^ 2)).const_mul (α / 2)).congr_deriv (by ring)).sub
      (hasDerivAt_log_cosh_affine c z x)
  have h_f' : ∀ x, HasDerivAt f' (α - c ^ 2 / Real.cosh (c * (x + z)) ^ 2) x := fun x ↦
    (by simpa using (hasDerivAt_id x).const_mul α : HasDerivAt (fun u ↦ α * u) α x).sub
      (hasDerivAt_tanh_affine c z x)
  have hf_diff : Differentiable ℝ f := fun x ↦ (h_f x).differentiableAt
  have hf_deriv : deriv f = f' := funext fun x ↦ (h_f x).deriv
  have hf'_diff : Differentiable ℝ f' := fun x ↦ (h_f' x).differentiableAt
  have h_mono : Monotone (deriv f) := by
    rw [hf_deriv]; refine monotone_of_deriv_nonneg hf'_diff fun x ↦ ?_; rw [(h_f' x).deriv]
    have h_cosh_sq : 1 ≤ Real.cosh (c * (x + z)) ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq (c * (x + z)), sq_nonneg (Real.sinh (c * (x + z)))]
    linarith [div_le_self (sq_nonneg c) h_cosh_sq]
  exact h_mono.convexOn_univ_of_deriv hf_diff

private lemma convexOn_integral_mul {w : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} (hw : ∀ z, 0 ≤ w z)
    (h_int : ∀ x, Integrable (fun z ↦ w z * ψ z x) volume)
    (h_conv : ∀ z, ConvexOn ℝ Set.univ (ψ z)) : ConvexOn ℝ Set.univ (fun x ↦ ∫ z, w z * ψ z x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h_int x).const_mul a) ((h_int y).const_mul b)]
  refine integral_mono (h_int (a * x + b * y))
    (((h_int x).const_mul a).add ((h_int y).const_mul b)) fun z ↦ ?_
  dsimp only [Pi.add_apply]; have hc := (h_conv z).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hc; exact (mul_le_mul_of_nonneg_left hc (hw z)).trans_eq (by ring)

/-- In the small-amplitude regime $0 < A \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$ with
$0 < \sigma_1 < \sigma_2$, `kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂` is convex on
$\mathbb{R}$. -/
theorem convexOn_kktFunctionXi_binaryAntipodalMeasure {A σ₁ σ₂ : ℝ} (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) (hA_le : A ≤ σ₁ * Real.sqrt (1 - σ₁ ^ 2 / σ₂ ^ 2)) :
    ConvexOn ℝ Set.univ (kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂; set α := 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2
  have h_sub_nn : 0 ≤ 1 - σ₁ ^ 2 / σ₂ ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hσ₂)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hσ₁, abs_of_pos hσ₂]; exact hσ₁₂.le)
  have hα : (A / σ₁ ^ 2) ^ 2 ≤ α := by
    have hA_sq : A ^ 2 ≤ (σ₁ * Real.sqrt (1 - σ₁ ^ 2 / σ₂ ^ 2)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hA, abs_of_nonneg (by positivity)]; exact hA_le)
    rw [mul_pow, Real.sq_sqrt h_sub_nn] at hA_sq; dsimp [α]; rw [div_pow, ← sub_nonneg]
    have h_eq : 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 - A ^ 2 / (σ₁ ^ 2) ^ 2 =
        (σ₁ ^ 2 * (1 - σ₁ ^ 2 / σ₂ ^ 2) - A ^ 2) / (σ₁ ^ 2) ^ 2 := by
      field_simp [hσ₁.ne', hσ₂.ne']
    rw [h_eq]; exact div_nonneg (sub_nonneg.mpr hA_sq) (by positivity)
  set ψ₁ : ℝ → ℝ → ℝ := fun z x ↦
    α / 2 * (x ^ 2 + A ^ 2) - Real.log (Real.cosh (A / σ₁ ^ 2 * (x + z)))
  set ψ₂ : ℝ → ℝ → ℝ := fun z x ↦ Real.log (Real.cosh (A / σ₂ ^ 2 * (x + z)))
  have h1 : ∀ x, Integrable (fun z ↦ gaussianPDF σ₁ z * (α / 2 * (x ^ 2 + A ^ 2))) volume :=
    fun x ↦ by
      simpa [sub_zero] using (integrable_gaussianPDF_sub hσ₁ 0).mul_const (α / 2 * (x ^ 2 + A ^ 2))
  have h2 : ∀ x, Integrable (fun z ↦
      gaussianPDF σ₁ z * Real.log (Real.cosh (A * (x + z) / σ₁ ^ 2))) volume :=
    integrable_gaussianPDF_mul_log_cosh hσ₁ A
  have hψ₁_int : ∀ x, Integrable (fun z ↦ gaussianPDF σ₁ z * ψ₁ z x) volume := fun x ↦
    ((h1 x).sub (h2 x)).congr (ae_of_all _ fun z ↦ by
      dsimp only [Pi.sub_apply, ψ₁]; rw [div_mul_eq_mul_div A, mul_sub])
  have hψ₂_int : ∀ x, Integrable (fun z ↦ gaussianPDF σ₂ z * ψ₂ z x) volume := fun x ↦ by
    simpa [ψ₂, div_mul_eq_mul_div] using integrable_gaussianPDF_mul_log_cosh hσ₂ A x
  have h_xi_eq : kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ =
      (fun x ↦ ∫ z, gaussianPDF σ₁ z * ψ₁ z x) + fun x ↦ ∫ z, gaussianPDF σ₂ z * ψ₂ z x := by
    ext x; rw [Pi.add_apply, kktFunctionXi_def, condOutputKL_binaryAntipodalMeasure_of_pos A hσ₁ x,
      condOutputKL_binaryAntipodalMeasure_of_pos A hσ₂ x,
      show (fun z ↦ gaussianPDF σ₁ z * ψ₁ z x) =
        fun z ↦ gaussianPDF σ₁ z * (α / 2 * (x ^ 2 + A ^ 2)) -
          gaussianPDF σ₁ z * Real.log (Real.cosh (A * (x + z) / σ₁ ^ 2)) by
        ext z; dsimp only [ψ₁]; rw [div_mul_eq_mul_div A, mul_sub],
      integral_sub (h1 x) (h2 x), integral_mul_const, integral_gaussianPDF_eq_one hσ₁,
      show (fun z ↦ gaussianPDF σ₂ z * ψ₂ z x) =
        fun z ↦ gaussianPDF σ₂ z * Real.log (Real.cosh (A * (x + z) / σ₂ ^ 2)) by
        ext z; dsimp only [ψ₂]; rw [div_mul_eq_mul_div A]]; dsimp [α]; ring
  rw [h_xi_eq]; exact (convexOn_integral_mul (gaussianPDF_nonneg σ₁) hψ₁_int
    (convexOn_quad_sub_log_cosh_affine hα A)).add
    (convexOn_integral_mul (gaussianPDF_nonneg σ₂) hψ₂_int (convexOn_log_cosh_affine (A / σ₂ ^ 2)))

/-- In the small-amplitude regime $0 < A \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$ with
$0 < \sigma_1 < \sigma_2$, $\Xi_{P_A}(x) \le \Xi_{P_A}(A)$ for all $x \in [-A, A]$. -/
theorem kktFunctionXi_binaryAntipodalMeasure_le {A σ₁ σ₂ : ℝ} (hA : 0 < A) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ < σ₂) (hA_le : A ≤ σ₁ * Real.sqrt (1 - σ₁ ^ 2 / σ₂ ^ 2))
    {x : ℝ} (hx : x ∈ Set.Icc (-A) A) : kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ x ≤
      kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂; set a := (A - x) / (2 * A); set b := (A + x) / (2 * A)
  have ha : 0 ≤ a := div_nonneg (by linarith [hx.2]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith [hx.1]) (by positivity)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hA.ne']; ring
  have hcomb : a * (-A) + b * A = x := by dsimp [a, b]; field_simp [hA.ne']; ring
  have hconv := (convexOn_kktFunctionXi_binaryAntipodalMeasure hA hσ₁ hσ₁₂ hA_le).2
    (Set.mem_univ (-A)) (Set.mem_univ A) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [hcomb, kktFunctionXi_binaryAntipodalMeasure_neg A hσ₁ hσ₂ A] at hconv
  linarith [show a * kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ A +
      b * kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ A =
    (a + b) * kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ A by ring,
    show (a + b) * kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ A =
      kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ A by rw [hab, one_mul]]

/-- **Binary Antipodal Secrecy-Capacity-Achieving Witness**: for $0 < \sigma_1 < \sigma_2$ and
$0 < A \le \sigma_1 \sqrt{1 - \sigma_1^2 / \sigma_2^2}$, the 2-point antipodal distribution
`binaryAntipodalMeasure A` achieves the secrecy capacity $C_s(\sigma_1, \sigma_2, A)$. -/
theorem isSecrecyCapacityAchieving_binaryAntipodalMeasure {A σ₁ σ₂ : ℝ} (hA : 0 < A)
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hA_le : A ≤ σ₁ * Real.sqrt (1 - σ₁ ^ 2 / σ₂ ^ 2)) :
    IsSecrecyCapacityAchieving (binaryAntipodalMeasure A) σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂; refine (isSecrecyCapacityAchieving_of_kkt
    (isAmplitudeConstrained_binaryAntipodalMeasure hA) hσ₁ hσ₁₂
    (C := kktFunctionXi (binaryAntipodalMeasure A) σ₁ σ₂ A) ?_ ?_).1
  · intro x hx; rw [support_binaryAntipodalMeasure, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact kktFunctionXi_binaryAntipodalMeasure_neg A hσ₁ hσ₂ A
    · rfl
  · exact fun x hx ↦ kktFunctionXi_binaryAntipodalMeasure_le hA hσ₁ hσ₁₂ hA_le hx

end BinaryAntipodalWitness

end Papers.arxiv_2109_01566
