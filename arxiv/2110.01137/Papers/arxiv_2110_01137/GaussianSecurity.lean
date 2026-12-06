module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaao Song, Laszlo B. Kish, "From cold
   resistor to secure key exchanger", arXiv:2110.01137, https://arxiv.org/abs/2110.01137.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2110_01137.SteadyState

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Distribution Gaussian Steady-State Security and Finite-Time Averaging

This module strengthens the second-order steady-state security analysis of Section 2.1–2.2 and
explains the zero-centered finite-time scattering of Section 3.1–3.2 (Figure 12) of Jiaao Song
and Laszlo B. Kish, *From cold resistor to secure key exchanger* (`arXiv:2110.01137`), when the
independent thermal noise sources `U_{t1}, U_{t2}` are centered Gaussian random variables with
equal variance `v` (`multivariateGaussian 0 ((v : ℝ) • 1)` on `EuclideanSpace ℝ (Fin 2)`).

## Main definitions

- `steadyStateMatrix`, `steadyStateCLM`: the `2 × 2` linear feedback transfer matrix and
  continuous linear map on `EuclideanSpace ℝ (Fin 2)` realizing Equations (11)–(12).
- `wireDistribution`: exact pushforward probability measure of `(U_A, U_B)` on
  `EuclideanSpace ℝ (Fin 2)` for a given amplification magnitude `A_H`, noise variance `v`, and
  bit situation `s`.
- `wireSampleMeasure`, `empiricalCrossCorr`: `N`-sample independent wire trajectory law and
  finite-time empirical cross-correlation `(1 / N) ∑ᵢ U_{A,i} U_{B,i}` (Section 3.2).

## Main results

- `wireDistribution_LH_eq_isotropic`, `wireDistribution_HL_eq_isotropic`: in both `LH` and `HL`,
  the joint law of `(U_A, U_B)` is `multivariateGaussian 0 (((v : ℝ) / (1 + A_H²)) • 1)`.
- `wireDistribution_LH_eq_HL`: the **entire joint probability measure** on the exposed wires is
  identical in `LH` and `HL` (unconditional information-theoretic steady-state security).
- `eavesdropper_event_prob_LH_eq_HL`: any measurable eavesdropper event on the exposed wires has
  identical probability under `LH` and `HL`.
- `empiricalCrossCorr_law_LH_eq_HL` and `empiricalCrossCorr_symmetric_secure`: for any sample
  count `N`, the finite-time empirical cross-correlation has identical law in `LH` and `HL`, and
  its law is symmetric about `0` (Figure 12).
- `gaussianSteadyState_nonvacuous`: concrete non-degenerate probability-measure witness with
  `A_H = 1 / 5` and `v = 1`.
-/

public section

namespace Papers.arxiv_2110_01137

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

/-- The `2 × 2` steady-state transfer matrix mapping `(U_{t1}, U_{t2})` to `(U_A, U_B)` according
to Equations (11)–(12). -/
noncomputable def steadyStateMatrix (A1 A2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / (1 - A1 * A2)
    | 0, 1 => A1 / (1 - A1 * A2)
    | 1, 0 => A2 / (1 - A1 * A2)
    | 1, 1 => 1 / (1 - A1 * A2)

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` realizing Equations (11)–(12). -/
noncomputable def steadyStateCLM (A1 A2 : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (steadyStateMatrix A1 A2)

/-- Action of `steadyStateCLM` on coordinates matches `wireVoltageA` and `wireVoltageB`. -/
theorem steadyStateCLM_apply_coords (A1 A2 : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (steadyStateCLM A1 A2 u) 0 = wireVoltageA A1 A2 (u 0) (u 1) ∧
    (steadyStateCLM A1 A2 u) 1 = wireVoltageB A1 A2 (u 0) (u 1) := by
  have hof := congr_fun (Matrix.ofLp_toEuclideanCLM (steadyStateMatrix A1 A2) u)
  have h0 : (steadyStateCLM A1 A2 u) 0 = (steadyStateMatrix A1 A2 *ᵥ u.ofLp) 0 := hof 0
  have h1 : (steadyStateCLM A1 A2 u) 1 = (steadyStateMatrix A1 A2 *ᵥ u.ofLp) 1 := hof 1
  simp only [steadyStateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply] at h0 h1
  rw [h0, h1, wireVoltageA_eq_div, wireVoltageB_eq_div]
  constructor <;> ring

/-- Joint steady-state distribution of the two exposed wires `(U_A, U_B)` when the independent
thermal noise vector `(U_{t1}, U_{t2})` has isotropic centered Gaussian law
`multivariateGaussian 0 ((v : ℝ) • 1)`. -/
noncomputable def wireDistribution (AH : ℝ) (v : ℝ≥0) (s : Situation) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((v : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    |>.map (steadyStateCLM (gainOfChoice AH s.1) (gainOfChoice AH s.2))

/-- The product measure of `N` independent steady-state wire samples `(U_{A,i}, U_{B,i})`. -/
noncomputable def wireSampleMeasure (N : ℕ) (AH : ℝ) (v : ℝ≥0) (s : Situation) :
    Measure (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi fun _ : Fin N ↦ wireDistribution AH v s

/-- Finite-time empirical cross-correlation `(1 / N) ∑ᵢ U_{A,i} U_{B,i}` averaged over `N`
samples during a bit exchange period (Section 3.2, Figure 12). -/
noncomputable def empiricalCrossCorr (N : ℕ) (xs : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin N, xs i 0 * xs i 1) / (N : ℝ)

private theorem posSemidef_smul_one {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  simpa using Matrix.PosSemidef.one.smul hc

private theorem adjoint_toEuclideanCLM_real (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ := by
  change star (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ
  rw [← map_star]
  congr 1

private theorem transpose_mulVec_dot_smul_one (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ)
    (x y : Fin 2 → ℝ) :
    (Mᵀ *ᵥ x) ⬝ᵥ (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (Mᵀ *ᵥ y) =
      v * (x ⬝ᵥ (M * Mᵀ) *ᵥ y) := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private theorem steadyStateCLM_pushforward_eq {A1 A2 : ℝ} {v α : ℝ}
    (hv : 0 ≤ v) (hα : 0 ≤ α)
    (hGram : steadyStateMatrix A1 A2 * (steadyStateMatrix A1 A2)ᵀ =
      α • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (v • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map (steadyStateCLM A1 A2) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        ((v * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hSv : (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := posSemidef_smul_one hv
  have hSc : ((v * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    posSemidef_smul_one (mul_nonneg hv hα)
  have _ : IsGaussian ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (v • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map (steadyStateCLM A1 A2)) :=
    isGaussian_map (steadyStateCLM A1 A2)
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian',
      integral_map (steadyStateCLM A1 A2).continuous.aemeasurable
        aestronglyMeasurable_id]
    simp only [id_eq]
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hSv, covarianceBilin_multivariateGaussian hSc]
    have hAdj : (steadyStateCLM A1 A2).adjoint =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (steadyStateMatrix A1 A2)ᵀ :=
      adjoint_toEuclideanCLM_real (steadyStateMatrix A1 A2)
    rw [hAdj, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
      transpose_mulVec_dot_smul_one, hGram]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    ring

private theorem steadyStateMatrix_gram_LH (AH : ℝ) :
    steadyStateMatrix (-AH) AH * (steadyStateMatrix (-AH) AH)ᵀ =
      (1 / (1 + AH ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hpos : 1 + AH ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, steadyStateMatrix, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false]
  · field_simp [hpos]; ring
  · field_simp [hpos]; ring
  · field_simp [hpos]; ring
  · field_simp [hpos]; ring

private theorem steadyStateMatrix_gram_HL (AH : ℝ) :
    steadyStateMatrix AH (-AH) * (steadyStateMatrix AH (-AH))ᵀ =
      (1 / (1 + AH ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hpos : 1 + AH ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, steadyStateMatrix, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false]
  · field_simp [hpos]; ring
  · field_simp [hpos]; ring
  · field_simp [hpos]; ring
  · field_simp [hpos]; ring

/-- In the secure `LH` situation, the joint distribution of `(U_A, U_B)` is the isotropic centered
bivariate Gaussian `multivariateGaussian 0 (((v : ℝ) / (1 + A_H²)) • 1)`. -/
theorem wireDistribution_LH_eq_isotropic (AH : ℝ) (v : ℝ≥0) :
    wireDistribution AH v Situation.LH =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (((v : ℝ) / (1 + AH ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [wireDistribution]
  simp only [gainOfChoice_low, gainOfChoice_high]
  have hα : 0 ≤ (1 : ℝ) / (1 + AH ^ 2) := by positivity
  have hmul : (v : ℝ) * (1 / (1 + AH ^ 2)) = (v : ℝ) / (1 + AH ^ 2) := by ring
  rw [← hmul]
  exact steadyStateCLM_pushforward_eq v.coe_nonneg hα (steadyStateMatrix_gram_LH AH)

/-- In the secure `HL` situation, the joint distribution of `(U_A, U_B)` is the exact same
isotropic centered bivariate Gaussian `multivariateGaussian 0 (((v : ℝ) / (1 + A_H²)) • 1)`. -/
theorem wireDistribution_HL_eq_isotropic (AH : ℝ) (v : ℝ≥0) :
    wireDistribution AH v Situation.HL =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (((v : ℝ) / (1 + AH ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [wireDistribution]
  simp only [gainOfChoice_low, gainOfChoice_high]
  have hα : 0 ≤ (1 : ℝ) / (1 + AH ^ 2) := by positivity
  have hmul : (v : ℝ) * (1 / (1 + AH ^ 2)) = (v : ℝ) / (1 + AH ^ 2) := by ring
  rw [← hmul]
  exact steadyStateCLM_pushforward_eq v.coe_nonneg hα (steadyStateMatrix_gram_HL AH)

/-- Unconditional full-distribution steady-state security (Sections 2.1–2.2): when the two
independent thermal noise sources are isotropic centered Gaussian with variance `v`, the entire
joint probability distribution of the exposed wire voltages `(U_A, U_B)` under `LH` is identical
to that under `HL`. -/
theorem wireDistribution_LH_eq_HL (AH : ℝ) (v : ℝ≥0) :
    wireDistribution AH v Situation.LH = wireDistribution AH v Situation.HL := by
  rw [wireDistribution_LH_eq_isotropic, wireDistribution_HL_eq_isotropic]

/-- Zero eavesdropper distinguishing advantage in the steady-state limit: for any subset `S` of
the exposed two-wire space, the probability that `(U_A, U_B) ∈ S` is identical in `LH` and
`HL`. -/
theorem eavesdropper_event_prob_LH_eq_HL (AH : ℝ) (v : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    wireDistribution AH v Situation.LH S = wireDistribution AH v Situation.HL S := by
  rw [wireDistribution_LH_eq_HL]

/-- The `N`-sample wire trajectory measure is identical under `LH` and `HL`. -/
theorem wireSampleMeasure_LH_eq_HL (N : ℕ) (AH : ℝ) (v : ℝ≥0) :
    wireSampleMeasure N AH v Situation.LH = wireSampleMeasure N AH v Situation.HL := by
  simp only [wireSampleMeasure, wireDistribution_LH_eq_HL]

/-- For any finite averaging length `N`, the finite-time empirical cross-correlation `(1 / N) ∑ᵢ
U_{A,i} U_{B,i}` has the exact same probability distribution in `LH` and `HL` (Section 3.2,
Figure 12). -/
theorem empiricalCrossCorr_law_LH_eq_HL (N : ℕ) (AH : ℝ) (v : ℝ≥0) :
    (wireSampleMeasure N AH v Situation.LH).map (empiricalCrossCorr N) =
      (wireSampleMeasure N AH v Situation.HL).map (empiricalCrossCorr N) := by
  rw [wireSampleMeasure_LH_eq_HL]

private noncomputable def reflectFirstMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1

private noncomputable def reflectFirstCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) reflectFirstMatrix

private theorem reflectFirstCLM_coords (x : EuclideanSpace ℝ (Fin 2)) :
    (reflectFirstCLM x) 0 = -(x 0) ∧ (reflectFirstCLM x) 1 = x 1 := by
  have hof := congr_fun (Matrix.ofLp_toEuclideanCLM reflectFirstMatrix x)
  have h0 : (reflectFirstCLM x) 0 = (reflectFirstMatrix *ᵥ x.ofLp) 0 := hof 0
  have h1 : (reflectFirstCLM x) 1 = (reflectFirstMatrix *ᵥ x.ofLp) 1 := hof 1
  simp only [reflectFirstMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply] at h0 h1
  rw [h0, h1]
  constructor <;> ring

private theorem reflectFirst_preserves_isotropic {c : ℝ} (hc : 0 ≤ c) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map reflectFirstCLM =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hSc : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := posSemidef_smul_one hc
  have _ : IsGaussian ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map reflectFirstCLM) :=
    isGaussian_map reflectFirstCLM
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian',
      integral_map reflectFirstCLM.continuous.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hSc, covarianceBilin_multivariateGaussian hSc]
    have hAdj : reflectFirstCLM.adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) reflectFirstMatrixᵀ :=
      adjoint_toEuclideanCLM_real reflectFirstMatrix
    have hGram : reflectFirstMatrix * reflectFirstMatrixᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, reflectFirstMatrix, Fin.sum_univ_two]
    rw [hAdj, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
      transpose_mulVec_dot_smul_one, hGram]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Sign symmetry of the single-sample wire product `U_A U_B` in secure situations (`LH` and `HL`):
reflecting wire A leaves the isotropic Gaussian wire distribution invariant while negating
`U_A U_B`, explaining the zero-centered scattering in Figure 12 (Section 3.2). -/
theorem wireProduct_symmetric_secure (AH : ℝ) (v : ℝ≥0) {s : Situation}
    (hs : s.isSecure = true) :
    ((wireDistribution AH v s).map fun x ↦ x 0 * x 1).map Neg.neg =
      (wireDistribution AH v s).map fun x ↦ x 0 * x 1 := by
  have hiso : wireDistribution AH v s =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (((v : ℝ) / (1 + AH ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rcases (Situation.isSecure_iff s).mp hs with rfl | rfl
    · exact wireDistribution_LH_eq_isotropic AH v
    · exact wireDistribution_HL_eq_isotropic AH v
  have hc : 0 ≤ (v : ℝ) / (1 + AH ^ 2) := by positivity
  have hmeas_prod : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) := by
    fun_prop
  rw [hiso, Measure.map_map measurable_neg hmeas_prod]
  conv_rhs => rw [← reflectFirst_preserves_isotropic hc]
  rw [Measure.map_map hmeas_prod reflectFirstCLM.continuous.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply]
  have ⟨h0, h1⟩ := reflectFirstCLM_coords x
  rw [h0, h1]
  ring

/-- Non-vacuity witness for the Gaussian steady-state security model with `A_H = 1 / 5` and unit
thermal noise variance `v = 1`, verifying that the wire distribution is a genuine probability
measure and matches the isotropic law of variance `25 / 26`. -/
theorem gaussianSteadyState_nonvacuous :
    IsProbabilityMeasure (wireDistribution (1 / 5) 1 Situation.LH) ∧
    wireDistribution (1 / 5) 1 Situation.LH = wireDistribution (1 / 5) 1 Situation.HL ∧
    wireDistribution (1 / 5) 1 Situation.LH =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (((25 : ℝ) / 26) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h1 := wireDistribution_LH_eq_isotropic (1 / 5) 1
  have hnum : ((1 : ℝ≥0) : ℝ) / (1 + (1 / 5 : ℝ) ^ 2) = 25 / 26 := by norm_num
  rw [hnum] at h1
  refine ⟨?_, wireDistribution_LH_eq_HL (1 / 5) 1, h1⟩
  rw [h1]
  infer_instance

/-- Joint probability-space non-vacuity witness for the `L²` noise hypotheses in `KLJN` and
`SteadyState`: on `(ℝ × ℝ, (gaussianReal 0 1).prod (gaussianReal 0 1))`, the coordinate projections
`Prod.fst` and `Prod.snd` are independent zero-mean `L²` Gaussian noise voltages with unit
mean-square values (`⟨U_{t1}²⟩ = ⟨U_{t2}²⟩ = 1`). -/
theorem independentGaussianNoise_witness :
    let μ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    IsProbabilityMeasure μ ∧
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ ∧
    MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ ∧
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) μ ∧
    ∫ ω, ω.1 ∂μ = 0 ∧
    ∫ ω, ω.2 ∂μ = 0 ∧
    ∫ ω, (ω.1) ^ 2 ∂μ = 1 ∧
    ∫ ω, (ω.2) ^ 2 ∂μ = 1 := by
  intro μ
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hId2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hmp1 : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) μ (gaussianReal 0 1) :=
    ⟨measurable_fst, by simp [μ, Measure.map_fst_prod]⟩
  have hmp2 : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) μ (gaussianReal 0 1) :=
    ⟨measurable_snd, by simp [μ, Measure.map_snd_prod]⟩
  have hmem1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ := hId2.comp_measurePreserving hmp1
  have hmem2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ := hId2.comp_measurePreserving hmp2
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hmp1.map_eq, hmp2.map_eq]
    simp [μ]
  have hmean1 : ∫ ω, ω.1 ∂μ = 0 := by
    have h := integral_map (μ := μ) (φ := Prod.fst) (f := id)
      measurable_fst.aemeasurable aestronglyMeasurable_id
    simp only [hmp1.map_eq, id_eq] at h
    rw [integral_id_gaussianReal] at h
    exact h.symm
  have hmean2 : ∫ ω, ω.2 ∂μ = 0 := by
    have h := integral_map (μ := μ) (φ := Prod.snd) (f := id)
      measurable_snd.aemeasurable aestronglyMeasurable_id
    simp only [hmp2.map_eq, id_eq] at h
    rw [integral_id_gaussianReal] at h
    exact h.symm
  have hsq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hvar : Var[id; gaussianReal 0 1] = 1 := by
      simp
    rw [variance_eq_sub hId2] at hvar
    have hm : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    simp only [Pi.pow_apply, id_eq, hm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hvar
    exact hvar
  have hsq1 : ∫ ω, (ω.1) ^ 2 ∂μ = 1 := by
    have h := integral_map (μ := μ) (φ := Prod.fst) (f := fun x : ℝ ↦ x ^ 2)
      measurable_fst.aemeasurable (by fun_prop)
    rw [hmp1.map_eq, hsq] at h
    exact h.symm
  have hsq2 : ∫ ω, (ω.2) ^ 2 ∂μ = 1 := by
    have h := integral_map (μ := μ) (φ := Prod.snd) (f := fun x : ℝ ↦ x ^ 2)
      measurable_snd.aemeasurable (by fun_prop)
    rw [hmp2.map_eq, hsq] at h
    exact h.symm
  exact ⟨hprob, hmem1, hmem2, hind, hmean1, hmean2, hsq1, hsq2⟩

end Papers.arxiv_2110_01137

end
