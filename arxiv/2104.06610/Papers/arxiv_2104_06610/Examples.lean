module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal, Xianbing Cao, Nandadulal
Bairagi, "Study of a Discretized Fractional-order eco-epidemiological model with prey infection",
Fractional Differential Calculus (2020), arXiv:2104.06610v1, https://arxiv.org/abs/2104.06610v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2104_06610.Stability

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Benchmark Parameter Regimes, Non-Vacuity Witnesses, and Source Discrepancy Counterexamples

This module formalizes the concrete ecological parameter sets from Section 3 (`Numerical
Simulations`) of Mondal, Cao, and Bairagi (`arXiv:2104.06610v1`), verifies joint intended-domain
satisfiability of every stability and instability regime in
`Papers.arxiv_2104_06610.Stability`, and establishes concrete counterexamples for the statement
discrepancies documented in `README.md#formalization-notes`:

1. **Disease-free benchmark (`Papers.arxiv_2104_06610.example1Params`)**:
   $(r, K, a, \lambda, m, \mu, \theta, d) = (2, 40, 15, \frac{1}{200}, \frac{13}{25},
   \frac{7}{25}, \frac{189}{1000}, \frac{9}{100})$ with $R_0 = \frac{5}{7} < 1$, witnessing
   local asymptotic stability of $E_1$ at $\alpha = \frac{1}{2}, s = \frac{13}{20}$ and spectral
   instability at $\alpha = \frac{1}{2}, s = \frac{19}{20}$.
2. **Planar predator-free benchmark (`Papers.arxiv_2104_06610.table31E2Params`)**:
   $(r, K, a, \lambda, m, \mu, \theta, d) = (2, 200, 15, \frac{3}{200}, \frac{13}{25},
   \frac{7}{25}, \frac{2}{25}, \frac{9}{100})$ with $\theta = 0.08 \in (0, 1)$,
   $R_0 = \frac{75}{7} > 1$, and $d > d_1 = \frac{2176}{32825}$:
   - at $\alpha = \frac{1}{2}, s = \frac{1}{25}$, $E_2$ is locally asymptotically stable under the
     repaired criterion $0 < s < \min(s_5, s_6)$
     (`Papers.arxiv_2104_06610.table31E2Params_planarEquilibrium_stable_small_step`);
   - at $\alpha = \frac{1}{2}, s = 1$, every printed condition $R_0 > 1$, $d > d_1$, and
     $s_5 < s < \min(s_6, s_7)$ holds, yet $E_2$ is neither a spectral sink, nor Schur stable, nor
     discrete-time Lyapunov stable relative to `ecoPositiveOctant` or `ecoNonnegOrthant`, nor
     discrete-time Lyapunov or locally asymptotically stable
     (`Papers.arxiv_2104_06610.table31E2Params_planarEquilibrium_printed_condition_counterexample`).
3. **Coexistence benchmarks (`Papers.arxiv_2104_06610.example2Params`,
   `Papers.arxiv_2104_06610.example3Params`, and `Papers.arxiv_2104_06610.subunitThetaParams`)**:
   - `Papers.arxiv_2104_06610.example2Params` and `Papers.arxiv_2104_06610.example3Params` verify
     exact coexistence coordinates $E^* \in \mathrm{int}(\mathbb{R}^3_+)$, Routh–Hurwitz positivity
     $c_1 > 0, c_1 c_2 - c_3 > 0$, existence of $s_9 > 0$ at $\alpha = \frac{4}{5}$ and
     $\alpha = \frac{17}{20}$, and joint nonlinear local asymptotic stability of $E^*$ together
     with supercritical instability of $E_1$ ($R_0 > 1$) and $E_2$ ($d < d_1$).
   - `Papers.arxiv_2104_06610.subunitThetaParams` provides an explicit coexistence benchmark
     satisfying the strict biological gain constraint $0 < \theta = \frac{3}{4} < 1$ with integer
     equilibrium coordinates $E^* = (3, 2, 6)$, witnessing both coexistence stability and the
     discrepancy between the consistent discrete map `Papers.arxiv_2104_06610.ecoDiscreteMap` and
     the literal printed $(a + X_n)$ formula `Papers.arxiv_2104_06610.ecoDiscreteMapPrintedEq3`
     (`Papers.arxiv_2104_06610.subunitThetaParams_interiorEquilibrium_not_isFixedPt_printedEq3`).
4. **Characteristic polynomial constant-term sign verification**:
   `Papers.arxiv_2104_06610.example2Params_interiorCharpolyA3_neg_and_printed_sign_mismatch` proves
   on `example2Params` at $\alpha = 1, s = \frac{1}{20}$ that $A_3 = -\det(J(E^*)) < 0$, whereas
   omitting the outer minus sign produces $-\det(J(E^*)) \neq \det(J(E^*))$ and flips its sign.

## Main declarations

- `Papers.arxiv_2104_06610.example1Params`,
  `Papers.arxiv_2104_06610.example1Params_axialEquilibrium_stable`,
  `Papers.arxiv_2104_06610.example1Params_axialEquilibrium_not_sink_large_step`.
- `Papers.arxiv_2104_06610.table31E2Params`,
  `Papers.arxiv_2104_06610.table31E2Params_planarEquilibrium_stable_small_step`,
  `Papers.arxiv_2104_06610.table31E2Params_planarEquilibrium_printed_condition_counterexample`.
- `Papers.arxiv_2104_06610.example2Params`,
  `Papers.arxiv_2104_06610.example2Params_coexistence_and_instability`,
  `Papers.arxiv_2104_06610.example2Params_interiorEquilibrium_not_isFixedPt_printedEq3`,
  `Papers.arxiv_2104_06610.example2Params_interiorCharpolyA3_neg_and_printed_sign_mismatch`.
- `Papers.arxiv_2104_06610.example3Params`,
  `Papers.arxiv_2104_06610.example3Params_coexistence_stability`.
- `Papers.arxiv_2104_06610.subunitThetaParams`,
  `Papers.arxiv_2104_06610.subunitThetaParams_coexistence_stability`,
  `Papers.arxiv_2104_06610.subunitThetaParams_interiorEquilibrium_not_isFixedPt_printedEq3`.

## Source correspondence

Corresponds to `Paper_5_Arxiv_21.tex` (`arXiv:2104.06610v1`),
Section 3 (`Numerical Simulations`, lines 285–458):
- `\label{Table 3.1}`, Example 1, and `\label{limit_cycle_2}`:
  `Papers.arxiv_2104_06610.example1Params`,
  `Papers.arxiv_2104_06610.example1Params_axialEquilibrium_stable`,
  `Papers.arxiv_2104_06610.example1Params_axialEquilibrium_not_sink_large_step`,
  `Papers.arxiv_2104_06610.table31E2Params`,
  `Papers.arxiv_2104_06610.table31E2Params_planarEquilibrium_stable_small_step`,
  `Papers.arxiv_2104_06610.table31E2Params_planarEquilibrium_printed_condition_counterexample`.
- Example 2, Table 3.2, and `\label{limit_cycle_4}`–`\label{limit_cycle_5}`:
  `Papers.arxiv_2104_06610.example2Params`,
  `Papers.arxiv_2104_06610.example2Params_coexistence_and_instability`.
- Example 3, Table 3.3, and `\label{limit_cycle_7}`–`\label{limit_cycle_8}`:
  `Papers.arxiv_2104_06610.example3Params`,
  `Papers.arxiv_2104_06610.example3Params_coexistence_stability`.

## Formalization Notes

Provides compiling counterexamples on positive biological parameter sets for the three
discrepancies documented in `README.md#formalization-notes`:
- `Papers.arxiv_2104_06610.subunitThetaParams_interiorEquilibrium_not_isFixedPt_printedEq3` and
  `Papers.arxiv_2104_06610.example2Params_interiorEquilibrium_not_isFixedPt_printedEq3` (printed
  $(a + X_n)$ denominator in the $Y_{n+1}$ equation).
- `Papers.arxiv_2104_06610.table31E2Params_planarEquilibrium_printed_condition_counterexample`
  (planar step-size inequality $s_5 < s < \min(s_6, s_7)$ vs $0 < s < \min(s_5, s_6)$).
- `Papers.arxiv_2104_06610.example2Params_interiorCharpolyA3_neg_and_printed_sign_mismatch`
  (omitted outer minus sign in the displayed expansion of $A_3 = -\det(J(E^*))$).
-/

@[expose] public section

open Dynamics Filter Matrix Polynomial Set
open scoped Topology Matrix Real

namespace Papers.arxiv_2104_06610

/-! ### 1. Fractional order $\alpha = 1/2$ evaluation helpers -/

private lemma half_mem_Ioc : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by
  constructor <;> norm_num

private lemma rpow_two_eq_sq (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 :=
  Real.rpow_natCast x 2

private lemma rpow_one_half_eq_sqrt (x : ℝ) : x ^ (1 / 2 : ℝ) = √x := by
  rw [← Real.sqrt_eq_rpow]

private lemma half_mul_gamma_one_half : (1 / 2 : ℝ) * Real.Gamma (1 / 2) = √π / 2 := by
  rw [Real.Gamma_one_half_eq]
  ring

private lemma fractionalStepWeight_one_half (s : ℝ) :
    fractionalStepWeight (1 / 2) s = 2 * √s / √π := by
  have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [fractionalStepWeight_def, rpow_one_half_eq_sqrt, Real.Gamma_one_half_eq]
  field_simp [hpi_ne]

private lemma fractionalStepWeight_one_half_sq {s : ℝ} (hs : 0 ≤ s) :
    (fractionalStepWeight (1 / 2) s) ^ 2 = 4 * s / π := by
  have hpi_pos : 0 < π := Real.pi_pos
  rw [fractionalStepWeight_one_half, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hpi_pos.le]
  ring

/-! ### 2. Planar 2D restriction helper for nonlinear instability at $E_2$ -/

private def embedPlanar (v : Fin 2 → ℝ) : Fin 3 → ℝ
  | 0 => v 0
  | 1 => v 1
  | 2 => 0

private def projPlanar (u : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ u (Fin.castSucc i)

private lemma ecoDiscreteMap_embedPlanar (p : EcoEpidemiologicalParams) (α s : ℝ) (v : Fin 2 → ℝ) :
    ecoDiscreteMap p α s (embedPlanar v) =
      embedPlanar (projPlanar (ecoDiscreteMap p α s (embedPlanar v))) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change ecoDiscreteMap p α s (embedPlanar v) 2 = 0
    simp [embedPlanar]

private lemma iterate_ecoDiscreteMap_embedPlanar (p : EcoEpidemiologicalParams) (α s : ℝ)
    (v : Fin 2 → ℝ) (n : ℕ) :
    (ecoDiscreteMap p α s)^[n] (embedPlanar v) =
      embedPlanar ((fun w ↦ projPlanar (ecoDiscreteMap p α s (embedPlanar w)))^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ← ecoDiscreteMap_embedPlanar]

private lemma norm_embedPlanar_sub (v w : Fin 2 → ℝ) :
    ‖embedPlanar v - embedPlanar w‖ = ‖v - w‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))).mpr fun i ↦ ?_
    fin_cases i
    · simpa [embedPlanar] using norm_le_pi_norm (v - w) 0
    · simpa [embedPlanar] using norm_le_pi_norm (v - w) 1
    · simp [embedPlanar]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (embedPlanar v - embedPlanar w))).mpr fun j ↦ ?_
    fin_cases j
    · simpa [embedPlanar] using norm_le_pi_norm (embedPlanar v - embedPlanar w) 0
    · simpa [embedPlanar] using norm_le_pi_norm (embedPlanar v - embedPlanar w) 1

private noncomputable def planarSubJacobian (p : EcoEpidemiologicalParams) (α s : ℝ)
    (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ecoJacobian p α s u (Fin.castSucc i) (Fin.castSucc j)

private lemma hasFDerivAt_planarMap (p : EcoEpidemiologicalParams) (α s : ℝ) {v : Fin 2 → ℝ}
    (hv : p.a + v 1 ≠ 0) :
    HasFDerivAt (fun w ↦ projPlanar (ecoDiscreteMap p α s (embedPlanar w)))
      (Matrix.mulVecLin (planarSubJacobian p α s (embedPlanar v))).toContinuousLinearMap v := by
  let E : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun
      | 0 => ContinuousLinearMap.proj 0
      | 1 => ContinuousLinearMap.proj 1
      | 2 => 0
  let P : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castSucc i)
  have hE_eq : ∀ w : Fin 2 → ℝ, E w = embedPlanar w := fun w ↦ by
    ext i; fin_cases i <;> rfl
  have hP_eq : ∀ u : Fin 3 → ℝ, P u = projPlanar u := fun _ ↦ rfl
  have hcomp :
      HasFDerivAt (fun w ↦ P (ecoDiscreteMap p α s (E w)))
        (P.comp
          (((Matrix.mulVecLin (ecoJacobian p α s (embedPlanar v))).toContinuousLinearMap).comp E))
        v := by
    have hf := hasFDerivAt_ecoDiscreteMap p α s (u := embedPlanar v)
      (by simpa [embedPlanar] using hv)
    rw [← hE_eq v] at hf
    exact P.hasFDerivAt.comp v (hf.comp v E.hasFDerivAt)
  have hfun : (fun w ↦ P (ecoDiscreteMap p α s (E w))) =
      fun w ↦ projPlanar (ecoDiscreteMap p α s (embedPlanar w)) := by
    ext w j; simp [hE_eq, hP_eq]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext w j
  fin_cases j
  · simp [P, E, planarSubJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  · simp [P, E, planarSubJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma inv_isSchurStable_fin_two_of_det_gt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 1 < M.det) (hp1 : 0 < 1 - M.trace + M.det) (hpm1 : 0 < 1 + M.trace + M.det) :
    IsUnit M.det ∧ (M⁻¹).IsSchurStable := by
  have hdet_pos : 0 < M.det := zero_lt_one.trans hdet
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  refine ⟨hunit, ?_⟩
  rw [Matrix.isSchurStable_fin_two_iff]
  have hinv_det : (M⁻¹).det = (M.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hinv_eq : M⁻¹ = (M.det)⁻¹ • Matrix.adjugate M := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have htr_inv : (M⁻¹).trace = M.trace / M.det := by
    rw [hinv_eq, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
      Matrix.of_apply, Fin.isValue, cons_val_zero, cons_val_one]
    field_simp [hdet_pos.ne']
    ring
  rw [htr_inv, hinv_det]
  have hp1_inv : 0 < 1 - M.trace / M.det + (M.det)⁻¹ := by
    have heq : 1 - M.trace / M.det + (M.det)⁻¹ = (1 - M.trace + M.det) / M.det := by
      field_simp [hdet_pos.ne']; ring
    rw [heq]; exact div_pos hp1 hdet_pos
  have hpm1_inv : 0 < 1 + M.trace / M.det + (M.det)⁻¹ := by
    have heq : 1 + M.trace / M.det + (M.det)⁻¹ = (1 + M.trace + M.det) / M.det := by
      field_simp [hdet_pos.ne']; ring
    rw [heq]; exact div_pos hpm1 hdet_pos
  have habs_inv : |(M.det)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hdet_pos)]
    exact inv_lt_one_of_one_lt₀ hdet
  exact ⟨hp1_inv, hpm1_inv, habs_inv⟩

/-! ### 3. Example 1 (`E_1` disease-free benchmark, $R_0 = 5/7 < 1$) -/

/-- Parameter set from Section 3, Example 1 and Table 3.1 ($E_1$ column):
$(r, K, a, \lambda, m, \mu, \theta, d) = (2, 40, 15, \frac{1}{200}, \frac{13}{25}, \frac{7}{25},
\frac{189}{1000}, \frac{9}{100})$. -/
noncomputable def example1Params : EcoEpidemiologicalParams where
  r := 2
  K := 40
  a := 15
  lam := 1 / 200
  m := 13 / 25
  mu := 7 / 25
  theta := 189 / 1000
  d := 9 / 100

/-- `Papers.arxiv_2104_06610.example1Params` has strictly positive parameters and
$R_0 = \frac{5}{7} < 1$. -/
theorem example1Params_isPositive_and_R0 :
    example1Params.IsPositive ∧
      example1Params.basicReproductionNumber = 5 / 7 ∧
      example1Params.basicReproductionNumber < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [EcoEpidemiologicalParams.isPositive_iff]
    norm_num [example1Params]
  · rw [EcoEpidemiologicalParams.basicReproductionNumber_def]
    norm_num [example1Params]
  · rw [EcoEpidemiologicalParams.basicReproductionNumber_def]
    norm_num [example1Params]

/-- **Intended-domain witness for $E_1$ stability**: on `example1Params` at $\alpha = \frac{1}{2}$
and $s = \frac{13}{20} = 0.65$, all hypotheses of `axialEquilibrium_locallyAsymptoticallyStable`
hold jointly ($s < \min(s_2, s_3, s_4) = \frac{\pi}{4}$), so $E_1 = (40, 0, 0)$ is both a spectral
sink and discrete-time locally asymptotically stable, while $E_0 = (0, 0, 0)$ is unstable. -/
theorem example1Params_axialEquilibrium_stable :
    IsEcoSink example1Params (1 / 2) (13 / 20) example1Params.axialEquilibrium ∧
      IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap example1Params (1 / 2) (13 / 20))
        example1Params.axialEquilibrium ∧
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap example1Params (1 / 2) (13 / 20))
        ecoPositiveOctant example1Params.trivialEquilibrium := by
  obtain ⟨hp, _, hR0⟩ := example1Params_isPositive_and_R0
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hs2 : (13 / 20 : ℝ) < example1Params.stepBoundS2 (1 / 2) := by
    rw [EcoEpidemiologicalParams.stepBoundS2_def]
    have hexp : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [hexp, Real.Gamma_one_half_eq, rpow_two_eq_sq, div_pow, mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    dsimp only [example1Params]
    norm_num
    linarith
  have hs3 : (13 / 20 : ℝ) < example1Params.stepBoundS3 (1 / 2) := by
    rw [EcoEpidemiologicalParams.stepBoundS3_def]
    have hexp : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [hexp, Real.Gamma_one_half_eq, rpow_two_eq_sq, div_pow, mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    dsimp only [example1Params]
    norm_num
    linarith
  have hs4 : (13 / 20 : ℝ) < example1Params.stepBoundS4 (1 / 2) := by
    rw [EcoEpidemiologicalParams.stepBoundS4_def]
    have hexp : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [hexp, Real.Gamma_one_half_eq]
    have hsub : (example1Params.mu - example1Params.lam * example1Params.K : ℝ) = 2 / 25 := by
      norm_num [example1Params]
    rw [hsub, rpow_two_eq_sq, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num
    linarith
  have hs_min :
      (13 / 20 : ℝ) <
        min (example1Params.stepBoundS2 (1 / 2))
          (min (example1Params.stepBoundS3 (1 / 2)) (example1Params.stepBoundS4 (1 / 2))) :=
    lt_min hs2 (lt_min hs3 hs4)
  obtain ⟨hsink, hasymp⟩ :=
    axialEquilibrium_locallyAsymptoticallyStable hp half_mem_Ioc (by norm_num) hR0 hs_min
  have he0 := (trivialEquilibrium_unstable hp
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 13 / 20)).2.2.1
  exact ⟨hsink, hasymp, he0⟩

/-- On `example1Params` at $\alpha = \frac{1}{2}$ and $s = \frac{19}{20} = 0.95 > s_3$,
$E_1$ loses spectral sink stability. -/
theorem example1Params_axialEquilibrium_not_sink_large_step :
    ¬ IsEcoSink example1Params (1 / 2) (19 / 20) example1Params.axialEquilibrium := by
  obtain ⟨hp, _, _⟩ := example1Params_isPositive_and_R0
  rw [isEcoSink_axialEquilibrium_iff hp (by norm_num) (by norm_num)]
  rintro ⟨_, hmin⟩
  have hs3_lt : example1Params.stepBoundS3 (1 / 2) < 19 / 20 := by
    rw [EcoEpidemiologicalParams.stepBoundS3_def]
    have hexp : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [hexp, Real.Gamma_one_half_eq, rpow_two_eq_sq, div_pow, mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    dsimp only [example1Params]
    norm_num
    linarith [Real.pi_lt_d2]
  have hle : min (example1Params.stepBoundS2 (1 / 2))
      (min (example1Params.stepBoundS3 (1 / 2)) (example1Params.stepBoundS4 (1 / 2))) ≤
      example1Params.stepBoundS3 (1 / 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  linarith [hmin.trans_le hle]

/-! ### 4. Table 3.1 (`E_2` planar predator-free benchmark and Errata 2 counterexample) -/

/-- Parameter set from Section 3, Table 3.1 ($E_2$ column):
$(r, K, a, \lambda, m, \mu, \theta, d) = (2, 200, 15, \frac{3}{200}, \frac{13}{25}, \frac{7}{25},
\frac{2}{25}, \frac{9}{100})$ with $\theta = 0.08 \in (0, 1)$. -/
noncomputable def table31E2Params : EcoEpidemiologicalParams where
  r := 2
  K := 200
  a := 15
  lam := 3 / 200
  m := 13 / 25
  mu := 7 / 25
  theta := 2 / 25
  d := 9 / 100

/-- `Papers.arxiv_2104_06610.table31E2Params` satisfies all biological positivity conditions,
$0 < \theta < 1$,
$R_0 = \frac{75}{7} > 1$, and $d_1 = \frac{2176}{32825} < d$. -/
theorem table31E2Params_thresholds :
    table31E2Params.IsPositive ∧
      table31E2Params.theta ∈ Ioo 0 1 ∧
      1 < table31E2Params.basicReproductionNumber ∧
      table31E2Params.dThreshold < table31E2Params.d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [EcoEpidemiologicalParams.isPositive_iff]
    norm_num [table31E2Params]
  · simp only [mem_Ioo, table31E2Params]; norm_num
  · rw [EcoEpidemiologicalParams.basicReproductionNumber_def]
    norm_num [table31E2Params]
  · rw [EcoEpidemiologicalParams.dThreshold_def]
    norm_num [table31E2Params]

/-- **Intended-domain witness for repaired $E_2$ stability**: on `table31E2Params` at
$\alpha = \frac{1}{2}$ and $s = \frac{1}{25} = 0.04$, all hypotheses of
`planarEquilibrium_locallyAsymptoticallyStable_repaired` hold jointly ($s < \min(s_5, s_6)$ and
flip margin $> 0$), so $E_2 = \left(\frac{56}{3}, \frac{1088}{15}, 0\right)$ is both a spectral sink
and discrete-time locally asymptotically stable. -/
theorem table31E2Params_planarEquilibrium_stable_small_step :
    IsEcoSink table31E2Params (1 / 2) (1 / 25) table31E2Params.planarEquilibrium ∧
      IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap table31E2Params (1 / 2) (1 / 25))
        table31E2Params.planarEquilibrium := by
  obtain ⟨hp, _, hR0, hd⟩ := table31E2Params_thresholds
  have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
  have hexp2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hs5 : (1 / 25 : ℝ) < table31E2Params.stepBoundS5 (1 / 2) := by
    rw [EcoEpidemiologicalParams.stepBoundS5_def, hexp2, half_mul_gamma_one_half]
    have hden : table31E2Params.lam * table31E2Params.K - table31E2Params.mu = 68 / 25 := by
      norm_num [table31E2Params]
    rw [hden, rpow_two_eq_sq, div_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num
    linarith
  have hs6 : (1 / 25 : ℝ) < table31E2Params.stepBoundS6 (1 / 2) := by
    rw [EcoEpidemiologicalParams.stepBoundS6_def, hexp2, Real.Gamma_one_half_eq]
    have hden : table31E2Params.d - table31E2Params.dThreshold = 3113 / 131300 := by
      rw [EcoEpidemiologicalParams.dThreshold_def]
      norm_num [table31E2Params]
    rw [hden, rpow_two_eq_sq, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num
    linarith
  have hflip :
      0 < 4 - 2 * fractionalStepWeight (1 / 2) (1 / 25) *
          (table31E2Params.r * table31E2Params.mu / (table31E2Params.lam * table31E2Params.K)) +
        (fractionalStepWeight (1 / 2) (1 / 25)) ^ 2 *
          (table31E2Params.r * table31E2Params.mu *
            (table31E2Params.lam * table31E2Params.K - table31E2Params.mu) /
              (table31E2Params.lam * table31E2Params.K)) := by
    have hsqrt_lt : fractionalStepWeight (1 / 2) (1 / 25) < 1 := by
      rw [fractionalStepWeight_one_half]
      have hsqrt_s : √(1 / 25 : ℝ) = 1 / 5 := by
        rw [show (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt_s, div_lt_one (Real.sqrt_pos.mpr Real.pi_pos)]
      have h1 : (2 * (1 / 5) : ℝ) < 1 := by norm_num
      have h2 : (1 : ℝ) < √π := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      linarith
    have hc : table31E2Params.r * table31E2Params.mu /
        (table31E2Params.lam * table31E2Params.K) = 14 / 75 := by
      norm_num [table31E2Params]
    have hb : table31E2Params.r * table31E2Params.mu *
        (table31E2Params.lam * table31E2Params.K - table31E2Params.mu) /
          (table31E2Params.lam * table31E2Params.K) = 952 / 1875 := by
      norm_num [table31E2Params]
    have hw_pos : 0 < fractionalStepWeight (1 / 2) (1 / 25) :=
      fractionalStepWeight_pos (by norm_num) (by norm_num)
    rw [hc, hb]
    nlinarith [sq_nonneg (fractionalStepWeight (1 / 2) (1 / 25))]
  exact planarEquilibrium_locallyAsymptoticallyStable_repaired hp half_mem_Ioc (by norm_num)
    hR0 hd (lt_min hs5 hs6) hflip

/-- **Counterexample to the printed planar step-size bound $s_5 < s < \min(s_6, s_7)$**:
on the Table 3.1 benchmark `table31E2Params` (with all parameters strictly positive and
$0 < \theta = 0.08 < 1$), at $\alpha = \frac{1}{2} \in (0, 1]$ and $s = 1$, every hypothesis of
the printed statement holds ($R_0 > 1$, $d > d_1$, and $s_5 < s < \min(s_6, s_7)$), yet $E_2$ is:
1. not a spectral sink (`¬ IsEcoSink`),
2. not Schur stable (`¬ IsSchurStable`),
3. not discrete-time Lyapunov stable relative to `ecoNonnegOrthant`,
4. not discrete-time Lyapunov stable (`¬ IsDiscreteLyapunovStable`), and
5. not discrete-time locally asymptotically stable (`¬ IsDiscreteLocallyAsymptoticallyStable`). -/
theorem table31E2Params_planarEquilibrium_printed_condition_counterexample :
    table31E2Params.IsPositive ∧
      table31E2Params.theta ∈ Ioo 0 1 ∧
      (1 / 2 : ℝ) ∈ Ioc 0 1 ∧
      1 < table31E2Params.basicReproductionNumber ∧
      table31E2Params.dThreshold < table31E2Params.d ∧
      table31E2Params.stepBoundS5 (1 / 2) < 1 ∧
      (1 : ℝ) < min (table31E2Params.stepBoundS6 (1 / 2)) (table31E2Params.stepBoundS7 (1 / 2)) ∧
      ¬ IsEcoSink table31E2Params (1 / 2) 1 table31E2Params.planarEquilibrium ∧
      ¬ (ecoJacobian table31E2Params (1 / 2) 1 table31E2Params.planarEquilibrium).IsSchurStable ∧
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap table31E2Params (1 / 2) 1)
          ecoNonnegOrthant table31E2Params.planarEquilibrium ∧
      ¬ IsDiscreteLyapunovStable (ecoDiscreteMap table31E2Params (1 / 2) 1)
          table31E2Params.planarEquilibrium ∧
      ¬ IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap table31E2Params (1 / 2) 1)
          table31E2Params.planarEquilibrium := by
  obtain ⟨hp, htheta_mem, hR0, hd⟩ := table31E2Params_thresholds
  have hpi_gt : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hexp2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hs5_lt : table31E2Params.stepBoundS5 (1 / 2) < 1 := by
    rw [EcoEpidemiologicalParams.stepBoundS5_def, hexp2, half_mul_gamma_one_half]
    have hden : table31E2Params.lam * table31E2Params.K - table31E2Params.mu = 68 / 25 := by
      norm_num [table31E2Params]
    rw [hden, rpow_two_eq_sq, div_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num
    linarith
  have hs6_gt : 1 < table31E2Params.stepBoundS6 (1 / 2) := by
    rw [EcoEpidemiologicalParams.stepBoundS6_def, hexp2, Real.Gamma_one_half_eq]
    have hden : table31E2Params.d - table31E2Params.dThreshold = 3113 / 131300 := by
      rw [EcoEpidemiologicalParams.dThreshold_def]
      norm_num [table31E2Params]
    rw [hden, rpow_two_eq_sq, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num
    linarith
  have hs7_gt : 1 < table31E2Params.stepBoundS7 (1 / 2) := by
    rw [EcoEpidemiologicalParams.stepBoundS7_def]
    have hexp1 : (1 : ℝ) / (2 * (1 / 2)) = 1 := by norm_num
    rw [hexp1, Real.rpow_one, half_mul_gamma_one_half, div_pow, Real.sq_sqrt Real.pi_pos.le]
    dsimp only [table31E2Params]
    norm_num
    linarith
  obtain ⟨hnot_sink, hnot_schur⟩ :=
    planarEquilibrium_not_isEcoSink_of_stepBoundS5_le hp (by norm_num) one_pos hR0 hs5_lt.le
  -- Nonlinear instability on ecoNonnegOrthant via the invariant 2D plane {Z = 0}
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun w ↦ projPlanar (ecoDiscreteMap table31E2Params (1 / 2) 1 (embedPlanar w))
  let wstar : Fin 2 → ℝ := projPlanar table31E2Params.planarEquilibrium
  have hembed_wstar : embedPlanar wstar = table31E2Params.planarEquilibrium := by
    ext i; fin_cases i <;> simp [embedPlanar, wstar, projPlanar]
  have hfix_g : g wstar = wstar := by
    dsimp only [g]
    rw [hembed_wstar, isFixedPt_planarEquilibrium hp (1 / 2) 1]
  obtain ⟨hx1_pos, hy1_pos⟩ := (planarEquilibrium_pos_iff hp).mpr hR0
  have hay_ne : table31E2Params.a + wstar 1 ≠ 0 :=
    (add_pos hp.a_pos hy1_pos).ne'
  have hg_fderiv :
      HasFDerivAt g
        (Matrix.mulVecLin
          (planarSubJacobian table31E2Params (1 / 2) 1 (embedPlanar wstar))).toContinuousLinearMap
        wstar :=
    hasFDerivAt_planarMap table31E2Params (1 / 2) 1 hay_ne
  rw [hembed_wstar] at hg_fderiv
  set M := planarSubJacobian table31E2Params (1 / 2) 1 table31E2Params.planarEquilibrium
  set h := fractionalStepWeight (1 / 2) 1
  have hh_pos : 0 < h := fractionalStepWeight_pos (by norm_num) one_pos
  have hh_sq : h ^ 2 = 4 / π := by
    simpa only [mul_one] using fractionalStepWeight_one_half_sq zero_le_one
  have hh_gt : 1 < h := by
    dsimp only [h]
    rw [fractionalStepWeight_one_half, Real.sqrt_one, mul_one,
      one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)]
    have h4 : √π < 2 := by
      rw [show (2 : ℝ) = √4 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith)
    exact h4
  have hh_lt : h < 6 / 5 := by
    dsimp only [h]
    rw [fractionalStepWeight_one_half, Real.sqrt_one, mul_one,
      div_lt_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    have hsq_pi : (5 / 3 : ℝ) < √π := by
      rw [show (5 / 3 : ℝ) = √(25 / 9) by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  have hx1_val : table31E2Params.planarEquilibrium 0 = 56 / 3 := by
    rw [EcoEpidemiologicalParams.planarEquilibrium_zero]
    norm_num [table31E2Params]
  have hy1_val : table31E2Params.planarEquilibrium 1 = 1088 / 15 := by
    rw [EcoEpidemiologicalParams.planarEquilibrium_one]
    norm_num [table31E2Params]
  have hM00 : M 0 0 = 1 - h * (14 / 75) := by
    change ecoJacobian table31E2Params (1 / 2) 1 table31E2Params.planarEquilibrium 0 0 = _
    rw [ecoJacobian_zero_zero, hx1_val, hy1_val]
    have hval :
        table31E2Params.r * (1 - (2 * (56 / 3 : ℝ) + 1088 / 15) / table31E2Params.K) -
          table31E2Params.lam * (1088 / 15) = -(14 / 75) := by
      norm_num [table31E2Params]
    rw [hval]
    dsimp only [h]
    ring
  have hM01 : M 0 1 = -h * (7 / 15) := by
    change ecoJacobian table31E2Params (1 / 2) 1 table31E2Params.planarEquilibrium 0 1 = _
    rw [ecoJacobian_zero_one, hx1_val]
    have hval : (56 / 3 : ℝ) *
        (table31E2Params.lam + table31E2Params.r / table31E2Params.K) = 7 / 15 := by
      norm_num [table31E2Params]
    rw [hval]
  have hM10 : M 1 0 = h * (136 / 125) := by
    change ecoJacobian table31E2Params (1 / 2) 1 table31E2Params.planarEquilibrium 1 0 = _
    rw [ecoJacobian_one_zero, hy1_val]
    have hval : table31E2Params.lam * (1088 / 15 : ℝ) = 136 / 125 := by
      norm_num [table31E2Params]
    calc fractionalStepWeight (1 / 2) 1 * table31E2Params.lam * (1088 / 15)
        = fractionalStepWeight (1 / 2) 1 * (table31E2Params.lam * (1088 / 15)) := by ring
      _ = h * (136 / 125) := by rw [hval]
  have hM11 : M 1 1 = 1 := ecoJacobian_planarEquilibrium_one_one hp (1 / 2) 1
  have hM_tr : M.trace = 2 - h * (14 / 75) := by
    rw [Matrix.trace_fin_two, hM00, hM11]; ring
  have hM_det : M.det = 1 - h * (14 / 75) + h ^ 2 * (952 / 1875) := by
    rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]; ring
  have hdet_gt_one : 1 < M.det := by
    rw [hM_det, hh_sq]
    have hdiv_gt : (6 / 5 : ℝ) < 4 / π := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    nlinarith
  have hp1_M : 0 < 1 - M.trace + M.det := by
    rw [hM_tr, hM_det]; nlinarith [sq_pos_of_pos hh_pos]
  have hpm1_M : 0 < 1 + M.trace + M.det := by
    rw [hM_tr, hM_det]; nlinarith [sq_pos_of_pos hh_pos]
  obtain ⟨hM_unit, hMinv_schur⟩ := inv_isSchurStable_fin_two_of_det_gt_one hdet_gt_one hp1_M hpm1_M
  let S₂ : Set (Fin 2 → ℝ) := {w | 0 ≤ w 0 ∧ 0 ≤ w 1}
  have hwstar0_pos : 0 < wstar 0 := hx1_pos
  have hwstar1_pos : 0 < wstar 1 := hy1_pos
  have hS₂_pert : ∀ δ > 0, ∃ w ∈ S₂, w ≠ wstar ∧ ‖w - wstar‖ < δ := fun δ hδ ↦ by
    let w : Fin 2 → ℝ := fun | 0 => wstar 0 + δ / 2 | 1 => wstar 1
    have hw_mem : w ∈ S₂ := ⟨by change 0 ≤ wstar 0 + δ / 2; linarith, hwstar1_pos.le⟩
    have hw_ne : w ≠ wstar := fun heq ↦ by
      have h0 : wstar 0 + δ / 2 = wstar 0 := congr_fun heq 0
      linarith
    have hw_norm : ‖w - wstar‖ < δ := by
      have hle : ‖w - wstar‖ ≤ δ / 2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
          fin_cases j
          · change |(wstar 0 + δ / 2) - wstar 0| ≤ δ / 2
            rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          · change |wstar 1 - wstar 1| ≤ δ / 2
            simp [le_of_lt (half_pos hδ)]
      linarith
    exact ⟨w, hw_mem, hw_ne, hw_norm⟩
  have hnot_lyap_2d : ¬ IsDiscreteLyapunovStableIn g S₂ wstar :=
    not_isDiscreteLyapunovStableIn_of_inv_isSchurStable hfix_g hg_fderiv hM_unit hMinv_schur
      hS₂_pert
  have hnot_lyap_orthant :
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap table31E2Params (1 / 2) 1)
          ecoNonnegOrthant table31E2Params.planarEquilibrium := by
    intro hstab3
    apply hnot_lyap_2d
    rw [isDiscreteLyapunovStableIn_iff_norm] at hstab3 ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab3 ε hε
    refine ⟨δ, hδ_pos, fun w hw hwnorm n ↦ ?_⟩
    have hw_mem3 : embedPlanar w ∈ ecoNonnegOrthant := fun i ↦ by
      fin_cases i
      · exact hw.1
      · exact hw.2
      · exact le_rfl
    have hnorm3 : ‖embedPlanar w - table31E2Params.planarEquilibrium‖ < δ := by
      rwa [← hembed_wstar, norm_embedPlanar_sub]
    have horb3 := hδ (embedPlanar w) hw_mem3 hnorm3 n
    rwa [iterate_ecoDiscreteMap_embedPlanar, ← hembed_wstar, norm_embedPlanar_sub] at horb3
  have hnot_lyap :
      ¬ IsDiscreteLyapunovStable (ecoDiscreteMap table31E2Params (1 / 2) 1)
          table31E2Params.planarEquilibrium :=
    fun h ↦ hnot_lyap_orthant (h.isDiscreteLyapunovStableIn _)
  have hnot_asymp :
      ¬ IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap table31E2Params (1 / 2) 1)
          table31E2Params.planarEquilibrium :=
    fun h ↦ hnot_lyap h.isDiscreteLyapunovStable
  exact ⟨hp, htheta_mem, half_mem_Ioc, hR0, hd, hs5_lt, lt_min hs6_gt hs7_gt,
    hnot_sink, hnot_schur, hnot_lyap_orthant, hnot_lyap, hnot_asymp⟩

/-! ### 5. Example 2 (`E^*` coexistence benchmark, Errata 1 & 3 witnesses) -/

/-- Parameter set from Section 3, Example 2 and Table 3.2:
$(r, K, a, \lambda, m, \mu, \theta, d) = (15, 40, 16, \frac{3}{500}, \frac{29}{2},
\frac{19}{10000}, \frac{111}{10}, 6)$. -/
noncomputable def example2Params : EcoEpidemiologicalParams where
  r := 15
  K := 40
  a := 16
  lam := 3 / 500
  m := 29 / 2
  mu := 19 / 10000
  theta := 111 / 10
  d := 6

/-- Exact thresholds and positive coexistence coordinates
$E^* = \left(\frac{8872}{425}, \frac{320}{17}, \frac{7758826}{26190625}\right)$ on
`example2Params`. -/
theorem example2Params_equilibria_and_routhHurwitz :
    example2Params.IsPositive ∧
      1 < example2Params.basicReproductionNumber ∧
      example2Params.thetaThreshold < example2Params.theta ∧
      example2Params.d < example2Params.dThreshold ∧
      example2Params.interiorEquilibrium 0 = 8872 / 425 ∧
      example2Params.interiorEquilibrium 1 = 320 / 17 ∧
      example2Params.interiorEquilibrium 2 = 7758826 / 26190625 ∧
      example2Params.interiorEquilibrium ∈ ecoPositiveOctant ∧
      0 < interiorContinuousC1 example2Params ∧
      0 < interiorContinuousC1 example2Params * interiorContinuousC2 example2Params -
            interiorContinuousC3 example2Params := by
  have hp : example2Params.IsPositive := by
    rw [EcoEpidemiologicalParams.isPositive_iff]; norm_num [example2Params]
  have hR0 : 1 < example2Params.basicReproductionNumber := by
    rw [EcoEpidemiologicalParams.basicReproductionNumber_def]; norm_num [example2Params]
  have htheta : example2Params.thetaThreshold < example2Params.theta := by
    rw [EcoEpidemiologicalParams.thetaThreshold_def]; norm_num [example2Params]
  have hd : example2Params.d < example2Params.dThreshold :=
    (d_lt_dThreshold_iff_thetaThreshold_lt hp hR0).mpr htheta
  have hy : example2Params.interiorEquilibrium 1 = 320 / 17 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_one]; norm_num [example2Params]
  have hx : example2Params.interiorEquilibrium 0 = 8872 / 425 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_zero, hy]; norm_num [example2Params]
  have hz : example2Params.interiorEquilibrium 2 = 7758826 / 26190625 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_two, hx, hy]; norm_num [example2Params]
  have hpos := (interiorEquilibrium_mem_ecoPositiveOctant_iff hp).mpr ⟨hR0, htheta⟩
  have hc1 : 0 < interiorContinuousC1 example2Params := by
    rw [interiorContinuousC1_def, hx, hy, hz]; norm_num [example2Params]
  have hrh :
      0 < interiorContinuousC1 example2Params * interiorContinuousC2 example2Params -
            interiorContinuousC3 example2Params := by
    rw [interiorContinuousC1_def, interiorContinuousC2_def, interiorContinuousC3_def, hx, hy, hz]
    norm_num [example2Params]
  exact ⟨hp, hR0, htheta, hd, hx, hy, hz, hpos, hc1, hrh⟩

/-- **Intended-domain coexistence and boundary-instability witness (`example2Params`,
$\alpha = 4/5$)**: on `example2Params` at $\alpha = \frac{4}{5} = 0.8 \in (0, 1]$, there exists a
strictly positive Jury step-size threshold $s_9 > 0$ such that for every
$s \in (0, \min(s_8, s_9))$:
1. $E^*$ is both a spectral sink and discrete-time locally asymptotically stable, while
2. $E_0$, $E_1$ ($R_0 > 1$), and $E_2$ ($d < d_1$) are all Lyapunov unstable relative to
   `ecoPositiveOctant`. -/
theorem example2Params_coexistence_and_instability :
    ∃ s9 > 0, (0 < min (example2Params.stepBoundS8 (4 / 5)) s9) ∧
      ∀ s ∈ Ioo 0 (min (example2Params.stepBoundS8 (4 / 5)) s9),
        IsEcoSink example2Params (4 / 5) s example2Params.interiorEquilibrium ∧
        IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap example2Params (4 / 5) s)
          example2Params.interiorEquilibrium ∧
        ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap example2Params (4 / 5) s)
          ecoPositiveOctant example2Params.trivialEquilibrium ∧
        ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap example2Params (4 / 5) s)
          ecoPositiveOctant example2Params.axialEquilibrium ∧
        ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap example2Params (4 / 5) s)
          ecoPositiveOctant example2Params.planarEquilibrium := by
  obtain ⟨hp, hR0, htheta, hd, _, _, _, hpos, hc1, hrh⟩ :=
    example2Params_equilibria_and_routhHurwitz
  have hα : (4 / 5 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  obtain ⟨s9, hs9_pos, hs9_spec⟩ :=
    exists_stepBoundS9_of_routhHurwitz hp hR0 htheta hc1 hrh hα.1
  have hs8_pos : 0 < example2Params.stepBoundS8 (4 / 5) := by
    rw [EcoEpidemiologicalParams.stepBoundS8_def]
    have hx_pos := hpos 0
    have hr_pos := hp.r_pos
    have hK_pos := hp.K_pos
    have hgam_pos : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos hα.1
    exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨s9, hs9_pos, lt_min hs8_pos hs9_pos, fun s hs ↦ ?_⟩
  obtain ⟨hsink, hasymp⟩ :=
    interiorEquilibrium_locallyAsymptoticallyStable hp hα hR0 htheta hs9_spec hs
  have he0 := (trivialEquilibrium_unstable hp hα.1 hs.1).2.2.1
  have he1 := (axialEquilibrium_unstable_of_one_lt_R0 hp hα hs.1 hR0).2.2.1
  have he2 := (planarEquilibrium_unstable_of_d_lt_d1 hp hα hs.1 hR0 hd).2.2.1
  exact ⟨hsink, hasymp, he0, he1, he2⟩

/-- **Counterexample to the literal printed $(a + X_n)$ denominator on `example2Params`**:
for every $\alpha > 0$ and $s > 0$, $E^*$ is a fixed point of `ecoDiscreteMap example2Params α s`,
whereas `ecoDiscreteMapPrintedEq3 example2Params α s E^* ≠ E^*`. -/
theorem example2Params_interiorEquilibrium_not_isFixedPt_printedEq3 {α s : ℝ}
    (hα : 0 < α) (hs : 0 < s) :
    Function.IsFixedPt (ecoDiscreteMap example2Params α s) example2Params.interiorEquilibrium ∧
      ¬ Function.IsFixedPt (ecoDiscreteMapPrintedEq3 example2Params α s)
          example2Params.interiorEquilibrium := by
  obtain ⟨hp, hR0, htheta, _, hx, hy, hz, _, _, _⟩ :=
    example2Params_equilibria_and_routhHurwitz
  refine ⟨(interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta α s).2, fun hfix ↦ ?_⟩
  have h1 := congr_fun hfix 1
  simp only [ecoDiscreteMapPrintedEq3_one, hx, hy, hz] at h1
  have hw_ne : fractionalStepWeight α s ≠ 0 := (fractionalStepWeight_pos hα hs).ne'
  have hdiff :
      example2Params.lam * (320 / 17 : ℝ) * (8872 / 425) -
        example2Params.m * (320 / 17) * (7758826 / 26190625) /
          (example2Params.a + 8872 / 425) -
        example2Params.mu * (320 / 17) ≠ 0 := by
    norm_num [example2Params]
  have hmul0 :
      fractionalStepWeight α s *
        (example2Params.lam * (320 / 17 : ℝ) * (8872 / 425) -
          example2Params.m * (320 / 17) * (7758826 / 26190625) /
            (example2Params.a + 8872 / 425) -
          example2Params.mu * (320 / 17)) = 0 := by linarith
  exact (mul_eq_zero.mp hmul0).elim hw_ne hdiff

/-- **Verification of the $A_3 = -\det(J(E^*))$ sign on `example2Params`
($\alpha = 1, s = 1/20$)**: at $\alpha = 1, s = \frac{1}{20}$, $A_3 < 0$,
$\det(J(E^*)) = -A_3 > 0$, $p(1) > 0$, and replacing $A_3$ by $+ \det(J(E^*))$ (omitting the outer
minus sign) flips $A_3$ to a distinct positive value. -/
theorem example2Params_interiorCharpolyA3_neg_and_printed_sign_mismatch :
    interiorCharpolyA3 example2Params 1 (1 / 20) < 0 ∧
      0 < (ecoJacobian example2Params 1 (1 / 20) example2Params.interiorEquilibrium).det ∧
      interiorCharpolyA3 example2Params 1 (1 / 20) ≠
        (ecoJacobian example2Params 1 (1 / 20) example2Params.interiorEquilibrium).det ∧
      0 < 1 + interiorCharpolyA1 example2Params 1 (1 / 20) +
            interiorCharpolyA2 example2Params 1 (1 / 20) +
            interiorCharpolyA3 example2Params 1 (1 / 20) := by
  obtain ⟨hp, hR0, htheta, _, hx, hy, hz, _, _, _⟩ :=
    example2Params_equilibria_and_routhHurwitz
  have hA3_val : interiorCharpolyA3 example2Params 1 (1 / 20) < 0 := by
    rw [interiorCharpolyA3_eq hp hR0 htheta 1 (1 / 20), fractionalStepWeight_one, hx, hy, hz]
    norm_num [example2Params]
  have hdet_pos :
      0 < (ecoJacobian example2Params 1 (1 / 20) example2Params.interiorEquilibrium).det := by
    have heq := interiorCharpolyA3_def example2Params 1 (1 / 20)
    linarith
  have hne :
      interiorCharpolyA3 example2Params 1 (1 / 20) ≠
        (ecoJacobian example2Params 1 (1 / 20) example2Params.interiorEquilibrium).det := by
    linarith
  have hp1 := interiorCharpoly_eval_one_pos hp hR0 htheta one_pos
    (by norm_num : (0 : ℝ) < 1 / 20)
  exact ⟨hA3_val, hdet_pos, hne, hp1⟩

/-! ### 6. Example 3 (`E^*` chaotic continuous-parameter benchmark) -/

/-- Parameter set from Section 3, Example 3 and Table 3.3:
$(r, K, a, \lambda, m, \mu, \theta, d) = (22, 300, 15, \frac{3}{50}, \frac{31}{2}, \frac{23}{10},
10, \frac{83}{10})$. -/
noncomputable def example3Params : EcoEpidemiologicalParams where
  r := 22
  K := 300
  a := 15
  lam := 3 / 50
  m := 31 / 2
  mu := 23 / 10
  theta := 10
  d := 83 / 10

/-- On `example3Params` at $\alpha = \frac{17}{20} = 0.85$, $E^* = \left(\frac{31200}{187},
\frac{1245}{17}, \frac{4325700}{98549}\right) \in \mathrm{int}(\mathbb{R}^3_+)$ satisfies
$R_0 > 1$, $\theta > \theta_1$, $c_1 > 0$, $c_1 c_2 - c_3 > 0$, and there exists $s_9 > 0$ such
that $E^*$ is locally asymptotically stable for every $s \in (0, \min(s_8, s_9))$. -/
theorem example3Params_coexistence_stability :
    example3Params.IsPositive ∧
      example3Params.interiorEquilibrium 0 = 31200 / 187 ∧
      example3Params.interiorEquilibrium 1 = 1245 / 17 ∧
      example3Params.interiorEquilibrium 2 = 4325700 / 98549 ∧
      ∃ s9 > 0, (0 < min (example3Params.stepBoundS8 (17 / 20)) s9) ∧
        ∀ s ∈ Ioo 0 (min (example3Params.stepBoundS8 (17 / 20)) s9),
          IsEcoSink example3Params (17 / 20) s example3Params.interiorEquilibrium ∧
          IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap example3Params (17 / 20) s)
            example3Params.interiorEquilibrium := by
  have hp : example3Params.IsPositive := by
    rw [EcoEpidemiologicalParams.isPositive_iff]; norm_num [example3Params]
  have hR0 : 1 < example3Params.basicReproductionNumber := by
    rw [EcoEpidemiologicalParams.basicReproductionNumber_def]; norm_num [example3Params]
  have htheta : example3Params.thetaThreshold < example3Params.theta := by
    rw [EcoEpidemiologicalParams.thetaThreshold_def]; norm_num [example3Params]
  have hy : example3Params.interiorEquilibrium 1 = 1245 / 17 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_one]; norm_num [example3Params]
  have hx : example3Params.interiorEquilibrium 0 = 31200 / 187 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_zero, hy]; norm_num [example3Params]
  have hz : example3Params.interiorEquilibrium 2 = 4325700 / 98549 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_two, hx, hy]; norm_num [example3Params]
  have hc1 : 0 < interiorContinuousC1 example3Params := by
    rw [interiorContinuousC1_def, hx, hy, hz]; norm_num [example3Params]
  have hrh :
      0 < interiorContinuousC1 example3Params * interiorContinuousC2 example3Params -
            interiorContinuousC3 example3Params := by
    rw [interiorContinuousC1_def, interiorContinuousC2_def, interiorContinuousC3_def, hx, hy, hz]
    norm_num [example3Params]
  have hα : (17 / 20 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  obtain ⟨s9, hs9_pos, hs9_spec⟩ :=
    exists_stepBoundS9_of_routhHurwitz hp hR0 htheta hc1 hrh hα.1
  have hs8_pos : 0 < example3Params.stepBoundS8 (17 / 20) := by
    rw [EcoEpidemiologicalParams.stepBoundS8_def, hx]
    have hgam_pos : 0 < Real.Gamma (17 / 20) := Real.Gamma_pos_of_pos hα.1
    dsimp only [example3Params]
    exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨hp, hx, hy, hz, s9, hs9_pos, lt_min hs8_pos hs9_pos, fun s hs ↦
    interiorEquilibrium_locallyAsymptoticallyStable hp hα hR0 htheta hs9_spec hs⟩

/-! ### 7. Sub-unit conversion benchmark ($0 < \theta = 3/4 < 1$, $E^* = (3, 2, 6)$) -/

/-- Coexistence benchmark satisfying the strict sub-unit reproductive conversion constraint
$0 < \theta = \frac{3}{4} < 1$:
$(r, K, a, \lambda, m, \mu, \theta, d) = (2, 10, 4, \frac{1}{2}, 1, \frac{1}{2}, \frac{3}{4},
\frac{1}{4})$, with integer coexistence equilibrium $E^* = (3, 2, 6)$. -/
noncomputable def subunitThetaParams : EcoEpidemiologicalParams where
  r := 2
  K := 10
  a := 4
  lam := 1 / 2
  m := 1
  mu := 1 / 2
  theta := 3 / 4
  d := 1 / 4

/-- On `subunitThetaParams`, all eight parameters are positive, $0 < \theta = \frac{3}{4} < 1$,
$R_0 = 10 > 1$, $\theta_1 = \frac{23}{36} < \theta$, $E^* = (3, 2, 6) \in
\mathrm{int}(\mathbb{R}^3_+)$, and for every $\alpha \in (0, 1]$ there exists $s_9 > 0$ such that
$E^*$ is locally asymptotically stable on $(0, \min(s_8, s_9))$. -/
theorem subunitThetaParams_coexistence_stability {α : ℝ} (hα : α ∈ Ioc 0 1) :
    subunitThetaParams.IsPositive ∧
      subunitThetaParams.theta ∈ Ioo 0 1 ∧
      subunitThetaParams.interiorEquilibrium 0 = 3 ∧
      subunitThetaParams.interiorEquilibrium 1 = 2 ∧
      subunitThetaParams.interiorEquilibrium 2 = 6 ∧
      ∃ s9 > 0, (0 < min (subunitThetaParams.stepBoundS8 α) s9) ∧
        ∀ s ∈ Ioo 0 (min (subunitThetaParams.stepBoundS8 α) s9),
          IsEcoSink subunitThetaParams α s subunitThetaParams.interiorEquilibrium ∧
          IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap subunitThetaParams α s)
            subunitThetaParams.interiorEquilibrium := by
  have hp : subunitThetaParams.IsPositive := by
    rw [EcoEpidemiologicalParams.isPositive_iff]; norm_num [subunitThetaParams]
  have htheta_sub : subunitThetaParams.theta ∈ Ioo 0 1 := by
    simp only [mem_Ioo, subunitThetaParams]; norm_num
  have hR0 : 1 < subunitThetaParams.basicReproductionNumber := by
    rw [EcoEpidemiologicalParams.basicReproductionNumber_def]; norm_num [subunitThetaParams]
  have htheta : subunitThetaParams.thetaThreshold < subunitThetaParams.theta := by
    rw [EcoEpidemiologicalParams.thetaThreshold_def]; norm_num [subunitThetaParams]
  have hy : subunitThetaParams.interiorEquilibrium 1 = 2 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_one]; norm_num [subunitThetaParams]
  have hx : subunitThetaParams.interiorEquilibrium 0 = 3 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_zero, hy]; norm_num [subunitThetaParams]
  have hz : subunitThetaParams.interiorEquilibrium 2 = 6 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_two, hx, hy]; norm_num [subunitThetaParams]
  have hc1 : 0 < interiorContinuousC1 subunitThetaParams := by
    rw [interiorContinuousC1_def, hx, hy, hz]; norm_num [subunitThetaParams]
  have hrh :
      0 < interiorContinuousC1 subunitThetaParams * interiorContinuousC2 subunitThetaParams -
            interiorContinuousC3 subunitThetaParams := by
    rw [interiorContinuousC1_def, interiorContinuousC2_def, interiorContinuousC3_def, hx, hy, hz]
    norm_num [subunitThetaParams]
  obtain ⟨s9, hs9_pos, hs9_spec⟩ :=
    exists_stepBoundS9_of_routhHurwitz hp hR0 htheta hc1 hrh hα.1
  have hs8_pos : 0 < subunitThetaParams.stepBoundS8 α := by
    rw [EcoEpidemiologicalParams.stepBoundS8_def, hx]
    have hgam_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα.1
    have hα_pos := hα.1
    dsimp only [subunitThetaParams]
    exact Real.rpow_pos_of_pos (by positivity) _
  exact ⟨hp, htheta_sub, hx, hy, hz, s9, hs9_pos, lt_min hs8_pos hs9_pos, fun s hs ↦
    interiorEquilibrium_locallyAsymptoticallyStable hp hα hR0 htheta hs9_spec hs⟩

/-- **Sub-unit $\theta \in (0, 1)$ counterexample to the literal printed $(a + X_n)$ denominator**:
on `subunitThetaParams` (satisfying $p.\mathrm{IsPositive}$, $0 < \theta = \frac{3}{4} < 1$,
$R_0 = 10 > 1$, and $\theta > \theta_1 = \frac{23}{36}$), $E^* = (3, 2, 6)$ is a fixed point of
`ecoDiscreteMap subunitThetaParams α s` for all $\alpha, s$, yet fails to be a fixed point of
`ecoDiscreteMapPrintedEq3 subunitThetaParams α s` for every $\alpha > 0$ and $s > 0$. -/
theorem subunitThetaParams_interiorEquilibrium_not_isFixedPt_printedEq3 {α s : ℝ}
    (hα : 0 < α) (hs : 0 < s) :
    subunitThetaParams.IsPositive ∧
      subunitThetaParams.theta ∈ Ioo 0 1 ∧
      Function.IsFixedPt (ecoDiscreteMap subunitThetaParams α s)
        subunitThetaParams.interiorEquilibrium ∧
      ¬ Function.IsFixedPt (ecoDiscreteMapPrintedEq3 subunitThetaParams α s)
          subunitThetaParams.interiorEquilibrium := by
  have hp : subunitThetaParams.IsPositive := by
    rw [EcoEpidemiologicalParams.isPositive_iff]; norm_num [subunitThetaParams]
  have htheta_sub : subunitThetaParams.theta ∈ Ioo 0 1 := by
    simp only [mem_Ioo, subunitThetaParams]; norm_num
  have hR0 : 1 < subunitThetaParams.basicReproductionNumber := by
    rw [EcoEpidemiologicalParams.basicReproductionNumber_def]; norm_num [subunitThetaParams]
  have htheta : subunitThetaParams.thetaThreshold < subunitThetaParams.theta := by
    rw [EcoEpidemiologicalParams.thetaThreshold_def]; norm_num [subunitThetaParams]
  have hy : subunitThetaParams.interiorEquilibrium 1 = 2 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_one]; norm_num [subunitThetaParams]
  have hx : subunitThetaParams.interiorEquilibrium 0 = 3 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_zero, hy]; norm_num [subunitThetaParams]
  have hz : subunitThetaParams.interiorEquilibrium 2 = 6 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_two, hx, hy]; norm_num [subunitThetaParams]
  refine ⟨hp, htheta_sub, (interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta α s).2,
    fun hfix ↦ ?_⟩
  have h1 := congr_fun hfix 1
  simp only [ecoDiscreteMapPrintedEq3_one, hx, hy, hz] at h1
  have hw_ne : fractionalStepWeight α s ≠ 0 := (fractionalStepWeight_pos hα hs).ne'
  have hdiff :
      subunitThetaParams.lam * 2 * 3 -
        subunitThetaParams.m * 2 * 6 / (subunitThetaParams.a + 3) -
        subunitThetaParams.mu * 2 ≠ 0 := by
    norm_num [subunitThetaParams]
  have hmul0 :
      fractionalStepWeight α s *
        (subunitThetaParams.lam * 2 * 3 -
          subunitThetaParams.m * 2 * 6 / (subunitThetaParams.a + 3) -
          subunitThetaParams.mu * 2) = 0 := by linarith
  exact (mul_eq_zero.mp hmul0).elim hw_ne hdiff

end Papers.arxiv_2104_06610

end
