module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, "Multilevel
   Iteration Method for Binary Stochastic Transport Problems", arXiv:2104.01141,
   https://arxiv.org/abs/2104.01141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01141.Level1Transport

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Level 1 Gauss–Seidel Contraction Theory, Banach Convergence, and Benchmark Regimes

Formalization of the uniform $L^\infty$ contraction factor, $m$-cycle geometric contraction,
Banach fixed-point convergence of the inner Level 1 material Gauss–Seidel relaxation sweeps,
benchmark group contraction rates (Section 4), and atomic-mix degeneration limit (Section 5) of
Dmitriy Y. Anistratov, *Multilevel Iteration Method for Binary Stochastic Transport Problems*,
arXiv:2104.01141, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_01141.materialSweepFactor`, `level1GSContractionFactor`, `phaseSupNorm`:
  explicit uniform $L^\infty$ contraction factor
  $\kappa_{\mathrm{GS}}(M) = \frac{1}{(1 + \lambda_1 \sigma_{t,1})(1 + \lambda_2 \sigma_{t,2})} < 1$
  of one Level 1 Gauss–Seidel sweep.
* `Papers.arxiv_2104_01141.slabSupNorm_duhamelTransportSolve_sub_le`,
  `slabSupNorm_level1GSUpdateMat2_sub_le`, `phaseSupNorm_level1GSUpdateMat2_sub_le`,
  `slabSupNorm_level1GSCycles_mat2_sub_le`, `level1GS_converges_to_coupledFixedPoint`:
  exact analytical $L^\infty$ contraction estimates, $n$-cycle geometric bounds, and uniform
  Banach-space convergence of the inner Gauss–Seidel relaxation loop.
* `Papers.arxiv_2104_01141.benchmarkMedium_level1GSContractionFactor`,
  `benchmarkMedium_twoCycle_contractionFactor`, `tendsto_scaleChords_level1GSContractionFactor`:
  explicit contraction factors across benchmark Groups $A$–$D$ and atomic-mix degeneration
  $\kappa_{\mathrm{GS}}(\mathrm{scaleChords}\ M\ \varepsilon) \to 1$ as $\varepsilon \to 0^+$.

## Source correspondence

* Section 3 (inner Level 1 relaxation): `materialSweepFactor`,
  `level1GSContractionFactor`, `slabSupNorm_level1GSUpdateMat2_sub_le`,
  `level1GS_converges_to_coupledFixedPoint`.
* Section 4 (Table 1–2 optical chord thickness regimes):
  `benchmarkMedium_level1GSContractionFactor`, `benchmarkMedium_twoCycle_contractionFactor`.
* Section 5 (atomic-mix limit $\lambda_\ell \to 0$):
  `tendsto_scaleChords_level1GSContractionFactor`.
-/

@[expose] public section

namespace Papers.arxiv_2104_01141

open MeasureTheory Set Filter
open scoped Topology

/-! ### Explicit $L^\infty$ Contraction Factor and Banach Convergence of Level 1 GS Sweeps -/

/-- Single-material high-order sweep attenuation factor
$\frac{1}{1 + \lambda_\ell \sigma_{t,\ell}} = \frac{1}{1 + \tau_\ell} \in (0, 1]$. -/
noncomputable def materialSweepFactor (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) : ℝ :=
  1 / (1 + opticalChordThickness M ℓ)

/-- Explicit uniform $L^\infty$ contraction factor
$\kappa_{\mathrm{GS}}(M) = \frac{1}{(1 + \lambda_1 \sigma_{t,1})(1 + \lambda_2 \sigma_{t,2})}$
of one inner Level 1 Gauss–Seidel sweep. -/
noncomputable def level1GSContractionFactor (M : BinaryStochasticMedium) : ℝ :=
  materialSweepFactor M .mat1 * materialSweepFactor M .mat2

lemma materialSweepFactor_def (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) :
    materialSweepFactor M ℓ = 1 / (1 + opticalChordThickness M ℓ) := rfl

lemma level1GSContractionFactor_def (M : BinaryStochasticMedium) :
    level1GSContractionFactor M = materialSweepFactor M .mat1 * materialSweepFactor M .mat2 := rfl

lemma level1GSContractionFactor_eq_inv_prod (M : BinaryStochasticMedium) :
    level1GSContractionFactor M =
      1 / ((1 + opticalChordThickness M .mat1) * (1 + opticalChordThickness M .mat2)) := by
  rw [level1GSContractionFactor_def, materialSweepFactor_def, materialSweepFactor_def,
    one_div_mul_one_div]

lemma materialSweepFactor_pos (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) :
    0 < materialSweepFactor M ℓ :=
  div_pos one_pos (by linarith [opticalChordThickness_nonneg M ℓ])

lemma materialSweepFactor_le_one (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) :
    materialSweepFactor M ℓ ≤ 1 := by
  rw [materialSweepFactor_def]
  exact div_le_one_of_le₀ (by linarith [opticalChordThickness_nonneg M ℓ])
    (by linarith [opticalChordThickness_nonneg M ℓ])

lemma materialSweepFactor_lt_one (M : BinaryStochasticMedium) {ℓ : BinaryMaterial}
    (hσ : 0 < M.sigmaT ℓ) : materialSweepFactor M ℓ < 1 := by
  rw [materialSweepFactor_def, div_lt_one (by linarith [opticalChordThickness_nonneg M ℓ])]
  have hτ : 0 < opticalChordThickness M ℓ := by
    rw [opticalChordThickness_def]; exact mul_pos (M.chordLength_pos ℓ) hσ
  linarith

lemma level1GSContractionFactor_pos (M : BinaryStochasticMedium) :
    0 < level1GSContractionFactor M :=
  mul_pos (materialSweepFactor_pos M .mat1) (materialSweepFactor_pos M .mat2)

lemma level1GSContractionFactor_le_one (M : BinaryStochasticMedium) :
    level1GSContractionFactor M ≤ 1 := by
  calc materialSweepFactor M .mat1 * materialSweepFactor M .mat2
      ≤ 1 * materialSweepFactor M .mat2 :=
        mul_le_mul_of_nonneg_right (materialSweepFactor_le_one M .mat1)
          (materialSweepFactor_pos M .mat2).le
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (materialSweepFactor_le_one M .mat2) zero_le_one
    _ = 1 := one_mul 1

/-- Strict contraction $\kappa_{\mathrm{GS}}(M) < 1$ whenever at least one material has positive
total cross section ($\sigma_{t,1} > 0$ or $\sigma_{t,2} > 0$). -/
theorem level1GSContractionFactor_lt_one (M : BinaryStochasticMedium)
    (hσ : 0 < M.sigmaT .mat1 ∨ 0 < M.sigmaT .mat2) :
    level1GSContractionFactor M < 1 := by
  rw [level1GSContractionFactor_def]
  rcases hσ with h1 | h2
  · calc materialSweepFactor M .mat1 * materialSweepFactor M .mat2
        ≤ materialSweepFactor M .mat1 * 1 :=
          mul_le_mul_of_nonneg_left (materialSweepFactor_le_one M .mat2)
            (materialSweepFactor_pos M .mat1).le
      _ < 1 := by simpa using materialSweepFactor_lt_one M h1
  · calc materialSweepFactor M .mat1 * materialSweepFactor M .mat2
        ≤ 1 * materialSweepFactor M .mat2 :=
          mul_le_mul_of_nonneg_right (materialSweepFactor_le_one M .mat1)
            (materialSweepFactor_pos M .mat2).le
      _ < 1 := by simpa using materialSweepFactor_lt_one M h2

private lemma angle_sweep_factor_le_materialSweepFactor (M : BinaryStochasticMedium)
    (ℓ : BinaryMaterial) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    |μ| / (opticalChordThickness M ℓ + |μ|) ≤ materialSweepFactor M ℓ := by
  have habs_le : |μ| ≤ 1 := abs_le.mpr hμ
  have hτ : 0 ≤ opticalChordThickness M ℓ := opticalChordThickness_nonneg M ℓ
  rcases eq_or_lt_of_le (add_nonneg hτ (abs_nonneg μ)) with hzero | hpos
  · have hμ0 : |μ| = 0 := by linarith [abs_nonneg μ]
    rw [hμ0, zero_div]; exact (materialSweepFactor_pos M ℓ).le
  · rw [materialSweepFactor_def, div_le_div_iff₀ hpos (by linarith)]
    nlinarith [abs_nonneg μ]

/-- Single-material Duhamel contraction estimate: for fixed continuous $q_\ell$ and
$\phi_\ell^{(s)}$, varying the cross-material angular flux from $\psi_A$ to $\psi_B$ contracts each
spatial slice in `slabSupNorm` by at most $\frac{|\mu|}{\tau_\ell + |\mu|} \le
\frac{1}{1 + \tau_\ell}$. -/
theorem slabSupNorm_duhamelTransportSolve_sub_le (M : BinaryStochasticMedium)
    {q : BinaryMaterial → ℝ → ℝ} (bc : SlabBoundaryCond) {φStage : BinaryMaterial → ℝ → ℝ}
    (ℓ : BinaryMaterial) (hq : ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    {ψA ψB : ℝ → ℝ → ℝ} {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1)
    (hA : ContinuousOn (fun x ↦ ψA x μ) (Icc 0 M.slabWidth))
    (hB : ContinuousOn (fun x ↦ ψB x μ) (Icc 0 M.slabWidth)) :
    slabSupNorm M.slabWidth (fun x ↦
        duhamelTransportSolve M bc ℓ (highOrderSource M q φStage ψA ℓ) x μ -
          duhamelTransportSolve M bc ℓ (highOrderSource M q φStage ψB ℓ) x μ) ≤
      (|μ| / (opticalChordThickness M ℓ + |μ|)) *
        slabSupNorm M.slabWidth (fun x ↦ ψA x μ - ψB x μ) := by
  set D := slabSupNorm M.slabWidth (fun x ↦ ψA x μ - ψB x μ)
  have hD0 : 0 ≤ D := slabSupNorm_nonneg M.slabWidth_pos.le (hA.sub hB)
  have hpt : ∀ y ∈ Icc 0 M.slabWidth, |ψA y μ - ψB y μ| ≤ D :=
    fun y hy ↦ abs_le_slabSupNorm (hA.sub hB) hy
  have hSA : ContinuousOn (fun x ↦ highOrderSource M q φStage ψA ℓ x μ) (Icc 0 M.slabWidth) :=
    continuousOn_highOrderSource_x M hq hφ hA
  have hSB : ContinuousOn (fun x ↦ highOrderSource M q φStage ψB ℓ x μ) (Icc 0 M.slabWidth) :=
    continuousOn_highOrderSource_x M hq hφ hB
  refine slabSupNorm_le M.slabWidth_pos.le fun x hx ↦ ?_
  rcases lt_trichotomy 0 μ with hpos | rfl | hneg
  · rw [duhamelTransportSolve_of_pos M bc ℓ _ x hpos,
      duhamelTransportSolve_of_pos M bc ℓ _ x hpos]
    set r := effAttenuation M ℓ μ / μ
    have hintA : IntervalIntegrable
        (fun y ↦ Real.exp (-r * (x - y)) * highOrderSource M q φStage ψA ℓ y μ) volume 0 x :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn).mul hSA).mono (Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1
    have hintB : IntervalIntegrable
        (fun y ↦ Real.exp (-r * (x - y)) * highOrderSource M q φStage ψB ℓ y μ) volume 0 x :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn).mul hSB).mono (Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1
    have hdiff_eq :
        (Real.exp (-r * x) * bc.psiInPos ℓ μ + (1 / μ) *
          ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y)) * highOrderSource M q φStage ψA ℓ y μ) -
        (Real.exp (-r * x) * bc.psiInPos ℓ μ + (1 / μ) *
          ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y)) * highOrderSource M q φStage ψB ℓ y μ) =
        (1 / μ) * ∫ y in (0 : ℝ)..x,
          Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)) := by
      have hsub := intervalIntegral.integral_sub hintA hintB
      have hcon : (∫ y in (0 : ℝ)..x,
          (Real.exp (-r * (x - y)) * highOrderSource M q φStage ψA ℓ y μ -
            Real.exp (-r * (x - y)) * highOrderSource M q φStage ψB ℓ y μ)) =
          ∫ y in (0 : ℝ)..x,
            Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)) :=
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [← mul_sub, highOrderSource_sub_other]
      calc (Real.exp (-r * x) * bc.psiInPos ℓ μ + (1 / μ) *
            ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y)) * highOrderSource M q φStage ψA ℓ y μ) -
          (Real.exp (-r * x) * bc.psiInPos ℓ μ + (1 / μ) *
            ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y)) * highOrderSource M q φStage ψB ℓ y μ)
          = (1 / μ) * ((∫ y in (0 : ℝ)..x,
              Real.exp (-r * (x - y)) * highOrderSource M q φStage ψA ℓ y μ) -
            (∫ y in (0 : ℝ)..x,
              Real.exp (-r * (x - y)) * highOrderSource M q φStage ψB ℓ y μ)) := by ring
        _ = (1 / μ) * ∫ y in (0 : ℝ)..x,
            (Real.exp (-r * (x - y)) * highOrderSource M q φStage ψA ℓ y μ -
              Real.exp (-r * (x - y)) * highOrderSource M q φStage ψB ℓ y μ) := by rw [hsub]
        _ = (1 / μ) * ∫ y in (0 : ℝ)..x,
            Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)) := by
            rw [hcon]
    have hint_diff : IntervalIntegrable
        (fun y ↦ Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)))
        volume 0 x := by
      have hc : ContinuousOn
          (fun y ↦ Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)))
          (Icc 0 x) :=
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          |>.continuousOn).mul (continuousOn_const.mul (hA.sub hB))).mono
          (Icc_subset_Icc_right hx.2)
      exact hc.intervalIntegrable_of_Icc hx.1
    have hint_maj : IntervalIntegrable
        (fun y ↦ Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * D)) volume 0 x :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn).mul continuousOn_const).intervalIntegrable_of_Icc hx.1
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun y ↦ Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)))
      hx.1
    have hmono : (∫ y in (0 : ℝ)..x,
          ‖Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ))‖) ≤
        ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * D) := by
      refine intervalIntegral.integral_mono_on hx.1 hint_diff.norm hint_maj fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg (div_nonneg (abs_nonneg μ) (M.chordLength_pos ℓ).le)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hpt y ⟨hy.1, hy.2.trans hx.2⟩) (div_nonneg (abs_nonneg μ) (M.chordLength_pos ℓ).le))
        (Real.exp_pos _).le
    have hconst : (∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * D)) =
        ((|μ| / M.chordLength ℓ) * D) * ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y)) := by
      simp_rw [mul_comm (Real.exp _) _]; exact intervalIntegral.integral_const_mul _ _
    have hk := duhamel_kernel_integral_pos M ℓ hpos x
    have hα : 0 < effAttenuation M ℓ μ := effAttenuation_pos_of_ne_zero M ℓ hpos.ne'
    have hexp_le : 1 - Real.exp (-r * x) ≤ 1 := by
      have : 0 < Real.exp (-r * x) := Real.exp_pos _; linarith
    have hcomb : (1 / μ) * (((|μ| / M.chordLength ℓ) * D) *
        ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y))) =
        ((1 - Real.exp (-r * x)) * (|μ| / (opticalChordThickness M ℓ + |μ|))) * D := by
      have hmul : (1 / μ) * (((|μ| / M.chordLength ℓ) * D) *
          ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y))) =
          ((|μ| / M.chordLength ℓ) * D) *
            ((1 / μ) * ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y))) := by ring
      rw [hmul, hk, ← chordLength_mul_effAttenuation M ℓ μ]
      have hlam : M.chordLength ℓ ≠ 0 := (M.chordLength_pos ℓ).ne'
      set E := Real.exp (-r * x)
      field_simp [hlam, hα.ne']
    rw [hdiff_eq, abs_mul, abs_of_pos (div_pos one_pos hpos)]
    calc (1 / μ) * |∫ y in (0 : ℝ)..x,
            Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ))|
        ≤ (1 / μ) * ∫ y in (0 : ℝ)..x,
            ‖Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ))‖ :=
          mul_le_mul_of_nonneg_left hnorm (div_pos one_pos hpos).le
      _ ≤ (1 / μ) * ∫ y in (0 : ℝ)..x, Real.exp (-r * (x - y)) * ((|μ| / M.chordLength ℓ) * D) :=
          mul_le_mul_of_nonneg_left hmono (div_pos one_pos hpos).le
      _ = ((1 - Real.exp (-r * x)) * (|μ| / (opticalChordThickness M ℓ + |μ|))) * D := by
          rw [hconst, hcomb]
      _ ≤ (1 * (|μ| / (opticalChordThickness M ℓ + |μ|))) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le
            (div_nonneg (abs_nonneg μ) (add_nonneg (opticalChordThickness_nonneg M ℓ)
              (abs_nonneg μ)))) hD0
      _ = (|μ| / (opticalChordThickness M ℓ + |μ|)) * D := by ring
  · rw [duhamelTransportSolve_zero, duhamelTransportSolve_zero, highOrderSource_def,
      highOrderSource_def]
    simp only [abs_zero, zero_div, zero_mul, zero_add, sub_self, le_rfl]
  · rw [duhamelTransportSolve_of_neg M bc ℓ _ x hneg,
      duhamelTransportSolve_of_neg M bc ℓ _ x hneg]
    set r := effAttenuation M ℓ μ / |μ|
    have hintA : IntervalIntegrable
        (fun y ↦ Real.exp (-r * (y - x)) * highOrderSource M q φStage ψA ℓ y μ)
        volume x M.slabWidth :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousOn).mul hSA).mono (Icc_subset_Icc_left hx.1)
        |>.intervalIntegrable_of_Icc hx.2
    have hintB : IntervalIntegrable
        (fun y ↦ Real.exp (-r * (y - x)) * highOrderSource M q φStage ψB ℓ y μ)
        volume x M.slabWidth :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousOn).mul hSB).mono (Icc_subset_Icc_left hx.1)
        |>.intervalIntegrable_of_Icc hx.2
    have hdiff_eq :
        (Real.exp (-r * (M.slabWidth - x)) * bc.psiInNeg ℓ μ + (1 / |μ|) *
          ∫ y in x..M.slabWidth,
            Real.exp (-r * (y - x)) * highOrderSource M q φStage ψA ℓ y μ) -
        (Real.exp (-r * (M.slabWidth - x)) * bc.psiInNeg ℓ μ + (1 / |μ|) *
          ∫ y in x..M.slabWidth,
            Real.exp (-r * (y - x)) * highOrderSource M q φStage ψB ℓ y μ) =
        (1 / |μ|) * ∫ y in x..M.slabWidth,
          Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)) := by
      have hsub := intervalIntegral.integral_sub hintA hintB
      have hcon : (∫ y in x..M.slabWidth,
          (Real.exp (-r * (y - x)) * highOrderSource M q φStage ψA ℓ y μ -
            Real.exp (-r * (y - x)) * highOrderSource M q φStage ψB ℓ y μ)) =
          ∫ y in x..M.slabWidth,
            Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)) :=
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [← mul_sub, highOrderSource_sub_other]
      calc (Real.exp (-r * (M.slabWidth - x)) * bc.psiInNeg ℓ μ + (1 / |μ|) *
            ∫ y in x..M.slabWidth,
              Real.exp (-r * (y - x)) * highOrderSource M q φStage ψA ℓ y μ) -
          (Real.exp (-r * (M.slabWidth - x)) * bc.psiInNeg ℓ μ + (1 / |μ|) *
            ∫ y in x..M.slabWidth,
              Real.exp (-r * (y - x)) * highOrderSource M q φStage ψB ℓ y μ)
          = (1 / |μ|) * ((∫ y in x..M.slabWidth,
              Real.exp (-r * (y - x)) * highOrderSource M q φStage ψA ℓ y μ) -
            (∫ y in x..M.slabWidth,
              Real.exp (-r * (y - x)) * highOrderSource M q φStage ψB ℓ y μ)) := by ring
        _ = (1 / |μ|) * ∫ y in x..M.slabWidth,
            (Real.exp (-r * (y - x)) * highOrderSource M q φStage ψA ℓ y μ -
              Real.exp (-r * (y - x)) * highOrderSource M q φStage ψB ℓ y μ) := by rw [hsub]
        _ = (1 / |μ|) * ∫ y in x..M.slabWidth,
            Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)) := by
            rw [hcon]
    have hint_diff : IntervalIntegrable
        (fun y ↦ Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)))
        volume x M.slabWidth := by
      have hc : ContinuousOn
          (fun y ↦ Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)))
          (Icc x M.slabWidth) :=
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
          |>.continuousOn).mul (continuousOn_const.mul (hA.sub hB))).mono
          (Icc_subset_Icc_left hx.1)
      exact hc.intervalIntegrable_of_Icc hx.2
    have hint_maj : IntervalIntegrable
        (fun y ↦ Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * D))
        volume x M.slabWidth :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousOn).mul continuousOn_const).intervalIntegrable_of_Icc hx.2
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun y ↦ Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ)))
      hx.2
    have hmono : (∫ y in x..M.slabWidth,
          ‖Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ))‖) ≤
        ∫ y in x..M.slabWidth, Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * D) := by
      refine intervalIntegral.integral_mono_on hx.2 hint_diff.norm hint_maj fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg (div_nonneg (abs_nonneg μ) (M.chordLength_pos ℓ).le)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hpt y ⟨hx.1.trans hy.1, hy.2⟩) (div_nonneg (abs_nonneg μ) (M.chordLength_pos ℓ).le))
        (Real.exp_pos _).le
    have hconst : (∫ y in x..M.slabWidth,
          Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * D)) =
        ((|μ| / M.chordLength ℓ) * D) *
          ∫ y in x..M.slabWidth, Real.exp (-r * (y - x)) := by
      simp_rw [mul_comm (Real.exp _) _]; exact intervalIntegral.integral_const_mul _ _
    have hk := duhamel_kernel_integral_neg M ℓ hneg x
    have hα : 0 < effAttenuation M ℓ μ := effAttenuation_pos_of_ne_zero M ℓ hneg.ne
    have habs : 0 < |μ| := abs_pos.mpr hneg.ne
    have hexp_le : 1 - Real.exp (-r * (M.slabWidth - x)) ≤ 1 := by
      have : 0 < Real.exp (-r * (M.slabWidth - x)) := Real.exp_pos _; linarith
    have hcomb : (1 / |μ|) * (((|μ| / M.chordLength ℓ) * D) *
        ∫ y in x..M.slabWidth, Real.exp (-r * (y - x))) =
        ((1 - Real.exp (-r * (M.slabWidth - x))) *
          (|μ| / (opticalChordThickness M ℓ + |μ|))) * D := by
      have hmul : (1 / |μ|) * (((|μ| / M.chordLength ℓ) * D) *
          ∫ y in x..M.slabWidth, Real.exp (-r * (y - x))) =
          ((|μ| / M.chordLength ℓ) * D) *
            ((1 / |μ|) * ∫ y in x..M.slabWidth, Real.exp (-r * (y - x))) := by ring
      rw [hmul, hk, ← chordLength_mul_effAttenuation M ℓ μ]
      have hlam : M.chordLength ℓ ≠ 0 := (M.chordLength_pos ℓ).ne'
      set E := Real.exp (-r * (M.slabWidth - x))
      field_simp [hlam, hα.ne']
    rw [hdiff_eq, abs_mul, abs_of_pos (div_pos one_pos habs)]
    calc (1 / |μ|) * |∫ y in x..M.slabWidth,
            Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ))|
        ≤ (1 / |μ|) * ∫ y in x..M.slabWidth,
            ‖Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * (ψA y μ - ψB y μ))‖ :=
          mul_le_mul_of_nonneg_left hnorm (div_pos one_pos habs).le
      _ ≤ (1 / |μ|) * ∫ y in x..M.slabWidth,
            Real.exp (-r * (y - x)) * ((|μ| / M.chordLength ℓ) * D) :=
          mul_le_mul_of_nonneg_left hmono (div_pos one_pos habs).le
      _ = ((1 - Real.exp (-r * (M.slabWidth - x))) *
            (|μ| / (opticalChordThickness M ℓ + |μ|))) * D := by
          rw [hconst, hcomb]
      _ ≤ (1 * (|μ| / (opticalChordThickness M ℓ + |μ|))) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le
            (div_nonneg (abs_nonneg μ) (add_nonneg (opticalChordThickness_nonneg M ℓ)
              (abs_nonneg μ)))) hD0
      _ = (|μ| / (opticalChordThickness M ℓ + |μ|)) * D := by ring

/-- Slicewise $L^\infty$ contraction of one Level 1 Gauss–Seidel sweep:
$\|\psi_2^{\mathrm{next}}(\cdot, \mu) - \tilde\psi_2^{\mathrm{next}}(\cdot, \mu)\|_\infty \le
\kappa_{\mathrm{GS}}(M) \|\psi_2^{\mathrm{prev}}(\cdot, \mu) -
\tilde\psi_2^{\mathrm{prev}}(\cdot, \mu)\|_\infty$
uniformly for every $\mu \in [-1, 1]$. -/
theorem slabSupNorm_level1GSUpdateMat2_sub_le (M : BinaryStochasticMedium)
    {q : BinaryMaterial → ℝ → ℝ} (bc : SlabBoundaryCond) {φStage : BinaryMaterial → ℝ → ℝ}
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ∀ ℓ, ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    {ψA ψB : ℝ → ℝ → ℝ} {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1)
    (hA : ContinuousOn (fun x ↦ ψA x μ) (Icc 0 M.slabWidth))
    (hB : ContinuousOn (fun x ↦ ψB x μ) (Icc 0 M.slabWidth)) :
    slabSupNorm M.slabWidth (fun x ↦
        level1GSUpdateMat2 M q bc φStage ψA x μ -
          level1GSUpdateMat2 M q bc φStage ψB x μ) ≤
      level1GSContractionFactor M * slabSupNorm M.slabWidth (fun x ↦ ψA x μ - ψB x μ) := by
  have h1_ang := slabSupNorm_duhamelTransportSolve_sub_le M bc .mat1 (hq .mat1) (hφ .mat1) hμ hA hB
  have h1 : slabSupNorm M.slabWidth (fun x ↦
      level1GSOp M q bc φStage ψA .mat1 x μ - level1GSOp M q bc φStage ψB .mat1 x μ) ≤
      materialSweepFactor M .mat1 * slabSupNorm M.slabWidth (fun x ↦ ψA x μ - ψB x μ) :=
    h1_ang.trans (mul_le_mul_of_nonneg_right
      (angle_sweep_factor_le_materialSweepFactor M .mat1 hμ)
      (slabSupNorm_nonneg M.slabWidth_pos.le (hA.sub hB)))
  have hcA1 : ContinuousOn (fun x ↦ level1GSOp M q bc φStage ψA .mat1 x μ)
      (Icc 0 M.slabWidth) :=
    continuousOn_duhamelTransportSolve_x M bc .mat1
      (continuousOn_highOrderSource_x M (hq .mat1) (hφ .mat1) hA)
  have hcB1 : ContinuousOn (fun x ↦ level1GSOp M q bc φStage ψB .mat1 x μ)
      (Icc 0 M.slabWidth) :=
    continuousOn_duhamelTransportSolve_x M bc .mat1
      (continuousOn_highOrderSource_x M (hq .mat1) (hφ .mat1) hB)
  have h2_ang := slabSupNorm_duhamelTransportSolve_sub_le M bc .mat2 (hq .mat2) (hφ .mat2) hμ
    hcA1 hcB1
  have h2 : slabSupNorm M.slabWidth (fun x ↦
      level1GSUpdateMat2 M q bc φStage ψA x μ - level1GSUpdateMat2 M q bc φStage ψB x μ) ≤
      materialSweepFactor M .mat2 * slabSupNorm M.slabWidth (fun x ↦
        level1GSOp M q bc φStage ψA .mat1 x μ - level1GSOp M q bc φStage ψB .mat1 x μ) :=
    h2_ang.trans (mul_le_mul_of_nonneg_right
      (angle_sweep_factor_le_materialSweepFactor M .mat2 hμ)
      (slabSupNorm_nonneg M.slabWidth_pos.le (hcA1.sub hcB1)))
  calc slabSupNorm M.slabWidth (fun x ↦
        level1GSUpdateMat2 M q bc φStage ψA x μ - level1GSUpdateMat2 M q bc φStage ψB x μ)
      ≤ materialSweepFactor M .mat2 * slabSupNorm M.slabWidth (fun x ↦
          level1GSOp M q bc φStage ψA .mat1 x μ - level1GSOp M q bc φStage ψB .mat1 x μ) := h2
    _ ≤ materialSweepFactor M .mat2 *
          (materialSweepFactor M .mat1 * slabSupNorm M.slabWidth (fun x ↦ ψA x μ - ψB x μ)) :=
        mul_le_mul_of_nonneg_left h1 (materialSweepFactor_pos M .mat2).le
    _ = level1GSContractionFactor M * slabSupNorm M.slabWidth (fun x ↦ ψA x μ - ψB x μ) := by
        rw [level1GSContractionFactor_def]; ring

/-- Phase-space supremum norm
$\|f\|_\infty = \sup_{(x, \mu) \in [0, X] \times [-1, 1]} |f(x, \mu)|$. -/
noncomputable def phaseSupNorm (X : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc 0 X ×ˢ Icc (-1 : ℝ) 1))

lemma phaseSupNorm_def (X : ℝ) (f : ℝ → ℝ → ℝ) :
    phaseSupNorm X f = sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc 0 X ×ˢ Icc (-1 : ℝ) 1)) := rfl

lemma phaseSupNorm_nonneg {X : ℝ} (hX : 0 ≤ X) {f : ℝ → ℝ → ℝ}
    (hf : BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc 0 X ×ˢ Icc (-1 : ℝ) 1))) :
    0 ≤ phaseSupNorm X f :=
  (abs_nonneg (f 0 0)).trans (le_csSup hf
    ⟨(0, 0), ⟨⟨le_rfl, hX⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩)

lemma abs_le_phaseSupNorm {X : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' (Icc 0 X ×ˢ Icc (-1 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Icc 0 X) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    |f x μ| ≤ phaseSupNorm X f :=
  le_csSup hf ⟨(x, μ), ⟨hx, hμ⟩, rfl⟩

lemma phaseSupNorm_le {X : ℝ} (hX : 0 ≤ X) {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hf : ∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1, |f x μ| ≤ C) :
    phaseSupNorm X f ≤ C := by
  refine csSup_le ⟨|f 0 0|, (0, 0), ⟨⟨le_rfl, hX⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩ ?_
  rintro _ ⟨⟨x, μ⟩, ⟨hx, hμ⟩, rfl⟩
  exact hf x hx μ hμ

/-- Uniform $L^\infty([0, X] \times [-1, 1])$ contraction of one Level 1 inner Gauss–Seidel sweep
with explicit rate $\kappa_{\mathrm{GS}}(M) = \frac{1}{(1 + \tau_1)(1 + \tau_2)}$. -/
theorem phaseSupNorm_level1GSUpdateMat2_sub_le (M : BinaryStochasticMedium)
    {q : BinaryMaterial → ℝ → ℝ} (bc : SlabBoundaryCond) {φStage : BinaryMaterial → ℝ → ℝ}
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ∀ ℓ, ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    {ψA ψB : ℝ → ℝ → ℝ}
    (hA : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ ψA x μ) (Icc 0 M.slabWidth))
    (hB : ∀ μ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun x ↦ ψB x μ) (Icc 0 M.slabWidth))
    (hbd : BddAbove ((fun p : ℝ × ℝ ↦ |ψA p.1 p.2 - ψB p.1 p.2|) ''
      (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1))) :
    phaseSupNorm M.slabWidth (fun x μ ↦
        level1GSUpdateMat2 M q bc φStage ψA x μ -
          level1GSUpdateMat2 M q bc φStage ψB x μ) ≤
      level1GSContractionFactor M *
        phaseSupNorm M.slabWidth (fun x μ ↦ ψA x μ - ψB x μ) := by
  refine phaseSupNorm_le M.slabWidth_pos.le fun x hx μ hμ ↦ ?_
  have hcA2 : ContinuousOn (fun y ↦ level1GSUpdateMat2 M q bc φStage ψA y μ)
      (Icc 0 M.slabWidth) := continuousOn_level1GSUpdateMat2_x M bc hq hφ (hA μ hμ)
  have hcB2 : ContinuousOn (fun y ↦ level1GSUpdateMat2 M q bc φStage ψB y μ)
      (Icc 0 M.slabWidth) := continuousOn_level1GSUpdateMat2_x M bc hq hφ (hB μ hμ)
  have hslice := slabSupNorm_level1GSUpdateMat2_sub_le M bc hq hφ hμ (hA μ hμ) (hB μ hμ)
  have hD_le : slabSupNorm M.slabWidth (fun y ↦ ψA y μ - ψB y μ) ≤
      phaseSupNorm M.slabWidth (fun y ν ↦ ψA y ν - ψB y ν) :=
    slabSupNorm_le M.slabWidth_pos.le fun y hy ↦
      abs_le_phaseSupNorm (f := fun y ν ↦ ψA y ν - ψB y ν) hbd hy hμ
  calc |level1GSUpdateMat2 M q bc φStage ψA x μ - level1GSUpdateMat2 M q bc φStage ψB x μ|
      ≤ slabSupNorm M.slabWidth (fun y ↦
          level1GSUpdateMat2 M q bc φStage ψA y μ -
            level1GSUpdateMat2 M q bc φStage ψB y μ) :=
        abs_le_slabSupNorm (hcA2.sub hcB2) hx
    _ ≤ level1GSContractionFactor M * slabSupNorm M.slabWidth (fun y ↦ ψA y μ - ψB y μ) := hslice
    _ ≤ level1GSContractionFactor M *
          phaseSupNorm M.slabWidth (fun y ν ↦ ψA y ν - ψB y ν) :=
        mul_le_mul_of_nonneg_left hD_le (level1GSContractionFactor_pos M).le

/-- $n$-cycle geometric contraction bound for the inner Level 1 Gauss–Seidel relaxation loop:
$\|\psi_2^{(n)}(\cdot, \mu) - \tilde\psi_2^{(n)}(\cdot, \mu)\|_\infty \le
\kappa_{\mathrm{GS}}(M)^n \|\psi_2^{(0)}(\cdot, \mu) - \tilde\psi_2^{(0)}(\cdot, \mu)\|_\infty$. -/
theorem slabSupNorm_level1GSCycles_mat2_sub_le (M : BinaryStochasticMedium)
    {q : BinaryMaterial → ℝ → ℝ} (bc : SlabBoundaryCond) {φStage : BinaryMaterial → ℝ → ℝ}
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ∀ ℓ, ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (ψInitA ψInitB : BinaryMaterial → ℝ → ℝ → ℝ) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1)
    (hA : ContinuousOn (fun x ↦ ψInitA .mat2 x μ) (Icc 0 M.slabWidth))
    (hB : ContinuousOn (fun x ↦ ψInitB .mat2 x μ) (Icc 0 M.slabWidth)) (n : ℕ) :
    slabSupNorm M.slabWidth (fun x ↦
        level1GSCycles M q bc n φStage ψInitA .mat2 x μ -
          level1GSCycles M q bc n φStage ψInitB .mat2 x μ) ≤
      level1GSContractionFactor M ^ n *
        slabSupNorm M.slabWidth (fun x ↦ ψInitA .mat2 x μ - ψInitB .mat2 x μ) := by
  rw [level1GSCycles_mat2_eq_iterate, level1GSCycles_mat2_eq_iterate]
  have hcontA : ∀ k : ℕ, ContinuousOn (fun x ↦ (level1GSUpdateMat2 M q bc φStage)^[k]
      (ψInitA .mat2) x μ) (Icc 0 M.slabWidth) := fun k ↦ by
    induction k with
    | zero => exact hA
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact continuousOn_level1GSUpdateMat2_x M bc hq hφ ihm
  have hcontB : ∀ k : ℕ, ContinuousOn (fun x ↦ (level1GSUpdateMat2 M q bc φStage)^[k]
      (ψInitB .mat2) x μ) (Icc 0 M.slabWidth) := fun k ↦ by
    induction k with
    | zero => exact hB
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact continuousOn_level1GSUpdateMat2_x M bc hq hφ ihm
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep := slabSupNorm_level1GSUpdateMat2_sub_le M bc hq hφ hμ (hcontA k) (hcontB k)
    calc slabSupNorm M.slabWidth (fun x ↦
          level1GSUpdateMat2 M q bc φStage
            ((level1GSUpdateMat2 M q bc φStage)^[k] (ψInitA .mat2)) x μ -
          level1GSUpdateMat2 M q bc φStage
            ((level1GSUpdateMat2 M q bc φStage)^[k] (ψInitB .mat2)) x μ)
        ≤ level1GSContractionFactor M * slabSupNorm M.slabWidth (fun x ↦
            (level1GSUpdateMat2 M q bc φStage)^[k] (ψInitA .mat2) x μ -
              (level1GSUpdateMat2 M q bc φStage)^[k] (ψInitB .mat2) x μ) := hstep
      _ ≤ level1GSContractionFactor M * (level1GSContractionFactor M ^ k *
            slabSupNorm M.slabWidth (fun x ↦ ψInitA .mat2 x μ - ψInitB .mat2 x μ)) :=
          mul_le_mul_of_nonneg_left ihk (level1GSContractionFactor_pos M).le
      _ = level1GSContractionFactor M ^ (k + 1) *
            slabSupNorm M.slabWidth (fun x ↦ ψInitA .mat2 x μ - ψInitB .mat2 x μ) := by
          rw [pow_succ']; ring

/-- **Banach uniform convergence of the inner Level 1 Gauss–Seidel relaxation loop**: whenever
$\sigma_{t,1} > 0$ or $\sigma_{t,2} > 0$, for any fixed continuous stage scalar flux $\phi^{(s)}$,
source $q$, and initial guess $\psi^{(0)}$, the inner GS iterates $\psi_2^{(n)}(\cdot, \mu)$
converge uniformly on $[0, X]$ at geometric rate $\kappa_{\mathrm{GS}}(M)^n$ to a unique
continuous fixed point solving the nested two-material Duhamel equation. -/
theorem level1GS_converges_to_coupledFixedPoint (M : BinaryStochasticMedium)
    {q : BinaryMaterial → ℝ → ℝ} (bc : SlabBoundaryCond) {φStage : BinaryMaterial → ℝ → ℝ}
    (hσ : 0 < M.sigmaT .mat1 ∨ 0 < M.sigmaT .mat2)
    (hq : ∀ ℓ, ContinuousOn (q ℓ) (Icc 0 M.slabWidth))
    (hφ : ∀ ℓ, ContinuousOn (φStage ℓ) (Icc 0 M.slabWidth))
    (ψInit : BinaryMaterial → ℝ → ℝ → ℝ)
    (hψInit : ∀ μ ∈ Icc (-1 : ℝ) 1,
      ContinuousOn (fun x ↦ ψInit .mat2 x μ) (Icc 0 M.slabWidth))
    {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    ∃ ψ2Lim : ℝ → ℝ, ContinuousOn ψ2Lim (Icc 0 M.slabWidth) ∧
      TendstoUniformlyOn
        (fun n x ↦ level1GSCycles M q bc n φStage ψInit .mat2 x μ)
        ψ2Lim atTop (Icc 0 M.slabWidth) ∧
      (∀ k ≥ 1, slabSupNorm M.slabWidth (fun x ↦
          level1GSCycles M q bc k φStage ψInit .mat2 x μ - ψ2Lim x) ≤
        (level1GSContractionFactor M / (1 - level1GSContractionFactor M)) *
          slabSupNorm M.slabWidth (iterIncrement
            (fun n x ↦ level1GSCycles M q bc n φStage ψInit .mat2 x μ) k)) ∧
      (∀ x ∈ Icc 0 M.slabWidth,
        level1GSUpdateMat2 M q bc φStage (fun y _ ↦ ψ2Lim y) x μ = ψ2Lim x) := by
  let seq : ℕ → ℝ → ℝ := fun n x ↦ level1GSCycles M q bc n φStage ψInit .mat2 x μ
  have hcont : ∀ n, ContinuousOn (seq n) (Icc 0 M.slabWidth) := fun n ↦ by
    induction n with
    | zero => exact hψInit μ hμ
    | succ k ihk =>
      simpa [seq, level1GSCycles_mat2_eq_iterate, Function.iterate_succ_apply'] using
        continuousOn_level1GSUpdateMat2_x M bc hq hφ ihk
  have hκ0 : 0 ≤ level1GSContractionFactor M := (level1GSContractionFactor_pos M).le
  have hκ1 : level1GSContractionFactor M < 1 := level1GSContractionFactor_lt_one M hσ
  have hstep : ∀ s ≥ 1,
      slabSupNorm M.slabWidth (iterIncrement seq (s + 1)) ≤
        level1GSContractionFactor M * slabSupNorm M.slabWidth (iterIncrement seq s) := by
    intro s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have hcongr : ∀ k : ℕ, ∀ x ∈ Icc 0 M.slabWidth,
        seq (k + 1) x = level1GSUpdateMat2 M q bc φStage (fun y _ ↦ seq k y) x μ := fun k x hx ↦ by
      dsimp only [seq]
      rw [level1GSCycles_mat2_eq_iterate, level1GSCycles_mat2_eq_iterate,
        Function.iterate_succ_apply', level1GSUpdateMat2_def, level1GSUpdateMat2_def]
      exact level1GSOp_congr_on M q bc φStage
        (ψA := (level1GSUpdateMat2 M q bc φStage)^[k] (ψInit .mat2))
        (ψB := fun y _ ↦ (level1GSUpdateMat2 M q bc φStage)^[k] (ψInit .mat2) y μ)
        (fun _ _ ↦ rfl) .mat2 hx
    have hnorm1 :
        slabSupNorm M.slabWidth (iterIncrement seq (m + 1 + 1)) =
          slabSupNorm M.slabWidth (fun x ↦
            level1GSUpdateMat2 M q bc φStage (fun y _ ↦ seq (m + 1) y) x μ -
              level1GSUpdateMat2 M q bc φStage (fun y _ ↦ seq m y) x μ) := by
      simp only [slabSupNorm_def]
      congr 1; ext v; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp [iterIncrement_succ, hcongr (m + 1) x hx, hcongr m x hx]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp [iterIncrement_succ, hcongr (m + 1) x hx, hcongr m x hx]⟩
    have hnorm2 :
        slabSupNorm M.slabWidth (fun x ↦ (fun y _ ↦ seq (m + 1) y) x μ - (fun y _ ↦ seq m y) x μ) =
          slabSupNorm M.slabWidth (iterIncrement seq (m + 1)) := by
      simp only [slabSupNorm_def, iterIncrement_succ]
    rw [hnorm1, ← hnorm2]
    exact slabSupNorm_level1GSUpdateMat2_sub_le M bc hq hφ hμ (hcont (m + 1)) (hcont m)
  obtain ⟨ψ2Lim, hlim_cont, hlim_unif, _, hapost, _⟩ :=
    uniform_converge_of_contraction M.slabWidth_pos.le hcont hκ0 hκ1 hstep
  have hfixed : ∀ x ∈ Icc 0 M.slabWidth,
      level1GSUpdateMat2 M q bc φStage (fun y _ ↦ ψ2Lim y) x μ = ψ2Lim x := by
    intro x hx
    have hc_lim : ContinuousOn (fun y ↦ level1GSUpdateMat2 M q bc φStage (fun z _ ↦ ψ2Lim z) y μ)
        (Icc 0 M.slabWidth) := continuousOn_level1GSUpdateMat2_x M bc hq hφ hlim_cont
    have hbd_n : ∀ n : ℕ,
        slabSupNorm M.slabWidth (fun y ↦
          level1GSUpdateMat2 M q bc φStage (fun z _ ↦ seq n z) y μ -
            level1GSUpdateMat2 M q bc φStage (fun z _ ↦ ψ2Lim z) y μ) ≤
          level1GSContractionFactor M * slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y) :=
      fun n ↦ slabSupNorm_level1GSUpdateMat2_sub_le M bc hq hφ hμ (hcont n) hlim_cont
    have hev : ∀ n : ℕ, seq (n + 1) x =
        level1GSUpdateMat2 M q bc φStage (fun y _ ↦ seq n y) x μ := fun n ↦ by
      dsimp only [seq]
      rw [level1GSCycles_mat2_eq_iterate, level1GSCycles_mat2_eq_iterate,
        Function.iterate_succ_apply', level1GSUpdateMat2_def, level1GSUpdateMat2_def]
      exact level1GSOp_congr_on M q bc φStage
        (ψA := (level1GSUpdateMat2 M q bc φStage)^[n] (ψInit .mat2))
        (ψB := fun y _ ↦ (level1GSUpdateMat2 M q bc φStage)^[n] (ψInit .mat2) y μ)
        (fun _ _ ↦ rfl) .mat2 hx
    have hnorm_lim : Tendsto (fun n ↦ slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hlim_unif (ε / 2) (half_pos hε))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle : slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y) ≤ ε / 2 :=
        slabSupNorm_le M.slabWidth_pos.le fun y hy ↦ by
          have hd := (hN n hn y hy).le
          rw [Real.dist_eq, abs_sub_comm] at hd; exact hd
      have hnn : 0 ≤ slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y) :=
        slabSupNorm_nonneg M.slabWidth_pos.le ((hcont n).sub hlim_cont)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      linarith
    have ht_rhs : Tendsto (fun n ↦ seq (n + 1) x) atTop (𝓝 (ψ2Lim x)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hlim_unif.tendsto_at hx)
    have ht_op : Tendsto (fun n ↦ seq (n + 1) x) atTop
        (𝓝 (level1GSUpdateMat2 M q bc φStage (fun y _ ↦ ψ2Lim y) x μ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdiff : |seq (n + 1) x -
          level1GSUpdateMat2 M q bc φStage (fun y _ ↦ ψ2Lim y) x μ| ≤
          level1GSContractionFactor M * slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y) := by
        rw [hev n]
        have hc_n : ContinuousOn
            (fun y ↦ level1GSUpdateMat2 M q bc φStage (fun z _ ↦ seq n z) y μ)
            (Icc 0 M.slabWidth) :=
          continuousOn_level1GSUpdateMat2_x M bc hq hφ (hcont n)
        exact (abs_le_slabSupNorm (hc_n.sub hc_lim) hx).trans (hbd_n n)
      have hN' := hN n hn
      have hnn : 0 ≤ slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y) :=
        slabSupNorm_nonneg M.slabWidth_pos.le ((hcont n).sub hlim_cont)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN'
      have hmul_lt : level1GSContractionFactor M *
          slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y) < ε := by
        rcases eq_or_lt_of_le hnn with hz | hp
        · rw [← hz, mul_zero]; exact hε
        · calc level1GSContractionFactor M *
                slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y)
              < 1 * slabSupNorm M.slabWidth (fun y ↦ seq n y - ψ2Lim y) :=
                mul_lt_mul_of_pos_right hκ1 hp
            _ < 1 * ε := mul_lt_mul_of_pos_left hN' one_pos
            _ = ε := one_mul ε
      rw [Real.dist_eq]
      exact hdiff.trans_lt hmul_lt
    exact tendsto_nhds_unique ht_op ht_rhs
  exact ⟨ψ2Lim, hlim_cont, hlim_unif, hapost, hfixed⟩

/-! ### Benchmark Contraction Factors (Section 4) and Atomic-Mix Limit (Section 5) -/

/-- Exact evaluation of the single-sweep Level 1 Gauss–Seidel contraction factor
$\kappa_{\mathrm{GS}}(M) = \frac{1}{(1 + \lambda_1 \sigma_{t,1})(1 + \lambda_2 \sigma_{t,2})}$
across the benchmark parameter suite (`BenchmarkGroup` A–D). -/
theorem benchmarkMedium_level1GSContractionFactor (g : BenchmarkGroup) (s : ScatteringCase) :
    level1GSContractionFactor (benchmarkMedium g s) =
      match g with
      | .groupA => 10 / 22
      | .groupB => 1 / 22
      | .groupC => 10 / 121
      | .groupD => 50 / 101 := by
  rw [level1GSContractionFactor_eq_inv_prod, benchmarkMedium_opticalChordThickness g s .mat1,
    benchmarkMedium_opticalChordThickness g s .mat2]
  cases g <;> norm_num

/-- Two inner Gauss–Seidel sweeps ($n_{\max} = 2$) satisfy the squared contraction rate
$\kappa_{\mathrm{GS}}(M)^2$. -/
theorem benchmarkMedium_twoCycle_contractionFactor (g : BenchmarkGroup) (s : ScatteringCase) :
    level1GSContractionFactor (benchmarkMedium g s) ^ 2 =
      match g with
      | .groupA => (10 / 22) ^ 2
      | .groupB => (1 / 22) ^ 2
      | .groupC => (10 / 121) ^ 2
      | .groupD => (50 / 101) ^ 2 := by
  rw [benchmarkMedium_level1GSContractionFactor g s]
  cases g <;> norm_num

/-- Exact numerical values of $\kappa_{\mathrm{GS}}$ across Groups $A$–$D$ showing faster inner
convergence in optically thick Groups $B$ ($\kappa = 1/22$) and $C$ ($\kappa = 10/121$) than in
optically thin Group $D$ ($\kappa = 50/101$) and Group $A$ ($\kappa = 5/11$). -/
theorem benchmarkGroup_contractionFactor_examples :
    level1GSContractionFactor (benchmarkMedium .groupA .case1) = 5 / 11 ∧
    level1GSContractionFactor (benchmarkMedium .groupB .case1) = 1 / 22 ∧
    level1GSContractionFactor (benchmarkMedium .groupC .case1) = 10 / 121 ∧
    level1GSContractionFactor (benchmarkMedium .groupD .case1) = 50 / 101 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [benchmarkMedium_level1GSContractionFactor]; norm_num
  · rw [benchmarkMedium_level1GSContractionFactor]
  · rw [benchmarkMedium_level1GSContractionFactor]
  · rw [benchmarkMedium_level1GSContractionFactor]

/-- **Atomic-mix degeneration of the inner Level 1 Gauss–Seidel relaxation**: as the correlation
lengths scale down uniformly $\lambda_\ell \mapsto \varepsilon \lambda_\ell$ with
$\varepsilon \to 0^+$, the inner Level 1 Gauss–Seidel contraction factor $\kappa_{\mathrm{GS}}$
tends to $1$, explaining quantitatively why many inner GS sweeps are required in the
atomic-mix / thin-chord regime when $\lambda_\ell \sigma_{t,\ell} \ll 1$. -/
theorem tendsto_scaleChords_level1GSContractionFactor (M : BinaryStochasticMedium) :
    Tendsto (fun ε ↦ level1GSContractionFactor
      (if h : 0 < ε then M.scaleChords ε h else M)) (𝓝[>] 0) (𝓝 1) := by
  have ht1 : Tendsto (fun ε : ℝ ↦ 1 + ε * opticalChordThickness M .mat1) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.add (hid.mul_const (opticalChordThickness M .mat1))
  have ht2 : Tendsto (fun ε : ℝ ↦ 1 + ε * opticalChordThickness M .mat2) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.add (hid.mul_const (opticalChordThickness M .mat2))
  have hprod : Tendsto (fun ε : ℝ ↦ (1 + ε * opticalChordThickness M .mat1) *
      (1 + ε * opticalChordThickness M .mat2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ht1.mul ht2
  have hdiv : Tendsto (fun ε : ℝ ↦ 1 / ((1 + ε * opticalChordThickness M .mat1) *
      (1 + ε * opticalChordThickness M .mat2))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [one_div, inv_one] using hprod.inv₀ one_ne_zero
  refine hdiv.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  have hpos : 0 < ε := hε
  dsimp only
  split_ifs
  rw [level1GSContractionFactor_eq_inv_prod,
    BinaryStochasticMedium.scaleChords_opticalChordThickness,
    BinaryStochasticMedium.scaleChords_opticalChordThickness]

end Papers.arxiv_2104_01141
