module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mirasierra, Martina Mammarella,
   Fabrizio Dabbene, Teodoro Alamo, "Prediction error quantification through probabilistic
   scaling -- EXTENDED VERSION", arXiv:2105.14187, https://arxiv.org/abs/2105.14187. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14187.KernelPrediction

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical Example: Kernel Finite Families

This module formalizes Section 6 (`Numerical example: Kernel finite families`,
`main.tex`, lines 449–459) of Mirasierra, Mammarella, Dabbene, and
Alamo (`arXiv:2105.14187`):

1. **Radial basis function kernel (`Section 6`, line 450)**:
   $k(x_a, x_b) = 50 \exp(-|x_a - x_b|^2 / 0.2)$ (`example6Kernel`, `example6Kernel_pos`,
   `example6Kernel_symm`, `measurable_example6Kernel`).
2. **Finite family of exponential weighting functions (`Section 6`, line 451)**:
   $\Gamma_\lambda(x, z) = \exp(-\lambda |x - z|)$ for $\lambda \in [10] = \{1, \dots, 10\}$,
   indexed by `j : Fin 10` with $\lambda = j + 1$ (`example6Weight`, `example6Weight_pos`,
   `example6Weight_antitone`, `measurable_example6Weight`).
3. **Exact sample complexity parameters (`Section 6`, lines 451–452)**:
   For $\varepsilon = 0.05$, $\delta = 10^{-6}$, and $n_{\mathcal{F}} = 10$, verification that
   $\frac{(1 + \sqrt{3})^2}{\varepsilon} \ln \frac{n_{\mathcal{F}}}{\delta} \in (2406, 2407]$,
   $\frac{7.47}{\varepsilon} \ln \frac{n_{\mathcal{F}}}{\delta} > 2407$,
   $r = \lfloor \varepsilon N / 2 \rfloor = 60$ at $N = 2407$, and
   $\mathbf{B}(59; 2407, 0.05) \le 10^{-6} / 10$ (`example6_sample_params`).
4. **End-to-end kernel finite-family guarantee and non-degenerate witness (`Section 6`, lines
   450–452)**:
   Instantiation of the kernel finite-family guarantee to the Section 6 RBF kernel and exponential
   weight family (`example6_kernel_finite_family_guarantee`) and an unconditional non-degenerate
   witness inhabiting all hypotheses and both confidence bounds of
   `theorem_families_sample_complexity_sharp` (`exists_nondegenerate_section6_kernel_witness`).

## Main declarations & source correspondence (`main.tex`, Section 6)

- RBF kernel $k(x_a, x_b) = 50 \exp(-|x_a - x_b|^2 / 0.2)$ (line 450):
  `Papers.arxiv_2105_14187.example6Kernel`,
  `Papers.arxiv_2105_14187.example6Kernel_def`,
  `Papers.arxiv_2105_14187.example6Kernel_pos`,
  `Papers.arxiv_2105_14187.example6Kernel_symm`,
  `Papers.arxiv_2105_14187.measurable_example6Kernel`.
- Exponential weight family $\Gamma_\lambda(x, z) = \exp(-\lambda |x - z|)$, $\lambda \in [10]$
  (line 451):
  `Papers.arxiv_2105_14187.example6Weight`,
  `Papers.arxiv_2105_14187.example6Weight_def`,
  `Papers.arxiv_2105_14187.example6Weight_pos`,
  `Papers.arxiv_2105_14187.example6Weight_antitone`,
  `Papers.arxiv_2105_14187.measurable_example6Weight`.
- Sample complexity verification $\varepsilon = 0.05, \delta = 10^{-6}, n_{\mathcal{F}} = 10,
  N = 2407, r = 60$ (lines 451–452):
  `Papers.arxiv_2105_14187.example6_sample_params`.
- Finite-family guarantee and non-degenerate witness (lines 450–452):
  `Papers.arxiv_2105_14187.example6_kernel_finite_family_guarantee`,
  `Papers.arxiv_2105_14187.exists_nondegenerate_section6_kernel_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2105_14187

/-! ### Radial basis function kernel and exponential weight family (`Section 6`, lines 450–451) -/

section KernelFamilySetup

/-- Radial basis function kernel $k(x_a, x_b) = 50 \exp(-|x_a - x_b|^2 / 0.2)$ in Section 6. -/
noncomputable def example6Kernel (x_a x_b : ℝ) : ℝ :=
  50 * Real.exp (-((x_a - x_b) ^ 2 / 0.2))

/-- Definitional unfolding of `example6Kernel`. -/
lemma example6Kernel_def (x_a x_b : ℝ) :
    example6Kernel x_a x_b = 50 * Real.exp (-((x_a - x_b) ^ 2 / 0.2)) :=
  rfl

/-- Strict positivity of the Section 6 RBF kernel `example6Kernel`. -/
theorem example6Kernel_pos (x_a x_b : ℝ) : 0 < example6Kernel x_a x_b := by
  rw [example6Kernel_def]
  exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Symmetry of the Section 6 RBF kernel `example6Kernel`. -/
theorem example6Kernel_symm (x_a x_b : ℝ) :
    example6Kernel x_a x_b = example6Kernel x_b x_a := by
  rw [example6Kernel_def, example6Kernel_def]
  have hsq : (x_a - x_b) ^ 2 = (x_b - x_a) ^ 2 := by ring
  rw [hsq]

/-- Borel measurability of `x ↦ example6Kernel x z`. -/
theorem measurable_example6Kernel (z : ℝ) :
    Measurable (fun x : ℝ ↦ example6Kernel x z) := by
  have hfun : (fun x : ℝ ↦ example6Kernel x z) =
      fun x : ℝ ↦ 50 * Real.exp (-((x - z) ^ 2 / (0.2 : ℝ))) :=
    funext fun x ↦ example6Kernel_def x z
  rw [hfun]
  have hcont : Continuous (fun x : ℝ ↦ -((x - z) ^ 2 / (0.2 : ℝ))) :=
    (((continuous_id.sub continuous_const).pow 2).div_const (0.2 : ℝ)).neg
  exact ((Real.continuous_exp.comp hcont).const_mul 50).measurable

/-- Exponential distance weighting function $\Gamma_\lambda(x, z) = \exp(-\lambda |x - z|)$ for
$\lambda = j + 1 \in \{1, \dots, 10\}$ (`Section 6`, line 451). -/
noncomputable def example6Weight (j : Fin 10) (x z : ℝ) : ℝ :=
  exponentialKernelWeight ((j.1 + 1 : ℕ) : ℝ) x z

/-- Definitional unfolding of `example6Weight`. -/
lemma example6Weight_def (j : Fin 10) (x z : ℝ) :
    example6Weight j x z = exponentialKernelWeight ((j.1 + 1 : ℕ) : ℝ) x z :=
  rfl

/-- Strict positivity of `example6Weight j x z` for every `j : Fin 10` and `x, z : ℝ`. -/
theorem example6Weight_pos (j : Fin 10) (x z : ℝ) : 0 < example6Weight j x z :=
  exponentialKernelWeight_pos _ x z

/-- Antitonicity of `example6Weight j` in the distance `|x - z|`. -/
theorem example6Weight_antitone (j : Fin 10) {x₁ z₁ x₂ z₂ : ℝ} (h : |x₁ - z₁| ≤ |x₂ - z₂|) :
    example6Weight j x₂ z₂ ≤ example6Weight j x₁ z₁ := by
  rw [example6Weight_def, example6Weight_def]
  exact exponentialKernelWeight_antitone_norm (by positivity)
    (by simpa only [Real.norm_eq_abs] using h)

/-- Borel measurability of `x ↦ example6Weight j x z` for every `j : Fin 10` and `z : ℝ`. -/
theorem measurable_example6Weight (j : Fin 10) (z : ℝ) :
    Measurable (fun x : ℝ ↦ example6Weight j x z) :=
  measurable_exponentialKernelWeight _ z

end KernelFamilySetup

/-! ### Exact sample complexity parameters (`Section 6`, lines 451–452) -/

section SampleComplexityVerification

private lemma log_ten_lt_section6 : Real.log 10 < 2.302592 := by
  have hexp_gt : (5 / 4 : ℝ) < Real.exp (0.22315 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.22315 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hlog54_lt : Real.log (5 / 4) < (0.22315 : ℝ) :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
  rw [show Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) from by
    rw [show (10 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num]
  linarith [Real.log_two_lt_d9]

private lemma log_ten_gt_section6 : (2.30258 : ℝ) < Real.log 10 := by
  have hexp_lt : Real.exp (0.22314 : ℝ) < 5 / 4 := by
    have hb := (abs_sub_le_iff.mp
      (Real.exp_bound (x := (0.22314 : ℝ)) (by norm_num) (n := 5) (by norm_num))).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    linarith
  have hlog54_gt : (0.22314 : ℝ) < Real.log (5 / 4) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
  rw [show Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) from by
    rw [show (10 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num]
  linarith [Real.log_two_gt_d9]

/-- Exact sample complexity verification for Section 6 (`ε = 0.05`, `δ = 10 ^ (-6 : ℝ)`,
`nF = 10`, `N = 2407`, `r = 60`): `N = 2407` is the exact ceiling of
`sharpFiniteFamilySampleComplexity 0.05 (10 ^ (-6 : ℝ)) 10`, lies strictly below the looser
`7.47`-constant bound `finiteFamilySampleComplexity`, gives `sampleRank 0.05 2407 = 60`, and
satisfies `binomialCdf 59 2407 0.05 ≤ 10 ^ (-6 : ℝ) / 10`. -/
theorem example6_sample_params :
    sharpFiniteFamilySampleComplexity (0.05 : ℝ) ((10 : ℝ) ^ (-6 : ℝ)) 10 ≤ (2407 : ℝ) ∧
      (2406 : ℝ) < sharpFiniteFamilySampleComplexity (0.05 : ℝ) ((10 : ℝ) ^ (-6 : ℝ)) 10 ∧
      (2407 : ℝ) < finiteFamilySampleComplexity (0.05 : ℝ) ((10 : ℝ) ^ (-6 : ℝ)) 10 ∧
      sampleRank (0.05 : ℝ) 2407 = 60 ∧
      binomialCdf 59 2407 (0.05 : ℝ) ≤ (10 : ℝ) ^ (-6 : ℝ) / 10 := by
  have hlog_eq : Real.log (((10 : ℕ) : ℝ) / (10 : ℝ) ^ (-6 : ℝ)) = 7 * Real.log 10 := by
    rw [show ((10 : ℕ) : ℝ) / (10 : ℝ) ^ (-6 : ℝ) = (10 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 1.732051 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt3_gt : 1.73205 < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq_lt : (1 + Real.sqrt 3) ^ 2 < 7.464103 := by nlinarith
  have hsq_gt : 7.46410 < (1 + Real.sqrt 3) ^ 2 := by nlinarith
  have hsharp_le :
      sharpFiniteFamilySampleComplexity (0.05 : ℝ) ((10 : ℝ) ^ (-6 : ℝ)) 10 ≤ (2407 : ℝ) := by
    rw [sharpFiniteFamilySampleComplexity_def, hlog_eq]
    refine le_of_lt ?_
    calc ((1 + Real.sqrt 3) ^ 2 / 0.05) * (7 * Real.log 10)
        < (7.464103 / 0.05) * (7 * 2.302592) := by
          gcongr
          exact log_ten_lt_section6
      _ ≤ 2407 := by norm_num
  have hsharp_gt :
      (2406 : ℝ) < sharpFiniteFamilySampleComplexity (0.05 : ℝ) ((10 : ℝ) ^ (-6 : ℝ)) 10 := by
    rw [sharpFiniteFamilySampleComplexity_def, hlog_eq]
    calc (2406 : ℝ) ≤ (7.46410 / 0.05) * (7 * 2.30258) := by norm_num
      _ < ((1 + Real.sqrt 3) ^ 2 / 0.05) * (7 * Real.log 10) := by
          gcongr
          exact log_ten_gt_section6
  have hloose_gt :
      (2407 : ℝ) < finiteFamilySampleComplexity (0.05 : ℝ) ((10 : ℝ) ^ (-6 : ℝ)) 10 := by
    rw [finiteFamilySampleComplexity_def, hlog_eq]
    have h1 := log_ten_gt_section6
    nlinarith
  have hr : sampleRank (0.05 : ℝ) 2407 = 60 := by
    rw [sampleRank_def, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hδ0 : (0 : ℝ) < (10 : ℝ) ^ (-6 : ℝ) / 10 := by positivity
  have hδ1 : (10 : ℝ) ^ (-6 : ℝ) / 10 < 1 := by norm_num
  have hbin : binomialCdf 59 2407 (0.05 : ℝ) ≤ (10 : ℝ) ^ (-6 : ℝ) / 10 := by
    have h := lemma_complexity_bound_mitad_epsilon_sharp
      (ε := (0.05 : ℝ)) (δ := (10 : ℝ) ^ (-6 : ℝ) / 10) (N := 2407)
      (by norm_num) (by norm_num) hδ0 hδ1 hsharp_le
    rwa [hr] at h
  exact ⟨hsharp_le, hsharp_gt, hloose_gt, hr, hbin⟩

end SampleComplexityVerification

/-! ### Section 6 finite-family guarantee and non-degenerate witness (`lines 450–452`) -/

section Section6Witness

/-- **Section 6 kernel finite-family probabilistic guarantee (`main.tex:450–452`)**: for the
10-member family `(example6Kernel, example6Weight j)` (`j : Fin 10`), `N = 2407` i.i.d. samples,
and `r = sampleRank 0.05 2407 = 60`, under non-interpolation on a nonempty training dataset
`{(xData i, yData i)}_{i : Fin M}`, the simultaneous `(1 - 10⁻⁶)` probabilistic error bound holds
for all 10 family members. -/
theorem example6_kernel_finite_family_guarantee {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (ℝ × ℝ)} [IsProbabilityMeasure P_W]
    {M : ℕ} (hM : 0 < M) (xData : Fin M → ℝ) (yData : Fin M → ℝ)
    (hnoninterp : ∀ j : Fin 10, ∀ x : ℝ, ∃ i : Fin M,
      yData i ≠ kernelLocalPrediction example6Kernel (example6Weight j) xData yData x i)
    {W : Fin 2407 → Ω → ℝ × ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ i : Fin 2407, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ∀ j : Fin 10, P_W.real
        {w : ℝ × ℝ |
          conditionedScalingFactor
              (kernelCentralPredictor example6Kernel (example6Weight j) xData yData)
              (parzenScaleEst (example6Weight j) xData yData
                (kernelLocalPrediction example6Kernel (example6Weight j) xData yData))
              60 2407 (fun i ↦ W i ω) *
            parzenScaleEst (example6Weight j) xData yData
              (kernelLocalPrediction example6Kernel (example6Weight j) xData yData) w.1 <
            |w.2 - kernelCentralPredictor example6Kernel (example6Weight j) xData yData w.1|} ≤
        0.05} ≥ 1 - (10 : ℝ) ^ (-6 : ℝ) ∧
      P.real {ω : Ω | ∀ j : Fin 10, 1 - 0.05 ≤ P_W.real
        {w : ℝ × ℝ |
          |w.2 - kernelCentralPredictor example6Kernel (example6Weight j) xData yData w.1| ≤
            conditionedScalingFactor
                (kernelCentralPredictor example6Kernel (example6Weight j) xData yData)
                (parzenScaleEst (example6Weight j) xData yData
                  (kernelLocalPrediction example6Kernel (example6Weight j) xData yData))
                60 2407 (fun i ↦ W i ω) *
              parzenScaleEst (example6Weight j) xData yData
                (kernelLocalPrediction example6Kernel (example6Weight j) xData yData) w.1}} ≥
        1 - (10 : ℝ) ^ (-6 : ℝ) := by
  have hparams := example6_sample_params
  have hσ_pos : ∀ j : Fin 10, ∀ x : ℝ, 0 <
      parzenScaleEst (example6Weight j) xData yData
        (kernelLocalPrediction example6Kernel (example6Weight j) xData yData) x := by
    intro j x
    obtain ⟨i₀, hne⟩ := hnoninterp j x
    refine parzenScaleEst_pos (fun i ↦ (example6Weight_pos j x (xData i)).le) ?_
      ⟨i₀, example6Weight_pos j x (xData i₀), hne⟩
    exact lt_of_lt_of_le (example6Weight_pos j x (xData ⟨0, hM⟩))
      (Finset.single_le_sum (fun i _ ↦ (example6Weight_pos j x (xData i)).le)
        (Finset.mem_univ (Fin.mk 0 hM)))
  have hres := theorem_families_sample_complexity_sharp
    (ι := Fin 10) (ε := (0.05 : ℝ)) (δ := (10 : ℝ) ^ (-6 : ℝ)) (N := 2407) (by decide)
    (fun j ↦ measurable_kernelCentralPredictor (yData := yData)
      (fun i ↦ measurable_example6Kernel (xData i))
      (fun i ↦ measurable_example6Weight j (xData i)))
    (fun j ↦ measurable_parzenScaleEst
      (fun i ↦ measurable_example6Weight j (xData i))
      (measurable_kernelLocalPrediction (fun i ↦ measurable_example6Weight j (xData i))))
    hσ_pos (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by simpa using hparams.1) hW_indep hW_law
  rw [hparams.2.2.2.1] at hres
  exact ⟨hres.2.1, hres.2.2⟩

private lemma section6_witness_noninterp (j : Fin 10) (x : ℝ) :
    ∃ i : Fin 2,
      (![0, 1] : Fin 2 → ℝ) i ≠
        kernelLocalPrediction example6Kernel (example6Weight j)
          (![0, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) x i := by
  set yHat := kernelLocalPrediction example6Kernel (example6Weight j)
    (![0, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) x
  have hy_eq : yHat 0 = yHat 1 := by
    simp only [yHat, kernelLocalPrediction_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  by_cases h0 : (![0, 1] : Fin 2 → ℝ) 0 = yHat 0
  · refine ⟨1, fun h1 ↦ ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    linarith
  · exact ⟨0, h0⟩

private lemma section6_witness_predictor_nonconst (j : Fin 10) :
    ∃ x₁ x₂ : ℝ,
      kernelCentralPredictor example6Kernel (example6Weight j)
        (![0, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) x₁ ≠
      kernelCentralPredictor example6Kernel (example6Weight j)
        (![0, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) x₂ := by
  let xData : Fin 2 → ℝ := ![0, 0]
  let yData : Fin 2 → ℝ := ![0, 1]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hformula : ∀ x : ℝ,
      (1 + 100 * example6Weight j x 0) *
        kernelCentralPredictor example6Kernel (example6Weight j) xData yData x =
      example6Weight j x 0 * example6Kernel x 0 := by
    intro x
    set w := example6Weight j x 0
    set α := dualKernelAlpha example6Kernel (example6Weight j) xData yData x
    have hk00 : example6Kernel 0 0 = 50 := by
      rw [example6Kernel_def]
      norm_num
    have hdet_pos : 0 < (dualKernelSystemMatrix example6Kernel (example6Weight j) xData x).det := by
      rw [Matrix.det_fin_two]
      simp only [dualKernelSystemMatrix_def, weightDiag_def, gramMatrix_def,
        Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_mul, Matrix.of_apply,
        xData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hk00, h01, h10, ↓reduceIte]
      have hw_pos : 0 < w := example6Weight_pos j x 0
      nlinarith
    have hα_mul :
        (dualKernelSystemMatrix example6Kernel (example6Weight j) xData x).mulVec α =
          fun i : Fin 2 ↦ example6Weight j x (xData i) * yData i := by
      rw [show α = (dualKernelSystemMatrix example6Kernel (example6Weight j) xData x)⁻¹.mulVec
            (fun i : Fin 2 ↦ example6Weight j x (xData i) * yData i) from
          dualKernelAlpha_def _ _ _ _ _,
        Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_pos.ne'),
        Matrix.one_mulVec]
    have hrow0 := congr_fun hα_mul 0
    have hrow1 := congr_fun hα_mul 1
    simp only [dualKernelSystemMatrix_def, weightDiag_def, gramMatrix_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_mul, Matrix.of_apply, xData, yData,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hk00, h01, h10, ↓reduceIte] at hrow0 hrow1
    have hsum : (1 + 100 * w) * (α 0 + α 1) = w := by linarith
    have hpred :
        kernelCentralPredictor example6Kernel (example6Weight j) xData yData x =
          (α 0 + α 1) * example6Kernel x 0 := by
      simp only [kernelCentralPredictor_def, Fin.sum_univ_two, xData,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hpred, ← mul_assoc, hsum]
  refine ⟨0, 1, fun h_eq ↦ ?_⟩
  have h0 := hformula 0
  have h1 := hformula 1
  have hw0 : example6Weight j 0 0 = 1 := by
    rw [example6Weight_def, exponentialKernelWeight_def]
    simp
  have hk0 : example6Kernel 0 0 = 50 := by
    rw [example6Kernel_def]
    norm_num
  have hw1_pos : 0 < example6Weight j 1 0 := example6Weight_pos j 1 0
  have hw1_le : example6Weight j 1 0 ≤ 1 := by
    rw [← hw0]
    exact example6Weight_antitone j (by norm_num)
  have hk1_pos : 0 < example6Kernel 1 0 := example6Kernel_pos 1 0
  have hk1_lt : example6Kernel 1 0 < 50 := by
    rw [example6Kernel_def]
    have hexp_lt : Real.exp (-((1 - 0 : ℝ) ^ 2 / 0.2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  rw [hw0, hk0] at h0
  rw [← h_eq] at h1
  set T0 := kernelCentralPredictor example6Kernel (example6Weight j) xData yData 0
  have hT0 : T0 = 50 / 101 := by linarith
  rw [hT0] at h1
  have h1_lt : example6Weight j 1 0 * example6Kernel 1 0 < (1 + 100 * example6Weight j 1 0) *
      (50 / 101) := by
    nlinarith
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness inhabiting all hypotheses and both
confidence bounds of `theorem_families_sample_complexity_sharp` for the Section 6 kernel family
(`k = fun _ : Fin 10 ↦ example6Kernel`, `Γ = example6Weight`, `ε = 0.05`,
`δ = 10 ^ (-6 : ℝ)`, `N = 2407`, `r = sampleRank 0.05 2407 = 60`). -/
theorem exists_nondegenerate_section6_kernel_witness :
    let k : Fin 10 → ℝ → ℝ → ℝ := fun _ ↦ example6Kernel
    let Γ : Fin 10 → ℝ → ℝ → ℝ := example6Weight
    let xData : Fin 2 → ℝ := ![0, 0]
    let yData : Fin 2 → ℝ := ![0, 1]
    let T : Fin 10 → ℝ → ℝ := fun j ↦ kernelCentralPredictor (k j) (Γ j) xData yData
    let σ_hat : Fin 10 → ℝ → ℝ := fun j ↦
      parzenScaleEst (Γ j) xData yData (kernelLocalPrediction (k j) (Γ j) xData yData)
    let ε : ℝ := 0.05
    let δ : ℝ := (10 : ℝ) ^ (-6 : ℝ)
    let N : ℕ := 2407
    ∃ (P_W : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P_W)
      (P : Measure (Fin N → ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (W : Fin N → (Fin N → ℝ × ℝ) → ℝ × ℝ),
      (∀ w : ℝ × ℝ, P_W ≠ Measure.dirac w) ∧
      (∀ j : Fin 10, ∃ x₁ x₂ : ℝ, T j x₁ ≠ T j x₂) ∧
      (∀ j : Fin 10, Measurable (T j)) ∧
      (∀ j : Fin 10, Measurable (σ_hat j)) ∧
      (∀ j : Fin 10, ∀ x : ℝ, 0 < σ_hat j x) ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      sharpFiniteFamilySampleComplexity ε δ (Fintype.card (Fin 10)) ≤ (N : ℝ) ∧
      sampleRank ε N = 60 ∧
      iIndepFun W P ∧ (∀ i : Fin N, HasLaw (W i) P_W P) ∧
      P.real {ω | ∃ j : Fin 10, ε < P_W.real
          {w : ℝ × ℝ |
            conditionedScalingFactor (T j) (σ_hat j) (sampleRank ε N) N (fun i ↦ W i ω) *
              σ_hat j w.1 < |w.2 - T j w.1|}} ≤ δ ∧
        1 - δ ≤ P.real {ω | ∀ j : Fin 10, P_W.real
          {w : ℝ × ℝ |
            conditionedScalingFactor (T j) (σ_hat j) (sampleRank ε N) N (fun i ↦ W i ω) *
              σ_hat j w.1 < |w.2 - T j w.1|} ≤ ε} ∧
        1 - δ ≤ P.real {ω | ∀ j : Fin 10, 1 - ε ≤ P_W.real
          {w : ℝ × ℝ |
            |w.2 - T j w.1| ≤
              conditionedScalingFactor (T j) (σ_hat j) (sampleRank ε N) N (fun i ↦ W i ω) *
                σ_hat j w.1}} := by
  intro k Γ xData yData T σ_hat ε δ N
  let p₁ : ℝ × ℝ := (0, 1)
  let p₂ : ℝ × ℝ := (1, -1)
  have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂]
  let P_W : Measure (ℝ × ℝ) :=
    (1 / 2 : ENNReal) • Measure.dirac p₁ + (1 / 2 : ENNReal) • Measure.dirac p₂
  have hP_W_prob : IsProbabilityMeasure P_W := ⟨by
    simp only [P_W, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let P : Measure (Fin N → ℝ × ℝ) := Measure.pi fun _ : Fin N ↦ P_W
  let W : Fin N → (Fin N → ℝ × ℝ) → ℝ × ℝ := fun i ω ↦ ω i
  have hW_indep : iIndepFun W P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hW_law : ∀ i : Fin N, HasLaw (W i) P_W P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hT_meas : ∀ j : Fin 10, Measurable (T j) := fun j ↦
    measurable_kernelCentralPredictor
      (fun i ↦ measurable_example6Kernel (xData i))
      (fun i ↦ measurable_example6Weight j (xData i))
  have hσ_meas : ∀ j : Fin 10, Measurable (σ_hat j) := fun j ↦
    measurable_parzenScaleEst
      (fun i ↦ measurable_example6Weight j (xData i))
      (measurable_kernelLocalPrediction (fun i ↦ measurable_example6Weight j (xData i)))
  have hσ_pos : ∀ j : Fin 10, ∀ x : ℝ, 0 < σ_hat j x := by
    intro j x
    obtain ⟨i₀, hne⟩ := section6_witness_noninterp j x
    refine parzenScaleEst_pos (fun i ↦ (example6Weight_pos j x (xData i)).le) ?_
      ⟨i₀, example6Weight_pos j x (xData i₀), hne⟩
    exact lt_of_lt_of_le (example6Weight_pos j x (xData 0))
      (Finset.single_le_sum (fun i _ ↦ (example6Weight_pos j x (xData i)).le)
        (Finset.mem_univ (0 : Fin 2)))
  have hparams := example6_sample_params
  have hN : sharpFiniteFamilySampleComplexity ε δ (Fintype.card (Fin 10)) ≤ (N : ℝ) := by
    simpa [ε, δ, N] using hparams.1
  have hr : sampleRank ε N = 60 := hparams.2.2.2.1
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by norm_num [δ]
  have hsharp := theorem_families_sample_complexity_sharp
    (ι := Fin 10) (by decide) hT_meas hσ_meas hσ_pos
    (by norm_num [ε]) (by norm_num [ε]) hδ0 hδ1 hN hW_indep hW_law
  refine ⟨P_W, hP_W_prob, P, inferInstance, W, ?_, section6_witness_predictor_nonconst,
    hT_meas, hσ_meas, hσ_pos, by norm_num [ε], by norm_num [ε], hδ0, hδ1,
    hN, hr, hW_indep, hW_law, hsharp.1, hsharp.2.1, hsharp.2.2⟩
  intro w h_eq
  have heval := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {p₁}) h_eq
  rw [show P_W {p₁} = 1 / 2 by
    simp [P_W, Measure.dirac_apply' _ (measurableSet_singleton p₁), hp12],
    Measure.dirac_apply' _ (measurableSet_singleton p₁)] at heval
  by_cases hwp1 : w = p₁ <;> simp [hwp1] at heval

end Section6Witness

end Papers.arxiv_2105_14187
