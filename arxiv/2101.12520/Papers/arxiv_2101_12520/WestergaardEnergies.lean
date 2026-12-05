module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12520.WestergaardPotential
public import Papers.arxiv_2101_12520.WestergaardElasticity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rice's J-Integral, Stress Intensity Factor, Clapeyron Potential, and Griffith Energy

Formalization of Section 3.1 (`\label{sec:theoreticalExample}`, `\ref{EM6xSZ}`–
`\ref{fractureenergyextensioncrack}`, `\ref{fr6uMc}`, `\ref{fr6uMc1}`, and `problem1.eps`) of
Pandolfi, Weinberg, and Ortiz (`arXiv:2101.12520v1`) under standard Lean axioms:

1. **Rice's $J$-integral and whole-crack cancellation (`\ref{EM6xSZ}`)**:
   - `riceJIntegrand`, $x_1$-reflection oddness `riceJIntegrand_reflect`, abstract vanishing
     `wholeCrackJIntegral_eq_zero`, concrete Westergaard integrand `westergaardRiceJIntegrand`,
     circular contour integral `circleWestergaardRiceJIntegral`, exact cancellation
     `circleWestergaardRiceJIntegral_eq_zero`, and discrepancy with `irwinEnergyReleaseRate`.
2. **Mode-I stress intensity factor, Irwin release rate, and exact potential
   (`\ref{4qJQQx}`, `\ref{xEXTNj}`, `\ref{exactPotential}`)**:
   - `modeISIF`, ahead-of-tip stress limit `tendsto_modeI_stress_ahead_tip`,
     `irwinEnergyReleaseRate`, `exactWestergaardPotential`, derivative identity
     `hasDerivAt_exactWestergaardPotential`, and integration `integral_irwinEnergyReleaseRate`.
3. **Clapeyron potential energy, exact circle boundary-work limits, and Griffith energy
   (`\ref{fr6uMc}`, `\ref{fr6uMc1}`, `\ref{fractureenergyextensioncrack}`)**:
   - Abstract Clapeyron identity `clapeyron_potential_eq_neg_strainEnergy`, first-order circle
     work integrals, quantitative $O(1/R^2)$ bounds `abs_circleDeadLoadWork_sub_approx_le` and
     `abs_circleWestergaardTractionWork_sub_approx_le` for `circleDeadLoadWork` and
     `circleWestergaardTractionWork`, asymptotic limits `tendsto_circle_clapeyron_deadLoad` and
     `tendsto_circle_clapeyron_westergaardTraction`, and `slitGriffithFractureEnergy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open Complex Filter Matrix MeasureTheory Set Topology

private abbrev circlePt (R θ : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-! ### 1. Rice's J-Integral and Whole-Crack Cancellation -/

section RiceJIntegral

/-- Rice $J$-integral integrand $W n_1 - (\sigma n) \cdot \partial_1 u$ (`\ref{EM6xSZ}`) along a
contour with outward unit normal $n = (n_1, n_2)$. -/
def riceJIntegrand (W : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) (du1 : Fin 2 → ℝ)
    (n : Fin 2 → ℝ) : ℝ :=
  W * n 0 - ∑ i : Fin 2, (∑ j : Fin 2, σ i j * n j) * du1 i

theorem riceJIntegrand_def (W : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) (du1 : Fin 2 → ℝ)
    (n : Fin 2 → ℝ) :
    riceJIntegrand W σ du1 n =
      W * n 0 - ∑ i : Fin 2, (∑ j : Fin 2, σ i j * n j) * du1 i := by rfl

/-- Mode-I $x_1$-reflection oddness of the Rice $J$-integral integrand: under
$(x_1, x_2, n_1, n_2) \mapsto (-x_1, x_2, -n_1, n_2)$, `riceJIntegrand` reverses sign. -/
theorem riceJIntegrand_reflect {W : ℝ} {σ σRefl : Matrix (Fin 2) (Fin 2) ℝ}
    {du1 du1Refl n : Fin 2 → ℝ}
    (h11 : σRefl 0 0 = σ 0 0) (h12 : σRefl 0 1 = -σ 0 1)
    (h21 : σRefl 1 0 = -σ 1 0) (h22 : σRefl 1 1 = σ 1 1)
    (hdu1_0 : du1Refl 0 = du1 0) (hdu1_1 : du1Refl 1 = -du1 1) :
    riceJIntegrand W σRefl du1Refl ![-n 0, n 1] = -riceJIntegrand W σ du1 n := by
  simp only [riceJIntegrand_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h11, h12, h21, h22, hdu1_0, hdu1_1]
  ring

private lemma ae_ne_real (c : ℝ) : ∀ᵐ θ : ℝ ∂volume, θ ≠ c :=
  ae_iff.mpr (by simp)

/-- Whole-crack $J$-integral cancellation (`\ref{EM6xSZ}`): for any continuous $x_1$-symmetric
closed contour integrand satisfying $f(\pi - \theta) = -f(\theta)$ on $(0, \pi)$ and
$f(3\pi - \theta) = -f(\theta)$ on $(\pi, 2\pi)$, the whole-crack contour integral vanishes
identically ($\oint_\Gamma J \, ds = 0$). -/
theorem wholeCrackJIntegral_eq_zero {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, f (Real.pi - θ) = -f θ)
    (hf2 : ∀ θ ∈ Set.Ioo Real.pi (2 * Real.pi), f (3 * Real.pi - θ) = -f θ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hhalf1 : ∫ θ in (0 : ℝ)..Real.pi, f θ = 0 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ f θ) Real.pi (a := 0) (b := Real.pi)
    simp only [sub_self, sub_zero] at hsub
    have hneg : ∫ θ in (0 : ℝ)..Real.pi, f (Real.pi - θ) = -∫ θ in (0 : ℝ)..Real.pi, f θ := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_ne_real 0).and (ae_ne_real Real.pi)] with θ ⟨_, h1⟩ hmem
      rw [Set.uIoc_of_le hpi.le] at hmem; exact hf1 θ ⟨hmem.1, lt_of_le_of_ne hmem.2 h1⟩
    linarith
  have hhalf2 : ∫ θ in Real.pi..(2 * Real.pi), f θ = 0 := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ f θ) (3 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    rw [show 3 * Real.pi - 2 * Real.pi = Real.pi by ring,
      show 3 * Real.pi - Real.pi = 2 * Real.pi by ring] at hsub
    have hneg : ∫ θ in Real.pi..(2 * Real.pi), f (3 * Real.pi - θ) =
        -∫ θ in Real.pi..(2 * Real.pi), f θ := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_ne_real Real.pi).and (ae_ne_real (2 * Real.pi))] with θ ⟨_, h1⟩ hmem
      rw [Set.uIoc_of_le (by linarith : Real.pi ≤ 2 * Real.pi)] at hmem
      exact hf2 θ ⟨hmem.1, lt_of_le_of_ne hmem.2 h1⟩
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable 0 Real.pi) (hf_cont.intervalIntegrable Real.pi (2 * Real.pi)),
    hhalf1, hhalf2, add_zero]

private lemma norm_circlePt {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖circlePt R θ‖ = R := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma circlePt_mem_compl_crackSlit {a R : ℝ} (ha : 0 ≤ a) (hR : a < R) (θ : ℝ) :
    circlePt R θ ∉ crackSlit a := by
  intro hmem; rw [mem_crackSlit_iff] at hmem
  have hz : circlePt R θ = ((circlePt R θ).re : ℂ) := Complex.ext rfl hmem.1
  have hnorm := norm_circlePt (ha.trans hR.le) θ
  rw [hz, Complex.norm_real, Real.norm_eq_abs] at hnorm; linarith [hmem.2]

private lemma westergaardSqrt_eq_abs {a : ℝ} {z : ℂ} (hz : |a| < ‖z‖) :
    westergaardSqrt a z = westergaardSqrt |a| z := by
  rw [westergaardSqrt_eq_mul_sqrt_one_sub hz,
    westergaardSqrt_eq_mul_sqrt_one_sub (by simpa [abs_abs] using hz : |(|a|)| < ‖z‖)]
  congr 3; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]

private lemma continuous_circle_westergaardSqrt {a R : ℝ} (hR : |a| < R) :
    Continuous fun θ : ℝ ↦ westergaardSqrt a (circlePt R θ) := by
  refine ((continuousOn_westergaardSqrt (abs_nonneg a)).comp_continuous (by fun_prop)
    (circlePt_mem_compl_crackSlit (abs_nonneg a) hR)).congr fun θ ↦ ?_
  exact (westergaardSqrt_eq_abs (by rwa [norm_circlePt ((abs_nonneg a).trans hR.le)])).symm

private lemma circle_westergaardSqrt_ne_zero {a R : ℝ} (hR : |a| < R) (θ : ℝ) :
    westergaardSqrt a (circlePt R θ) ≠ 0 := by
  rw [westergaardSqrt_eq_abs (by rwa [norm_circlePt ((abs_nonneg a).trans hR.le)])]
  exact westergaardSqrt_ne_zero (abs_nonneg a) (circlePt_mem_compl_crackSlit (abs_nonneg a) hR θ)

private lemma continuous_circle_westergaardZ {a R : ℝ} (hR : |a| < R) (σ₀ : ℝ) :
    Continuous fun θ : ℝ ↦ westergaardZ a σ₀ (circlePt R θ) := by
  simp_rw [westergaardZ_def]
  exact (continuous_const.mul (by fun_prop)).div (continuous_circle_westergaardSqrt hR)
    (circle_westergaardSqrt_ne_zero hR)

private lemma continuous_circle_westergaardStress {a R : ℝ} (hR : |a| < R) (σ₀ : ℝ) :
    ∀ i j : Fin 2, Continuous fun θ : ℝ ↦ westergaardStress a σ₀ (circlePt R θ) i j := by
  have hZ := continuous_circle_westergaardZ hR σ₀
  have hZ' : Continuous fun θ : ℝ ↦ westergaardZDeriv a σ₀ (circlePt R θ) := by
    simp_rw [westergaardZDeriv_def]
    exact continuous_const.div ((continuous_circle_westergaardSqrt hR).pow 3)
      (fun θ ↦ pow_ne_zero 3 (circle_westergaardSqrt_ne_zero hR θ))
  intro i j; fin_cases i <;> fin_cases j <;> dsimp only
  · change Continuous fun θ ↦ westergaardStress a σ₀ (circlePt R θ) 0 0
    simp_rw [westergaardStress_apply_zero_zero]; fun_prop
  · change Continuous fun θ ↦ westergaardStress a σ₀ (circlePt R θ) 0 1
    simp_rw [westergaardStress_apply_zero_one]; fun_prop
  · change Continuous fun θ ↦ westergaardStress a σ₀ (circlePt R θ) 1 0
    simp_rw [westergaardStress_apply_one_zero]; fun_prop
  · change Continuous fun θ ↦ westergaardStress a σ₀ (circlePt R θ) 1 1
    simp_rw [westergaardStress_apply_one_one]; fun_prop

/-- Concrete Rice $J$-integral integrand evaluated on the Westergaard stress and displacement
fields (`westergaardStress`, `westergaardDisp`) with plane-strain energy density
`planeStrainEnergyDensity`. -/
def westergaardRiceJIntegrand (E ν a σ₀ : ℝ) (z : ℂ) (n : Fin 2 → ℝ) : ℝ :=
  riceJIntegrand
    (planeStrainEnergyDensity E ν (planeStrainCompliance E ν (westergaardStress a σ₀ z)))
    (westergaardStress a σ₀ z) (fun i ↦ planarJacobian (westergaardDisp E ν a σ₀) z i 0) n

theorem westergaardRiceJIntegrand_def (E ν a σ₀ : ℝ) (z : ℂ) (n : Fin 2 → ℝ) :
    westergaardRiceJIntegrand E ν a σ₀ z n =
      riceJIntegrand
        (planeStrainEnergyDensity E ν (planeStrainCompliance E ν (westergaardStress a σ₀ z)))
        (westergaardStress a σ₀ z) (fun i ↦ planarJacobian (westergaardDisp E ν a σ₀) z i 0) n :=
  by rfl

/-- Whole-crack circular contour integral $\oint_{|z| = R} J \, ds$ (`\ref{EM6xSZ}`) of
`westergaardRiceJIntegrand` around the crack $[-a, a]$. -/
def circleWestergaardRiceJIntegral (E ν a σ₀ R : ℝ) : ℝ :=
  R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    westergaardRiceJIntegrand E ν a σ₀ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      ![Real.cos θ, Real.sin θ]

theorem circleWestergaardRiceJIntegral_def (E ν a σ₀ R : ℝ) :
    circleWestergaardRiceJIntegral E ν a σ₀ R =
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        westergaardRiceJIntegrand E ν a σ₀ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          ![Real.cos θ, Real.sin θ] := by rfl

private lemma isSymm_planeStrainCompliance {E ν : ℝ} {σ : Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : σ.IsSymm) : (planeStrainCompliance E ν σ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeStrainCompliance_apply_zero_one,
    planeStrainCompliance_apply_one_zero, hσ.apply 1 0]

private lemma circlePt_reflect_pi_sub (R θ : ℝ) :
    circlePt R (Real.pi - θ) = -starRingEnd ℂ (circlePt R θ) :=
  Complex.ext (by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub,
    Complex.neg_re, Complex.conj_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_neg])
    (by rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Complex.neg_im,
      Complex.conj_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, neg_neg])

private lemma circlePt_reflect_three_pi_sub (R θ : ℝ) :
    circlePt R (3 * Real.pi - θ) = -starRingEnd ℂ (circlePt R θ) ∧
      Real.cos (3 * Real.pi - θ) = -Real.cos θ ∧ Real.sin (3 * Real.pi - θ) = Real.sin θ := by
  have hcos : Real.cos (3 * Real.pi - θ) = -Real.cos θ := by
    rw [show 3 * Real.pi - θ = (Real.pi - θ) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_sub]
  have hsin : Real.sin (3 * Real.pi - θ) = Real.sin θ := by
    rw [show 3 * Real.pi - θ = (Real.pi - θ) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub]
  exact ⟨Complex.ext (by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hcos,
    Complex.neg_re, Complex.conj_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_neg])
    (by rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hsin, Complex.neg_im,
      Complex.conj_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, neg_neg]), hcos, hsin⟩

/-- Whole-crack Westergaard $J$-integral cancellation (Erratum 3, `\ref{EM6xSZ}`): on any
circle $|z| = R > a \ge 0$ enclosing both tips of $[-a, a]$, the exact Westergaard contour
integral `circleWestergaardRiceJIntegral E ν a σ₀ R` vanishes identically. -/
theorem circleWestergaardRiceJIntegral_eq_zero (E ν σ₀ : ℝ) {a R : ℝ} (ha : 0 ≤ a) (hR : a < R) :
    circleWestergaardRiceJIntegral E ν a σ₀ R = 0 := by
  rw [circleWestergaardRiceJIntegral_def]
  have hRa : |a| < R := by rwa [abs_of_nonneg ha]
  let f : ℝ → ℝ := fun θ ↦
    westergaardRiceJIntegrand E ν a σ₀ (circlePt R θ) ![Real.cos θ, Real.sin θ]
  have hf_cont : Continuous f := by
    have hs := continuous_circle_westergaardStress hRa σ₀
    have hW : Continuous fun θ ↦ planeStrainEnergyDensity E ν
        (planeStrainCompliance E ν (westergaardStress a σ₀ (circlePt R θ))) := by
      have heq : ∀ θ, planeStrainEnergyDensity E ν
          (planeStrainCompliance E ν (westergaardStress a σ₀ (circlePt R θ))) =
          Elasticity.shearModulus E ν *
            ((planeStrainCompliance E ν (westergaardStress a σ₀ (circlePt R θ)) 0 0) ^ 2 +
              (planeStrainCompliance E ν (westergaardStress a σ₀ (circlePt R θ)) 1 1) ^ 2 +
              2 * (planeStrainCompliance E ν (westergaardStress a σ₀ (circlePt R θ)) 0 1) ^ 2) +
            (Elasticity.lameFirstParam E ν / 2) *
              (planeStrainCompliance E ν (westergaardStress a σ₀ (circlePt R θ)) 0 0 +
                planeStrainCompliance E ν (westergaardStress a σ₀ (circlePt R θ)) 1 1) ^ 2 :=
        fun θ ↦ planeStrainEnergyDensity_eq E ν
          (isSymm_planeStrainCompliance (isSymm_westergaardStress a σ₀ (circlePt R θ)))
      simp_rw [heq, planeStrainCompliance_apply_zero_zero, planeStrainCompliance_apply_one_one,
        planeStrainCompliance_apply_zero_one]
      have hs00 := hs 0 0; have hs01 := hs 0 1; have hs11 := hs 1 1; fun_prop
    obtain ⟨hj00, hj10⟩ := continuousOn_planarJacobian_westergaardDisp_col0 E ν ha σ₀
    have hdu0 := hj00.comp_continuous (by fun_prop) (circlePt_mem_compl_crackSlit ha hR)
    have hdu1 := hj10.comp_continuous (by fun_prop) (circlePt_mem_compl_crackSlit ha hR)
    have hs00 := hs 0 0; have hs01 := hs 0 1; have hs10 := hs 1 0; have hs11 := hs 1 1
    simp only [f, westergaardRiceJIntegrand_def, riceJIntegrand_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop
  have hrefl (θ : ℝ) : westergaardRiceJIntegrand E ν a σ₀ (-starRingEnd ℂ (circlePt R θ))
      ![-Real.cos θ, Real.sin θ] = -f θ := by
    have hz := circlePt_mem_compl_crackSlit ha hR θ
    obtain ⟨hs00, hs11, hs01⟩ := westergaardStress_reflect_re ha σ₀ hz
    have hs10 : westergaardStress a σ₀ (-starRingEnd ℂ (circlePt R θ)) 1 0 =
        -westergaardStress a σ₀ (circlePt R θ) 1 0 := by
      simpa only [westergaardStress_apply_one_zero, westergaardStress_apply_zero_one] using hs01
    obtain ⟨hdu0, hdu1⟩ := planarJacobian_westergaardDisp_reflect_re E ν ha σ₀ hz
    have hW : planeStrainEnergyDensity E ν
          (planeStrainCompliance E ν (westergaardStress a σ₀ (-starRingEnd ℂ (circlePt R θ)))) =
        planeStrainEnergyDensity E ν
          (planeStrainCompliance E ν (westergaardStress a σ₀ (circlePt R θ))) := by
      rw [planeStrainEnergyDensity_eq E ν (isSymm_planeStrainCompliance
          (isSymm_westergaardStress a σ₀ _)),
        planeStrainEnergyDensity_eq E ν (isSymm_planeStrainCompliance
          (isSymm_westergaardStress a σ₀ _))]
      simp only [planeStrainCompliance_apply_zero_zero, planeStrainCompliance_apply_one_one,
        planeStrainCompliance_apply_zero_one, hs00, hs11, hs01]; ring
    dsimp only [f]; rw [westergaardRiceJIntegrand_def, westergaardRiceJIntegrand_def, hW]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      riceJIntegrand_reflect (n := ![Real.cos θ, Real.sin θ])
        (du1 := fun i ↦ planarJacobian (westergaardDisp E ν a σ₀) (circlePt R θ) i 0)
        (du1Refl := fun i ↦
          planarJacobian (westergaardDisp E ν a σ₀) (-starRingEnd ℂ (circlePt R θ)) i 0)
        hs00 hs01 hs10 hs11 hdu0 hdu1
  rw [wholeCrackJIntegral_eq_zero hf_cont
    (fun θ _ ↦ by
      dsimp only [f]; rw [circlePt_reflect_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub]; exact hrefl θ)
    (fun θ _ ↦ by
      obtain ⟨hz, hcos, hsin⟩ := circlePt_reflect_three_pi_sub R θ
      dsimp only [f]; rw [hz, hcos, hsin]; exact hrefl θ), mul_zero]

end RiceJIntegral

/-! ### 2. Mode-I Stress Intensity Factor, Irwin Release Rate, and Exact Potential -/

section StressIntensityAndPotential

/-- Mode-I stress intensity factor $K_{\mathrm{I}} = \sigma_0 \sqrt{\pi a}$ (`\ref{4qJQQx}`). -/
def modeISIF (σ₀ a : ℝ) : ℝ :=
  σ₀ * Real.sqrt (Real.pi * a)

theorem modeISIF_def (σ₀ a : ℝ) :
    modeISIF σ₀ a = σ₀ * Real.sqrt (Real.pi * a) := by rfl

theorem modeISIF_sq (σ₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    modeISIF σ₀ a ^ 2 = Real.pi * a * σ₀ ^ 2 := by
  rw [modeISIF_def, mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le ha)]; ring

private lemma real_mul_sqrt_div_pos {r₁ r₂ : ℝ} (hr1 : 0 < r₁) :
    r₁ * Real.sqrt (r₂ / r₁) = Real.sqrt (r₁ * r₂) := by
  rw [show r₁ * r₂ = r₁ ^ 2 * (r₂ / r₁) by field_simp [hr1.ne'],
    Real.sqrt_mul (sq_nonneg r₁), Real.sqrt_sq hr1.le]

/-- Ahead-of-tip stress intensity limit (`\ref{4qJQQx}`): for $a > 0$, along the crack-line
extension $z = a + \delta$ ($\delta \to 0^+$),
$\lim_{\delta \to 0^+} \sqrt{2\pi \delta}\,\sigma_{22}(a + \delta, 0) = K_{\mathrm{I}} =
\sigma_0 \sqrt{\pi a}$. -/
theorem tendsto_modeI_stress_ahead_tip {a : ℝ} (ha : 0 < a) (σ₀ : ℝ) :
    Tendsto (fun δ : ℝ ↦ Real.sqrt (2 * Real.pi * δ) *
      westergaardStress a σ₀ ((a + δ : ℝ) : ℂ) 1 1) (𝓝[>] 0) (𝓝 (modeISIF σ₀ a)) := by
  have hform : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Real.sqrt (2 * Real.pi * δ) * westergaardStress a σ₀ ((a + δ : ℝ) : ℂ) 1 1 =
        σ₀ * Real.sqrt (2 * Real.pi) * (a + δ) / Real.sqrt (2 * a + δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hsub : ((a + δ : ℝ) : ℂ) - (a : ℂ) = (δ : ℂ) := by push_cast; ring
    have hadd : ((a + δ : ℝ) : ℂ) + (a : ℂ) = ((2 * a + δ : ℝ) : ℂ) := by push_cast; ring
    have hg : westergaardSqrt a ((a + δ : ℝ) : ℂ) = ((Real.sqrt (δ * (2 * a + δ)) : ℝ) : ℂ) := by
      rw [westergaardSqrt_def, hsub, hadd, ← Complex.ofReal_div,
        complex_sqrt_ofReal_nonneg (div_nonneg (by linarith) hδ.le), ← Complex.ofReal_mul,
        real_mul_sqrt_div_pos hδ]
    have hZ : westergaardZ a σ₀ ((a : ℂ) + (δ : ℂ)) =
        ((σ₀ * (a + δ) / Real.sqrt (δ * (2 * a + δ)) : ℝ) : ℂ) := by
      have haδ : (a : ℂ) + (δ : ℂ) = ((a + δ : ℝ) : ℂ) := by push_cast; ring
      rw [westergaardZ_def, haδ, hg]; push_cast; ring
    have hstress : westergaardStress a σ₀ ((a + δ : ℝ) : ℂ) 1 1 =
        σ₀ * (a + δ) / Real.sqrt (δ * (2 * a + δ)) := by
      simp [westergaardStress_apply_one_one, hZ]
    rw [hstress, Real.sqrt_mul (by positivity) δ, Real.sqrt_mul hδ.le (2 * a + δ)]
    field_simp [Real.sqrt_ne_zero'.mpr hδ, Real.sqrt_ne_zero'.mpr (by linarith : 0 < 2 * a + δ)]
  refine Tendsto.congr' (EventuallyEq.symm hform) ?_
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun δ : ℝ ↦ σ₀ * Real.sqrt (2 * Real.pi) * (a + δ) / Real.sqrt (2 * a + δ))
      (𝓝[>] 0) (𝓝 (σ₀ * Real.sqrt (2 * Real.pi) * (a + 0) / Real.sqrt (2 * a + 0))) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add hid)).div
      (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add hid))
      (Real.sqrt_ne_zero'.mpr (by linarith)))
  convert hlim using 2
  rw [add_zero, add_zero, modeISIF_def, Real.sqrt_mul zero_le_two a,
    Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_mul Real.pi_pos.le a]
  conv_rhs => rw [← Real.sq_sqrt ha.le, sq]
  field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, Real.sqrt_ne_zero'.mpr ha]
  rw [Real.sqrt_sq (Real.sqrt_nonneg a)]

/-- Total Irwin energy release rate $G = -\partial \Pi / \partial a = 2\frac{1-\nu^2}{E}
K_{\mathrm{I}}^2$ summed over both tips of the central slit crack (`\ref{xEXTNj}`). -/
def irwinEnergyReleaseRate (E ν σ₀ a : ℝ) : ℝ :=
  2 * ((1 - ν ^ 2) / E) * modeISIF σ₀ a ^ 2

theorem irwinEnergyReleaseRate_def (E ν σ₀ a : ℝ) :
    irwinEnergyReleaseRate E ν σ₀ a = 2 * ((1 - ν ^ 2) / E) * modeISIF σ₀ a ^ 2 := by rfl

theorem irwinEnergyReleaseRate_eq (E ν σ₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    irwinEnergyReleaseRate E ν σ₀ a = 2 * ((1 - ν ^ 2) / E) * Real.pi * a * σ₀ ^ 2 := by
  rw [irwinEnergyReleaseRate_def, modeISIF_sq σ₀ ha]; ring

/-- Concrete Erratum 3 witness (`\ref{EM6xSZ}` vs `\ref{xEXTNj}`): for any physical elastic
constants ($E > 0$, $-1 < \nu < 1$), nonzero loading $\sigma_0 \ne 0$, crack length $a > 0$, and
enclosing circle radius $R > a$, `circleWestergaardRiceJIntegral E ν a σ₀ R = 0` strictly differs
from `irwinEnergyReleaseRate E ν σ₀ a > 0`. -/
theorem circleWestergaardRiceJIntegral_ne_irwinEnergyReleaseRate {E ν a σ₀ R : ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1) (hσ : σ₀ ≠ 0) (ha : 0 < a) (hR : a < R) :
    circleWestergaardRiceJIntegral E ν a σ₀ R ≠ irwinEnergyReleaseRate E ν σ₀ a := by
  rw [circleWestergaardRiceJIntegral_eq_zero E ν σ₀ ha.le hR,
    irwinEnergyReleaseRate_eq E ν σ₀ ha.le]
  have h1ν : 0 < 1 - ν ^ 2 := by nlinarith
  exact (mul_pos (mul_pos (mul_pos (mul_pos two_pos (div_pos h1ν hE)) Real.pi_pos) ha)
    (sq_pos_of_ne_zero hσ)).ne

/-- Exact potential energy $\Pi(a)$ (`\ref{exactPotential}`) of a domain of area $|\Omega|$ with a
central slit crack of length $2a$ under remote equibiaxial tension $\sigma_0$:
$\Pi(a) = -\frac{(1 - 2\nu)(1 + \nu)}{E}\sigma_0^2 |\Omega| -
\frac{1 - \nu^2}{E}\pi a^2 \sigma_0^2$. -/
def exactWestergaardPotential (E ν σ₀ areaΩ a : ℝ) : ℝ :=
  -farFieldStrainEnergyDensity E ν σ₀ * areaΩ - ((1 - ν ^ 2) / E) * Real.pi * a ^ 2 * σ₀ ^ 2

theorem exactWestergaardPotential_def (E ν σ₀ areaΩ a : ℝ) :
    exactWestergaardPotential E ν σ₀ areaΩ a =
      -farFieldStrainEnergyDensity E ν σ₀ * areaΩ -
        ((1 - ν ^ 2) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 := by rfl

/-- Crack-free initial value $\Pi(0) = -W_0 |\Omega|$ (`\ref{fr6uMc1}`). -/
@[simp, grind =]
theorem exactWestergaardPotential_zero (E ν σ₀ areaΩ : ℝ) :
    exactWestergaardPotential E ν σ₀ areaΩ 0 = -farFieldStrainEnergyDensity E ν σ₀ * areaΩ := by
  simp [exactWestergaardPotential_def]

/-- Energy release rate derivative identity $-\partial \Pi / \partial a = G(a)$ (`\ref{xEXTNj}`). -/
theorem hasDerivAt_exactWestergaardPotential (E ν σ₀ areaΩ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (exactWestergaardPotential E ν σ₀ areaΩ) (-irwinEnergyReleaseRate E ν σ₀ a) a := by
  have hpow : HasDerivAt (fun s : ℝ ↦ (((1 - ν ^ 2) / E) * Real.pi * s ^ 2) * σ₀ ^ 2)
      ((((1 - ν ^ 2) / E) * Real.pi * (2 * a ^ 1)) * σ₀ ^ 2) a :=
    (((hasDerivAt_pow 2 a).const_mul (((1 - ν ^ 2) / E) * Real.pi)).mul_const (σ₀ ^ 2))
  have h1 : HasDerivAt (fun s : ℝ ↦ -farFieldStrainEnergyDensity E ν σ₀ * areaΩ -
      ((1 - ν ^ 2) / E) * Real.pi * s ^ 2 * σ₀ ^ 2)
      (0 - (((1 - ν ^ 2) / E) * Real.pi * (2 * a ^ 1)) * σ₀ ^ 2) a :=
    (hasDerivAt_const a _).sub hpow
  rw [funext (exactWestergaardPotential_def E ν σ₀ areaΩ)]
  refine h1.congr_deriv ?_; rw [irwinEnergyReleaseRate_eq E ν σ₀ ha]; ring

/-- Integration of the energy release rate from $0$ to $a$ with initial condition `\ref{fr6uMc1}`
yields `\ref{exactPotential}` identically. -/
theorem integral_irwinEnergyReleaseRate (E ν σ₀ areaΩ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    exactWestergaardPotential E ν σ₀ areaΩ 0 -
      ∫ s in (0 : ℝ)..a, irwinEnergyReleaseRate E ν σ₀ s =
      exactWestergaardPotential E ν σ₀ areaΩ a := by
  have hcont : Continuous (fun s : ℝ ↦ -irwinEnergyReleaseRate E ν σ₀ s) := by
    simp_rw [irwinEnergyReleaseRate_def, modeISIF_def]; fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ by
      rw [Set.uIcc_of_le ha] at hs; exact hasDerivAt_exactWestergaardPotential E ν σ₀ areaΩ hs.1)
    (hcont.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_neg] at hint; linarith

end StressIntensityAndPotential

/-! ### 3. Clapeyron Potential Energy, Exact Circle Work Limits, and Griffith Energy -/

section ClapeyronAndGriffith

/-- Clapeyron's theorem: for any linear elastic body with bilinear strain energy
$U(u) = \frac{1}{2} B(u, u)$ and external traction work $W_{\mathrm{ext}}(u) = \ell(u)$ in
virtual-work equilibrium $B(u, v) = \ell(v)$, the total potential energy
$\Pi(u) = U(u) - W_{\mathrm{ext}}(u)$ equals $-U(u) = -\frac{1}{2} W_{\mathrm{ext}}(u)$. -/
theorem clapeyron_potential_eq_neg_strainEnergy {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ) {u : V}
    (heq : ∀ v : V, B u v = ℓ v) :
    ((1 / 2 : ℝ) * B u u - ℓ u = -((1 / 2 : ℝ) * B u u)) ∧
    ((1 / 2 : ℝ) * B u u - ℓ u = -(1 / 2 : ℝ) * ℓ u) := by
  rw [(heq u).symm]; exact ⟨by ring, by ring⟩

/-- Radial projection $u^{(1)} \cdot n(\theta)$ of the $O(a^2/R)$ displacement correction. -/
theorem westergaardFirstOrderDisp_dot_normal (E ν σ₀ R a θ : ℝ) :
    (westergaardFirstOrderDisp E ν σ₀ R a θ).1 * Real.cos θ +
      (westergaardFirstOrderDisp E ν σ₀ R a θ).2 * Real.sin θ =
      ((1 + ν) / E) * (σ₀ * a ^ 2 / (2 * R)) *
        (-(1 - 2 * ν) * Real.cos θ ^ 2 + (3 - 2 * ν) * Real.sin θ ^ 2) := by
  simp only [westergaardFirstOrderDisp_def, Real.sin_two_mul, Real.cos_two_mul]; ring

/-- Radial projection $t^{(1)} \cdot n(\theta)$ of the $O(a^2/R^2)$ Westergaard traction
correction. -/
theorem westergaardFirstOrderTraction_dot_normal (σ₀ R a θ : ℝ) :
    (westergaardFirstOrderTraction σ₀ R a θ).1 * Real.cos θ +
      (westergaardFirstOrderTraction σ₀ R a θ).2 * Real.sin θ =
      (σ₀ * a ^ 2 / (2 * R ^ 2)) * (Real.cos (2 * θ) - 2 * Real.sin θ ^ 2) := by
  have htrig : (Real.cos (2 * θ) - 2 * Real.sin θ * Real.sin (3 * θ)) * Real.cos θ ^ 2 +
      4 * Real.sin θ * Real.cos (3 * θ) * Real.sin θ * Real.cos θ +
      (Real.cos (2 * θ) + 2 * Real.sin θ * Real.sin (3 * θ)) * Real.sin θ ^ 2 =
      Real.cos (2 * θ) - 2 * Real.sin θ ^ 2 := by
    have hpyth := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) := (Real.cos_two_mul' θ).symm
    have hsin2 : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
    have hsub : Real.sin (3 * θ) * Real.cos (2 * θ) - Real.cos (3 * θ) * Real.sin (2 * θ) =
        Real.sin θ := by rw [← Real.sin_sub, show 3 * θ - 2 * θ = θ by ring]
    calc (Real.cos (2 * θ) - 2 * Real.sin θ * Real.sin (3 * θ)) * Real.cos θ ^ 2 +
          4 * Real.sin θ * Real.cos (3 * θ) * Real.sin θ * Real.cos θ +
          (Real.cos (2 * θ) + 2 * Real.sin θ * Real.sin (3 * θ)) * Real.sin θ ^ 2
        = Real.cos (2 * θ) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
            2 * Real.sin θ * (Real.sin (3 * θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
              Real.cos (3 * θ) * (2 * Real.sin θ * Real.cos θ)) := by ring
      _ = Real.cos (2 * θ) * 1 - 2 * Real.sin θ * (Real.sin (3 * θ) * Real.cos (2 * θ) -
              Real.cos (3 * θ) * Real.sin (2 * θ)) := by rw [hpyth, hcos2, hsin2]
      _ = Real.cos (2 * θ) - 2 * Real.sin θ ^ 2 := by rw [hsub]; ring
  simp only [westergaardFirstOrderTraction_def]
  linear_combination (σ₀ * a ^ 2 / (2 * R ^ 2)) * htrig

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  rw [integral_cos_sq]; simp [Real.sin_two_mul]

private lemma integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  rw [integral_sin_sq]; simp [Real.sin_two_mul]

/-- Circle integral of the $O(a^2/R)$ dead-load boundary work $\oint_{|z|=R} (\sigma_0 n) \cdot
u^{(1)} \, ds = \frac{1 + \nu}{E}\pi a^2 \sigma_0^2$ ($R \ne 0$). -/
theorem circle_integral_deadLoad_firstOrderWork (E ν σ₀ : ℝ) {R : ℝ} (hR : R ≠ 0) (a : ℝ) :
    R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      σ₀ * ((westergaardFirstOrderDisp E ν σ₀ R a θ).1 * Real.cos θ +
        (westergaardFirstOrderDisp E ν σ₀ R a θ).2 * Real.sin θ) =
      ((1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 := by
  simp_rw [westergaardFirstOrderDisp_dot_normal]
  have h1 : (fun θ : ℝ ↦ σ₀ * (((1 + ν) / E) * (σ₀ * a ^ 2 / (2 * R)) *
      (-(1 - 2 * ν) * Real.cos θ ^ 2 + (3 - 2 * ν) * Real.sin θ ^ 2))) =
      fun θ : ℝ ↦ (σ₀ * (((1 + ν) / E) * (σ₀ * a ^ 2 / (2 * R)))) *
        ((-(1 - 2 * ν)) * Real.cos θ ^ 2 + (3 - 2 * ν) * Real.sin θ ^ 2) := by ext θ; ring
  have hc1 : Continuous fun θ : ℝ ↦ (-(1 - 2 * ν)) * Real.cos θ ^ 2 := by fun_prop
  have hc2 : Continuous fun θ : ℝ ↦ (3 - 2 * ν) * Real.sin θ ^ 2 := by fun_prop
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_two_pi, integral_sin_sq_two_pi]
  field_simp [hR]; ring

/-- Circle integral of the $O(a^2/R^2)$ Westergaard traction cross-work
$\oint_{|z|=R} (\sigma^{(1)} n) \cdot u^0 \, ds = -\frac{(1 - 2\nu)(1 + \nu)}{E}\pi a^2 \sigma_0^2$
($R \ne 0$). -/
theorem circle_integral_westergaardTraction_crossWork (E ν σ₀ : ℝ) {R : ℝ} (hR : R ≠ 0) (a : ℝ) :
    R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (farFieldStrain E ν σ₀ 0 0 * R) *
        ((westergaardFirstOrderTraction σ₀ R a θ).1 * Real.cos θ +
          (westergaardFirstOrderTraction σ₀ R a θ).2 * Real.sin θ) =
      -((1 - 2 * ν) * (1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 := by
  simp_rw [westergaardFirstOrderTraction_dot_normal]
  have h1 : (fun θ : ℝ ↦ (farFieldStrain E ν σ₀ 0 0 * R) *
      ((σ₀ * a ^ 2 / (2 * R ^ 2)) * (Real.cos (2 * θ) - 2 * Real.sin θ ^ 2))) =
      fun θ : ℝ ↦ ((farFieldStrain E ν σ₀ 0 0 * R) * (σ₀ * a ^ 2 / (2 * R ^ 2))) *
        (Real.cos θ ^ 2 - 3 * Real.sin θ ^ 2) := by
    ext θ; rw [Real.cos_two_mul]
    linear_combination ((farFieldStrain E ν σ₀ 0 0 * R) * (σ₀ * a ^ 2 / (2 * R ^ 2))) *
      Real.sin_sq_add_cos_sq θ
  have hc1 : Continuous fun θ : ℝ ↦ Real.cos θ ^ 2 := by fun_prop
  have hc2 : Continuous fun θ : ℝ ↦ 3 * Real.sin θ ^ 2 := by fun_prop
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos_sq_two_pi, integral_sin_sq_two_pi,
    farFieldStrain_eq_smul_one]
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
  field_simp [hR]; ring

/-- Boundary-traction erratum theorem (`\ref{fr6uMc}` vs `\ref{exactPotential}`):
on a large disk $B(0, R)$ of area $|\Omega| = \pi R^2$, using Clapeyron's theorem $\Pi = -U$
with $a$-dependent Westergaard boundary tractions $\sigma_W(x; a) n$ (`\ref{fr6uMc}`) produces
potential energy
$\Pi_W(a) = \Pi_{\mathrm{exact}}(a) + \frac{(1 - 2\nu)(1 + \nu)}{E}\pi a^2 \sigma_0^2$,
which strictly differs from `\ref{exactPotential}` whenever $E > 0$, $-1 < \nu < 1/2$,
$\sigma_0 \ne 0$, and $a \ne 0$ (whereas fixed dead-load tractions $\sigma_0 n$ of
`problem1.eps` recover `\ref{exactPotential}` exactly). -/
theorem clapeyron_deadLoad_vs_westergaardTraction_erratum {E ν σ₀ R a : ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (hR : R ≠ 0) (hσ : σ₀ ≠ 0) (ha : a ≠ 0) :
    let deadLoadWork := 2 * farFieldStrainEnergyDensity E ν σ₀ * (Real.pi * R ^ 2) +
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        σ₀ * ((westergaardFirstOrderDisp E ν σ₀ R a θ).1 * Real.cos θ +
          (westergaardFirstOrderDisp E ν σ₀ R a θ).2 * Real.sin θ)
    let westergaardTractionWork := deadLoadWork +
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (farFieldStrain E ν σ₀ 0 0 * R) *
          ((westergaardFirstOrderTraction σ₀ R a θ).1 * Real.cos θ +
            (westergaardFirstOrderTraction σ₀ R a θ).2 * Real.sin θ)
    let strainEnergy := (1 / 2 : ℝ) * westergaardTractionWork
    strainEnergy - deadLoadWork = exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a ∧
    strainEnergy - westergaardTractionWork =
      exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a +
        ((1 - 2 * ν) * (1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 ∧
    strainEnergy - westergaardTractionWork ≠
      exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a := by
  dsimp only
  rw [circle_integral_deadLoad_firstOrderWork E ν σ₀ hR a,
    circle_integral_westergaardTraction_crossWork E ν σ₀ hR a,
    exactWestergaardPotential_def, farFieldStrainEnergyDensity_def]
  refine ⟨by field_simp [hE.ne']; ring, by field_simp [hE.ne']; ring, fun h ↦ ?_⟩
  have h0 := sub_eq_zero.mpr h; field_simp [hE.ne'] at h0; ring_nf at h0
  have hpos : 0 < (1 - 2 * ν) * (1 + ν) * Real.pi * a ^ 2 * σ₀ ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) Real.pi_pos)
      (sq_pos_of_ne_zero ha)) (sq_pos_of_ne_zero hσ)
  linarith

/-- Exact fixed dead-load boundary work $\oint_{|z| = R} (\sigma_0 n) \cdot u \, ds$ on the
circle $|z| = R$ for the Mode-I Westergaard displacement `westergaardDisp`. -/
def circleDeadLoadWork (E ν a σ₀ R : ℝ) : ℝ :=
  R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((σ₀ * Real.cos θ) * (westergaardDisp E ν a σ₀ (circlePt R θ)).re +
      (σ₀ * Real.sin θ) * (westergaardDisp E ν a σ₀ (circlePt R θ)).im)

theorem circleDeadLoadWork_def (E ν a σ₀ R : ℝ) :
    circleDeadLoadWork E ν a σ₀ R =
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((σ₀ * Real.cos θ) *
            (westergaardDisp E ν a σ₀ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
          (σ₀ * Real.sin θ) *
            (westergaardDisp E ν a σ₀ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im) := by rfl

/-- Exact Westergaard traction boundary work $\oint_{|z| = R} (\sigma_W n) \cdot u \, ds$ on the
circle $|z| = R$ (`\ref{fr6uMc}`) for `westergaardStress` and `westergaardDisp`. -/
def circleWestergaardTractionWork (E ν a σ₀ R : ℝ) : ℝ :=
  R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((westergaardStress a σ₀ (circlePt R θ) *ᵥ ![Real.cos θ, Real.sin θ]) 0 *
        (westergaardDisp E ν a σ₀ (circlePt R θ)).re +
      (westergaardStress a σ₀ (circlePt R θ) *ᵥ ![Real.cos θ, Real.sin θ]) 1 *
        (westergaardDisp E ν a σ₀ (circlePt R θ)).im)

theorem circleWestergaardTractionWork_def (E ν a σ₀ R : ℝ) :
    circleWestergaardTractionWork E ν a σ₀ R =
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((westergaardStress a σ₀ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *ᵥ
              ![Real.cos θ, Real.sin θ]) 0 *
            (westergaardDisp E ν a σ₀ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
          (westergaardStress a σ₀ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *ᵥ
              ![Real.cos θ, Real.sin θ]) 1 *
            (westergaardDisp E ν a σ₀ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im) := by
  rfl

private abbrev deadApproxIntegrand (E ν σ₀ R a θ : ℝ) : ℝ :=
  (σ₀ * Real.cos θ) * (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
      (westergaardFirstOrderDisp E ν σ₀ R a θ).1) +
    (σ₀ * Real.sin θ) * (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
      (westergaardFirstOrderDisp E ν σ₀ R a θ).2)

private abbrev tracApproxIntegrand (E ν σ₀ R a θ : ℝ) : ℝ :=
  deadApproxIntegrand E ν σ₀ R a θ +
    ((westergaardFirstOrderTraction σ₀ R a θ).1 * (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ)) +
      (westergaardFirstOrderTraction σ₀ R a θ).2 * (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ)))

private lemma lt_of_max_one_two_abs_le {a R : ℝ} (hR : max 1 (2 * |a|) ≤ R) : |a| < R := by
  linarith [(le_max_left _ _).trans hR, (le_max_right _ _).trans hR, abs_nonneg a]

private lemma circle_work_sub_bound {f g : ℝ → ℝ} {R G B : ℝ} (hR : 0 < R)
    (hf : Continuous f) (hg : Continuous g)
    (hG : R * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = G)
    (hdiff : ∀ θ : ℝ, |f θ - g θ| ≤ B / R ^ 3) :
    |(R * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) - G| ≤ 2 * Real.pi * B / R ^ 2 := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint : |∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - g θ)| ≤ 2 * Real.pi * (B / R ^ 3) :=
    (intervalIntegral.abs_integral_le_integral_abs hpi).trans <|
      (intervalIntegral.integral_mono_on hpi ((hf.sub hg).abs.intervalIntegrable _ _)
        intervalIntegrable_const (fun θ _ ↦ hdiff θ)).trans_eq (by simp; ring)
  rw [← hG, ← mul_sub, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), abs_mul, abs_of_nonneg hR.le]
  calc R * |∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - g θ)|
      ≤ R * (2 * Real.pi * (B / R ^ 3)) := mul_le_mul_of_nonneg_left hint hR.le
    _ = 2 * Real.pi * B / R ^ 2 := by field_simp [hR.ne']

private lemma continuous_circle_westergaardDisp (E ν a σ₀ : ℝ) {R : ℝ} (hR : |a| < R) :
    (Continuous fun θ : ℝ ↦ (westergaardDisp E ν a σ₀ (circlePt R θ)).re) ∧
      (Continuous fun θ : ℝ ↦ (westergaardDisp E ν a σ₀ (circlePt R θ)).im) := by
  have hS := continuous_circle_westergaardSqrt hR
  have hZ := continuous_circle_westergaardZ hR σ₀
  exact ⟨by simp_rw [westergaardDisp_re]; fun_prop, by simp_rw [westergaardDisp_im]; fun_prop⟩

private lemma integral_circle_deadLoad_approx (E ν σ₀ R a : ℝ) (hR : R ≠ 0) :
    R * ∫ θ in (0 : ℝ)..(2 * Real.pi), deadApproxIntegrand E ν σ₀ R a θ =
      2 * farFieldStrainEnergyDensity E ν σ₀ * (Real.pi * R ^ 2) +
        ((1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 := by
  have h0 : (fun θ : ℝ ↦ (σ₀ * Real.cos θ) * (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ)) +
      (σ₀ * Real.sin θ) * (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ))) =
      fun _ : ℝ ↦ farFieldStrainEnergyDensity E ν σ₀ * R := by
    ext θ; rw [farFieldStrain_eq_smul_one, farFieldStrainEnergyDensity_def]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    linear_combination (((1 - 2 * ν) * (1 + ν) / E) * σ₀ ^ 2 * R) * Real.cos_sq_add_sin_sq θ
  have hsplit : ∀ θ : ℝ, deadApproxIntegrand E ν σ₀ R a θ =
      ((σ₀ * Real.cos θ) * (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ)) +
        (σ₀ * Real.sin θ) * (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ))) +
        σ₀ * ((westergaardFirstOrderDisp E ν σ₀ R a θ).1 * Real.cos θ +
          (westergaardFirstOrderDisp E ν σ₀ R a θ).2 * Real.sin θ) := fun θ ↦ by
    dsimp only [deadApproxIntegrand]; ring
  have hc1 : Continuous fun θ : ℝ ↦
      (σ₀ * Real.cos θ) * (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ)) +
        (σ₀ * Real.sin θ) * (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ)) := by fun_prop
  have hc2 : Continuous fun θ : ℝ ↦ σ₀ * ((westergaardFirstOrderDisp E ν σ₀ R a θ).1 * Real.cos θ +
      (westergaardFirstOrderDisp E ν σ₀ R a θ).2 * Real.sin θ) := by
    simp_rw [westergaardFirstOrderDisp_def]; fun_prop
  simp_rw [hsplit]; rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), mul_add, h0, intervalIntegral.integral_const, smul_eq_mul,
    circle_integral_deadLoad_firstOrderWork E ν σ₀ hR a]
  ring

/-- Quantitative $O(1/R^2)$ error bound for the exact fixed dead-load circle boundary work
`circleDeadLoadWork E ν a σ₀ R` relative to its two-term large-radius expansion. -/
theorem abs_circleDeadLoadWork_sub_approx_le (E ν a σ₀ : ℝ) {R : ℝ}
    (hR : max 1 (2 * |a|) ≤ R) :
    |circleDeadLoadWork E ν a σ₀ R -
      (2 * farFieldStrainEnergyDensity E ν σ₀ * (Real.pi * R ^ 2) +
        ((1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2)| ≤
      2 * Real.pi * (|(1 + ν) / E| * σ₀ ^ 2 * (|1 - 2 * ν| + 2 * |1 - ν| + 8) * a ^ 4) /
        R ^ 2 := by
  have hR_pos : 0 < R := by linarith [(le_max_left _ _).trans hR]
  have hRa : 2 * |a| ≤ R := (le_max_right _ _).trans hR
  obtain ⟨hre_c, him_c⟩ := continuous_circle_westergaardDisp E ν a σ₀ (lt_of_max_one_two_abs_le hR)
  have hcExact : Continuous fun θ : ℝ ↦ (σ₀ * Real.cos θ) *
      (westergaardDisp E ν a σ₀ (circlePt R θ)).re +
      (σ₀ * Real.sin θ) * (westergaardDisp E ν a σ₀ (circlePt R θ)).im :=
    ((continuous_const.mul Real.continuous_cos).mul hre_c).add
      ((continuous_const.mul Real.continuous_sin).mul him_c)
  have hcApprox : Continuous (deadApproxIntegrand E ν σ₀ R a) := by
    change Continuous fun θ ↦ (σ₀ * Real.cos θ) * (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
        (westergaardFirstOrderDisp E ν σ₀ R a θ).1) +
      (σ₀ * Real.sin θ) * (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
        (westergaardFirstOrderDisp E ν σ₀ R a θ).2)
    simp_rw [westergaardFirstOrderDisp_def]; fun_prop
  rw [circleDeadLoadWork_def]
  refine circle_work_sub_bound hR_pos hcExact hcApprox
    (integral_circle_deadLoad_approx E ν σ₀ R a hR_pos.ne') fun θ ↦ ?_
  obtain ⟨hre, him⟩ := westergaardDisp_circle_approx_bound E ν σ₀ hR_pos hRa θ
  dsimp only at hre him
  rw [show ((σ₀ * Real.cos θ) * (westergaardDisp E ν a σ₀ (circlePt R θ)).re +
        (σ₀ * Real.sin θ) * (westergaardDisp E ν a σ₀ (circlePt R θ)).im) -
      deadApproxIntegrand E ν σ₀ R a θ =
      (σ₀ * Real.cos θ) * ((westergaardDisp E ν a σ₀ (circlePt R θ)).re -
        (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
          (westergaardFirstOrderDisp E ν σ₀ R a θ).1)) +
      (σ₀ * Real.sin θ) * ((westergaardDisp E ν a σ₀ (circlePt R θ)).im -
        (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
          (westergaardFirstOrderDisp E ν σ₀ R a θ).2)) by ring]
  calc |(σ₀ * Real.cos θ) * _ + (σ₀ * Real.sin θ) * _|
      ≤ (|σ₀| * |Real.cos θ|) * |_ - _| + (|σ₀| * |Real.sin θ|) * |_ - _| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_mul, abs_mul])
    _ ≤ (|σ₀| * 1) * (|(1 + ν) / E| * (|1 - 2 * ν| + 4) * |σ₀| * a ^ 4 / R ^ 3) +
          (|σ₀| * 1) * (|(1 + ν) / E| * (2 * |1 - ν| + 4) * |σ₀| * a ^ 4 / R ^ 3) := by
        gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
    _ = |(1 + ν) / E| * σ₀ ^ 2 * (|1 - 2 * ν| + 2 * |1 - ν| + 8) * a ^ 4 / R ^ 3 := by
        rw [show (|σ₀| * 1) * (|(1 + ν) / E| * (|1 - 2 * ν| + 4) * |σ₀| * a ^ 4 / R ^ 3) +
            (|σ₀| * 1) * (|(1 + ν) / E| * (2 * |1 - ν| + 4) * |σ₀| * a ^ 4 / R ^ 3) =
            |(1 + ν) / E| * (|σ₀| * |σ₀|) * (|1 - 2 * ν| + 2 * |1 - ν| + 8) * a ^ 4 / R ^ 3 by
          ring, ← sq, sq_abs]

private lemma circle_firstOrder_abs_bounds (E ν a σ₀ : ℝ) {R : ℝ} (hR : 0 < R) (hRa : 2 * |a| ≤ R)
    (θ : ℝ) :
    let cE := |(1 + ν) / E|
    let k := |1 - 2 * ν| + |1 - ν| + 1
    |(westergaardFirstOrderTraction σ₀ R a θ).1| ≤ 5 * |σ₀| * a ^ 2 / (2 * R ^ 2) ∧
    |(westergaardFirstOrderTraction σ₀ R a θ).2| ≤ 5 * |σ₀| * a ^ 2 / (2 * R ^ 2) ∧
    |(westergaardFirstOrderDisp E ν σ₀ R a θ).1| ≤ cE * (|σ₀| * a ^ 2 / (2 * R)) * (2 * k) ∧
    |(westergaardFirstOrderDisp E ν σ₀ R a θ).2| ≤ cE * (|σ₀| * a ^ 2 / (2 * R)) * (3 * k) ∧
    |σ₀ * Real.cos θ + (westergaardFirstOrderTraction σ₀ R a θ).1| ≤ 2 * |σ₀| ∧
    |σ₀ * Real.sin θ + (westergaardFirstOrderTraction σ₀ R a θ).2| ≤ 2 * |σ₀| := by
  dsimp only
  set cE := |(1 + ν) / E|
  set k := |1 - 2 * ν| + |1 - ν| + 1
  have hcEsR : 0 ≤ cE * (|σ₀| * a ^ 2 / (2 * R)) := by positivity
  have ha4_sq : 4 * a ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have h5 (x y z w u v : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1)
      (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |(x + 2 * y * z) * w + (2 * y * u) * v| ≤ 5 :=
    (abs_add_le _ _).trans <| by
      simp only [abs_mul, abs_two]
      calc |x + 2 * y * z| * |w| + 2 * |y| * |u| * |v|
          ≤ (|x| + 2 * |y| * |z|) * |w| + 2 * |y| * |u| * |v| := by
            gcongr; exact (abs_add_le _ _).trans (by simp only [abs_mul, abs_two, le_rfl])
        _ ≤ (1 + 2 * 1 * 1) * 1 + 2 * 1 * 1 * 1 := by gcongr
        _ = 5 := by norm_num
  have hfac_t : |σ₀ * a ^ 2 / (2 * R ^ 2)| = |σ₀| * a ^ 2 / (2 * R ^ 2) := by
    rw [abs_div, abs_mul, abs_sq, abs_mul, abs_two, abs_sq]
  have ht1_0 : |(westergaardFirstOrderTraction σ₀ R a θ).1| ≤ 5 * |σ₀| * a ^ 2 / (2 * R ^ 2) := by
    rw [westergaardFirstOrderTraction_def, abs_mul, hfac_t]
    have ht := h5 (Real.cos (2 * θ)) (Real.sin θ) (-Real.sin (3 * θ)) (Real.cos θ)
      (Real.cos (3 * θ)) (Real.sin θ) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
      (by simpa using Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    rw [show Real.cos (2 * θ) + 2 * Real.sin θ * -Real.sin (3 * θ) =
      Real.cos (2 * θ) - 2 * Real.sin θ * Real.sin (3 * θ) by ring] at ht
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
  have ht1_1 : |(westergaardFirstOrderTraction σ₀ R a θ).2| ≤ 5 * |σ₀| * a ^ 2 / (2 * R ^ 2) := by
    rw [westergaardFirstOrderTraction_def, abs_mul, hfac_t,
      add_comm ((2 * Real.sin θ * Real.cos (3 * θ)) * Real.cos θ)]
    have ht := h5 (Real.cos (2 * θ)) (Real.sin θ) (Real.sin (3 * θ)) (Real.sin θ)
      (Real.cos (3 * θ)) (Real.cos θ) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
  have hfac_u : |((1 + ν) / E) * (σ₀ * a ^ 2 / (2 * R))| = cE * (|σ₀| * a ^ 2 / (2 * R)) := by
    rw [abs_mul]; congr 1; rw [abs_div, abs_mul, abs_sq, abs_mul, abs_two, abs_of_nonneg hR.le]
  have hu1_0 : |(westergaardFirstOrderDisp E ν σ₀ R a θ).1| ≤
      cE * (|σ₀| * a ^ 2 / (2 * R)) * (2 * k) := by
    rw [westergaardFirstOrderDisp_def, abs_mul, hfac_u]
    have htrig : |-(1 - 2 * ν) * Real.cos θ + Real.sin θ * Real.sin (2 * θ)| ≤ 2 * k :=
      (abs_add_le _ _).trans <| by
        simp only [abs_mul, abs_neg]
        calc |1 - 2 * ν| * |Real.cos θ| + |Real.sin θ| * |Real.sin (2 * θ)|
            ≤ |1 - 2 * ν| * 1 + 1 * 1 := by
              gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _;
                exact Real.abs_sin_le_one _]
          _ ≤ 2 * k := by dsimp only [k]; linarith [abs_nonneg (1 - 2 * ν), abs_nonneg (1 - ν)]
    exact mul_le_mul_of_nonneg_left htrig hcEsR
  have hu1_1 : |(westergaardFirstOrderDisp E ν σ₀ R a θ).2| ≤
      cE * (|σ₀| * a ^ 2 / (2 * R)) * (3 * k) := by
    rw [westergaardFirstOrderDisp_def, abs_mul, hfac_u]
    have htrig : |2 * (1 - ν) * Real.sin θ - Real.sin θ * Real.cos (2 * θ)| ≤ 3 * k :=
      (abs_sub _ _).trans <| by
        simp only [abs_mul, abs_two]
        calc 2 * |1 - ν| * |Real.sin θ| + |Real.sin θ| * |Real.cos (2 * θ)|
            ≤ 2 * |1 - ν| * 1 + 1 * 1 := by
              gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_sin_le_one _;
                exact Real.abs_cos_le_one _]
          _ ≤ 3 * k := by dsimp only [k]; linarith [abs_nonneg (1 - 2 * ν), abs_nonneg (1 - ν)]
    exact mul_le_mul_of_nonneg_left htrig hcEsR
  have ht0_bd : |σ₀ * Real.cos θ + (westergaardFirstOrderTraction σ₀ R a θ).1| ≤ 2 * |σ₀| :=
    (abs_add_le _ _).trans <| by
      have h5b : 5 * |σ₀| * a ^ 2 / (2 * R ^ 2) ≤ |σ₀| := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg σ₀]
      have hcos : |σ₀ * Real.cos θ| ≤ |σ₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
      linarith
  have ht1_bd : |σ₀ * Real.sin θ + (westergaardFirstOrderTraction σ₀ R a θ).2| ≤ 2 * |σ₀| :=
    (abs_add_le _ _).trans <| by
      have h5b : 5 * |σ₀| * a ^ 2 / (2 * R ^ 2) ≤ |σ₀| := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg σ₀]
      have hsin : |σ₀ * Real.sin θ| ≤ |σ₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)
      linarith
  exact ⟨ht1_0, ht1_1, hu1_0, hu1_1, ht0_bd, ht1_bd⟩

private lemma real_dot_approx_bound {t₀ t₁ u₀ u₁ t₀' t₁' u₀' u₁' c₀ c₁ : ℝ}
    {Bt Bu₀ Bu₁ Bt' Bdu₀ Bdu₁ Bc : ℝ}
    (ht0 : |t₀ - t₀'| ≤ Bt) (ht1 : |t₁ - t₁'| ≤ Bt) (hu0 : |u₀| ≤ Bu₀) (hu1 : |u₁| ≤ Bu₁)
    (ht0' : |t₀'| ≤ Bt') (ht1' : |t₁'| ≤ Bt') (hdu0 : |u₀ - u₀'| ≤ Bdu₀)
    (hdu1 : |u₁ - u₁'| ≤ Bdu₁) (hc : |c₀ + c₁| ≤ Bc) :
    |(t₀ * u₀ + t₁ * u₁) - ((t₀' * u₀' + t₁' * u₁') - (c₀ + c₁))| ≤
      Bt * (Bu₀ + Bu₁) + Bt' * (Bdu₀ + Bdu₁) + Bc := by
  have hBt : 0 ≤ Bt := (abs_nonneg _).trans ht0
  have hBt' : 0 ≤ Bt' := (abs_nonneg _).trans ht0'
  have heq : (t₀ * u₀ + t₁ * u₁) - ((t₀' * u₀' + t₁' * u₁') - (c₀ + c₁)) =
      ((t₀ - t₀') * u₀ + (t₁ - t₁') * u₁) + (t₀' * (u₀ - u₀') + t₁' * (u₁ - u₁')) + (c₀ + c₁) := by
    ring
  have h1 : |(t₀ - t₀') * u₀ + (t₁ - t₁') * u₁| ≤ Bt * (Bu₀ + Bu₁) := by
    calc |(t₀ - t₀') * u₀ + (t₁ - t₁') * u₁|
        ≤ |(t₀ - t₀') * u₀| + |(t₁ - t₁') * u₁| := abs_add_le _ _
      _ = |t₀ - t₀'| * |u₀| + |t₁ - t₁'| * |u₁| := by rw [abs_mul, abs_mul]
      _ ≤ Bt * Bu₀ + Bt * Bu₁ := by
          gcongr
      _ = Bt * (Bu₀ + Bu₁) := by ring
  have h2 : |t₀' * (u₀ - u₀') + t₁' * (u₁ - u₁')| ≤ Bt' * (Bdu₀ + Bdu₁) := by
    calc |t₀' * (u₀ - u₀') + t₁' * (u₁ - u₁')|
        ≤ |t₀' * (u₀ - u₀')| + |t₁' * (u₁ - u₁')| := abs_add_le _ _
      _ = |t₀'| * |u₀ - u₀'| + |t₁'| * |u₁ - u₁'| := by rw [abs_mul, abs_mul]
      _ ≤ Bt' * Bdu₀ + Bt' * Bdu₁ := by gcongr
      _ = Bt' * (Bdu₀ + Bdu₁) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans <| add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) hc

private lemma circle_traction_diff_bound (E ν a σ₀ : ℝ) {R : ℝ} (hR : 0 < R) (hRa : 2 * |a| ≤ R)
    (θ : ℝ) :
    |((westergaardStress a σ₀ (circlePt R θ) *ᵥ ![Real.cos θ, Real.sin θ]) 0 *
          (westergaardDisp E ν a σ₀ (circlePt R θ)).re +
        (westergaardStress a σ₀ (circlePt R θ) *ᵥ ![Real.cos θ, Real.sin θ]) 1 *
          (westergaardDisp E ν a σ₀ (circlePt R θ)).im) -
      tracApproxIntegrand E ν σ₀ R a θ| ≤
      500 * (|(1 + ν) / E| * σ₀ ^ 2 * a ^ 4 * (|1 - 2 * ν| + |1 - ν| + 1)) / R ^ 3 := by
  set cE := |(1 + ν) / E|
  set k := |1 - 2 * ν| + |1 - ν| + 1
  have hk : 1 ≤ k := by dsimp only [k]; linarith [abs_nonneg (1 - 2 * ν), abs_nonneg (1 - ν)]
  have ha4_sq : 4 * a ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have ha2_R : a ^ 2 / (2 * R) ≤ R := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have ha4_R3 : a ^ 4 / R ^ 3 ≤ R := by
    have : a ^ 4 ≤ R ^ 4 / 16 := by nlinarith [sq_nonneg a, sq_nonneg R]
    rw [div_le_iff₀ (pow_pos hR 3)]; nlinarith
  obtain ⟨hdu0, hdu1⟩ := westergaardDisp_circle_approx_bound E ν σ₀ hR hRa θ
  dsimp only at hdu0 hdu1
  have hcEs : 0 ≤ cE * |σ₀| * a ^ 4 / R ^ 3 := by positivity
  have hdu0' : |(westergaardDisp E ν a σ₀ (circlePt R θ)).re -
      (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
        (westergaardFirstOrderDisp E ν σ₀ R a θ).1)| ≤ cE * (5 * k) * |σ₀| * a ^ 4 / R ^ 3 :=
    hdu0.trans <| by
      rw [show cE * (|1 - 2 * ν| + 4) * |σ₀| * a ^ 4 / R ^ 3 =
          (cE * |σ₀| * a ^ 4 / R ^ 3) * (|1 - 2 * ν| + 4) by ring,
        show cE * (5 * k) * |σ₀| * a ^ 4 / R ^ 3 = (cE * |σ₀| * a ^ 4 / R ^ 3) * (5 * k) by ring]
      exact mul_le_mul_of_nonneg_left (by dsimp only [k]; linarith [abs_nonneg (1 - ν)]) hcEs
  have hdu1' : |(westergaardDisp E ν a σ₀ (circlePt R θ)).im -
      (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
        (westergaardFirstOrderDisp E ν σ₀ R a θ).2)| ≤ cE * (6 * k) * |σ₀| * a ^ 4 / R ^ 3 :=
    hdu1.trans <| by
      rw [show cE * (2 * |1 - ν| + 4) * |σ₀| * a ^ 4 / R ^ 3 =
          (cE * |σ₀| * a ^ 4 / R ^ 3) * (2 * |1 - ν| + 4) by ring,
        show cE * (6 * k) * |σ₀| * a ^ 4 / R ^ 3 = (cE * |σ₀| * a ^ 4 / R ^ 3) * (6 * k) by ring]
      exact mul_le_mul_of_nonneg_left (by dsimp only [k]; linarith [abs_nonneg (1 - 2 * ν)]) hcEs
  have hdt0 := westergaardStress_circle_mulVec_approx_bound σ₀ hR hRa θ 0
  have hdt1 := westergaardStress_circle_mulVec_approx_bound σ₀ hR hRa θ 1
  dsimp only at hdt0 hdt1
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hdt0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at hdt1
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hdt0 hdt1
  obtain ⟨ht1_0, ht1_1, hu1_0, hu1_1, ht0_bd, ht1_bd⟩ :=
    circle_firstOrder_abs_bounds E ν a σ₀ hR hRa θ
  have hff_bd (t : ℝ) (ht : |t| ≤ 1) :
      |((1 - 2 * ν) * (1 + ν) / E) * σ₀ * (R * t)| ≤ cE * |σ₀| * k * R := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hR.le,
      show |(1 - 2 * ν) * (1 + ν) / E| = cE * |1 - 2 * ν| by
        simp only [cE, abs_mul, abs_div]; ring]
    have hk1 : |1 - 2 * ν| ≤ k := by dsimp only [k]; linarith [abs_nonneg (1 - ν)]
    calc cE * |1 - 2 * ν| * |σ₀| * (R * |t|) ≤ cE * k * |σ₀| * (R * 1) := by gcongr
      _ = cE * |σ₀| * k * R := by ring
  have hu0_re : |farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ)| ≤ cE * |σ₀| * k * R := by
    rw [farFieldStrain_eq_smul_one]; simpa using hff_bd (Real.cos θ) (Real.abs_cos_le_one θ)
  have hu0_im : |farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ)| ≤ cE * |σ₀| * k * R := by
    rw [farFieldStrain_eq_smul_one]; simpa using hff_bd (Real.sin θ) (Real.abs_sin_le_one θ)
  have hu_re_bd : |(westergaardDisp E ν a σ₀ (circlePt R θ)).re| ≤ cE * |σ₀| * (8 * k) * R := by
    have h1 : |(westergaardFirstOrderDisp E ν σ₀ R a θ).1| ≤ cE * |σ₀| * (2 * k) * R := by
      calc |(westergaardFirstOrderDisp E ν σ₀ R a θ).1|
          ≤ cE * (|σ₀| * a ^ 2 / (2 * R)) * (2 * k) := hu1_0
        _ = cE * |σ₀| * (2 * k) * (a ^ 2 / (2 * R)) := by ring
        _ ≤ cE * |σ₀| * (2 * k) * R := by gcongr
    have h2 : |(westergaardDisp E ν a σ₀ (circlePt R θ)).re -
          (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
            (westergaardFirstOrderDisp E ν σ₀ R a θ).1)| ≤ cE * |σ₀| * (5 * k) * R := by
      calc |(westergaardDisp E ν a σ₀ (circlePt R θ)).re -
            (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
              (westergaardFirstOrderDisp E ν σ₀ R a θ).1)|
          ≤ cE * |σ₀| * (5 * k) * (a ^ 4 / R ^ 3) := hdu0'.trans_eq (by ring)
        _ ≤ cE * |σ₀| * (5 * k) * R := by gcongr
    calc |(westergaardDisp E ν a σ₀ (circlePt R θ)).re|
        = |(farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
            (westergaardFirstOrderDisp E ν σ₀ R a θ).1) +
            ((westergaardDisp E ν a σ₀ (circlePt R θ)).re -
              (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
                (westergaardFirstOrderDisp E ν σ₀ R a θ).1))| := by ring_nf
      _ ≤ |farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ)| +
            |(westergaardFirstOrderDisp E ν σ₀ R a θ).1| +
            |(westergaardDisp E ν a σ₀ (circlePt R θ)).re -
              (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
                (westergaardFirstOrderDisp E ν σ₀ R a θ).1)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ cE * |σ₀| * k * R + cE * |σ₀| * (2 * k) * R + cE * |σ₀| * (5 * k) * R := by gcongr
      _ = cE * |σ₀| * (8 * k) * R := by ring
  have hu_im_bd : |(westergaardDisp E ν a σ₀ (circlePt R θ)).im| ≤ cE * |σ₀| * (10 * k) * R := by
    have h1 : |(westergaardFirstOrderDisp E ν σ₀ R a θ).2| ≤ cE * |σ₀| * (3 * k) * R := by
      calc |(westergaardFirstOrderDisp E ν σ₀ R a θ).2|
          ≤ cE * (|σ₀| * a ^ 2 / (2 * R)) * (3 * k) := hu1_1
        _ = cE * |σ₀| * (3 * k) * (a ^ 2 / (2 * R)) := by ring
        _ ≤ cE * |σ₀| * (3 * k) * R := by gcongr
    have h2 : |(westergaardDisp E ν a σ₀ (circlePt R θ)).im -
          (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
            (westergaardFirstOrderDisp E ν σ₀ R a θ).2)| ≤ cE * |σ₀| * (6 * k) * R := by
      calc |(westergaardDisp E ν a σ₀ (circlePt R θ)).im -
            (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
              (westergaardFirstOrderDisp E ν σ₀ R a θ).2)|
          ≤ cE * |σ₀| * (6 * k) * (a ^ 4 / R ^ 3) := hdu1'.trans_eq (by ring)
        _ ≤ cE * |σ₀| * (6 * k) * R := by gcongr
    calc |(westergaardDisp E ν a σ₀ (circlePt R θ)).im|
        = |(farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
            (westergaardFirstOrderDisp E ν σ₀ R a θ).2) +
            ((westergaardDisp E ν a σ₀ (circlePt R θ)).im -
              (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
                (westergaardFirstOrderDisp E ν σ₀ R a θ).2))| := by ring_nf
      _ ≤ |farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ)| +
            |(westergaardFirstOrderDisp E ν σ₀ R a θ).2| +
            |(westergaardDisp E ν a σ₀ (circlePt R θ)).im -
              (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
                (westergaardFirstOrderDisp E ν σ₀ R a θ).2)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ cE * |σ₀| * k * R + cE * |σ₀| * (3 * k) * R + cE * |σ₀| * (6 * k) * R := by gcongr
      _ = cE * |σ₀| * (10 * k) * R := by ring
  have htC : |(westergaardFirstOrderTraction σ₀ R a θ).1 *
        (westergaardFirstOrderDisp E ν σ₀ R a θ).1 +
      (westergaardFirstOrderTraction σ₀ R a θ).2 * (westergaardFirstOrderDisp E ν σ₀ R a θ).2| ≤
      7 * (cE * σ₀ ^ 2 * a ^ 4 * k) / R ^ 3 :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      calc _ ≤ (5 * |σ₀| * a ^ 2 / (2 * R ^ 2)) * (cE * (|σ₀| * a ^ 2 / (2 * R)) * (2 * k)) +
              (5 * |σ₀| * a ^ 2 / (2 * R ^ 2)) * (cE * (|σ₀| * a ^ 2 / (2 * R)) * (3 * k)) := by
            gcongr
        _ = (25 / 4) * (cE * (|σ₀| * |σ₀|) * a ^ 4 * k / R ^ 3) := by ring
        _ = (25 / 4) * (cE * σ₀ ^ 2 * a ^ 4 * k / R ^ 3) := by rw [← sq, sq_abs]
        _ ≤ 7 * (cE * σ₀ ^ 2 * a ^ 4 * k / R ^ 3) := by
            nlinarith [show 0 ≤ cE * σ₀ ^ 2 * a ^ 4 * k / R ^ 3 by positivity]
        _ = 7 * (cE * σ₀ ^ 2 * a ^ 4 * k) / R ^ 3 := by ring
  have htrac_eq : tracApproxIntegrand E ν σ₀ R a θ =
      ((σ₀ * Real.cos θ + (westergaardFirstOrderTraction σ₀ R a θ).1) *
          (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
            (westergaardFirstOrderDisp E ν σ₀ R a θ).1) +
        (σ₀ * Real.sin θ + (westergaardFirstOrderTraction σ₀ R a θ).2) *
          (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
            (westergaardFirstOrderDisp E ν σ₀ R a θ).2)) -
      ((westergaardFirstOrderTraction σ₀ R a θ).1 * (westergaardFirstOrderDisp E ν σ₀ R a θ).1 +
        (westergaardFirstOrderTraction σ₀ R a θ).2 *
          (westergaardFirstOrderDisp E ν σ₀ R a θ).2) := by
    dsimp only [tracApproxIntegrand, deadApproxIntegrand]; ring
  rw [htrac_eq]
  refine (real_dot_approx_bound hdt0 hdt1 hu_re_bd hu_im_bd ht0_bd ht1_bd hdu0' hdu1' htC).trans ?_
  calc (24 * |σ₀| * a ^ 4 / R ^ 4) * (cE * |σ₀| * (8 * k) * R + cE * |σ₀| * (10 * k) * R) +
        (2 * |σ₀|) * (cE * (5 * k) * |σ₀| * a ^ 4 / R ^ 3 +
          cE * (6 * k) * |σ₀| * a ^ 4 / R ^ 3) +
        7 * (cE * σ₀ ^ 2 * a ^ 4 * k) / R ^ 3
      = 454 * (cE * |σ₀| ^ 2 * a ^ 4 * k / R ^ 3) + 7 * (cE * σ₀ ^ 2 * a ^ 4 * k / R ^ 3) := by
          field_simp [hR.ne']; ring
    _ = 461 * (cE * σ₀ ^ 2 * a ^ 4 * k / R ^ 3) := by rw [sq_abs]; ring
    _ ≤ 500 * (cE * σ₀ ^ 2 * a ^ 4 * k / R ^ 3) := by
        nlinarith [show 0 ≤ cE * σ₀ ^ 2 * a ^ 4 * k / R ^ 3 by positivity]
    _ = 500 * (cE * σ₀ ^ 2 * a ^ 4 * k) / R ^ 3 := by ring

/-- Quantitative $O(1/R^2)$ error bound for the exact Westergaard boundary traction work
`circleWestergaardTractionWork E ν a σ₀ R` relative to its two-term large-radius expansion. -/
theorem abs_circleWestergaardTractionWork_sub_approx_le (E ν a σ₀ : ℝ) {R : ℝ}
    (hR : max 1 (2 * |a|) ≤ R) :
    |circleWestergaardTractionWork E ν a σ₀ R -
      (2 * farFieldStrainEnergyDensity E ν σ₀ * (Real.pi * R ^ 2) +
        ((1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 -
        ((1 - 2 * ν) * (1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2)| ≤
      1000 * Real.pi * (|(1 + ν) / E| * σ₀ ^ 2 * a ^ 4 * (|1 - 2 * ν| + |1 - ν| + 1)) /
        R ^ 2 := by
  have hR_pos : 0 < R := by linarith [(le_max_left _ _).trans hR]
  have hRa : 2 * |a| ≤ R := (le_max_right _ _).trans hR
  have hlt : |a| < R := lt_of_max_one_two_abs_le hR
  have hc1 : Continuous (deadApproxIntegrand E ν σ₀ R a) := by
    change Continuous fun θ ↦ (σ₀ * Real.cos θ) * (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ) +
        (westergaardFirstOrderDisp E ν σ₀ R a θ).1) +
      (σ₀ * Real.sin θ) * (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ) +
        (westergaardFirstOrderDisp E ν σ₀ R a θ).2)
    simp_rw [westergaardFirstOrderDisp_def]; fun_prop
  have hgApprox_val : R * (∫ θ in (0 : ℝ)..(2 * Real.pi), tracApproxIntegrand E ν σ₀ R a θ) =
      2 * farFieldStrainEnergyDensity E ν σ₀ * (Real.pi * R ^ 2) +
        ((1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 -
        ((1 - 2 * ν) * (1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 := by
    have hsplit : ∀ θ : ℝ, tracApproxIntegrand E ν σ₀ R a θ =
        deadApproxIntegrand E ν σ₀ R a θ + (farFieldStrain E ν σ₀ 0 0 * R) *
          ((westergaardFirstOrderTraction σ₀ R a θ).1 * Real.cos θ +
            (westergaardFirstOrderTraction σ₀ R a θ).2 * Real.sin θ) := fun θ ↦ by
      have hff : farFieldStrain E ν σ₀ 1 1 = farFieldStrain E ν σ₀ 0 0 := by
        simp [farFieldStrain_eq_smul_one]
      dsimp only [tracApproxIntegrand]; rw [hff]; ring
    have hc2 : Continuous fun θ : ℝ ↦ (farFieldStrain E ν σ₀ 0 0 * R) *
        ((westergaardFirstOrderTraction σ₀ R a θ).1 * Real.cos θ +
          (westergaardFirstOrderTraction σ₀ R a θ).2 * Real.sin θ) := by
      simp_rw [westergaardFirstOrderTraction_def]; fun_prop
    simp_rw [hsplit]; rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), mul_add, integral_circle_deadLoad_approx E ν σ₀ R a hR_pos.ne',
      circle_integral_westergaardTraction_crossWork E ν σ₀ hR_pos.ne' a]
    ring
  have htrac (i : Fin 2) : Continuous fun θ : ℝ ↦
      (westergaardStress a σ₀ (circlePt R θ) *ᵥ ![Real.cos θ, Real.sin θ]) i := by
    have hs := continuous_circle_westergaardStress hlt σ₀
    simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ((hs i 0).mul Real.continuous_cos).add ((hs i 1).mul Real.continuous_sin)
  obtain ⟨hre_c, him_c⟩ := continuous_circle_westergaardDisp E ν a σ₀ hlt
  have hcExact : Continuous fun θ : ℝ ↦
      (westergaardStress a σ₀ (circlePt R θ) *ᵥ ![Real.cos θ, Real.sin θ]) 0 *
          (westergaardDisp E ν a σ₀ (circlePt R θ)).re +
        (westergaardStress a σ₀ (circlePt R θ) *ᵥ ![Real.cos θ, Real.sin θ]) 1 *
          (westergaardDisp E ν a σ₀ (circlePt R θ)).im :=
    ((htrac 0).mul hre_c).add ((htrac 1).mul him_c)
  have hcApprox : Continuous (tracApproxIntegrand E ν σ₀ R a) := by
    change Continuous fun θ ↦ deadApproxIntegrand E ν σ₀ R a θ +
      ((westergaardFirstOrderTraction σ₀ R a θ).1 * (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ)) +
        (westergaardFirstOrderTraction σ₀ R a θ).2 *
          (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ)))
    have hc_tr : Continuous fun θ : ℝ ↦
        (westergaardFirstOrderTraction σ₀ R a θ).1 *
          (farFieldStrain E ν σ₀ 0 0 * (R * Real.cos θ)) +
        (westergaardFirstOrderTraction σ₀ R a θ).2 *
          (farFieldStrain E ν σ₀ 1 1 * (R * Real.sin θ)) := by
      simp_rw [westergaardFirstOrderTraction_def]; fun_prop
    exact hc1.add hc_tr
  rw [circleWestergaardTractionWork_def]
  exact (circle_work_sub_bound (B := 500 * (|(1 + ν) / E| * σ₀ ^ 2 * a ^ 4 *
      (|1 - 2 * ν| + |1 - ν| + 1))) hR_pos hcExact hcApprox hgApprox_val
    (circle_traction_diff_bound E ν a σ₀ hR_pos hRa)).trans_eq (by ring)

/-- Exact large-radius Clapeyron convergence under fixed dead-load boundary tractions
(`problem1.eps`): as $R \to \infty$,
$\bigl(\frac{1}{2} W_{\mathrm{trac}}(R) - W_{\mathrm{dead}}(R)\bigr) -
\Pi_{\mathrm{exact}}(\pi R^2, a) \to 0$. -/
theorem tendsto_circle_clapeyron_deadLoad (E ν a σ₀ : ℝ) :
    Tendsto (fun R : ℝ ↦
      ((1 / 2 : ℝ) * circleWestergaardTractionWork E ν a σ₀ R -
        circleDeadLoadWork E ν a σ₀ R) -
        exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a) atTop (𝓝 0) := by
  let C_dead := 2 * Real.pi * (|(1 + ν) / E| * σ₀ ^ 2 * (|1 - 2 * ν| + 2 * |1 - ν| + 8) * a ^ 4)
  let C_trac := 1000 * Real.pi * (|(1 + ν) / E| * σ₀ ^ 2 * a ^ 4 * (|1 - 2 * ν| + |1 - ν| + 1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 / 2 : ℝ) * C_trac + C_dead)).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with R hR
  let dApprox := 2 * farFieldStrainEnergyDensity E ν σ₀ * (Real.pi * R ^ 2) +
    ((1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2
  let tApprox := dApprox - ((1 - 2 * ν) * (1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2
  have hcancel : (1 / 2 : ℝ) * tApprox - dApprox -
      exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a = 0 := by
    dsimp only [tApprox, dApprox]
    simp only [exactWestergaardPotential_def, farFieldStrainEnergyDensity_def, div_eq_mul_inv]; ring
  rw [Real.norm_eq_abs, show ((1 / 2 : ℝ) * circleWestergaardTractionWork E ν a σ₀ R -
      circleDeadLoadWork E ν a σ₀ R) - exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a =
      (1 / 2 : ℝ) * (circleWestergaardTractionWork E ν a σ₀ R - tApprox) -
        (circleDeadLoadWork E ν a σ₀ R - dApprox) by linear_combination hcancel]
  have hd := abs_circleDeadLoadWork_sub_approx_le E ν a σ₀ hR
  have ht := abs_circleWestergaardTractionWork_sub_approx_le E ν a σ₀ hR
  calc |(1 / 2 : ℝ) * (circleWestergaardTractionWork E ν a σ₀ R - tApprox) -
        (circleDeadLoadWork E ν a σ₀ R - dApprox)|
      ≤ (1 / 2 : ℝ) * |circleWestergaardTractionWork E ν a σ₀ R - tApprox| +
          |circleDeadLoadWork E ν a σ₀ R - dApprox| :=
        (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg (by positivity)])
    _ ≤ (1 / 2 : ℝ) * (C_trac / R ^ 2) + C_dead / R ^ 2 := by gcongr
    _ = ((1 / 2 : ℝ) * C_trac + C_dead) / R ^ 2 := by ring

/-- Exact large-radius Clapeyron discrepancy under $a$-dependent Westergaard boundary tractions
(`\ref{fr6uMc}` vs `\ref{exactPotential}`): as $R \to \infty$,
$-\frac{1}{2} W_{\mathrm{trac}}(R) - \Pi_{\mathrm{exact}}(\pi R^2, a) \to
\frac{(1 - 2\nu)(1 + \nu)}{E}\pi a^2 \sigma_0^2$. -/
theorem tendsto_circle_clapeyron_westergaardTraction (E ν a σ₀ : ℝ) :
    Tendsto (fun R : ℝ ↦
      (-(1 / 2 : ℝ) * circleWestergaardTractionWork E ν a σ₀ R) -
        exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a) atTop
      (𝓝 (((1 - 2 * ν) * (1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2)) := by
  let C_trac := 1000 * Real.pi * (|(1 + ν) / E| * σ₀ ^ 2 * a ^ 4 * (|1 - 2 * ν| + |1 - ν| + 1))
  let L := ((1 - 2 * ν) * (1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 / 2 : ℝ) * C_trac)).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with R hR
  let tApprox := 2 * farFieldStrainEnergyDensity E ν σ₀ * (Real.pi * R ^ 2) +
    ((1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2 -
    ((1 - 2 * ν) * (1 + ν) / E) * Real.pi * a ^ 2 * σ₀ ^ 2
  have hlim_eq : (-(1 / 2 : ℝ) * tApprox) -
      exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a = L := by
    dsimp only [tApprox, L]
    simp only [exactWestergaardPotential_def, farFieldStrainEnergyDensity_def, div_eq_mul_inv]; ring
  rw [Real.norm_eq_abs, show (-(1 / 2 : ℝ) * circleWestergaardTractionWork E ν a σ₀ R -
      exactWestergaardPotential E ν σ₀ (Real.pi * R ^ 2) a) - L =
      -(1 / 2 : ℝ) * (circleWestergaardTractionWork E ν a σ₀ R - tApprox) by
      linear_combination hlim_eq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have ht := abs_circleWestergaardTractionWork_sub_approx_le E ν a σ₀ hR
  calc (1 / 2 : ℝ) * |circleWestergaardTractionWork E ν a σ₀ R - tApprox|
      ≤ (1 / 2 : ℝ) * (C_trac / R ^ 2) := by gcongr
    _ = ((1 / 2 : ℝ) * C_trac) / R ^ 2 := by ring

/-- Griffith fracture energy $E^i(a) = G_c (2a)$ expended in forming a straight slit crack of
length $2a$ (`\ref{fractureenergyextensioncrack}`). -/
def slitGriffithFractureEnergy (Gc a : ℝ) : ℝ := Gc * (2 * a)

theorem slitGriffithFractureEnergy_def (Gc a : ℝ) :
    slitGriffithFractureEnergy Gc a = Gc * (2 * a) := by rfl

@[simp, grind =]
theorem slitGriffithFractureEnergy_zero (Gc : ℝ) : slitGriffithFractureEnergy Gc 0 = 0 := by
  simp [slitGriffithFractureEnergy_def]

theorem slitGriffithFractureEnergy_add (Gc a b : ℝ) :
    slitGriffithFractureEnergy Gc (a + b) =
      slitGriffithFractureEnergy Gc a + slitGriffithFractureEnergy Gc b := by
  simp only [slitGriffithFractureEnergy_def]; ring

theorem slitGriffithFractureEnergy_nonneg {Gc a : ℝ} (hGc : 0 ≤ Gc) (ha : 0 ≤ a) :
    0 ≤ slitGriffithFractureEnergy Gc a := by rw [slitGriffithFractureEnergy_def]; positivity

end ClapeyronAndGriffith

end Papers.arxiv_2101_12520
