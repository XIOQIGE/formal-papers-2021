module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2105_03071.SymmetricOUNTSCharFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Forward Markets, Samuelson Effect, and NOA Swap Models (`arXiv:2105.03071`, Section 4.5)

Formalization of Section 4.5 (`\label{sec:extensions}`, lines 976–1020) of Piergiacomo Sabino,
*Normal Tempered Stable Processes and the Pricing of Energy Derivatives* (`arXiv:2105.03071v1`,
<https://arxiv.org/abs/2105.03071>):

1. **Samuelson exponential forward model (Kiesel–Lévy)**:
   - Pathwise forward factor `samuelsonForwardFactor` via Stieltjes integration by parts,
     exact factorization `samuelsonForwardFactor_eq` ($X_1(t, T) = e^{-b(T - t)} Z_1(t)$), spot
     recovery at maturity `samuelsonForwardFactor_self`, independent increments
     `indepFun_samuelsonForwardFactor_increment`, risk-neutral martingale expectation
     `integral_samuelsonForwardPrice_eq_init`, two-time independent-ratio martingale transition
     `samuelsonForwardPrice_martingale_step`, and line 983 discrepancy witnesses
     (`samuelsonForwardFactor_ne_paper_factor`, `charFun_samuelsonForwardFactor_ne_paper_factor`).
2. **Delivery-averaged swap weights, exponential swap, and NOA swap models**:
   - Delivery-averaged Samuelson weights `noaGamma1` and `noaGamma2`, instantaneous-delivery
     average identity
     `integral_samuelsonWeight_eq_noaGamma1`, exponential swap martingale identity
     `integral_exponentialSwapPrice_eq_init` and two-time transition
     `exponentialSwapPrice_martingale_step`, and Piccirilli–Sassi–Varga NOA swap model
     `noaFirstFactor` and `noaSwapPrice` with exact factorization
     `noaFirstFactor_eq_noaGamma1_mul_ouIntegral`, lines 1013–1015 discrepancy witness
     `noaFirstFactor_ne_maturity_gamma1`, independent increments
     `indepFun_noaFirstFactor_increment`, martingale expectation `integral_noaSwapPrice_eq_init`,
     two-time independent-increment transition `noaSwapPrice_martingale_step`, and closed-form
     characteristic functions `charFun_noaFirstFactor`, `charFun_noaFirstFactor_eq_integralJ`,
     `charFun_noaSwapPrice`, and `charFun_noaSwapPrice_eq_integralJ`.

## Main declarations

* `Papers.arxiv_2105_03071.samuelsonForwardFactor`,
  `Papers.arxiv_2105_03071.samuelsonForwardFactor_eq`,
  `Papers.arxiv_2105_03071.samuelsonForwardFactor_self`,
  `Papers.arxiv_2105_03071.samuelsonForwardFactor_ne_paper_factor`,
  `Papers.arxiv_2105_03071.charFun_samuelsonForwardFactor_ne_paper_factor`,
  `Papers.arxiv_2105_03071.indepFun_samuelsonForwardFactor_increment`,
  `Papers.arxiv_2105_03071.samuelsonForwardPrice`,
  `Papers.arxiv_2105_03071.integral_samuelsonForwardPrice_eq_init`,
  `Papers.arxiv_2105_03071.samuelsonForwardPrice_martingale_step`.
* `Papers.arxiv_2105_03071.noaGamma1`, `Papers.arxiv_2105_03071.noaGamma2`,
  `Papers.arxiv_2105_03071.integral_samuelsonWeight_eq_noaGamma1`,
  `Papers.arxiv_2105_03071.noaFirstFactor`,
  `Papers.arxiv_2105_03071.noaFirstFactor_eq_noaGamma1_mul_ouIntegral`,
  `Papers.arxiv_2105_03071.noaFirstFactor_ne_maturity_gamma1`,
  `Papers.arxiv_2105_03071.indepFun_noaFirstFactor_increment`,
  `Papers.arxiv_2105_03071.exponentialSwapPrice`,
  `Papers.arxiv_2105_03071.integral_exponentialSwapPrice_eq_init`,
  `Papers.arxiv_2105_03071.exponentialSwapPrice_martingale_step`,
  `Papers.arxiv_2105_03071.noaSwapPrice`,
  `Papers.arxiv_2105_03071.integral_noaSwapPrice_eq_init`,
  `Papers.arxiv_2105_03071.noaSwapPrice_martingale_step`,
  `Papers.arxiv_2105_03071.charFun_noaFirstFactor`,
  `Papers.arxiv_2105_03071.charFun_noaFirstFactor_eq_integralJ`,
  `Papers.arxiv_2105_03071.charFun_noaSwapPrice`,
  `Papers.arxiv_2105_03071.charFun_noaSwapPrice_eq_integralJ`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 4.5 `\label{sec:extensions}`, lines 976–1020): Samuelson forward
  model, exponential swap model, and NOA swap model.

## Formalization Notes

* Line 983: $X_1(t, T) = \int_0^t e^{-b(T - u)}\,dL_1(u)$ is
  rewritten as $e^{-b T} Z_1(t)$ instead of $e^{-b(T - t)} Z_1(t)$
  (`samuelsonForwardFactor_ne_paper_factor`, `charFun_samuelsonForwardFactor_ne_paper_factor`).
* Lines 1013–1015: $X_1(t, T_1, T_2) =
  \int_0^t \Gamma_1(u, T_1, T_2)\,dL_1(u)$ is evaluated as $\Gamma_1(T, T_1, T_2) Z(t)$ instead
  of $\Gamma_1(t, T_1, T_2) Z(t)$ (`noaFirstFactor_ne_maturity_gamma1`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### Section 4.5: Forward Markets, Samuelson Effect, and NOA Swap Models -/

section ForwardAndNOAModels

private lemma indepFun_prod_pair {Ω₁ Ω₂ A B C D : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f₁ : Ω₁ → A} {g₁ : Ω₁ → B} {f₂ : Ω₂ → C} {g₂ : Ω₂ → D}
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (h₁ : IndepFun f₁ g₁ P₁) (h₂ : IndepFun f₂ g₂ P₂) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, f₂ ω.2))
      (fun ω : Ω₁ × Ω₂ ↦ (g₁ ω.1, g₂ ω.2)) (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  have hmeasL : Measurable (fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, f₂ ω.2)) :=
    (hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd)
  have hmeasR : Measurable (fun ω : Ω₁ × Ω₂ ↦ (g₁ ω.1, g₂ ω.2)) :=
    (hg₁.comp measurable_fst).prodMk (hg₂.comp measurable_snd)
  have hS_pre : MeasurableSet ((fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, f₂ ω.2)) ⁻¹' S) := hmeasL hS
  have hT_pre : MeasurableSet ((fun ω : Ω₁ × Ω₂ ↦ (g₁ ω.1, g₂ ω.2)) ⁻¹' T) := hmeasR hT
  rw [Measure.prod_apply (hS_pre.inter hT_pre), Measure.prod_apply hS_pre,
    Measure.prod_apply hT_pre]
  let S' : Set (A × Ω₂) := (fun p : A × Ω₂ ↦ (p.1, f₂ p.2)) ⁻¹' S
  let T' : Set (B × Ω₂) := (fun p : B × Ω₂ ↦ (p.1, g₂ p.2)) ⁻¹' T
  have hS' : MeasurableSet S' := hS.preimage (measurable_fst.prodMk (hf₂.comp measurable_snd))
  have hT' : MeasurableSet T' := hT.preimage (measurable_fst.prodMk (hg₂.comp measurable_snd))
  let φ : A → ℝ≥0∞ := fun a ↦ P₂ (Prod.mk a ⁻¹' S')
  let ψ : B → ℝ≥0∞ := fun b ↦ P₂ (Prod.mk b ⁻¹' T')
  have hφ : Measurable φ := measurable_measure_prodMk_left hS'
  have hψ : Measurable ψ := measurable_measure_prodMk_left hT'
  have hslice_inter : ∀ ω₁ : Ω₁,
      P₂ (Prod.mk ω₁ ⁻¹'
        ((fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, f₂ ω.2)) ⁻¹' S ∩
          (fun ω : Ω₁ × Ω₂ ↦ (g₁ ω.1, g₂ ω.2)) ⁻¹' T)) =
        φ (f₁ ω₁) * ψ (g₁ ω₁) := fun ω₁ ↦ by
    have hset : Prod.mk ω₁ ⁻¹'
        ((fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, f₂ ω.2)) ⁻¹' S ∩
          (fun ω : Ω₁ × Ω₂ ↦ (g₁ ω.1, g₂ ω.2)) ⁻¹' T) =
        (f₂ ⁻¹' (Prod.mk (f₁ ω₁) ⁻¹' S)) ∩ (g₂ ⁻¹' (Prod.mk (g₁ ω₁) ⁻¹' T)) := by
      ext ω₂; simp
    rw [hset]
    exact indepFun_iff_measure_inter_preimage_eq_mul.mp h₂ _ _
      (hS.preimage measurable_prodMk_left) (hT.preimage measurable_prodMk_left)
  have hslice_S : ∀ ω₁ : Ω₁,
      P₂ (Prod.mk ω₁ ⁻¹' ((fun ω : Ω₁ × Ω₂ ↦ (f₁ ω.1, f₂ ω.2)) ⁻¹' S)) = φ (f₁ ω₁) :=
    fun ω₁ ↦ rfl
  have hslice_T : ∀ ω₁ : Ω₁,
      P₂ (Prod.mk ω₁ ⁻¹' ((fun ω : Ω₁ × Ω₂ ↦ (g₁ ω.1, g₂ ω.2)) ⁻¹' T)) = ψ (g₁ ω₁) :=
    fun ω₁ ↦ rfl
  simp_rw [hslice_inter, hslice_S, hslice_T]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hφ.comp hf₁).aemeasurable (hψ.comp hg₁).aemeasurable (h₁.comp hφ hψ)

private lemma integral_exp_sub_cgf_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable (fun ω ↦ Real.exp (1 * X ω)) P) :
    Real.exp (-cgf X P 1) * ∫ ω, Real.exp (1 * X ω) ∂P = 1 := by
  rw [show (∫ ω, Real.exp (1 * X ω) ∂P) = Real.exp (cgf X P 1) from by
      rw [cgf, Real.exp_log (mgf_pos hX), mgf],
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]

section SamuelsonForward

variable {Ω : Type*}

/-- **Pathwise Kiesel–Lévy Samuelson exponential forward factor**
$X_1(t, T) = \int_0^t e^{-b(T - u)}\,dL_1(u)$, defined via Stieltjes integration by parts as
$e^{-b(T - t)} L_1(t) - b \int_0^t e^{-b(T - u)} L_1(u)\,du$. -/
def samuelsonForwardFactor (b : ℝ) (L₁ : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-b * (T - t)) * L₁ t ω - b * ∫ u in (0 : ℝ)..t, Real.exp (-b * (T - u)) * L₁ u ω

/-- Defining equation for `samuelsonForwardFactor`. -/
theorem samuelsonForwardFactor_def (b : ℝ) (L₁ : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    samuelsonForwardFactor b L₁ t T ω =
      Real.exp (-b * (T - t)) * L₁ t ω -
        b * ∫ u in (0 : ℝ)..t, Real.exp (-b * (T - u)) * L₁ u ω := by rfl

/-- **Exact factorization** of the Samuelson forward factor in terms of `ouIntegralProcess`
(`Sabino_NCTS.tex`, §4.5, line 983 corrected):
$X_1(t, T) = e^{-b(T - t)} \int_0^t e^{-b(t - u)}\,dL_1(u) = e^{-b(T - t)} Z_1(t)$. -/
theorem samuelsonForwardFactor_eq (b : ℝ) (L₁ : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    samuelsonForwardFactor b L₁ t T ω = Real.exp (-b * (T - t)) * ouIntegralProcess b L₁ t ω := by
  rw [samuelsonForwardFactor_def, ouIntegralProcess_def]
  have hint_pull : (∫ u in (0 : ℝ)..t, Real.exp (-b * (T - u)) * L₁ u ω) =
      Real.exp (-b * (T - t)) * ∫ s in (0 : ℝ)..t, Real.exp (-b * (t - s)) * L₁ s ω := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show Real.exp (-b * (T - u)) = Real.exp (-b * (T - t)) * Real.exp (-b * (t - u)) by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc]
  rw [hint_pull]; ring

/-- At maturity $t = T$, the Samuelson forward factor recovers the spot OU integral
$X_1(T, T) = Z_1(T)$ (`Sabino_NCTS.tex`, line 983). -/
@[simp, grind =]
theorem samuelsonForwardFactor_self (b : ℝ) (L₁ : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    samuelsonForwardFactor b L₁ T T ω = ouIntegralProcess b L₁ T ω := by
  rw [samuelsonForwardFactor_eq, sub_self, mul_zero, Real.exp_zero, one_mul]

/-- **Pathwise erratum witness (`Sabino_NCTS.tex`, §4.5, line 983)**: whenever $b \ne 0$, $t \ne 0$,
and $Z_1(t, \omega) \ne 0$, the exact forward factor $X_1(t, T) = e^{-b(T - t)} Z_1(t)$ differs from
the misprinted expression $e^{-b T} Z_1(t)$ on line 983. -/
theorem samuelsonForwardFactor_ne_paper_factor {b t T : ℝ} (hb : b ≠ 0) (ht : t ≠ 0)
    {L₁ : ℝ → Ω → ℝ} {ω : Ω} (hZ : ouIntegralProcess b L₁ t ω ≠ 0) :
    samuelsonForwardFactor b L₁ t T ω ≠ Real.exp (-b * T) * ouIntegralProcess b L₁ t ω := by
  rw [samuelsonForwardFactor_eq]
  intro h
  have hexp_eq : Real.exp (-b * (T - t)) = Real.exp (-b * T) := mul_right_cancel₀ hZ h
  have harg : -b * (T - t) = -b * T := Real.exp_injective hexp_eq
  have hbt : b * t = 0 := by linarith
  exact absurd (mul_eq_zero.mp hbt) (not_or.mpr ⟨hb, ht⟩)

private lemma charFun_scalar_mul_ouSNTSIntegral (b σ α ν t c : ℝ) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    ∫ ω, Complex.exp (Complex.I * 1 * ((c * ouSNTSIntegral b σ α ν t ω : ℝ) : ℂ))
        ∂(ntsLaw α ν) =
      ((Real.exp (-∫ r in (0 : ℝ)..t, ((1 - α) / (α * ν)) *
        ((1 + ν * (σ ^ 2 * c ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1)) : ℝ) :
        ℂ) := by
  have heq : (fun ω ↦ Complex.exp
        (Complex.I * 1 * ((c * ouSNTSIntegral b σ α ν t ω : ℝ) : ℂ))) =
      fun ω ↦ Complex.exp (Complex.I * (c : ℂ) * (ouSNTSIntegral b σ α ν t ω : ℂ)) := by
    ext ω; congr 1; push_cast; ring
  rw [heq, charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb σ hα0 hα1 hν ht c]
  have hQ := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  rw [laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub ht
    (by positivity : 0 ≤ σ ^ 2 * c ^ 2 / 2)]
  congr 3
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [ntsSubordinator_laplace_exponent hα0 hα1 hν (by positivity)]

private lemma charFun_scalar_mul_ouSNTSIntegral_ne {b σ α ν t c₁ c₂ : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 < t) (hσ : σ ≠ 0)
    (hsq : c₁ ^ 2 ≠ c₂ ^ 2) :
    ∫ ω, Complex.exp (Complex.I * 1 * ((c₁ * ouSNTSIntegral b σ α ν t ω : ℝ) : ℂ))
        ∂(ntsLaw α ν) ≠
      ∫ ω, Complex.exp (Complex.I * 1 * ((c₂ * ouSNTSIntegral b σ α ν t ω : ℝ) : ℂ))
        ∂(ntsLaw α ν) := by
  rw [charFun_scalar_mul_ouSNTSIntegral b σ α ν t c₁ hb hα0 hα1 hν ht.le,
    charFun_scalar_mul_ouSNTSIntegral b σ α ν t c₂ hb hα0 hα1 hν ht.le]
  intro h
  have hre := Real.exp_injective (Complex.ofReal_injective h)
  have hint_eq : (∫ r in (0 : ℝ)..t, ((1 - α) / (α * ν)) *
        ((1 + ν * (σ ^ 2 * c₁ ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1)) =
      ∫ r in (0 : ℝ)..t, ((1 - α) / (α * ν)) *
        ((1 + ν * (σ ^ 2 * c₂ ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1) := by
    linarith
  have h1α : 0 < 1 - α := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  let ψ : ℝ → ℝ → ℝ := fun c r ↦ ((1 - α) / (α * ν)) *
    ((1 + ν * (σ ^ 2 * c ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1)
  have hψ_cont : ∀ c : ℝ, Continuous (ψ c) := fun c ↦ by
    refine continuous_const.mul ((Continuous.rpow_const ?_ fun r ↦ Or.inl ?_).sub continuous_const)
    · fun_prop
    · positivity
  have hstrict : ∀ {a d : ℝ}, a ^ 2 < d ^ 2 →
      (∫ r in (0 : ℝ)..t, ψ a r) < ∫ r in (0 : ℝ)..t, ψ d r := by
    intro a d had
    rw [← sub_pos, ← intervalIntegral.integral_sub
      ((hψ_cont d).intervalIntegrable 0 t) ((hψ_cont a).intervalIntegrable 0 t)]
    refine intervalIntegral.integral_pos ht ((hψ_cont d).sub (hψ_cont a)).continuousOn
      (fun r _ ↦ ?_) ⟨0, left_mem_Icc.mpr ht.le, ?_⟩
    · refine sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (by positivity))
      refine Real.rpow_le_rpow (by positivity) ?_ hα0.le
      gcongr
    · rw [sub_pos]
      refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) (by positivity)
      refine Real.rpow_lt_rpow (by positivity) ?_ hα0
      have hexp0 : (0 : ℝ) < Real.exp (-(2 * b) * 0) := Real.exp_pos _
      gcongr
  rcases lt_or_gt_of_ne hsq with hlt | hlt
  · exact (hstrict hlt).ne hint_eq
  · exact (hstrict hlt).ne' hint_eq

/-- **Characteristic-function erratum witness (`Sabino_NCTS.tex`, §4.5, line 983)**: for $b > 0$,
$t > 0$, $0 < \alpha < 1$, $\nu > 0$, and $\sigma \ne 0$, the characteristic function of
`samuelsonForwardFactor` at $u = 1$ under `ntsLaw α ν` differs strictly from that of the
misprinted factor $e^{-b T} Z_1(t)$ on line 983. -/
theorem charFun_samuelsonForwardFactor_ne_paper_factor {b t T σ α ν : ℝ} (hb : 0 < b)
    (ht : 0 < t) (hσ : σ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) :
    ∫ ω, Complex.exp
        (Complex.I * 1 * (samuelsonForwardFactor b (ntsProcess 0 σ α ν) t T ω : ℂ))
        ∂(ntsLaw α ν) ≠
      ∫ ω, Complex.exp (Complex.I * 1 *
        ((Real.exp (-b * T) * ouSNTSIntegral b σ α ν t ω : ℝ) : ℂ)) ∂(ntsLaw α ν) := by
  simp_rw [samuelsonForwardFactor_eq, ← ouSNTSIntegral_def]
  refine charFun_scalar_mul_ouSNTSIntegral_ne hb hα0 hα1 hν ht hσ ?_
  intro hsq
  have hexp_eq : Real.exp (-b * (T - t)) = Real.exp (-b * T) := by
    have habs := congr_arg Real.sqrt hsq
    simpa [Real.sqrt_sq (Real.exp_pos _).le] using habs
  have harg : -b * (T - t) = -b * T := Real.exp_injective hexp_eq
  nlinarith

/-- **Increment formula** for `samuelsonForwardFactor`: for $0 \le s \le t$ and any càdlàg path
$L_1(\cdot, \omega)$,
$X_1(t, T) - X_1(s, T) = e^{-b(T - t)} \mathrm{ouIncrement}\,b\,L_1\,s\,t$. -/
theorem samuelsonForwardFactor_sub_eq {b : ℝ} {L₁ : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L₁ (u : ℝ) ω)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (T : ℝ) :
    samuelsonForwardFactor b L₁ t T ω - samuelsonForwardFactor b L₁ s T ω =
      Real.exp (-b * (T - t)) * ouIncrement b L₁ s t ω := by
  rw [samuelsonForwardFactor_eq, samuelsonForwardFactor_eq, ouIntegralProcess_add b hf hs hst,
    mul_add]
  have hexp : Real.exp (-b * (T - t)) * Real.exp (-b * (t - s)) = Real.exp (-b * (T - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, hexp]; ring

/-- **Independent increments** of $t \mapsto X_1(t, T)$: for $0 \le s \le t$ and any Lévy process
$L_1$, $X_1(s, T)$ is independent of $X_1(t, T) - X_1(s, T)$. -/
theorem indepFun_samuelsonForwardFactor_increment [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : ℝ} {L₁ : ℝ → Ω → ℝ} (hL₁ : IsLevyProcess P L₁) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (T : ℝ) :
    IndepFun (fun ω ↦ samuelsonForwardFactor b L₁ s T ω)
      (fun ω ↦ samuelsonForwardFactor b L₁ t T ω - samuelsonForwardFactor b L₁ s T ω) P := by
  have hsub : (fun ω ↦ samuelsonForwardFactor b L₁ t T ω - samuelsonForwardFactor b L₁ s T ω) =
      (fun x ↦ Real.exp (-b * (T - t)) * x) ∘ ouIncrement b L₁ s t := by
    ext ω; exact samuelsonForwardFactor_sub_eq (hL₁.isCadlag ω) hs hst T
  have hcur : (fun ω ↦ samuelsonForwardFactor b L₁ s T ω) =
      (fun x ↦ Real.exp (-b * (T - s)) * x) ∘ ouProcess b (fun _ ↦ 0) L₁ s := by
    ext ω
    rw [Function.comp_apply, samuelsonForwardFactor_eq, ouProcess_def, zero_mul, zero_add]
  rw [hsub, hcur]
  exact (indepFun_ouProcess_ouIncrement b hL₁ measurable_const
    (indepFun_const_left 0 _) hs hst).comp (measurable_const_mul _) (measurable_const_mul _)

/-- **Two-factor Kiesel–Lévy Samuelson exponential forward price**
$f(t, T) = f_0(T) \exp\bigl(h_1(t, T) + h_2(t, T) + X_1(t, T) + X_2(t)\bigr)$
(`Sabino_NCTS.tex`, lines 980–983). -/
def samuelsonForwardPrice {Ω₁ Ω₂ : Type*} (f₀ b : ℝ) (h₁ h₂ : ℝ → ℝ → ℝ)
    (L₁ : ℝ → Ω₁ → ℝ) (X₂ : ℝ → Ω₂ → ℝ) (t T : ℝ) (ω : Ω₁ × Ω₂) : ℝ :=
  f₀ * Real.exp (h₁ t T + h₂ t T + samuelsonForwardFactor b L₁ t T ω.1 + X₂ t ω.2)

/-- Defining equation for `samuelsonForwardPrice`. -/
theorem samuelsonForwardPrice_def {Ω₁ Ω₂ : Type*} (f₀ b : ℝ) (h₁ h₂ : ℝ → ℝ → ℝ)
    (L₁ : ℝ → Ω₁ → ℝ) (X₂ : ℝ → Ω₂ → ℝ) (t T : ℝ) (ω : Ω₁ × Ω₂) :
    samuelsonForwardPrice f₀ b h₁ h₂ L₁ X₂ t T ω =
      f₀ * Real.exp (h₁ t T + h₂ t T + samuelsonForwardFactor b L₁ t T ω.1 + X₂ t ω.2) := by
  rfl

/-- **Risk-neutral martingale expectation for the Samuelson exponential forward model**
(`Sabino_NCTS.tex`, lines 980–983): under `(ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)`, when
$h_1(t, T) = -\mathrm{cgf}(X_1(t, T))(1)$ and $h_2(t, T) = -\mathrm{cgf}(X_2(t))(1)$ on the
exponential-integrability domain, $\mathbb{E}[f(t, T)] = f_0(T)$. -/
theorem integral_samuelsonForwardPrice_eq_init {f₀ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ t T : ℝ}
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t)
    (hcrit₁ : σ₁ ^ 2 * (Real.exp (-b * (T - t))) ^ 2 / 2 < (1 - α₁) / ν₁)
    (hcrit₂ : θ₂ * 1 + σ₂ ^ 2 * 1 ^ 2 / 2 < (1 - α₂) / ν₂) :
    let X₁ := fun u v ω ↦ samuelsonForwardFactor b (ntsProcess 0 σ₁ α₁ ν₁) u v ω
    let X₂ := ntsProcess θ₂ σ₂ α₂ ν₂
    let h₁ := fun u v ↦ -cgf (fun ω ↦ X₁ u v ω) (ntsLaw α₁ ν₁) 1
    let h₂ := fun u _ ↦ -cgf (X₂ u) (ntsLaw α₂ ν₂) 1
    Integrable (samuelsonForwardPrice f₀ b h₁ h₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
    ∫ ω, samuelsonForwardPrice f₀ b h₁ h₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T ω
        ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) = f₀ := by
  intro X₁ X₂ h₁ h₂
  have h1_int : Integrable (fun ω₁ ↦ Real.exp (1 * X₁ t T ω₁)) (ntsLaw α₁ ν₁) := by
    have hZ_int := integrable_exp_mul_ouSNTSIntegral hb hα₁0 hα₁1 hν₁ ht hcrit₁
    refine hZ_int.congr (ae_of_all _ fun ω₁ ↦ ?_)
    dsimp only [X₁]
    rw [samuelsonForwardFactor_eq, ← ouSNTSIntegral_def, one_mul]
  have h2_int : Integrable (fun ω₂ ↦ Real.exp (1 * X₂ t ω₂)) (ntsLaw α₂ ν₂) :=
    integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ ht hcrit₂
  let f : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
    fun ω₁ ↦ f₀ * Real.exp (h₁ t T + h₂ t T) * Real.exp (1 * X₁ t T ω₁)
  let g : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
    fun ω₂ ↦ Real.exp (1 * X₂ t ω₂)
  have hprod_int : Integrable (fun ω ↦ f ω.1 * g ω.2) ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) :=
    (h1_int.const_mul _).mul_prod h2_int
  have hfun_eq : samuelsonForwardPrice f₀ b h₁ h₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T =
      fun ω ↦ f ω.1 * g ω.2 := by
    ext ⟨ω₁, ω₂⟩
    rw [samuelsonForwardPrice_def]
    dsimp only [f, g, X₁, X₂]
    rw [one_mul, one_mul, Real.exp_add, Real.exp_add]
    ring
  rw [hfun_eq]
  refine ⟨hprod_int, ?_⟩
  rw [integral_prod_mul]
  dsimp only [f, g]
  rw [integral_const_mul,
    show (∫ ω₁, Real.exp (1 * X₁ t T ω₁) ∂(ntsLaw α₁ ν₁)) =
        Real.exp (cgf (fun ω ↦ X₁ t T ω) (ntsLaw α₁ ν₁) 1) from
      by rw [cgf, Real.exp_log (mgf_pos h1_int), mgf],
    show (∫ ω₂, Real.exp (1 * X₂ t ω₂) ∂(ntsLaw α₂ ν₂)) =
        Real.exp (cgf (X₂ t) (ntsLaw α₂ ν₂) 1) from
      by rw [cgf, Real.exp_log (mgf_pos h2_int), mgf]]
  dsimp only [h₁, h₂]
  rw [Real.exp_add]
  have hexp1 : Real.exp (-cgf (fun ω ↦ X₁ t T ω) (ntsLaw α₁ ν₁) 1) *
      Real.exp (cgf (fun ω ↦ X₁ t T ω) (ntsLaw α₁ ν₁) 1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp (-cgf (X₂ t) (ntsLaw α₂ ν₂) 1) *
      Real.exp (cgf (X₂ t) (ntsLaw α₂ ν₂) 1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination f₀ * Real.exp (cgf (fun ω ↦ X₁ t T ω) (ntsLaw α₁ ν₁) 1) *
    Real.exp (-cgf (fun ω ↦ X₁ t T ω) (ntsLaw α₁ ν₁) 1) * hexp2 + f₀ * hexp1

/-- **Two-time martingale / independent-ratio transition for the Samuelson exponential forward
model** (`Sabino_NCTS.tex`, §4.5, line 983): for $0 \le s \le t$ and exponential-integrability
parameters on $[0, t]$, the forward-price ratio
$R = \exp\bigl((h_1(t, T) - h_1(s, T)) + (h_2(t, T) - h_2(s, T)) + (X_1(t, T) - X_1(s, T)) +
(X_2(t) - X_2(s))\bigr)$ satisfies $f(t, T) = f(s, T) R$, is independent of $f(s, T)$, is
integrable, and has expectation $1$ under `(ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)`. -/
theorem samuelsonForwardPrice_martingale_step {f₀ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ s t T : ℝ}
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (hs : 0 ≤ s) (hst : s ≤ t)
    (hcrit₁ : σ₁ ^ 2 * (Real.exp (-b * (T - t))) ^ 2 / 2 < (1 - α₁) / ν₁)
    (hcrit₂ : θ₂ * 1 + σ₂ ^ 2 * 1 ^ 2 / 2 < (1 - α₂) / ν₂) :
    let X₁ := fun u v ω ↦ samuelsonForwardFactor b (ntsProcess 0 σ₁ α₁ ν₁) u v ω
    let X₂ := ntsProcess θ₂ σ₂ α₂ ν₂
    let h₁ := fun u v ↦ -cgf (fun ω ↦ X₁ u v ω) (ntsLaw α₁ ν₁) 1
    let h₂ := fun u _ ↦ -cgf (X₂ u) (ntsLaw α₂ ν₂) 1
    let R := fun ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ↦
      Real.exp ((h₁ t T - h₁ s T) + (h₂ t T - h₂ s T) +
        (X₁ t T ω.1 - X₁ s T ω.1) + (X₂ t ω.2 - X₂ s ω.2))
    (∀ ω, samuelsonForwardPrice f₀ b h₁ h₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T ω =
      samuelsonForwardPrice f₀ b h₁ h₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T ω * R ω) ∧
    IndepFun (samuelsonForwardPrice f₀ b h₁ h₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T) R
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
    Integrable R ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
    ∫ ω, R ω ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) = 1 := by
  intro X₁ X₂ h₁ h₂ R
  have ht : 0 ≤ t := hs.trans hst
  have hL₁ : IsLevyProcess (ntsLaw α₁ ν₁) (ntsProcess 0 σ₁ α₁ ν₁) :=
    isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁
  have hL₂ : IsLevyProcess (ntsLaw α₂ ν₂) X₂ :=
    isLevyProcess_ntsProcess θ₂ σ₂ hα₂0 hα₂1 hν₂
  let A₁ := fun ω₁ ↦ X₁ s T ω₁
  let B₁ := fun ω₁ ↦ X₁ t T ω₁ - X₁ s T ω₁
  let A₂ := fun ω₂ ↦ X₂ s ω₂
  let B₂ := fun ω₂ ↦ X₂ t ω₂ - X₂ s ω₂
  have hcrit₁_s : σ₁ ^ 2 * (Real.exp (-b * (T - s))) ^ 2 / 2 < (1 - α₁) / ν₁ := by
    have hexp_le : Real.exp (-b * (T - s)) ≤ Real.exp (-b * (T - t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsq_le : (Real.exp (-b * (T - s))) ^ 2 ≤ (Real.exp (-b * (T - t))) ^ 2 := by
      nlinarith [Real.exp_pos (-b * (T - s)), Real.exp_pos (-b * (T - t))]
    have hσ : 0 ≤ σ₁ ^ 2 / 2 := by positivity
    nlinarith
  have hA₁_int : Integrable (fun ω₁ ↦ Real.exp (1 * A₁ ω₁)) (ntsLaw α₁ ν₁) := by
    refine (integrable_exp_mul_ouSNTSIntegral hb hα₁0 hα₁1 hν₁ hs hcrit₁_s).congr
      (ae_of_all _ fun ω₁ ↦ ?_)
    dsimp only [A₁, X₁]
    rw [samuelsonForwardFactor_eq, ← ouSNTSIntegral_def, one_mul]
  have hA₁_meas : Measurable A₁ := by
    have heq : A₁ = fun ω₁ ↦ Real.exp (-b * (T - s)) *
        ouIntegralProcess b (ntsProcess 0 σ₁ α₁ ν₁) s ω₁ := by
      ext ω₁; exact samuelsonForwardFactor_eq b (ntsProcess 0 σ₁ α₁ ν₁) s T ω₁
    rw [heq]
    exact (measurable_ouIntegralProcess b hL₁ hs).const_mul _
  have hB₁_eq : B₁ = fun ω₁ ↦ Real.exp (-b * (T - t)) *
      ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) s t ω₁ := by
    ext ω₁; exact samuelsonForwardFactor_sub_eq (hL₁.isCadlag ω₁) hs hst T
  have hB₁_meas : Measurable B₁ := by
    rw [hB₁_eq]
    exact (measurable_ouIncrement b hL₁ hs hst).const_mul _
  have hB₁_id : IdentDistrib B₁ (fun ω₁ ↦ Real.exp (-b * (T - t)) *
      ouSNTSIntegral b σ₁ α₁ ν₁ (t - s) ω₁) (ntsLaw α₁ ν₁) (ntsLaw α₁ ν₁) := by
    rw [hB₁_eq, ouSNTSIntegral_def]
    exact (identDistrib_ouIncrement b hL₁ hs hst).comp (measurable_const_mul _)
  have hB₁_int : Integrable (fun ω₁ ↦ Real.exp (1 * B₁ ω₁)) (ntsLaw α₁ ν₁) := by
    have hZ := integrable_exp_mul_ouSNTSIntegral hb hα₁0 hα₁1 hν₁ (sub_nonneg.mpr hst) hcrit₁
    have hcomp := (hB₁_id.comp Real.measurable_exp).integrable_iff.mpr hZ
    simpa only [one_mul, Function.comp_def] using hcomp
  have hA₂_int : Integrable (fun ω₂ ↦ Real.exp (1 * A₂ ω₂)) (ntsLaw α₂ ν₂) :=
    integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ hs hcrit₂
  have hA₂_meas : Measurable A₂ := hL₂.measurable_eval hs
  have hB₂_meas : Measurable B₂ := (hL₂.measurable_eval ht).sub (hL₂.measurable_eval hs)
  have hB₂_id : IdentDistrib B₂ (X₂ (t - s)) (ntsLaw α₂ ν₂) (ntsLaw α₂ ν₂) :=
    hL₂.identDistrib_sub hs hst
  have hB₂_int : Integrable (fun ω₂ ↦ Real.exp (1 * B₂ ω₂)) (ntsLaw α₂ ν₂) := by
    have hY := integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ (sub_nonneg.mpr hst) hcrit₂
    have hcomp : Integrable (Real.exp ∘ B₂) (ntsLaw α₂ ν₂) :=
      (hB₂_id.comp Real.measurable_exp).integrable_iff.mpr
        (by simpa only [one_mul, Function.comp_def] using hY)
    simpa only [one_mul, Function.comp_def] using hcomp
  have h1_indep : IndepFun A₁ B₁ (ntsLaw α₁ ν₁) :=
    indepFun_samuelsonForwardFactor_increment hL₁ hs hst T
  have h2_indep : IndepFun A₂ B₂ (ntsLaw α₂ ν₂) := by
    let r : ℝ≥0 := 0
    let s' : ℝ≥0 := ⟨s, hs⟩
    let t' : ℝ≥0 := ⟨t, ht⟩
    exact hL₂.hasIndepIncrements.indepFun_eval_sub (r := r) (s := s') (t := t')
      bot_le (Subtype.mk_le_mk.mpr hst) (ae_of_all _ hL₂.zero_apply)
  refine ⟨fun ω ↦ ?_, ?_, ?_, ?_⟩
  · rw [samuelsonForwardPrice_def, samuelsonForwardPrice_def]
    dsimp only [R, X₁, X₂]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  · have hpair := indepFun_prod_pair hA₁_meas hB₁_meas hA₂_meas hB₂_meas h1_indep h2_indep
    have hL_eq : samuelsonForwardPrice f₀ b h₁ h₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T =
        (fun p : ℝ × ℝ ↦ f₀ * Real.exp (h₁ s T + h₂ s T + p.1 + p.2)) ∘
          (fun ω ↦ (A₁ ω.1, A₂ ω.2)) := rfl
    have hR_eq : R = (fun p : ℝ × ℝ ↦ Real.exp (h₁ t T - h₁ s T + (h₂ t T - h₂ s T) +
        p.1 + p.2)) ∘ (fun ω ↦ (B₁ ω.1, B₂ ω.2)) := rfl
    rw [hL_eq, hR_eq]
    exact hpair.comp (by fun_prop) (by fun_prop)
  · have hR_eq : R = fun ω ↦
        (Real.exp ((h₁ t T - h₁ s T) + (h₂ t T - h₂ s T)) * Real.exp (1 * B₁ ω.1)) *
          Real.exp (1 * B₂ ω.2) := by
      ext ω; dsimp only [R]; rw [one_mul, one_mul, ← Real.exp_add, ← Real.exp_add]
    rw [hR_eq]
    exact (hB₁_int.const_mul _).mul_prod hB₂_int
  · have hcgf₁ : cgf (fun ω₁ ↦ X₁ t T ω₁) (ntsLaw α₁ ν₁) 1 =
        cgf A₁ (ntsLaw α₁ ν₁) 1 + cgf B₁ (ntsLaw α₁ ν₁) 1 := by
      have hsum : A₁ + B₁ = fun ω₁ ↦ X₁ t T ω₁ := by
        ext ω₁; dsimp only [Pi.add_apply, A₁, B₁]; ring
      simpa only [hsum] using h1_indep.cgf_add hA₁_int hB₁_int
    have hcgf₂ : cgf (X₂ t) (ntsLaw α₂ ν₂) 1 =
        cgf A₂ (ntsLaw α₂ ν₂) 1 + cgf B₂ (ntsLaw α₂ ν₂) 1 := by
      have hsum : A₂ + B₂ = X₂ t := by
        ext ω₂; dsimp only [Pi.add_apply, A₂, B₂]; ring
      simpa only [hsum] using h2_indep.cgf_add hA₂_int hB₂_int
    have hm₁_sub : h₁ t T - h₁ s T = -cgf B₁ (ntsLaw α₁ ν₁) 1 := by dsimp only [h₁]; linarith
    have hm₂_sub : h₂ t T - h₂ s T = -cgf B₂ (ntsLaw α₂ ν₂) 1 := by dsimp only [h₂]; linarith
    have hR_eq : R = fun ω ↦
        (Real.exp (h₁ t T - h₁ s T) * Real.exp (1 * B₁ ω.1)) *
          (Real.exp (h₂ t T - h₂ s T) * Real.exp (1 * B₂ ω.2)) := by
      ext ω; dsimp only [R]; rw [one_mul, one_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hR_eq]; dsimp only
    rw [integral_prod_mul (f := fun ω₁ ↦ Real.exp (h₁ t T - h₁ s T) * Real.exp (1 * B₁ ω₁))
        (g := fun ω₂ ↦ Real.exp (h₂ t T - h₂ s T) * Real.exp (1 * B₂ ω₂)),
      integral_const_mul, integral_const_mul, hm₁_sub, hm₂_sub,
      integral_exp_sub_cgf_eq_one hB₁_int, integral_exp_sub_cgf_eq_one hB₂_int, mul_one]

end SamuelsonForward

section SwapAndNOAModels

/-- **First Samuelson delivery-averaged swap weight** `\label{eq:gamma1}` (line 1000):
$\Gamma_1(u, T_1, T_2) = \frac{\gamma_1}{b(T_2 - T_1)}\left(e^{-b(T_1 - u)} -
e^{-b(T_2 - u)}\right)$. -/
def noaGamma1 (γ₁ b u T₁ T₂ : ℝ) : ℝ :=
  (γ₁ / (b * (T₂ - T₁))) * (Real.exp (-b * (T₁ - u)) - Real.exp (-b * (T₂ - u)))

/-- Defining equation for `noaGamma1`. -/
theorem noaGamma1_def (γ₁ b u T₁ T₂ : ℝ) :
    noaGamma1 γ₁ b u T₁ T₂ =
      (γ₁ / (b * (T₂ - T₁))) * (Real.exp (-b * (T₁ - u)) - Real.exp (-b * (T₂ - u))) := by rfl

/-- **Second delivery-averaged volatility weight** `\label{eq:gamma2}` (line 1004):
$\Gamma_2(T_1, T_2) = \frac{1}{T_2 - T_1} \int_{T_1}^{T_2} \gamma(u)\,du$. -/
def noaGamma2 (γ : ℝ → ℝ) (T₁ T₂ : ℝ) : ℝ :=
  (1 / (T₂ - T₁)) * ∫ u in T₁..T₂, γ u

/-- Defining equation for `noaGamma2`. -/
theorem noaGamma2_def (γ : ℝ → ℝ) (T₁ T₂ : ℝ) :
    noaGamma2 γ T₁ T₂ = (1 / (T₂ - T₁)) * ∫ u in T₁..T₂, γ u := by rfl

/-- **Derivative of `noaGamma1` in time $u$**:
$\partial_u \Gamma_1(u, T_1, T_2) = b\,\Gamma_1(u, T_1, T_2)$. -/
theorem hasDerivAt_noaGamma1 (γ₁ b T₁ T₂ u : ℝ) :
    HasDerivAt (fun r ↦ noaGamma1 γ₁ b r T₁ T₂) (b * noaGamma1 γ₁ b u T₁ T₂) u := by
  have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-b * (T₁ - r)))
      (b * Real.exp (-b * (T₁ - u))) u := by
    have harg : HasDerivAt (fun r : ℝ ↦ -b * (T₁ - r)) b u := by
      simpa using ((hasDerivAt_id u).const_sub T₁).const_mul (-b)
    simpa [mul_comm] using harg.exp
  have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-b * (T₂ - r)))
      (b * Real.exp (-b * (T₂ - u))) u := by
    have harg : HasDerivAt (fun r : ℝ ↦ -b * (T₂ - r)) b u := by
      simpa using ((hasDerivAt_id u).const_sub T₂).const_mul (-b)
    simpa [mul_comm] using harg.exp
  have hsub : HasDerivAt (fun r : ℝ ↦ Real.exp (-b * (T₁ - r)) - Real.exp (-b * (T₂ - r)))
      (b * (Real.exp (-b * (T₁ - u)) - Real.exp (-b * (T₂ - u)))) u := by
    simpa [mul_sub] using hd1.fun_sub hd2
  simpa [noaGamma1_def, mul_assoc, mul_left_comm] using hsub.const_mul (γ₁ / (b * (T₂ - T₁)))

/-- **Instantaneous-delivery average identity** (`Sabino_NCTS.tex`, lines 1007–1009): for
$b \ne 0$ and $T_1 \ne T_2$,
$\frac{1}{T_2 - T_1} \int_{T_1}^{T_2} \gamma_1 e^{-b(\tau - u)}\,d\tau = \Gamma_1(u, T_1, T_2)$. -/
theorem integral_samuelsonWeight_eq_noaGamma1 {γ₁ b u T₁ T₂ : ℝ} (hb : b ≠ 0) (hT : T₁ ≠ T₂) :
    (1 / (T₂ - T₁)) * ∫ τ in T₁..T₂, γ₁ * Real.exp (-b * (τ - u)) = noaGamma1 γ₁ b u T₁ T₂ := by
  have hd : ∀ τ ∈ uIcc T₁ T₂,
      HasDerivAt (fun r : ℝ ↦ -(γ₁ / b) * Real.exp (-b * (r - u)))
        (γ₁ * Real.exp (-b * (τ - u))) τ := by
    intro τ _
    have harg : HasDerivAt (fun r : ℝ ↦ -b * (r - u)) (-b) τ := by
      simpa using ((hasDerivAt_id τ).sub_const u).const_mul (-b)
    convert (harg.exp.const_mul (-(γ₁ / b))) using 1
    field_simp [hb]
  have hcont : Continuous (fun τ : ℝ ↦ γ₁ * Real.exp (-b * (τ - u))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable T₁ T₂),
    noaGamma1_def]
  have hT_sub : T₂ - T₁ ≠ 0 := sub_ne_zero.mpr hT.symm
  field_simp [hb, hT_sub]
  ring

/-- **Pathwise first factor in exponential/NOA swap models**
$X_1(t, T_1, T_2) = \int_0^t \Gamma_1(u, T_1, T_2)\,dL_1(u)$, defined via Stieltjes integration
by parts using $\partial_u \Gamma_1(u, T_1, T_2) = b\,\Gamma_1(u, T_1, T_2)$ as
$\Gamma_1(t, T_1, T_2) L_1(t) - \int_0^t b\,\Gamma_1(u, T_1, T_2) L_1(u)\,du$. -/
def noaFirstFactor {Ω : Type*} (γ₁ b : ℝ) (L₁ : ℝ → Ω → ℝ) (t T₁ T₂ : ℝ) (ω : Ω) : ℝ :=
  noaGamma1 γ₁ b t T₁ T₂ * L₁ t ω - ∫ u in (0 : ℝ)..t, (b * noaGamma1 γ₁ b u T₁ T₂) * L₁ u ω

/-- Defining equation for `noaFirstFactor`. -/
theorem noaFirstFactor_def {Ω : Type*} (γ₁ b : ℝ) (L₁ : ℝ → Ω → ℝ) (t T₁ T₂ : ℝ) (ω : Ω) :
    noaFirstFactor γ₁ b L₁ t T₁ T₂ ω =
      noaGamma1 γ₁ b t T₁ T₂ * L₁ t ω -
        ∫ u in (0 : ℝ)..t, (b * noaGamma1 γ₁ b u T₁ T₂) * L₁ u ω := by rfl

/-- **Exact factorization** of `noaFirstFactor` in terms of `ouIntegralProcess`
(`Sabino_NCTS.tex`, lines 1012–1015 corrected):
$X_1(t, T_1, T_2) = \Gamma_1(t, T_1, T_2)\,Z_1(t)$. -/
theorem noaFirstFactor_eq_noaGamma1_mul_ouIntegral {Ω : Type*} (γ₁ b : ℝ) (L₁ : ℝ → Ω → ℝ)
    (t T₁ T₂ : ℝ) (ω : Ω) :
    noaFirstFactor γ₁ b L₁ t T₁ T₂ ω =
      noaGamma1 γ₁ b t T₁ T₂ * ouIntegralProcess b L₁ t ω := by
  rw [noaFirstFactor_def, ouIntegralProcess_def, mul_sub]
  congr 1
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [noaGamma1_def]
  have h1 : Real.exp (-b * (T₁ - u)) = Real.exp (-b * (T₁ - t)) * Real.exp (-b * (t - u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-b * (T₂ - u)) = Real.exp (-b * (T₂ - t)) * Real.exp (-b * (t - u)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  ring

/-- **Erratum witness (`Sabino_NCTS.tex`, lines 1013–1015)**: for $b > 0$,
$0 < t < T \le T_1 < T_2$, $\gamma_1 \ne 0$, $\sigma \ne 0$, $0 < \alpha < 1$, and $\nu > 0$,
the exact evaluation $\Gamma_1(t, T_1, T_2) Z(t)$ differs strictly from the paper's maturity
evaluation $\Gamma_1(T, T_1, T_2) Z(t)$ both in the deterministic weight and in the
characteristic function at $u = 1$. -/
theorem noaFirstFactor_ne_maturity_gamma1 {γ₁ b t T T₁ T₂ σ α ν : ℝ}
    (hγ₁ : γ₁ ≠ 0) (hb : 0 < b) (ht : 0 < t) (htT : t < T) (hT12 : T₁ < T₂)
    (hσ : σ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) :
    noaGamma1 γ₁ b t T₁ T₂ ≠ noaGamma1 γ₁ b T T₁ T₂ ∧
      ∫ ω, Complex.exp
          (Complex.I * 1 * (noaFirstFactor γ₁ b (ntsProcess 0 σ α ν) t T₁ T₂ ω : ℂ))
          ∂(ntsLaw α ν) ≠
        ∫ ω, Complex.exp (Complex.I * 1 *
          ((noaGamma1 γ₁ b T T₁ T₂ * ouSNTSIntegral b σ α ν t ω : ℝ) : ℂ)) ∂(ntsLaw α ν) := by
  have hT_ne : T₂ - T₁ ≠ 0 := sub_ne_zero.mpr hT12.ne'
  have h_diff_pos : 0 < Real.exp (-b * T₁) - Real.exp (-b * T₂) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  have h_fac : ∀ r : ℝ,
      noaGamma1 γ₁ b r T₁ T₂ =
        (γ₁ / (b * (T₂ - T₁)) * (Real.exp (-b * T₁) - Real.exp (-b * T₂))) * Real.exp (b * r) := by
    intro r
    rw [noaGamma1_def]
    have h1 : Real.exp (-b * (T₁ - r)) = Real.exp (-b * T₁) * Real.exp (b * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-b * (T₂ - r)) = Real.exp (-b * T₂) * Real.exp (b * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2]; ring
  let C₀ : ℝ := γ₁ / (b * (T₂ - T₁)) * (Real.exp (-b * T₁) - Real.exp (-b * T₂))
  have hC₀_ne : C₀ ≠ 0 := by
    dsimp only [C₀]
    exact mul_ne_zero (div_ne_zero hγ₁ (mul_ne_zero hb.ne' hT_ne)) h_diff_pos.ne'
  have h_exp_lt : Real.exp (b * t) < Real.exp (b * T) := Real.exp_lt_exp.mpr (by nlinarith)
  have h_weight_ne : noaGamma1 γ₁ b t T₁ T₂ ≠ noaGamma1 γ₁ b T T₁ T₂ := by
    rw [h_fac t, h_fac T]
    intro h
    exact h_exp_lt.ne (mul_left_cancel₀ hC₀_ne h)
  refine ⟨h_weight_ne, ?_⟩
  simp_rw [noaFirstFactor_eq_noaGamma1_mul_ouIntegral, ← ouSNTSIntegral_def]
  refine charFun_scalar_mul_ouSNTSIntegral_ne hb hα0 hα1 hν ht hσ ?_
  rw [h_fac t, h_fac T]
  have hC₀_sq : C₀ ^ 2 ≠ 0 := pow_ne_zero 2 hC₀_ne
  intro hsq
  have heq_sq : (Real.exp (b * t)) ^ 2 = (Real.exp (b * T)) ^ 2 := by
    have hmul : C₀ ^ 2 * (Real.exp (b * t)) ^ 2 = C₀ ^ 2 * (Real.exp (b * T)) ^ 2 := by
      nlinarith [hsq]
    exact mul_left_cancel₀ hC₀_sq hmul
  have hexp_eq : Real.exp (b * t) = Real.exp (b * T) := by
    have habs := congr_arg Real.sqrt heq_sq
    simpa [Real.sqrt_sq (Real.exp_pos _).le] using habs
  exact h_exp_lt.ne hexp_eq

/-- **Increment formula** for `noaFirstFactor`: for $0 \le s \le t$ and any càdlàg path
$L_1(\cdot, \omega)$,
$X_1(t, T_1, T_2) - X_1(s, T_1, T_2) = \Gamma_1(t, T_1, T_2)\,\mathrm{ouIncrement}\,b\,L_1\,s\,t$.
-/
theorem noaFirstFactor_sub_eq {Ω : Type*} {γ₁ b : ℝ} {L₁ : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L₁ (u : ℝ) ω)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (T₁ T₂ : ℝ) :
    noaFirstFactor γ₁ b L₁ t T₁ T₂ ω - noaFirstFactor γ₁ b L₁ s T₁ T₂ ω =
      noaGamma1 γ₁ b t T₁ T₂ * ouIncrement b L₁ s t ω := by
  rw [noaFirstFactor_eq_noaGamma1_mul_ouIntegral, noaFirstFactor_eq_noaGamma1_mul_ouIntegral,
    ouIntegralProcess_add b hf hs hst, mul_add]
  have hscale : noaGamma1 γ₁ b t T₁ T₂ * Real.exp (-b * (t - s)) = noaGamma1 γ₁ b s T₁ T₂ := by
    rw [noaGamma1_def, noaGamma1_def]
    have h1 : Real.exp (-b * (T₁ - t)) * Real.exp (-b * (t - s)) = Real.exp (-b * (T₁ - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-b * (T₂ - t)) * Real.exp (-b * (t - s)) = Real.exp (-b * (T₂ - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (γ₁ / (b * (T₂ - T₁))) * (Real.exp (-b * (T₁ - t)) - Real.exp (-b * (T₂ - t))) *
          Real.exp (-b * (t - s))
      _ = (γ₁ / (b * (T₂ - T₁))) * (Real.exp (-b * (T₁ - t)) * Real.exp (-b * (t - s)) -
            Real.exp (-b * (T₂ - t)) * Real.exp (-b * (t - s))) := by ring
      _ = (γ₁ / (b * (T₂ - T₁))) * (Real.exp (-b * (T₁ - s)) - Real.exp (-b * (T₂ - s))) := by
          rw [h1, h2]
  rw [← mul_assoc, hscale]; ring

/-- **Independent increments** of $t \mapsto X_1(t, T_1, T_2)$: for $0 \le s \le t$ and any Lévy
process $L_1$, $X_1(s, T_1, T_2)$ is independent of $X_1(t, T_1, T_2) - X_1(s, T_1, T_2)$. -/
theorem indepFun_noaFirstFactor_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ₁ b : ℝ} {L₁ : ℝ → Ω → ℝ} (hL₁ : IsLevyProcess P L₁) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (T₁ T₂ : ℝ) :
    IndepFun (fun ω ↦ noaFirstFactor γ₁ b L₁ s T₁ T₂ ω)
      (fun ω ↦ noaFirstFactor γ₁ b L₁ t T₁ T₂ ω - noaFirstFactor γ₁ b L₁ s T₁ T₂ ω) P := by
  have hsub : (fun ω ↦ noaFirstFactor γ₁ b L₁ t T₁ T₂ ω - noaFirstFactor γ₁ b L₁ s T₁ T₂ ω) =
      (fun x ↦ noaGamma1 γ₁ b t T₁ T₂ * x) ∘ ouIncrement b L₁ s t := by
    ext ω; exact noaFirstFactor_sub_eq (hL₁.isCadlag ω) hs hst T₁ T₂
  have hcur : (fun ω ↦ noaFirstFactor γ₁ b L₁ s T₁ T₂ ω) =
      (fun x ↦ noaGamma1 γ₁ b s T₁ T₂ * x) ∘ ouProcess b (fun _ ↦ 0) L₁ s := by
    ext ω
    rw [Function.comp_apply, noaFirstFactor_eq_noaGamma1_mul_ouIntegral, ouProcess_def,
      zero_mul, zero_add]
  rw [hsub, hcur]
  exact (indepFun_ouProcess_ouIncrement b hL₁ measurable_const
    (indepFun_const_left 0 _) hs hst).comp (measurable_const_mul _) (measurable_const_mul _)

/-- **Exponential swap price** (`Sabino_NCTS.tex`, §4.5, lines 987–990):
$F_{\mathrm{exp}}(t, T_1, T_2) = F_0 \exp\bigl(X_1(t, T_1, T_2) + \Gamma_2(T_1, T_2) X_2(t)
- m_1(t, T_1, T_2) - m_2(t, T_1, T_2)\bigr)$. -/
def exponentialSwapPrice {Ω₁ Ω₂ : Type*} (F₀ γ₁ b : ℝ) (γ : ℝ → ℝ)
    (m₁ m₂ : ℝ → ℝ → ℝ → ℝ) (L₁ : ℝ → Ω₁ → ℝ) (X₂ : ℝ → Ω₂ → ℝ) (t T₁ T₂ : ℝ)
    (ω : Ω₁ × Ω₂) : ℝ :=
  F₀ * Real.exp (noaFirstFactor γ₁ b L₁ t T₁ T₂ ω.1 +
    noaGamma2 γ T₁ T₂ * X₂ t ω.2 - m₁ t T₁ T₂ - m₂ t T₁ T₂)

/-- Defining equation for `exponentialSwapPrice`. -/
theorem exponentialSwapPrice_def {Ω₁ Ω₂ : Type*} (F₀ γ₁ b : ℝ) (γ : ℝ → ℝ)
    (m₁ m₂ : ℝ → ℝ → ℝ → ℝ) (L₁ : ℝ → Ω₁ → ℝ) (X₂ : ℝ → Ω₂ → ℝ) (t T₁ T₂ : ℝ)
    (ω : Ω₁ × Ω₂) :
    exponentialSwapPrice F₀ γ₁ b γ m₁ m₂ L₁ X₂ t T₁ T₂ ω =
      F₀ * Real.exp (noaFirstFactor γ₁ b L₁ t T₁ T₂ ω.1 +
        noaGamma2 γ T₁ T₂ * X₂ t ω.2 - m₁ t T₁ T₂ - m₂ t T₁ T₂) := by rfl

/-- **Risk-neutral martingale expectation for the exponential swap model**
(`Sabino_NCTS.tex`, lines 987–990): when
$m_1(t, T_1, T_2) = \mathrm{cgf}(X_1(t, T_1, T_2))(1)$ and
$m_2(t, T_1, T_2) = \mathrm{cgf}(\Gamma_2(T_1, T_2) X_2(t))(1)$,
$\mathbb{E}[F_{\mathrm{exp}}(t, T_1, T_2)] = F_0$. -/
theorem integral_exponentialSwapPrice_eq_init {F₀ γ₁ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ t T₁ T₂ : ℝ}
    (γ : ℝ → ℝ) (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t)
    (hcrit₁ : σ₁ ^ 2 * (noaGamma1 γ₁ b t T₁ T₂) ^ 2 / 2 < (1 - α₁) / ν₁)
    (hcrit₂ : θ₂ * noaGamma2 γ T₁ T₂ + σ₂ ^ 2 * (noaGamma2 γ T₁ T₂) ^ 2 / 2 < (1 - α₂) / ν₂) :
    let X₁ := fun u v w ω ↦ noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) u v w ω
    let X₂ := ntsProcess θ₂ σ₂ α₂ ν₂
    let m₁ := fun u v w ↦ cgf (fun ω ↦ X₁ u v w ω) (ntsLaw α₁ ν₁) 1
    let m₂ := fun u v w ↦ cgf (fun ω ↦ noaGamma2 γ v w * X₂ u ω) (ntsLaw α₂ ν₂) 1
    Integrable (exponentialSwapPrice F₀ γ₁ b γ m₁ m₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T₁ T₂)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
    ∫ ω, exponentialSwapPrice F₀ γ₁ b γ m₁ m₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T₁ T₂ ω
        ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) = F₀ := by
  intro X₁ X₂ m₁ m₂
  have h1_int : Integrable (fun ω₁ ↦ Real.exp (1 * X₁ t T₁ T₂ ω₁)) (ntsLaw α₁ ν₁) := by
    have hZ_int := integrable_exp_mul_ouSNTSIntegral hb hα₁0 hα₁1 hν₁ ht hcrit₁
    refine hZ_int.congr (ae_of_all _ fun ω₁ ↦ ?_)
    dsimp only [X₁]
    rw [noaFirstFactor_eq_noaGamma1_mul_ouIntegral, ← ouSNTSIntegral_def, one_mul]
  have h2_int : Integrable (fun ω₂ ↦ Real.exp (1 * (noaGamma2 γ T₁ T₂ * X₂ t ω₂)))
      (ntsLaw α₂ ν₂) := by
    have hY_int := integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ ht hcrit₂
    refine hY_int.congr (ae_of_all _ fun ω₂ ↦ ?_)
    dsimp only [X₂]; ring_nf
  let f : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
    fun ω₁ ↦ F₀ * Real.exp (-(m₁ t T₁ T₂ + m₂ t T₁ T₂)) * Real.exp (1 * X₁ t T₁ T₂ ω₁)
  let g : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
    fun ω₂ ↦ Real.exp (1 * (noaGamma2 γ T₁ T₂ * X₂ t ω₂))
  have hprod_int : Integrable (fun ω ↦ f ω.1 * g ω.2) ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) :=
    (h1_int.const_mul _).mul_prod h2_int
  have hfun_eq : exponentialSwapPrice F₀ γ₁ b γ m₁ m₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T₁ T₂ =
      fun ω ↦ f ω.1 * g ω.2 := by
    ext ⟨ω₁, ω₂⟩
    rw [exponentialSwapPrice_def]
    dsimp only [f, g, X₁, X₂]
    rw [one_mul, one_mul, show noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω₁ +
        noaGamma2 γ T₁ T₂ * ntsProcess θ₂ σ₂ α₂ ν₂ t ω₂ - m₁ t T₁ T₂ - m₂ t T₁ T₂ =
      -(m₁ t T₁ T₂ + m₂ t T₁ T₂) + noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω₁ +
        noaGamma2 γ T₁ T₂ * ntsProcess θ₂ σ₂ α₂ ν₂ t ω₂ by ring,
      Real.exp_add, Real.exp_add]
    ring
  rw [hfun_eq]
  refine ⟨hprod_int, ?_⟩
  rw [integral_prod_mul]
  dsimp only [f, g]
  rw [integral_const_mul,
    show (∫ ω₁, Real.exp (1 * X₁ t T₁ T₂ ω₁) ∂(ntsLaw α₁ ν₁)) =
        Real.exp (cgf (fun ω ↦ X₁ t T₁ T₂ ω) (ntsLaw α₁ ν₁) 1) from
      by rw [cgf, Real.exp_log (mgf_pos h1_int), mgf],
    show (∫ ω₂, Real.exp (1 * (noaGamma2 γ T₁ T₂ * X₂ t ω₂)) ∂(ntsLaw α₂ ν₂)) =
        Real.exp (cgf (fun ω ↦ noaGamma2 γ T₁ T₂ * X₂ t ω) (ntsLaw α₂ ν₂) 1) from
      by rw [cgf, Real.exp_log (mgf_pos h2_int), mgf]]
  dsimp only [m₁, m₂]
  rw [neg_add, Real.exp_add]
  have hexp1 : Real.exp (-cgf (fun ω ↦ X₁ t T₁ T₂ ω) (ntsLaw α₁ ν₁) 1) *
      Real.exp (cgf (fun ω ↦ X₁ t T₁ T₂ ω) (ntsLaw α₁ ν₁) 1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp (-cgf (fun ω ↦ noaGamma2 γ T₁ T₂ * X₂ t ω) (ntsLaw α₂ ν₂) 1) *
      Real.exp (cgf (fun ω ↦ noaGamma2 γ T₁ T₂ * X₂ t ω) (ntsLaw α₂ ν₂) 1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination
    F₀ * Real.exp (-cgf (fun ω ↦ X₁ t T₁ T₂ ω) (ntsLaw α₁ ν₁) 1) *
      Real.exp (cgf (fun ω ↦ X₁ t T₁ T₂ ω) (ntsLaw α₁ ν₁) 1) * hexp2 +
    F₀ * hexp1

/-- **Two-time martingale / independent-ratio transition for the exponential swap model**
(`Sabino_NCTS.tex`, §4.5, lines 987–990): for $0 \le s \le t$ and exponential-integrability
parameters on $[0, t]$, the swap-price ratio
$R = \exp\bigl((X_1(t, T_1, T_2) - X_1(s, T_1, T_2)) + \Gamma_2(T_1, T_2)(X_2(t) - X_2(s)) -
(m_1(t, T_1, T_2) - m_1(s, T_1, T_2)) - (m_2(t, T_1, T_2) - m_2(s, T_1, T_2))\bigr)$ satisfies
$F_{\mathrm{exp}}(t, T_1, T_2) = F_{\mathrm{exp}}(s, T_1, T_2) R$, is independent of
$F_{\mathrm{exp}}(s, T_1, T_2)$, is integrable, and has expectation $1$ under
`(ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)`. -/
theorem exponentialSwapPrice_martingale_step {F₀ γ₁ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ s t T₁ T₂ : ℝ}
    (γ : ℝ → ℝ) (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (hs : 0 ≤ s) (hst : s ≤ t)
    (hcrit₁ : σ₁ ^ 2 * (noaGamma1 γ₁ b t T₁ T₂) ^ 2 / 2 < (1 - α₁) / ν₁)
    (hcrit₂ : θ₂ * noaGamma2 γ T₁ T₂ + σ₂ ^ 2 * (noaGamma2 γ T₁ T₂) ^ 2 / 2 < (1 - α₂) / ν₂) :
    let X₁ := fun u v w ω ↦ noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) u v w ω
    let X₂ := ntsProcess θ₂ σ₂ α₂ ν₂
    let m₁ := fun u v w ↦ cgf (fun ω ↦ X₁ u v w ω) (ntsLaw α₁ ν₁) 1
    let m₂ := fun u v w ↦ cgf (fun ω ↦ noaGamma2 γ v w * X₂ u ω) (ntsLaw α₂ ν₂) 1
    let R := fun ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ↦
      Real.exp ((X₁ t T₁ T₂ ω.1 - X₁ s T₁ T₂ ω.1) +
        noaGamma2 γ T₁ T₂ * (X₂ t ω.2 - X₂ s ω.2) -
        (m₁ t T₁ T₂ - m₁ s T₁ T₂) - (m₂ t T₁ T₂ - m₂ s T₁ T₂))
    (∀ ω, exponentialSwapPrice F₀ γ₁ b γ m₁ m₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T₁ T₂ ω =
      exponentialSwapPrice F₀ γ₁ b γ m₁ m₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T₁ T₂ ω * R ω) ∧
    IndepFun (exponentialSwapPrice F₀ γ₁ b γ m₁ m₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T₁ T₂) R
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
    Integrable R ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
    ∫ ω, R ω ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) = 1 := by
  intro X₁ X₂ m₁ m₂ R
  have ht : 0 ≤ t := hs.trans hst
  have hL₁ : IsLevyProcess (ntsLaw α₁ ν₁) (ntsProcess 0 σ₁ α₁ ν₁) :=
    isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁
  have hL₂ : IsLevyProcess (ntsLaw α₂ ν₂) X₂ :=
    isLevyProcess_ntsProcess θ₂ σ₂ hα₂0 hα₂1 hν₂
  let A₁ := fun ω₁ ↦ X₁ s T₁ T₂ ω₁
  let B₁ := fun ω₁ ↦ X₁ t T₁ T₂ ω₁ - X₁ s T₁ T₂ ω₁
  let A₂ := fun ω₂ ↦ noaGamma2 γ T₁ T₂ * X₂ s ω₂
  let B₂ := fun ω₂ ↦ noaGamma2 γ T₁ T₂ * (X₂ t ω₂ - X₂ s ω₂)
  have hcrit₁_s : σ₁ ^ 2 * (noaGamma1 γ₁ b s T₁ T₂) ^ 2 / 2 < (1 - α₁) / ν₁ := by
    have hscale : noaGamma1 γ₁ b s T₁ T₂ =
        noaGamma1 γ₁ b t T₁ T₂ * Real.exp (-b * (t - s)) := by
      rw [noaGamma1_def, noaGamma1_def]
      have h1 : Real.exp (-b * (T₁ - t)) * Real.exp (-b * (t - s)) = Real.exp (-b * (T₁ - s)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-b * (T₂ - t)) * Real.exp (-b * (t - s)) = Real.exp (-b * (T₂ - s)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (γ₁ / (b * (T₂ - T₁))) * (Real.exp (-b * (T₁ - s)) - Real.exp (-b * (T₂ - s)))
        _ = (γ₁ / (b * (T₂ - T₁))) * (Real.exp (-b * (T₁ - t)) * Real.exp (-b * (t - s)) -
              Real.exp (-b * (T₂ - t)) * Real.exp (-b * (t - s))) := by rw [h1, h2]
        _ = (γ₁ / (b * (T₂ - T₁))) * (Real.exp (-b * (T₁ - t)) - Real.exp (-b * (T₂ - t))) *
              Real.exp (-b * (t - s)) := by ring
    have hexp_le : Real.exp (-b * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsq_le : (Real.exp (-b * (t - s))) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-b * (t - s))]
    have hgamma_sq : (noaGamma1 γ₁ b s T₁ T₂) ^ 2 ≤ (noaGamma1 γ₁ b t T₁ T₂) ^ 2 := by
      rw [hscale, mul_pow]
      nlinarith [sq_nonneg (noaGamma1 γ₁ b t T₁ T₂)]
    have hσ : 0 ≤ σ₁ ^ 2 / 2 := by positivity
    nlinarith
  have hA₁_int : Integrable (fun ω₁ ↦ Real.exp (1 * A₁ ω₁)) (ntsLaw α₁ ν₁) := by
    refine (integrable_exp_mul_ouSNTSIntegral hb hα₁0 hα₁1 hν₁ hs hcrit₁_s).congr
      (ae_of_all _ fun ω₁ ↦ ?_)
    dsimp only [A₁, X₁]
    rw [noaFirstFactor_eq_noaGamma1_mul_ouIntegral, ← ouSNTSIntegral_def, one_mul]
  have hA₁_meas : Measurable A₁ := by
    have heq : A₁ = fun ω₁ ↦ noaGamma1 γ₁ b s T₁ T₂ *
        ouIntegralProcess b (ntsProcess 0 σ₁ α₁ ν₁) s ω₁ := by
      ext ω₁
      exact noaFirstFactor_eq_noaGamma1_mul_ouIntegral γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) s T₁ T₂ ω₁
    rw [heq]
    exact (measurable_ouIntegralProcess b hL₁ hs).const_mul _
  have hB₁_eq : B₁ = fun ω₁ ↦ noaGamma1 γ₁ b t T₁ T₂ *
      ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) s t ω₁ := by
    ext ω₁; exact noaFirstFactor_sub_eq (hL₁.isCadlag ω₁) hs hst T₁ T₂
  have hB₁_meas : Measurable B₁ := by
    rw [hB₁_eq]
    exact (measurable_ouIncrement b hL₁ hs hst).const_mul _
  have hB₁_id : IdentDistrib B₁ (fun ω₁ ↦ noaGamma1 γ₁ b t T₁ T₂ *
      ouSNTSIntegral b σ₁ α₁ ν₁ (t - s) ω₁) (ntsLaw α₁ ν₁) (ntsLaw α₁ ν₁) := by
    rw [hB₁_eq, ouSNTSIntegral_def]
    exact (identDistrib_ouIncrement b hL₁ hs hst).comp (measurable_const_mul _)
  have hB₁_int : Integrable (fun ω₁ ↦ Real.exp (1 * B₁ ω₁)) (ntsLaw α₁ ν₁) := by
    have hZ := integrable_exp_mul_ouSNTSIntegral hb hα₁0 hα₁1 hν₁ (sub_nonneg.mpr hst) hcrit₁
    have hcomp := (hB₁_id.comp Real.measurable_exp).integrable_iff.mpr hZ
    simpa only [one_mul, Function.comp_def] using hcomp
  have hA₂_int : Integrable (fun ω₂ ↦ Real.exp (1 * A₂ ω₂)) (ntsLaw α₂ ν₂) := by
    refine (integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ hs hcrit₂).congr
      (ae_of_all _ fun ω₂ ↦ ?_)
    dsimp only [A₂, X₂]; ring_nf
  have hA₂_meas : Measurable A₂ := (hL₂.measurable_eval hs).const_mul _
  have hB₂_meas : Measurable B₂ :=
    ((hL₂.measurable_eval ht).sub (hL₂.measurable_eval hs)).const_mul _
  have hB₂_id : IdentDistrib B₂ (fun ω₂ ↦ noaGamma2 γ T₁ T₂ * X₂ (t - s) ω₂)
      (ntsLaw α₂ ν₂) (ntsLaw α₂ ν₂) :=
    (hL₂.identDistrib_sub hs hst).comp (measurable_const_mul _)
  have hB₂_int : Integrable (fun ω₂ ↦ Real.exp (1 * B₂ ω₂)) (ntsLaw α₂ ν₂) := by
    have hY := integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ (sub_nonneg.mpr hst) hcrit₂
    have hcomp := (hB₂_id.comp Real.measurable_exp).integrable_iff.mpr hY
    simpa only [one_mul, Function.comp_def] using hcomp
  have h1_indep : IndepFun A₁ B₁ (ntsLaw α₁ ν₁) :=
    indepFun_noaFirstFactor_increment hL₁ hs hst T₁ T₂
  have h2_indep : IndepFun A₂ B₂ (ntsLaw α₂ ν₂) := by
    let r : ℝ≥0 := 0
    let s' : ℝ≥0 := ⟨s, hs⟩
    let t' : ℝ≥0 := ⟨t, ht⟩
    have hraw : IndepFun (X₂ s) (fun ω₂ ↦ X₂ t ω₂ - X₂ s ω₂) (ntsLaw α₂ ν₂) :=
      hL₂.hasIndepIncrements.indepFun_eval_sub (r := r) (s := s') (t := t')
        bot_le (Subtype.mk_le_mk.mpr hst) (ae_of_all _ hL₂.zero_apply)
    exact hraw.comp (measurable_const_mul (noaGamma2 γ T₁ T₂))
      (measurable_const_mul (noaGamma2 γ T₁ T₂))
  refine ⟨fun ω ↦ ?_, ?_, ?_, ?_⟩
  · rw [exponentialSwapPrice_def, exponentialSwapPrice_def]
    dsimp only [R, X₁, X₂]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  · have hpair := indepFun_prod_pair hA₁_meas hB₁_meas hA₂_meas hB₂_meas h1_indep h2_indep
    have hL_eq : exponentialSwapPrice F₀ γ₁ b γ m₁ m₂ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T₁ T₂ =
        (fun p : ℝ × ℝ ↦ F₀ * Real.exp (p.1 + p.2 - m₁ s T₁ T₂ - m₂ s T₁ T₂)) ∘
          (fun ω ↦ (A₁ ω.1, A₂ ω.2)) := rfl
    have hR_eq : R = (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2 -
        (m₁ t T₁ T₂ - m₁ s T₁ T₂) - (m₂ t T₁ T₂ - m₂ s T₁ T₂))) ∘
          (fun ω ↦ (B₁ ω.1, B₂ ω.2)) := by
      ext ω; dsimp only [R, B₁, B₂, Function.comp_apply]
    rw [hL_eq, hR_eq]
    exact hpair.comp (by fun_prop) (by fun_prop)
  · have hR_eq : R = fun ω ↦
        (Real.exp (-((m₁ t T₁ T₂ - m₁ s T₁ T₂) + (m₂ t T₁ T₂ - m₂ s T₁ T₂))) *
          Real.exp (1 * B₁ ω.1)) * Real.exp (1 * B₂ ω.2) := by
      ext ω; dsimp only [R, B₁, B₂]
      rw [one_mul, one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hR_eq]
    exact (hB₁_int.const_mul _).mul_prod hB₂_int
  · have hcgf₁ : cgf (fun ω₁ ↦ X₁ t T₁ T₂ ω₁) (ntsLaw α₁ ν₁) 1 =
        cgf A₁ (ntsLaw α₁ ν₁) 1 + cgf B₁ (ntsLaw α₁ ν₁) 1 := by
      have hsum : A₁ + B₁ = fun ω₁ ↦ X₁ t T₁ T₂ ω₁ := by
        ext ω₁; dsimp only [Pi.add_apply, A₁, B₁]; ring
      simpa only [hsum] using h1_indep.cgf_add hA₁_int hB₁_int
    have hcgf₂ : cgf (fun ω₂ ↦ noaGamma2 γ T₁ T₂ * X₂ t ω₂) (ntsLaw α₂ ν₂) 1 =
        cgf A₂ (ntsLaw α₂ ν₂) 1 + cgf B₂ (ntsLaw α₂ ν₂) 1 := by
      have hsum : A₂ + B₂ = fun ω₂ ↦ noaGamma2 γ T₁ T₂ * X₂ t ω₂ := by
        ext ω₂; dsimp only [Pi.add_apply, A₂, B₂]; ring
      simpa only [hsum] using h2_indep.cgf_add hA₂_int hB₂_int
    have hm₁_sub : -(m₁ t T₁ T₂ - m₁ s T₁ T₂) = -cgf B₁ (ntsLaw α₁ ν₁) 1 := by
      dsimp only [m₁]; linarith
    have hm₂_sub : -(m₂ t T₁ T₂ - m₂ s T₁ T₂) = -cgf B₂ (ntsLaw α₂ ν₂) 1 := by
      dsimp only [m₂]; linarith
    have hR_eq : R = fun ω ↦
        (Real.exp (-(m₁ t T₁ T₂ - m₁ s T₁ T₂)) * Real.exp (1 * B₁ ω.1)) *
          (Real.exp (-(m₂ t T₁ T₂ - m₂ s T₁ T₂)) * Real.exp (1 * B₂ ω.2)) := by
      ext ω; dsimp only [R, B₁, B₂]
      rw [one_mul, one_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hR_eq]; dsimp only
    rw [integral_prod_mul
        (f := fun ω₁ ↦ Real.exp (-(m₁ t T₁ T₂ - m₁ s T₁ T₂)) * Real.exp (1 * B₁ ω₁))
        (g := fun ω₂ ↦ Real.exp (-(m₂ t T₁ T₂ - m₂ s T₁ T₂)) * Real.exp (1 * B₂ ω₂)),
      integral_const_mul, integral_const_mul, hm₁_sub, hm₂_sub,
      integral_exp_sub_cgf_eq_one hB₁_int, integral_exp_sub_cgf_eq_one hB₂_int, mul_one]

/-- **Piccirilli et al. Non-Overlapping-Arbitrage (NOA) swap price** (`\label{eq:noa}`,
lines 994–996):
$F(t, T_1, T_2) = F_0 + X_1(t, T_1, T_2) + \Gamma_2(T_1, T_2)\,X_2(t)$. -/
def noaSwapPrice {Ω₁ Ω₂ : Type*} (F₀ γ₁ b : ℝ) (γ : ℝ → ℝ) (L₁ : ℝ → Ω₁ → ℝ)
    (X₂ : ℝ → Ω₂ → ℝ) (t T₁ T₂ : ℝ) (ω : Ω₁ × Ω₂) : ℝ :=
  F₀ + noaFirstFactor γ₁ b L₁ t T₁ T₂ ω.1 + noaGamma2 γ T₁ T₂ * X₂ t ω.2

/-- Defining equation for `noaSwapPrice`. -/
theorem noaSwapPrice_def {Ω₁ Ω₂ : Type*} (F₀ γ₁ b : ℝ) (γ : ℝ → ℝ) (L₁ : ℝ → Ω₁ → ℝ)
    (X₂ : ℝ → Ω₂ → ℝ) (t T₁ T₂ : ℝ) (ω : Ω₁ × Ω₂) :
    noaSwapPrice F₀ γ₁ b γ L₁ X₂ t T₁ T₂ ω =
      F₀ + noaFirstFactor γ₁ b L₁ t T₁ T₂ ω.1 + noaGamma2 γ T₁ T₂ * X₂ t ω.2 := by rfl

private lemma integrable_ouSNTSIntegral (b σ α ν t : ℝ) (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) :
    Integrable (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) := by
  have hint_z : (0 : ℝ) ∈ interior (integrableExpSet (ouSNTSIntegral b σ α ν t) (ntsLaw α ν)) :=
    zero_mem_interior_integrableExpSet_ouSNTSIntegral hb hα0 hα1 hν ht
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint_z)
  have hpos_mem : (r / 2 : ℝ) ∈ integrableExpSet (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) :=
    hsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  have hneg_mem : (-(r / 2) : ℝ) ∈ integrableExpSet (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) :=
    hsub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]; linarith)
  have hdom : Integrable (fun ω ↦ (2 / r) * (Real.exp ((r / 2) * ouSNTSIntegral b σ α ν t ω) +
      Real.exp (-(r / 2) * ouSNTSIntegral b σ α ν t ω))) (ntsLaw α ν) :=
    (hpos_mem.add hneg_mem).const_mul (2 / r)
  have hmZ : Measurable (ouSNTSIntegral b σ α ν t) := by
    rw [ouSNTSIntegral_def]
    exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν) ht
  refine hdom.mono' hmZ.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs : |ouSNTSIntegral b σ α ν t ω| * (r / 2) ≤
      Real.exp ((r / 2) * ouSNTSIntegral b σ α ν t ω) +
      Real.exp (-(r / 2) * ouSNTSIntegral b σ α ν t ω) := by
    rcases le_total 0 (ouSNTSIntegral b σ α ν t ω) with h | h
    · rw [abs_of_nonneg h]
      have h1 := Real.add_one_le_exp ((r / 2) * ouSNTSIntegral b σ α ν t ω)
      have h2 := Real.exp_pos (-(r / 2) * ouSNTSIntegral b σ α ν t ω)
      linarith
    · rw [abs_of_nonpos h]
      have h1 := Real.add_one_le_exp (-(r / 2) * ouSNTSIntegral b σ α ν t ω)
      have h2 := Real.exp_pos ((r / 2) * ouSNTSIntegral b σ α ν t ω)
      linarith
  calc |ouSNTSIntegral b σ α ν t ω|
    _ = (2 / r) * (|ouSNTSIntegral b σ α ν t ω| * (r / 2)) := by field_simp [hr.ne']
    _ ≤ (2 / r) * (Real.exp ((r / 2) * ouSNTSIntegral b σ α ν t ω) +
          Real.exp (-(r / 2) * ouSNTSIntegral b σ α ν t ω)) :=
        mul_le_mul_of_nonneg_left habs (by positivity)

private lemma integrable_centered_ntsProcess (σ α ν t : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) :
    Integrable (ntsProcess 0 σ α ν t) (ntsLaw α ν) := by
  have hint_z : (0 : ℝ) ∈ interior (integrableExpSet (ntsProcess 0 σ α ν t) (ntsLaw α ν)) :=
    zero_mem_interior_integrableExpSet_ntsProcess hα0 hα1 hν ht
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint_z)
  have hpos_mem : (r / 2 : ℝ) ∈ integrableExpSet (ntsProcess 0 σ α ν t) (ntsLaw α ν) :=
    hsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  have hneg_mem : (-(r / 2) : ℝ) ∈ integrableExpSet (ntsProcess 0 σ α ν t) (ntsLaw α ν) :=
    hsub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]; linarith)
  have hdom : Integrable (fun ω ↦ (2 / r) * (Real.exp ((r / 2) * ntsProcess 0 σ α ν t ω) +
      Real.exp (-(r / 2) * ntsProcess 0 σ α ν t ω))) (ntsLaw α ν) :=
    (hpos_mem.add hneg_mem).const_mul (2 / r)
  have hmY : Measurable (ntsProcess 0 σ α ν t) :=
    (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν).measurable_eval ht
  refine hdom.mono' hmY.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs : |ntsProcess 0 σ α ν t ω| * (r / 2) ≤
      Real.exp ((r / 2) * ntsProcess 0 σ α ν t ω) +
      Real.exp (-(r / 2) * ntsProcess 0 σ α ν t ω) := by
    rcases le_total 0 (ntsProcess 0 σ α ν t ω) with h | h
    · rw [abs_of_nonneg h]
      have h1 := Real.add_one_le_exp ((r / 2) * ntsProcess 0 σ α ν t ω)
      have h2 := Real.exp_pos (-(r / 2) * ntsProcess 0 σ α ν t ω)
      linarith
    · rw [abs_of_nonpos h]
      have h1 := Real.add_one_le_exp (-(r / 2) * ntsProcess 0 σ α ν t ω)
      have h2 := Real.exp_pos ((r / 2) * ntsProcess 0 σ α ν t ω)
      linarith
  calc |ntsProcess 0 σ α ν t ω|
    _ = (2 / r) * (|ntsProcess 0 σ α ν t ω| * (r / 2)) := by field_simp [hr.ne']
    _ ≤ (2 / r) * (Real.exp ((r / 2) * ntsProcess 0 σ α ν t ω) +
          Real.exp (-(r / 2) * ntsProcess 0 σ α ν t ω)) :=
        mul_le_mul_of_nonneg_left habs (by positivity)

private lemma integral_ouSNTSIntegral_eq_zero (b σ α ν t : ℝ) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    ∫ ω, ouSNTSIntegral b σ α ν t ω ∂(ntsLaw α ν) = 0 := by
  have hint_z : (0 : ℝ) ∈ interior (integrableExpSet (ouSNTSIntegral b σ α ν t) (ntsLaw α ν)) :=
    zero_mem_interior_integrableExpSet_ouSNTSIntegral hb hα0 hα1 hν ht
  have heven : ∀ᶠ s in 𝓝 (0 : ℝ),
      mgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) (-s) =
        mgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s := by
    have hopen : IsOpen {s : ℝ | σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} :=
      isOpen_lt (by fun_prop) continuous_const
    have h0 : (0 : ℝ) ∈ {s : ℝ | σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} := by
      change σ ^ 2 * 0 ^ 2 / 2 < (1 - α) / ν
      have h1α : 0 < 1 - α := by linarith
      have hpos : (0 : ℝ) < (1 - α) / ν := div_pos h1α hν
      linarith
    filter_upwards [hopen.mem_nhds h0] with s hs
    have hsn : σ ^ 2 * (-s) ^ 2 / 2 < (1 - α) / ν := by simpa only [neg_sq] using hs
    rw [mgf_ouSNTSIntegral hb hα0 hα1 hν ht hsn, mgf_ouSNTSIntegral hb hα0 hα1 hν ht hs]
    simp only [neg_sq]
  have hd0 := hasDerivAt_mgf hint_z
  have hcomp := (hasDerivAt_mgf hint_z).comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
  have huniq := (hd0.congr_of_eventuallyEq heven).unique hcomp
  simp only [zero_mul, Real.exp_zero, mul_one] at huniq
  linarith

private lemma integral_centered_ntsProcess_eq_zero (σ α ν t : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    ∫ ω, ntsProcess 0 σ α ν t ω ∂(ntsLaw α ν) = 0 := by
  have hint_z : (0 : ℝ) ∈ interior (integrableExpSet (ntsProcess 0 σ α ν t) (ntsLaw α ν)) :=
    zero_mem_interior_integrableExpSet_ntsProcess hα0 hα1 hν ht
  have heven : ∀ᶠ s in 𝓝 (0 : ℝ),
      mgf (ntsProcess 0 σ α ν t) (ntsLaw α ν) (-s) =
        mgf (ntsProcess 0 σ α ν t) (ntsLaw α ν) s := by
    have hopen : IsOpen {s : ℝ | (0 : ℝ) * s + σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} :=
      isOpen_lt (by fun_prop) continuous_const
    have h0 : (0 : ℝ) ∈ {s : ℝ | (0 : ℝ) * s + σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} := by
      change (0 : ℝ) * 0 + σ ^ 2 * 0 ^ 2 / 2 < (1 - α) / ν
      have h1α : 0 < 1 - α := by linarith
      have hpos : (0 : ℝ) < (1 - α) / ν := div_pos h1α hν
      linarith
    filter_upwards [hopen.mem_nhds h0] with s hs
    have hsn : (0 : ℝ) * (-s) + σ ^ 2 * (-s) ^ 2 / 2 < (1 - α) / ν := by
      simpa only [zero_mul, neg_sq] using hs
    rw [mgf_ntsProcess hα0 hα1 hν ht hsn, mgf_ntsProcess hα0 hα1 hν ht hs]
    simp only [zero_mul, zero_add, neg_sq]
  have hd0 := hasDerivAt_mgf hint_z
  have hcomp := (hasDerivAt_mgf hint_z).comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
  have huniq := (hd0.congr_of_eventuallyEq heven).unique hcomp
  simp only [zero_mul, Real.exp_zero, mul_one] at huniq
  linarith

/-- **Integrability of `noaSwapPrice`** driven by two independent centered SNTS processes under
`(ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)`. -/
theorem integrable_noaSwapPrice {F₀ γ₁ b σ₁ α₁ ν₁ σ₂ α₂ ν₂ t T₁ T₂ : ℝ} (γ : ℝ → ℝ)
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t) :
    Integrable (noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) (ntsProcess 0 σ₂ α₂ ν₂) t T₁ T₂)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) := by
  have h1_base : Integrable (fun ω₁ ↦ noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω₁)
      (ntsLaw α₁ ν₁) :=
    ((integrable_ouSNTSIntegral b σ₁ α₁ ν₁ t hb hα₁0 hα₁1 hν₁ ht).const_mul
      (noaGamma1 γ₁ b t T₁ T₂)).congr (ae_of_all _ fun ω₁ ↦ by
      dsimp only
      rw [ouSNTSIntegral_def, ← noaFirstFactor_eq_noaGamma1_mul_ouIntegral])
  have h1 : Integrable (fun ω ↦ noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω.1)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) :=
    h1_base.comp_fst (ntsLaw α₂ ν₂)
  have h2 : Integrable (fun ω ↦ noaGamma2 γ T₁ T₂ * ntsProcess 0 σ₂ α₂ ν₂ t ω.2)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) :=
    ((integrable_centered_ntsProcess σ₂ α₂ ν₂ t hα₂0 hα₂1 hν₂ ht).const_mul
      (noaGamma2 γ T₁ T₂)).comp_snd (ntsLaw α₁ ν₁)
  have hfun : noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) (ntsProcess 0 σ₂ α₂ ν₂) t T₁ T₂ =
      fun ω ↦ F₀ + noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω.1 +
        noaGamma2 γ T₁ T₂ * ntsProcess 0 σ₂ α₂ ν₂ t ω.2 := rfl
  rw [hfun]
  exact ((integrable_const F₀).add h1).add h2

/-- **Risk-neutral martingale expectation for the NOA swap model** (`\label{eq:noa}`, lines
994–998): when driven by independent centered SNTS processes, $\mathbb{E}[F(t, T_1, T_2)] = F_0$.
-/
theorem integral_noaSwapPrice_eq_init {F₀ γ₁ b σ₁ α₁ ν₁ σ₂ α₂ ν₂ t T₁ T₂ : ℝ} (γ : ℝ → ℝ)
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t) :
    ∫ ω, noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) (ntsProcess 0 σ₂ α₂ ν₂) t T₁ T₂ ω
        ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) = F₀ := by
  have h1_base : Integrable (fun ω₁ ↦ noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω₁)
      (ntsLaw α₁ ν₁) :=
    ((integrable_ouSNTSIntegral b σ₁ α₁ ν₁ t hb hα₁0 hα₁1 hν₁ ht).const_mul
      (noaGamma1 γ₁ b t T₁ T₂)).congr (ae_of_all _ fun ω₁ ↦ by
        dsimp only
        rw [ouSNTSIntegral_def, ← noaFirstFactor_eq_noaGamma1_mul_ouIntegral])
  have h2_base : Integrable (fun ω₂ ↦ noaGamma2 γ T₁ T₂ * ntsProcess 0 σ₂ α₂ ν₂ t ω₂)
      (ntsLaw α₂ ν₂) :=
    (integrable_centered_ntsProcess σ₂ α₂ ν₂ t hα₂0 hα₂1 hν₂ ht).const_mul _
  have h1 : Integrable (fun ω ↦ noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω.1)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) := h1_base.comp_fst (ntsLaw α₂ ν₂)
  have h2 : Integrable (fun ω ↦ noaGamma2 γ T₁ T₂ * ntsProcess 0 σ₂ α₂ ν₂ t ω.2)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) := h2_base.comp_snd (ntsLaw α₁ ν₁)
  have h01 : Integrable
      (fun ω ↦ F₀ + noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω.1)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) :=
    (integrable_const F₀).add h1
  have h1_zero : (∫ ω, noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω.1
      ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂))) = 0 := by
    rw [integral_prod _ h1]
    simp only [integral_const, probReal_univ, one_smul]
    simp_rw [noaFirstFactor_eq_noaGamma1_mul_ouIntegral, ← ouSNTSIntegral_def]
    rw [integral_const_mul, integral_ouSNTSIntegral_eq_zero b σ₁ α₁ ν₁ t hb hα₁0 hα₁1 hν₁ ht,
      mul_zero]
  have h2_zero : (∫ ω, noaGamma2 γ T₁ T₂ * ntsProcess 0 σ₂ α₂ ν₂ t ω.2
      ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂))) = 0 := by
    rw [integral_prod_symm _ h2]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_centered_ntsProcess_eq_zero σ₂ α₂ ν₂ t hα₂0 hα₂1 hν₂ ht, mul_zero]
  have hfun : noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) (ntsProcess 0 σ₂ α₂ ν₂) t T₁ T₂ =
      fun ω ↦ (F₀ + noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω.1) +
        noaGamma2 γ T₁ T₂ * ntsProcess 0 σ₂ α₂ ν₂ t ω.2 := rfl
  rw [hfun]
  dsimp only
  rw [integral_add h01 h2, integral_add (integrable_const F₀) h1, integral_const,
    probReal_univ, one_smul, h1_zero, h2_zero, add_zero, add_zero]

/-- **Two-time martingale / independent-increment transition for the NOA swap model**
(`\label{eq:noa}`, `Sabino_NCTS.tex`, lines 994–998): for $0 \le s \le t$, the additive increment
$\Delta = (X_1(t, T_1, T_2) - X_1(s, T_1, T_2)) + \Gamma_2(T_1, T_2)(X_2(t) - X_2(s))$ satisfies
$F(t, T_1, T_2) = F(s, T_1, T_2) + \Delta$, is independent of $F(s, T_1, T_2)$, is integrable, and
has expectation $0$ under `(ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)`. -/
theorem noaSwapPrice_martingale_step {F₀ γ₁ b σ₁ α₁ ν₁ σ₂ α₂ ν₂ s t T₁ T₂ : ℝ} (γ : ℝ → ℝ)
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (hs : 0 ≤ s) (hst : s ≤ t) :
    let X₁ := fun u v w ω ↦ noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) u v w ω
    let X₂ := ntsProcess 0 σ₂ α₂ ν₂
    let Δ := fun ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ↦
      (X₁ t T₁ T₂ ω.1 - X₁ s T₁ T₂ ω.1) + noaGamma2 γ T₁ T₂ * (X₂ t ω.2 - X₂ s ω.2)
    (∀ ω, noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) X₂ t T₁ T₂ ω =
      noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T₁ T₂ ω + Δ ω) ∧
    IndepFun (noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T₁ T₂) Δ
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
    Integrable Δ ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
    ∫ ω, Δ ω ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) = 0 := by
  intro X₁ X₂ Δ
  have ht : 0 ≤ t := hs.trans hst
  have hL₁ : IsLevyProcess (ntsLaw α₁ ν₁) (ntsProcess 0 σ₁ α₁ ν₁) :=
    isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁
  have hL₂ : IsLevyProcess (ntsLaw α₂ ν₂) X₂ :=
    isLevyProcess_ntsProcess 0 σ₂ hα₂0 hα₂1 hν₂
  let A₁ := fun ω₁ ↦ X₁ s T₁ T₂ ω₁
  let B₁ := fun ω₁ ↦ X₁ t T₁ T₂ ω₁ - X₁ s T₁ T₂ ω₁
  let A₂ := fun ω₂ ↦ X₂ s ω₂
  let B₂ := fun ω₂ ↦ X₂ t ω₂ - X₂ s ω₂
  have hA₁_meas : Measurable A₁ := by
    have heq : A₁ = fun ω₁ ↦ noaGamma1 γ₁ b s T₁ T₂ *
        ouIntegralProcess b (ntsProcess 0 σ₁ α₁ ν₁) s ω₁ := by
      ext ω₁
      exact noaFirstFactor_eq_noaGamma1_mul_ouIntegral γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) s T₁ T₂ ω₁
    rw [heq]
    exact (measurable_ouIntegralProcess b hL₁ hs).const_mul _
  have hB₁_meas : Measurable B₁ := by
    have heq : B₁ = fun ω₁ ↦ noaGamma1 γ₁ b t T₁ T₂ *
        ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) s t ω₁ := by
      ext ω₁; exact noaFirstFactor_sub_eq (hL₁.isCadlag ω₁) hs hst T₁ T₂
    rw [heq]
    exact (measurable_ouIncrement b hL₁ hs hst).const_mul _
  have hA₂_meas : Measurable A₂ := hL₂.measurable_eval hs
  have hB₂_meas : Measurable B₂ := (hL₂.measurable_eval ht).sub (hL₂.measurable_eval hs)
  have h1_indep : IndepFun A₁ B₁ (ntsLaw α₁ ν₁) :=
    indepFun_noaFirstFactor_increment hL₁ hs hst T₁ T₂
  have h2_indep : IndepFun A₂ B₂ (ntsLaw α₂ ν₂) := by
    have hs_nn : (0 : ℝ≥0) ≤ ⟨s, hs⟩ := bot_le
    have hst_nn : (⟨s, hs⟩ : ℝ≥0) ≤ ⟨t, ht⟩ := hst
    exact hL₂.hasIndepIncrements.indepFun_eval_sub hs_nn hst_nn (ae_of_all _ hL₂.zero_apply)
  have hX₁_int (u : ℝ) (hu : 0 ≤ u) :
      Integrable (fun ω₁ ↦ X₁ u T₁ T₂ ω₁) (ntsLaw α₁ ν₁) :=
    ((integrable_ouSNTSIntegral b σ₁ α₁ ν₁ u hb hα₁0 hα₁1 hν₁ hu).const_mul
      (noaGamma1 γ₁ b u T₁ T₂)).congr (ae_of_all _ fun ω₁ ↦ by
      dsimp only [X₁]
      rw [ouSNTSIntegral_def, ← noaFirstFactor_eq_noaGamma1_mul_ouIntegral])
  have hX₁_zero (u : ℝ) (hu : 0 ≤ u) :
      ∫ ω₁, X₁ u T₁ T₂ ω₁ ∂(ntsLaw α₁ ν₁) = 0 := by
    have heq : (fun ω₁ ↦ X₁ u T₁ T₂ ω₁) =
        fun ω₁ ↦ noaGamma1 γ₁ b u T₁ T₂ * ouSNTSIntegral b σ₁ α₁ ν₁ u ω₁ := by
      ext ω₁; dsimp only [X₁]; rw [noaFirstFactor_eq_noaGamma1_mul_ouIntegral, ← ouSNTSIntegral_def]
    rw [heq, integral_const_mul, integral_ouSNTSIntegral_eq_zero b σ₁ α₁ ν₁ u hb hα₁0 hα₁1 hν₁ hu,
      mul_zero]
  have hB₁_int : Integrable B₁ (ntsLaw α₁ ν₁) := (hX₁_int t ht).sub (hX₁_int s hs)
  have hB₂_int : Integrable (fun ω₂ ↦ noaGamma2 γ T₁ T₂ * B₂ ω₂) (ntsLaw α₂ ν₂) :=
    ((integrable_centered_ntsProcess σ₂ α₂ ν₂ t hα₂0 hα₂1 hν₂ ht).sub
      (integrable_centered_ntsProcess σ₂ α₂ ν₂ s hα₂0 hα₂1 hν₂ hs)).const_mul _
  have h1_prod : Integrable (fun ω ↦ B₁ ω.1) ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) :=
    hB₁_int.comp_fst (ntsLaw α₂ ν₂)
  have h2_prod : Integrable (fun ω ↦ noaGamma2 γ T₁ T₂ * B₂ ω.2)
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) :=
    hB₂_int.comp_snd (ntsLaw α₁ ν₁)
  refine ⟨fun ω ↦ ?_, ?_, h1_prod.add h2_prod, ?_⟩
  · rw [noaSwapPrice_def, noaSwapPrice_def]
    dsimp only [Δ, X₁, X₂]; ring
  · have hpair := indepFun_prod_pair hA₁_meas hB₁_meas hA₂_meas hB₂_meas h1_indep h2_indep
    have hL_eq : noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) X₂ s T₁ T₂ =
        (fun p : ℝ × ℝ ↦ F₀ + p.1 + noaGamma2 γ T₁ T₂ * p.2) ∘
          (fun ω ↦ (A₁ ω.1, A₂ ω.2)) := by
      ext ω; rfl
    have hR_eq : Δ = (fun p : ℝ × ℝ ↦ p.1 + noaGamma2 γ T₁ T₂ * p.2) ∘
        (fun ω ↦ (B₁ ω.1, B₂ ω.2)) := by
      ext ω; rfl
    rw [hL_eq, hR_eq]
    exact hpair.comp (by fun_prop) (by fun_prop)
  · have hΔ_eq : Δ = fun ω ↦ B₁ ω.1 + noaGamma2 γ T₁ T₂ * B₂ ω.2 := rfl
    rw [hΔ_eq]
    dsimp only
    rw [integral_add h1_prod h2_prod]
    have hI₁ : (∫ ω, B₁ ω.1 ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂))) = 0 := by
      rw [integral_prod _ h1_prod]
      simp only [integral_const, probReal_univ, one_smul]
      dsimp only [B₁]
      rw [integral_sub (hX₁_int t ht) (hX₁_int s hs), hX₁_zero t ht, hX₁_zero s hs, sub_zero]
    have hI₂ : (∫ ω, noaGamma2 γ T₁ T₂ * B₂ ω.2 ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂))) = 0 := by
      rw [integral_prod_symm _ h2_prod]
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
      dsimp only [B₂, X₂]
      rw [integral_sub (integrable_centered_ntsProcess σ₂ α₂ ν₂ t hα₂0 hα₂1 hν₂ ht)
          (integrable_centered_ntsProcess σ₂ α₂ ν₂ s hα₂0 hα₂1 hν₂ hs),
        integral_centered_ntsProcess_eq_zero σ₂ α₂ ν₂ t hα₂0 hα₂1 hν₂ ht,
        integral_centered_ntsProcess_eq_zero σ₂ α₂ ν₂ s hα₂0 hα₂1 hν₂ hs, sub_zero, mul_zero]
    rw [hI₁, hI₂, add_zero]

/-- **Closed-form characteristic function of the NOA first factor** (`Sabino_NCTS.tex`, lines
1016–1018):
$\mathbb{E}[\exp(i u X_1(t, T_1, T_2))] = \exp\left(\int_0^t \psi_{L_1}\bigl(u \Gamma_1(t, T_1, T_2)
e^{-b r}\bigr)\,dr\right)$. -/
theorem charFun_noaFirstFactor (γ₁ b σ₁ α₁ ν₁ t T₁ T₂ u : ℝ)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁) (ht : 0 ≤ t) :
    ∫ ω, Complex.exp
        (Complex.I * (u : ℂ) * (noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω : ℂ))
        ∂(ntsLaw α₁ ν₁) =
      Complex.exp (∫ r in (0 : ℝ)..t,
        ntsCharExp 0 σ₁ α₁ ν₁ (u * noaGamma1 γ₁ b t T₁ T₂ * Real.exp (-b * r))) := by
  have heq : (fun ω ↦ Complex.exp
        (Complex.I * (u : ℂ) * (noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω : ℂ))) =
      fun ω ↦ Complex.exp (Complex.I * ((u * noaGamma1 γ₁ b t T₁ T₂ : ℝ) : ℂ) *
        (ouIntegralProcess b (ntsProcess 0 σ₁ α₁ ν₁) t ω : ℂ)) := by
    ext ω
    rw [noaFirstFactor_eq_noaGamma1_mul_ouIntegral]
    congr 1; push_cast; ring
  rw [heq]
  exact charFun_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁)
    (continuous_ntsCharExp 0 σ₁ hα₁1 hν₁)
    (fun s hs v ↦ charFun_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁ hs v) ht (u * noaGamma1 γ₁ b t T₁ T₂)

/-- **Closed-form characteristic function of the NOA first factor in terms of
`ouSNTSIntegralJ`** (Proposition `\ref{prop:chf:ou:sncts}`, `Sabino_NCTS.tex`, line 1017): for
$b > 0$, $0 < \alpha_1 < 1$, $\nu_1 > 0$, and $t \ge 0$,
$\mathbb{E}[\exp(i u X_1(t, T_1, T_2))] = \exp\left(-\frac{c \beta^{\alpha_1}
\Gamma(1 - \alpha_1)}{2 \alpha_1 b}\bigl[J(u\,\Gamma_1(t, T_1, T_2), \sigma_1, \alpha_1, \beta,
\beta / \omega) + \log \omega\bigr]\right)$ with $\omega = e^{-2bt}$. -/
theorem charFun_noaFirstFactor_eq_integralJ (γ₁ b σ₁ α₁ ν₁ t T₁ T₂ u : ℝ)
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁) (ht : 0 ≤ t) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α₁) / ν₁
    let c : ℝ := (1 / Real.Gamma (1 - α₁)) * β ^ (1 - α₁)
    ∫ ω₀, Complex.exp
        (Complex.I * (u : ℂ) * (noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω₀ : ℂ))
        ∂(ntsLaw α₁ ν₁) =
      ((Real.exp (-(c * β ^ α₁ * Real.Gamma (1 - α₁) / (2 * α₁ * b)) *
        (ouSNTSIntegralJ (u * noaGamma1 γ₁ b t T₁ T₂) σ₁ α₁ β (β / ω) + Real.log ω)) : ℝ) : ℂ) := by
  have heq : (fun ω₀ ↦ Complex.exp
        (Complex.I * (u : ℂ) * (noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω₀ : ℂ))) =
      fun ω₀ ↦ Complex.exp (Complex.I * ((u * noaGamma1 γ₁ b t T₁ T₂ : ℝ) : ℂ) *
        (ouSNTSIntegral b σ₁ α₁ ν₁ t ω₀ : ℂ)) := by
    ext ω₀
    rw [noaFirstFactor_eq_noaGamma1_mul_ouIntegral, ← ouSNTSIntegral_def]
    congr 1; push_cast; ring
  rw [heq]
  exact charFun_ouSNTSIntegral_eq_integralJ hb σ₁ hα₁0 hα₁1 hν₁ ht (u * noaGamma1 γ₁ b t T₁ T₂)

/-- **Closed-form characteristic function of the NOA swap price** (`Sabino_NCTS.tex`, lines
1016–1018): under independent driving SNTS processes `ntsProcess 0 σ₁ α₁ ν₁` and
`ntsProcess 0 σ₂ α₂ ν₂`,
$\mathbb{E}[e^{i u F(t, T_1, T_2)}] = \exp\bigl(i u F_0 +
\int_0^t \psi_{L_1}(u \Gamma_1(t, T_1, T_2) e^{-br})\,dr +
t\,\psi_{X_2}(u \Gamma_2(T_1, T_2))\bigr)$. -/
theorem charFun_noaSwapPrice (F₀ γ₁ b σ₁ α₁ ν₁ σ₂ α₂ ν₂ t T₁ T₂ u : ℝ) (γ : ℝ → ℝ)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t) :
    ∫ ω, Complex.exp (Complex.I * (u : ℂ) *
        (noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) (ntsProcess 0 σ₂ α₂ ν₂) t T₁ T₂ ω : ℂ))
        ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) =
      Complex.exp (Complex.I * (u : ℂ) * (F₀ : ℂ) +
        (∫ r in (0 : ℝ)..t,
          ntsCharExp 0 σ₁ α₁ ν₁ (u * noaGamma1 γ₁ b t T₁ T₂ * Real.exp (-b * r))) +
        (t : ℂ) * ntsCharExp 0 σ₂ α₂ ν₂ (u * noaGamma2 γ T₁ T₂)) := by
  let f : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℂ :=
    fun ω₁ ↦ Complex.exp (Complex.I * (u : ℂ) * (F₀ : ℂ)) *
      Complex.exp (Complex.I * (u : ℂ) *
        (noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω₁ : ℂ))
  let g : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℂ :=
    fun ω₂ ↦ Complex.exp (Complex.I * ((u * noaGamma2 γ T₁ T₂ : ℝ) : ℂ) *
      (ntsProcess 0 σ₂ α₂ ν₂ t ω₂ : ℂ))
  have hfun : (fun ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ↦
        Complex.exp (Complex.I * (u : ℂ) *
          (noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) (ntsProcess 0 σ₂ α₂ ν₂)
            t T₁ T₂ ω : ℂ))) =
      fun ω ↦ f ω.1 * g ω.2 := by
    ext ⟨ω₁, ω₂⟩
    rw [noaSwapPrice_def]
    dsimp only [f, g]
    simp only [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfun, integral_prod_mul]
  dsimp only [f, g]
  rw [integral_const_mul,
    charFun_noaFirstFactor γ₁ b σ₁ α₁ ν₁ t T₁ T₂ u hα₁0 hα₁1 hν₁ ht,
    charFun_ntsProcess 0 σ₂ hα₂0 hα₂1 hν₂ ht (u * noaGamma2 γ T₁ T₂),
    ← Complex.exp_add, ← Complex.exp_add]

/-- **Closed-form characteristic function of the NOA swap price in terms of
`ouSNTSIntegralJ`** (Proposition `\ref{prop:chf:ou:sncts}`, `Sabino_NCTS.tex`, lines 1016–1018):
under independent driving SNTS processes `ntsProcess 0 σ₁ α₁ ν₁` and `ntsProcess 0 σ₂ α₂ ν₂`,
$\mathbb{E}[e^{i u F(t, T_1, T_2)}] = \exp\bigl(i u F_0 - \frac{c_1 \beta_1^{\alpha_1}
\Gamma(1 - \alpha_1)}{2 \alpha_1 b}[J(u\Gamma_1(t, T_1, T_2), \sigma_1, \alpha_1, \beta_1,
\beta_1/\omega) + \log \omega] + t\,\psi_{X_2}(u \Gamma_2(T_1, T_2))\bigr)$. -/
theorem charFun_noaSwapPrice_eq_integralJ (F₀ γ₁ b σ₁ α₁ ν₁ σ₂ α₂ ν₂ t T₁ T₂ u : ℝ)
    (γ : ℝ → ℝ) (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β₁ : ℝ := (1 - α₁) / ν₁
    let c₁ : ℝ := (1 / Real.Gamma (1 - α₁)) * β₁ ^ (1 - α₁)
    ∫ ω₀, Complex.exp (Complex.I * (u : ℂ) *
        (noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) (ntsProcess 0 σ₂ α₂ ν₂) t T₁ T₂ ω₀ : ℂ))
        ∂((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) =
      Complex.exp (Complex.I * (u : ℂ) * (F₀ : ℂ) +
        ((-(c₁ * β₁ ^ α₁ * Real.Gamma (1 - α₁) / (2 * α₁ * b)) *
          (ouSNTSIntegralJ (u * noaGamma1 γ₁ b t T₁ T₂) σ₁ α₁ β₁ (β₁ / ω) + Real.log ω) : ℝ) : ℂ) +
        (t : ℂ) * ntsCharExp 0 σ₂ α₂ ν₂ (u * noaGamma2 γ T₁ T₂)) := by
  intro ω β₁ c₁
  let f : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℂ :=
    fun ω₁ ↦ Complex.exp (Complex.I * (u : ℂ) * (F₀ : ℂ)) *
      Complex.exp (Complex.I * (u : ℂ) *
        (noaFirstFactor γ₁ b (ntsProcess 0 σ₁ α₁ ν₁) t T₁ T₂ ω₁ : ℂ))
  let g : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℂ :=
    fun ω₂ ↦ Complex.exp (Complex.I * ((u * noaGamma2 γ T₁ T₂ : ℝ) : ℂ) *
      (ntsProcess 0 σ₂ α₂ ν₂ t ω₂ : ℂ))
  have hfun : (fun ω₀ : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ↦
        Complex.exp (Complex.I * (u : ℂ) *
          (noaSwapPrice F₀ γ₁ b γ (ntsProcess 0 σ₁ α₁ ν₁) (ntsProcess 0 σ₂ α₂ ν₂)
            t T₁ T₂ ω₀ : ℂ))) =
      fun ω₀ ↦ f ω₀.1 * g ω₀.2 := by
    ext ⟨ω₁, ω₂⟩
    rw [noaSwapPrice_def]
    dsimp only [f, g]
    simp only [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfun, integral_prod_mul]
  dsimp only [f, g]
  rw [integral_const_mul,
    charFun_noaFirstFactor_eq_integralJ γ₁ b σ₁ α₁ ν₁ t T₁ T₂ u hb hα₁0 hα₁1 hν₁ ht,
    charFun_ntsProcess 0 σ₂ hα₂0 hα₂1 hν₂ ht (u * noaGamma2 γ T₁ T₂),
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]

end SwapAndNOAModels

end ForwardAndNOAModels

end Papers.arxiv_2105_03071
