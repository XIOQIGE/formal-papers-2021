module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Daniel
   Benevides da Costa, and Le-Nam Tran, "On the Secrecy Rate of Downlink NOMA in Underlay
   Spectrum Sharing with Imperfect CSI", arXiv:2105.07398 (v1),
   https://arxiv.org/abs/2105.07398. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07398.ClosedFormRates

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Asymptotic ESSR Theorem 3, Slope-Zero and PR-Independence Results, and Witnesses

Formalization of Theorem 3 (Eqs. (16)–(18)), the asymptotic $I_{\mathrm{p}} \to \infty$ zero-slope
(in both secant/difference-quotient and instantaneous-derivative senses) and primary-receiver
independence corollaries, OMA baseline nonnegativity, the Section V and perfect-CSI
($\sigma_\epsilon^2 = 0$) end-to-end closed-form witnesses, and the resonant-locus
($B_{\boldsymbol{\eta}}^{-1} = I_{\mathrm{p}} a_{\mathrm{s}} \Xi_1$) witness and discrepancy
counterexample for Eq. (8) from Sections II–V of Kumar, Flanagan, da Costa, and Tran
(`arXiv:2105.07398v1`).

## Main declarations

- **Asymptotic ($I_{\mathrm{p}} \to \infty$) NOMA ESSR (Eq. (16))**:
  `asympStrongUserESR_eq_closed`, `asympWeakUserESR_eq_closed`,
  `asympNomaSumSecrecyRate_eq_closed`, `tendsto_strongUserESRClosed_atTop`,
  `tendsto_weakUserESRClosed_atTop`, `tendsto_nomaSumSecrecyRateClosed_atTop`,
  `tendsto_nomaSumSecrecyRate_atTop_closed`.
- **Zero asymptotic slope and primary-receiver independence (Section IV)**:
  `tendsto_nomaSumSecrecyRateClosed_slope_zero`, `tendsto_nomaSumSecrecyRate_slope_zero`,
  `tendsto_deriv_nomaSumSecrecyRateClosed_atTop`, `tendsto_deriv_nomaSumSecrecyRate_atTop`,
  `asympNomaSumSecrecyRateClosed_indep_PR`, `asympNomaSumSecrecyRate_indep_PR`.
- **OMA baseline nonnegativity (Eq. (15))**:
  `omaStrongUserESR_nonneg`, `omaWeakUserESR_nonneg`, `omaSumSecrecyRate_nonneg`.
- **Concrete parameter witnesses**: `sectionIV_closed_form_witness`,
  `perfectCSI_closed_form_witness`, `resonant_locus_closed_form_witness`,
  `resonant_locus_formula_discrepancy_counterexample`.

## Source correspondence

- `Invited.tex` (`arXiv:2105.07398v1`, Sections II–V, Eqs. (8), (15), and (16)–(18)).

## Implementation notes

- On the codimension-one resonant locus $B_{\boldsymbol{\eta}}^{-1} = I_{\mathrm{p}}\Omega$,
  the prefactor $-B_{\boldsymbol{\eta}}^{-1} / (B_{\boldsymbol{\eta}}^{-1} - I_{\mathrm{p}}\Omega)$
  in Eq. (8) divides by zero; `resonant_locus_formula_discrepancy_counterexample`
  and `resonant_locus_closed_form_witness` construct an admissible parameter configuration on this
  locus showing that `expLogIntegralJ2Formula` strictly disagrees with the outer integral while
  `strongUserESR_eq_closed` remains exact via `expLogIntegralJ2Resonant`.
-/

@[expose] public section

namespace Papers.arxiv_2105_07398

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Theorem 3: Asymptotic NOMA ESSR, Zero Slope, and Primary-Receiver Independence -/

section AsymptoticTheorems

private lemma inv_add_inv_mul_eq {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    ((a * x)⁻¹ + (a * y)⁻¹)⁻¹ = a * (x⁻¹ + y⁻¹)⁻¹ := by
  have hxy : x⁻¹ + y⁻¹ ≠ 0 := (add_pos (inv_pos.mpr hx) (inv_pos.mpr hy)).ne'
  have haxy : (a * x)⁻¹ + (a * y)⁻¹ ≠ 0 :=
    (add_pos (inv_pos.mpr (mul_pos ha hx)) (inv_pos.mpr (mul_pos ha hy))).ne'
  field_simp [ha.ne', hx.ne', hy.ne', hxy, haxy]

private lemma integral_Ioi_ite_exp_neg_div {s a b : ℝ} (hb : 0 < b)
    (ha : a * b * Real.exp (-s / b) = 1) :
    ∫ t in Ioi s, (if s < t then a * Real.exp (-t / b) else 0) = 1 := by
  have hr : 0 < b⁻¹ := inv_pos.mpr hb
  have hcongr : (∫ t in Ioi s, (if s < t then a * Real.exp (-t / b) else 0)) =
      a * ∫ t in Ioi s, Real.exp (-b⁻¹ * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ite_eq_left (mem_Ioi.mp ht)]
    ring_nf
  have hderiv : ∀ t ∈ Ioi s,
      HasDerivAt (fun x : ℝ ↦ -b * Real.exp (-b⁻¹ * x)) (Real.exp (-b⁻¹ * t)) t := by
    intro t _
    have hd : HasDerivAt (fun x : ℝ ↦ -b⁻¹ * x) (-b⁻¹ * 1) t :=
      (hasDerivAt_id t).const_mul (-b⁻¹)
    have hmul : -b * (Real.exp (-b⁻¹ * t) * (-b⁻¹ * 1)) = Real.exp (-b⁻¹ * t) := by
      field_simp [hb.ne']
    rw [← hmul]
    exact ((Real.hasDerivAt_exp (-b⁻¹ * t)).comp t hd).const_mul (-b)
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure b⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hint_raw : IntegrableOn (fun x : ℝ ↦ (b⁻¹ * Real.exp (-(b⁻¹ * x))) • (1 : ℝ)) (Ioi 0) :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  have hint0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-b⁻¹ * x)) (Ioi 0) :=
    (hint_raw.const_mul b).congr
      (Filter.EventuallyEq.of_eq (funext fun x ↦ by
        simp only [smul_eq_mul, mul_one]
        have : -b⁻¹ * x = -(b⁻¹ * x) := by ring
        rw [this, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]))
  have hint_on : IntegrableOn (fun x : ℝ ↦ Real.exp (-b⁻¹ * x)) (Ioi s) := by
    rcases le_or_gt 0 s with hs | hs
    · exact hint0.mono_set (Ioi_subset_Ioi hs)
    · rw [← Ioc_union_Ioi_eq_Ioi hs.le]
      have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-b⁻¹ * x)) (Ioc s 0) :=
        ((Real.continuous_exp.comp
          (continuous_id'.const_mul (-b⁻¹))).continuousOn.integrableOn_Icc
          (a := s) (b := 0)).mono_set Ioc_subset_Icc_self
      exact integrableOn_union.mpr ⟨h2, hint0⟩
  have htend : Tendsto (fun x : ℝ ↦ -b * Real.exp (-b⁻¹ * x)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id)).const_mul (-b)
    rw [mul_zero] at h1
    exact h1.congr fun x ↦ by dsimp; ring_nf
  have hint : ∫ t in Ioi s, Real.exp (-b⁻¹ * t) = b * Real.exp (-b⁻¹ * s) := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hderiv hint_on htend
  rw [hcongr, hint, ← mul_assoc]
  have heq : Real.exp (-b⁻¹ * s) = Real.exp (-s / b) := by congr 1; ring
  rw [heq, ha]

private lemma integral_hatWeakGainPDF_Ioi_base {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    ∫ t in Ioi sigmaSq, hatWeakGainPDF sigmaSq aS OmegaN OmegaF t = 1 := by
  have hcomb := combinedUserVariance_pos hN hF
  have hxi1 : xiStrong OmegaN OmegaF 1 = combinedUserVariance OmegaN OmegaF := rfl
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    hatWeakGainPDF_apply sigmaSq aS OmegaN OmegaF t).trans
    (integral_Ioi_ite_exp_neg_div (mul_pos haS hcomb) ?_)
  rw [hatACoeff_apply, hxi1]
  simp only [Fin.val_one, pow_one]
  have hexp : Real.exp (sigmaSq / (aS * combinedUserVariance OmegaN OmegaF)) *
      Real.exp (-sigmaSq / (aS * combinedUserVariance OmegaN OmegaF)) = 1 := by
    rw [← Real.exp_add, show sigmaSq / (aS * combinedUserVariance OmegaN OmegaF) +
      -sigmaSq / (aS * combinedUserVariance OmegaN OmegaF) = 0 by ring, Real.exp_zero]
  calc
    -(-1 / (aS * combinedUserVariance OmegaN OmegaF) *
        Real.exp (sigmaSq / (aS * combinedUserVariance OmegaN OmegaF))) *
        (aS * combinedUserVariance OmegaN OmegaF) *
        Real.exp (-sigmaSq / (aS * combinedUserVariance OmegaN OmegaF)) =
      (Real.exp (sigmaSq / (aS * combinedUserVariance OmegaN OmegaF)) *
        Real.exp (-sigmaSq / (aS * combinedUserVariance OmegaN OmegaF))) *
      (((aS * combinedUserVariance OmegaN OmegaF)⁻¹) *
        (aS * combinedUserVariance OmegaN OmegaF)) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ (mul_pos haS hcomb).ne', mul_one]

private lemma integral_checkWeakGainPDF_Ioi_base {sigmaSq OmegaN OmegaF : ℝ}
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    ∫ t in Ioi sigmaSq, checkWeakGainPDF sigmaSq OmegaN OmegaF t = 1 := by
  have hcomb := combinedUserVariance_pos hN hF
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    checkWeakGainPDF_apply sigmaSq OmegaN OmegaF t).trans
    (integral_Ioi_ite_exp_neg_div hcomb ?_)
  rw [checkACoeff2_apply]
  have hexp : Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF) *
      Real.exp (-sigmaSq / combinedUserVariance OmegaN OmegaF) = 1 := by
    rw [← Real.exp_add, show sigmaSq / combinedUserVariance OmegaN OmegaF +
      -sigmaSq / combinedUserVariance OmegaN OmegaF = 0 by ring, Real.exp_zero]
  calc
    (combinedUserVariance OmegaN OmegaF)⁻¹ *
        Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF) *
        combinedUserVariance OmegaN OmegaF *
        Real.exp (-sigmaSq / combinedUserVariance OmegaN OmegaF) =
      (Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF) *
        Real.exp (-sigmaSq / combinedUserVariance OmegaN OmegaF)) *
      ((combinedUserVariance OmegaN OmegaF)⁻¹ * combinedUserVariance OmegaN OmegaF) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ hcomb.ne', mul_one]

private lemma integral_hatEaveGainPDF_Ioi_base {sigmaSq aS OmegaE : ℝ}
    (haS : 0 < aS) (hE : 0 < OmegaE) :
    ∫ t in Ioi sigmaSq, hatEaveGainPDF sigmaSq aS OmegaE t = 1 := by
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    hatEaveGainPDF_apply sigmaSq aS OmegaE t).trans
    (integral_Ioi_ite_exp_neg_div (mul_pos haS hE) ?_)
  rw [hatCEave_apply]
  have hexp : Real.exp (sigmaSq / (aS * OmegaE)) * Real.exp (-sigmaSq / (aS * OmegaE)) = 1 := by
    rw [← Real.exp_add, show sigmaSq / (aS * OmegaE) + -sigmaSq / (aS * OmegaE) = 0 by ring,
      Real.exp_zero]
  calc
    (aS * OmegaE)⁻¹ * Real.exp (sigmaSq / (aS * OmegaE)) * (aS * OmegaE) *
        Real.exp (-sigmaSq / (aS * OmegaE)) =
      (Real.exp (sigmaSq / (aS * OmegaE)) * Real.exp (-sigmaSq / (aS * OmegaE))) *
      ((aS * OmegaE)⁻¹ * (aS * OmegaE)) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ (mul_pos haS hE).ne', mul_one]

private lemma integral_checkEaveGainPDF_Ioi_base {sigmaSq OmegaE : ℝ} (hE : 0 < OmegaE) :
    ∫ t in Ioi sigmaSq, checkEaveGainPDF sigmaSq OmegaE t = 1 := by
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    checkEaveGainPDF_apply sigmaSq OmegaE t).trans
    (integral_Ioi_ite_exp_neg_div hE ?_)
  rw [checkCEave_apply]
  have hexp : Real.exp (sigmaSq / OmegaE) * Real.exp (-sigmaSq / OmegaE) = 1 := by
    rw [← Real.exp_add, show sigmaSq / OmegaE + -sigmaSq / OmegaE = 0 by ring, Real.exp_zero]
  calc
    OmegaE⁻¹ * Real.exp (sigmaSq / OmegaE) * OmegaE * Real.exp (-sigmaSq / OmegaE) =
      (Real.exp (sigmaSq / OmegaE) * Real.exp (-sigmaSq / OmegaE)) * (OmegaE⁻¹ * OmegaE) := by ring
    _ = 1 := by rw [hexp, inv_mul_cancel₀ hE.ne', mul_one]

/-- Closed-form asymptotic ($I_{\mathrm{p}} \to \infty$) strong-user ESR identity
$\bar{R}_{\mathrm{s,asymp}} = \mathcal{I}_{\mathrm{s}}$ (Eq. (17)). -/
theorem asympStrongUserESR_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {Pmax sigmaSq aS : ℝ} (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    asympStrongUserESR P Pmax sigmaSq aS hTilde =
      asympStrongIntegral Pmax sigmaSq aS (v .near) (v .far) (v .eave) := by
  have hN := hv .near; have hF := hv .far; have hE := hv .eave
  have hind3 := indepFun_hatStrong_hatEave_primaryMax hM sigmaSq aS hind hlaw
  rw [asympStrongUserESR_eq_log_ite hPmax.le hsigma haS.le hTilde,
    integral_log_sub_mul_const_eq
      (fun ℓ ↦ mul_pos haS (xiStrong_pos hN hF ℓ)) (mul_pos haS hE) hPmax hsigma
      (hatStrongGainPDF_apply sigmaSq aS (v .near) (v .far))
      (hatStrongGainPDF_nonneg haS hN hF)
      (integral_hatStrongGainPDF_Ioi_base haS hN hF)
      (fun x hx ↦ by
        rw [integral_hatStrongGainPDF_Ioi haS hN hF hx, hatStrongGainCCDF_apply, ite_eq_left hx])
      (hatEaveGainPDF_apply sigmaSq aS (v .eave))
      (hatEaveGainPDF_nonneg haS hE)
      (integral_hatEaveGainPDF_Ioi_base haS hE)
      (fun x hx ↦ by
        rw [integral_hatEaveGainPDF_Ioc haS hE hx, hatEaveGainIntervalCDF_apply, ite_eq_left hx])
      hind3.2
      (hasLaw_hatStrongGain sigmaSq haS hv hind hlaw)
      (hasLaw_hatEaveGain sigmaSq haS hv hlaw)]
  have hcomb : ∀ ℓ : Fin 3,
      ((aS * xiStrong (v .near) (v .far) ℓ)⁻¹ + (aS * v .eave)⁻¹)⁻¹ =
        aS * xiStrongEave (v .near) (v .far) (v .eave) ℓ :=
    fun ℓ ↦ inv_add_inv_mul_eq haS (xiStrong_pos hN hF ℓ) hE
  have hmul_sum3 : ∀ (c : ℝ) (f : Fin 3 → ℝ), (∑ ℓ, c * f ℓ) = c * ∑ ℓ, f ℓ :=
    fun c f ↦ (Finset.mul_sum _ _ _).symm
  rw [innerSecrecyConstIntegral_apply, asympStrongIntegral_apply]
  simp_rw [hcomb]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc, mul_left_comm _ aS, hmul_sum3]
  simp only [mul_left_comm _ (hatCEave sigmaSq aS (v .eave)), hmul_sum3]

/-- Closed-form asymptotic ($I_{\mathrm{p}} \to \infty$) weak-user ESR identity
$\bar{R}_{\mathrm{w,asymp}} = \mathcal{I}_{\mathrm{w}}$ (Eq. (18)). -/
theorem asympWeakUserESR_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq)
    (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    asympWeakUserESR P Pmax sigmaSq aS aW hTilde =
      asympWeakIntegral Pmax sigmaSq aS (v .near) (v .far) (v .eave) := by
  have hN := hv .near; have hF := hv .far; have hE := hv .eave
  have hcomb_pos := combinedUserVariance_pos hN hF
  have hind_check := indepFun_checkWeak_checkEave_primaryMax hM sigmaSq hind hlaw
  have hind_hat := indepFun_hatWeak_hatEave_primaryMax hM sigmaSq aS hind hlaw
  have hxi1 : xiStrong (v .near) (v .far) 1 = combinedUserVariance (v .near) (v .far) := rfl
  have hcheck_eval := integral_log_sub_mul_const_eq (ι := Unit)
    (fun _ ↦ hcomb_pos) hE hPmax hsigma
    (A := fun _ ↦ checkACoeff2 sigmaSq (v .near) (v .far))
    (calA := fun _ ↦ checkCalACoeff2 sigmaSq (v .near) (v .far))
    (OmegaU := fun _ ↦ combinedUserVariance (v .near) (v .far))
    (C := checkCEave sigmaSq (v .eave))
    (calC := checkCalCEave sigmaSq (v .eave))
    (OmegaV := v .eave)
    (fun x ↦ by rw [checkWeakGainPDF_apply, Fintype.sum_unique])
    (checkWeakGainPDF_nonneg hN hF)
    (integral_checkWeakGainPDF_Ioi_base hN hF)
    (fun x hx ↦ by
      rw [integral_checkWeakGainPDF_Ioi hN hF hx, checkWeakGainCCDF_apply, ite_eq_left hx,
        Fintype.sum_unique])
    (checkEaveGainPDF_apply sigmaSq (v .eave))
    (checkEaveGainPDF_nonneg hE)
    (integral_checkEaveGainPDF_Ioi_base hE)
    (fun x hx ↦ by
      rw [integral_checkEaveGainPDF_Ioc hE hx, checkEaveGainIntervalCDF_apply, ite_eq_left hx])
    hind_check.2
    (hasLaw_checkWeakGain sigmaSq hv hind hlaw)
    (hasLaw_checkEaveGain sigmaSq hv hlaw)
  have hhat_eval := integral_log_sub_mul_const_eq (ι := Unit)
    (fun _ ↦ mul_pos haS hcomb_pos) (mul_pos haS hE) hPmax hsigma
    (A := fun _ ↦ -hatACoeff sigmaSq aS (v .near) (v .far) 1)
    (calA := fun _ ↦ -hatCalACoeff sigmaSq aS (v .near) (v .far) 1)
    (OmegaU := fun _ ↦ aS * combinedUserVariance (v .near) (v .far))
    (C := hatCEave sigmaSq aS (v .eave))
    (calC := hatCalCEave sigmaSq aS (v .eave))
    (OmegaV := aS * v .eave)
    (fun x ↦ by rw [hatWeakGainPDF_apply, hxi1, Fintype.sum_unique])
    (hatWeakGainPDF_nonneg haS hN hF)
    (integral_hatWeakGainPDF_Ioi_base haS hN hF)
    (fun x hx ↦ by
      rw [integral_hatWeakGainPDF_Ioi haS hN hF hx, hatWeakGainCCDF_apply, ite_eq_left hx, hxi1,
        Fintype.sum_unique])
    (hatEaveGainPDF_apply sigmaSq aS (v .eave))
    (hatEaveGainPDF_nonneg haS hE)
    (integral_hatEaveGainPDF_Ioi_base haS hE)
    (fun x hx ↦ by
      rw [integral_hatEaveGainPDF_Ioc haS hE hx, hatEaveGainIntervalCDF_apply, ite_eq_left hx])
    hind_hat.2
    (hasLaw_hatWeakGain sigmaSq haS hv hind hlaw)
    (hasLaw_hatEaveGain sigmaSq haS hv hlaw)
  rw [asympWeakUserESR_eq_log_sub hPmax hsigma haS haW ha_sum hv hlaw,
    mul_sub, hcheck_eval, hhat_eval, innerSecrecyConstIntegral_apply,
    innerSecrecyConstIntegral_apply, asympWeakIntegral_apply]
  simp only [Fintype.sum_unique]
  have hxi2e : ((combinedUserVariance (v .near) (v .far))⁻¹ + (v .eave)⁻¹)⁻¹ =
      xiStrongEave (v .near) (v .far) (v .eave) 1 := rfl
  have haxi2e : ((aS * combinedUserVariance (v .near) (v .far))⁻¹ + (aS * v .eave)⁻¹)⁻¹ =
      aS * xiStrongEave (v .near) (v .far) (v .eave) 1 :=
    inv_add_inv_mul_eq haS hcomb_pos hE
  rw [hxi1, hxi2e, haxi2e]
  ring

/-- **Theorem 3** (Eqs. (16)–(18)): closed-form asymptotic ($I_{\mathrm{p}} \to \infty$) NOMA
ergodic sum secrecy rate $\bar{R}_{\mathrm{sum,asymp}} = \mathcal{I}_{\mathrm{s}} +
\mathcal{I}_{\mathrm{w}}$. -/
theorem asympNomaSumSecrecyRate_eq_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq)
    (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    asympNomaSumSecrecyRate P Pmax sigmaSq aS aW hTilde =
      asympNomaSumSecrecyRateClosed Pmax sigmaSq aS (v .near) (v .far) (v .eave) := by
  rw [asympNomaSumSecrecyRate_def, asympNomaSumSecrecyRateClosed_def,
    asympStrongUserESR_eq_closed hM hPmax hsigma haS hv hind hlaw,
    asympWeakUserESR_eq_closed hM hPmax hsigma haS haW ha_sum hv hind hlaw]

/-- Analytical asymptotic limit $\lim_{I_{\mathrm{p}} \to \infty}
\bar{R}_{\mathrm{s,closed}}(I_{\mathrm{p}}) = \mathcal{I}_{\mathrm{s}}$ directly from the
closed-form expressions (`tendsto_expLogIntegralJ2_atTop` and `sum_kappaSign_eq_neg_one`). -/
theorem tendsto_strongUserESRClosed_atTop {M : ℕ} (hM : 1 ≤ M) {OmegaPR : Fin M → ℝ}
    (hPR : ∀ m, 0 < OmegaPR m) {Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ}
    (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS)
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) (hE : 0 < OmegaE) :
    Tendsto (fun Ip : ℝ ↦ strongUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop (𝓝 (asympStrongIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE)) := by
  have hsum_kappa : Tendsto (fun Ip : ℝ ↦ ∑ η : PrimaryBinaryVec M, kappaSign η *
      (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) atTop (𝓝 (-1)) := by
    have hterm : ∀ η : PrimaryBinaryVec M,
        Tendsto
          (fun Ip : ℝ ↦ kappaSign η * (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax))))
          atTop (𝓝 (kappaSign η)) := fun η ↦ by
      have hB : 0 < primaryRateSum OmegaPR η / Pmax :=
        div_pos (primaryRateSum_pos hPR η) hPmax
      have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hB).mpr tendsto_id)
      have hsub : Tendsto (fun Ip : ℝ ↦ 1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.congr fun Ip ↦ by
          dsimp; ring_nf)
      simpa using hsub.const_mul (kappaSign η)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (PrimaryBinaryVec M)) fun η _ ↦ hterm η
    rwa [sum_kappaSign_eq_neg_one hM] at hsum
  have hI1 : Tendsto (fun Ip : ℝ ↦ strongIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop
      (𝓝 (Real.logb 2 (Real.exp 1) * aS *
        ∑ ℓ : Fin 3, hatACoeff sigmaSq aS OmegaN OmegaF ℓ *
          (xiStrong OmegaN OmegaF ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
            hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
              expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)))) := by
    have h := hsum_kappa.const_mul (-Real.logb 2 (Real.exp 1) * aS *
      ∑ ℓ : Fin 3, hatACoeff sigmaSq aS OmegaN OmegaF ℓ *
        (xiStrong OmegaN OmegaF ℓ *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
          hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)))
    rw [mul_neg_one, neg_mul, neg_mul, neg_neg] at h
    exact h.congr fun Ip ↦ by rw [strongIntegral1_apply]; ring
  have hI2 : Tendsto (fun Ip : ℝ ↦ strongIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop (𝓝 0) := by
    have hterm : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
        Tendsto (fun Ip : ℝ ↦ hatACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
          (xiStrong OmegaN OmegaF ℓ *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrong OmegaN OmegaF ℓ) -
            hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
              expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
                (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))) atTop (𝓝 0) := fun ℓ η ↦ by
      have hj1 := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        (mul_pos haS (xiStrong_pos hN hF ℓ))).const_mul (xiStrong OmegaN OmegaF ℓ)
      have hj2 := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        (mul_pos haS (xiStrongEave_pos hN hF hE ℓ))).const_mul
        (hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ)
      rw [mul_zero] at hj1 hj2
      simpa using (hj1.sub hj2).const_mul (hatACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun ℓ _ ↦
      tendsto_finsetSum (Finset.univ : Finset (PrimaryBinaryVec M)) fun η _ ↦ hterm ℓ η
    simp only [Finset.sum_const_zero] at hsum
    simpa [strongIntegral2_apply] using hsum.const_mul (-Real.logb 2 (Real.exp 1) * aS)
  have hI3 : Tendsto (fun Ip : ℝ ↦ strongIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop
      (𝓝 (Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
        ∑ ℓ : Fin 3, hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
          xiStrongEave OmegaN OmegaF OmegaE ℓ *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))) := by
    have h := hsum_kappa.const_mul (-Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
      ∑ ℓ : Fin 3, hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
        xiStrongEave OmegaN OmegaF OmegaE ℓ *
        expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))
    rw [mul_neg_one, neg_mul, neg_mul, neg_mul, neg_neg] at h
    exact h.congr fun Ip ↦ by rw [strongIntegral3_apply]; ring
  have hI4 : Tendsto (fun Ip : ℝ ↦ strongIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop (𝓝 0) := by
    have hterm : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
        Tendsto (fun Ip : ℝ ↦ hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
          xiStrongEave OmegaN OmegaF OmegaE ℓ *
          expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
            (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) atTop (𝓝 0) := fun ℓ η ↦ by
      have hj := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        (mul_pos haS (xiStrongEave_pos hN hF hE ℓ))).const_mul
        (hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * kappaSign η *
          xiStrongEave OmegaN OmegaF OmegaE ℓ)
      rwa [mul_zero] at hj
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun ℓ _ ↦
      tendsto_finsetSum (Finset.univ : Finset (PrimaryBinaryVec M)) fun η _ ↦ hterm ℓ η
    simp only [Finset.sum_const_zero] at hsum
    simpa [strongIntegral4_apply] using
      hsum.const_mul (-Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE)
  have htot := ((hI1.add hI2).sub hI3).sub hI4
  have hlim_eq :
      (Real.logb 2 (Real.exp 1) * aS *
        ∑ ℓ : Fin 3, hatACoeff sigmaSq aS OmegaN OmegaF ℓ *
          (xiStrong OmegaN OmegaF ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF ℓ) -
            hatCalCEave sigmaSq aS OmegaE * xiStrongEave OmegaN OmegaF OmegaE ℓ *
              expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ))) +
        0 -
        (Real.logb 2 (Real.exp 1) * aS * hatCEave sigmaSq aS OmegaE *
          ∑ ℓ : Fin 3, hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
            xiStrongEave OmegaN OmegaF OmegaE ℓ *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) -
        0 =
      asympStrongIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE := by
    have hmul_sum3 : ∀ (c : ℝ) (f : Fin 3 → ℝ), (∑ ℓ, c * f ℓ) = c * ∑ ℓ, f ℓ :=
      fun c f ↦ (Finset.mul_sum _ _ _).symm
    rw [asympStrongIntegral_apply]
    simp only [mul_sub, Finset.sum_sub_distrib,
      mul_assoc, mul_left_comm _ (hatCEave sigmaSq aS OmegaE), hmul_sum3]
    ring
  rwa [hlim_eq] at htot

/-- Analytical asymptotic limit $\lim_{I_{\mathrm{p}} \to \infty}
\bar{R}_{\mathrm{w,closed}}(I_{\mathrm{p}}) = \mathcal{I}_{\mathrm{w}}$. -/
theorem tendsto_weakUserESRClosed_atTop {M : ℕ} (hM : 1 ≤ M) {OmegaPR : Fin M → ℝ}
    (hPR : ∀ m, 0 < OmegaPR m) {Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ}
    (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS)
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) (hE : 0 < OmegaE) :
    Tendsto (fun Ip : ℝ ↦ weakUserESRClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop (𝓝 (asympWeakIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE)) := by
  have hsum_kappa : Tendsto (fun Ip : ℝ ↦ ∑ η : PrimaryBinaryVec M, kappaSign η *
      (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) atTop (𝓝 (-1)) := by
    have hterm : ∀ η : PrimaryBinaryVec M,
        Tendsto
          (fun Ip : ℝ ↦ kappaSign η * (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax))))
          atTop (𝓝 (kappaSign η)) := fun η ↦ by
      have hB : 0 < primaryRateSum OmegaPR η / Pmax :=
        div_pos (primaryRateSum_pos hPR η) hPmax
      have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hB).mpr tendsto_id)
      have hsub : Tendsto (fun Ip : ℝ ↦ 1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.congr fun Ip ↦ by
          dsimp; ring_nf)
      simpa using hsub.const_mul (kappaSign η)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (PrimaryBinaryVec M)) fun η _ ↦ hterm η
    rwa [sum_kappaSign_eq_neg_one hM] at hsum
  have hxi2_pos : 0 < xiStrong OmegaN OmegaF 1 := xiStrong_pos hN hF 1
  have hxi2e_pos : 0 < xiStrongEave OmegaN OmegaF OmegaE 1 := xiStrongEave_pos hN hF hE 1
  have hI1 : Tendsto (fun Ip : ℝ ↦ weakIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop
      (𝓝 (Real.logb 2 (Real.exp 1) *
        (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
         checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)))) := by
    have h := hsum_kappa.const_mul (-Real.logb 2 (Real.exp 1) *
      (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
        expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
       checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE 1 *
        expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
       hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
        expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
       hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
        xiStrongEave OmegaN OmegaF OmegaE 1 *
        expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)))
    rw [mul_neg_one, neg_mul, neg_neg] at h
    exact h.congr fun Ip ↦ by rw [weakIntegral1_apply]; ring
  have hI2 : Tendsto (fun Ip : ℝ ↦ weakIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop (𝓝 0) := by
    have hterm : ∀ η : PrimaryBinaryVec M,
        Tendsto (fun Ip : ℝ ↦ kappaSign η *
          (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrong OmegaN OmegaF 1) -
           checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave OmegaN OmegaF OmegaE 1) +
           hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrong OmegaN OmegaF 1) -
           hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE 1))) atTop (𝓝 0) := fun η ↦ by
      have hj1 := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        hxi2_pos).const_mul (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1)
      have hj2 := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        hxi2e_pos).const_mul (checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE 1)
      have hj3 := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        (mul_pos haS hxi2_pos)).const_mul
        (hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1)
      have hj4 := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        (mul_pos haS hxi2e_pos)).const_mul
        (hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1)
      rw [mul_zero] at hj1 hj2 hj3 hj4
      simpa using (((hj1.sub hj2).add hj3).sub hj4).const_mul (kappaSign η)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (PrimaryBinaryVec M)) fun η _ ↦ hterm η
    rw [Finset.sum_const_zero] at hsum
    simpa [weakIntegral2_apply] using hsum.const_mul (-Real.logb 2 (Real.exp 1))
  have hI3 : Tendsto (fun Ip : ℝ ↦ weakIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop
      (𝓝 (Real.logb 2 (Real.exp 1) *
        (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)))) := by
    have h := hsum_kappa.const_mul (-Real.logb 2 (Real.exp 1) *
      (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE 1 *
        expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
       hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
        xiStrongEave OmegaN OmegaF OmegaE 1 *
        expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1)))
    rw [mul_neg_one, neg_mul, neg_neg] at h
    exact h.congr fun Ip ↦ by rw [weakIntegral3_apply]; ring
  have hI4 : Tendsto (fun Ip : ℝ ↦ weakIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop (𝓝 0) := by
    have hterm : ∀ η : PrimaryBinaryVec M,
        Tendsto (fun Ip : ℝ ↦ kappaSign η *
          (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (xiStrongEave OmegaN OmegaF OmegaE 1) +
           aS * hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
              (aS * xiStrongEave OmegaN OmegaF OmegaE 1))) atTop (𝓝 0) := fun η ↦ by
      have hj1 := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        hxi2e_pos).const_mul (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
        xiStrongEave OmegaN OmegaF OmegaE 1)
      have hj2 := (tendsto_expLogIntegralJ2_atTop (primaryRateSum_pos hPR η) hPmax hsigma
        (mul_pos haS hxi2e_pos)).const_mul
        (aS * hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1)
      rw [mul_zero] at hj1 hj2
      simpa using (hj1.add hj2).const_mul (kappaSign η)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (PrimaryBinaryVec M)) fun η _ ↦ hterm η
    rw [Finset.sum_const_zero] at hsum
    simpa [weakIntegral4_apply] using hsum.const_mul (-Real.logb 2 (Real.exp 1))
  have htot := ((hI1.add hI2).sub hI3).sub hI4
  have hlim_eq :
      (Real.logb 2 (Real.exp 1) *
        (checkACoeff2 sigmaSq OmegaN OmegaF * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrong OmegaN OmegaF 1) -
         checkACoeff2 sigmaSq OmegaN OmegaF * checkCalCEave sigmaSq OmegaE *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * aS * xiStrong OmegaN OmegaF 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrong OmegaN OmegaF 1) -
         hatACoeff sigmaSq aS OmegaN OmegaF 1 * hatCalCEave sigmaSq aS OmegaE * aS *
          xiStrongEave OmegaN OmegaF OmegaE 1 *
          expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1))) +
        0 -
        (Real.logb 2 (Real.exp 1) *
          (checkCalACoeff2 sigmaSq OmegaN OmegaF * checkCEave sigmaSq OmegaE *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ1 Pmax sigmaSq (xiStrongEave OmegaN OmegaF OmegaE 1) +
           hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * hatCEave sigmaSq aS OmegaE * aS *
            xiStrongEave OmegaN OmegaF OmegaE 1 *
            expLogIntegralJ1 Pmax sigmaSq (aS * xiStrongEave OmegaN OmegaF OmegaE 1))) -
        0 =
      asympWeakIntegral Pmax sigmaSq aS OmegaN OmegaF OmegaE := by
    rw [asympWeakIntegral_apply]
    ring
  rwa [hlim_eq] at htot

/-- Analytical asymptotic limit $\lim_{I_{\mathrm{p}} \to \infty}
\bar{R}_{\mathrm{sum,closed}}(I_{\mathrm{p}}) = \bar{R}_{\mathrm{sum,asymp}}$. -/
theorem tendsto_nomaSumSecrecyRateClosed_atTop {M : ℕ} (hM : 1 ≤ M) {OmegaPR : Fin M → ℝ}
    (hPR : ∀ m, 0 < OmegaPR m) {Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ}
    (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS)
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) (hE : 0 < OmegaE) :
    Tendsto (fun Ip : ℝ ↦ nomaSumSecrecyRateClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop (𝓝 (asympNomaSumSecrecyRateClosed Pmax sigmaSq aS OmegaN OmegaF OmegaE)) :=
  (tendsto_strongUserESRClosed_atTop hM hPR hPmax hsigma haS hN hF hE).add
    (tendsto_weakUserESRClosed_atTop hM hPR hPmax hsigma haS hN hF hE)

/-- Probabilistic convergence of the NOMA ergodic sum secrecy rate to the closed-form asymptotic
limit $\bar{R}_{\mathrm{sum,asymp}} = \mathcal{I}_{\mathrm{s}} + \mathcal{I}_{\mathrm{w}}$ as
$I_{\mathrm{p}} \to \infty$ (Theorem 3, Eq. (16)). -/
theorem tendsto_nomaSumSecrecyRate_atTop_closed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq)
    (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    Tendsto (fun Ip : ℝ ↦ nomaSumSecrecyRate P hM Pmax Ip sigmaSq aS aW hTilde) atTop
      (𝓝 (asympNomaSumSecrecyRateClosed Pmax sigmaSq aS (v .near) (v .far) (v .eave))) := by
  rw [← asympNomaSumSecrecyRate_eq_closed hM hPmax hsigma haS haW ha_sum hv hind hlaw]
  exact tendsto_nomaSumSecrecyRate_atTop hM hPmax.le hsigma haS.le haW.le hv hlaw

/-- Zero asymptotic slope of the closed-form NOMA ESSR with respect to $I_{\mathrm{p}}$
(Sections IV–V): both the secant slope $(\bar{R}_{\mathrm{sum,closed}}(I_{\mathrm{p}}) -
\bar{R}_{\mathrm{sum,closed}}(I_{\mathrm{p},0})) / (I_{\mathrm{p}} - I_{\mathrm{p},0})$ and
the fixed-step difference quotient $(\bar{R}_{\mathrm{sum,closed}}(I_{\mathrm{p}} + h) -
\bar{R}_{\mathrm{sum,closed}}(I_{\mathrm{p}})) / h$ converge to `0` as
$I_{\mathrm{p}} \to \infty$. -/
theorem tendsto_nomaSumSecrecyRateClosed_slope_zero {M : ℕ} (hM : 1 ≤ M) {OmegaPR : Fin M → ℝ}
    (hPR : ∀ m, 0 < OmegaPR m) {Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ}
    (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS)
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) (hE : 0 < OmegaE) (Ip₀ h : ℝ) :
    Tendsto (fun Ip : ℝ ↦
        (nomaSumSecrecyRateClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE -
          nomaSumSecrecyRateClosed OmegaPR Pmax Ip₀ sigmaSq aS OmegaN OmegaF OmegaE) /
          (Ip - Ip₀)) atTop (𝓝 0) ∧
      Tendsto (fun Ip : ℝ ↦
        (nomaSumSecrecyRateClosed OmegaPR Pmax (Ip + h) sigmaSq aS OmegaN OmegaF OmegaE -
          nomaSumSecrecyRateClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) / h)
        atTop (𝓝 0) := by
  have hlim := tendsto_nomaSumSecrecyRateClosed_atTop hM hPR hPmax hsigma haS hN hF hE
  refine ⟨?_, ?_⟩
  · have hnum := hlim.sub (tendsto_const_nhds
      (x := nomaSumSecrecyRateClosed OmegaPR Pmax Ip₀ sigmaSq aS OmegaN OmegaF OmegaE))
    have hden : Tendsto (fun Ip : ℝ ↦ Ip - Ip₀) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -Ip₀))).congr fun Ip ↦
        (sub_eq_add_neg Ip Ip₀).symm
    exact hnum.div_atTop hden
  · have hshift : Tendsto (fun Ip : ℝ ↦
        nomaSumSecrecyRateClosed OmegaPR Pmax (Ip + h) sigmaSq aS OmegaN OmegaF OmegaE)
        atTop (𝓝 (asympNomaSumSecrecyRateClosed Pmax sigmaSq aS OmegaN OmegaF OmegaE)) :=
      hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := h)))
    have hdiff := hshift.sub hlim
    rw [sub_self] at hdiff
    have hdiv := hdiff.mul_const h⁻¹
    rw [zero_mul] at hdiv
    exact hdiv.congr fun Ip ↦ (div_eq_mul_inv _ _).symm

/-- Zero asymptotic slope of the probabilistic NOMA ESSR with respect to $I_{\mathrm{p}}$ as
$I_{\mathrm{p}} \to \infty$ (Sections IV–V). -/
theorem tendsto_nomaSumSecrecyRate_slope_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq)
    (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) (Ip₀ h : ℝ) :
    Tendsto (fun Ip : ℝ ↦
        (nomaSumSecrecyRate P hM Pmax Ip sigmaSq aS aW hTilde -
          nomaSumSecrecyRate P hM Pmax Ip₀ sigmaSq aS aW hTilde) / (Ip - Ip₀)) atTop (𝓝 0) ∧
      Tendsto (fun Ip : ℝ ↦
        (nomaSumSecrecyRate P hM Pmax (Ip + h) sigmaSq aS aW hTilde -
          nomaSumSecrecyRate P hM Pmax Ip sigmaSq aS aW hTilde) / h) atTop (𝓝 0) := by
  have hlim := tendsto_nomaSumSecrecyRate_atTop_closed hM hPmax hsigma haS haW ha_sum hv hind hlaw
  refine ⟨?_, ?_⟩
  · have hnum := hlim.sub
      (tendsto_const_nhds (x := nomaSumSecrecyRate P hM Pmax Ip₀ sigmaSq aS aW hTilde))
    have hden : Tendsto (fun Ip : ℝ ↦ Ip - Ip₀) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -Ip₀))).congr fun Ip ↦
        (sub_eq_add_neg Ip Ip₀).symm
    exact hnum.div_atTop hden
  · have hshift : Tendsto (fun Ip : ℝ ↦
        nomaSumSecrecyRate P hM Pmax (Ip + h) sigmaSq aS aW hTilde) atTop
        (𝓝 (asympNomaSumSecrecyRateClosed Pmax sigmaSq aS (v .near) (v .far) (v .eave))) :=
      hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := h)))
    have hdiff := hshift.sub hlim
    rw [sub_self] at hdiff
    have hdiv := hdiff.mul_const h⁻¹
    rw [zero_mul] at hdiv
    exact hdiv.congr fun Ip ↦ (div_eq_mul_inv _ _).symm

/-- **Primary-receiver independence of asymptotic NOMA ESSR** (Sections IV–V): for any two
primary-receiver configurations `(M₁, OmegaPR₁)` and `(M₂, OmegaPR₂)` with identical secondary
user/eavesdropper link variances `(OmegaN, OmegaF, OmegaE)`, the asymptotic
($I_{\mathrm{p}} \to \infty$) NOMA ESSR limits are identical. -/
theorem asympNomaSumSecrecyRateClosed_indep_PR {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {OmegaPR₁ : Fin M₁ → ℝ} (hPR₁ : ∀ m, 0 < OmegaPR₁ m)
    {OmegaPR₂ : Fin M₂ → ℝ} (hPR₂ : ∀ m, 0 < OmegaPR₂ m)
    {Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ} (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq)
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) (hE : 0 < OmegaE) :
    ∃ L : ℝ,
      Tendsto
        (fun Ip : ℝ ↦ nomaSumSecrecyRateClosed OmegaPR₁ Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
        atTop (𝓝 L) ∧
      Tendsto
        (fun Ip : ℝ ↦ nomaSumSecrecyRateClosed OmegaPR₂ Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
        atTop (𝓝 L) :=
  ⟨asympNomaSumSecrecyRateClosed Pmax sigmaSq aS OmegaN OmegaF OmegaE,
    tendsto_nomaSumSecrecyRateClosed_atTop hM₁ hPR₁ hPmax hsigma haS hN hF hE,
    tendsto_nomaSumSecrecyRateClosed_atTop hM₂ hPR₂ hPmax hsigma haS hN hF hE⟩

/-- Probabilistic primary-receiver independence across two arbitrary probability spaces and primary
receiver configurations sharing the same secondary link variances `(OmegaN, OmegaF, OmegaE)`. -/
theorem asympNomaSumSecrecyRate_indep_PR {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq)
    (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v₁ : LinkIndex M₁ → ℝ} (hv₁ : ∀ i, 0 < v₁ i)
    {v₂ : LinkIndex M₂ → ℝ} (hv₂ : ∀ i, 0 < v₂ i)
    (hN : v₁ .near = v₂ .near) (hF : v₁ .far = v₂ .far) (hE : v₁ .eave = v₂ .eave)
    {hTilde₁ : LinkIndex M₁ → Ω₁ → ℂ} (hind₁ : iIndepFun hTilde₁ P₁)
    (hlaw₁ : ∀ i, HasLaw (hTilde₁ i) (complexGaussianMeasure (v₁ i)) P₁)
    {hTilde₂ : LinkIndex M₂ → Ω₂ → ℂ} (hind₂ : iIndepFun hTilde₂ P₂)
    (hlaw₂ : ∀ i, HasLaw (hTilde₂ i) (complexGaussianMeasure (v₂ i)) P₂) :
    asympNomaSumSecrecyRate P₁ Pmax sigmaSq aS aW hTilde₁ =
      asympNomaSumSecrecyRate P₂ Pmax sigmaSq aS aW hTilde₂ := by
  rw [asympNomaSumSecrecyRate_eq_closed hM₁ hPmax hsigma haS haW ha_sum hv₁ hind₁ hlaw₁,
    asympNomaSumSecrecyRate_eq_closed hM₂ hPmax hsigma haS haW ha_sum hv₂ hind₂ hlaw₂,
    hN, hF, hE]

private lemma differentiableAt_expLogIntegralJ2 {B Pmax s Omega Ip : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hOmega : 0 < Omega)
    (hIp_max : max 0 (B⁻¹ / Omega) < Ip) :
    DifferentiableAt ℝ (fun x : ℝ ↦ expLogIntegralJ2 B (x / Pmax) x s Omega) Ip := by
  have hgt : B⁻¹ / Omega < Ip := lt_of_le_of_lt (le_max_right _ _) hIp_max
  have heq : (fun x : ℝ ↦ expLogIntegralJ2 B (x / Pmax) x s Omega) =ᶠ[𝓝 Ip]
      fun x : ℝ ↦ expLogIntegralJ2Formula B (x / Pmax) x s Omega := by
    filter_upwards [Ioi_mem_nhds hgt] with x (hx : B⁻¹ / Omega < x)
    exact expLogIntegralJ2_eq_formula ((div_lt_iff₀ hOmega).mp hx).ne
  exact (differentiableAt_expLogIntegralJ2Formula hB hPmax hs hOmega hIp_max).congr_of_eventuallyEq
    heq

private lemma tendsto_deriv_expLogIntegralJ2_atTop {B Pmax s Omega : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    Tendsto (deriv (fun Ip : ℝ ↦ expLogIntegralJ2 B (Ip / Pmax) Ip s Omega))
      atTop (𝓝 0) := by
  refine (tendsto_deriv_expLogIntegralJ2Formula_atTop hB hPmax hs hOmega).congr' ?_
  filter_upwards [eventually_gt_atTop (B⁻¹ / Omega)] with Ip (hIp : B⁻¹ / Omega < Ip)
  have heq : (fun x : ℝ ↦ expLogIntegralJ2Formula B (x / Pmax) x s Omega) =ᶠ[𝓝 Ip]
      fun x : ℝ ↦ expLogIntegralJ2 B (x / Pmax) x s Omega := by
    filter_upwards [Ioi_mem_nhds hIp] with x (hx : B⁻¹ / Omega < x)
    exact (expLogIntegralJ2_eq_formula ((div_lt_iff₀ hOmega).mp hx).ne).symm
  exact heq.deriv_eq

private structure ZeroAsympDeriv (f : ℝ → ℝ) : Prop where
  diff : ∀ᶠ Ip in atTop, DifferentiableAt ℝ f Ip
  tendsto : Tendsto (deriv f) atTop (𝓝 0)

private lemma zeroAsympDeriv_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : ZeroAsympDeriv f) :
    ZeroAsympDeriv (fun x ↦ c * f x) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.diff] with x hx
    exact hx.const_mul c
  · have hcongr : deriv (fun x ↦ c * f x) =ᶠ[atTop] fun x ↦ c * deriv f x := by
      filter_upwards [hf.diff] with x hx
      exact (deriv_const_mul c hx).trans (smul_eq_mul c (deriv f x))
    rw [tendsto_congr' hcongr]
    simpa using hf.tendsto.const_mul c

private lemma zeroAsympDeriv_mul_const {f : ℝ → ℝ} (hf : ZeroAsympDeriv f) (c : ℝ) :
    ZeroAsympDeriv (fun x ↦ f x * c) := by
  have heq : (fun x ↦ f x * c) = fun x ↦ c * f x := funext fun x ↦ mul_comm (f x) c
  rw [heq]
  exact zeroAsympDeriv_const_mul c hf

private lemma ZeroAsympDeriv.add {f g : ℝ → ℝ} (hf : ZeroAsympDeriv f) (hg : ZeroAsympDeriv g) :
    ZeroAsympDeriv (fun x ↦ f x + g x) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.diff, hg.diff] with x hfx hgx
    exact hfx.add hgx
  · have hcongr : deriv (fun x ↦ f x + g x) =ᶠ[atTop] fun x ↦ deriv f x + deriv g x := by
      filter_upwards [hf.diff, hg.diff] with x hfx hgx
      exact deriv_add hfx hgx
    rw [tendsto_congr' hcongr]
    simpa using hf.tendsto.add hg.tendsto

private lemma ZeroAsympDeriv.sub {f g : ℝ → ℝ} (hf : ZeroAsympDeriv f) (hg : ZeroAsympDeriv g) :
    ZeroAsympDeriv (fun x ↦ f x - g x) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.diff, hg.diff] with x hfx hgx
    exact hfx.sub hgx
  · have hcongr : deriv (fun x ↦ f x - g x) =ᶠ[atTop] fun x ↦ deriv f x - deriv g x := by
      filter_upwards [hf.diff, hg.diff] with x hfx hgx
      exact deriv_sub hfx hgx
    rw [tendsto_congr' hcongr]
    simpa using hf.tendsto.sub hg.tendsto

private lemma zeroAsympDeriv_finset_sum_nonempty {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, ZeroAsympDeriv (F i)) :
    ZeroAsympDeriv (fun x ↦ ∑ i ∈ s, F i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hF a (Finset.mem_singleton_self a)
  | cons a s ha hs_ne ih =>
    simp_rw [Finset.sum_cons]
    exact (hF a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

private lemma zeroAsympDeriv_one_sub_exp {B Pmax : ℝ} (hB : 0 < B) (hPmax : 0 < Pmax) :
    ZeroAsympDeriv (fun Ip : ℝ ↦ 1 - Real.exp (-B * (Ip / Pmax))) := by
  let c : ℝ := B / Pmax
  have hc : 0 < c := div_pos hB hPmax
  have hd : ∀ x : ℝ,
      HasDerivAt (fun Ip : ℝ ↦ 1 - Real.exp (-B * (Ip / Pmax))) (c * Real.exp (-c * x)) x := by
    intro x
    have hlin : HasDerivAt (fun Ip : ℝ ↦ -B * (Ip / Pmax)) (-c) x := by
      have h1 : HasDerivAt (fun Ip : ℝ ↦ -c * Ip) (-c) x := by
        simpa using (hasDerivAt_id' x).const_mul (-c)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun Ip ↦ ?_)
      dsimp [c]
      ring
    refine (hlin.exp.const_sub 1).congr_deriv ?_
    dsimp [c]
    ring
  refine ⟨Eventually.of_forall fun x ↦ (hd x).differentiableAt, ?_⟩
  have hderiv : deriv (fun Ip : ℝ ↦ 1 - Real.exp (-B * (Ip / Pmax))) =
      fun x : ℝ ↦ c * Real.exp (-c * x) := funext fun x ↦ (hd x).deriv
  rw [hderiv]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-c * x)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)).congr fun x ↦ by
      dsimp; ring_nf
  simpa using hexp.const_mul c

private lemma zeroAsympDeriv_expLogIntegralJ2 {B Pmax s Omega : ℝ}
    (hB : 0 < B) (hPmax : 0 < Pmax) (hs : 0 ≤ s) (hOmega : 0 < Omega) :
    ZeroAsympDeriv (fun Ip : ℝ ↦ expLogIntegralJ2 B (Ip / Pmax) Ip s Omega) := by
  refine ⟨?_, tendsto_deriv_expLogIntegralJ2_atTop hB hPmax hs hOmega⟩
  filter_upwards [eventually_gt_atTop (max 0 (B⁻¹ / Omega))] with Ip hIp
  exact differentiableAt_expLogIntegralJ2 hB hPmax hs hOmega hIp

/-- Instantaneous $I_{\mathrm{p}}$-derivative zero-slope theorem for the closed-form NOMA ESSR
$\lim_{I_{\mathrm{p}} \to \infty} \frac{d}{d I_{\mathrm{p}}}
\bar{R}_{\mathrm{sum,closed}}(I_{\mathrm{p}}) = 0$ (Sections IV–V). -/
theorem tendsto_deriv_nomaSumSecrecyRateClosed_atTop {M : ℕ} (hM : 1 ≤ M) {OmegaPR : Fin M → ℝ}
    (hPR : ∀ m, 0 < OmegaPR m) {Pmax sigmaSq aS OmegaN OmegaF OmegaE : ℝ}
    (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS)
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) (hE : 0 < OmegaE) :
    Tendsto
      (deriv fun Ip : ℝ ↦
        nomaSumSecrecyRateClosed OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE)
      atTop (𝓝 0) := by
  have hPhi : (Finset.univ : Finset (PrimaryBinaryVec M)).Nonempty :=
    ⟨⟨fun _ ↦ 1, ⟨⟨0, hM⟩, rfl⟩⟩, Finset.mem_univ _⟩
  have hFin3 : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hsum_exp : ZeroAsympDeriv (fun Ip : ℝ ↦ ∑ η : PrimaryBinaryVec M, kappaSign η *
      (1 - Real.exp (-primaryRateSum OmegaPR η * (Ip / Pmax)))) :=
    zeroAsympDeriv_finset_sum_nonempty Finset.univ hPhi fun η _ ↦
      zeroAsympDeriv_const_mul (kappaSign η)
        (zeroAsympDeriv_one_sub_exp (primaryRateSum_pos hPR η) hPmax)
  have hJ2_xi : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
      ZeroAsympDeriv (fun Ip : ℝ ↦
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (xiStrong OmegaN OmegaF ℓ)) := fun ℓ η ↦
    zeroAsympDeriv_expLogIntegralJ2 (primaryRateSum_pos hPR η) hPmax hsigma
      (xiStrong_pos hN hF ℓ)
  have hJ2_xie : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
      ZeroAsympDeriv (fun Ip : ℝ ↦
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (xiStrongEave OmegaN OmegaF OmegaE ℓ)) := fun ℓ η ↦
    zeroAsympDeriv_expLogIntegralJ2 (primaryRateSum_pos hPR η) hPmax hsigma
      (xiStrongEave_pos hN hF hE ℓ)
  have hJ2_axi : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
      ZeroAsympDeriv (fun Ip : ℝ ↦
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (aS * xiStrong OmegaN OmegaF ℓ)) := fun ℓ η ↦
    zeroAsympDeriv_expLogIntegralJ2 (primaryRateSum_pos hPR η) hPmax hsigma
      (mul_pos haS (xiStrong_pos hN hF ℓ))
  have hJ2_axie : ∀ (ℓ : Fin 3) (η : PrimaryBinaryVec M),
      ZeroAsympDeriv (fun Ip : ℝ ↦
        expLogIntegralJ2 (primaryRateSum OmegaPR η) (Ip / Pmax) Ip sigmaSq
          (aS * xiStrongEave OmegaN OmegaF OmegaE ℓ)) := fun ℓ η ↦
    zeroAsympDeriv_expLogIntegralJ2 (primaryRateSum_pos hPR η) hPmax hsigma
      (mul_pos haS (xiStrongEave_pos hN hF hE ℓ))
  have hs1 : ZeroAsympDeriv (fun Ip : ℝ ↦
      strongIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) :=
    zeroAsympDeriv_const_mul _ hsum_exp
  have hs2 : ZeroAsympDeriv (fun Ip : ℝ ↦
      strongIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) :=
    zeroAsympDeriv_const_mul _ (zeroAsympDeriv_finset_sum_nonempty Finset.univ hFin3 fun ℓ _ ↦
      zeroAsympDeriv_finset_sum_nonempty Finset.univ hPhi fun η _ ↦
        zeroAsympDeriv_const_mul _
          ((zeroAsympDeriv_const_mul _ (hJ2_axi ℓ η)).sub
            (zeroAsympDeriv_const_mul _ (hJ2_axie ℓ η))))
  have hs3 : ZeroAsympDeriv (fun Ip : ℝ ↦
      strongIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) :=
    zeroAsympDeriv_const_mul _ hsum_exp
  have hs4 : ZeroAsympDeriv (fun Ip : ℝ ↦
      strongIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) :=
    zeroAsympDeriv_const_mul _ (zeroAsympDeriv_finset_sum_nonempty Finset.univ hFin3 fun ℓ _ ↦
      zeroAsympDeriv_finset_sum_nonempty Finset.univ hPhi fun η _ ↦
        zeroAsympDeriv_const_mul _ (hJ2_axie ℓ η))
  have hw1 : ZeroAsympDeriv (fun Ip : ℝ ↦
      weakIntegral1 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) :=
    zeroAsympDeriv_mul_const (zeroAsympDeriv_const_mul _ hsum_exp) _
  have hw2 : ZeroAsympDeriv (fun Ip : ℝ ↦
      weakIntegral2 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) :=
    zeroAsympDeriv_const_mul _ (zeroAsympDeriv_finset_sum_nonempty Finset.univ hPhi fun η _ ↦
      zeroAsympDeriv_const_mul _
        (((zeroAsympDeriv_const_mul _ (hJ2_xi 1 η)).sub
          (zeroAsympDeriv_const_mul _ (hJ2_xie 1 η))).add
          (zeroAsympDeriv_const_mul _ (hJ2_axi 1 η)) |>.sub
          (zeroAsympDeriv_const_mul _ (hJ2_axie 1 η))))
  have hw3 : ZeroAsympDeriv (fun Ip : ℝ ↦
      weakIntegral3 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) :=
    zeroAsympDeriv_mul_const (zeroAsympDeriv_const_mul _ hsum_exp) _
  have hw4 : ZeroAsympDeriv (fun Ip : ℝ ↦
      weakIntegral4 OmegaPR Pmax Ip sigmaSq aS OmegaN OmegaF OmegaE) :=
    zeroAsympDeriv_const_mul _ (zeroAsympDeriv_finset_sum_nonempty Finset.univ hPhi fun η _ ↦
      zeroAsympDeriv_const_mul _
        ((zeroAsympDeriv_const_mul _ (hJ2_xie 1 η)).add
          (zeroAsympDeriv_const_mul _ (hJ2_axie 1 η))))
  exact (((hs1.add hs2).sub hs3).sub hs4).add (((hw1.add hw2).sub hw3).sub hw4) |>.tendsto

/-- Instantaneous $I_{\mathrm{p}}$-derivative zero-slope theorem for the probabilistic NOMA ESSR
$\lim_{I_{\mathrm{p}} \to \infty} \frac{d}{d I_{\mathrm{p}}} \bar{R}_{\mathrm{sum}}(I_{\mathrm{p}})
= 0$ (Sections IV–V). -/
theorem tendsto_deriv_nomaSumSecrecyRate_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq)
    (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    Tendsto (deriv (fun Ip : ℝ ↦ nomaSumSecrecyRate P hM Pmax Ip sigmaSq aS aW hTilde))
      atTop (𝓝 0) := by
  have hclosed := tendsto_deriv_nomaSumSecrecyRateClosed_atTop hM (fun m ↦ hv (.primary m))
    hPmax hsigma haS (hv .near) (hv .far) (hv .eave)
  refine hclosed.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ip (hIp : 0 < Ip)
  have heq : (fun x : ℝ ↦ nomaSumSecrecyRateClosed (fun m ↦ v (.primary m)) Pmax x sigmaSq aS
      (v .near) (v .far) (v .eave)) =ᶠ[𝓝 Ip]
      fun x : ℝ ↦ nomaSumSecrecyRate P hM Pmax x sigmaSq aS aW hTilde := by
    filter_upwards [Ioi_mem_nhds hIp] with x (hx : 0 < x)
    exact (nomaSumSecrecyRate_eq_closed hM hPmax hx hsigma haS haW ha_sum hv hind hlaw).symm
  exact heq.deriv_eq

end AsymptoticTheorems

/-! ### 2. OMA Baseline Nonnegativity (Eq. (15)) -/

section OMANonnegativity

/-- Nonnegativity of the OMA strong-user ergodic secrecy rate $\bar{R}_{\mathrm{s,OMA}} \ge 0$
(Eq. (15)). -/
theorem omaStrongUserESR_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (hM : 1 ≤ M) (Pmax Ip : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    0 ≤ omaStrongUserESR P hM Pmax Ip hTilde := by
  rw [omaStrongUserESR_def]
  exact integral_nonneg fun ω ↦ mul_nonneg (by norm_num) (le_max_right _ _)

/-- Nonnegativity of the OMA weak-user ergodic secrecy rate $\bar{R}_{\mathrm{w,OMA}} \ge 0$
(Eq. (15)). -/
theorem omaWeakUserESR_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (hM : 1 ≤ M) (Pmax Ip : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    0 ≤ omaWeakUserESR P hM Pmax Ip hTilde := by
  rw [omaWeakUserESR_def]
  exact integral_nonneg fun ω ↦ mul_nonneg (by norm_num) (le_max_right _ _)

/-- Nonnegativity of the OMA ergodic sum secrecy rate $\bar{R}_{\mathrm{sum,OMA}} \ge 0$
(Eq. (15)). -/
theorem omaSumSecrecyRate_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (hM : 1 ≤ M) (Pmax Ip : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    0 ≤ omaSumSecrecyRate P hM Pmax Ip hTilde := by
  rw [omaSumSecrecyRate_def]
  exact add_nonneg (omaStrongUserESR_nonneg P hM Pmax Ip hTilde)
    (omaWeakUserESR_nonneg P hM Pmax Ip hTilde)

end OMANonnegativity

/-! ### 3. Concrete Parameter Witnesses (Section V, Perfect CSI, and Resonant Locus) -/

section ParameterWitnesses

/-- End-to-end closed-form witness on the Section V numerical configuration
($M = 4$, $d_{\mathrm{n}} = 30$, $d_{\mathrm{f}} = 100$, $d_{\mathrm{e}} = 150$,
$d_{\mathrm{PR}} = (200, 205, 210, 215)$, $\alpha = 2$, $\sigma_\epsilon^2 = 2 \times 10^{-5}$,
$a_{\mathrm{s}} = 1/5$, $a_{\mathrm{w}} = 4/5$, $P_{\max} = 10^5$, $I_{\mathrm{p}} = 10$),
verifying Theorems 1, 2, and 3 simultaneously on `CanonicalSampleSpace 4`. -/
theorem sectionIV_closed_form_witness :
    let dPR : Fin 4 → ℝ := ![200, 205, 210, 215]
    let alpha : ℝ := 2
    let sigmaSq : ℝ := 2 * (10 : ℝ) ^ (-5 : ℤ)
    let aS : ℝ := 1 / 5
    let aW : ℝ := 4 / 5
    let Pmax : ℝ := (10 : ℝ) ^ 5
    let Ip : ℝ := 10
    let v := linkEstVariance 30 100 150 dPR alpha sigmaSq
    let P := canonicalChannelMeasure 30 100 150 dPR alpha sigmaSq
    let hTilde : LinkIndex 4 → CanonicalSampleSpace 4 → ℂ := fun i ω ↦ ω i
    (strongUserESR P (by omega : 1 ≤ 4) Pmax Ip sigmaSq aS hTilde =
      strongUserESRClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave)) ∧
    (weakUserESR P (by omega : 1 ≤ 4) Pmax Ip sigmaSq aS aW hTilde =
      weakUserESRClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave)) ∧
    (nomaSumSecrecyRate P (by omega : 1 ≤ 4) Pmax Ip sigmaSq aS aW hTilde =
      nomaSumSecrecyRateClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave)) ∧
    (asympNomaSumSecrecyRate P Pmax sigmaSq aS aW hTilde =
      asympNomaSumSecrecyRateClosed Pmax sigmaSq aS (v .near) (v .far) (v .eave)) ∧
    Tendsto
      (fun Ip' : ℝ ↦ nomaSumSecrecyRate P (by omega : 1 ≤ 4) Pmax Ip' sigmaSq aS aW hTilde)
      atTop (𝓝 (asympNomaSumSecrecyRateClosed Pmax sigmaSq aS (v .near) (v .far) (v .eave))) := by
  dsimp only
  rcases sectionIV_parameter_witness with ⟨_, hPmax, hIp, hsigma, haS, haW, _, ha_sum, hvar, _⟩
  have hind := iIndepFun_canonicalChannel 30 100 150 ![200, 205, 210, 215] 2
    (2 * (10 : ℝ) ^ (-5 : ℤ))
  have hlaw := hasLaw_canonicalChannel 30 100 150 ![200, 205, 210, 215] 2
    (2 * (10 : ℝ) ^ (-5 : ℤ))
  exact ⟨strongUserESR_eq_closed (by omega) hPmax hIp hsigma.le haS hvar hind hlaw,
    weakUserESR_eq_closed (by omega) hPmax hIp hsigma.le haS haW ha_sum hvar hind hlaw,
    nomaSumSecrecyRate_eq_closed (by omega) hPmax hIp hsigma.le haS haW ha_sum hvar hind hlaw,
    asympNomaSumSecrecyRate_eq_closed (by omega) hPmax hsigma.le haS haW ha_sum hvar hind hlaw,
    tendsto_nomaSumSecrecyRate_atTop_closed (by omega) hPmax hsigma.le haS haW ha_sum hvar hind
      hlaw⟩

/-- End-to-end closed-form witness in the **perfect-CSI** limit ($\sigma_\epsilon^2 = 0$) on the
Section V configuration ($M = 4$, $d_{\mathrm{n}} = 30$, $d_{\mathrm{f}} = 100$,
$d_{\mathrm{e}} = 150$, $d_{\mathrm{PR}} = (200, 205, 210, 215)$, $\alpha = 2$,
$\sigma_\epsilon^2 = 0$, $a_{\mathrm{s}} = 1/5$, $a_{\mathrm{w}} = 4/5$, $P_{\max} = 10^5$,
$I_{\mathrm{p}} = 10$), verifying Theorems 1, 2, and 3 simultaneously on `CanonicalSampleSpace 4`.
-/
theorem perfectCSI_closed_form_witness :
    let dPR : Fin 4 → ℝ := ![200, 205, 210, 215]
    let alpha : ℝ := 2
    let sigmaSq : ℝ := 0
    let aS : ℝ := 1 / 5
    let aW : ℝ := 4 / 5
    let Pmax : ℝ := (10 : ℝ) ^ 5
    let Ip : ℝ := 10
    let v := linkEstVariance 30 100 150 dPR alpha sigmaSq
    let P := canonicalChannelMeasure 30 100 150 dPR alpha sigmaSq
    let hTilde : LinkIndex 4 → CanonicalSampleSpace 4 → ℂ := fun i ω ↦ ω i
    (strongUserESR P (by omega : 1 ≤ 4) Pmax Ip sigmaSq aS hTilde =
      strongUserESRClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave)) ∧
    (weakUserESR P (by omega : 1 ≤ 4) Pmax Ip sigmaSq aS aW hTilde =
      weakUserESRClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave)) ∧
    (nomaSumSecrecyRate P (by omega : 1 ≤ 4) Pmax Ip sigmaSq aS aW hTilde =
      nomaSumSecrecyRateClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave)) ∧
    (asympNomaSumSecrecyRate P Pmax sigmaSq aS aW hTilde =
      asympNomaSumSecrecyRateClosed Pmax sigmaSq aS (v .near) (v .far) (v .eave)) ∧
    Tendsto
      (fun Ip' : ℝ ↦ nomaSumSecrecyRate P (by omega : 1 ≤ 4) Pmax Ip' sigmaSq aS aW hTilde)
      atTop (𝓝 (asympNomaSumSecrecyRateClosed Pmax sigmaSq aS (v .near) (v .far) (v .eave))) := by
  dsimp only
  have hvar : ∀ i : LinkIndex 4,
      0 < linkEstVariance 30 100 150 ![200, 205, 210, 215] 2 0 i := by
    intro i
    rcases i with _ | _ | _ | m
    · simp
    · simp
    · simp
    · fin_cases m <;> simp
  have hind := iIndepFun_canonicalChannel 30 100 150 ![200, 205, 210, 215] 2 0
  have hlaw := hasLaw_canonicalChannel 30 100 150 ![200, 205, 210, 215] 2 0
  exact ⟨strongUserESR_eq_closed (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num)
      hvar hind hlaw,
    weakUserESR_eq_closed (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) hvar hind hlaw,
    nomaSumSecrecyRate_eq_closed (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) hvar hind hlaw,
    asympNomaSumSecrecyRate_eq_closed (by omega) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) hvar hind hlaw,
    tendsto_nomaSumSecrecyRate_atTop_closed (by omega) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) hvar hind hlaw⟩

/-- **Resonant-locus witness** (Eq. (8)): on the admissible parameter configuration
$M = 1$, $d_1 = 1$, $d_{\mathrm{n}} = 1$, $d_{\mathrm{f}} = 2$, $d_{\mathrm{e}} = 3$,
$\alpha = 2$, $\sigma_\epsilon^2 = 1/16$, $a_{\mathrm{s}} = 1/3$, $a_{\mathrm{w}} = 2/3$,
$P_{\max} = 10$, $I_{\mathrm{p}} = 3$, all standing paper assumptions hold ($0 < a_{\mathrm{s}} <
a_{\mathrm{w}}$, $a_{\mathrm{s}} + a_{\mathrm{w}} = 1$, $0 < \sigma_\epsilon^2 < \Omega_i$) while
the unique binary vector $\boldsymbol{\eta} = (1)$ satisfies the resonant relation
$B_{\boldsymbol{\eta}}^{-1} = I_{\mathrm{p}} a_{\mathrm{s}} \Xi_1 = 15/16$, making the denominator
$B_{\boldsymbol{\eta}}^{-1} - I_{\mathrm{p}} a_{\mathrm{s}} \Xi_1$ in Eq. (8)
vanish while `strongUserESR_eq_closed` still evaluates $\bar{R}_{\mathrm{s}}$ exactly via
`expLogIntegralJ2Resonant`. -/
theorem resonant_locus_closed_form_witness :
    let dPR : Fin 1 → ℝ := ![1]
    let alpha : ℝ := 2
    let sigmaSq : ℝ := 1 / 16
    let aS : ℝ := 1 / 3
    let aW : ℝ := 2 / 3
    let Pmax : ℝ := 10
    let Ip : ℝ := 3
    let v := linkEstVariance 1 2 3 dPR alpha sigmaSq
    let P := canonicalChannelMeasure 1 2 3 dPR alpha sigmaSq
    let hTilde : LinkIndex 1 → CanonicalSampleSpace 1 → ℂ := fun i ω ↦ ω i
    let η : PrimaryBinaryVec 1 := ⟨![1], by decide⟩
    let B := primaryRateSum (fun m ↦ v (.primary m)) η
    (0 < aS ∧ aS < aW ∧ aS + aW = 1 ∧ 0 < sigmaSq) ∧
    (∀ i, 0 < v i) ∧
    (B⁻¹ - Ip * (aS * xiStrong (v .near) (v .far) 0) = 0) ∧
    (strongUserESR P (by omega : 1 ≤ 1) Pmax Ip sigmaSq aS hTilde =
      strongUserESRClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave)) := by
  dsimp only
  have hvar : ∀ i : LinkIndex 1, 0 < linkEstVariance 1 2 3 ![1] 2 (1 / 16) i := by
    intro i
    rcases i with _ | _ | _ | m
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num
    · fin_cases m; simp; norm_num
  have hB : primaryRateSum (fun m ↦ linkEstVariance 1 2 3 ![1] 2 (1 / 16) (.primary m))
      ⟨![1], by decide⟩ = 16 / 15 := by
    simp [primaryRateSum_apply]
    norm_num
  have hxi0 : xiStrong (linkEstVariance 1 2 3 ![1] 2 (1 / 16) .near)
      (linkEstVariance 1 2 3 ![1] 2 (1 / 16) .far) 0 = 15 / 16 := by
    simp [xiStrong_apply]
    norm_num
  have hind := iIndepFun_canonicalChannel 1 2 3 ![1] 2 (1 / 16)
  have hlaw := hasLaw_canonicalChannel 1 2 3 ![1] 2 (1 / 16)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, hvar, ?_, ?_⟩
  · rw [hB, hxi0]
    norm_num
  · exact strongUserESR_eq_closed (by omega : 1 ≤ 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hvar hind hlaw

/-- **Compiled resonant-locus discrepancy counterexample** (Eq. (8)): on the same
admissible resonant configuration ($M = 1$, $d_1 = 1$, $d_{\mathrm{n}} = 1$, $d_{\mathrm{f}} = 2$,
$d_{\mathrm{e}} = 3$, $\alpha = 2$, $\sigma_\epsilon^2 = 1/16$, $a_{\mathrm{s}} = 1/3$,
$a_{\mathrm{w}} = 2/3$, $P_{\max} = 10$, $I_{\mathrm{p}} = 3$), the verbatim rational prefactor
formula `expLogIntegralJ2Formula` disagrees strictly with the outer improper integral
$\int_{\Theta}^\infty B_{\boldsymbol{\eta}} e^{-B_{\boldsymbol{\eta}} y}
\mathbb{J}_1(I_{\mathrm{p}}/y, \sigma_\epsilon^2, a_{\mathrm{s}} \Xi_1)\,dy$, whereas
`strongUserESR_eq_closed` holds unconditionally via `expLogIntegralJ2Resonant`. -/
theorem resonant_locus_formula_discrepancy_counterexample :
    let dPR : Fin 1 → ℝ := ![1]
    let alpha : ℝ := 2
    let sigmaSq : ℝ := 1 / 16
    let aS : ℝ := 1 / 3
    let aW : ℝ := 2 / 3
    let Pmax : ℝ := 10
    let Ip : ℝ := 3
    let v := linkEstVariance 1 2 3 dPR alpha sigmaSq
    let P := canonicalChannelMeasure 1 2 3 dPR alpha sigmaSq
    let hTilde : LinkIndex 1 → CanonicalSampleSpace 1 → ℂ := fun i ω ↦ ω i
    let η : PrimaryBinaryVec 1 := ⟨![1], by decide⟩
    let B := primaryRateSum (fun m ↦ v (.primary m)) η
    (0 < aS ∧ aS < aW ∧ aS + aW = 1 ∧ 0 ≤ sigmaSq) ∧
    (∀ i, 0 < v i) ∧
    (B⁻¹ - Ip * (aS * xiStrong (v .near) (v .far) 0) = 0) ∧
    (expLogIntegralJ2Formula B (Ip / Pmax) Ip sigmaSq (aS * xiStrong (v .near) (v .far) 0) ≠
      ∫ y in Ioi (Ip / Pmax), B * Real.exp (-B * y) *
        expLogIntegralJ1 (Ip / y) sigmaSq (aS * xiStrong (v .near) (v .far) 0)) ∧
    (strongUserESR P (by omega : 1 ≤ 1) Pmax Ip sigmaSq aS hTilde =
      strongUserESRClosed (fun m ↦ v (.primary m)) Pmax Ip sigmaSq aS
        (v .near) (v .far) (v .eave)) := by
  dsimp only
  have hvar : ∀ i : LinkIndex 1, 0 < linkEstVariance 1 2 3 ![1] 2 (1 / 16) i := by
    intro i
    rcases i with _ | _ | _ | m
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num
    · fin_cases m; simp; norm_num
  have hB : primaryRateSum (fun m ↦ linkEstVariance 1 2 3 ![1] 2 (1 / 16) (.primary m))
      ⟨![1], by decide⟩ = 16 / 15 := by
    simp [primaryRateSum_apply]
    norm_num
  have hxi0 : xiStrong (linkEstVariance 1 2 3 ![1] 2 (1 / 16) .near)
      (linkEstVariance 1 2 3 ![1] 2 (1 / 16) .far) 0 = 15 / 16 := by
    simp [xiStrong_apply]
    norm_num
  have hB_pos : 0 < primaryRateSum (fun m ↦ linkEstVariance 1 2 3 ![1] 2 (1 / 16) (.primary m))
      ⟨![1], by decide⟩ :=
    primaryRateSum_pos (fun m ↦ hvar (.primary m)) ⟨![1], by decide⟩
  have hOmega_pos : 0 < (1 / 3 : ℝ) * xiStrong (linkEstVariance 1 2 3 ![1] 2 (1 / 16) .near)
      (linkEstVariance 1 2 3 ![1] 2 (1 / 16) .far) 0 :=
    mul_pos (by norm_num) (xiStrong_pos (hvar .near) (hvar .far) 0)
  have hres : (primaryRateSum (fun m ↦ linkEstVariance 1 2 3 ![1] 2 (1 / 16) (.primary m))
      ⟨![1], by decide⟩)⁻¹ =
      (3 : ℝ) * ((1 / 3 : ℝ) * xiStrong (linkEstVariance 1 2 3 ![1] 2 (1 / 16) .near)
        (linkEstVariance 1 2 3 ![1] 2 (1 / 16) .far) 0) := by
    rw [hB, hxi0]
    norm_num
  have hind := iIndepFun_canonicalChannel 1 2 3 ![1] 2 (1 / 16)
  have hlaw := hasLaw_canonicalChannel 1 2 3 ![1] 2 (1 / 16)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, hvar, ?_, ?_, ?_⟩
  · rw [hB, hxi0]
    norm_num
  · exact expLogIntegralJ2Formula_ne_integral_of_resonant hB_pos (by norm_num) (by norm_num)
      (by norm_num) hOmega_pos hres
  · exact strongUserESR_eq_closed (by omega : 1 ≤ 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hvar hind hlaw

end ParameterWitnesses

end Papers.arxiv_2105_07398
