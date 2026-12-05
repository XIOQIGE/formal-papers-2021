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

public import Papers.arxiv_2105_07398.SystemModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Channel Gain Distributions for Underlay NOMA with Imperfect CSI

Formalization of the order-statistic, shifted-gain, and primary maximum-gain probability density
functions (PDFs), cumulative distribution functions (CDFs), complementary CDFs (CCDFs), and joint
product-law independence from Sections II–III of Kumar, Flanagan, da Costa, and Tran
(`arXiv:2105.07398v1`).

## Main declarations

- **Auxiliary variance and coefficient parameters**: `combinedUserVariance`, `xiStrong`,
  `xiStrongEave`, `hatACoeff`, `hatCalACoeff`, `checkACoeff2`, `checkCalACoeff2`, `hatCEave`,
  `hatCalCEave`, `checkCEave`, `checkCalCEave`, `PrimaryBinaryVec`, `kappaSign`, `primaryRateSum`.
- **Density, CDF, and CCDF functions**: `hatStrongGainPDF`, `hatStrongGainCCDF`,
  `hatWeakGainPDF`, `hatWeakGainCCDF`, `checkWeakGainPDF`, `checkWeakGainCCDF`,
  `hatEaveGainPDF`, `hatEaveGainIntervalCDF`, `checkEaveGainPDF`, `checkEaveGainIntervalCDF`,
  `primaryMaxGainPDF`, `primaryMaxGainCDF`.
- **Measurability, integrability, and integral identities**: `measurable_*PDF`, `integrable_*PDF`,
  `integral_hatStrongGainPDF_Ioc`, `integral_hatStrongGainPDF_Ioi`,
  `integral_hatStrongGainPDF_Ioi_base`, `integral_hatWeakGainPDF_Ioi`,
  `integral_checkWeakGainPDF_Ioi`, `integral_hatEaveGainPDF_Ioc`, `integral_checkEaveGainPDF_Ioc`,
  `integral_primaryMaxGainPDF_Ioc`, `integral_primaryMaxGainPDF_Ioi`.
- **Distributional laws, densities, and independence**: `hasLaw_hatStrongGain`,
  `hasPDF_hatStrongGain`, `pdf_hatStrongGain`, `hasLaw_hatWeakGain`, `hasPDF_hatWeakGain`,
  `pdf_hatWeakGain`, `hasLaw_checkWeakGain`, `hasPDF_checkWeakGain`, `pdf_checkWeakGain`,
  `hasLaw_hatEaveGain`, `hasPDF_hatEaveGain`, `pdf_hatEaveGain`, `hasLaw_checkEaveGain`,
  `hasPDF_checkEaveGain`, `pdf_checkEaveGain`, `hasLaw_primaryMaxGain`, `hasPDF_primaryMaxGain`,
  `pdf_primaryMaxGain`, `indepFun_hatStrong_hatEave_primaryMax`,
  `indepFun_checkWeak_checkEave_primaryMax`, `indepFun_hatWeak_hatEave_primaryMax`.

## Source correspondence

- `Invited.tex` (`arXiv:2105.07398v1`, Sections II–III):
  - Order-statistic & shifted-gain PDFs, CCDFs, and interval CDFs: `hatStrongGainPDF`,
    `hatStrongGainCCDF`, `hatWeakGainPDF`, `hatWeakGainCCDF`, `checkWeakGainPDF`,
    `checkWeakGainCCDF`, `hatEaveGainPDF`, `hatEaveGainIntervalCDF`, `checkEaveGainPDF`,
    `checkEaveGainIntervalCDF`, `integral_*PDF_*`, and `hasLaw_*` / `pdf_*`.
  - Primary maximum-gain PDF and binary-vector expansion (`\Phi`, `\kappa_{\boldsymbol{\eta}}`,
    `B_{\boldsymbol{\eta}}`): `PrimaryBinaryVec`, `kappaSign`, `primaryRateSum`,
    `primaryMaxGainPDF`, `primaryMaxGainCDF`, `sum_kappaSign_eq_neg_one`,
    `integral_primaryMaxGainPDF_Ioc`, `hasLaw_primaryMaxGain`, `pdf_primaryMaxGain`.

## Implementation notes

- In Section III, the definition of $\Xi_{\ell,\mathrm{e}}$ writes $\tilde{\Omega}^{-1}$ for
  $\tilde{\Omega}_{\mathrm{e}}^{-1}$; `xiStrongEave` uses the intended eavesdropper variance
  $\tilde{\Omega}_{\mathrm{e}}$.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2105_07398

/-! ### 1. Auxiliary Parameters and Primary Binary-Vector Expansion -/

section DistributionParameters

/-- Harmonic-mean effective variance
$\tilde{\Omega}_{\mathrm{n,f}} = (\tilde{\Omega}_{\mathrm{n}}^{-1} +
\tilde{\Omega}_{\mathrm{f}}^{-1})^{-1}$. -/
noncomputable def combinedUserVariance (OmegaN OmegaF : ℝ) : ℝ := (OmegaN⁻¹ + OmegaF⁻¹)⁻¹
theorem combinedUserVariance_def (OmegaN OmegaF : ℝ) :
    combinedUserVariance OmegaN OmegaF = (OmegaN⁻¹ + OmegaF⁻¹)⁻¹ := rfl
@[simp, grind =] theorem combinedUserVariance_apply (OmegaN OmegaF : ℝ) :
    combinedUserVariance OmegaN OmegaF = (OmegaN⁻¹ + OmegaF⁻¹)⁻¹ := rfl

/-- Positivity of `combinedUserVariance` when both user variances are positive. -/
theorem combinedUserVariance_pos {OmegaN OmegaF : ℝ} (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    0 < combinedUserVariance OmegaN OmegaF :=
  inv_pos.mpr (add_pos (inv_pos.mpr hN) (inv_pos.mpr hF))

/-- Order-statistic variance triple $(\Xi_1, \Xi_2, \Xi_3) =
(\tilde{\Omega}_{\mathrm{n}}, \tilde{\Omega}_{\mathrm{n,f}}, \tilde{\Omega}_{\mathrm{f}})$
indexed by `Fin 3`. -/
noncomputable def xiStrong (OmegaN OmegaF : ℝ) : Fin 3 → ℝ :=
  ![OmegaN, combinedUserVariance OmegaN OmegaF, OmegaF]
theorem xiStrong_def (OmegaN OmegaF : ℝ) :
    xiStrong OmegaN OmegaF = ![OmegaN, combinedUserVariance OmegaN OmegaF, OmegaF] := rfl
@[simp, grind =] theorem xiStrong_apply (OmegaN OmegaF : ℝ) (ℓ : Fin 3) :
    xiStrong OmegaN OmegaF ℓ =
      (![OmegaN, combinedUserVariance OmegaN OmegaF, OmegaF] : Fin 3 → ℝ) ℓ := rfl

/-- Positivity of `xiStrong` entries when both user variances are positive. -/
theorem xiStrong_pos {OmegaN OmegaF : ℝ} (hN : 0 < OmegaN) (hF : 0 < OmegaF) (ℓ : Fin 3) :
    0 < xiStrong OmegaN OmegaF ℓ := by
  fin_cases ℓ
  · exact hN
  · exact combinedUserVariance_pos hN hF
  · exact hF

/-- Combined user-eavesdropper variance
$\Xi_{\ell,\mathrm{e}} = (\Xi_\ell^{-1} + \tilde{\Omega}_{\mathrm{e}}^{-1})^{-1}$. -/
noncomputable def xiStrongEave (OmegaN OmegaF OmegaE : ℝ) (ℓ : Fin 3) : ℝ :=
  ((xiStrong OmegaN OmegaF ℓ)⁻¹ + OmegaE⁻¹)⁻¹
theorem xiStrongEave_def (OmegaN OmegaF OmegaE : ℝ) :
    xiStrongEave OmegaN OmegaF OmegaE = fun ℓ ↦ ((xiStrong OmegaN OmegaF ℓ)⁻¹ + OmegaE⁻¹)⁻¹ :=
  rfl
@[simp, grind =] theorem xiStrongEave_apply (OmegaN OmegaF OmegaE : ℝ) (ℓ : Fin 3) :
    xiStrongEave OmegaN OmegaF OmegaE ℓ = ((xiStrong OmegaN OmegaF ℓ)⁻¹ + OmegaE⁻¹)⁻¹ := rfl

/-- Positivity of `xiStrongEave` entries when user and eavesdropper variances are positive. -/
theorem xiStrongEave_pos {OmegaN OmegaF OmegaE : ℝ} (hN : 0 < OmegaN) (hF : 0 < OmegaF)
    (hE : 0 < OmegaE) (ℓ : Fin 3) :
    0 < xiStrongEave OmegaN OmegaF OmegaE ℓ :=
  inv_pos.mpr (add_pos (inv_pos.mpr (xiStrong_pos hN hF ℓ)) (inv_pos.mpr hE))

/-- Shifted strong-user density coefficient
$\hat{A}_\ell = \frac{(-1)^{\ell+1}}{a_{\mathrm{s}} \Xi_\ell}
\exp\!\left(\frac{\sigma_\epsilon^2}{a_{\mathrm{s}} \Xi_\ell}\right)$. -/
noncomputable def hatACoeff (sigmaSq aS OmegaN OmegaF : ℝ) (ℓ : Fin 3) : ℝ :=
  ((-1 : ℝ) ^ ℓ.1 / (aS * xiStrong OmegaN OmegaF ℓ)) *
    Real.exp (sigmaSq / (aS * xiStrong OmegaN OmegaF ℓ))
theorem hatACoeff_def (sigmaSq aS OmegaN OmegaF : ℝ) : hatACoeff sigmaSq aS OmegaN OmegaF =
    fun ℓ ↦ ((-1 : ℝ) ^ ℓ.1 / (aS * xiStrong OmegaN OmegaF ℓ)) *
      Real.exp (sigmaSq / (aS * xiStrong OmegaN OmegaF ℓ)) := rfl
@[simp, grind =] theorem hatACoeff_apply (sigmaSq aS OmegaN OmegaF : ℝ) (ℓ : Fin 3) :
    hatACoeff sigmaSq aS OmegaN OmegaF ℓ = ((-1 : ℝ) ^ ℓ.1 / (aS * xiStrong OmegaN OmegaF ℓ)) *
      Real.exp (sigmaSq / (aS * xiStrong OmegaN OmegaF ℓ)) := rfl

/-- Shifted strong-user CCDF coefficient $\hat{\mathcal{A}}_\ell = a_{\mathrm{s}} \Xi_\ell
\hat{A}_\ell$. -/
noncomputable def hatCalACoeff (sigmaSq aS OmegaN OmegaF : ℝ) (ℓ : Fin 3) : ℝ :=
  aS * xiStrong OmegaN OmegaF ℓ * hatACoeff sigmaSq aS OmegaN OmegaF ℓ
theorem hatCalACoeff_def (sigmaSq aS OmegaN OmegaF : ℝ) : hatCalACoeff sigmaSq aS OmegaN OmegaF =
    fun ℓ ↦ aS * xiStrong OmegaN OmegaF ℓ * hatACoeff sigmaSq aS OmegaN OmegaF ℓ := rfl
@[simp, grind =] theorem hatCalACoeff_apply (sigmaSq aS OmegaN OmegaF : ℝ) (ℓ : Fin 3) :
    hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ =
      aS * xiStrong OmegaN OmegaF ℓ * hatACoeff sigmaSq aS OmegaN OmegaF ℓ := rfl

/-- Checked weak-user density coefficient $\check{A}_2 = \frac{1}{\Xi_2}
\exp\!\left(\frac{\sigma_\epsilon^2}{\Xi_2}\right)$. -/
noncomputable def checkACoeff2 (sigmaSq OmegaN OmegaF : ℝ) : ℝ :=
  (combinedUserVariance OmegaN OmegaF)⁻¹ * Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF)
theorem checkACoeff2_def (sigmaSq OmegaN OmegaF : ℝ) : checkACoeff2 sigmaSq OmegaN OmegaF =
    (combinedUserVariance OmegaN OmegaF)⁻¹ *
      Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF) := rfl
@[simp, grind =] theorem checkACoeff2_apply (sigmaSq OmegaN OmegaF : ℝ) :
    checkACoeff2 sigmaSq OmegaN OmegaF = (combinedUserVariance OmegaN OmegaF)⁻¹ *
      Real.exp (sigmaSq / combinedUserVariance OmegaN OmegaF) := rfl

/-- Checked weak-user CCDF coefficient $\check{\mathcal{A}}_2 = \Xi_2 \check{A}_2$. -/
noncomputable def checkCalACoeff2 (sigmaSq OmegaN OmegaF : ℝ) : ℝ :=
  combinedUserVariance OmegaN OmegaF * checkACoeff2 sigmaSq OmegaN OmegaF
theorem checkCalACoeff2_def (sigmaSq OmegaN OmegaF : ℝ) : checkCalACoeff2 sigmaSq OmegaN OmegaF =
    combinedUserVariance OmegaN OmegaF * checkACoeff2 sigmaSq OmegaN OmegaF := rfl
@[simp, grind =] theorem checkCalACoeff2_apply (sigmaSq OmegaN OmegaF : ℝ) :
    checkCalACoeff2 sigmaSq OmegaN OmegaF =
      combinedUserVariance OmegaN OmegaF * checkACoeff2 sigmaSq OmegaN OmegaF := rfl

/-- Shifted eavesdropper density coefficient $\hat{C}_{\mathrm{e}} =
\frac{1}{a_{\mathrm{s}} \tilde{\Omega}_{\mathrm{e}}}
\exp\!\left(\frac{\sigma_\epsilon^2}{a_{\mathrm{s}} \tilde{\Omega}_{\mathrm{e}}}\right)$. -/
noncomputable def hatCEave (sigmaSq aS OmegaE : ℝ) : ℝ :=
  (aS * OmegaE)⁻¹ * Real.exp (sigmaSq / (aS * OmegaE))
theorem hatCEave_def (sigmaSq aS OmegaE : ℝ) :
    hatCEave sigmaSq aS OmegaE = (aS * OmegaE)⁻¹ * Real.exp (sigmaSq / (aS * OmegaE)) := rfl
@[simp, grind =] theorem hatCEave_apply (sigmaSq aS OmegaE : ℝ) :
    hatCEave sigmaSq aS OmegaE = (aS * OmegaE)⁻¹ * Real.exp (sigmaSq / (aS * OmegaE)) := rfl

/-- Shifted eavesdropper interval-CDF coefficient $\hat{\mathscr{C}}_{\mathrm{e}} =
a_{\mathrm{s}} \tilde{\Omega}_{\mathrm{e}} \hat{C}_{\mathrm{e}}$. -/
noncomputable def hatCalCEave (sigmaSq aS OmegaE : ℝ) : ℝ :=
  aS * OmegaE * hatCEave sigmaSq aS OmegaE
theorem hatCalCEave_def (sigmaSq aS OmegaE : ℝ) :
    hatCalCEave sigmaSq aS OmegaE = aS * OmegaE * hatCEave sigmaSq aS OmegaE := rfl
@[simp, grind =] theorem hatCalCEave_apply (sigmaSq aS OmegaE : ℝ) :
    hatCalCEave sigmaSq aS OmegaE = aS * OmegaE * hatCEave sigmaSq aS OmegaE := rfl

/-- Checked eavesdropper density coefficient $\check{C}_{\mathrm{e}} =
\frac{1}{\tilde{\Omega}_{\mathrm{e}}}
\exp\!\left(\frac{\sigma_\epsilon^2}{\tilde{\Omega}_{\mathrm{e}}}\right)$. -/
noncomputable def checkCEave (sigmaSq OmegaE : ℝ) : ℝ :=
  OmegaE⁻¹ * Real.exp (sigmaSq / OmegaE)
theorem checkCEave_def (sigmaSq OmegaE : ℝ) :
    checkCEave sigmaSq OmegaE = OmegaE⁻¹ * Real.exp (sigmaSq / OmegaE) := rfl
@[simp, grind =] theorem checkCEave_apply (sigmaSq OmegaE : ℝ) :
    checkCEave sigmaSq OmegaE = OmegaE⁻¹ * Real.exp (sigmaSq / OmegaE) := rfl

/-- Checked eavesdropper interval-CDF coefficient $\check{\mathscr{C}}_{\mathrm{e}} =
\tilde{\Omega}_{\mathrm{e}} \check{C}_{\mathrm{e}}$. -/
noncomputable def checkCalCEave (sigmaSq OmegaE : ℝ) : ℝ :=
  OmegaE * checkCEave sigmaSq OmegaE
theorem checkCalCEave_def (sigmaSq OmegaE : ℝ) :
    checkCalCEave sigmaSq OmegaE = OmegaE * checkCEave sigmaSq OmegaE := rfl
@[simp, grind =] theorem checkCalCEave_apply (sigmaSq OmegaE : ℝ) :
    checkCalCEave sigmaSq OmegaE = OmegaE * checkCEave sigmaSq OmegaE := rfl

/-- Nonzero binary vectors $\Phi = \{\boldsymbol{\eta} \in \mathbb{Z}_2^M \mid
\sum_{m=1}^M \eta_m > 0\}$ indexing subsets of primary receivers. -/
abbrev PrimaryBinaryVec (M : ℕ) : Type :=
  {η : Fin M → Fin 2 // ∃ m : Fin M, η m = 1}

/-- Alternating inclusion-exclusion sign $\kappa_{\boldsymbol{\eta}} =
\prod_{m=1}^M (-1)^{\eta_m}$. -/
noncomputable def kappaSign {M : ℕ} (η : PrimaryBinaryVec M) : ℝ :=
  ∏ m : Fin M, (-1 : ℝ) ^ (η.1 m).1
theorem kappaSign_def {M : ℕ} :
    (kappaSign : PrimaryBinaryVec M → ℝ) = fun η ↦ ∏ m : Fin M, (-1 : ℝ) ^ (η.1 m).1 := rfl
@[simp, grind =] theorem kappaSign_apply {M : ℕ} (η : PrimaryBinaryVec M) :
    kappaSign η = ∏ m : Fin M, (-1 : ℝ) ^ (η.1 m).1 := rfl

/-- Primary subset inverse-variance sum $B_{\boldsymbol{\eta}} =
\sum_{m=1}^M (\eta_m / \tilde{\Omega}_m)$. -/
noncomputable def primaryRateSum {M : ℕ} (OmegaPR : Fin M → ℝ) (η : PrimaryBinaryVec M) : ℝ :=
  ∑ m : Fin M, ((η.1 m).1 : ℝ) / OmegaPR m
theorem primaryRateSum_def {M : ℕ} (OmegaPR : Fin M → ℝ) :
    primaryRateSum OmegaPR = fun η ↦ ∑ m : Fin M, ((η.1 m).1 : ℝ) / OmegaPR m := rfl
@[simp, grind =] theorem primaryRateSum_apply {M : ℕ} (OmegaPR : Fin M → ℝ)
    (η : PrimaryBinaryVec M) :
    primaryRateSum OmegaPR η = ∑ m : Fin M, ((η.1 m).1 : ℝ) / OmegaPR m := rfl

/-- Strict positivity of $B_{\boldsymbol{\eta}}$ when all primary link variances are positive. -/
theorem primaryRateSum_pos {M : ℕ} {OmegaPR : Fin M → ℝ} (hPR : ∀ m, 0 < OmegaPR m)
    (η : PrimaryBinaryVec M) :
    0 < primaryRateSum OmegaPR η := by
  obtain ⟨m₀, hm₀⟩ := η.2
  rw [primaryRateSum_apply]
  refine Finset.sum_pos' (fun m _ ↦ div_nonneg (Nat.cast_nonneg _) (hPR m).le)
    ⟨m₀, Finset.mem_univ m₀, ?_⟩
  simp [hm₀, hPR m₀]

/-- Algebraic expansion $\prod_{m=1}^M (1 - \exp(-x / \tilde{\Omega}_m)) =
1 + \sum_{\boldsymbol{\eta} \in \Phi} \kappa_{\boldsymbol{\eta}} \exp(-B_{\boldsymbol{\eta}} x)$.
-/
theorem prod_one_sub_exp_eq {M : ℕ} (OmegaPR : Fin M → ℝ) (x : ℝ) :
    (∏ m : Fin M, (1 - Real.exp (-x / OmegaPR m))) =
      1 + ∑ η : PrimaryBinaryVec M, kappaSign η * Real.exp (-primaryRateSum OmegaPR η * x) := by
  have hfactor : ∀ m : Fin M, 1 - Real.exp (-x / OmegaPR m) =
      ∑ b : Fin 2, (-1 : ℝ) ^ b.1 * Real.exp (-((b.1 : ℝ) / OmegaPR m) * x) := fun m ↦ by
    rw [Fin.sum_univ_two]; simp [sub_eq_add_neg]; ring_nf
  simp_rw [hfactor, Fintype.prod_sum, Finset.prod_mul_distrib]
  have hexp : ∀ η : Fin M → Fin 2,
      (∏ m : Fin M, Real.exp (-(((η m).1 : ℝ) / OmegaPR m) * x)) =
        Real.exp (-(∑ m : Fin M, ((η m).1 : ℝ) / OmegaPR m) * x) := fun η ↦ by
    rw [← Real.exp_sum, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
  simp_rw [hexp]
  let P : (Fin M → Fin 2) → Prop := fun η ↦ ∃ m : Fin M, η m = 1
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M → Fin 2)) P
    (fun η ↦ (∏ m : Fin M, (-1 : ℝ) ^ (η m).1) *
      Real.exp (-(∑ m : Fin M, ((η m).1 : ℝ) / OmegaPR m) * x))
  rw [← hsplit, add_comm]
  congr 1
  · have hzero : (Finset.univ.filter fun η : Fin M → Fin 2 ↦ ¬P η) = {(0 : Fin M → Fin 2)} := by
      ext η
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_exists, Finset.mem_singleton]
      refine ⟨fun h ↦ funext fun m ↦ ?_, fun h m ↦ by simp [h]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (η m).isLt with h0 | h1
      · exact Fin.ext (Nat.lt_one_iff.mp h0)
      · exact False.elim (h m (Fin.ext h1))
    simp [hzero]
  · exact Finset.sum_bij (fun (η : Fin M → Fin 2) (hη : η ∈ Finset.univ.filter P) ↦
        (⟨η, (Finset.mem_filter.mp hη).2⟩ : PrimaryBinaryVec M))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun η _ ↦ by simp only [kappaSign_apply, primaryRateSum_apply])

/-- Inclusion-exclusion identity $\sum_{\boldsymbol{\eta} \in \Phi} \kappa_{\boldsymbol{\eta}} =
-1$ for $1 \le M$. -/
theorem sum_kappaSign_eq_neg_one {M : ℕ} (hM : 1 ≤ M) :
    (∑ η : PrimaryBinaryVec M, kappaSign η) = -1 := by
  have hprod := prod_one_sub_exp_eq (fun _ : Fin M ↦ (1 : ℝ)) 0
  have hzero : (∏ _m : Fin M, (1 - Real.exp (-0 / (1 : ℝ)))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, hM⟩ : Fin M)) (by simp)
  rw [hzero] at hprod
  simp only [mul_zero, Real.exp_zero, mul_one] at hprod
  linarith

end DistributionParameters

/-! ### 2. Exact PDF, CDF, and CCDF Definitions -/

section DensityDefinitions

/-- Shifted strong-user PDF $f_{\hat{g}_{\mathrm{s}}}(x)$ supported on $(\sigma_\epsilon^2,
\infty)$. -/
noncomputable def hatStrongGainPDF (sigmaSq aS OmegaN OmegaF x : ℝ) : ℝ :=
  if sigmaSq < x then ∑ ℓ : Fin 3,
    hatACoeff sigmaSq aS OmegaN OmegaF ℓ * Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ))
  else 0
theorem hatStrongGainPDF_def (sigmaSq aS OmegaN OmegaF : ℝ) : hatStrongGainPDF sigmaSq aS OmegaN
    OmegaF = fun x ↦ if sigmaSq < x then ∑ ℓ : Fin 3, hatACoeff sigmaSq aS OmegaN OmegaF ℓ *
      Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ)) else 0 := rfl
@[simp, grind =] theorem hatStrongGainPDF_apply (sigmaSq aS OmegaN OmegaF x : ℝ) :
    hatStrongGainPDF sigmaSq aS OmegaN OmegaF x = if sigmaSq < x then ∑ ℓ : Fin 3,
      hatACoeff sigmaSq aS OmegaN OmegaF ℓ * Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ))
    else 0 := rfl

/-- Shifted strong-user CCDF $\mathcal{F}_{\hat{g}_{\mathrm{s}}}(x) =
\mathbb{P}(\hat{g}_{\mathrm{s}} > x)$. -/
noncomputable def hatStrongGainCCDF (sigmaSq aS OmegaN OmegaF x : ℝ) : ℝ :=
  if sigmaSq ≤ x then ∑ ℓ : Fin 3,
    hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ))
  else 1
theorem hatStrongGainCCDF_def (sigmaSq aS OmegaN OmegaF : ℝ) : hatStrongGainCCDF sigmaSq aS OmegaN
    OmegaF = fun x ↦ if sigmaSq ≤ x then ∑ ℓ : Fin 3, hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
      Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ)) else 1 := rfl
@[simp, grind =] theorem hatStrongGainCCDF_apply (sigmaSq aS OmegaN OmegaF x : ℝ) :
    hatStrongGainCCDF sigmaSq aS OmegaN OmegaF x = if sigmaSq ≤ x then ∑ ℓ : Fin 3,
      hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ * Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ))
    else 1 := rfl

/-- Shifted weak-user PDF $f_{\hat{g}_{\mathrm{w}}}(x)$ supported on $(\sigma_\epsilon^2,
\infty)$. -/
noncomputable def hatWeakGainPDF (sigmaSq aS OmegaN OmegaF x : ℝ) : ℝ :=
  if sigmaSq < x then
    -hatACoeff sigmaSq aS OmegaN OmegaF 1 * Real.exp (-x / (aS * xiStrong OmegaN OmegaF 1))
  else 0
theorem hatWeakGainPDF_def (sigmaSq aS OmegaN OmegaF : ℝ) : hatWeakGainPDF sigmaSq aS OmegaN
    OmegaF = fun x ↦ if sigmaSq < x then -hatACoeff sigmaSq aS OmegaN OmegaF 1 *
      Real.exp (-x / (aS * xiStrong OmegaN OmegaF 1)) else 0 := rfl
@[simp, grind =] theorem hatWeakGainPDF_apply (sigmaSq aS OmegaN OmegaF x : ℝ) :
    hatWeakGainPDF sigmaSq aS OmegaN OmegaF x = if sigmaSq < x then
      -hatACoeff sigmaSq aS OmegaN OmegaF 1 * Real.exp (-x / (aS * xiStrong OmegaN OmegaF 1))
    else 0 := rfl

/-- Shifted weak-user CCDF $\mathcal{F}_{\hat{g}_{\mathrm{w}}}(x) =
\mathbb{P}(\hat{g}_{\mathrm{w}} > x)$. -/
noncomputable def hatWeakGainCCDF (sigmaSq aS OmegaN OmegaF x : ℝ) : ℝ :=
  if sigmaSq ≤ x then
    -hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * Real.exp (-x / (aS * xiStrong OmegaN OmegaF 1))
  else 1
theorem hatWeakGainCCDF_def (sigmaSq aS OmegaN OmegaF : ℝ) : hatWeakGainCCDF sigmaSq aS OmegaN
    OmegaF = fun x ↦ if sigmaSq ≤ x then -hatCalACoeff sigmaSq aS OmegaN OmegaF 1 *
      Real.exp (-x / (aS * xiStrong OmegaN OmegaF 1)) else 1 := rfl
@[simp, grind =] theorem hatWeakGainCCDF_apply (sigmaSq aS OmegaN OmegaF x : ℝ) :
    hatWeakGainCCDF sigmaSq aS OmegaN OmegaF x = if sigmaSq ≤ x then
      -hatCalACoeff sigmaSq aS OmegaN OmegaF 1 * Real.exp (-x / (aS * xiStrong OmegaN OmegaF 1))
    else 1 := rfl

/-- Checked weak-user PDF $f_{\check{g}_{\mathrm{w}}}(x)$ supported on $(\sigma_\epsilon^2,
\infty)$. -/
noncomputable def checkWeakGainPDF (sigmaSq OmegaN OmegaF x : ℝ) : ℝ :=
  if sigmaSq < x then
    checkACoeff2 sigmaSq OmegaN OmegaF * Real.exp (-x / combinedUserVariance OmegaN OmegaF)
  else 0
theorem checkWeakGainPDF_def (sigmaSq OmegaN OmegaF : ℝ) : checkWeakGainPDF sigmaSq OmegaN OmegaF =
    fun x ↦ if sigmaSq < x then checkACoeff2 sigmaSq OmegaN OmegaF *
      Real.exp (-x / combinedUserVariance OmegaN OmegaF) else 0 := rfl
@[simp, grind =] theorem checkWeakGainPDF_apply (sigmaSq OmegaN OmegaF x : ℝ) :
    checkWeakGainPDF sigmaSq OmegaN OmegaF x = if sigmaSq < x then
      checkACoeff2 sigmaSq OmegaN OmegaF * Real.exp (-x / combinedUserVariance OmegaN OmegaF)
    else 0 := rfl

/-- Checked weak-user CCDF $\mathcal{F}_{\check{g}_{\mathrm{w}}}(x) =
\mathbb{P}(\check{g}_{\mathrm{w}} > x)$. -/
noncomputable def checkWeakGainCCDF (sigmaSq OmegaN OmegaF x : ℝ) : ℝ :=
  if sigmaSq ≤ x then
    checkCalACoeff2 sigmaSq OmegaN OmegaF * Real.exp (-x / combinedUserVariance OmegaN OmegaF)
  else 1
theorem checkWeakGainCCDF_def (sigmaSq OmegaN OmegaF : ℝ) : checkWeakGainCCDF sigmaSq OmegaN
    OmegaF = fun x ↦ if sigmaSq ≤ x then checkCalACoeff2 sigmaSq OmegaN OmegaF *
      Real.exp (-x / combinedUserVariance OmegaN OmegaF) else 1 := rfl
@[simp, grind =] theorem checkWeakGainCCDF_apply (sigmaSq OmegaN OmegaF x : ℝ) :
    checkWeakGainCCDF sigmaSq OmegaN OmegaF x = if sigmaSq ≤ x then
      checkCalACoeff2 sigmaSq OmegaN OmegaF * Real.exp (-x / combinedUserVariance OmegaN OmegaF)
    else 1 := rfl

/-- Shifted eavesdropper PDF $f_{\hat{g}_{\mathrm{e}}}(x)$ supported on $(\sigma_\epsilon^2,
\infty)$. -/
noncomputable def hatEaveGainPDF (sigmaSq aS OmegaE x : ℝ) : ℝ :=
  if sigmaSq < x then hatCEave sigmaSq aS OmegaE * Real.exp (-x / (aS * OmegaE)) else 0
theorem hatEaveGainPDF_def (sigmaSq aS OmegaE : ℝ) : hatEaveGainPDF sigmaSq aS OmegaE =
    fun x ↦ if sigmaSq < x then hatCEave sigmaSq aS OmegaE * Real.exp (-x / (aS * OmegaE))
    else 0 := rfl
@[simp, grind =] theorem hatEaveGainPDF_apply (sigmaSq aS OmegaE x : ℝ) : hatEaveGainPDF sigmaSq aS
    OmegaE x = if sigmaSq < x then hatCEave sigmaSq aS OmegaE * Real.exp (-x / (aS * OmegaE))
    else 0 := rfl

/-- Shifted eavesdropper interval CDF $\mathscr{F}_{\hat{g}_{\mathrm{e}}}(\sigma_\epsilon^2, x) =
\int_{\sigma_\epsilon^2}^x f_{\hat{g}_{\mathrm{e}}}(t)\,dt$. -/
noncomputable def hatEaveGainIntervalCDF (sigmaSq aS OmegaE x : ℝ) : ℝ :=
  if sigmaSq ≤ x then 1 - hatCalCEave sigmaSq aS OmegaE * Real.exp (-x / (aS * OmegaE)) else 0
theorem hatEaveGainIntervalCDF_def (sigmaSq aS OmegaE : ℝ) : hatEaveGainIntervalCDF sigmaSq aS
    OmegaE = fun x ↦ if sigmaSq ≤ x then
      1 - hatCalCEave sigmaSq aS OmegaE * Real.exp (-x / (aS * OmegaE)) else 0 := rfl
@[simp, grind =] theorem hatEaveGainIntervalCDF_apply (sigmaSq aS OmegaE x : ℝ) :
    hatEaveGainIntervalCDF sigmaSq aS OmegaE x = if sigmaSq ≤ x then
      1 - hatCalCEave sigmaSq aS OmegaE * Real.exp (-x / (aS * OmegaE)) else 0 := rfl

/-- Checked eavesdropper PDF $f_{\check{g}_{\mathrm{e}}}(x)$ supported on $(\sigma_\epsilon^2,
\infty)$. -/
noncomputable def checkEaveGainPDF (sigmaSq OmegaE x : ℝ) : ℝ :=
  if sigmaSq < x then checkCEave sigmaSq OmegaE * Real.exp (-x / OmegaE) else 0
theorem checkEaveGainPDF_def (sigmaSq OmegaE : ℝ) : checkEaveGainPDF sigmaSq OmegaE =
    fun x ↦ if sigmaSq < x then checkCEave sigmaSq OmegaE * Real.exp (-x / OmegaE) else 0 := rfl
@[simp, grind =] theorem checkEaveGainPDF_apply (sigmaSq OmegaE x : ℝ) : checkEaveGainPDF sigmaSq
    OmegaE x = if sigmaSq < x then checkCEave sigmaSq OmegaE * Real.exp (-x / OmegaE) else 0 := rfl

/-- Checked eavesdropper interval CDF
$\mathscr{F}_{\check{g}_{\mathrm{e}}}(\sigma_\epsilon^2, x) =
\int_{\sigma_\epsilon^2}^x f_{\check{g}_{\mathrm{e}}}(t)\,dt$. -/
noncomputable def checkEaveGainIntervalCDF (sigmaSq OmegaE x : ℝ) : ℝ :=
  if sigmaSq ≤ x then 1 - checkCalCEave sigmaSq OmegaE * Real.exp (-x / OmegaE) else 0
theorem checkEaveGainIntervalCDF_def (sigmaSq OmegaE : ℝ) : checkEaveGainIntervalCDF sigmaSq
    OmegaE = fun x ↦ if sigmaSq ≤ x then
      1 - checkCalCEave sigmaSq OmegaE * Real.exp (-x / OmegaE) else 0 := rfl
@[simp, grind =] theorem checkEaveGainIntervalCDF_apply (sigmaSq OmegaE x : ℝ) :
    checkEaveGainIntervalCDF sigmaSq OmegaE x = if sigmaSq ≤ x then
      1 - checkCalCEave sigmaSq OmegaE * Real.exp (-x / OmegaE) else 0 := rfl

/-- Primary maximum-gain PDF $f_{\tilde{g}_{\mathrm{p}}}(x)$ supported on $(0, \infty)$. -/
noncomputable def primaryMaxGainPDF {M : ℕ} (OmegaPR : Fin M → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then -∑ η : PrimaryBinaryVec M,
    kappaSign η * primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * x)
  else 0
theorem primaryMaxGainPDF_def {M : ℕ} (OmegaPR : Fin M → ℝ) : primaryMaxGainPDF OmegaPR =
    fun x ↦ if 0 < x then -∑ η : PrimaryBinaryVec M, kappaSign η * primaryRateSum OmegaPR η *
      Real.exp (-primaryRateSum OmegaPR η * x) else 0 := rfl
@[simp, grind =] theorem primaryMaxGainPDF_apply {M : ℕ} (OmegaPR : Fin M → ℝ) (x : ℝ) :
    primaryMaxGainPDF OmegaPR x = if 0 < x then -∑ η : PrimaryBinaryVec M,
      kappaSign η * primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * x)
    else 0 := rfl

/-- Primary maximum-gain CDF $F_{\tilde{g}_{\mathrm{p}}}(x) =
\mathbb{P}(\tilde{g}_{\mathrm{p}} \le x)$. -/
noncomputable def primaryMaxGainCDF {M : ℕ} (OmegaPR : Fin M → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    1 + ∑ η : PrimaryBinaryVec M, kappaSign η * Real.exp (-primaryRateSum OmegaPR η * x)
  else 0
theorem primaryMaxGainCDF_def {M : ℕ} (OmegaPR : Fin M → ℝ) : primaryMaxGainCDF OmegaPR =
    fun x ↦ if 0 ≤ x then 1 + ∑ η : PrimaryBinaryVec M,
      kappaSign η * Real.exp (-primaryRateSum OmegaPR η * x) else 0 := rfl
@[simp, grind =] theorem primaryMaxGainCDF_apply {M : ℕ} (OmegaPR : Fin M → ℝ) (x : ℝ) :
    primaryMaxGainCDF OmegaPR x = if 0 ≤ x then
      1 + ∑ η : PrimaryBinaryVec M, kappaSign η * Real.exp (-primaryRateSum OmegaPR η * x)
    else 0 := rfl

end DensityDefinitions

/-! ### 3. Density Positivity and CDF-to-Measure Bridges -/

section DensityBridges

private lemma hatCalACoeff_eq_pow_mul_exp {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) (ℓ : Fin 3) :
    hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ =
      (-1 : ℝ) ^ ℓ.1 * Real.exp (sigmaSq / (aS * xiStrong OmegaN OmegaF ℓ)) := by
  have h1 : aS ≠ 0 := haS.ne'
  have h2 : xiStrong OmegaN OmegaF ℓ ≠ 0 := (xiStrong_pos hN hF ℓ).ne'
  rw [hatCalACoeff_apply, hatACoeff_apply]
  field_simp [h1, h2]

/-- Nonnegativity of `hatStrongGainPDF` across `ℝ`. -/
theorem hatStrongGainPDF_nonneg {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) (x : ℝ) :
    0 ≤ hatStrongGainPDF sigmaSq aS OmegaN OmegaF x := by
  rw [hatStrongGainPDF_apply]
  split_ifs with hx
  · let u : ℝ := (x - sigmaSq) / aS
    have hu : 0 < u := div_pos (sub_pos.mpr hx) haS
    have hterm : ∀ (s v : ℝ), 0 < v →
        (s / (aS * v)) * Real.exp (sigmaSq / (aS * v)) * Real.exp (-x / (aS * v)) =
          s * ((aS * v)⁻¹ * Real.exp (-u / v)) := by
      intro s v hv
      rw [mul_assoc, ← Real.exp_add]
      have hden : aS * v ≠ 0 := (mul_pos haS hv).ne'
      have hexp : sigmaSq / (aS * v) + -x / (aS * v) = -u / v := by
        dsimp [u]; field_simp [hden, haS.ne', hv.ne']; ring
      rw [hexp]; ring
    have hcomb : (combinedUserVariance OmegaN OmegaF)⁻¹ = OmegaN⁻¹ + OmegaF⁻¹ :=
      inv_inv (OmegaN⁻¹ + OmegaF⁻¹)
    have hsplit : (∑ ℓ : Fin 3, hatACoeff sigmaSq aS OmegaN OmegaF ℓ *
          Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ))) =
        (aS * OmegaN)⁻¹ * Real.exp (-u / OmegaN) * (1 - Real.exp (-u / OmegaF)) +
          (aS * OmegaF)⁻¹ * Real.exp (-u / OmegaF) * (1 - Real.exp (-u / OmegaN)) := by
      rw [Fin.sum_univ_three]
      simp only [hatACoeff_apply, xiStrong_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two]
      rw [hterm 1 OmegaN hN, hterm (-1) (combinedUserVariance OmegaN OmegaF)
        (combinedUserVariance_pos hN hF), hterm ((-1 : ℝ) * (-1)) OmegaF hF]
      have hcomb_exp : Real.exp (-u / combinedUserVariance OmegaN OmegaF) =
          Real.exp (-u / OmegaN) * Real.exp (-u / OmegaF) := by
        rw [← Real.exp_add]; congr 1; rw [div_eq_mul_inv, hcomb]; ring
      have hcomb_inv : (aS * combinedUserVariance OmegaN OmegaF)⁻¹ =
          (aS * OmegaN)⁻¹ + (aS * OmegaF)⁻¹ := by
        rw [mul_inv, hcomb]; ring
      rw [hcomb_exp, hcomb_inv]; ring
    rw [hsplit]
    have hleN : Real.exp (-u / OmegaN) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hN.le)
    have hleF : Real.exp (-u / OmegaF) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hF.le)
    positivity
  · exact le_rfl

/-- Nonnegativity of `hatWeakGainPDF` across `ℝ`. -/
theorem hatWeakGainPDF_nonneg {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) (x : ℝ) :
    0 ≤ hatWeakGainPDF sigmaSq aS OmegaN OmegaF x := by
  rw [hatWeakGainPDF_apply]; split_ifs
  · have hpos := mul_pos haS (combinedUserVariance_pos hN hF)
    rw [hatACoeff_apply]
    have hxi1 : xiStrong OmegaN OmegaF 1 = combinedUserVariance OmegaN OmegaF := rfl
    rw [hxi1]; simp only [Fin.val_one, pow_one, neg_mul, neg_div, neg_neg]; positivity
  · exact le_rfl

/-- Nonnegativity of `checkWeakGainPDF` across `ℝ`. -/
theorem checkWeakGainPDF_nonneg {sigmaSq OmegaN OmegaF : ℝ}
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) (x : ℝ) :
    0 ≤ checkWeakGainPDF sigmaSq OmegaN OmegaF x := by
  rw [checkWeakGainPDF_apply]; split_ifs
  · have hpos := combinedUserVariance_pos hN hF; rw [checkACoeff2_apply]; positivity
  · exact le_rfl

/-- Nonnegativity of `hatEaveGainPDF` across `ℝ`. -/
theorem hatEaveGainPDF_nonneg {sigmaSq aS OmegaE : ℝ}
    (haS : 0 < aS) (hE : 0 < OmegaE) (x : ℝ) :
    0 ≤ hatEaveGainPDF sigmaSq aS OmegaE x := by
  rw [hatEaveGainPDF_apply]; split_ifs
  · rw [hatCEave_apply]; positivity
  · exact le_rfl

/-- Nonnegativity of `checkEaveGainPDF` across `ℝ`. -/
theorem checkEaveGainPDF_nonneg {sigmaSq OmegaE : ℝ} (hE : 0 < OmegaE) (x : ℝ) :
    0 ≤ checkEaveGainPDF sigmaSq OmegaE x := by
  rw [checkEaveGainPDF_apply]; split_ifs
  · rw [checkCEave_apply]; positivity
  · exact le_rfl

/-- Nonnegativity of `primaryMaxGainPDF` across `ℝ` when all primary variances are positive. -/
theorem primaryMaxGainPDF_nonneg {M : ℕ} {OmegaPR : Fin M → ℝ} (hPR : ∀ m, 0 < OmegaPR m) (x : ℝ) :
    0 ≤ primaryMaxGainPDF OmegaPR x := by
  rw [primaryMaxGainPDF_apply]
  split_ifs with hx
  · let F : ℝ → ℝ := fun t ↦
      1 + ∑ η : PrimaryBinaryVec M, kappaSign η * Real.exp (-primaryRateSum OmegaPR η * t)
    have hmono : MonotoneOn F (Ioi 0) := by
      intro a (ha : 0 < a) b (hb : 0 < b) hab
      change 1 + ∑ η : PrimaryBinaryVec M, kappaSign η * Real.exp (-primaryRateSum OmegaPR η * a) ≤
        1 + ∑ η : PrimaryBinaryVec M, kappaSign η * Real.exp (-primaryRateSum OmegaPR η * b)
      rw [← prod_one_sub_exp_eq, ← prod_one_sub_exp_eq]
      refine Finset.prod_le_prod₀
        (fun m _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hPR m).le)))
        (fun m _ ↦ sub_le_sub_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg hab) (hPR m).le)) 1)
    have hterm : ∀ η : PrimaryBinaryVec M,
        HasDerivAt (fun t ↦ kappaSign η * Real.exp (-primaryRateSum OmegaPR η * t))
          (-(kappaSign η * primaryRateSum OmegaPR η *
            Real.exp (-primaryRateSum OmegaPR η * x))) x := fun η ↦ by
      have hlin : HasDerivAt (fun t ↦ -primaryRateSum OmegaPR η * t)
          (-primaryRateSum OmegaPR η) x := by
        simpa using (hasDerivAt_id' x).const_mul (-primaryRateSum OmegaPR η)
      exact (hlin.exp.const_mul (kappaSign η)).congr_deriv (by ring)
    have hd : HasDerivAt F (-∑ η : PrimaryBinaryVec M,
        kappaSign η * primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * x)) x := by
      simpa [F, Finset.sum_neg_distrib] using
        (HasDerivAt.fun_sum (u := (Finset.univ : Finset (PrimaryBinaryVec M)))
          (fun η _ ↦ hterm η)).const_add (1 : ℝ)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, _⟩
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht0.le)
      (sub_nonneg.mpr (hmono hx (b := x + t) (mem_Ioi.mpr (add_pos hx ht0))
        (le_add_of_nonneg_right ht0.le)))
  · exact le_rfl

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t)) (Ioi c) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t)) (Ioi 0) := by
    have h0 := ((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))).const_mul r⁻¹
    refine h0.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, neg_mul, mul_one]
  rcases le_or_gt 0 c with hc | hc
  · exact h2.mono_set (Ioi_subset_Ioi hc)
  · rw [← Ioc_union_Ioi_eq_Ioi hc.le]
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t)) (Ioc c 0) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id')).continuousOn.integrableOn_Icc
        (a := c) (b := 0)).mono_set Ioc_subset_Icc_self
    exact integrableOn_union.mpr ⟨h1, h2⟩

private lemma integral_exp_neg_mul_Ioc {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) :
    ∫ t in Ioc a b, Real.exp (-r * t) = r⁻¹ * (Real.exp (-r * a) - Real.exp (-r * b)) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hF : ∀ t ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ -r⁻¹ * Real.exp (-r * u))
      (Real.exp (-r * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) t := by
      simpa using (hasDerivAt_id' t).const_mul (-r)
    exact (h1.exp.const_mul (-r⁻¹)).congr_deriv (by field_simp [hr.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable a b)]
  ring

private lemma setIntegral_Ioi_of_Ioc {f : ℝ → ℝ} {a x : ℝ} (hax : a ≤ x)
    (hf : IntegrableOn f (Ioi a)) (hBase : ∫ t in Ioi a, f t = 1) :
    ∫ t in Ioi x, f t = 1 - ∫ t in Ioc a x, f t := by
  have hunion := setIntegral_union
    (Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ not_lt.mpr h1.2 h2) measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hax))
  rw [Ioc_union_Ioi_eq_Ioi hax, hBase] at hunion; linarith

private lemma integrable_ite_Ioi {f : ℝ → ℝ} (c : ℝ) (hf0 : ∀ x ≤ c, f x = 0)
    (hf1 : IntegrableOn f (Ioi c)) : Integrable f := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := c), integrableOn_union]
  exact ⟨integrableOn_zero.congr_fun (fun x hx ↦ (hf0 x hx).symm) measurableSet_Iic, hf1⟩

private lemma hasLaw_withDensity_of_cdf_hasDerivAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ} {F f : ℝ → ℝ}
    (hX_meas : AEMeasurable X P) (hcdf : ∀ x : ℝ, cdf (P.map X) x = F x)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hf_zero : ∀ x ≤ c, f x = 0)
    (hf_int : IntegrableOn f (Ioi c)) (hF_nonpos : ∀ x ≤ c, F x = 0)
    (hF_Ioc : ∀ x : ℝ, c ≤ x → ∫ t in Ioc c x, f t = F x) (hF_Ioi : ∫ t in Ioi c, f t = 1) :
    HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P := by
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hf_vol : Integrable f volume := integrable_ite_Ioi c hf_zero hf_int
  have hprob_ν : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_vol (ae_of_all volume hf_nn),
      ← setIntegral_univ, ← Iic_union_Ioi (a := c),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrableOn_zero.congr_fun (fun x hx ↦ (hf_zero x hx).symm) measurableSet_Iic) hf_int,
      setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ hf_zero x hx), zero_add, hF_Ioi,
      ENNReal.ofReal_one]
  have hcdf_eq : cdf (P.map X) = cdf ν := by
    ext x
    rw [hcdf x, cdf_eq_real]
    rcases le_or_gt x c with hxc | hcx
    · rw [hF_nonpos x hxc, measureReal_def, withDensity_apply _ measurableSet_Iic,
        setLIntegral_eq_zero measurableSet_Iic (fun t ht ↦ by simp [hf_zero t (ht.trans hxc)]),
        ENNReal.toReal_zero]
    · rw [TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hf_nn) measurableSet_Iic
        hf_vol.aemeasurable.restrict, ← Iic_union_Ioc_eq_Iic hcx.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hf_vol.integrableOn
          hf_vol.integrableOn,
        setIntegral_eq_zero_of_forall_eq_zero (fun t ht ↦ hf_zero t ht), zero_add,
        hF_Ioc x hcx.le]
  exact ⟨hX_meas, Measure.eq_of_cdf (P.map X) ν hcdf_eq⟩

private lemma cdf_expMeasure_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (ProbabilityTheory.expMeasure r) x = if 0 ≤ x then 1 - Real.exp (-r * x) else 0 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr]
  split_ifs <;> ring_nf

private noncomputable def constAddMulExpPDF (r s c x : ℝ) : ℝ :=
  if s < x then (r / c) * Real.exp ((r / c) * s) * Real.exp (-(r / c) * x) else 0

private lemma measurable_ite_exp_neg_div (s a b : ℝ) :
    Measurable (fun x : ℝ ↦ if s < x then a * Real.exp (-x / b) else 0) :=
  Measurable.ite measurableSet_Ioi
    (measurable_const.mul (Real.measurable_exp.comp (measurable_id.neg.div_const b)))
    measurable_const

private lemma integrableOn_constAddMulExpPDF {r s c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (constAddMulExpPDF r s c) (Ioi s) :=
  ((integrableOn_exp_neg_mul_Ioi (div_pos hr hc) s).const_mul
    ((r / c) * Real.exp ((r / c) * s))).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      dsimp [constAddMulExpPDF]; rw [ite_eq_left (mem_Ioi.mp hx), mul_assoc])

private lemma integrable_constAddMulExpPDF {r s c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Integrable (constAddMulExpPDF r s c) :=
  integrable_ite_Ioi s (fun x hx ↦ by simp [constAddMulExpPDF, not_lt.mpr hx])
    (integrableOn_constAddMulExpPDF hr hc)

private lemma integral_constAddMulExpPDF_Ioc {r s c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {x : ℝ} (hx : s ≤ x) :
    ∫ t in Ioc s x, constAddMulExpPDF r s c t =
      1 - Real.exp ((r / c) * s) * Real.exp (-(r / c) * x) := by
  let lam : ℝ := r / c
  have hlam : 0 < lam := div_pos hr hc
  have hcongr : ∫ t in Ioc s x, constAddMulExpPDF r s c t =
      ∫ t in Ioc s x, lam * Real.exp (lam * s) * Real.exp (-lam * t) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      dsimp [constAddMulExpPDF]; rw [ite_eq_left ht.1]
  rw [hcongr, integral_const_mul, integral_exp_neg_mul_Ioc hlam hx]
  have h1 : lam * Real.exp (lam * s) * (lam⁻¹ * (Real.exp (-lam * s) - Real.exp (-lam * x))) =
      Real.exp (lam * s) * Real.exp (-lam * s) - Real.exp (lam * s) * Real.exp (-lam * x) := by
    field_simp [hlam.ne']
  rw [h1, ← Real.exp_add, show lam * s + -lam * s = 0 by ring, Real.exp_zero]

private lemma integral_constAddMulExpPDF_Ioi {r s c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {x : ℝ} (hx : s ≤ x) :
    ∫ t in Ioi x, constAddMulExpPDF r s c t =
      Real.exp ((r / c) * s) * Real.exp (-(r / c) * x) := by
  let lam : ℝ := r / c
  have hlam : 0 < lam := div_pos hr hc
  have hBase : ∫ t in Ioi s, constAddMulExpPDF r s c t = 1 := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (lam * s) * Real.exp (-lam * t)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hlam).mpr tendsto_id)).const_mul (Real.exp (lam * s))
      rw [mul_zero] at h; exact h.congr fun t ↦ by simp [neg_mul]
    have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp (lam * s) * Real.exp (-lam * t))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have htend2 : Tendsto (fun t : ℝ ↦ ∫ u in s..t, constAddMulExpPDF r s c u) atTop (𝓝 1) := by
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop s] with t ht
      rw [intervalIntegral.integral_of_le ht, integral_constAddMulExpPDF_Ioc hr hc ht]
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi s (integrableOn_constAddMulExpPDF hr hc) tendsto_id)
      htend2
  rw [setIntegral_Ioi_of_Ioc hx (integrableOn_constAddMulExpPDF hr hc) hBase,
    integral_constAddMulExpPDF_Ioc hr hc hx]
  ring

private lemma hasLaw_const_add_mul_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E Z : Ω → ℝ} {r s c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hE_nn : ∀ ω, 0 ≤ E ω) (hE : HasLaw E (ProbabilityTheory.expMeasure r) P)
    (hZ : Z = fun ω ↦ s + c * E ω) {g : ℝ → ℝ} (hg : g = constAddMulExpPDF r s c) :
    HasLaw Z (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P := by
  subst hZ hg
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  let lam : ℝ := r / c
  let F : ℝ → ℝ := fun x ↦ if s ≤ x then 1 - Real.exp (lam * s) * Real.exp (-lam * x) else 0
  have hmZ : AEMeasurable (fun ω ↦ s + c * E ω) P :=
    aemeasurable_const.add (hE.aemeasurable.const_mul c)
  have hcdf : ∀ x : ℝ, cdf (P.map fun ω ↦ s + c * E ω) x = F x := by
    intro x; rw [Measure.cdf_map P _ hmZ]
    by_cases hx : s ≤ x
    · have hset : {ω | s + c * E ω ≤ x} = E ⁻¹' Iic ((x - s) / c) := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic]
        rw [← le_sub_iff_add_le', mul_comm c, ← le_div_iff₀ hc]
      have hmr : P.real (E ⁻¹' Iic ((x - s) / c)) =
          (ProbabilityTheory.expMeasure r).real (Iic ((x - s) / c)) :=
        hE.measureReal_eq measurableSet_Iic
      change P.real {ω | s + c * E ω ≤ x} = F x
      rw [hset, hmr, ← cdf_eq_real, cdf_expMeasure_eq hr,
        ite_eq_left (div_nonneg (sub_nonneg.mpr hx) hc.le)]
      dsimp [F]; rw [ite_eq_left hx]
      congr 1; rw [← Real.exp_add]; congr 1; dsimp [lam]; field_simp [hc.ne']; ring
    · have hempty : {ω | s + c * E ω ≤ x} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        have hlt : x < s := not_le.mp hx; nlinarith [hE_nn ω]
      change P.real {ω | s + c * E ω ≤ x} = F x
      dsimp [F]; rw [hempty, measureReal_empty, ite_eq_right hx]
  refine hasLaw_withDensity_of_cdf_hasDerivAt hmZ hcdf
    (fun x ↦ by dsimp [constAddMulExpPDF]; split_ifs <;> positivity)
    (fun x hx ↦ by dsimp [constAddMulExpPDF]; rw [ite_eq_right (not_lt.mpr hx)])
    (integrableOn_constAddMulExpPDF hr hc) (fun x hx ↦ ?_)
    (fun x hx ↦ by rw [integral_constAddMulExpPDF_Ioc hr hc hx]; dsimp [F]; rw [ite_eq_left hx])
    (by
      have h := integral_constAddMulExpPDF_Ioi hr hc (le_rfl : s ≤ s)
      rw [← Real.exp_add, show r / c * s + -(r / c) * s = 0 by ring, Real.exp_zero] at h
      exact h)
  dsimp [F]; split_ifs with hle
  · rw [le_antisymm hx hle, ← Real.exp_add, show lam * s + -lam * s = 0 by ring,
      Real.exp_zero, sub_self]
  · rfl

end DensityBridges

/-! ### 4. Joint Product Independence and Marginal Laws -/

section JointLaws

private lemma aemeasurable_estGain_link {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {v : LinkIndex M → ℝ} {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) (i : LinkIndex M) :
    AEMeasurable (estGain hTilde i) P :=
  (continuous_norm.pow 2).measurable.comp_aemeasurable (hlaw i).aemeasurable

private lemma indepFun_nf_eave_primary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {v : LinkIndex M → ℝ} {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P)
    {φ_nf : ℝ → ℝ → ℝ} (hφ_nf : Measurable (fun p : ℝ × ℝ ↦ φ_nf p.1 p.2))
    {φ_e : ℝ → ℝ} (hφ_e : Measurable φ_e) :
    IndepFun
      (fun ω ↦ (φ_nf (estGain hTilde .near ω) (estGain hTilde .far ω),
        φ_e (estGain hTilde .eave ω)))
      (primaryMaxGain hM hTilde) P ∧
      IndepFun
        (fun ω ↦ φ_nf (estGain hTilde .near ω) (estGain hTilde .far ω))
        (fun ω ↦ φ_e (estGain hTilde .eave ω)) P := by
  have hg_ind := iIndepFun_estGain hind
  have hg_meas := aemeasurable_estGain_link hlaw
  let S_nf : Finset (LinkIndex M) := {.near, .far}
  let S_e : Finset (LinkIndex M) := {.eave}
  let S_nfe : Finset (LinkIndex M) := {.near, .far, .eave}
  let S_pr : Finset (LinkIndex M) := Finset.univ.image LinkIndex.primary
  have hdisj1 : Disjoint S_nf S_e := by
    rw [Finset.disjoint_iff_ne]; intro x hx y hy
    simp only [S_nf, S_e, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rw [hy] <;> exact fun h ↦ by cases h
  have hdisj2 : Disjoint S_nfe S_pr := by
    rw [Finset.disjoint_iff_ne]; intro x hx y hy
    simp only [S_nfe, S_pr, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx hy
    rcases hy with ⟨m, rfl⟩
    rcases hx with rfl | rfl | rfl <;> intro h <;> cases h
  let ψ_nf : (S_nf → ℝ) → ℝ := fun f ↦
    φ_nf (f ⟨.near, by simp [S_nf]⟩) (f ⟨.far, by simp [S_nf]⟩)
  let ψ_e : (S_e → ℝ) → ℝ := fun f ↦ φ_e (f ⟨.eave, by simp [S_e]⟩)
  let ψ_nfe : (S_nfe → ℝ) → ℝ × ℝ := fun f ↦
    (φ_nf (f ⟨.near, by simp [S_nfe]⟩) (f ⟨.far, by simp [S_nfe]⟩),
      φ_e (f ⟨.eave, by simp [S_nfe]⟩))
  let ψ_pr : (S_pr → ℝ) → ℝ := fun f ↦
    Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
      f ⟨.primary m, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  have hm_pi : ∀ (S : Finset (LinkIndex M)) (x : S), Measurable (fun f : S → ℝ ↦ f x) :=
    fun _ x ↦ measurable_pi_apply x
  have hψ_nf : Measurable ψ_nf :=
    hφ_nf.comp ((hm_pi S_nf _).prodMk (hm_pi S_nf _))
  have hψ_e : Measurable ψ_e :=
    hφ_e.comp (hm_pi S_e _)
  have hψ_nfe : Measurable ψ_nfe :=
    (hφ_nf.comp ((hm_pi S_nfe _).prodMk (hm_pi S_nfe _))).prodMk (hφ_e.comp (hm_pi S_nfe _))
  have hψ_pr : Measurable ψ_pr := by
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have heq : ψ_pr = fun f : S_pr → ℝ ↦ ⨆ m : Fin M,
        f ⟨.primary m, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩ := by
      ext f; exact Finset.sup'_univ_eq_ciSup _
    rw [heq]
    exact Measurable.iSup fun m ↦ hm_pi S_pr _
  refine ⟨(hg_ind.indepFun_finset₀ S_nfe S_pr hdisj2 hg_meas).comp hψ_nfe hψ_pr,
    (hg_ind.indepFun_finset₀ S_nf S_e hdisj1 hg_meas).comp hψ_nf hψ_e⟩

/-- Mutual independence of $(\hat{g}_{\mathrm{s}}, \hat{g}_{\mathrm{e}}, \tilde{g}_{\mathrm{p}})$.
-/
theorem indepFun_hatStrong_hatEave_primaryMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) (sigmaSq aS : ℝ) {v : LinkIndex M → ℝ}
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    IndepFun (fun ω ↦ (hatStrongGain sigmaSq aS hTilde ω, hatEaveGain sigmaSq aS hTilde ω))
      (primaryMaxGain hM hTilde) P ∧
      IndepFun (hatStrongGain sigmaSq aS hTilde) (hatEaveGain sigmaSq aS hTilde) P :=
  indepFun_nf_eave_primary hM hind hlaw
    (φ_nf := fun x y ↦ sigmaSq + aS * max x y) (by fun_prop)
    (φ_e := fun z ↦ sigmaSq + aS * z) (by fun_prop)

/-- Mutual independence of $(\check{g}_{\mathrm{w}}, \check{g}_{\mathrm{e}},
\tilde{g}_{\mathrm{p}})$. -/
theorem indepFun_checkWeak_checkEave_primaryMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) (sigmaSq : ℝ) {v : LinkIndex M → ℝ}
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    IndepFun (fun ω ↦ (checkWeakGain sigmaSq hTilde ω, checkEaveGain sigmaSq hTilde ω))
      (primaryMaxGain hM hTilde) P ∧
      IndepFun (checkWeakGain sigmaSq hTilde) (checkEaveGain sigmaSq hTilde) P :=
  indepFun_nf_eave_primary hM hind hlaw
    (φ_nf := fun x y ↦ sigmaSq + min x y) (by fun_prop)
    (φ_e := fun z ↦ sigmaSq + z) (by fun_prop)

/-- Mutual independence of $(\hat{g}_{\mathrm{w}}, \hat{g}_{\mathrm{e}}, \tilde{g}_{\mathrm{p}})$.
-/
theorem indepFun_hatWeak_hatEave_primaryMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) (sigmaSq aS : ℝ) {v : LinkIndex M → ℝ}
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    IndepFun (fun ω ↦ (hatWeakGain sigmaSq aS hTilde ω, hatEaveGain sigmaSq aS hTilde ω))
      (primaryMaxGain hM hTilde) P ∧
      IndepFun (hatWeakGain sigmaSq aS hTilde) (hatEaveGain sigmaSq aS hTilde) P :=
  indepFun_nf_eave_primary hM hind hlaw
    (φ_nf := fun x y ↦ sigmaSq + aS * min x y) (by fun_prop)
    (φ_e := fun z ↦ sigmaSq + aS * z) (by fun_prop)

/-- Measurability of `hatStrongGainPDF`. -/
theorem measurable_hatStrongGainPDF (sigmaSq aS OmegaN OmegaF : ℝ) :
    Measurable (hatStrongGainPDF sigmaSq aS OmegaN OmegaF) := by
  rw [hatStrongGainPDF_def]
  exact Measurable.ite measurableSet_Ioi (Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul (Real.measurable_exp.comp (measurable_id.neg.div_const _)))
    measurable_const

/-- Measurability of `hatWeakGainPDF`. -/
theorem measurable_hatWeakGainPDF (sigmaSq aS OmegaN OmegaF : ℝ) :
    Measurable (hatWeakGainPDF sigmaSq aS OmegaN OmegaF) :=
  hatWeakGainPDF_def sigmaSq aS OmegaN OmegaF ▸ measurable_ite_exp_neg_div _ _ _

/-- Measurability of `checkWeakGainPDF`. -/
theorem measurable_checkWeakGainPDF (sigmaSq OmegaN OmegaF : ℝ) :
    Measurable (checkWeakGainPDF sigmaSq OmegaN OmegaF) :=
  checkWeakGainPDF_def sigmaSq OmegaN OmegaF ▸ measurable_ite_exp_neg_div _ _ _

/-- Measurability of `hatEaveGainPDF`. -/
theorem measurable_hatEaveGainPDF (sigmaSq aS OmegaE : ℝ) :
    Measurable (hatEaveGainPDF sigmaSq aS OmegaE) :=
  hatEaveGainPDF_def sigmaSq aS OmegaE ▸ measurable_ite_exp_neg_div _ _ _

/-- Measurability of `checkEaveGainPDF`. -/
theorem measurable_checkEaveGainPDF (sigmaSq OmegaE : ℝ) :
    Measurable (checkEaveGainPDF sigmaSq OmegaE) :=
  checkEaveGainPDF_def sigmaSq OmegaE ▸ measurable_ite_exp_neg_div _ _ _

/-- Measurability of `primaryMaxGainPDF`. -/
theorem measurable_primaryMaxGainPDF {M : ℕ} (OmegaPR : Fin M → ℝ) :
    Measurable (primaryMaxGainPDF OmegaPR) := by
  rw [primaryMaxGainPDF_def]
  exact Measurable.ite measurableSet_Ioi (Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).neg
    measurable_const

private lemma hatWeakGainPDF_eq {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    hatWeakGainPDF sigmaSq aS OmegaN OmegaF =
      constAddMulExpPDF (combinedUserVariance OmegaN OmegaF)⁻¹ sigmaSq aS := by
  have hcomb := combinedUserVariance_pos hN hF
  ext x; rw [hatWeakGainPDF_apply, constAddMulExpPDF]; split_ifs
  · have hxi1 : xiStrong OmegaN OmegaF 1 = combinedUserVariance OmegaN OmegaF := rfl
    rw [hatACoeff_apply, hxi1]; simp only [Fin.val_one, pow_one]; field_simp [haS.ne', hcomb.ne']
  · rfl

private lemma checkWeakGainPDF_eq {sigmaSq OmegaN OmegaF : ℝ} (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    checkWeakGainPDF sigmaSq OmegaN OmegaF =
      constAddMulExpPDF (combinedUserVariance OmegaN OmegaF)⁻¹ sigmaSq 1 := by
  have hcomb := combinedUserVariance_pos hN hF
  ext x; rw [checkWeakGainPDF_apply, constAddMulExpPDF]; split_ifs
  · rw [checkACoeff2_apply]; field_simp [hcomb.ne']
  · rfl

private lemma hatEaveGainPDF_eq {sigmaSq aS OmegaE : ℝ} (haS : 0 < aS) (hE : 0 < OmegaE) :
    hatEaveGainPDF sigmaSq aS OmegaE = constAddMulExpPDF OmegaE⁻¹ sigmaSq aS := by
  ext x; rw [hatEaveGainPDF_apply, constAddMulExpPDF]; split_ifs
  · rw [hatCEave_apply]; field_simp [haS.ne', hE.ne']
  · rfl

private lemma checkEaveGainPDF_eq {sigmaSq OmegaE : ℝ} (hE : 0 < OmegaE) :
    checkEaveGainPDF sigmaSq OmegaE = constAddMulExpPDF OmegaE⁻¹ sigmaSq 1 := by
  ext x; rw [checkEaveGainPDF_apply, constAddMulExpPDF]; split_ifs
  · rw [checkCEave_apply]; field_simp [hE.ne']
  · rfl

private lemma cdf_hatStrongGain_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) (x : ℝ) :
    cdf (P.map (hatStrongGain sigmaSq aS hTilde)) x =
      1 - hatStrongGainCCDF sigmaSq aS (v .near) (v .far) x := by
  have hN := hv .near; have hF := hv .far
  have hmS : AEMeasurable (hatStrongGain sigmaSq aS hTilde) P :=
    aemeasurable_const.add (((aemeasurable_estGain_link hlaw .near).max
      (aemeasurable_estGain_link hlaw .far)).const_mul aS)
  have hind_pair : IndepFun (estGain hTilde .near) (estGain hTilde .far) P :=
    (iIndepFun_estGain hind).indepFun (fun h ↦ by cases h)
  have hlaw_n := hasLaw_estGain hv hlaw .near; have hlaw_f := hasLaw_estGain hv hlaw .far
  rw [Measure.cdf_map P _ hmS]
  by_cases hx : sigmaSq ≤ x
  · let u : ℝ := (x - sigmaSq) / aS
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx) haS.le
    have hset : hatStrongGain sigmaSq aS hTilde ⁻¹' Iic x =
        (estGain hTilde .near ⁻¹' Iic u) ∩ (estGain hTilde .far ⁻¹' Iic u) := by
      ext ω; simp only [hatStrongGain_def, mem_preimage, mem_Iic, mem_inter_iff]
      rw [← le_sub_iff_add_le', mul_comm aS, ← le_div_iff₀ haS]; exact max_le_iff
    have hind_sets := hind_pair.measure_inter_preimage_eq_mul
      (Iic u) (Iic u) measurableSet_Iic measurableSet_Iic
    rw [hset, measureReal_def, hind_sets, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, ← Measure.cdf_map P _ (aemeasurable_estGain_link hlaw .near),
      ← Measure.cdf_map P _ (aemeasurable_estGain_link hlaw .far), hlaw_n.map_eq, hlaw_f.map_eq,
      cdf_expMeasure_eq (inv_pos.mpr hN), cdf_expMeasure_eq (inv_pos.mpr hF),
      ite_eq_left hu, ite_eq_left hu, hatStrongGainCCDF_apply, ite_eq_left hx, Fin.sum_univ_three]
    simp_rw [hatCalACoeff_eq_pow_mul_exp haS hN hF]
    simp only [xiStrong_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two.neg_pow, one_pow,
      one_mul, neg_one_mul, combinedUserVariance_apply]
    have hexp : ∀ w : ℝ, 0 < w →
        Real.exp (sigmaSq / (aS * w)) * Real.exp (-x / (aS * w)) = Real.exp (-w⁻¹ * u) :=
      fun w hw ↦ by rw [← Real.exp_add]; congr 1; dsimp [u]; field_simp [haS.ne', hw.ne']; ring
    have hneg : -Real.exp (sigmaSq / (aS * ((v .near)⁻¹ + (v .far)⁻¹)⁻¹)) *
        Real.exp (-x / (aS * ((v .near)⁻¹ + (v .far)⁻¹)⁻¹)) =
        -(Real.exp (-(v .near)⁻¹ * u) * Real.exp (-(v .far)⁻¹ * u)) := by
      rw [neg_mul, hexp _ (inv_pos.mpr (add_pos (inv_pos.mpr hN) (inv_pos.mpr hF))),
        inv_inv, ← Real.exp_add]
      congr 2; ring
    rw [hexp _ hN, hexp _ hF, hneg]; ring
  · have hempty : hatStrongGain sigmaSq aS hTilde ⁻¹' Iic x = ∅ := by
      ext ω; simp only [hatStrongGain_def, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
        not_le]
      exact (not_le.mp hx).trans_le (le_add_of_nonneg_right
        (mul_nonneg haS.le (le_max_of_le_left (sq_nonneg _))))
    rw [hempty, measureReal_empty]; simp [hatStrongGainCCDF, hx]

/-- Finite-interval integral of `hatStrongGainPDF` over $(\sigma_\epsilon^2, x]$. -/
theorem integral_hatStrongGainPDF_Ioc {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) {x : ℝ} (hx : sigmaSq ≤ x) :
    ∫ t in Ioc sigmaSq x, hatStrongGainPDF sigmaSq aS OmegaN OmegaF t =
      1 - hatStrongGainCCDF sigmaSq aS OmegaN OmegaF x := by
  have hcongr : ∫ t in Ioc sigmaSq x, hatStrongGainPDF sigmaSq aS OmegaN OmegaF t =
      ∫ t in Ioc sigmaSq x, ∑ ℓ : Fin 3,
        hatACoeff sigmaSq aS OmegaN OmegaF ℓ * Real.exp (-t / (aS * xiStrong OmegaN OmegaF ℓ)) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [hatStrongGainPDF_apply, ite_eq_left ht.1]
  rw [hcongr, integral_finsetSum Finset.univ]
  · have hterm : ∀ ℓ : Fin 3,
        (∫ t in Ioc sigmaSq x,
          hatACoeff sigmaSq aS OmegaN OmegaF ℓ * Real.exp (-t / (aS * xiStrong OmegaN OmegaF ℓ))) =
        hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
          (Real.exp (-sigmaSq / (aS * xiStrong OmegaN OmegaF ℓ)) -
            Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ))) := fun ℓ ↦ by
      have hr : 0 < (aS * xiStrong OmegaN OmegaF ℓ)⁻¹ :=
        inv_pos.mpr (mul_pos haS (xiStrong_pos hN hF ℓ))
      rw [integral_const_mul]
      have heq : (∫ t in Ioc sigmaSq x, Real.exp (-t / (aS * xiStrong OmegaN OmegaF ℓ))) =
          ∫ t in Ioc sigmaSq x, Real.exp (-(aS * xiStrong OmegaN OmegaF ℓ)⁻¹ * t) :=
        setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring_nf
      rw [heq, integral_exp_neg_mul_Ioc hr hx, inv_inv, hatCalACoeff_apply]
      field_simp [haS.ne', (xiStrong_pos hN hF ℓ).ne']
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
    have hsum0 : (∑ ℓ : Fin 3, hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
        Real.exp (-sigmaSq / (aS * xiStrong OmegaN OmegaF ℓ))) = 1 := by
      rw [Fin.sum_univ_three]
      simp only [hatCalACoeff_eq_pow_mul_exp haS hN hF, xiStrong_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
        pow_one, pow_two, one_mul, neg_one_mul]
      have hz : ∀ v : ℝ, 0 < v →
          Real.exp (sigmaSq / (aS * v)) * Real.exp (-sigmaSq / (aS * v)) = 1 := fun v _ ↦ by
        rw [← Real.exp_add, show sigmaSq / (aS * v) + -sigmaSq / (aS * v) = 0 by ring,
          Real.exp_zero]
      simp only [neg_mul, one_mul, neg_neg, hz _ hN, hz _ (combinedUserVariance_pos hN hF),
        hz _ hF]
      ring
    rw [hsum0]; simp [hatStrongGainCCDF, hx]
  · intro ℓ _
    have hr : 0 < (aS * xiStrong OmegaN OmegaF ℓ)⁻¹ :=
      inv_pos.mpr (mul_pos haS (xiStrong_pos hN hF ℓ))
    exact ((integrableOn_exp_neg_mul_Ioi hr sigmaSq).mono_set Ioc_subset_Ioi_self).const_mul
      (hatACoeff sigmaSq aS OmegaN OmegaF ℓ) |>.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by ring_nf)

private lemma integrableOn_hatStrongGainPDF_Ioi {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    IntegrableOn (hatStrongGainPDF sigmaSq aS OmegaN OmegaF) (Ioi sigmaSq) := by
  have hsum : IntegrableOn (fun x ↦ ∑ ℓ : Fin 3,
      hatACoeff sigmaSq aS OmegaN OmegaF ℓ * Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ)))
      (Ioi sigmaSq) := by
    refine integrable_finsetSum Finset.univ fun ℓ _ ↦ ?_
    have hr : 0 < (aS * xiStrong OmegaN OmegaF ℓ)⁻¹ :=
      inv_pos.mpr (mul_pos haS (xiStrong_pos hN hF ℓ))
    exact ((integrableOn_exp_neg_mul_Ioi hr sigmaSq).const_mul
      (hatACoeff sigmaSq aS OmegaN OmegaF ℓ)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ by ring_nf)
  exact hsum.congr_fun (fun x hx ↦ by rw [hatStrongGainPDF_apply, ite_eq_left (mem_Ioi.mp hx)])
    measurableSet_Ioi

/-- Global Lebesgue integrability of `hatStrongGainPDF`. -/
theorem integrable_hatStrongGainPDF {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    Integrable (hatStrongGainPDF sigmaSq aS OmegaN OmegaF) :=
  integrable_ite_Ioi sigmaSq
    (fun x hx ↦ by rw [hatStrongGainPDF_apply, ite_eq_right (not_lt.mpr hx)])
    (integrableOn_hatStrongGainPDF_Ioi haS hN hF)

/-- Total integral of `hatStrongGainPDF` over $(\sigma_\epsilon^2, \infty)$ equals `1`. -/
theorem integral_hatStrongGainPDF_Ioi_base {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    ∫ t in Ioi sigmaSq, hatStrongGainPDF sigmaSq aS OmegaN OmegaF t = 1 := by
  have htend := intervalIntegral_tendsto_integral_Ioi sigmaSq
    (integrableOn_hatStrongGainPDF_Ioi haS hN hF) tendsto_id
  have htendF : Tendsto (fun x ↦ 1 - hatStrongGainCCDF sigmaSq aS OmegaN OmegaF x) atTop (𝓝 1) := by
    have hterm : ∀ ℓ : Fin 3, Tendsto (fun x : ℝ ↦ hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ *
        Real.exp (-x / (aS * xiStrong OmegaN OmegaF ℓ))) atTop (𝓝 0) := fun ℓ ↦ by
      have hr : 0 < (aS * xiStrong OmegaN OmegaF ℓ)⁻¹ :=
        inv_pos.mpr (mul_pos haS (xiStrong_pos hN hF ℓ))
      have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id)).const_mul
        (hatCalACoeff sigmaSq aS OmegaN OmegaF ℓ)
      rw [mul_zero] at h1; exact h1.congr fun x ↦ by dsimp; ring_nf
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun ℓ _ ↦ hterm ℓ
    rw [Finset.sum_const_zero] at hsum
    simpa using (tendsto_const_nhds.sub hsum).congr' (by
      filter_upwards [eventually_ge_atTop sigmaSq] with x hx; simp [hx])
  have htend' : Tendsto (fun x : ℝ ↦ ∫ t in sigmaSq..x, hatStrongGainPDF sigmaSq aS OmegaN OmegaF t)
      atTop (𝓝 1) := by
    refine htendF.congr' ?_
    filter_upwards [eventually_ge_atTop sigmaSq] with x hx
    rw [intervalIntegral.integral_of_le hx, integral_hatStrongGainPDF_Ioc haS hN hF hx]
  exact tendsto_nhds_unique htend htend'

/-- Upper-tail integral of `hatStrongGainPDF` over $(x, \infty)$ equals `hatStrongGainCCDF`. -/
theorem integral_hatStrongGainPDF_Ioi {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) {x : ℝ} (hx : sigmaSq ≤ x) :
    ∫ t in Ioi x, hatStrongGainPDF sigmaSq aS OmegaN OmegaF t =
      hatStrongGainCCDF sigmaSq aS OmegaN OmegaF x := by
  rw [setIntegral_Ioi_of_Ioc hx (integrableOn_hatStrongGainPDF_Ioi haS hN hF)
    (integral_hatStrongGainPDF_Ioi_base haS hN hF), integral_hatStrongGainPDF_Ioc haS hN hF hx]
  ring

/-- Density-weighted law `hasLaw_hatStrongGain` for $\hat{g}_{\mathrm{s}}$. -/
theorem hasLaw_hatStrongGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasLaw (hatStrongGain sigmaSq aS hTilde)
      (volume.withDensity fun x ↦
        ENNReal.ofReal (hatStrongGainPDF sigmaSq aS (v .near) (v .far) x)) P := by
  have _ : IsProbabilityMeasure P := (hlaw .near).isProbabilityMeasure
  have hN := hv .near; have hF := hv .far
  have hmS : AEMeasurable (hatStrongGain sigmaSq aS hTilde) P :=
    aemeasurable_const.add (((aemeasurable_estGain_link hlaw .near).max
      (aemeasurable_estGain_link hlaw .far)).const_mul aS)
  refine hasLaw_withDensity_of_cdf_hasDerivAt hmS (cdf_hatStrongGain_eq sigmaSq haS hv hind hlaw)
    (hatStrongGainPDF_nonneg haS hN hF)
    (fun x hx ↦ by rw [hatStrongGainPDF_apply, ite_eq_right (not_lt.mpr hx)])
    (integrableOn_hatStrongGainPDF_Ioi haS hN hF) (fun x hx ↦ ?_)
    (fun x hx ↦ integral_hatStrongGainPDF_Ioc haS hN hF hx)
    (integral_hatStrongGainPDF_Ioi_base haS hN hF)
  by_cases hle : sigmaSq ≤ x
  · rw [le_antisymm hx hle]
    simpa using (integral_hatStrongGainPDF_Ioc haS hN hF (le_rfl : sigmaSq ≤ sigmaSq)).symm
  · simp [hatStrongGainCCDF, hle]

/-- `HasPDF` instance for $\hat{g}_{\mathrm{s}}$ with respect to Lebesgue measure. -/
theorem hasPDF_hatStrongGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasPDF (hatStrongGain sigmaSq aS hTilde) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_hatStrongGainPDF sigmaSq aS
    (v .near) (v .far)).ennreal_ofReal.aemeasurable (hasLaw_hatStrongGain sigmaSq haS hv hind hlaw)

/-- Almost-everywhere Lebesgue PDF identification for $\hat{g}_{\mathrm{s}}$. -/
theorem pdf_hatStrongGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    pdf (hatStrongGain sigmaSq aS hTilde) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (hatStrongGainPDF sigmaSq aS (v .near) (v .far) x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_hatStrongGainPDF sigmaSq aS
    (v .near) (v .far)).ennreal_ofReal.aemeasurable (hasLaw_hatStrongGain sigmaSq haS hv hind hlaw)

private lemma hasLaw_weakEstGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P) (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasLaw (weakEstGain hTilde)
      (ProbabilityTheory.expMeasure (combinedUserVariance (v .near) (v .far))⁻¹) P := by
  have hind_pair : IndepFun (estGain hTilde .near) (estGain hTilde .far) P :=
    (iIndepFun_estGain hind).indepFun (fun h ↦ by cases h)
  have hmin := TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun
    (inv_pos.mpr (hv .near)) (inv_pos.mpr (hv .far)) hind_pair
    (hasLaw_estGain hv hlaw .near) (hasLaw_estGain hv hlaw .far)
  have hsum : (v .near)⁻¹ + (v .far)⁻¹ = (combinedUserVariance (v .near) (v .far))⁻¹ := by
    rw [combinedUserVariance_apply, inv_inv]
  have hfn : (fun ω ↦ min (estGain hTilde .near ω) (estGain hTilde .far ω)) =
      weakEstGain hTilde := by ext ω; rw [weakEstGain_def]
  rwa [hsum, hfn] at hmin

/-- Global Lebesgue integrability of `hatWeakGainPDF`. -/
theorem integrable_hatWeakGainPDF {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) :
    Integrable (hatWeakGainPDF sigmaSq aS OmegaN OmegaF) :=
  hatWeakGainPDF_eq haS hN hF ▸
    integrable_constAddMulExpPDF (inv_pos.mpr (combinedUserVariance_pos hN hF)) haS

/-- Upper-tail integral of `hatWeakGainPDF` over $(x, \infty)$ equals `hatWeakGainCCDF`. -/
theorem integral_hatWeakGainPDF_Ioi {sigmaSq aS OmegaN OmegaF : ℝ}
    (haS : 0 < aS) (hN : 0 < OmegaN) (hF : 0 < OmegaF) {x : ℝ} (hx : sigmaSq ≤ x) :
    ∫ t in Ioi x, hatWeakGainPDF sigmaSq aS OmegaN OmegaF t =
      hatWeakGainCCDF sigmaSq aS OmegaN OmegaF x := by
  have hcomb := combinedUserVariance_pos hN hF
  rw [hatWeakGainPDF_eq haS hN hF, integral_constAddMulExpPDF_Ioi (inv_pos.mpr hcomb) haS hx,
    hatWeakGainCCDF_apply, ite_eq_left hx, hatCalACoeff_apply, hatACoeff_apply]
  have hxi1 : xiStrong OmegaN OmegaF 1 = combinedUserVariance OmegaN OmegaF := rfl
  rw [hxi1]; simp only [Fin.val_one, pow_one]; field_simp [haS.ne', hcomb.ne']

/-- Density-weighted law `hasLaw_hatWeakGain` for $\hat{g}_{\mathrm{w}}$. -/
theorem hasLaw_hatWeakGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasLaw (hatWeakGain sigmaSq aS hTilde) (volume.withDensity fun x ↦
      ENNReal.ofReal (hatWeakGainPDF sigmaSq aS (v .near) (v .far) x)) P := by
  have _ : IsProbabilityMeasure P := (hlaw .near).isProbabilityMeasure
  exact hasLaw_const_add_mul_expMeasure
    (inv_pos.mpr (combinedUserVariance_pos (hv .near) (hv .far)))
    haS (fun _ ↦ le_min (sq_nonneg _) (sq_nonneg _)) (hasLaw_weakEstGain hv hind hlaw)
    (hatWeakGain_def sigmaSq aS hTilde) (hatWeakGainPDF_eq haS (hv .near) (hv .far))

/-- `HasPDF` instance for $\hat{g}_{\mathrm{w}}$ with respect to Lebesgue measure. -/
theorem hasPDF_hatWeakGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasPDF (hatWeakGain sigmaSq aS hTilde) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_hatWeakGainPDF sigmaSq aS
    (v .near) (v .far)).ennreal_ofReal.aemeasurable (hasLaw_hatWeakGain sigmaSq haS hv hind hlaw)

/-- Almost-everywhere Lebesgue PDF identification for $\hat{g}_{\mathrm{w}}$. -/
theorem pdf_hatWeakGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    pdf (hatWeakGain sigmaSq aS hTilde) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (hatWeakGainPDF sigmaSq aS (v .near) (v .far) x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_hatWeakGainPDF sigmaSq aS
    (v .near) (v .far)).ennreal_ofReal.aemeasurable (hasLaw_hatWeakGain sigmaSq haS hv hind hlaw)

/-- Global Lebesgue integrability of `checkWeakGainPDF`. -/
theorem integrable_checkWeakGainPDF {sigmaSq OmegaN OmegaF : ℝ}
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) : Integrable (checkWeakGainPDF sigmaSq OmegaN OmegaF) :=
  checkWeakGainPDF_eq hN hF ▸
    integrable_constAddMulExpPDF (inv_pos.mpr (combinedUserVariance_pos hN hF)) one_pos

/-- Upper-tail integral of `checkWeakGainPDF` over $(x, \infty)$ equals `checkWeakGainCCDF`. -/
theorem integral_checkWeakGainPDF_Ioi {sigmaSq OmegaN OmegaF : ℝ}
    (hN : 0 < OmegaN) (hF : 0 < OmegaF) {x : ℝ} (hx : sigmaSq ≤ x) :
    ∫ t in Ioi x, checkWeakGainPDF sigmaSq OmegaN OmegaF t =
      checkWeakGainCCDF sigmaSq OmegaN OmegaF x := by
  have hcomb := combinedUserVariance_pos hN hF
  rw [checkWeakGainPDF_eq hN hF, integral_constAddMulExpPDF_Ioi (inv_pos.mpr hcomb) one_pos hx,
    checkWeakGainCCDF_apply, ite_eq_left hx, checkCalACoeff2_apply, checkACoeff2_apply]
  field_simp [hcomb.ne']

/-- Density-weighted law `hasLaw_checkWeakGain` for $\check{g}_{\mathrm{w}}$. -/
theorem hasLaw_checkWeakGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasLaw (checkWeakGain sigmaSq hTilde) (volume.withDensity fun x ↦
      ENNReal.ofReal (checkWeakGainPDF sigmaSq (v .near) (v .far) x)) P := by
  have _ : IsProbabilityMeasure P := (hlaw .near).isProbabilityMeasure
  exact hasLaw_const_add_mul_expMeasure
    (inv_pos.mpr (combinedUserVariance_pos (hv .near) (hv .far)))
    one_pos (fun _ ↦ le_min (sq_nonneg _) (sq_nonneg _)) (hasLaw_weakEstGain hv hind hlaw)
    (show checkWeakGain sigmaSq hTilde = fun ω ↦ sigmaSq + 1 * weakEstGain hTilde ω from by
      ext ω; simp)
    (checkWeakGainPDF_eq (hv .near) (hv .far))

/-- `HasPDF` instance for $\check{g}_{\mathrm{w}}$ with respect to Lebesgue measure. -/
theorem hasPDF_checkWeakGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasPDF (checkWeakGain sigmaSq hTilde) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_checkWeakGainPDF sigmaSq
    (v .near) (v .far)).ennreal_ofReal.aemeasurable (hasLaw_checkWeakGain sigmaSq hv hind hlaw)

/-- Almost-everywhere Lebesgue PDF identification for $\check{g}_{\mathrm{w}}$. -/
theorem pdf_checkWeakGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    pdf (checkWeakGain sigmaSq hTilde) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (checkWeakGainPDF sigmaSq (v .near) (v .far) x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_checkWeakGainPDF sigmaSq
    (v .near) (v .far)).ennreal_ofReal.aemeasurable (hasLaw_checkWeakGain sigmaSq hv hind hlaw)

/-- Global Lebesgue integrability of `hatEaveGainPDF`. -/
theorem integrable_hatEaveGainPDF {sigmaSq aS OmegaE : ℝ} (haS : 0 < aS) (hE : 0 < OmegaE) :
    Integrable (hatEaveGainPDF sigmaSq aS OmegaE) :=
  hatEaveGainPDF_eq haS hE ▸ integrable_constAddMulExpPDF (inv_pos.mpr hE) haS

/-- Finite-interval integral of `hatEaveGainPDF` over $(\sigma_\epsilon^2, x]$ equals
`hatEaveGainIntervalCDF`. -/
theorem integral_hatEaveGainPDF_Ioc {sigmaSq aS OmegaE : ℝ}
    (haS : 0 < aS) (hE : 0 < OmegaE) {x : ℝ} (hx : sigmaSq ≤ x) :
    ∫ t in Ioc sigmaSq x, hatEaveGainPDF sigmaSq aS OmegaE t =
      hatEaveGainIntervalCDF sigmaSq aS OmegaE x := by
  rw [hatEaveGainPDF_eq haS hE, integral_constAddMulExpPDF_Ioc (inv_pos.mpr hE) haS hx,
    hatEaveGainIntervalCDF_apply, ite_eq_left hx, hatCalCEave_apply, hatCEave_apply]
  field_simp [haS.ne', hE.ne']

/-- Density-weighted law `hasLaw_hatEaveGain` for $\hat{g}_{\mathrm{e}}$. -/
theorem hasLaw_hatEaveGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasLaw (hatEaveGain sigmaSq aS hTilde) (volume.withDensity fun x ↦
      ENNReal.ofReal (hatEaveGainPDF sigmaSq aS (v .eave) x)) P := by
  have _ : IsProbabilityMeasure P := (hlaw .eave).isProbabilityMeasure
  exact hasLaw_const_add_mul_expMeasure (inv_pos.mpr (hv .eave)) haS (fun _ ↦ sq_nonneg _)
    (hasLaw_estGain hv hlaw .eave) (hatEaveGain_def sigmaSq aS hTilde)
    (hatEaveGainPDF_eq haS (hv .eave))

/-- `HasPDF` instance for $\hat{g}_{\mathrm{e}}$ with respect to Lebesgue measure. -/
theorem hasPDF_hatEaveGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasPDF (hatEaveGain sigmaSq aS hTilde) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_hatEaveGainPDF sigmaSq aS
    (v .eave)).ennreal_ofReal.aemeasurable (hasLaw_hatEaveGain sigmaSq haS hv hlaw)

/-- Almost-everywhere Lebesgue PDF identification for $\hat{g}_{\mathrm{e}}$. -/
theorem pdf_hatEaveGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {aS : ℝ} (haS : 0 < aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    pdf (hatEaveGain sigmaSq aS hTilde) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (hatEaveGainPDF sigmaSq aS (v .eave) x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_hatEaveGainPDF sigmaSq aS
    (v .eave)).ennreal_ofReal.aemeasurable (hasLaw_hatEaveGain sigmaSq haS hv hlaw)

/-- Global Lebesgue integrability of `checkEaveGainPDF`. -/
theorem integrable_checkEaveGainPDF {sigmaSq OmegaE : ℝ} (hE : 0 < OmegaE) :
    Integrable (checkEaveGainPDF sigmaSq OmegaE) :=
  checkEaveGainPDF_eq hE ▸ integrable_constAddMulExpPDF (inv_pos.mpr hE) one_pos

/-- Finite-interval integral of `checkEaveGainPDF` over $(\sigma_\epsilon^2, x]$ equals
`checkEaveGainIntervalCDF`. -/
theorem integral_checkEaveGainPDF_Ioc {sigmaSq OmegaE : ℝ}
    (hE : 0 < OmegaE) {x : ℝ} (hx : sigmaSq ≤ x) :
    ∫ t in Ioc sigmaSq x, checkEaveGainPDF sigmaSq OmegaE t =
      checkEaveGainIntervalCDF sigmaSq OmegaE x := by
  rw [checkEaveGainPDF_eq hE, integral_constAddMulExpPDF_Ioc (inv_pos.mpr hE) one_pos hx,
    checkEaveGainIntervalCDF_apply, ite_eq_left hx, checkCalCEave_apply, checkCEave_apply]
  field_simp [hE.ne']

/-- Density-weighted law `hasLaw_checkEaveGain` for $\check{g}_{\mathrm{e}}$. -/
theorem hasLaw_checkEaveGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasLaw (checkEaveGain sigmaSq hTilde) (volume.withDensity fun x ↦
      ENNReal.ofReal (checkEaveGainPDF sigmaSq (v .eave) x)) P := by
  have _ : IsProbabilityMeasure P := (hlaw .eave).isProbabilityMeasure
  exact hasLaw_const_add_mul_expMeasure (inv_pos.mpr (hv .eave)) one_pos (fun _ ↦ sq_nonneg _)
    (hasLaw_estGain hv hlaw .eave)
    (show checkEaveGain sigmaSq hTilde = fun ω ↦ sigmaSq + 1 * estGain hTilde .eave ω from by
      ext ω; simp)
    (checkEaveGainPDF_eq (hv .eave))

/-- `HasPDF` instance for $\check{g}_{\mathrm{e}}$ with respect to Lebesgue measure. -/
theorem hasPDF_checkEaveGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasPDF (checkEaveGain sigmaSq hTilde) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_checkEaveGainPDF sigmaSq
    (v .eave)).ennreal_ofReal.aemeasurable (hasLaw_checkEaveGain sigmaSq hv hlaw)

/-- Almost-everywhere Lebesgue PDF identification for $\check{g}_{\mathrm{e}}$. -/
theorem pdf_checkEaveGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (sigmaSq : ℝ) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    pdf (checkEaveGain sigmaSq hTilde) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (checkEaveGainPDF sigmaSq (v .eave) x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_checkEaveGainPDF sigmaSq
    (v .eave)).ennreal_ofReal.aemeasurable (hasLaw_checkEaveGain sigmaSq hv hlaw)

private lemma cdf_primaryMaxGain_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P)
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) (x : ℝ) :
    cdf (P.map (primaryMaxGain hM hTilde)) x = primaryMaxGainCDF (fun m ↦ v (.primary m)) x := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have _ : ∀ m : Fin M, IsProbabilityMeasure (ProbabilityTheory.expMeasure (v (.primary m))⁻¹) :=
    fun m ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (hv (.primary m)))
  have hpr_ind : iIndepFun (fun m : Fin M ↦ estGain hTilde (.primary m)) P :=
    (iIndepFun_estGain hind).precomp (g := LinkIndex.primary) (fun a b h ↦ by cases h; rfl)
  have hcdf_max := TauCeti.Probability.cdf_max_indep hpr_ind
    (fun m ↦ hasLaw_estGain hv hlaw (.primary m)) x
  rw [show (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦
      estGain hTilde (.primary m) ω) = primaryMaxGain hM hTilde from by
    ext ω; rw [primaryMaxGain_def]] at hcdf_max
  rw [hcdf_max, primaryMaxGainCDF_apply]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ← prod_one_sub_exp_eq]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [cdf_expMeasure_eq (inv_pos.mpr (hv (.primary m))), ite_eq_left hx, neg_inv,
      inv_mul_eq_div, div_neg, neg_div]
  · rw [ite_eq_right hx]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hM⟩ : Fin M))
      (by rw [cdf_expMeasure_eq (inv_pos.mpr (hv (.primary ⟨0, hM⟩))), ite_eq_right hx])

/-- Finite-interval integral of `primaryMaxGainPDF` over $(0, x]$ equals `primaryMaxGainCDF`. -/
theorem integral_primaryMaxGainPDF_Ioc {M : ℕ} (hM : 1 ≤ M) {OmegaPR : Fin M → ℝ}
    (hPR : ∀ m, 0 < OmegaPR m) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioc 0 x, primaryMaxGainPDF OmegaPR t = primaryMaxGainCDF OmegaPR x := by
  have hcongr : ∫ t in Ioc 0 x, primaryMaxGainPDF OmegaPR t =
      ∫ t in Ioc 0 x, -∑ η : PrimaryBinaryVec M,
        kappaSign η * primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * t) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [primaryMaxGainPDF_apply, ite_eq_left ht.1]
  rw [hcongr, integral_neg, integral_finsetSum Finset.univ]
  · have hterm : ∀ η : PrimaryBinaryVec M,
        (∫ t in Ioc 0 x,
          kappaSign η * primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * t)) =
        kappaSign η * (1 - Real.exp (-primaryRateSum OmegaPR η * x)) := fun η ↦ by
      have hB := primaryRateSum_pos hPR η
      rw [integral_const_mul, integral_exp_neg_mul_Ioc hB hx, mul_zero, Real.exp_zero]
      field_simp [hB.ne']
    simp_rw [hterm, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [primaryMaxGainCDF_apply, ite_eq_left hx, sum_kappaSign_eq_neg_one hM]; ring
  · intro η _
    exact ((integrableOn_exp_neg_mul_Ioi (primaryRateSum_pos hPR η) 0).mono_set
      Ioc_subset_Ioi_self).const_mul _

private lemma integrableOn_primaryMaxGainPDF_Ioi {M : ℕ} {OmegaPR : Fin M → ℝ}
    (hPR : ∀ m, 0 < OmegaPR m) : IntegrableOn (primaryMaxGainPDF OmegaPR) (Ioi 0) := by
  have hsum : IntegrableOn (fun x ↦ -∑ η : PrimaryBinaryVec M,
      kappaSign η * primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * x))
      (Ioi 0) :=
    Integrable.neg (integrable_finsetSum Finset.univ fun η _ ↦
      (integrableOn_exp_neg_mul_Ioi (primaryRateSum_pos hPR η) 0).const_mul
        (kappaSign η * primaryRateSum OmegaPR η))
  exact hsum.congr_fun
    (fun x hx ↦ by rw [primaryMaxGainPDF_apply, ite_eq_left (mem_Ioi.mp hx)]) measurableSet_Ioi

/-- Global Lebesgue integrability of `primaryMaxGainPDF`. -/
theorem integrable_primaryMaxGainPDF {M : ℕ} {OmegaPR : Fin M → ℝ} (hPR : ∀ m, 0 < OmegaPR m) :
    Integrable (primaryMaxGainPDF OmegaPR) :=
  integrable_ite_Ioi 0
    (fun x hx ↦ by rw [primaryMaxGainPDF_apply, ite_eq_right (not_lt.mpr hx)])
    (integrableOn_primaryMaxGainPDF_Ioi hPR)

/-- Total integral of `primaryMaxGainPDF` over $(0, \infty)$ equals `1`. -/
theorem integral_primaryMaxGainPDF_Ioi {M : ℕ} (hM : 1 ≤ M) {OmegaPR : Fin M → ℝ}
    (hPR : ∀ m, 0 < OmegaPR m) : ∫ t in Ioi 0, primaryMaxGainPDF OmegaPR t = 1 := by
  have htendF : Tendsto (primaryMaxGainCDF OmegaPR) atTop (𝓝 1) := by
    have hterm : ∀ η : PrimaryBinaryVec M,
        Tendsto (fun x : ℝ ↦ kappaSign η * Real.exp (-primaryRateSum OmegaPR η * x))
          atTop (𝓝 0) := fun η ↦ by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos
        (primaryRateSum_pos hPR η)).mpr tendsto_id)).const_mul (kappaSign η)
      rw [mul_zero] at h; exact h.congr fun x ↦ by dsimp; ring_nf
    have hsum := tendsto_finsetSum (Finset.univ : Finset (PrimaryBinaryVec M)) fun η _ ↦ hterm η
    rw [Finset.sum_const_zero] at hsum
    simpa using (tendsto_const_nhds.add hsum).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [primaryMaxGainCDF_apply, ite_eq_left hx])
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_primaryMaxGainPDF_Ioi hPR) tendsto_id)
    (htendF.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change primaryMaxGainCDF OmegaPR x = ∫ t in (0 : ℝ)..x, primaryMaxGainPDF OmegaPR t
  rw [intervalIntegral.integral_of_le hx, integral_primaryMaxGainPDF_Ioc hM hPR hx]

/-- Density-weighted law `hasLaw_primaryMaxGain` for $\tilde{g}_{\mathrm{p}}$. -/
theorem hasLaw_primaryMaxGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P) (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasLaw (primaryMaxGain hM hTilde) (volume.withDensity fun x ↦
      ENNReal.ofReal (primaryMaxGainPDF (fun m ↦ v (.primary m)) x)) P := by
  have _ : IsProbabilityMeasure P := (hlaw .near).isProbabilityMeasure
  let OmegaPR : Fin M → ℝ := fun m ↦ v (.primary m)
  have hPR : ∀ m, 0 < OmegaPR m := fun m ↦ hv (.primary m)
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hm_pr : AEMeasurable (primaryMaxGain hM hTilde) P := by
    have heq : primaryMaxGain hM hTilde = fun ω ↦ ⨆ m : Fin M, estGain hTilde (.primary m) ω := by
      ext ω; rw [primaryMaxGain_def]; exact Finset.sup'_univ_eq_ciSup _
    rw [heq]; exact AEMeasurable.iSup fun m ↦ aemeasurable_estGain_link hlaw (.primary m)
  refine hasLaw_withDensity_of_cdf_hasDerivAt hm_pr
    (cdf_primaryMaxGain_eq hM hv hind hlaw) (primaryMaxGainPDF_nonneg hPR)
    (fun x hx ↦ by rw [primaryMaxGainPDF_apply, ite_eq_right (not_lt.mpr hx)])
    (integrableOn_primaryMaxGainPDF_Ioi hPR) (fun x hx ↦ ?_)
    (fun x hx ↦ integral_primaryMaxGainPDF_Ioc hM hPR hx) (integral_primaryMaxGainPDF_Ioi hM hPR)
  by_cases hle : 0 ≤ x
  · rw [le_antisymm hx hle, primaryMaxGainCDF_apply, ite_eq_left le_rfl]
    simp only [mul_zero, Real.exp_zero, mul_one]; linarith [sum_kappaSign_eq_neg_one hM]
  · rw [primaryMaxGainCDF_apply, ite_eq_right hle]

/-- `HasPDF` instance for $\tilde{g}_{\mathrm{p}}$ with respect to Lebesgue measure. -/
theorem hasPDF_primaryMaxGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P) (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    HasPDF (primaryMaxGain hM hTilde) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_primaryMaxGainPDF fun m ↦ v (.primary m)).ennreal_ofReal.aemeasurable
    (hasLaw_primaryMaxGain hM hv hind hlaw)

/-- Almost-everywhere Lebesgue PDF identification for $\tilde{g}_{\mathrm{p}}$. -/
theorem pdf_primaryMaxGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (hM : 1 ≤ M) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hind : iIndepFun hTilde P) (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    pdf (primaryMaxGain hM hTilde) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (primaryMaxGainPDF (fun m ↦ v (.primary m)) x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_primaryMaxGainPDF fun m ↦ v (.primary m)).ennreal_ofReal.aemeasurable
    (hasLaw_primaryMaxGain hM hv hind hlaw)

end JointLaws
end Papers.arxiv_2105_07398
