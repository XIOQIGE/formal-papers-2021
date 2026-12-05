module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2102_03262.GammaLogMoments
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic

/-!
# Exponential Power Score-Derivative Fisher Information Elements

This module formalizes Appendix C of Mehmet Niyazi Çankaya, *On the estimating equations and
objective functions for parameters of exponential power distribution: Application for disorder*
(`arXiv:2102.03262v1`, Section 5 lines 270–288 and Appendix C lines 468–565), deriving closed-form
elements of the score-derivative Fisher information matrices for `generalizedNormalPDFReal`.

## Main declarations

* `Papers.«arxiv-2102.03262».epParamSignedScore`, `epSignedScoreDerivMu`,
  `epSignedScoreDerivSigma`, `epSignedScoreDerivAlpha`, `epScoreDerivVec`,
  `hasDerivAt_epParamSignedScore_mu`, `hasDerivAt_epParamSignedScore_sigma`,
  `hasDerivAt_epParamSignedScore_alpha`.
* `Papers.«arxiv-2102.03262».epCombinedFisherMuMu`, `epCombinedFisherMuSigma`,
  `epCombinedFisherSigmaSigma`, `epCombinedFisherMuMu_eq`, `epCombinedFisherMuSigma_eq`,
  `epCombinedFisherMuSigma_eq_zero_of_symm`, `epCombinedFisherSigmaSigma_eq`,
  `epCombinedFisherMuMu_pos`, `epCombinedFisherSigmaSigma_pos`, `epHuberCombinedFisherMuMu_eq`,
  `epHuberCombinedFisherMuSigma_eq`, `epHuberCombinedFisherSigmaSigma_eq`.
* `Papers.«arxiv-2102.03262».epQScoreFisherIntegrand`, `epQScoreFisherMatrix`,
  `integrable_epQScoreFisherIntegrand`, `integral_epQScoreFisher_mu_mu`,
  `integral_epQScoreFisher_mu_sigma`, `integral_epQScoreFisher_mu_alpha`,
  `integral_epQScoreFisher_sigma_mu`, `integral_epQScoreFisher_sigma_sigma`,
  `integral_epQScoreFisher_sigma_alpha`, `integral_epQScoreFisher_alpha_mu`,
  `integral_epQScoreFisher_alpha_sigma`, `integral_epQScoreFisher_alpha_alpha`,
  `epQScoreFisher_alpha_mu_eq_sigma_mu`, `epQScoreFisher_alpha_sigma_eq_sigma_alpha`,
  `epQScoreFisher_q_one_specialization`.

## Source correspondence

All references are to `EEq.tex` (`arXiv:2102.03262v1`):
* Section 5 (`\label{FisherEEs}`, lines 270–288) and Appendix C (`\label{musigmaalphaF}`,
  lines 468–477): `epParamSignedScore` and `hasDerivAt_epParamSignedScore_*`.
* Appendix C.1 (`\label{musigmaalphaFS}`, Eqs. `\eqref{Esmsm}`–`\eqref{Esgsg}`, lines 478–507):
  `epCombinedFisher*_eq`, `epCombinedFisher*_pos`, `epHuberCombinedFisher*_eq`.
* Appendix C.2 (`\label{musigmaalphaFlogq}`, Eqs. `\eqref{Esmsmq}`–`\eqref{Esalalq}`,
  lines 508–565): `integral_epQScoreFisher_*` and `epQScoreFisher_q_one_specialization`.

## Formalization notes

Three typographical slips in Appendix C of `arXiv:2102.03262v1` are repaired:
1. **Appendix C.1, Eq. `\eqref{Esmsg}` (line 497)**: the central-region $\gamma(\cdot,\cdot)$ shape
   argument is printed as $2 - 3/\alpha_2$ instead of $2 - 2/\alpha_2$ (matching
   $(2\alpha_j - 2)/\alpha_2$ in the outer-tail $\Gamma(\cdot,\cdot)$ terms on line 496).
2. **Appendix C.2, Eq. `\eqref{Esmsmq}` (line 523)**: inside $\alpha(\cdots)$, the constant is
   printed as $+2$ rather than $-2$, i.e., $\alpha(2 + 2\sigma(1 - q) + q)$ instead of
   $\alpha(-2 + 2\sigma(1 - q) + q)$ (at $q = 1$, $+2$ makes $E_{\mu\mu} < 0$ for $\alpha > 3/2$).
3. **Appendix C.2, Eq. `\eqref{Esalsgq}` (line 552)**: the digamma term is printed with a plus sign
   $+\psi^{(0)}(2 - 1/\alpha)$ instead of $-\psi^{(0)}(2 - 1/\alpha)$ ($E_{\alpha\sigma} =
   E_{\sigma\alpha}$ in Eq. `\eqref{Essgalq}`).
-/

public section

open Filter MeasureTheory Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2102_03262

/-! ### 1. Parametric Signed EP Score and Exact Partial Derivatives -/

section ScoreDerivatives

/-- Parametric signed score $S(x; \mu, \sigma, \alpha) =
\alpha (|x - \mu| / \sigma)^{\alpha - 1} \mathrm{sign}(x - \mu)$ (lines 274, 287). -/
noncomputable def epParamSignedScore (μ σ α x : ℝ) : ℝ :=
  α * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)

theorem epParamSignedScore_def :
    epParamSignedScore = fun μ σ α x : ℝ ↦
      α * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ) := by rfl

@[simp, grind =] theorem epParamSignedScore_apply (μ σ α x : ℝ) :
    epParamSignedScore μ σ α x = α * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ) := by rfl

/-- Partial derivative $\partial_\mu S = -(\alpha(\alpha - 1)/\sigma)(|x - \mu|/\sigma)^{\alpha-2}$
away from $x = \mu$. -/
noncomputable def epSignedScoreDerivMu (μ σ α x : ℝ) : ℝ :=
  -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2)

theorem epSignedScoreDerivMu_def :
    epSignedScoreDerivMu = fun μ σ α x : ℝ ↦
      -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2) := by rfl

@[simp, grind =] theorem epSignedScoreDerivMu_apply (μ σ α x : ℝ) :
    epSignedScoreDerivMu μ σ α x = -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2) := by rfl

/-- Partial derivative $\partial_\sigma S =
-(\alpha(\alpha - 1)/\sigma)(|x - \mu|/\sigma)^{\alpha - 1} \mathrm{sign}(x - \mu)$ away from
$x = \mu$. -/
noncomputable def epSignedScoreDerivSigma (μ σ α x : ℝ) : ℝ :=
  -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)

theorem epSignedScoreDerivSigma_def :
    epSignedScoreDerivSigma = fun μ σ α x : ℝ ↦
      -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ) := by rfl

@[simp, grind =] theorem epSignedScoreDerivSigma_apply (μ σ α x : ℝ) :
    epSignedScoreDerivSigma μ σ α x =
      -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ) := by rfl

/-- Partial derivative $\partial_\alpha S$ of `epParamSignedScore` away from $x = \mu$. -/
noncomputable def epSignedScoreDerivAlpha (μ σ α x : ℝ) : ℝ :=
  ((|x - μ| / σ) ^ (α - 1) + α * (|x - μ| / σ) ^ (α - 1) * Real.log (|x - μ| / σ)) *
    Real.sign (x - μ)

theorem epSignedScoreDerivAlpha_def :
    epSignedScoreDerivAlpha = fun μ σ α x : ℝ ↦
      ((|x - μ| / σ) ^ (α - 1) + α * (|x - μ| / σ) ^ (α - 1) * Real.log (|x - μ| / σ)) *
        Real.sign (x - μ) := by rfl

@[simp, grind =] theorem epSignedScoreDerivAlpha_apply (μ σ α x : ℝ) :
    epSignedScoreDerivAlpha μ σ α x =
      ((|x - μ| / σ) ^ (α - 1) + α * (|x - μ| / σ) ^ (α - 1) * Real.log (|x - μ| / σ)) *
        Real.sign (x - μ) := by rfl

/-- Partial-derivative vector $(\partial_\mu S, \partial_\sigma S, \partial_\alpha S)$ indexed by
`Fin 3` for Section 5 (Eq. `\eqref{derivSFisherq}`) and Appendix C.2. -/
noncomputable def epScoreDerivVec (μ σ α x : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then epSignedScoreDerivMu μ σ α x
  else if i = 1 then epSignedScoreDerivSigma μ σ α x
  else epSignedScoreDerivAlpha μ σ α x

theorem epScoreDerivVec_def (μ σ α x : ℝ) (i : Fin 3) :
    epScoreDerivVec μ σ α x i =
      if i = 0 then epSignedScoreDerivMu μ σ α x
      else if i = 1 then epSignedScoreDerivSigma μ σ α x
      else epSignedScoreDerivAlpha μ σ α x := by rfl

@[simp] theorem epScoreDerivVec_zero (μ σ α x : ℝ) :
    epScoreDerivVec μ σ α x 0 = epSignedScoreDerivMu μ σ α x := by rfl

@[simp] theorem epScoreDerivVec_one (μ σ α x : ℝ) :
    epScoreDerivVec μ σ α x 1 = epSignedScoreDerivSigma μ σ α x := by rfl

@[simp] theorem epScoreDerivVec_two (μ σ α x : ℝ) :
    epScoreDerivVec μ σ α x 2 = epSignedScoreDerivAlpha μ σ α x := by rfl

/-- Exact $\mu$-derivative of `epParamSignedScore` for $\sigma > 0$ and $x \ne \mu$. -/
theorem hasDerivAt_epParamSignedScore_mu {μ σ x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) (α : ℝ) :
    HasDerivAt (fun u : ℝ ↦ epParamSignedScore u σ α x) (epSignedScoreDerivMu μ σ α x) μ := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hpos : 0 < (μ - x) / σ := div_pos (sub_pos.mpr hlt) hσ
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - x) / σ) (1 / σ) μ := by
      simpa using ((hasDerivAt_id μ).sub_const x).div_const σ
    have hd : HasDerivAt (fun u : ℝ ↦ -(α * ((u - x) / σ) ^ (α - 1)))
        (epSignedScoreDerivMu μ σ α x) μ := by
      convert ((hlin.rpow_const (p := α - 1) (Or.inl hpos.ne')).const_mul α).neg using 1
      rw [epSignedScoreDerivMu_apply, abs_of_neg (sub_neg.mpr hlt), neg_sub,
        show α - 1 - 1 = α - 2 by ring]; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hlt] with u hu
    rw [epParamSignedScore_apply, abs_of_neg (sub_neg.mpr hu), neg_sub,
      Real.sign_of_neg (sub_neg.mpr hu)]; ring
  · have hpos : 0 < (x - μ) / σ := div_pos (sub_pos.mpr hgt) hσ
    have hlin : HasDerivAt (fun u : ℝ ↦ (x - u) / σ) (-1 / σ) μ := by
      simpa [neg_div] using ((hasDerivAt_const μ x).sub (hasDerivAt_id μ)).div_const σ
    have hd : HasDerivAt (fun u : ℝ ↦ α * ((x - u) / σ) ^ (α - 1))
        (epSignedScoreDerivMu μ σ α x) μ := by
      convert (hlin.rpow_const (p := α - 1) (Or.inl hpos.ne')).const_mul α using 1
      rw [epSignedScoreDerivMu_apply, abs_of_pos (sub_pos.mpr hgt),
        show α - 1 - 1 = α - 2 by ring]; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hgt] with u hu
    rw [epParamSignedScore_apply, abs_of_pos (sub_pos.mpr hu),
      Real.sign_of_pos (sub_pos.mpr hu), mul_one]

/-- Exact $\sigma$-derivative of `epParamSignedScore` for $\sigma > 0$ and $x \ne \mu$. -/
theorem hasDerivAt_epParamSignedScore_sigma {μ σ x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) (α : ℝ) :
    HasDerivAt (fun s : ℝ ↦ epParamSignedScore μ s α x) (epSignedScoreDerivSigma μ σ α x) σ := by
  simp_rw [epParamSignedScore_apply]
  have hy : 0 < |x - μ| / σ := div_pos (abs_sub_pos.mpr hx) hσ
  have hdiv : HasDerivAt (fun s : ℝ ↦ |x - μ| / s) (-((|x - μ| / σ) / σ)) σ := by
    have h0 := (hasDerivAt_const σ |x - μ|).fun_div (hasDerivAt_id σ) hσ.ne'
    have hval : -((|x - μ| / σ) / σ) = (0 * id σ - |x - μ| * 1) / id σ ^ 2 := by
      simp only [id_eq]; field_simp [hσ.ne']; ring
    exact hval ▸ h0
  have hrp := ((hdiv.rpow_const (p := α - 1) (Or.inl hy.ne')).const_mul α).mul_const
    (Real.sign (x - μ))
  have hpow : (|x - μ| / σ) * (|x - μ| / σ) ^ (α - 1 - 1) = (|x - μ| / σ) ^ (α - 1) := by
    conv_rhs => rw [show α - 1 = 1 + (α - 1 - 1) by ring, Real.rpow_add hy, Real.rpow_one]
  have hval : epSignedScoreDerivSigma μ σ α x =
      α * (-((|x - μ| / σ) / σ) * (α - 1) * (|x - μ| / σ) ^ (α - 1 - 1)) *
        Real.sign (x - μ) := by rw [epSignedScoreDerivSigma_apply, ← hpow]; ring
  exact hval ▸ hrp

/-- Exact $\alpha$-derivative of `epParamSignedScore` for $\sigma > 0$ and $x \ne \mu$. -/
theorem hasDerivAt_epParamSignedScore_alpha {μ σ x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) (α : ℝ) :
    HasDerivAt (fun a : ℝ ↦ epParamSignedScore μ σ a x) (epSignedScoreDerivAlpha μ σ α x) α := by
  simp_rw [epParamSignedScore_apply]
  have hy : 0 < |x - μ| / σ := div_pos (abs_sub_pos.mpr hx) hσ
  have hpow : HasDerivAt (fun a : ℝ ↦ (|x - μ| / σ) ^ (a - 1))
      (Real.log (|x - μ| / σ) * 1 * (|x - μ| / σ) ^ (α - 1)) α :=
    ((hasDerivAt_id α).sub_const 1).const_rpow hy
  have hmul := ((hasDerivAt_id α).fun_mul hpow).mul_const (Real.sign (x - μ))
  have hval : epSignedScoreDerivAlpha μ σ α x =
      (1 * (|x - μ| / σ) ^ (α - 1) +
        id α * (Real.log (|x - μ| / σ) * 1 * (|x - μ| / σ) ^ (α - 1))) *
        Real.sign (x - μ) := by rw [epSignedScoreDerivAlpha_apply, id_eq]; ring
  exact hval ▸ hmul

end ScoreDerivatives

/-! ### 2. Appendix C.1: Combined Score $S^*$ and $S^{*H}$ Fisher Matrix Elements -/

section AppendixC1

private lemma ae_ne_mu (μ : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ μ := by
  rw [ae_iff, show {x : ℝ | ¬x ≠ μ} = ({μ} : Set ℝ) by ext x; simp]
  exact measure_singleton μ

private lemma ep_sign_sq {μ x : ℝ} (hx : x ≠ μ) : Real.sign (x - μ) ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero (x - μ) (sub_ne_zero.mpr hx) with h | h <;> simp [h]

private lemma ep_rpow_combine {μ σ x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) (a b : ℝ) :
    (|x - μ| / σ) ^ a * (|x - μ| / σ) ^ b = (|x - μ| / σ) ^ (a + b) :=
  (Real.rpow_add (div_pos (abs_sub_pos.mpr hx) hσ) a b).symm

private lemma rpow_sq_of_pos {y p : ℝ} (hy : 0 < y) : (y ^ p) ^ 2 = y ^ (2 * p) := by
  rw [sq, ← Real.rpow_add hy, two_mul]

private lemma setIntegral_Icc_split {μ k t : ℝ} (hk : 0 < k) (ht : 0 < t) {f : ℝ → ℝ}
    (hfL : IntegrableOn f (Ioo (μ - k) μ)) (hfR : IntegrableOn f (Ioo μ (μ + t))) :
    ∫ x in Icc (μ - k) (μ + t), f x =
      (∫ x in Ioo (μ - k) μ, f x) + ∫ x in Ioo μ (μ + t), f x := by
  have hdisj : Disjoint (Ioo (μ - k) μ) (Ioo μ (μ + t)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  have hunion_eq : Ioo (μ - k) μ ∪ Ioo μ (μ + t) = Ioo (μ - k) (μ + t) \ {μ} := by
    ext x; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨⟨h1, h2.trans (by linarith)⟩, h2.ne⟩,
      ⟨⟨(by linarith : μ - k < μ).trans h1, h2⟩, h1.ne'⟩],
      fun ⟨⟨h1, h2⟩, hne⟩ ↦
        (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h, h2⟩)⟩
  have hae : Ioo (μ - k) μ ∪ Ioo μ (μ + t) =ᵐ[volume] Icc (μ - k) (μ + t) := by
    rw [hunion_eq]; exact (sdiff_null_ae_eq_self (measure_singleton μ)).trans Ioo_ae_eq_Icc
  rw [← setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioo hfL hfR]

private lemma pdf_eq_scale_exp {μ σ α₂ x : ℝ} (hσ : 0 < σ) (hα₂ : 0 < α₂) :
    generalizedNormalPDFReal μ σ α₂ x =
      (α₂ / (2 * σ * Real.Gamma α₂⁻¹)) * Real.exp (-(|x - μ| / σ) ^ α₂) := by
  rw [generalizedNormalPDFReal_of_pos hσ hα₂, abs_div, abs_of_pos hσ]

private lemma combined_three_region_eval (μ σ α₁ α₂ α₃ k t c₁ c₃ sgnL d : ℝ)
    (hσ : 0 < σ) (hα₂ : 0 < α₂) (hk : 0 < k) (ht : 0 < t) (hd : -1 < 2 * α₂ - d)
    {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ∀ x ∈ Iio (μ - k), g₁ x = c₁ * sgnL * (((α₁ ^ 2 - α₁) ^ 2 / σ ^ 2) *
      (|x - μ| / σ) ^ (2 * α₁ - d) * generalizedNormalPDFReal μ σ α₂ x))
    (hg₂ : ∀ x : ℝ, x ≠ μ → g₂ x = (if x < μ then sgnL else 1) * (((α₂ ^ 2 - α₂) ^ 2 / σ ^ 2) *
      (|x - μ| / σ) ^ (2 * α₂ - d) * generalizedNormalPDFReal μ σ α₂ x))
    (hg₃ : ∀ x ∈ Ioi (μ + t), g₃ x = c₃ * (((α₃ ^ 2 - α₃) ^ 2 / σ ^ 2) *
      (|x - μ| / σ) ^ (2 * α₃ - d) * generalizedNormalPDFReal μ σ α₂ x)) :
    (∫ x in Iio (μ - k), g₁ x) + (∫ x in Icc (μ - k) (μ + t), g₂ x) +
      (∫ x in Ioi (μ + t), g₃ x) =
    (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
      (c₁ * sgnL * (α₁ ^ 2 - α₁) ^ 2 *
          Real.upperIncompleteGamma ((2 * α₁ - d + 1) / α₂) ((k / σ) ^ α₂) +
        c₃ * (α₃ ^ 2 - α₃) ^ 2 *
          Real.upperIncompleteGamma ((2 * α₃ - d + 1) / α₂) ((t / σ) ^ α₂) +
        (α₂ ^ 2 - α₂) ^ 2 *
          (sgnL * TauCeti.lowerIncompleteGamma (2 - (d - 1) / α₂) ((k / σ) ^ α₂) +
            TauCeti.lowerIncompleteGamma (2 - (d - 1) / α₂) ((t / σ) ^ α₂))) := by
  set C₂ : ℝ := α₂ / (2 * σ * Real.Gamma α₂⁻¹)
  let w : ℝ → ℝ → ℝ := fun α x ↦
    ((α ^ 2 - α) ^ 2 / σ ^ 2) * (|x - μ| / σ) ^ (2 * α - d) * generalizedNormalPDFReal μ σ α₂ x
  rw [setIntegral_congr_fun measurableSet_Iio hg₁,
    setIntegral_congr_ae measurableSet_Icc ((ae_ne_mu μ).mono fun x hne _ ↦ hg₂ x hne),
    setIntegral_congr_fun measurableSet_Ioi hg₃]
  have hI1 : ∫ x in Iio (μ - k), c₁ * sgnL * w α₁ x =
      (c₁ * sgnL * ((α₁ ^ 2 - α₁) ^ 2 / σ ^ 2) * C₂) *
        ((σ / α₂) * Real.upperIncompleteGamma ((2 * α₁ - d + 1) / α₂) ((k / σ) ^ α₂)) := by
    rw [setIntegral_congr_fun measurableSet_Iio (g := fun x ↦
        (c₁ * sgnL * ((α₁ ^ 2 - α₁) ^ 2 / σ ^ 2) * C₂) *
          ((|x - μ| / σ) ^ (2 * α₁ - d) * Real.exp (-(|x - μ| / σ) ^ α₂)))
        (fun x _ ↦ by dsimp [w, C₂]; rw [pdf_eq_scale_exp hσ hα₂]; ring),
      integral_const_mul, integral_abs_sub_div_rpow_mul_exp_neg_rpow_Iio hσ hα₂ hk (2 * α₁ - d)]
  have hI3 : ∫ x in Ioi (μ + t), c₃ * w α₃ x =
      (c₃ * ((α₃ ^ 2 - α₃) ^ 2 / σ ^ 2) * C₂) *
        ((σ / α₂) * Real.upperIncompleteGamma ((2 * α₃ - d + 1) / α₂) ((t / σ) ^ α₂)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦
        (c₃ * ((α₃ ^ 2 - α₃) ^ 2 / σ ^ 2) * C₂) *
          (((x - μ) / σ) ^ (2 * α₃ - d) * Real.exp (-((x - μ) / σ) ^ α₂)))
        (fun x hx ↦ by
          dsimp [w, C₂]
          rw [pdf_eq_scale_exp hσ hα₂, abs_of_pos (by linarith [mem_Ioi.mp hx] : 0 < x - μ)]; ring),
      integral_const_mul, integral_rpow_sub_div_mul_exp_neg_rpow_Ioi hσ hα₂ ht (2 * α₃ - d)]
  have hint2L : IntegrableOn (fun x : ℝ ↦ (if x < μ then sgnL else 1) * w α₂ x)
      (Ioo (μ - k) μ) :=
    IntegrableOn.congr_fun
      ((integrableOn_abs_sub_div_rpow_mul_exp_neg_rpow_Ioo_left (μ := μ) hσ hα₂ k hd).const_mul
        (sgnL * ((α₂ ^ 2 - α₂) ^ 2 / σ ^ 2) * C₂))
      (fun x hx ↦ by dsimp [w, C₂]; simp only [hx.2, ↓reduceIte, pdf_eq_scale_exp hσ hα₂]; ring)
      measurableSet_Ioo
  have hint2R : IntegrableOn (fun x : ℝ ↦ (if x < μ then sgnL else 1) * w α₂ x)
      (Ioo μ (μ + t)) :=
    IntegrableOn.congr_fun
      ((integrableOn_rpow_sub_div_mul_exp_neg_rpow_Ioo (μ := μ) hσ hα₂ t hd).const_mul
        (((α₂ ^ 2 - α₂) ^ 2 / σ ^ 2) * C₂))
      (fun x hx ↦ by
        dsimp [w, C₂]
        simp only [hx.1.not_gt, ↓reduceIte, pdf_eq_scale_exp hσ hα₂,
          abs_of_pos (sub_pos.mpr hx.1)]; ring)
      measurableSet_Ioo
  have hI2L : ∫ x in Ioo (μ - k) μ, (if x < μ then sgnL else 1) * w α₂ x =
      (sgnL * ((α₂ ^ 2 - α₂) ^ 2 / σ ^ 2) * C₂) *
        ((σ / α₂) * TauCeti.lowerIncompleteGamma ((2 * α₂ - d + 1) / α₂) ((k / σ) ^ α₂)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun x ↦
        (sgnL * ((α₂ ^ 2 - α₂) ^ 2 / σ ^ 2) * C₂) *
          ((|x - μ| / σ) ^ (2 * α₂ - d) * Real.exp (-(|x - μ| / σ) ^ α₂)))
        (fun x hx ↦ by dsimp [w, C₂]; simp only [hx.2, ↓reduceIte, pdf_eq_scale_exp hσ hα₂]; ring),
      integral_const_mul, integral_abs_sub_div_rpow_mul_exp_neg_rpow_Ioo_left hσ hα₂ hk hd]
  have hI2R : ∫ x in Ioo μ (μ + t), (if x < μ then sgnL else 1) * w α₂ x =
      (((α₂ ^ 2 - α₂) ^ 2 / σ ^ 2) * C₂) *
        ((σ / α₂) * TauCeti.lowerIncompleteGamma ((2 * α₂ - d + 1) / α₂) ((t / σ) ^ α₂)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun x ↦
        (((α₂ ^ 2 - α₂) ^ 2 / σ ^ 2) * C₂) *
          (((x - μ) / σ) ^ (2 * α₂ - d) * Real.exp (-((x - μ) / σ) ^ α₂)))
        (fun x hx ↦ by
          dsimp [w, C₂]
          simp only [hx.1.not_gt, ↓reduceIte, pdf_eq_scale_exp hσ hα₂,
            abs_of_pos (sub_pos.mpr hx.1)]; ring),
      integral_const_mul, integral_rpow_sub_div_mul_exp_neg_rpow_Ioo hσ hα₂ ht hd]
  have hexp2 : (2 * α₂ - d + 1) / α₂ = 2 - (d - 1) / α₂ := by field_simp [hα₂.ne']; ring
  rw [setIntegral_Icc_split hk ht hint2L hint2R, hI1, hI2L, hI2R, hI3, hexp2]
  have hG : Real.Gamma α₂⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hα₂)).ne'
  dsimp [C₂]; field_simp [hσ.ne', hα₂.ne', hG]; ring

/-- Three-region combined-score $E_{\mu\mu}$ entry in Appendix C.1 (Eq. `\eqref{Esmsm}`),
allowing outer-tail scale factors `c₁, c₃` (`1, 1` for $S^*$; `-k, t` for $S^{*H}$). -/
noncomputable def epCombinedFisherMuMuScaled (μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ) : ℝ :=
  (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivMu μ σ α₁ x) ^ 2 *
      generalizedNormalPDFReal μ σ α₂ x) +
    (∫ x in Icc (μ - k) (μ + t), (epSignedScoreDerivMu μ σ α₂ x) ^ 2 *
      generalizedNormalPDFReal μ σ α₂ x) +
    (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivMu μ σ α₃ x) ^ 2 *
      generalizedNormalPDFReal μ σ α₂ x)

theorem epCombinedFisherMuMuScaled_def :
    epCombinedFisherMuMuScaled = fun μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ ↦
      (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivMu μ σ α₁ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Icc (μ - k) (μ + t), (epSignedScoreDerivMu μ σ α₂ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivMu μ σ α₃ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) := by rfl

@[simp] theorem epCombinedFisherMuMuScaled_apply (μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ) :
    epCombinedFisherMuMuScaled μ σ α₁ α₂ α₃ k t c₁ c₃ =
      (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivMu μ σ α₁ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Icc (μ - k) (μ + t), (epSignedScoreDerivMu μ σ α₂ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivMu μ σ α₃ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) := by rfl

/-- Three-region combined-score $E_{\mu\sigma}$ entry in Appendix C.1 (Eq. `\eqref{Esmsg}`),
allowing outer-tail scale factors `c₁, c₃`. -/
noncomputable def epCombinedFisherMuSigmaScaled (μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ) : ℝ :=
  (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivMu μ σ α₁ x) *
      (c₁ * epSignedScoreDerivSigma μ σ α₁ x) * generalizedNormalPDFReal μ σ α₂ x) +
    (∫ x in Icc (μ - k) (μ + t), epSignedScoreDerivMu μ σ α₂ x *
      epSignedScoreDerivSigma μ σ α₂ x * generalizedNormalPDFReal μ σ α₂ x) +
    (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivMu μ σ α₃ x) *
      (c₃ * epSignedScoreDerivSigma μ σ α₃ x) * generalizedNormalPDFReal μ σ α₂ x)

theorem epCombinedFisherMuSigmaScaled_def :
    epCombinedFisherMuSigmaScaled = fun μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ ↦
      (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivMu μ σ α₁ x) *
          (c₁ * epSignedScoreDerivSigma μ σ α₁ x) * generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Icc (μ - k) (μ + t), epSignedScoreDerivMu μ σ α₂ x *
          epSignedScoreDerivSigma μ σ α₂ x * generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivMu μ σ α₃ x) *
          (c₃ * epSignedScoreDerivSigma μ σ α₃ x) * generalizedNormalPDFReal μ σ α₂ x) := by rfl

@[simp] theorem epCombinedFisherMuSigmaScaled_apply (μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ) :
    epCombinedFisherMuSigmaScaled μ σ α₁ α₂ α₃ k t c₁ c₃ =
      (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivMu μ σ α₁ x) *
          (c₁ * epSignedScoreDerivSigma μ σ α₁ x) * generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Icc (μ - k) (μ + t), epSignedScoreDerivMu μ σ α₂ x *
          epSignedScoreDerivSigma μ σ α₂ x * generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivMu μ σ α₃ x) *
          (c₃ * epSignedScoreDerivSigma μ σ α₃ x) * generalizedNormalPDFReal μ σ α₂ x) := by rfl

/-- Three-region combined-score $E_{\sigma\sigma}$ entry in Appendix C.1 (Eq. `\eqref{Esgsg}`),
allowing outer-tail scale factors `c₁, c₃`. -/
noncomputable def epCombinedFisherSigmaSigmaScaled (μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ) : ℝ :=
  (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivSigma μ σ α₁ x) ^ 2 *
      generalizedNormalPDFReal μ σ α₂ x) +
    (∫ x in Icc (μ - k) (μ + t), (epSignedScoreDerivSigma μ σ α₂ x) ^ 2 *
      generalizedNormalPDFReal μ σ α₂ x) +
    (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivSigma μ σ α₃ x) ^ 2 *
      generalizedNormalPDFReal μ σ α₂ x)

theorem epCombinedFisherSigmaSigmaScaled_def :
    epCombinedFisherSigmaSigmaScaled = fun μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ ↦
      (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivSigma μ σ α₁ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Icc (μ - k) (μ + t), (epSignedScoreDerivSigma μ σ α₂ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivSigma μ σ α₃ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) := by rfl

@[simp] theorem epCombinedFisherSigmaSigmaScaled_apply (μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ) :
    epCombinedFisherSigmaSigmaScaled μ σ α₁ α₂ α₃ k t c₁ c₃ =
      (∫ x in Iio (μ - k), (c₁ * epSignedScoreDerivSigma μ σ α₁ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Icc (μ - k) (μ + t), (epSignedScoreDerivSigma μ σ α₂ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) +
        (∫ x in Ioi (μ + t), (c₃ * epSignedScoreDerivSigma μ σ α₃ x) ^ 2 *
          generalizedNormalPDFReal μ σ α₂ x) := by rfl

/-- Combined log-score $S^*$ entry $E_{\mu\mu}$ (Eq. `\eqref{Esmsm}`). -/
noncomputable def epCombinedFisherMuMu (μ σ α₁ α₂ α₃ k t : ℝ) : ℝ :=
  epCombinedFisherMuMuScaled μ σ α₁ α₂ α₃ k t 1 1

theorem epCombinedFisherMuMu_def :
    epCombinedFisherMuMu = fun μ σ α₁ α₂ α₃ k t : ℝ ↦
      epCombinedFisherMuMuScaled μ σ α₁ α₂ α₃ k t 1 1 := by rfl

@[simp] theorem epCombinedFisherMuMu_apply (μ σ α₁ α₂ α₃ k t : ℝ) :
    epCombinedFisherMuMu μ σ α₁ α₂ α₃ k t = epCombinedFisherMuMuScaled μ σ α₁ α₂ α₃ k t 1 1 := by
  rfl

/-- Combined log-score $S^*$ entry $E_{\mu\sigma} = E_{\sigma\mu}$ (Eq. `\eqref{Esmsg}`). -/
noncomputable def epCombinedFisherMuSigma (μ σ α₁ α₂ α₃ k t : ℝ) : ℝ :=
  epCombinedFisherMuSigmaScaled μ σ α₁ α₂ α₃ k t 1 1

theorem epCombinedFisherMuSigma_def :
    epCombinedFisherMuSigma = fun μ σ α₁ α₂ α₃ k t : ℝ ↦
      epCombinedFisherMuSigmaScaled μ σ α₁ α₂ α₃ k t 1 1 := by rfl

@[simp] theorem epCombinedFisherMuSigma_apply (μ σ α₁ α₂ α₃ k t : ℝ) :
    epCombinedFisherMuSigma μ σ α₁ α₂ α₃ k t =
      epCombinedFisherMuSigmaScaled μ σ α₁ α₂ α₃ k t 1 1 := by rfl

/-- Combined log-score $S^*$ entry $E_{\sigma\sigma}$ (Eq. `\eqref{Esgsg}`). -/
noncomputable def epCombinedFisherSigmaSigma (μ σ α₁ α₂ α₃ k t : ℝ) : ℝ :=
  epCombinedFisherSigmaSigmaScaled μ σ α₁ α₂ α₃ k t 1 1

theorem epCombinedFisherSigmaSigma_def :
    epCombinedFisherSigmaSigma = fun μ σ α₁ α₂ α₃ k t : ℝ ↦
      epCombinedFisherSigmaSigmaScaled μ σ α₁ α₂ α₃ k t 1 1 := by rfl

@[simp] theorem epCombinedFisherSigmaSigma_apply (μ σ α₁ α₂ α₃ k t : ℝ) :
    epCombinedFisherSigmaSigma μ σ α₁ α₂ α₃ k t =
      epCombinedFisherSigmaSigmaScaled μ σ α₁ α₂ α₃ k t 1 1 := by rfl

private lemma epCombinedFisherMuMuScaled_eq {μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ}
    (hσ : 0 < σ) (hα₂ : 3 / 2 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherMuMuScaled μ σ α₁ α₂ α₃ k t c₁ c₃ =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (c₁ ^ 2 * (α₁ ^ 2 - α₁) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₁ - 3) / α₂) ((k / σ) ^ α₂) +
          c₃ ^ 2 * (α₃ ^ 2 - α₃) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₃ - 3) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((t / σ) ^ α₂))) := by
  have hsq : ∀ α x : ℝ, x ≠ μ → (epSignedScoreDerivMu μ σ α x) ^ 2 =
      ((α ^ 2 - α) ^ 2 / σ ^ 2) * (|x - μ| / σ) ^ (2 * α - 4) := fun α x hne ↦ by
    rw [epSignedScoreDerivMu_apply, mul_pow,
      rpow_sq_of_pos (div_pos (abs_sub_pos.mpr hne) hσ), show 2 * (α - 2) = 2 * α - 4 by ring]
    ring
  rw [epCombinedFisherMuMuScaled_apply,
    combined_three_region_eval μ σ α₁ α₂ α₃ k t (c₁ ^ 2) (c₃ ^ 2) 1 4
      hσ (by linarith) hk ht (by linarith)
      (fun x hx ↦ by rw [mul_pow, hsq α₁ x (by linarith [mem_Iio.mp hx])]; ring)
      (fun x hne ↦ by rw [ite_self, hsq α₂ x hne]; ring)
      (fun x hx ↦ by rw [mul_pow, hsq α₃ x (by linarith [mem_Ioi.mp hx])]; ring)]
  have h1 : ∀ a : ℝ, 2 * a - 4 + 1 = 2 * a - 3 := fun _ ↦ by ring
  simp only [h1, show (4 : ℝ) - 1 = 3 by norm_num]; ring

private lemma epCombinedFisherMuSigmaScaled_eq {μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ}
    (hσ : 0 < σ) (hα₂ : 1 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherMuSigmaScaled μ σ α₁ α₂ α₃ k t c₁ c₃ =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (-(c₁ ^ 2 * (α₁ ^ 2 - α₁) ^ 2) *
            Real.upperIncompleteGamma ((2 * α₁ - 2) / α₂) ((k / σ) ^ α₂) +
          c₃ ^ 2 * (α₃ ^ 2 - α₃) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₃ - 2) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (-TauCeti.lowerIncompleteGamma (2 - 2 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 2 / α₂) ((t / σ) ^ α₂))) := by
  have hprod : ∀ α x : ℝ, x ≠ μ →
      epSignedScoreDerivMu μ σ α x * epSignedScoreDerivSigma μ σ α x =
        (if x < μ then (-1 : ℝ) else 1) *
          (((α ^ 2 - α) ^ 2 / σ ^ 2) * (|x - μ| / σ) ^ (2 * α - 3)) := fun α x hne ↦ by
    have hsgn : Real.sign (x - μ) = if x < μ then -1 else 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [Real.sign_of_neg (sub_neg.mpr hlt), hlt, ↓reduceIte]
      · simp only [Real.sign_of_pos (sub_pos.mpr hgt), hgt.not_gt, ↓reduceIte]
    rw [epSignedScoreDerivMu_apply, epSignedScoreDerivSigma_apply, hsgn]
    calc
      -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2) *
          (-(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * (if x < μ then -1 else 1)) =
          (if x < μ then (-1 : ℝ) else 1) * (((α ^ 2 - α) ^ 2 / σ ^ 2) *
            ((|x - μ| / σ) ^ (α - 2) * (|x - μ| / σ) ^ (α - 1))) := by ring
      _ = _ := by rw [ep_rpow_combine hσ hne, show α - 2 + (α - 1) = 2 * α - 3 by ring]
  rw [epCombinedFisherMuSigmaScaled_apply,
    combined_three_region_eval μ σ α₁ α₂ α₃ k t (c₁ ^ 2) (c₃ ^ 2) (-1) 3
      hσ (by linarith) hk ht (by linarith)
      (fun x hx ↦ by
        have hlt : x < μ := by linarith [mem_Iio.mp hx]
        rw [show (c₁ * epSignedScoreDerivMu μ σ α₁ x) * (c₁ * epSignedScoreDerivSigma μ σ α₁ x) =
            c₁ ^ 2 * (epSignedScoreDerivMu μ σ α₁ x * epSignedScoreDerivSigma μ σ α₁ x) by ring,
          hprod α₁ x hlt.ne]
        simp only [hlt, ↓reduceIte]; ring)
      (fun x hne ↦ by rw [hprod α₂ x hne]; ring)
      (fun x hx ↦ by
        have hgt : μ < x := by linarith [mem_Ioi.mp hx]
        rw [show (c₃ * epSignedScoreDerivMu μ σ α₃ x) * (c₃ * epSignedScoreDerivSigma μ σ α₃ x) =
            c₃ ^ 2 * (epSignedScoreDerivMu μ σ α₃ x * epSignedScoreDerivSigma μ σ α₃ x) by ring,
          hprod α₃ x hgt.ne']
        simp only [hgt.not_gt, ↓reduceIte]; ring)]
  have h1 : ∀ a : ℝ, 2 * a - 3 + 1 = 2 * a - 2 := fun _ ↦ by ring
  simp only [h1, show (3 : ℝ) - 1 = 2 by norm_num]; ring

private lemma epCombinedFisherSigmaSigmaScaled_eq {μ σ α₁ α₂ α₃ k t c₁ c₃ : ℝ}
    (hσ : 0 < σ) (hα₂ : 1 / 2 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherSigmaSigmaScaled μ σ α₁ α₂ α₃ k t c₁ c₃ =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (c₁ ^ 2 * (α₁ ^ 2 - α₁) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₁ - 1) / α₂) ((k / σ) ^ α₂) +
          c₃ ^ 2 * (α₃ ^ 2 - α₃) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₃ - 1) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (TauCeti.lowerIncompleteGamma (2 - 1 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 1 / α₂) ((t / σ) ^ α₂))) := by
  have hsq : ∀ α x : ℝ, x ≠ μ → (epSignedScoreDerivSigma μ σ α x) ^ 2 =
      ((α ^ 2 - α) ^ 2 / σ ^ 2) * (|x - μ| / σ) ^ (2 * α - 2) := fun α x hne ↦ by
    rw [epSignedScoreDerivSigma_apply, mul_pow, mul_pow, ep_sign_sq hne, mul_one,
      rpow_sq_of_pos (div_pos (abs_sub_pos.mpr hne) hσ), show 2 * (α - 1) = 2 * α - 2 by ring]
    ring
  rw [epCombinedFisherSigmaSigmaScaled_apply,
    combined_three_region_eval μ σ α₁ α₂ α₃ k t (c₁ ^ 2) (c₃ ^ 2) 1 2
      hσ (by linarith) hk ht (by linarith)
      (fun x hx ↦ by rw [mul_pow, hsq α₁ x (by linarith [mem_Iio.mp hx])]; ring)
      (fun x hne ↦ by rw [ite_self, hsq α₂ x hne]; ring)
      (fun x hx ↦ by rw [mul_pow, hsq α₃ x (by linarith [mem_Ioi.mp hx])]; ring)]
  have h1 : ∀ a : ℝ, 2 * a - 2 + 1 = 2 * a - 1 := fun _ ↦ by ring
  simp only [h1, show (2 : ℝ) - 1 = 1 by norm_num]; ring

/-- Appendix C.1, Eq. `\eqref{Esmsm}`: exact closed form of $E_{\mu\mu}$ for $S^*$ ($\sigma > 0$,
$\alpha_2 > 3/2$, $k > 0$, $t > 0$). -/
theorem epCombinedFisherMuMu_eq {μ σ α₁ α₂ α₃ k t : ℝ}
    (hσ : 0 < σ) (hα₂ : 3 / 2 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherMuMu μ σ α₁ α₂ α₃ k t =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        ((α₁ ^ 2 - α₁) ^ 2 * Real.upperIncompleteGamma ((2 * α₁ - 3) / α₂) ((k / σ) ^ α₂) +
          (α₃ ^ 2 - α₃) ^ 2 * Real.upperIncompleteGamma ((2 * α₃ - 3) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((t / σ) ^ α₂))) := by
  simpa only [epCombinedFisherMuMu_apply, one_pow, one_mul] using
    epCombinedFisherMuMuScaled_eq (μ := μ) (α₁ := α₁) (α₃ := α₃) (c₁ := 1) (c₃ := 1) hσ hα₂ hk ht

/-- Appendix C.1, Eq. `\eqref{Esmsg}` (repaired central shape $2 - 2/\alpha_2$): exact closed form
of $E_{\mu\sigma} = E_{\sigma\mu}$ for $S^*$ ($\sigma > 0$, $\alpha_2 > 1$, $k > 0$, $t > 0$). -/
theorem epCombinedFisherMuSigma_eq {μ σ α₁ α₂ α₃ k t : ℝ}
    (hσ : 0 < σ) (hα₂ : 1 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherMuSigma μ σ α₁ α₂ α₃ k t =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (-(α₁ ^ 2 - α₁) ^ 2 * Real.upperIncompleteGamma ((2 * α₁ - 2) / α₂) ((k / σ) ^ α₂) +
          (α₃ ^ 2 - α₃) ^ 2 * Real.upperIncompleteGamma ((2 * α₃ - 2) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (-TauCeti.lowerIncompleteGamma (2 - 2 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 2 / α₂) ((t / σ) ^ α₂))) := by
  simpa only [epCombinedFisherMuSigma_apply, one_pow, one_mul] using
    epCombinedFisherMuSigmaScaled_eq (μ := μ) (α₁ := α₁) (α₃ := α₃) (c₁ := 1) (c₃ := 1)
      hσ hα₂ hk ht

/-- Symmetric cancellation of $E_{\mu\sigma}$ when $k = t > 0$ and $\alpha_1 = \alpha_3$. -/
theorem epCombinedFisherMuSigma_eq_zero_of_symm {μ σ α₁ α₂ k : ℝ}
    (hσ : 0 < σ) (hα₂ : 1 < α₂) (hk : 0 < k) :
    epCombinedFisherMuSigma μ σ α₁ α₂ α₁ k k = 0 := by
  rw [epCombinedFisherMuSigma_eq hσ hα₂ hk hk]; ring

/-- Appendix C.1, Eq. `\eqref{Esgsg}`: exact closed form of $E_{\sigma\sigma}$ for $S^*$
($\sigma > 0$, $\alpha_2 > 1/2$, $k > 0$, $t > 0$). -/
theorem epCombinedFisherSigmaSigma_eq {μ σ α₁ α₂ α₃ k t : ℝ}
    (hσ : 0 < σ) (hα₂ : 1 / 2 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherSigmaSigma μ σ α₁ α₂ α₃ k t =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        ((α₁ ^ 2 - α₁) ^ 2 * Real.upperIncompleteGamma ((2 * α₁ - 1) / α₂) ((k / σ) ^ α₂) +
          (α₃ ^ 2 - α₃) ^ 2 * Real.upperIncompleteGamma ((2 * α₃ - 1) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (TauCeti.lowerIncompleteGamma (2 - 1 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 1 / α₂) ((t / σ) ^ α₂))) := by
  simpa only [epCombinedFisherSigmaSigma_apply, one_pow, one_mul] using
    epCombinedFisherSigmaSigmaScaled_eq (μ := μ) (α₁ := α₁) (α₃ := α₃) (c₁ := 1) (c₃ := 1)
      hσ hα₂ hk ht

private lemma lowerIncompleteGamma_pos_of_pos {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    0 < TauCeti.lowerIncompleteGamma s x := by
  have hreg := TauCeti.regularizedGamma_pos hs hx
  rw [TauCeti.regularizedGamma_eq_div] at hreg
  exact (div_pos_iff_of_pos_right (Real.Gamma_pos_of_pos hs)).mp hreg

/-- Strict positivity of $E_{\mu\mu}$ (line 485) for $\sigma > 0$, $\alpha_2 > 3/2$, $k, t > 0$. -/
theorem epCombinedFisherMuMu_pos {μ σ α₁ α₂ α₃ k t : ℝ}
    (hσ : 0 < σ) (hα₂ : 3 / 2 < α₂) (hk : 0 < k) (ht : 0 < t) :
    0 < epCombinedFisherMuMu μ σ α₁ α₂ α₃ k t := by
  rw [epCombinedFisherMuMu_eq hσ hα₂ hk ht]
  have hG : 0 < Real.Gamma α₂⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr (by linarith))
  have hs : 0 < 2 - 3 / α₂ := by rw [sub_pos, div_lt_iff₀ (by linarith : (0 : ℝ) < α₂)]; linarith
  have hlowk := lowerIncompleteGamma_pos_of_pos hs (Real.rpow_pos_of_pos (div_pos hk hσ) α₂)
  have hlowt := TauCeti.lowerIncompleteGamma_nonneg (2 - 3 / α₂) ((t / σ) ^ α₂)
  have hu1 := mul_nonneg (sq_nonneg (α₁ ^ 2 - α₁))
    (Real.upperIncompleteGamma_nonneg ((2 * α₁ - 3) / α₂) ((k / σ) ^ α₂))
  have hu3 := mul_nonneg (sq_nonneg (α₃ ^ 2 - α₃))
    (Real.upperIncompleteGamma_nonneg ((2 * α₃ - 3) / α₂) ((t / σ) ^ α₂))
  have ha2 : 0 < (α₂ ^ 2 - α₂) ^ 2 := sq_pos_of_pos (by nlinarith)
  exact mul_pos (by positivity) (by nlinarith)

/-- Strict positivity of $E_{\sigma\sigma}$ (lines 485, 506) for $\sigma > 0$, $\alpha_2 > 3/2$,
$k, t > 0$. -/
theorem epCombinedFisherSigmaSigma_pos {μ σ α₁ α₂ α₃ k t : ℝ}
    (hσ : 0 < σ) (hα₂ : 3 / 2 < α₂) (hk : 0 < k) (ht : 0 < t) :
    0 < epCombinedFisherSigmaSigma μ σ α₁ α₂ α₃ k t := by
  rw [epCombinedFisherSigmaSigma_eq hσ (by linarith) hk ht]
  have hG : 0 < Real.Gamma α₂⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr (by linarith))
  have hs : 0 < 2 - 1 / α₂ := by rw [sub_pos, div_lt_iff₀ (by linarith : (0 : ℝ) < α₂)]; linarith
  have hlowk := lowerIncompleteGamma_pos_of_pos hs (Real.rpow_pos_of_pos (div_pos hk hσ) α₂)
  have hlowt := TauCeti.lowerIncompleteGamma_nonneg (2 - 1 / α₂) ((t / σ) ^ α₂)
  have hu1 := mul_nonneg (sq_nonneg (α₁ ^ 2 - α₁))
    (Real.upperIncompleteGamma_nonneg ((2 * α₁ - 1) / α₂) ((k / σ) ^ α₂))
  have hu3 := mul_nonneg (sq_nonneg (α₃ ^ 2 - α₃))
    (Real.upperIncompleteGamma_nonneg ((2 * α₃ - 1) / α₂) ((t / σ) ^ α₂))
  have ha2 : 0 < (α₂ ^ 2 - α₂) ^ 2 := sq_pos_of_pos (by nlinarith)
  exact mul_pos (by positivity) (by nlinarith)

/-- Appendix C.1, $S^{*H}$ scaling corollary (line 506) for $E_{\mu\mu}$. -/
theorem epHuberCombinedFisherMuMu_eq {μ σ α₁ α₂ α₃ k t : ℝ}
    (hσ : 0 < σ) (hα₂ : 3 / 2 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherMuMuScaled μ σ α₁ α₂ α₃ k t (-k) t =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (k ^ 2 * (α₁ ^ 2 - α₁) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₁ - 3) / α₂) ((k / σ) ^ α₂) +
          t ^ 2 * (α₃ ^ 2 - α₃) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₃ - 3) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 3 / α₂) ((t / σ) ^ α₂))) := by
  simpa only [neg_sq] using epCombinedFisherMuMuScaled_eq (μ := μ) (α₁ := α₁) (α₃ := α₃)
    (c₁ := -k) (c₃ := t) hσ hα₂ hk ht

/-- Appendix C.1, $S^{*H}$ scaling corollary (line 506) for $E_{\mu\sigma}$. -/
theorem epHuberCombinedFisherMuSigma_eq {μ σ α₁ α₂ α₃ k t : ℝ}
    (hσ : 0 < σ) (hα₂ : 1 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherMuSigmaScaled μ σ α₁ α₂ α₃ k t (-k) t =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (-(k ^ 2 * (α₁ ^ 2 - α₁) ^ 2) *
            Real.upperIncompleteGamma ((2 * α₁ - 2) / α₂) ((k / σ) ^ α₂) +
          t ^ 2 * (α₃ ^ 2 - α₃) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₃ - 2) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (-TauCeti.lowerIncompleteGamma (2 - 2 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 2 / α₂) ((t / σ) ^ α₂))) := by
  simpa only [neg_sq] using epCombinedFisherMuSigmaScaled_eq (μ := μ) (α₁ := α₁) (α₃ := α₃)
    (c₁ := -k) (c₃ := t) hσ hα₂ hk ht

/-- Appendix C.1, $S^{*H}$ scaling corollary (line 506) for $E_{\sigma\sigma}$. -/
theorem epHuberCombinedFisherSigmaSigma_eq {μ σ α₁ α₂ α₃ k t : ℝ}
    (hσ : 0 < σ) (hα₂ : 1 / 2 < α₂) (hk : 0 < k) (ht : 0 < t) :
    epCombinedFisherSigmaSigmaScaled μ σ α₁ α₂ α₃ k t (-k) t =
      (1 / (2 * σ ^ 2 * Real.Gamma α₂⁻¹)) *
        (k ^ 2 * (α₁ ^ 2 - α₁) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₁ - 1) / α₂) ((k / σ) ^ α₂) +
          t ^ 2 * (α₃ ^ 2 - α₃) ^ 2 *
            Real.upperIncompleteGamma ((2 * α₃ - 1) / α₂) ((t / σ) ^ α₂) +
          (α₂ ^ 2 - α₂) ^ 2 *
            (TauCeti.lowerIncompleteGamma (2 - 1 / α₂) ((k / σ) ^ α₂) +
              TauCeti.lowerIncompleteGamma (2 - 1 / α₂) ((t / σ) ^ α₂))) := by
  simpa only [neg_sq] using epCombinedFisherSigmaSigmaScaled_eq (μ := μ) (α₁ := α₁) (α₃ := α₃)
    (c₁ := -k) (c₃ := t) hσ hα₂ hk ht

end AppendixC1

/-! ### 3. Appendix C.2: Score $S_q$ $3 \times 3$ Fisher Information Matrix Elements -/

section AppendixC2

private lemma pdf_rpow_two_sub_eq {μ σ α q x : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    generalizedNormalPDFReal μ σ α x ^ (2 - q) =
      (α / (2 * σ * Real.Gamma α⁻¹)) ^ (2 - q) *
        Real.exp (-((2 - q) * (|x - μ| / σ) ^ α)) := by
  rw [pdf_eq_scale_exp hσ hα]
  have hC : 0 ≤ α / (2 * σ * Real.Gamma α⁻¹) := by
    have := Real.Gamma_pos_of_pos (inv_pos.mpr hα); positivity
  rw [Real.mul_rpow hC (Real.exp_nonneg _), ← Real.exp_mul]; congr 2; ring

private lemma epQPrefactor_eq {σ α q : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    2 * σ * (α / (2 * σ * Real.Gamma α⁻¹)) ^ (2 - q) * (1 / α) =
      2 ^ (q - 1) * α ^ (1 - q) * σ ^ (q - 1) * Real.Gamma α⁻¹ ^ (q - 2) := by
  have hG : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
  rw [Real.div_rpow hα.le (by positivity), Real.mul_rpow (by positivity) hG.le,
    Real.mul_rpow zero_le_two hσ.le, div_eq_mul_inv, mul_inv, mul_inv]
  have h2 : 2 ^ (q - 1) = (2 : ℝ) * (2 ^ (2 - q))⁻¹ := by
    rw [show q - 1 = 1 + -(2 - q) by ring, Real.rpow_add zero_lt_two, Real.rpow_one,
      Real.rpow_neg zero_le_two]
  have hσ' : σ ^ (q - 1) = σ * (σ ^ (2 - q))⁻¹ := by
    rw [show q - 1 = 1 + -(2 - q) by ring, Real.rpow_add hσ, Real.rpow_one, Real.rpow_neg hσ.le]
  have hα' : α ^ (1 - q) = α ^ (2 - q) * α⁻¹ := by
    rw [show 1 - q = (2 - q) + -1 by ring, Real.rpow_add hα, Real.rpow_neg_one]
  have hG' : Real.Gamma α⁻¹ ^ (q - 2) = (Real.Gamma α⁻¹ ^ (2 - q))⁻¹ := by
    rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg hG.le]
  rw [h2, hσ', hα', hG', one_div]; ring

private lemma integrable_epQ_even_poly (μ : ℝ) {σ α q p : ℝ} (c₀ c₁ c₂ : ℝ)
    (hσ : 0 < σ) (hα : 0 < α) (hq : q < 2) (hp : -1 < p) {G : ℝ → ℝ}
    (hG : ∀ x : ℝ, x ≠ μ → G x =
      (c₀ + c₁ * Real.log (|x - μ| / σ) + c₂ * Real.log (|x - μ| / σ) ^ 2) *
        (|x - μ| / σ) ^ p * generalizedNormalPDFReal μ σ α x ^ (2 - q)) :
    Integrable G := by
  have hc : 0 < 2 - q := sub_pos.mpr hq
  have h₀ := (integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hα hc hp).const_mul c₀
  have h₁ := (integrableOn_rpow_mul_log_mul_exp_neg_mul_rpow_Ioi hα hc hp).const_mul c₁
  have h₂ := (integrableOn_rpow_mul_log_sq_mul_exp_neg_mul_rpow_Ioi hα hc hp).const_mul c₂
  refine integrable_of_ae_eq_abs_sub_div (μ := μ) hσ
    (((h₀.add h₁).add h₂).const_mul ((α / (2 * σ * Real.Gamma α⁻¹)) ^ (2 - q))) fun x hx ↦ ?_
  simp only [Pi.add_apply]; rw [hG x hx, pdf_rpow_two_sub_eq hσ hα]; ring

private lemma integral_epQ_even_poly (μ : ℝ) {σ α q p : ℝ} (c₀ c₁ c₂ : ℝ)
    (hσ : 0 < σ) (hα : 0 < α) (hq : q < 2) (hp : -1 < p) {G : ℝ → ℝ}
    (hG : ∀ x : ℝ, x ≠ μ → G x =
      (c₀ + c₁ * Real.log (|x - μ| / σ) + c₂ * Real.log (|x - μ| / σ) ^ 2) *
        (|x - μ| / σ) ^ p * generalizedNormalPDFReal μ σ α x ^ (2 - q)) :
    ∫ x : ℝ, G x =
      2 ^ (q - 1) * α ^ (1 - q) * σ ^ (q - 1) * Real.Gamma α⁻¹ ^ (q - 2) *
        (2 - q) ^ (-((p + 1) / α)) * Real.Gamma ((p + 1) / α) *
        (c₀ + (c₁ / α) * (Real.digamma ((p + 1) / α) - Real.log (2 - q)) +
          (c₂ / α ^ 2) *
            ((Real.digamma ((p + 1) / α) - Real.log (2 - q)) ^ 2 +
              Real.polygamma 1 ((p + 1) / α))) := by
  have hc : 0 < 2 - q := sub_pos.mpr hq
  have h₀ : IntegrableOn (fun y : ℝ ↦ c₀ * (y ^ p * Real.exp (-((2 - q) * y ^ α)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hα hc hp).const_mul c₀
  have h₁ : IntegrableOn (fun y : ℝ ↦ c₁ * (y ^ p * Real.log y * Real.exp (-((2 - q) * y ^ α))))
      (Ioi 0) := (integrableOn_rpow_mul_log_mul_exp_neg_mul_rpow_Ioi hα hc hp).const_mul c₁
  have h₂ : IntegrableOn
      (fun y : ℝ ↦ c₂ * (y ^ p * Real.log y ^ 2 * Real.exp (-((2 - q) * y ^ α)))) (Ioi 0) :=
    (integrableOn_rpow_mul_log_sq_mul_exp_neg_mul_rpow_Ioi hα hc hp).const_mul c₂
  have h₀₁ : IntegrableOn (fun y : ℝ ↦ c₀ * (y ^ p * Real.exp (-((2 - q) * y ^ α))) +
      c₁ * (y ^ p * Real.log y * Real.exp (-((2 - q) * y ^ α)))) (Ioi 0) := h₀.add h₁
  rw [integral_of_ae_eq_abs_sub_div (μ := μ) hσ (H := fun y : ℝ ↦
        (α / (2 * σ * Real.Gamma α⁻¹)) ^ (2 - q) *
          ((c₀ * (y ^ p * Real.exp (-((2 - q) * y ^ α))) +
              c₁ * (y ^ p * Real.log y * Real.exp (-((2 - q) * y ^ α)))) +
            c₂ * (y ^ p * Real.log y ^ 2 * Real.exp (-((2 - q) * y ^ α)))))
      (fun x hx ↦ by rw [hG x hx, pdf_rpow_two_sub_eq hσ hα]; ring),
    integral_const_mul, integral_add h₀₁ h₂, integral_add h₀ h₁,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow_Ioi hα hc hp,
    integral_rpow_mul_log_mul_exp_neg_mul_rpow_Ioi hα hc hp,
    integral_rpow_mul_log_sq_mul_exp_neg_mul_rpow_Ioi hα hc hp, ← epQPrefactor_eq hσ hα]
  ring

private lemma integrable_epQ_odd_poly (μ : ℝ) {σ α q p : ℝ} (c₀ c₁ : ℝ)
    (hσ : 0 < σ) (hα : 0 < α) (hq : q < 2) (hp : -1 < p) {G : ℝ → ℝ}
    (hG : ∀ x : ℝ, x ≠ μ → G x =
      (c₀ + c₁ * Real.log (|x - μ| / σ)) * (|x - μ| / σ) ^ p * Real.sign (x - μ) *
        generalizedNormalPDFReal μ σ α x ^ (2 - q)) :
    Integrable G := by
  have hc : 0 < 2 - q := sub_pos.mpr hq
  have h₀ := (integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hα hc hp).const_mul c₀
  have h₁ := (integrableOn_rpow_mul_log_mul_exp_neg_mul_rpow_Ioi hα hc hp).const_mul c₁
  refine integrable_of_ae_eq_abs_sub_div_mul_sign (μ := μ) hσ
    ((h₀.add h₁).const_mul ((α / (2 * σ * Real.Gamma α⁻¹)) ^ (2 - q))) fun x hx ↦ ?_
  simp only [Pi.add_apply]; rw [hG x hx, pdf_rpow_two_sub_eq hσ hα]; ring

/-- Score-$S_q$ $3 \times 3$ Fisher integrand
$((1 - q) S^2 \partial_k S + \partial_r S \, \partial_k S) f(x; \mu, \sigma, \alpha)^{2 - q}$
for `r, k : Fin 3` indexing $(\mu, \sigma, \alpha)$ in Eq. `\eqref{musigmaalphaFlogq}`. -/
noncomputable def epQScoreFisherIntegrand (q μ σ α : ℝ) (r k : Fin 3) (x : ℝ) : ℝ :=
  ((1 - q) * epParamSignedScore μ σ α x ^ 2 * epScoreDerivVec μ σ α x k +
    epScoreDerivVec μ σ α x r * epScoreDerivVec μ σ α x k) *
    generalizedNormalPDFReal μ σ α x ^ (2 - q)

theorem epQScoreFisherIntegrand_def :
    epQScoreFisherIntegrand = fun (q μ σ α : ℝ) (r k : Fin 3) (x : ℝ) ↦
      ((1 - q) * epParamSignedScore μ σ α x ^ 2 * epScoreDerivVec μ σ α x k +
        epScoreDerivVec μ σ α x r * epScoreDerivVec μ σ α x k) *
        generalizedNormalPDFReal μ σ α x ^ (2 - q) := by rfl

@[simp] theorem epQScoreFisherIntegrand_apply (q μ σ α : ℝ) (r k : Fin 3) (x : ℝ) :
    epQScoreFisherIntegrand q μ σ α r k x =
      ((1 - q) * epParamSignedScore μ σ α x ^ 2 * epScoreDerivVec μ σ α x k +
        epScoreDerivVec μ σ α x r * epScoreDerivVec μ σ α x k) *
        generalizedNormalPDFReal μ σ α x ^ (2 - q) := by rfl

/-- The $3 \times 3$ score-$S_q$ Fisher information matrix $F_{\log_q}$ of Appendix C.2
(Eq. `\eqref{musigmaalphaFlogq}`), scaled by sample size `n`. -/
noncomputable def epQScoreFisherMatrix (n q μ σ α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r k ↦ n * ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α r k x

theorem epQScoreFisherMatrix_def (n q μ σ α : ℝ) :
    epQScoreFisherMatrix n q μ σ α =
      Matrix.of fun r k ↦ n * ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α r k x := by rfl

@[simp, grind =] theorem epQScoreFisherMatrix_apply (n q μ σ α : ℝ) (r k : Fin 3) :
    epQScoreFisherMatrix n q μ σ α r k = n * ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α r k x := by
  rfl

private lemma epParamSignedScore_sq {μ σ α x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    epParamSignedScore μ σ α x ^ 2 = α ^ 2 * (|x - μ| / σ) ^ (2 * α - 2) := by
  rw [epParamSignedScore_apply, mul_pow, mul_pow, ep_sign_sq hx, mul_one,
    rpow_sq_of_pos (div_pos (abs_sub_pos.mpr hx) hσ), show 2 * (α - 1) = 2 * α - 2 by ring]

private lemma S2_dMu_eq {μ σ α q x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    (1 - q) * epParamSignedScore μ σ α x ^ 2 * epSignedScoreDerivMu μ σ α x =
      (-(1 - q) * (α ^ 3 * (α - 1) / σ) + 0 * Real.log (|x - μ| / σ) +
        0 * Real.log (|x - μ| / σ) ^ 2) * (|x - μ| / σ) ^ (3 * α - 4) := by
  rw [epParamSignedScore_sq hσ hx, epSignedScoreDerivMu_apply,
    show (1 - q) * (α ^ 2 * (|x - μ| / σ) ^ (2 * α - 2)) *
        (-(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2)) =
      (-(1 - q) * (α ^ 3 * (α - 1) / σ)) *
        ((|x - μ| / σ) ^ (2 * α - 2) * (|x - μ| / σ) ^ (α - 2)) by ring,
    ep_rpow_combine hσ hx, show 2 * α - 2 + (α - 2) = 3 * α - 4 by ring]; ring

private lemma dMu_sq_eq {μ σ α x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    epSignedScoreDerivMu μ σ α x * epSignedScoreDerivMu μ σ α x =
      (α ^ 2 * (α - 1) ^ 2 / σ ^ 2 + 0 * Real.log (|x - μ| / σ) +
        0 * Real.log (|x - μ| / σ) ^ 2) * (|x - μ| / σ) ^ (2 * α - 4) := by
  rw [epSignedScoreDerivMu_apply,
    show -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2) *
        (-(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2)) =
      (α ^ 2 * (α - 1) ^ 2 / σ ^ 2) * ((|x - μ| / σ) ^ (α - 2) * (|x - μ| / σ) ^ (α - 2)) by ring,
    ep_rpow_combine hσ hx, show α - 2 + (α - 2) = 2 * α - 4 by ring]; ring

private lemma dSigma_sq_eq {μ σ α x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    epSignedScoreDerivSigma μ σ α x * epSignedScoreDerivSigma μ σ α x =
      (α ^ 2 * (α - 1) ^ 2 / σ ^ 2 + 0 * Real.log (|x - μ| / σ) +
        0 * Real.log (|x - μ| / σ) ^ 2) * (|x - μ| / σ) ^ (2 * α - 2) := by
  rw [epSignedScoreDerivSigma_apply,
    show -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ) *
        (-(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) =
      (α ^ 2 * (α - 1) ^ 2 / σ ^ 2) *
        ((|x - μ| / σ) ^ (α - 1) * (|x - μ| / σ) ^ (α - 1)) * Real.sign (x - μ) ^ 2 by ring,
    ep_sign_sq hx, ep_rpow_combine hσ hx, show α - 1 + (α - 1) = 2 * α - 2 by ring]; ring

private lemma dSigma_dAlpha_eq {μ σ α x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    epSignedScoreDerivSigma μ σ α x * epSignedScoreDerivAlpha μ σ α x =
      (-(α * (α - 1) / σ) + -(α ^ 2 * (α - 1) / σ) * Real.log (|x - μ| / σ) +
        0 * Real.log (|x - μ| / σ) ^ 2) * (|x - μ| / σ) ^ (2 * α - 2) := by
  rw [epSignedScoreDerivSigma_apply, epSignedScoreDerivAlpha_apply,
    show -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ) *
        (((|x - μ| / σ) ^ (α - 1) + α * (|x - μ| / σ) ^ (α - 1) * Real.log (|x - μ| / σ)) *
          Real.sign (x - μ)) =
      (-(α * (α - 1) / σ) + -(α ^ 2 * (α - 1) / σ) * Real.log (|x - μ| / σ)) *
        ((|x - μ| / σ) ^ (α - 1) * (|x - μ| / σ) ^ (α - 1)) * Real.sign (x - μ) ^ 2 by ring,
    ep_sign_sq hx, ep_rpow_combine hσ hx, show α - 1 + (α - 1) = 2 * α - 2 by ring]; ring

private lemma dAlpha_sq_eq {μ σ α x : ℝ} (hσ : 0 < σ) (hx : x ≠ μ) :
    epSignedScoreDerivAlpha μ σ α x * epSignedScoreDerivAlpha μ σ α x =
      (1 + 2 * α * Real.log (|x - μ| / σ) + α ^ 2 * Real.log (|x - μ| / σ) ^ 2) *
        (|x - μ| / σ) ^ (2 * α - 2) := by
  rw [epSignedScoreDerivAlpha_apply,
    show ((|x - μ| / σ) ^ (α - 1) + α * (|x - μ| / σ) ^ (α - 1) * Real.log (|x - μ| / σ)) *
        Real.sign (x - μ) *
        (((|x - μ| / σ) ^ (α - 1) + α * (|x - μ| / σ) ^ (α - 1) * Real.log (|x - μ| / σ)) *
          Real.sign (x - μ)) =
      (1 + 2 * α * Real.log (|x - μ| / σ) + α ^ 2 * Real.log (|x - μ| / σ) ^ 2) *
        ((|x - μ| / σ) ^ (α - 1) * (|x - μ| / σ) ^ (α - 1)) * Real.sign (x - μ) ^ 2 by ring,
    ep_sign_sq hx, ep_rpow_combine hσ hx, show α - 1 + (α - 1) = 2 * α - 2 by ring]; ring

private lemma integrable_epQ_S2_dS (μ : ℝ) {σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2)
    (k : Fin 3) :
    Integrable (fun x : ℝ ↦ (1 - q) * epParamSignedScore μ σ α x ^ 2 *
      epScoreDerivVec μ σ α x k * generalizedNormalPDFReal μ σ α x ^ (2 - q)) := by
  have hαpos : 0 < α := by linarith
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, epScoreDerivVec_zero,
      epScoreDerivVec_one, epScoreDerivVec_two]
  · exact integrable_epQ_even_poly μ (p := 3 * α - 4) (-(1 - q) * (α ^ 3 * (α - 1) / σ)) 0 0
      hσ hαpos hq (by linarith) fun x hx ↦ by rw [S2_dMu_eq hσ hx]
  · refine integrable_epQ_odd_poly μ (p := 3 * α - 3) (-(1 - q) * α ^ 3 * (α - 1) / σ) 0
      hσ hαpos hq (by linarith) fun x hx ↦ ?_
    rw [epParamSignedScore_sq hσ hx, epSignedScoreDerivSigma_apply,
      show (1 - q) * (α ^ 2 * (|x - μ| / σ) ^ (2 * α - 2)) *
          (-(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) =
        (-(1 - q) * α ^ 3 * (α - 1) / σ + 0 * Real.log (|x - μ| / σ)) *
          ((|x - μ| / σ) ^ (2 * α - 2) * (|x - μ| / σ) ^ (α - 1)) * Real.sign (x - μ) by ring,
      ep_rpow_combine hσ hx, show 2 * α - 2 + (α - 1) = 3 * α - 3 by ring]
  · refine integrable_epQ_odd_poly μ (p := 3 * α - 3) ((1 - q) * α ^ 2) ((1 - q) * α ^ 3)
      hσ hαpos hq (by linarith) fun x hx ↦ ?_
    rw [epParamSignedScore_sq hσ hx, epSignedScoreDerivAlpha_apply,
      show (1 - q) * (α ^ 2 * (|x - μ| / σ) ^ (2 * α - 2)) *
          (((|x - μ| / σ) ^ (α - 1) + α * (|x - μ| / σ) ^ (α - 1) * Real.log (|x - μ| / σ)) *
            Real.sign (x - μ)) =
        ((1 - q) * α ^ 2 + (1 - q) * α ^ 3 * Real.log (|x - μ| / σ)) *
          ((|x - μ| / σ) ^ (2 * α - 2) * (|x - μ| / σ) ^ (α - 1)) * Real.sign (x - μ) by ring,
      ep_rpow_combine hσ hx, show 2 * α - 2 + (α - 1) = 3 * α - 3 by ring]

private lemma integrable_epQ_dS_dS (μ : ℝ) {σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2)
    (r k : Fin 3) :
    Integrable (fun x : ℝ ↦ epScoreDerivVec μ σ α x r * epScoreDerivVec μ σ α x k *
      generalizedNormalPDFReal μ σ α x ^ (2 - q)) := by
  have hαpos : 0 < α := by linarith
  have h00 := integrable_epQ_even_poly μ (p := 2 * α - 4) (α ^ 2 * (α - 1) ^ 2 / σ ^ 2) 0 0
    hσ hαpos hq (by linarith) (G := fun x ↦ epSignedScoreDerivMu μ σ α x *
      epSignedScoreDerivMu μ σ α x * generalizedNormalPDFReal μ σ α x ^ (2 - q))
    fun x hx ↦ by rw [dMu_sq_eq hσ hx]
  have h01 := integrable_epQ_odd_poly μ (p := 2 * α - 3) (α ^ 2 * (α - 1) ^ 2 / σ ^ 2) 0
    hσ hαpos hq (by linarith) (G := fun x ↦ epSignedScoreDerivMu μ σ α x *
      epSignedScoreDerivSigma μ σ α x * generalizedNormalPDFReal μ σ α x ^ (2 - q))
    fun x hx ↦ by
      rw [epSignedScoreDerivMu_apply, epSignedScoreDerivSigma_apply,
        show -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2) *
            (-(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) =
          (α ^ 2 * (α - 1) ^ 2 / σ ^ 2 + 0 * Real.log (|x - μ| / σ)) *
            ((|x - μ| / σ) ^ (α - 2) * (|x - μ| / σ) ^ (α - 1)) * Real.sign (x - μ) by ring,
        ep_rpow_combine hσ hx, show α - 2 + (α - 1) = 2 * α - 3 by ring]
  have h02 := integrable_epQ_odd_poly μ (p := 2 * α - 3) (-(α * (α - 1) / σ))
    (-(α ^ 2 * (α - 1) / σ)) hσ hαpos hq (by linarith)
    (G := fun x ↦ epSignedScoreDerivMu μ σ α x *
      epSignedScoreDerivAlpha μ σ α x * generalizedNormalPDFReal μ σ α x ^ (2 - q))
    fun x hx ↦ by
      rw [epSignedScoreDerivMu_apply, epSignedScoreDerivAlpha_apply,
        show -(α * (α - 1) / σ) * (|x - μ| / σ) ^ (α - 2) *
            (((|x - μ| / σ) ^ (α - 1) + α * (|x - μ| / σ) ^ (α - 1) * Real.log (|x - μ| / σ)) *
              Real.sign (x - μ)) =
          (-(α * (α - 1) / σ) + -(α ^ 2 * (α - 1) / σ) * Real.log (|x - μ| / σ)) *
            ((|x - μ| / σ) ^ (α - 2) * (|x - μ| / σ) ^ (α - 1)) * Real.sign (x - μ) by ring,
        ep_rpow_combine hσ hx, show α - 2 + (α - 1) = 2 * α - 3 by ring]
  have h11 := integrable_epQ_even_poly μ (p := 2 * α - 2) (α ^ 2 * (α - 1) ^ 2 / σ ^ 2) 0 0
    hσ hαpos hq (by linarith) (G := fun x ↦ epSignedScoreDerivSigma μ σ α x *
      epSignedScoreDerivSigma μ σ α x * generalizedNormalPDFReal μ σ α x ^ (2 - q))
    fun x hx ↦ by rw [dSigma_sq_eq hσ hx]
  have h12 := integrable_epQ_even_poly μ (p := 2 * α - 2) (-(α * (α - 1) / σ))
    (-(α ^ 2 * (α - 1) / σ)) 0 hσ hαpos hq (by linarith)
    (G := fun x ↦ epSignedScoreDerivSigma μ σ α x *
      epSignedScoreDerivAlpha μ σ α x * generalizedNormalPDFReal μ σ α x ^ (2 - q))
    fun x hx ↦ by rw [dSigma_dAlpha_eq hσ hx]
  have h22 := integrable_epQ_even_poly μ (p := 2 * α - 2) 1 (2 * α) (α ^ 2)
    hσ hαpos hq (by linarith) (G := fun x ↦ epSignedScoreDerivAlpha μ σ α x *
      epSignedScoreDerivAlpha μ σ α x * generalizedNormalPDFReal μ σ α x ^ (2 - q))
    fun x hx ↦ by rw [dAlpha_sq_eq hσ hx]
  fin_cases r <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, epScoreDerivVec_zero,
      epScoreDerivVec_one, epScoreDerivVec_two]
  exacts [h00, h01, h02, h01.congr (Eventually.of_forall fun _ ↦ by ring), h11, h12,
    h02.congr (Eventually.of_forall fun _ ↦ by ring),
    h12.congr (Eventually.of_forall fun _ ↦ by ring), h22]

/-- Genuine Lebesgue integrability of every entry `(r, k)` of `epQScoreFisherIntegrand` over
$\mathbb{R}$ for $\sigma > 0$, $\alpha > 3/2$, and $q < 2$. -/
theorem integrable_epQScoreFisherIntegrand {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α)
    (hq : q < 2) (r k : Fin 3) :
    Integrable (epQScoreFisherIntegrand q μ σ α r k) :=
  ((integrable_epQ_S2_dS μ hσ hα hq k).add (integrable_epQ_dS_dS μ hσ hα hq r k)).congr
    (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, epQScoreFisherIntegrand_apply,
      add_mul])

private lemma integral_epQScoreFisher_split {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α)
    (hq : q < 2) (r k : Fin 3) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α r k x =
      (∫ x : ℝ, (1 - q) * epParamSignedScore μ σ α x ^ 2 * epScoreDerivVec μ σ α x k *
          generalizedNormalPDFReal μ σ α x ^ (2 - q)) +
        ∫ x : ℝ, epScoreDerivVec μ σ α x r * epScoreDerivVec μ σ α x k *
          generalizedNormalPDFReal μ σ α x ^ (2 - q) := by
  simp_rw [epQScoreFisherIntegrand_apply, add_mul]
  exact integral_add (integrable_epQ_S2_dS μ hσ hα hq k) (integrable_epQ_dS_dS μ hσ hα hq r k)

private lemma ep_abs_reflect (μ x : ℝ) : |2 * μ - x - μ| = |x - μ| := by
  rw [show 2 * μ - x - μ = -(x - μ) by ring, abs_neg]

private lemma ep_sign_reflect (μ x : ℝ) : Real.sign (2 * μ - x - μ) = -Real.sign (x - μ) := by
  rw [show 2 * μ - x - μ = -(x - μ) by ring, Real.sign_neg]

private lemma ep_pdf_reflect {μ σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (x : ℝ) :
    generalizedNormalPDFReal μ σ α (2 * μ - x) = generalizedNormalPDFReal μ σ α x := by
  rw [pdf_eq_scale_exp hσ hα, pdf_eq_scale_exp hσ hα, ep_abs_reflect]

private lemma epScoreDerivVec_reflect_odd {μ σ α : ℝ} {i : Fin 3} (hi : i ≠ 0) (x : ℝ) :
    epScoreDerivVec μ σ α (2 * μ - x) i = -epScoreDerivVec μ σ α x i := by
  fin_cases i
  · exact absurd rfl hi
  · simp only [Fin.mk_one, epScoreDerivVec_one, epSignedScoreDerivSigma_apply, ep_abs_reflect,
      ep_sign_reflect]; ring
  · simp only [Fin.reduceFinMk, epScoreDerivVec_two, epSignedScoreDerivAlpha_apply, ep_abs_reflect,
      ep_sign_reflect]; ring

private lemma integral_S2_dS_eq_zero_of_ne {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 0 < α) {k : Fin 3}
    (hk : k ≠ 0) :
    ∫ x : ℝ, (1 - q) * epParamSignedScore μ σ α x ^ 2 * epScoreDerivVec μ σ α x k *
      generalizedNormalPDFReal μ σ α x ^ (2 - q) = 0 :=
  integral_eq_zero_of_odd_two_mu (μ := μ) fun x ↦ by
    rw [epScoreDerivVec_reflect_odd hk, ep_pdf_reflect hσ hα]
    simp only [epParamSignedScore_apply, ep_abs_reflect, ep_sign_reflect]; ring

private lemma integral_dS_dMu_eq_zero_of_ne {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 0 < α) {r : Fin 3}
    (hr : r ≠ 0) :
    ∫ x : ℝ, epScoreDerivVec μ σ α x r * epSignedScoreDerivMu μ σ α x *
      generalizedNormalPDFReal μ σ α x ^ (2 - q) = 0 :=
  integral_eq_zero_of_odd_two_mu (μ := μ) fun x ↦ by
    rw [epScoreDerivVec_reflect_odd hr, ep_pdf_reflect hσ hα]
    simp only [epSignedScoreDerivMu_apply, ep_abs_reflect]; ring

private lemma integral_epQ_S2_dMu_val {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, (1 - q) * epParamSignedScore μ σ α x ^ 2 * epSignedScoreDerivMu μ σ α x *
        generalizedNormalPDFReal μ σ α x ^ (2 - q) =
      -(1 - q) * (α ^ 3 * (α - 1) / σ) *
        (2 ^ (q - 1) * α ^ (1 - q) * σ ^ (q - 1) * Real.Gamma α⁻¹ ^ (q - 2) *
          (2 - q) ^ (3 / α - 3) * Real.Gamma (3 - 3 / α)) := by
  have hαpos : 0 < α := by linarith
  rw [integral_epQ_even_poly μ (p := 3 * α - 4) (-(1 - q) * (α ^ 3 * (α - 1) / σ)) 0 0
      hσ hαpos hq (by linarith) fun x hx ↦ by rw [S2_dMu_eq hσ hx]]
  have hs : (3 * α - 4 + 1) / α = 3 - 3 / α := by field_simp [hαpos.ne']; ring
  rw [show -((3 * α - 4 + 1) / α) = 3 / α - 3 by rw [hs]; ring, hs]; ring

/-- Appendix C.2, Eq. `\eqref{Esmsmq}` (repaired `-2` inside `α(...)`): exact closed form of
$E_{\mu\mu}$ for the score-$S_q$ Fisher matrix ($\sigma > 0$, $\alpha > 3/2$, $q < 2$). -/
theorem integral_epQScoreFisher_mu_mu {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 0 0 x =
      -2 ^ (q - 1) * (α - 1) * α ^ (3 - q) * σ ^ (q - 3) * (2 - q) ^ (3 / α - 3) *
        (2 + 3 * σ * (q - 1) - q + α * (-2 + 2 * σ * (1 - q) + q)) *
        Real.Gamma (2 - 3 / α) * Real.Gamma α⁻¹ ^ (q - 2) := by
  have hαpos : 0 < α := by linarith
  have hcpos : 0 < 2 - q := sub_pos.mpr hq
  rw [integral_epQScoreFisher_split hσ hα hq 0 0]
  simp only [epScoreDerivVec_zero]
  rw [integral_epQ_S2_dMu_val hσ hα hq,
    integral_epQ_even_poly μ (p := 2 * α - 4) (α ^ 2 * (α - 1) ^ 2 / σ ^ 2) 0 0
      hσ hαpos hq (by linarith) fun x hx ↦ by rw [dMu_sq_eq hσ hx]]
  have hs : (2 * α - 4 + 1) / α = 2 - 3 / α := by field_simp [hαpos.ne']; ring
  have hs2 : 0 < 2 - 3 / α := by rw [sub_pos, div_lt_iff₀ hαpos]; linarith
  have hG3 : Real.Gamma (3 - 3 / α) = (2 - 3 / α) * Real.Gamma (2 - 3 / α) := by
    rw [show (3 : ℝ) - 3 / α = (2 - 3 / α) + 1 by ring, Real.Gamma_add_one hs2.ne']
  have hc2 : (2 - q) ^ (3 / α - 2) = (2 - q) * (2 - q) ^ (3 / α - 3) := by
    rw [show (3 : ℝ) / α - 2 = 1 + (3 / α - 3) by ring, Real.rpow_add hcpos, Real.rpow_one]
  have hα3 : α ^ (3 - q) = α ^ 2 * α ^ (1 - q) := by
    rw [show (3 : ℝ) - q = 2 + (1 - q) by ring, Real.rpow_add hαpos, Real.rpow_two]
  have hσ3 : σ ^ (q - 3) = σ ^ (q - 1) / σ ^ 2 := by
    rw [show q - 3 = (q - 1) - 2 by ring, Real.rpow_sub hσ, Real.rpow_two]
  rw [show -((2 * α - 4 + 1) / α) = 3 / α - 2 by rw [hs]; ring, hs, hG3, hc2, hα3, hσ3]
  field_simp [hσ.ne', hαpos.ne']; ring

/-- Appendix C.2, Eq. `\eqref{Esmsgq}`: exact vanishing $E_{\mu\sigma} = 0$. -/
theorem integral_epQScoreFisher_mu_sigma {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 0 1 x = 0 :=
  integral_eq_zero_of_odd_two_mu (μ := μ) fun x ↦ by
    simp only [epQScoreFisherIntegrand_apply, epScoreDerivVec_zero, epScoreDerivVec_one,
      epParamSignedScore_apply, epSignedScoreDerivMu_apply, epSignedScoreDerivSigma_apply,
      ep_abs_reflect, ep_sign_reflect, ep_pdf_reflect hσ (by linarith)]; ring

/-- Appendix C.2, Eq. `\eqref{Esmalq}`: exact vanishing $E_{\mu\alpha} = 0$. -/
theorem integral_epQScoreFisher_mu_alpha {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 0 2 x = 0 :=
  integral_eq_zero_of_odd_two_mu (μ := μ) fun x ↦ by
    simp only [epQScoreFisherIntegrand_apply, epScoreDerivVec_zero, epScoreDerivVec_two,
      epParamSignedScore_apply, epSignedScoreDerivMu_apply, epSignedScoreDerivAlpha_apply,
      ep_abs_reflect, ep_sign_reflect, ep_pdf_reflect hσ (by linarith)]; ring

/-- Appendix C.2, Eq. `\eqref{Esgsmq}`: exact closed form of $E_{\sigma\mu}$ ($\sigma > 0$,
$\alpha > 3/2$, $q < 2$). -/
theorem integral_epQScoreFisher_sigma_mu {μ σ α q : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α)
    (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 1 0 x =
      α ^ (4 - q) * (1 - q) * (1 - α) * Real.Gamma (3 - 3 / α) /
        (2 ^ (1 - q) * (Real.Gamma α⁻¹ * σ) ^ (2 - q) * (2 - q) ^ (3 - 3 / α)) := by
  have hαpos : 0 < α := by linarith
  have hcpos : 0 < 2 - q := sub_pos.mpr hq
  have hGpos : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hαpos)
  rw [integral_epQScoreFisher_split hσ hα hq 1 0]
  simp only [epScoreDerivVec_zero]
  rw [integral_dS_dMu_eq_zero_of_ne hσ hαpos (by decide : (1 : Fin 3) ≠ 0), add_zero,
    integral_epQ_S2_dMu_val hσ hα hq]
  have hα4 : α ^ (4 - q) = α ^ 3 * α ^ (1 - q) := by
    rw [show (4 : ℝ) - q = 2 + 1 + (1 - q) by ring, Real.rpow_add hαpos, Real.rpow_add hαpos,
      Real.rpow_two, Real.rpow_one]; ring
  have h2 : (2 : ℝ) ^ (q - 1) = ((2 : ℝ) ^ (1 - q))⁻¹ := by
    rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg zero_le_two]
  have hGσ : (Real.Gamma α⁻¹ * σ) ^ (2 - q) = Real.Gamma α⁻¹ ^ (2 - q) * σ ^ (2 - q) :=
    Real.mul_rpow hGpos.le hσ.le
  have hGinv : Real.Gamma α⁻¹ ^ (q - 2) = (Real.Gamma α⁻¹ ^ (2 - q))⁻¹ := by
    rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg hGpos.le]
  have hσinv : σ ^ (q - 1) = σ * (σ ^ (2 - q))⁻¹ := by
    rw [show q - 1 = 1 + -(2 - q) by ring, Real.rpow_add hσ, Real.rpow_one, Real.rpow_neg hσ.le]
  have hcinv : (2 - q) ^ (3 / α - 3) = ((2 - q) ^ (3 - 3 / α))⁻¹ := by
    rw [show (3 : ℝ) / α - 3 = -(3 - 3 / α) by ring, Real.rpow_neg hcpos.le]
  rw [hα4, h2, hGσ, hGinv, hσinv, hcinv]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [hσ.ne']; ring

/-- Appendix C.2, Eq. `\eqref{Esgsgq}` (simplified Gamma form): exact closed form of
$E_{\sigma\sigma}$ in terms of $\Gamma(2 - 1/\alpha)$. -/
theorem integral_epQScoreFisher_sigma_sigma_simplified {μ σ α q : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 1 1 x =
      2 ^ (q - 1) * (α - 1) ^ 2 * α ^ (3 - q) * σ ^ (q - 3) * (2 - q) ^ (1 / α - 2) *
        Real.Gamma (2 - 1 / α) * Real.Gamma α⁻¹ ^ (q - 2) := by
  have hαpos : 0 < α := by linarith
  rw [integral_epQScoreFisher_split hσ hα hq 1 1,
    integral_S2_dS_eq_zero_of_ne hσ hαpos (by decide : (1 : Fin 3) ≠ 0), zero_add]
  simp only [epScoreDerivVec_one]
  rw [integral_epQ_even_poly μ (p := 2 * α - 2) (α ^ 2 * (α - 1) ^ 2 / σ ^ 2) 0 0
      hσ hαpos hq (by linarith) fun x hx ↦ by rw [dSigma_sq_eq hσ hx]]
  have hs : (2 * α - 2 + 1) / α = 2 - 1 / α := by field_simp [hαpos.ne']; ring
  have hα3 : α ^ (3 - q) = α ^ 2 * α ^ (1 - q) := by
    rw [show (3 : ℝ) - q = 2 + (1 - q) by ring, Real.rpow_add hαpos, Real.rpow_two]
  have hσ3 : σ ^ (q - 3) = σ ^ (q - 1) / σ ^ 2 := by
    rw [show q - 3 = (q - 1) - 2 by ring, Real.rpow_sub hσ, Real.rpow_two]
  rw [show -((2 * α - 2 + 1) / α) = 1 / α - 2 by rw [hs]; ring, hs, hα3, hσ3]; ring

/-- Appendix C.2, Eq. `\eqref{Esgsgq}` (verbatim paper form): exact closed form of
$E_{\sigma\sigma}$ matching `α ^ 2 * Γ(2 - 1/α) - (α - 1) * Γ(-1/α)`. -/
theorem integral_epQScoreFisher_sigma_sigma {μ σ α q : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 1 1 x =
      2 ^ (q - 2) * (α - 1) ^ 2 * α ^ (1 - q) * σ ^ (q - 3) * (2 - q) ^ (1 / α - 2) *
        (α ^ 2 * Real.Gamma (2 - 1 / α) - (α - 1) * Real.Gamma (-1 / α)) *
        Real.Gamma α⁻¹ ^ (q - 2) := by
  have hαpos : 0 < α := by linarith
  have hG1 : Real.Gamma (1 - 1 / α) = (-1 / α) * Real.Gamma (-1 / α) := by
    rw [show (1 : ℝ) - 1 / α = (-1 / α) + 1 by ring,
      Real.Gamma_add_one (neg_div α 1 ▸ neg_ne_zero.mpr (one_div_ne_zero hαpos.ne'))]
  have hG2 : Real.Gamma (2 - 1 / α) = (1 - 1 / α) * Real.Gamma (1 - 1 / α) := by
    have hne : 1 - 1 / α ≠ 0 := by
      have : (1 : ℝ) / α < 1 := (div_lt_one hαpos).mpr (by linarith); linarith
    rw [show (2 : ℝ) - 1 / α = (1 - 1 / α) + 1 by ring, Real.Gamma_add_one hne]
  have hcomb : α ^ 2 * Real.Gamma (2 - 1 / α) - (α - 1) * Real.Gamma (-1 / α) =
      2 * α ^ 2 * Real.Gamma (2 - 1 / α) := by
    have hrel : α ^ 2 * Real.Gamma (2 - 1 / α) = -(α - 1) * Real.Gamma (-1 / α) := by
      rw [hG2, hG1]; field_simp [hαpos.ne']
    linarith
  have h2 : (2 : ℝ) ^ (q - 1) = 2 ^ (q - 2) * 2 := by
    rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hα3 : α ^ (3 - q) = α ^ (1 - q) * α ^ 2 := by
    rw [show (3 : ℝ) - q = (1 - q) + 2 by ring, Real.rpow_add hαpos, Real.rpow_two]
  rw [integral_epQScoreFisher_sigma_sigma_simplified hσ hα hq, hcomb, h2, hα3]; ring

/-- Appendix C.2, Eq. `\eqref{Essgalq}`: exact closed form of $E_{\sigma\alpha}$ ($\sigma > 0$,
$\alpha > 3/2$, $q < 2$). -/
theorem integral_epQScoreFisher_sigma_alpha {μ σ α q : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 1 2 x =
      (2 - q) ^ (1 / α - 2) * 2 ^ (q - 1) * (α - 1) * Real.Gamma (2 - 1 / α) *
        (α / (σ * Real.Gamma α⁻¹)) ^ (2 - q) *
        (Real.log (2 - q) - Real.polygamma 0 (2 - 1 / α) - 1) := by
  have hαpos : 0 < α := by linarith
  have hGpos : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hαpos)
  rw [integral_epQScoreFisher_split hσ hα hq 1 2,
    integral_S2_dS_eq_zero_of_ne hσ hαpos (by decide : (2 : Fin 3) ≠ 0), zero_add]
  simp only [epScoreDerivVec_one, epScoreDerivVec_two]
  rw [integral_epQ_even_poly μ (p := 2 * α - 2) (-(α * (α - 1) / σ)) (-(α ^ 2 * (α - 1) / σ)) 0
      hσ hαpos hq (by linarith) (fun x hx ↦ by rw [dSigma_dAlpha_eq hσ hx]), Real.polygamma_zero]
  have hs : (2 * α - 2 + 1) / α = 2 - 1 / α := by field_simp [hαpos.ne']; ring
  have hα2 : α ^ (2 - q) = α * α ^ (1 - q) := by
    rw [show (2 : ℝ) - q = 1 + (1 - q) by ring, Real.rpow_add hαpos, Real.rpow_one]
  have hσ2 : (σ ^ (2 - q))⁻¹ = σ ^ (q - 1) / σ := by
    rw [← Real.rpow_neg hσ.le, ← Real.rpow_sub_one hσ.ne', show -(2 - q) = q - 1 - 1 by ring]
  have hG2 : (Real.Gamma α⁻¹ ^ (2 - q))⁻¹ = Real.Gamma α⁻¹ ^ (q - 2) := by
    rw [← Real.rpow_neg hGpos.le, show -(2 - q) = q - 2 by ring]
  have hfac : (α / (σ * Real.Gamma α⁻¹)) ^ (2 - q) =
      α * α ^ (1 - q) * (σ ^ (q - 1) / σ) * Real.Gamma α⁻¹ ^ (q - 2) := by
    rw [Real.div_rpow hαpos.le (by positivity), Real.mul_rpow hσ.le hGpos.le,
      div_eq_mul_inv, mul_inv, hα2, hσ2, hG2]; ring
  rw [show -((2 * α - 2 + 1) / α) = 1 / α - 2 by rw [hs]; ring, hs, hfac]
  field_simp [hαpos.ne', hσ.ne']; ring

/-- Exact identity $E_{\alpha\mu} = E_{\sigma\mu}$ for the score-$S_q$ Fisher matrix. -/
theorem epQScoreFisher_alpha_mu_eq_sigma_mu {μ σ α q : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 2 0 x =
      ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 1 0 x := by
  have hαpos : 0 < α := by linarith
  rw [integral_epQScoreFisher_split hσ hα hq 2 0, integral_epQScoreFisher_split hσ hα hq 1 0]
  simp only [epScoreDerivVec_zero]
  rw [integral_dS_dMu_eq_zero_of_ne hσ hαpos (by decide : (2 : Fin 3) ≠ 0),
    integral_dS_dMu_eq_zero_of_ne hσ hαpos (by decide : (1 : Fin 3) ≠ 0)]

/-- Appendix C.2, Eq. `\eqref{Esalmq}`: exact closed form of $E_{\alpha\mu}$ ($\sigma > 0$,
$\alpha > 3/2$, $q < 2$). -/
theorem integral_epQScoreFisher_alpha_mu {μ σ α q : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 2 0 x =
      2 ^ (q - 1) * (α - 1) * α ^ (4 - q) * σ ^ (q - 2) * (2 - q) ^ (3 / α - 3) * (q - 1) *
        Real.Gamma (3 - 3 / α) * Real.Gamma α⁻¹ ^ (q - 2) := by
  have hαpos : 0 < α := by linarith
  rw [epQScoreFisher_alpha_mu_eq_sigma_mu hσ hα hq,
    integral_epQScoreFisher_split hσ hα hq 1 0]
  simp only [epScoreDerivVec_zero]
  rw [integral_dS_dMu_eq_zero_of_ne hσ hαpos (by decide : (1 : Fin 3) ≠ 0), add_zero,
    integral_epQ_S2_dMu_val hσ hα hq]
  have hα4 : α ^ (4 - q) = α ^ 3 * α ^ (1 - q) := by
    rw [show (4 : ℝ) - q = 2 + 1 + (1 - q) by ring, Real.rpow_add hαpos, Real.rpow_add hαpos,
      Real.rpow_two, Real.rpow_one]; ring
  have hσ2 : σ ^ (q - 2) = σ ^ (q - 1) / σ := by
    rw [show q - 2 = (q - 1) - 1 by ring, Real.rpow_sub_one hσ.ne']
  rw [hα4, hσ2]; ring

/-- Exact symmetry $E_{\alpha\sigma} = E_{\sigma\alpha}$ for the score-$S_q$ Fisher matrix. -/
theorem epQScoreFisher_alpha_sigma_eq_sigma_alpha {μ σ α q : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 2 1 x =
      ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 1 2 x := by
  have hαpos : 0 < α := by linarith
  rw [integral_epQScoreFisher_split hσ hα hq 2 1, integral_epQScoreFisher_split hσ hα hq 1 2,
    integral_S2_dS_eq_zero_of_ne hσ hαpos (by decide : (1 : Fin 3) ≠ 0),
    integral_S2_dS_eq_zero_of_ne hσ hαpos (by decide : (2 : Fin 3) ≠ 0), zero_add, zero_add]
  congr 1; ext x; ring

/-- Appendix C.2, Eq. `\eqref{Esalsgq}` (repaired `- Real.polygamma 0 (2 - 1 / α)`): exact closed
form of $E_{\alpha\sigma}$ ($\sigma > 0$, $\alpha > 3/2$, $q < 2$). -/
theorem integral_epQScoreFisher_alpha_sigma {μ σ α q : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 2 1 x =
      2 ^ (q - 1) * (α - 1) * (σ / α) ^ (q - 2) * (2 - q) ^ (1 / α - 2) *
        Real.Gamma (2 - 1 / α) * Real.Gamma α⁻¹ ^ (q - 2) *
        (Real.log (2 - q) - 1 - Real.polygamma 0 (2 - 1 / α)) := by
  have hαpos : 0 < α := by linarith
  have hGpos : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hαpos)
  rw [epQScoreFisher_alpha_sigma_eq_sigma_alpha hσ hα hq,
    integral_epQScoreFisher_sigma_alpha hσ hα hq]
  have hratio : (α / (σ * Real.Gamma α⁻¹)) ^ (2 - q) =
      (σ / α) ^ (q - 2) * Real.Gamma α⁻¹ ^ (q - 2) := by
    rw [Real.div_rpow hαpos.le (by positivity), Real.mul_rpow hσ.le hGpos.le,
      Real.div_rpow hσ.le hαpos.le, show q - 2 = -(2 - q) by ring,
      Real.rpow_neg hσ.le, Real.rpow_neg hαpos.le, Real.rpow_neg hGpos.le]
    field_simp [(Real.rpow_pos_of_pos hαpos _).ne', (Real.rpow_pos_of_pos hσ _).ne',
      (Real.rpow_pos_of_pos hGpos _).ne']
  rw [hratio]; ring

/-- Appendix C.2, Eq. `\eqref{Esalalq}`: exact closed form of $E_{\alpha\alpha}$ ($\sigma > 0$,
$\alpha > 3/2$, $q < 2$). -/
theorem integral_epQScoreFisher_alpha_alpha {μ σ α q : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (hq : q < 2) :
    ∫ x : ℝ, epQScoreFisherIntegrand q μ σ α 2 2 x =
      (2 * σ / α) ^ (q - 1) * (2 - q) ^ (1 / α - 2) * Real.Gamma (2 - 1 / α) *
        Real.Gamma α⁻¹ ^ (q - 2) *
        ((Real.log (2 - q) - 1) ^ 2 -
          2 * (Real.log (2 - q) - 1) * Real.polygamma 0 (2 - 1 / α) +
          Real.polygamma 0 (2 - 1 / α) ^ 2 + Real.polygamma 1 (2 - 1 / α)) := by
  have hαpos : 0 < α := by linarith
  rw [integral_epQScoreFisher_split hσ hα hq 2 2,
    integral_S2_dS_eq_zero_of_ne hσ hαpos (by decide : (2 : Fin 3) ≠ 0), zero_add]
  simp only [epScoreDerivVec_two]
  rw [integral_epQ_even_poly μ (p := 2 * α - 2) 1 (2 * α) (α ^ 2)
      hσ hαpos hq (by linarith) (fun x hx ↦ by rw [dAlpha_sq_eq hσ hx]), Real.polygamma_zero]
  have hs : (2 * α - 2 + 1) / α = 2 - 1 / α := by field_simp [hαpos.ne']; ring
  have hpre : (2 * σ / α) ^ (q - 1) = 2 ^ (q - 1) * α ^ (1 - q) * σ ^ (q - 1) := by
    rw [Real.div_rpow (by positivity) hαpos.le, Real.mul_rpow zero_le_two hσ.le,
      div_eq_mul_inv, ← Real.rpow_neg hαpos.le, show -(q - 1) = 1 - q by ring]
    ring
  rw [show -((2 * α - 2 + 1) / α) = 1 / α - 2 by rw [hs]; ring, hs, hpre]
  field_simp [hαpos.ne']; ring

/-- Appendix C.2, $q = 1$ specialization corollary (line 562): at $q = 1$, $E_{\sigma\mu} =
E_{\alpha\mu} = 0$ and $E_{\mu\mu}, E_{\sigma\sigma}, E_{\alpha\alpha} > 0$ for $\sigma > 0$ and
$\alpha > 3/2$. -/
theorem epQScoreFisher_q_one_specialization {μ σ α : ℝ} (hσ : 0 < σ) (hα : 3 / 2 < α) :
    (∫ x : ℝ, epQScoreFisherIntegrand 1 μ σ α 1 0 x) = 0 ∧
    (∫ x : ℝ, epQScoreFisherIntegrand 1 μ σ α 2 0 x) = 0 ∧
    0 < (∫ x : ℝ, epQScoreFisherIntegrand 1 μ σ α 0 0 x) ∧
    0 < (∫ x : ℝ, epQScoreFisherIntegrand 1 μ σ α 1 1 x) ∧
    0 < (∫ x : ℝ, epQScoreFisherIntegrand 1 μ σ α 2 2 x) := by
  have hαpos : 0 < α := by linarith
  have hq : (1 : ℝ) < 2 := by norm_num
  have hGinv : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hαpos)
  have hG23 : 0 < Real.Gamma (2 - 3 / α) :=
    Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_iff₀ hαpos]; linarith)
  have hs21 : 0 < 2 - 1 / α := by rw [sub_pos, div_lt_iff₀ hαpos]; linarith
  have hG21 : 0 < Real.Gamma (2 - 1 / α) := Real.Gamma_pos_of_pos hs21
  have htri : 0 < Real.polygamma 1 (2 - 1 / α) := by
    simpa only [show (1 : ℕ) + 1 = 2 from rfl, neg_one_sq, one_mul] using
      Real.neg_one_pow_mul_polygamma_pos (m := 1) le_rfl hs21
  have hαm1 : 0 < (α - 1) ^ 2 := sq_pos_of_pos (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_epQScoreFisher_sigma_mu hσ hα hq]; norm_num
  · rw [integral_epQScoreFisher_alpha_mu hσ hα hq]; norm_num
  · rw [integral_epQScoreFisher_mu_mu hσ hα hq]
    have hfac :
        -2 ^ ((1 : ℝ) - 1) * (α - 1) * α ^ ((3 : ℝ) - 1) * σ ^ ((1 : ℝ) - 3) *
          (2 - 1) ^ (3 / α - 3) * (2 + 3 * σ * (1 - 1) - 1 + α * (-2 + 2 * σ * (1 - 1) + 1)) *
          Real.Gamma (2 - 3 / α) * Real.Gamma α⁻¹ ^ ((1 : ℝ) - 2) =
        (α - 1) ^ 2 * α ^ (2 : ℝ) * σ ^ (-2 : ℝ) * Real.Gamma (2 - 3 / α) *
          Real.Gamma α⁻¹ ^ (-1 : ℝ) := by
      rw [show (1 : ℝ) - 1 = 0 by ring, show (3 : ℝ) - 1 = 2 by ring,
        show (1 : ℝ) - 3 = -2 by ring, show (2 : ℝ) - 1 = 1 by ring,
        show (1 : ℝ) - 2 = -1 by ring, Real.rpow_zero, Real.one_rpow]
      ring
    rw [hfac]
    have := Real.rpow_pos_of_pos hαpos 2
    have := Real.rpow_pos_of_pos hσ (-2)
    have := Real.rpow_pos_of_pos hGinv (-1)
    positivity
  · rw [integral_epQScoreFisher_sigma_sigma_simplified hσ hα hq]
    have := Real.rpow_pos_of_pos zero_lt_two ((1 : ℝ) - 1)
    have := Real.rpow_pos_of_pos hαpos ((3 : ℝ) - 1)
    have := Real.rpow_pos_of_pos hσ ((1 : ℝ) - 3)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 - 1) (1 / α - 2)
    have := Real.rpow_pos_of_pos hGinv ((1 : ℝ) - 2)
    positivity
  · rw [integral_epQScoreFisher_alpha_alpha hσ hα hq]
    have hbr :
        (Real.log (2 - 1) - 1) ^ 2 -
            2 * (Real.log (2 - 1) - 1) * Real.polygamma 0 (2 - 1 / α) +
            Real.polygamma 0 (2 - 1 / α) ^ 2 + Real.polygamma 1 (2 - 1 / α) =
          (Real.polygamma 0 (2 - 1 / α) + 1) ^ 2 + Real.polygamma 1 (2 - 1 / α) := by
      norm_num [Real.log_one]; ring
    rw [hbr]
    have hbr_pos : 0 < (Real.polygamma 0 (2 - 1 / α) + 1) ^ 2 + Real.polygamma 1 (2 - 1 / α) :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) htri
    have := Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hσ) hαpos) ((1 : ℝ) - 1)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 - 1) (1 / α - 2)
    have := Real.rpow_pos_of_pos hGinv ((1 : ℝ) - 2)
    positivity

end AppendixC2

end Papers.arxiv_2102_03262
