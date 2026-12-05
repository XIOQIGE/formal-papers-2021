module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_11126.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Dynamical Equivalence and Reformulated Elastic Ball Equations

Formalization of Section 2.2 of Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`).

## Main declarations

* **Dynamical constitutive coefficients `\widehat{a}` and `\widehat{b}`**:
  - `aHat`, `bHat`: the coefficients `\widehat{a}(δ, η) = ∂_δ \widehat{p}_\mathrm{rad}(δ, η)` and
    `\widehat{b}(δ, η)` from `\label{abc}`, extended by `0` on `δ = η`.
  - `contDiffOn_aHat`, `IsElasticConstitutive.contDiffOn_aHat`: `C¹` regularity of `\widehat{a}`
    on `(0, ∞)²`.
  - `IsElasticConstitutive.tendsto_bHat_diag`, `IsElasticConstitutive.tendsto_bHat_diag_uncurry`:
    one-variable and joint diagonal limits `\widehat{b}(δ, η) → 0`.
* **Derivatives of the average density `η`**:
  - `hasDerivAt_avgDensity`: radial derivative `∂_r η = -(3 / r) (η - δ)`.
  - `avgDensity_timeDeriv_eq`, `avgDensity_advection_eq`: time derivative `∂_t η = -3 (u / r) δ`
    and advection identity `∂_t η + u ∂_r η = -3 (u / r) η`.
* **Reformulated motion equations**:
  - `IsElasticMotionEq`, `isElasticBallWith_isBallMotionEq_iff`: equivalence between
    `IsBallMotionEq` and the `(δ, η, u)` equations `\label{continuityeq}`–`\label{equ}`.
* **Dynamic equivalence**:
  - `AreDynamicallyEquivalent`, equivalence-relation lemmas,
    `areDynamicallyEquivalent_iff_of_same_params`, `areDynamicallyEquivalent_iff`, and
    `areDynamicallyEquivalent_fluid_eq`.
  - `exists_fluidConstitutive_areDynamicallyEquivalent_of_bHat_zero`: every hyperelastic
    constitutive function with `\widehat{b} ≡ 0` is dynamically equivalent to a fluid constitutive
    function.

## Source correspondence

* `Polytropic_prestressed12.tex` §2.2:
  - Equations `\label{sssystem2}` — `IsElasticMotionEq`,
    `isElasticBallWith_isBallMotionEq_iff`.
  - Equation `\label{abc}` — `aHat`, `bHat`, `contDiffOn_aHat`.
  - Equation `\label{eqseta}` — `hasDerivAt_avgDensity`, `avgDensity_timeDeriv_eq`,
    `avgDensity_advection_eq`.
  - Equation `\label{bzero}` — `IsElasticConstitutive.tendsto_bHat_diag`,
    `IsElasticConstitutive.tendsto_bHat_diag_uncurry`.
  - Definition (line 581) — `AreDynamicallyEquivalent`, `areDynamicallyEquivalent_fluid_eq`.
  - Lemma `\label{dyneqlemma}` — `areDynamicallyEquivalent_iff_of_same_params`,
    `areDynamicallyEquivalent_iff`.
  - Lemma `\label{bfluid}` — `exists_fluidConstitutive_areDynamicallyEquivalent_of_bHat_zero`.

## Formalization Notes

* In Lemma `\label{dyneqlemma}` (`Polytropic_prestressed12.tex`, lines 586–596), the proof uses
  `\eqref{condpress}` with a shared bulk modulus `κ` and Poisson ratio `ν` to deduce `q'(1) = 0`.
  When both elastic constitutive functions share `(κ, ν)`, `q'(1) = 0` holds
  (`areDynamicallyEquivalent_iff_of_same_params`); for general elastic constitutive functions with
  possibly distinct parameters `(κ, ν)` and `(κ', ν')`, only `q(1) = 0` holds in general
  (`areDynamicallyEquivalent_iff`).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Papers.arxiv_2104_11126

/-! ### 1. Dynamical Coefficients `aHat` and `bHat` -/

section DynamicalCoeffs

private lemma isOpen_posProd : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  isOpen_Ioi.prod isOpen_Ioi

/-- Dynamical pressure-gradient coefficient `\widehat{a}(δ, η) = ∂_δ \widehat{p}_\mathrm{rad}(δ, η)`
from `\label{abc}` (`Polytropic_prestressed12.tex`, line 560). -/
def aHat (pRad : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ := partialDelta pRad δ η

/-- Defining equation for `aHat`. -/
theorem aHat_def (pRad : ℝ → ℝ → ℝ) (δ η : ℝ) : aHat pRad δ η = partialDelta pRad δ η := rfl

/-- Dynamical shear coefficient `\widehat{b}(δ, η)` from `\label{abc}`
(`Polytropic_prestressed12.tex`, line 560), extended by its limiting value `0` on `δ = η`. -/
def bHat (pRad pTan : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  if δ = η then 0 else 2 * (pTan δ η - pRad δ η) / (η - δ) + 3 * partialEta pRad δ η

/-- Defining equation for `bHat`. -/
theorem bHat_def (pRad pTan : ℝ → ℝ → ℝ) (δ η : ℝ) :
    bHat pRad pTan δ η =
      if δ = η then 0 else 2 * (pTan δ η - pRad δ η) / (η - δ) + 3 * partialEta pRad δ η := rfl

/-- On the isotropic diagonal `δ = η`, `bHat` vanishes. -/
@[simp, grind =]
theorem bHat_diag (pRad pTan : ℝ → ℝ → ℝ) (δ : ℝ) : bHat pRad pTan δ δ = 0 := by
  simp [bHat_def]

/-- Off the diagonal (`δ ≠ η`), `bHat` equals the difference-quotient formula from `\label{abc}`. -/
theorem bHat_of_ne {pRad pTan : ℝ → ℝ → ℝ} {δ η : ℝ} (hne : δ ≠ η) :
    bHat pRad pTan δ η = 2 * (pTan δ η - pRad δ η) / (η - δ) + 3 * partialEta pRad δ η := by
  simp [bHat_def, hne]

/-- If `pRad` is `C²` on `(0, ∞)²`, then `aHat pRad` is `C¹` on `(0, ∞)²`. -/
theorem contDiffOn_aHat {pRad : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 (Function.uncurry pRad) (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    ContDiffOn ℝ 1 (Function.uncurry (aHat pRad)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  (contDiffOn_partialDelta (n := 1) hp).congr fun p _ ↦ by
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, aHat_def]

/-- For an elastic constitutive function `(pRad, pTan)`, `aHat pRad` is `C¹` on `(0, ∞)²`. -/
theorem IsElasticConstitutive.contDiffOn_aHat {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) :
    ContDiffOn ℝ 1 (Function.uncurry (aHat pRad)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  Papers.arxiv_2104_11126.contDiffOn_aHat h.contDiffOn_pRad

private lemma diffAt_uncurry_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    DifferentiableAt ℝ (Function.uncurry f) (δ, η) :=
  (hf.differentiableOn (by positivity) (δ, η) ⟨hδ, hη⟩).differentiableAt
    (isOpen_posProd.mem_nhds ⟨hδ, hη⟩)

private lemma diffAt_fst_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : DifferentiableAt ℝ (fun s ↦ f s η) δ :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry (diffAt_uncurry_pos hn hf hδ hη)).differentiableAt

private lemma diffAt_snd_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : DifferentiableAt ℝ (f δ) η :=
  (TauCeti.hasDerivAt_timeSlice_uncurry (diffAt_uncurry_pos hn hf hδ hη)).differentiableAt

private lemma seg_pos_of_mem_Icc {δ η t : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < η + t * (δ - η) := by
  have : η + t * (δ - η) = (1 - t) * η + t * δ := by ring
  rw [this]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using hη
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hη.le) (mul_pos ht0 hδ)

/-- Joint diagonal limit `\label{bzero}` (`Polytropic_prestressed12.tex`, line 570): for any
elastic constitutive function `(pRad, pTan)` and `δ₀ > 0`, `bHat pRad pTan (δ, η) → 0` as
`(δ, η) → (δ₀, δ₀)`. -/
theorem IsElasticConstitutive.tendsto_bHat_diag_uncurry {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    Tendsto (Function.uncurry (bHat pRad pTan)) (𝓝 (δ₀, δ₀)) (𝓝 0) := by
  let D : ℝ → ℝ → ℝ := fun s r ↦ pTan s r - pRad s r
  let J : ℝ → ℝ → ℝ := fun δ η ↦ ∫ t in (0 : ℝ)..1, partialDelta D (η + t * (δ - η)) η
  have hDc2 : ContDiffOn ℝ 2 (Function.uncurry D) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    h.contDiffOn_pTan.sub h.contDiffOn_pRad
  have hdD_c1 := contDiffOn_partialDelta (n := 1) hDc2
  let U : Set (ℝ × ℝ) := Set.Ioo (δ₀ / 2) (3 * δ₀ / 2) ×ˢ Set.Ioo (δ₀ / 2) (3 * δ₀ / 2)
  have hδ₀U : (δ₀, δ₀) ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hrep : ∀ p ∈ U, bHat pRad pTan p.1 p.2 = -2 * J p.1 p.2 + 3 * partialEta pRad p.1 p.2 := by
    rintro ⟨δ, η⟩ ⟨⟨hδ1, _⟩, ⟨hη1, _⟩⟩
    have hδ : 0 < δ := by linarith
    have hη : 0 < η := by linarith
    by_cases hEq : δ = η
    · subst hEq
      have hDat := diffAt_uncurry_pos (by norm_num) hDc2 hδ hδ
      have hcur : HasDerivAt (fun s : ℝ ↦ (s, s)) (1, 1) δ :=
        (hasDerivAt_id δ).prodMk (hasDerivAt_id δ)
      have hdiag : HasDerivAt (fun s ↦ D s s) (fderiv ℝ (Function.uncurry D) (δ, δ) (1, 1)) δ :=
        hDat.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, s)) δ hcur
      have hzero : (fun s ↦ D s s) =ᶠ[𝓝 δ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hδ] with s hs; simp [D, h.pRad_diag_eq_pTan hs]
      have hz : fderiv ℝ (Function.uncurry D) (δ, δ) (1, 1) = 0 := by
        rw [← hdiag.deriv, hzero.deriv_eq, deriv_const]
      have hsplit : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsplit, map_add, ← partialDelta_eq_fderiv hDat, ← partialEta_eq_fderiv hDat] at hz
      have hpeD : partialEta D δ δ = partialEta pTan δ δ - partialEta pRad δ δ := by
        have h1 := (diffAt_snd_pos (by norm_num) h.contDiffOn_pTan hδ hδ).hasDerivAt
        have h2 := (diffAt_snd_pos (by norm_num) h.contDiffOn_pRad hδ hδ).hasDerivAt
        rw [partialEta_def, partialEta_def, partialEta_def]
        exact (h1.sub h2).deriv
      have hlin := h.partialEta_diag_add_two_mul hδ
      have hJdiag : J δ δ = partialDelta D δ δ := by simp [J]
      rw [bHat_diag, hJdiag]; linarith
    · have hline : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ D (η + s * (δ - η)) η)
          ((δ - η) * partialDelta D (η + t * (δ - η)) η) t := fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hd : HasDerivAt (fun s ↦ D s η) (partialDelta D (η + t * (δ - η)) η)
            (η + t * (δ - η)) := by
          rw [partialDelta_def]
          exact (diffAt_fst_pos (by norm_num) hDc2
            (seg_pos_of_mem_Icc hδ hη ht) hη).hasDerivAt
        have hlin : HasDerivAt (fun s ↦ η + s * (δ - η)) (δ - η) t := by
          simpa using ((hasDerivAt_id t).mul_const (δ - η)).const_add η
        simpa [Function.comp_def, mul_comm] using hd.comp t hlin
      have hint : IntervalIntegrable (fun t ↦ (δ - η) * partialDelta D (η + t * (δ - η)) η)
          volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun t ↦ Function.uncurry (partialDelta D)
            (η + t * (δ - η), η)) (Set.Icc 0 1) :=
          hdD_c1.continuousOn.comp ((continuous_const.add
            (continuous_id.mul continuous_const)).prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨seg_pos_of_mem_Icc hδ hη ht, hη⟩
        exact continuousOn_const.mul (by simpa [Function.uncurry] using hcomp)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hline hint
      rw [intervalIntegral.integral_const_mul] at hftc
      have hDeta : D η η = 0 := by simp [D, h.pRad_diag_eq_pTan hη]
      have hDsub : pTan δ η - pRad δ η = (δ - η) * J δ η := by simpa [D, J, hDeta] using hftc.symm
      rw [bHat_of_ne hEq, hDsub]
      have hne : η - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      field_simp; ring
  let W : Set ((ℝ × ℝ) × ℝ) := { q | 0 < q.1.2 + q.2 * (q.1.1 - q.1.2) ∧ 0 < q.1.2 }
  have hW_open : IsOpen W :=
    (isOpen_Ioi.preimage (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
      q.1.2 + q.2 * (q.1.1 - q.1.2))).inter
      (isOpen_Ioi.preimage (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ q.1.2))
  have hF_cont : ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ ↦ partialDelta D (q.1.2 + q.2 * (q.1.1 - q.1.2)) q.1.2) W :=
    hdD_c1.continuousOn.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
      (q.1.2 + q.2 * (q.1.1 - q.1.2), q.1.2)).continuousOn fun _ hq ↦ ⟨hq.1, hq.2⟩
  have hJ_cont : ContinuousAt (Function.uncurry J) (δ₀, δ₀) := by
    have hc := TauCeti.continuousAt_integral_smul_of_continuousOn
      (μ := (volume : Measure unitInterval)) (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val)
      (integrable_const 1) continuous_subtype_val hW_open hF_cont (x₀ := (δ₀, δ₀))
      fun y ↦ ⟨by simpa using hδ₀, hδ₀⟩
    exact hc.congr (Eventually.of_forall fun ⟨δ, η⟩ ↦ by
      simp [J, TauCeti.intervalIntegral_eq_integral_unitInterval])
  have hpe_cont : ContinuousAt (Function.uncurry (partialEta pRad)) (δ₀, δ₀) :=
    (contDiffOn_partialEta (n := 1) h.contDiffOn_pRad).continuousOn.continuousAt
      (isOpen_posProd.mem_nhds ⟨hδ₀, hδ₀⟩)
  have hcomb : ContinuousAt (fun p : ℝ × ℝ ↦ -2 * J p.1 p.2 + 3 * partialEta pRad p.1 p.2)
      (δ₀, δ₀) := (continuousAt_const.mul hJ_cont).add (continuousAt_const.mul hpe_cont)
  have hval0 : -2 * J δ₀ δ₀ + 3 * partialEta pRad δ₀ δ₀ = 0 := by
    rw [← hrep (δ₀, δ₀) hδ₀U, bHat_diag]
  have htend : Tendsto (fun p : ℝ × ℝ ↦ -2 * J p.1 p.2 + 3 * partialEta pRad p.1 p.2)
      (𝓝 (δ₀, δ₀)) (𝓝 0) := by rw [← hval0]; exact hcomb.tendsto
  exact htend.congr'
    (eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hδ₀U) fun p hp ↦ (hrep p hp).symm)

/-- One-variable diagonal limit `\label{bzero}` (`Polytropic_prestressed12.tex`, line 570):
for any elastic constitutive function `(pRad, pTan)` and `η > 0`,
`bHat pRad pTan δ η → 0` as `δ → η`. -/
theorem IsElasticConstitutive.tendsto_bHat_diag {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun δ ↦ bHat pRad pTan δ η) (𝓝 η) (𝓝 0) :=
  (h.tendsto_bHat_diag_uncurry hη).comp
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto)

end DynamicalCoeffs

/-! ### 2. Radial and Material Time Derivatives of the Average Density `η` -/

section AvgDensityDerivs

private lemma continuousOn_slice_pos {T : ℝ} {R : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (ballRegionClosed T R))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ContinuousOn (g t) (Set.Icc 0 (R t)) :=
  hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht, hs⟩

private lemma contDiffOn_slice_Ico {T : ℝ} {R : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (ballRegionOpen T R))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ContDiffOn ℝ 1 (g t) (Set.Ico 0 (R t)) :=
  hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hs ↦ ⟨ht, hs⟩

private lemma differentiableAt_slice_Ioo {T : ℝ} {R : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (ballRegionOpen T R))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {r : ℝ} (hr : r ∈ Set.Ioo 0 (R t)) :
    DifferentiableAt ℝ (g t) r :=
  (((contDiffOn_slice_Ico hg ht).mono Set.Ioo_subset_Ico_self).differentiableOn
    one_ne_zero r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)

/-- Radial derivative of the average density `η` from `\label{eqseta}`
(`Polytropic_prestressed12.tex`, line 564): `∂_r η(t, r) = -(3 / r) (η(t, r) - δ(t, r))`. -/
theorem hasDerivAt_avgDensity {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u)
    (hK : 0 < K) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {r : ℝ} (hr : r ∈ Set.Ioo 0 (R t)) :
    HasDerivAt (avgDensity K rho t) (-(3 / r) * (avgDensity K rho t r - rho t r / K)) r := by
  rcases (isStronglyRegularBallWith_def T R rho pRad pTan u).1 hball with
    ⟨_, _, _, _, ⟨hrho_cont, _⟩, _⟩
  have hrho_slice := continuousOn_slice_pos hrho_cont ht
  have hint : IntervalIntegrable (fun s ↦ rho t s * s ^ 2) volume 0 r :=
    ((hrho_slice.mono (Set.Icc_subset_Icc_right hr.2.le)).mul
      (continuous_id.pow 2).continuousOn).intervalIntegrable_of_Icc hr.1.le
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ rho t s * s ^ 2) (𝓝 r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      ((hrho_slice.mono Set.Ioo_subset_Icc_self).mul (continuous_id.pow 2).continuousOn) r hr
  have hcat : ContinuousAt (fun s ↦ rho t s * s ^ 2) r :=
    ((hrho_slice.mono Set.Ioo_subset_Icc_self).mul
      (continuous_id.pow 2).continuousOn).continuousAt (Ioo_mem_nhds hr.1 hr.2)
  have hF := intervalIntegral.integral_hasDerivAt_right hint hmeas hcat
  have hrne : r ≠ 0 := hr.1.ne'
  have hG : HasDerivAt (fun s ↦ 3 / (K * s ^ 3)) (-(9 / (K * r ^ 4))) r :=
    ((hasDerivAt_const r 3).div ((hasDerivAt_pow 3 r).const_mul K)
      (mul_ne_zero hK.ne' (pow_ne_zero 3 hrne))).congr_deriv (by field_simp; ring)
  have hev : avgDensity K rho t =ᶠ[𝓝 r]
      fun s ↦ (3 / (K * s ^ 3)) * ∫ x in (0 : ℝ)..s, rho t x * x ^ 2 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact avgDensity_eq_integral hK.ne' rho t hs.1.ne'
  refine ((hG.mul hF).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [avgDensity_eq_integral hK.ne' rho t hrne]; field_simp; ring

private lemma ballRegion_timeNbhd {T : ℝ} {R : ℝ → ℝ}
    (hT : 0 < T) (hR_cont : ContinuousOn R (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {r : ℝ} (hr : r ∈ Set.Ioo 0 (R t)) :
    ∃ a b : ℝ, a < b ∧ t ∈ Set.Icc a b ∧ Set.Icc a b ⊆ Set.Icc 0 T ∧
      Set.Icc a b ∈ 𝓝[Set.Icc 0 T] t ∧ Set.Icc a b ×ˢ Set.Icc 0 r ⊆ ballRegionOpen T R := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hR_cont t ht).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hr.2))
  let a : ℝ := max 0 (t - δ / 2)
  let b : ℝ := min T (t + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [max_eq_left (by linarith)]; exact lt_min hT (by linarith)
    · exact lt_of_lt_of_le (max_lt ht0 (by linarith)) (le_min ht.2 (by linarith))
  have htJ : t ∈ Set.Icc a b :=
    ⟨max_le ht.1 (sub_le_self t (half_pos hδ).le),
      le_min ht.2 (le_add_of_nonneg_right (half_pos hδ).le)⟩
  have hJ_sub : Set.Icc a b ⊆ Set.Icc 0 T := fun τ hτ ↦
    ⟨(le_max_left _ _).trans hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hJ_nhds : Set.Icc a b ∈ 𝓝[Set.Icc 0 T] t := by
    refine mem_of_superset (inter_mem_nhdsWithin (Set.Icc 0 T)
      (Metric.ball_mem_nhds t (half_pos hδ))) ?_
    rintro τ ⟨hτI, hτB⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτB
    exact ⟨max_le hτI.1 (by linarith), le_min hτI.2 (by linarith)⟩
  have hprod_sub : Set.Icc a b ×ˢ Set.Icc 0 r ⊆ ballRegionOpen T R := by
    rintro ⟨τ, s⟩ ⟨hτ, hs⟩
    have hτI := hJ_sub hτ
    have hτ_ball : τ ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : t - δ / 2 ≤ τ := (le_max_right 0 (t - δ / 2)).trans hτ.1
      have h2 : τ ≤ t + δ / 2 := hτ.2.trans (min_le_right T (t + δ / 2))
      constructor <;> linarith
    rw [mem_ballRegionOpen]
    exact ⟨hτI, hs.1, lt_of_le_of_lt hs.2 (hball ⟨hτ_ball, hτI⟩)⟩
  exact ⟨a, b, hab, htJ, hJ_sub, hJ_nhds, hprod_sub⟩

private lemma intervalIntegral_eq_mul_unitInterval (f : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∫ s in (0 : ℝ)..r, f s = r * ∫ y : unitInterval, f (r * (y : ℝ)) := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (fun y ↦ f (r * y))]
  have hcomp := intervalIntegral.integral_comp_mul_left f hr (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

/-- Time derivative of the average density `η` from `\label{eqseta}`
(`Polytropic_prestressed12.tex`, line 564): `∂_t η(t, r) = -3 (u(t, r) / r) δ(t, r)`. -/
theorem avgDensity_timeDeriv_eq {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u f : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u)
    (hmot : IsBallMotionEq T R rho pRad pTan u f)
    (hK : 0 < K) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {r : ℝ} (hr : r ∈ Set.Ioo 0 (R t)) :
    HasDerivWithinAt (fun τ ↦ avgDensity K rho τ r)
      (-3 * (u t r / r) * (rho t r / K)) (Set.Icc 0 T) t := by
  rcases (isStronglyRegularBallWith_def T R rho pRad pTan u).1 hball with
    ⟨hT, _, hR_c1, _, ⟨_, hrho_c1⟩, _, _, ⟨_, hu_c1⟩, _⟩
  obtain ⟨a, b, hab, htJ, _, hJ_nhds, hprod_sub⟩ :=
    ballRegion_timeNbhd hT hR_c1.continuousOn ht hr
  let J : Set ℝ := Set.Icc a b
  let W : Set (ℝ × ℝ) := J ×ˢ Set.Icc 0 r
  have hW_ud : UniqueDiffOn ℝ W := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hr.1)
  have hrho_W : ContDiffOn ℝ 1 (Function.uncurry rho) W := hrho_c1.mono hprod_sub
  have hy_mem : ∀ y : unitInterval, r * (y : ℝ) ∈ Set.Icc 0 r := fun y ↦
    ⟨mul_nonneg hr.1.le y.2.1, mul_le_of_le_one_right hr.1.le y.2.2⟩
  have hg_int : Integrable (fun y : unitInterval ↦ (r * (y : ℝ)) ^ 2) volume :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_support_subset_isCompact isCompact_univ fun _ _ ↦ Set.mem_univ _))
  have hFderiv := Convex.hasFDerivWithinAt_integral_smul_of_contDiffOn
    (μ := (volume : Measure unitInterval)) (g := fun y : unitInterval ↦ (r * (y : ℝ)) ^ 2)
    (ι := fun y : unitInterval ↦ r * (y : ℝ)) (F := Function.uncurry rho)
    hg_int (by fun_prop) (convex_Icc a b) hW_ud hrho_W
    (fun τ hτ y ↦ ⟨hτ, hy_mem y⟩) htJ (uniqueDiffOn_Icc hab t htJ)
  have hpart : ∀ s ∈ Set.Icc 0 r, HasFDerivWithinAt (fun τ ↦ rho τ s)
      ((fderivWithin ℝ (Function.uncurry rho) W (t, s)).comp (.inl ℝ ℝ ℝ)) J t := fun s hs ↦
    ((hrho_W.differentiableOn one_ne_zero _ ⟨htJ, hs⟩).hasFDerivWithinAt.comp t
      (hasFDerivAt_prodMk_left t s).hasFDerivWithinAt fun τ' hτ' ↦ ⟨hτ', hs⟩)
  have hd_eq : ∀ s ∈ Set.Icc 0 r,
      derivWithin (fun τ ↦ rho τ s) J t = derivWithin (fun τ ↦ rho τ s) (Set.Icc 0 T) t :=
    fun s hs ↦ ((hpart s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t htJ)).trans
      (((hpart s hs).hasDerivWithinAt.mono_of_mem_nhdsWithin hJ_nhds).derivWithin
        (uniqueDiffOn_Icc hT t ht)).symm
  have hDerivJ : HasDerivWithinAt
      (fun τ ↦ ∫ y : unitInterval, (r * (y : ℝ)) ^ 2 • rho τ (r * (y : ℝ)) ∂volume)
      (∫ y : unitInterval, (r * (y : ℝ)) ^ 2 *
        derivWithin (fun τ ↦ rho τ (r * (y : ℝ))) (Set.Icc 0 T) t ∂volume) J t := by
    have hF' := (ContinuousLinearMap.precomp ℝ (.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
      (hrho_W.continuousOn_fderivWithin hW_ud le_rfl)
    have hsub : ContinuousOn (fun y : unitInterval ↦
        fderivWithin ℝ (fun τ ↦ rho τ (r * (y : ℝ))) J t) Set.univ :=
      (hF'.comp (continuous_const.prodMk (by fun_prop)).continuousOn
        fun y _ ↦ ⟨htJ, hy_mem y⟩).congr fun y _ ↦
        (hpart _ (hy_mem y)).fderivWithin (uniqueDiffOn_Icc hab t htJ)
    have hintD : Integrable (fun y : unitInterval ↦
        (r * (y : ℝ)) ^ 2 • fderivWithin ℝ (fun τ ↦ rho τ (r * (y : ℝ))) J t)
        (volume : Measure unitInterval) :=
      ((by fun_prop : Continuous fun y : unitInterval ↦ (r * (y : ℝ)) ^ 2).smul
        (continuousOn_univ.1 hsub)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_univ fun _ _ ↦ Set.mem_univ _)
    refine hFderiv.hasDerivWithinAt.congr_deriv ?_
    change (∫ y : unitInterval,
        (r * (y : ℝ)) ^ 2 • fderivWithin ℝ (fun τ ↦ rho τ (r * (y : ℝ))) J t) 1 = _
    rw [ContinuousLinearMap.integral_apply hintD 1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [fderivWithin_derivWithin, hd_eq _ (hy_mem y)]
  have hDeriv_int : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..r, rho τ s * s ^ 2)
      (∫ s in (0 : ℝ)..r, derivWithin (fun τ ↦ rho τ s) (Set.Icc 0 T) t * s ^ 2)
      (Set.Icc 0 T) t := by
    have hmul_r := (hDerivJ.mono_of_mem_nhdsWithin hJ_nhds).const_mul r
    have hfn_eq : (fun τ ↦ r * ∫ y : unitInterval, (r * (y : ℝ)) ^ 2 • rho τ (r * (y : ℝ))) =
        fun τ ↦ ∫ s in (0 : ℝ)..r, rho τ s * s ^ 2 := by
      ext τ; rw [intervalIntegral_eq_mul_unitInterval (fun s ↦ rho τ s * s ^ 2) hr.1.ne']
      congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [mul_comm])
    rw [hfn_eq] at hmul_r
    refine hmul_r.congr_deriv ?_
    rw [intervalIntegral_eq_mul_unitInterval
      (fun s ↦ derivWithin (fun τ ↦ rho τ s) (Set.Icc 0 T) t * s ^ 2) hr.1.ne']
    congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 * rho t x * u t x
  have hφ_c1 : ContDiffOn ℝ 1 φ (Set.Icc 0 r) :=
    ((contDiffOn_id.pow 2).mul ((contDiffOn_slice_Ico hrho_c1 ht).mono
      (Set.Icc_subset_Ico_right hr.2))).mul ((contDiffOn_slice_Ico hu_c1 ht).mono
      (Set.Icc_subset_Ico_right hr.2))
  let φ' : ℝ → ℝ := derivWithin φ (Set.Icc 0 r)
  have hφ'_cont := hφ_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hr.1) le_rfl
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 r, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hd : DifferentiableAt ℝ φ s :=
      ((hφ_c1.mono Set.Ioo_subset_Icc_self).differentiableOn one_ne_zero s hs).differentiableAt
        (isOpen_Ioo.mem_nhds hs)
    have hdw : deriv φ s = φ' s :=
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hr.1 s (Set.Ioo_subset_Icc_self hs))).symm
    rw [← hdw]; exact hd.hasDerivAt
  have hφ_int : ∫ s in (0 : ℝ)..r, φ' s = r ^ 2 * rho t r * u t r := by
    have hint_φ' : IntervalIntegrable φ' volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr hφ'_cont.integrableOn_Icc
    simpa [φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
      hφ_c1.continuousOn hφ_deriv hint_φ'
  have hint_eq : ∫ s in (0 : ℝ)..r, derivWithin (fun τ ↦ rho τ s) (Set.Icc 0 T) t * s ^ 2 =
      -(r ^ 2 * rho t r * u t r) := by
    have hne_r : ∀ᵐ s ∂volume, s ≠ r := ae_iff.mpr (by simp)
    have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 r →
        derivWithin (fun τ ↦ rho τ s) (Set.Icc 0 T) t * s ^ 2 = -φ' s := by
      filter_upwards [hne_r] with s hs_ne hs_Ioc
      have hs_Ioo : s ∈ Set.Ioo 0 r := ⟨hs_Ioc.1, lt_of_le_of_ne hs_Ioc.2 hs_ne⟩
      have hcont_eq := ((isBallMotionEq_def T R rho pRad pTan u f).1 hmot t ht s
        ⟨hs_Ioo.1, hs_Ioo.2.trans hr.2⟩).1
      have hs0 : s ≠ 0 := hs_Ioo.1.ne'
      have h1 : derivWithin (fun τ ↦ rho τ s) (Set.Icc 0 T) t = -(1 / s ^ 2) * deriv φ s := by
        linarith [hcont_eq]
      rw [h1, (hφ_deriv s hs_Ioo).deriv]; field_simp
    have hcongr := intervalIntegral.integral_congr_ae (μ := volume) (a := 0) (b := r)
      (by rw [Set.uIoc_of_le hr.1.le]; exact hae)
    rw [hcongr, intervalIntegral.integral_neg, hφ_int]
  have havg_eq : (fun τ ↦ avgDensity K rho τ r) =
      fun τ ↦ (3 / (K * r ^ 3)) * ∫ s in (0 : ℝ)..r, rho τ s * s ^ 2 := by
    ext τ; exact avgDensity_eq_integral hK.ne' rho τ hr.1.ne'
  rw [havg_eq]
  refine (hDeriv_int.const_mul (3 / (K * r ^ 3))).congr_deriv ?_
  rw [hint_eq]; have hrne : r ≠ 0 := hr.1.ne'; have hKne : K ≠ 0 := hK.ne'; field_simp

/-- Advection identity for `η` from `\label{eqseta}` (`Polytropic_prestressed12.tex`, line 564):
`∂_t η + u ∂_r η = -3 (u / r) η`. -/
theorem avgDensity_advection_eq {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u f : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u)
    (hmot : IsBallMotionEq T R rho pRad pTan u f)
    (hK : 0 < K) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {r : ℝ} (hr : r ∈ Set.Ioo 0 (R t)) :
    derivWithin (fun τ ↦ avgDensity K rho τ r) (Set.Icc 0 T) t +
        u t r * deriv (avgDensity K rho t) r = -3 * (u t r / r) * avgDensity K rho t r := by
  have hT : 0 < T := ((isStronglyRegularBallWith_def T R rho pRad pTan u).1 hball).1
  rw [(avgDensity_timeDeriv_eq hball hmot hK ht hr).derivWithin (uniqueDiffOn_Icc hT t ht),
    (hasDerivAt_avgDensity hball hK ht hr).deriv]
  ring

end AvgDensityDerivs

/-! ### 3. Reformulated Elastic Motion Equations -/

section ElasticMotionEq

/-- Spherically symmetric continuity and momentum equations `\label{sssystem2}`
(`Polytropic_prestressed12.tex`, lines 546–549) in the dimensionless variables
`δ = ρ / K`, `η = avgDensity K ρ`, and velocity `u`. -/
def IsElasticMotionEq (K T : ℝ) (R : ℝ → ℝ)
    (rho u pRadHat pTanHat f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
    derivWithin (fun τ ↦ rho τ r / K) (Set.Icc 0 T) t +
      (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * (rho t s / K) * u t s) r = 0 ∧
    K * (rho t r / K) * (derivWithin (fun τ ↦ u τ r) (Set.Icc 0 T) t +
        u t r * deriv (u t) r) =
      -aHat pRadHat (rho t r / K) (avgDensity K rho t r) *
          deriv (fun s ↦ rho t s / K) r +
        bHat pRadHat pTanHat (rho t r / K) (avgDensity K rho t r) *
          ((avgDensity K rho t r - rho t r / K) / r) +
        K * (rho t r / K) * f t r

/-- Defining equation for `IsElasticMotionEq`. -/
theorem isElasticMotionEq_def (K T : ℝ) (R : ℝ → ℝ)
    (rho u pRadHat pTanHat f : ℝ → ℝ → ℝ) :
    IsElasticMotionEq K T R rho u pRadHat pTanHat f ↔
      ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
        derivWithin (fun τ ↦ rho τ r / K) (Set.Icc 0 T) t +
          (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * (rho t s / K) * u t s) r = 0 ∧
        K * (rho t r / K) * (derivWithin (fun τ ↦ u τ r) (Set.Icc 0 T) t +
            u t r * deriv (u t) r) =
          -aHat pRadHat (rho t r / K) (avgDensity K rho t r) *
              deriv (fun s ↦ rho t s / K) r +
            bHat pRadHat pTanHat (rho t r / K) (avgDensity K rho t r) *
              ((avgDensity K rho t r - rho t r / K) / r) +
            K * (rho t r / K) * f t r := Iff.rfl

/-- Equivalence between the primitive Eulerian equations `IsBallMotionEq` and the dimensionless
elastic equations `IsElasticMotionEq` on any elastic ball. -/
theorem isElasticBallWith_isBallMotionEq_iff {K P T : ℝ} {R : ℝ → ℝ}
    {rho pRad pTan u pRadHat pTanHat f : ℝ → ℝ → ℝ}
    (hel : IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat) :
    IsBallMotionEq T R rho pRad pTan u f ↔
      IsElasticMotionEq K T R rho u pRadHat pTanHat f := by
  rcases (isElasticBallWith_def K P T R rho pRad pTan u pRadHat pTanHat).1 hel with
    ⟨hK, _, hball, ⟨κ, ν, hconst⟩, heos⟩
  rcases (isStronglyRegularBallWith_def T R rho pRad pTan u).1 hball with
    ⟨_, _, _, hpos, ⟨_, hrho_c1⟩, _, _, _⟩
  have hKne : K ≠ 0 := hK.ne'
  have hcont_iff : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
      (derivWithin (fun τ ↦ rho τ r) (Set.Icc 0 T) t +
        (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * rho t s * u t s) r = 0) ↔
      (derivWithin (fun τ ↦ rho τ r / K) (Set.Icc 0 T) t +
        (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * (rho t s / K) * u t s) r = 0) := by
    intro t _ r _
    have hdt : derivWithin (fun τ ↦ rho τ r / K) (Set.Icc 0 T) t =
        derivWithin (fun τ ↦ rho τ r) (Set.Icc 0 T) t / K := by
      simp only [div_eq_mul_inv]; exact derivWithin_mul_const_field K⁻¹
    have hdr : deriv (fun s ↦ s ^ 2 * (rho t s / K) * u t s) r =
        deriv (fun s ↦ s ^ 2 * rho t s * u t s) r / K := by
      have heq : (fun s ↦ s ^ 2 * (rho t s / K) * u t s) =
          fun s ↦ (s ^ 2 * rho t s * u t s) * K⁻¹ := by ext s; ring
      rw [heq, deriv_mul_const_field, div_eq_mul_inv]
    rw [hdt, hdr]
    have hdiv : derivWithin (fun τ ↦ rho τ r) (Set.Icc 0 T) t / K +
        1 / r ^ 2 * (deriv (fun s ↦ s ^ 2 * rho t s * u t s) r / K) =
        (derivWithin (fun τ ↦ rho τ r) (Set.Icc 0 T) t +
          1 / r ^ 2 * deriv (fun s ↦ s ^ 2 * rho t s * u t s) r) / K := by ring
    exact ⟨fun h ↦ by rw [hdiv, h, zero_div],
      fun h ↦ (div_eq_zero_iff.mp (hdiv.symm.trans h)).resolve_right hKne⟩
  have hmom_iff : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
      (rho t r * (derivWithin (fun τ ↦ u τ r) (Set.Icc 0 T) t + u t r * deriv (u t) r) =
        -deriv (pRad t) r + (2 / r) * (pTan t r - pRad t r) + rho t r * f t r) ↔
      (K * (rho t r / K) * (derivWithin (fun τ ↦ u τ r) (Set.Icc 0 T) t +
          u t r * deriv (u t) r) =
        -aHat pRadHat (rho t r / K) (avgDensity K rho t r) * deriv (fun s ↦ rho t s / K) r +
          bHat pRadHat pTanHat (rho t r / K) (avgDensity K rho t r) *
            ((avgDensity K rho t r - rho t r / K) / r) + K * (rho t r / K) * f t r) := by
    intro t ht r hr
    let δ : ℝ := rho t r / K
    let η : ℝ := avgDensity K rho t r
    have hδ_pos : 0 < δ := div_pos (hpos t ht r ⟨hr.1.le, hr.2⟩).1 hK
    have hη_pos : 0 < η := hball.avgDensity_pos hK ht ⟨hr.1, hr.2.le⟩
    have hpRad_ev : pRad t =ᶠ[𝓝 r]
        fun s ↦ P + pRadHat (rho t s / K) (avgDensity K rho t s) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs; exact (heos t ht s hs).1
    have hrho_diff := (differentiableAt_slice_Ioo hrho_c1 ht hr).div_const K
    have heta_deriv := hasDerivAt_avgDensity hball hK ht hr
    have hpHat_diff := diffAt_uncurry_pos (by norm_num) hconst.contDiffOn_pRad hδ_pos hη_pos
    have hcomp : HasDerivAt (fun s ↦ P + pRadHat (rho t s / K) (avgDensity K rho t s))
        (aHat pRadHat δ η * deriv (fun s ↦ rho t s / K) r +
          partialEta pRadHat δ η * (-(3 / r) * (η - δ))) r := by
      have hfull := (hpHat_diff.hasFDerivAt.comp_hasDerivAt r
        (hrho_diff.hasDerivAt.prodMk heta_deriv)).const_add P
      refine hfull.congr_deriv ?_
      have hv : (deriv (fun s ↦ rho t s / K) r, -(3 / r) * (η - δ)) =
          deriv (fun s ↦ rho t s / K) r • ((1 : ℝ), (0 : ℝ)) +
            (-(3 / r) * (η - δ)) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← partialDelta_eq_fderiv hpHat_diff, ← partialEta_eq_fderiv hpHat_diff, aHat_def]
      ring
    have hdp : deriv (pRad t) r = aHat pRadHat δ η * deriv (fun s ↦ rho t s / K) r -
        3 * partialEta pRadHat δ η * ((η - δ) / r) := by
      rw [hpRad_ev.deriv_eq, hcomp.deriv]; ring
    have hpdiff : pTan t r - pRad t r = pTanHat δ η - pRadHat δ η := by
      rw [(heos t ht r hr).1, (heos t ht r hr).2]; ring
    have hrhs : -deriv (pRad t) r + (2 / r) * (pTan t r - pRad t r) =
        -aHat pRadHat δ η * deriv (fun s ↦ rho t s / K) r +
          bHat pRadHat pTanHat δ η * ((η - δ) / r) := by
      rw [hdp, hpdiff]
      by_cases hEq : δ = η
      · rw [hEq, bHat_diag, hconst.pRad_diag_eq_pTan hη_pos, sub_self]; simp
      · rw [bHat_of_ne hEq]
        have hne : η - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
        have hrne : r ≠ 0 := hr.1.ne'
        field_simp; ring
    simp only [mul_div_cancel₀ _ hKne]; rw [hrhs]
  rw [isBallMotionEq_def, isElasticMotionEq_def]
  exact ⟨fun h t ht r hr ↦ ⟨(hcont_iff t ht r hr).1 (h t ht r hr).1,
      (hmom_iff t ht r hr).1 (h t ht r hr).2⟩,
    fun h t ht r hr ↦ ⟨(hcont_iff t ht r hr).2 (h t ht r hr).1,
      (hmom_iff t ht r hr).2 (h t ht r hr).2⟩⟩

end ElasticMotionEq

/-! ### 4. Dynamic Equivalence (`\label{dyneqlemma}` and `\label{bfluid}`) -/

section DynamicalEquivalence

/-- Two constitutive functions `(pRad, pTan)` and `(pTildeRad, pTildeTan)` are dynamically
equivalent (`Polytropic_prestressed12.tex`, line 581) if their coefficients `aHat` and `bHat`
agree on `(0, ∞)²`. -/
def AreDynamicallyEquivalent (pRad pTan pTildeRad pTildeTan : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∀ η > 0,
    aHat pRad δ η = aHat pTildeRad δ η ∧ bHat pRad pTan δ η = bHat pTildeRad pTildeTan δ η

/-- Defining equation for `AreDynamicallyEquivalent`. -/
theorem areDynamicallyEquivalent_def (pRad pTan pTildeRad pTildeTan : ℝ → ℝ → ℝ) :
    AreDynamicallyEquivalent pRad pTan pTildeRad pTildeTan ↔
      ∀ δ > 0, ∀ η > 0,
        aHat pRad δ η = aHat pTildeRad δ η ∧
        bHat pRad pTan δ η = bHat pTildeRad pTildeTan δ η := Iff.rfl

/-- Reflexivity of `AreDynamicallyEquivalent`. -/
@[simp]
theorem areDynamicallyEquivalent_refl (pRad pTan : ℝ → ℝ → ℝ) :
    AreDynamicallyEquivalent pRad pTan pRad pTan := fun _ _ _ _ ↦ ⟨rfl, rfl⟩

/-- Symmetry of `AreDynamicallyEquivalent`. -/
theorem areDynamicallyEquivalent_symm {pRad pTan pTildeRad pTildeTan : ℝ → ℝ → ℝ}
    (h : AreDynamicallyEquivalent pRad pTan pTildeRad pTildeTan) :
    AreDynamicallyEquivalent pTildeRad pTildeTan pRad pTan := fun δ hδ η hη ↦
  let h1 := (areDynamicallyEquivalent_def _ _ _ _).1 h δ hδ η hη; ⟨h1.1.symm, h1.2.symm⟩

/-- Transitivity of `AreDynamicallyEquivalent`. -/
theorem areDynamicallyEquivalent_trans {p₁ p₂ q₁ q₂ r₁ r₂ : ℝ → ℝ → ℝ}
    (h12 : AreDynamicallyEquivalent p₁ p₂ q₁ q₂)
    (h23 : AreDynamicallyEquivalent q₁ q₂ r₁ r₂) : AreDynamicallyEquivalent p₁ p₂ r₁ r₂ :=
  fun δ hδ η hη ↦
    let ha := (areDynamicallyEquivalent_def _ _ _ _).1 h12 δ hδ η hη
    let hb := (areDynamicallyEquivalent_def _ _ _ _).1 h23 δ hδ η hη
    ⟨ha.1.trans hb.1, ha.2.trans hb.2⟩

/-- `AreDynamicallyEquivalent` as an `Equivalence` on constitutive pairs `(pRad, pTan)`. -/
theorem equivalence_areDynamicallyEquivalent :
    Equivalence (fun a b : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) ↦
      AreDynamicallyEquivalent a.1 a.2 b.1 b.2) :=
  ⟨fun a ↦ areDynamicallyEquivalent_refl a.1 a.2, fun h ↦ areDynamicallyEquivalent_symm h,
   fun h1 h2 ↦ areDynamicallyEquivalent_trans h1 h2⟩

private lemma eq_const_on_Ioi_of_deriv_eq_zero {g : ℝ → ℝ}
    (hg_diff : ∀ s > 0, DifferentiableAt ℝ g s) (hg_zero : ∀ s > 0, deriv g s = 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : g x = g y := by
  have hlt : ∀ a b : ℝ, 0 < a → a < b → g a = g b := fun a b ha hab ↦ by
    have hc : ContinuousOn g (Set.Icc a b) := fun s hs ↦
      (hg_diff s (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Set.Ioo a b, HasDerivAt g 0 s := fun s hs ↦ by
      rw [← hg_zero s (lt_trans ha hs.1)]; exact (hg_diff s (lt_trans ha hs.1)).hasDerivAt
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hab hc hd
    have hsub : g b - g a = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt x y hx hxy
  · rfl
  · exact (hlt y x hy hyx).symm

private lemma partialEta_eq_add_deriv {pRad pTildeRad : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (hp2 : ContDiffOn ℝ 2 (Function.uncurry pTildeRad) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hq : ContDiffOn ℝ 2 q (Set.Ioi 0)) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (heq : ∀ r > 0, pRad δ r = pTildeRad δ r + q r) :
    partialEta pRad δ η = partialEta pTildeRad δ η + deriv q η := by
  have hev : pRad δ =ᶠ[𝓝 η] fun r ↦ pTildeRad δ r + q r := by
    filter_upwards [Ioi_mem_nhds hη] with r hr; exact heq r hr
  have hd2 := (diffAt_snd_pos (by norm_num) hp2 hδ hη).hasDerivAt
  have hdq := (hq.differentiableOn (by norm_num) η hη).differentiableAt (isOpen_Ioi.mem_nhds hη)
  rw [partialEta_def, hev.deriv_eq, partialEta_def]
  exact (hd2.add hdq.hasDerivAt).deriv

/-- Sharp characterization of dynamic equivalence (`\label{dyneqlemma}`, general `(κ, ν)` and
`(κ', ν')`): two elastic constitutive functions are dynamically equivalent iff they differ by a
`C²` function `q : (0, ∞) → ℝ` with `q 1 = 0` in the form `\label{dynequiv}`. -/
theorem areDynamicallyEquivalent_iff {κ ν κ' ν' : ℝ}
    {pRad pTan pTildeRad pTildeTan : ℝ → ℝ → ℝ}
    (h1 : IsElasticConstitutive κ ν pRad pTan)
    (h2 : IsElasticConstitutive κ' ν' pTildeRad pTildeTan) :
    AreDynamicallyEquivalent pRad pTan pTildeRad pTildeTan ↔
      ∃ q : ℝ → ℝ, ContDiffOn ℝ 2 q (Set.Ioi 0) ∧ q 1 = 0 ∧
        ∀ δ > 0, ∀ η > 0,
          pRad δ η = pTildeRad δ η + q η ∧
          pTan δ η = pTildeTan δ η + q η - (3 / 2) * (η - δ) * deriv q η := by
  constructor
  · intro heq
    let q : ℝ → ℝ := fun η ↦ pRad 1 η - pTildeRad 1 η
    have hq_c2 : ContDiffOn ℝ 2 q (Set.Ioi 0) :=
      (h1.contDiffOn_pRad.comp (contDiff_prodMk_right 1).contDiffOn
        fun _ hη ↦ ⟨zero_lt_one, hη⟩).sub
        (h2.contDiffOn_pRad.comp (contDiff_prodMk_right 1).contDiffOn
          fun _ hη ↦ ⟨zero_lt_one, hη⟩)
    have h1_nat := ((isElasticConstitutive_def _ _ _ _).1 h1).2.2.2.2.2.2.1
    have h2_nat := ((isElasticConstitutive_def _ _ _ _).1 h2).2.2.2.2.2.2.1
    have hq1 : q 1 = 0 := by simp [q, h1_nat, h2_nat]
    have hrad : ∀ δ > 0, ∀ η > 0, pRad δ η = pTildeRad δ η + q η := fun δ hδ η hη ↦ by
      let g : ℝ → ℝ := fun s ↦ pRad s η - pTildeRad s η
      have hg_diff : ∀ s > 0, DifferentiableAt ℝ g s := fun s hs ↦
        (diffAt_fst_pos (by norm_num) h1.contDiffOn_pRad hs hη).sub
          (diffAt_fst_pos (by norm_num) h2.contDiffOn_pRad hs hη)
      have hg_zero : ∀ s > 0, deriv g s = 0 := fun s hs ↦ by
        have hd1 := (diffAt_fst_pos (by norm_num) h1.contDiffOn_pRad hs hη).hasDerivAt
        have hd2 := (diffAt_fst_pos (by norm_num) h2.contDiffOn_pRad hs hη).hasDerivAt
        have ha := ((areDynamicallyEquivalent_def _ _ _ _).1 heq s hs η hη).1
        rw [aHat_def, aHat_def, partialDelta_def, partialDelta_def] at ha
        have hsub : (fun s ↦ pRad s η - pTildeRad s η) =
            (fun s ↦ pRad s η) - (fun s ↦ pTildeRad s η) := rfl
        change deriv (fun s ↦ pRad s η - pTildeRad s η) s = 0
        rw [hsub, (hd1.sub hd2).deriv, ha, sub_self]
      linarith [eq_const_on_Ioi_of_deriv_eq_zero hg_diff hg_zero hδ zero_lt_one]
    refine ⟨q, hq_c2, hq1, fun δ hδ η hη ↦ ⟨hrad δ hδ η hη, ?_⟩⟩
    by_cases hEq : δ = η
    · subst hEq; rw [← h1.pRad_diag_eq_pTan hδ, ← h2.pRad_diag_eq_pTan hδ, hrad δ hδ δ hδ]; ring
    · have hpe := partialEta_eq_add_deriv h2.contDiffOn_pRad hq_c2 hδ hη (hrad δ hδ)
      have hb := ((areDynamicallyEquivalent_def _ _ _ _).1 heq δ hδ η hη).2
      rw [bHat_of_ne hEq, bHat_of_ne hEq, hrad δ hδ η hη, hpe] at hb
      have hne : η - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      have hmul := congrArg (fun x ↦ x * ((η - δ) / 2))
        (by linarith : 2 * (pTan δ η - (pTildeRad δ η + q η)) / (η - δ) + 3 * deriv q η =
          2 * (pTildeTan δ η - pTildeRad δ η) / (η - δ))
      field_simp at hmul; linarith
  · rintro ⟨q, hq_c2, _, hform⟩
    rw [areDynamicallyEquivalent_def]
    intro δ hδ η hη
    have hrad_ev : (fun s ↦ pRad s η) =ᶠ[𝓝 δ] fun s ↦ pTildeRad s η + q η := by
      filter_upwards [Ioi_mem_nhds hδ] with s hs; exact (hform s hs η hη).1
    have ha : aHat pRad δ η = aHat pTildeRad δ η := by
      have hd2 := (diffAt_fst_pos (by norm_num) h2.contDiffOn_pRad hδ hη).hasDerivAt
      rw [aHat_def, aHat_def, partialDelta_def, partialDelta_def, hrad_ev.deriv_eq]
      exact (hd2.add_const (q η)).deriv
    refine ⟨ha, ?_⟩
    by_cases hEq : δ = η
    · subst hEq; rw [bHat_diag, bHat_diag]
    · have hpe := partialEta_eq_add_deriv h2.contDiffOn_pRad hq_c2 hδ hη
        (fun r hr ↦ (hform δ hδ r hr).1)
      rw [bHat_of_ne hEq, bHat_of_ne hEq, (hform δ hδ η hη).1, (hform δ hδ η hη).2, hpe]
      have hne : η - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      field_simp; ring

/-- Lemma `\label{dyneqlemma}` (`Polytropic_prestressed12.tex`, line 586) for two elastic
constitutive functions sharing the same material parameters `(κ, ν)`: they are dynamically
equivalent iff they differ as in `\label{dynequiv}` with `q 1 = 0` and `deriv q 1 = 0`. -/
theorem areDynamicallyEquivalent_iff_of_same_params {κ ν : ℝ}
    {pRad pTan pTildeRad pTildeTan : ℝ → ℝ → ℝ}
    (h1 : IsElasticConstitutive κ ν pRad pTan)
    (h2 : IsElasticConstitutive κ ν pTildeRad pTildeTan) :
    AreDynamicallyEquivalent pRad pTan pTildeRad pTildeTan ↔
      ∃ q : ℝ → ℝ, ContDiffOn ℝ 2 q (Set.Ioi 0) ∧ q 1 = 0 ∧ deriv q 1 = 0 ∧
        ∀ δ > 0, ∀ η > 0,
          pRad δ η = pTildeRad δ η + q η ∧
          pTan δ η = pTildeTan δ η + q η - (3 / 2) * (η - δ) * deriv q η := by
  constructor
  · intro heq
    obtain ⟨q, hq_c2, hq1, hform⟩ := (areDynamicallyEquivalent_iff h1 h2).1 heq
    have hpe := partialEta_eq_add_deriv h2.contDiffOn_pRad hq_c2
      zero_lt_one zero_lt_one (fun r hr ↦ (hform 1 zero_lt_one r hr).1)
    have hl1 := ((isElasticConstitutive_def _ _ _ _).1 h1).2.2.2.2.2.2.2.2.2.1
    have hl2 := ((isElasticConstitutive_def _ _ _ _).1 h2).2.2.2.2.2.2.2.2.2.1
    have hpe_eq : partialEta pRad 1 1 = partialEta pTildeRad 1 1 :=
      mul_left_cancel₀ (inv_ne_zero h1.kappa_pos.ne') (hl1.trans hl2.symm)
    exact ⟨q, hq_c2, hq1, by linarith, hform⟩
  · rintro ⟨q, hq_c2, hq1, _, hform⟩
    exact (areDynamicallyEquivalent_iff h1 h2).2 ⟨q, hq_c2, hq1, hform⟩

/-- Dynamically equivalent fluid constitutive functions are identical on `(0, ∞)²`
(`Polytropic_prestressed12.tex`, line 585). -/
theorem areDynamicallyEquivalent_fluid_eq {pRad pTan pTildeRad pTildeTan : ℝ → ℝ → ℝ}
    (hf1 : IsFluidConstitutive pRad pTan) (hf2 : IsFluidConstitutive pTildeRad pTildeTan)
    (heq : AreDynamicallyEquivalent pRad pTan pTildeRad pTildeTan) :
    ∀ δ > 0, ∀ η > 0, pRad δ η = pTildeRad δ η ∧ pTan δ η = pTildeTan δ η := by
  rcases (isFluidConstitutive_def _ _).1 hf1 with ⟨⟨κ, ν, h1⟩, ⟨pHat, hp1⟩⟩
  rcases (isFluidConstitutive_def _ _).1 hf2 with ⟨⟨κ', ν', h2⟩, ⟨pTildeHat, hp2⟩⟩
  obtain ⟨q, _, hq1, hform⟩ := (areDynamicallyEquivalent_iff h1 h2).1 heq
  have hq0 : ∀ η > 0, q η = 0 := fun η hη ↦ by
    have h1η := (hform 1 zero_lt_one η hη).1
    have h11 := (hform 1 zero_lt_one 1 zero_lt_one).1
    rw [(hp1 1 zero_lt_one η hη).1, (hp2 1 zero_lt_one η hη).1] at h1η
    rw [(hp1 1 zero_lt_one 1 zero_lt_one).1, (hp2 1 zero_lt_one 1 zero_lt_one).1, hq1] at h11
    linarith
  intro δ hδ η hη
  have hrad : pRad δ η = pTildeRad δ η := by rw [(hform δ hδ η hη).1, hq0 η hη, add_zero]
  refine ⟨hrad, ?_⟩
  rw [(hp1 δ hδ η hη).2, ← (hp1 δ hδ η hη).1, hrad, (hp2 δ hδ η hη).1, ← (hp2 δ hδ η hη).2]

private lemma partialEta_aHat_mul_eq_zero {κ ν : ℝ} {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRad pTan) (hhyp : IsHyperelasticWith pRad pTan wHat)
    (hb : ∀ δ > 0, ∀ η > 0, bHat pRad pTan δ η = 0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    δ * (η - δ) * partialEta (aHat pRad) δ η = 0 := by
  rcases (isHyperelasticWith_def _ _ _).1 hhyp with ⟨hw_c3, _, hw_eq⟩
  have hrel : ∀ s > 0, ∀ r > 0,
      (r - s) * partialEta pRad s r + s * r * partialEta wHat s r = 0 := fun s hs r hr ↦ by
    by_cases hEq : s = r
    · subst hEq
      have hdiag := hel.pRad_diag_eq_pTan hs
      have htan := (hw_eq s hs s hs).2
      have hw0 : partialEta wHat s s = 0 :=
        (mul_eq_zero.mp (by linarith : (3 / 2) * s * s * partialEta wHat s s = 0)).resolve_left
          (by positivity)
      rw [sub_self, zero_mul, zero_add, hw0, mul_zero]
    · have hb0 := hb s hs r hr
      rw [bHat_of_ne hEq, (hw_eq s hs r hr).2] at hb0
      have hne : r - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      have hmul := congrArg (fun x ↦ x * ((r - s) / 3)) hb0
      field_simp at hmul; linarith
  have hcomm_rad : partialDelta (partialEta pRad) δ η = partialEta (aHat pRad) δ η := by
    rw [← partialEta_partialDelta_eq_partialDelta_partialEta hel.contDiffOn_pRad hδ hη]; rfl
  have hcomm_w : partialDelta (partialEta wHat) δ η = partialEta pRad δ η / δ ^ 2 := by
    rw [← partialEta_partialDelta_eq_partialDelta_partialEta (hw_c3.of_le (by norm_num)) hδ hη]
    have hev : partialDelta wHat δ =ᶠ[𝓝 η] fun r ↦ pRad δ r / δ ^ 2 := by
      filter_upwards [Ioi_mem_nhds hη] with r hr
      have hd2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
      rw [(hw_eq δ hδ r hr).1]; field_simp
    rw [partialEta_def, hev.deriv_eq, deriv_div_const, partialEta_def]
  have hd_eq : HasDerivAt
      (fun x ↦ (η - x) * partialEta pRad x η + x * η * partialEta wHat x η)
      ((-1) * partialEta pRad δ η + (η - δ) * partialDelta (partialEta pRad) δ η +
        η * partialEta wHat δ η + δ * η * partialDelta (partialEta wHat) δ η) δ := by
    have hd1 : HasDerivAt (fun x ↦ partialEta pRad x η)
        (partialDelta (partialEta pRad) δ η) δ := by
      rw [partialDelta_def]
      exact (diffAt_fst_pos (by norm_num)
        (contDiffOn_partialEta (n := 1) hel.contDiffOn_pRad) hδ hη).hasDerivAt
    have hd2 : HasDerivAt (fun x ↦ partialEta wHat x η)
        (partialDelta (partialEta wHat) δ η) δ := by
      rw [partialDelta_def]
      exact (diffAt_fst_pos (by norm_num)
        (contDiffOn_partialEta (n := 1) (hw_c3.of_le (by norm_num))) hδ hη).hasDerivAt
    have hsum := (((hasDerivAt_const δ η).sub (hasDerivAt_id δ)).mul hd1).add
      (((hasDerivAt_id δ).mul_const η).mul hd2)
    refine hsum.congr_deriv ?_
    dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring
  have hzero_ev : (fun x ↦ (η - x) * partialEta pRad x η + x * η * partialEta wHat x η) =ᶠ[𝓝 δ]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hδ] with x hx; exact hrel x hx η hη
  have hderiv0 : (-1) * partialEta pRad δ η + (η - δ) * partialDelta (partialEta pRad) δ η +
      η * partialEta wHat δ η + δ * η * partialDelta (partialEta wHat) δ η = 0 := by
    rw [← hd_eq.deriv, hzero_ev.deriv_eq, deriv_const]
  rw [hcomm_rad, hcomm_w] at hderiv0
  have hmul_δ : δ * ((-1) * partialEta pRad δ η + (η - δ) * partialEta (aHat pRad) δ η +
      η * partialEta wHat δ η + δ * η * (partialEta pRad δ η / δ ^ 2)) = 0 := by
    rw [hderiv0, mul_zero]
  have hδne : δ ≠ 0 := hδ.ne'; have hrel0 := hrel δ hδ η hη; field_simp at hmul_δ; linarith

private lemma partialEta_aHat_eq_zero_of_isHyperelastic_of_bHat_zero
    {κ ν : ℝ} {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRad pTan) (hhyp : IsHyperelasticWith pRad pTan wHat)
    (hb : ∀ δ > 0, ∀ η > 0, bHat pRad pTan δ η = 0)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : partialEta (aHat pRad) δ η = 0 := by
  have hoff : ∀ r > 0, r ≠ δ → partialEta (aHat pRad) δ r = 0 := fun r hr hne ↦
    (mul_eq_zero.mp (partialEta_aHat_mul_eq_zero hel hhyp hb hδ hr)).resolve_left
      (mul_ne_zero hδ.ne' (sub_ne_zero.mpr hne))
  by_cases hEq : η = δ
  · rw [hEq]
    have hcont := (contDiffOn_partialEta (n := 0) hel.contDiffOn_aHat).continuousOn
    have hcat : ContinuousAt (partialEta (aHat pRad) δ) δ :=
      (hcont.continuousAt (x := (δ, δ)) (isOpen_posProd.mem_nhds ⟨hδ, hδ⟩)).comp
        (continuousAt_const.prodMk continuousAt_id)
    have ht0 : Tendsto (partialEta (aHat pRad) δ) (𝓝[>] δ) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hoff r (lt_trans hδ hr) hr.ne').symm
    exact tendsto_nhds_unique (hcat.tendsto.mono_left nhdsWithin_le_nhds) ht0
  · exact hoff η hη hEq

/-- Lemma `\label{bfluid}` (`Polytropic_prestressed12.tex`, line 597): every hyperelastic
constitutive function satisfying `\widehat{b} ≡ 0` on `(0, ∞)²` is dynamically equivalent to a
fluid constitutive function. -/
theorem exists_fluidConstitutive_areDynamicallyEquivalent_of_bHat_zero
    {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRad pTan) (hhyp : IsHyperelastic pRad pTan)
    (hb : ∀ δ > 0, ∀ η > 0, bHat pRad pTan δ η = 0) :
    ∃ pTildeRad pTildeTan, IsFluidConstitutive pTildeRad pTildeTan ∧
      AreDynamicallyEquivalent pRad pTan pTildeRad pTildeTan := by
  rcases (isHyperelastic_def _ _).1 hhyp with ⟨wHat, hw⟩
  have ha_indep : ∀ δ > 0, ∀ η > 0, aHat pRad δ η = aHat pRad δ 1 := fun δ hδ η hη ↦
    eq_const_on_Ioi_of_deriv_eq_zero
      (fun r hr ↦ diffAt_snd_pos le_rfl hel.contDiffOn_aHat hδ hr)
      (fun r hr ↦ by rw [← partialEta_def]; exact
        partialEta_aHat_eq_zero_of_isHyperelastic_of_bHat_zero hel hw hb hδ hr)
      hη zero_lt_one
  let pHat : ℝ → ℝ := fun δ ↦ ∫ s in (1 : ℝ)..δ, aHat pRad s 1
  let pTildeRad : ℝ → ℝ → ℝ := fun δ _ ↦ pHat δ
  let pTildeTan : ℝ → ℝ → ℝ := fun δ _ ↦ pHat δ
  have ha_slice_c1 : ContDiffOn ℝ 1 (fun s ↦ aHat pRad s 1) (Set.Ioi 0) :=
    hel.contDiffOn_aHat.comp (contDiff_prodMk_left 1).contDiffOn fun _ hs ↦ ⟨hs, zero_lt_one⟩
  have hpHat_deriv : ∀ δ ∈ Set.Ioi (0 : ℝ), HasDerivAt pHat (aHat pRad δ 1) δ := by
    intro δ hδ
    have huIcc : Set.uIcc 1 δ ⊆ Set.Ioi 0 := fun s hs ↦ by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le zero_lt_one h1
      · exact lt_of_lt_of_le hδ h1
    exact intervalIntegral.integral_hasDerivAt_right
      (ha_slice_c1.continuousOn.mono huIcc).intervalIntegrable
      (ha_slice_c1.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi δ hδ)
      (ha_slice_c1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hδ))
  have hpHat_c2 : ContDiffOn ℝ 2 pHat (Set.Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : WithTop ℕ∞) + 1) from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun δ hδ ↦ (hpHat_deriv δ hδ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ha_slice_c1.congr fun δ hδ ↦ (hpHat_deriv δ hδ).deriv⟩
  have htr_c2 : ContDiffOn ℝ 2 (Function.uncurry pTildeRad) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hpHat_c2.comp contDiffOn_fst fun _ hp ↦ hp.1
  let kappaTilde : ℝ := κ * (3 * (1 - ν) / (1 + ν))
  have hkappaTilde_pos : 0 < kappaTilde := mul_pos hel.kappa_pos
    (div_pos (mul_pos (by norm_num) (by linarith [hel.nu_le_half])) hel.one_add_nu_pos)
  have hd_one : partialDelta pTildeRad 1 1 = kappaTilde := by
    rw [partialDelta_eq_of_hasDerivAt (hpHat_deriv 1 zero_lt_one), aHat_def]
    have hl := ((isElasticConstitutive_def _ _ _ _).1 hel).2.2.2.2.2.2.2.2.1
    have hκ : κ ≠ 0 := hel.kappa_pos.ne'
    calc partialDelta pRad 1 1 = κ * (κ⁻¹ * partialDelta pRad 1 1) := by field_simp
      _ = kappaTilde := by rw [hl]
  have he_one : partialEta pTildeRad 1 1 = 0 := by rw [partialEta_def]; exact deriv_const 1 _
  have hel_tilde : IsElasticConstitutive kappaTilde (1 / 2) pTildeRad pTildeTan := by
    rw [isElasticConstitutive_def]
    refine ⟨hkappaTilde_pos, by norm_num, le_rfl, htr_c2, htr_c2, fun δ _ ↦ ⟨rfl, ?_⟩,
      by simp [pTildeRad, pHat], by simp [pTildeTan, pHat], ?_, ?_, ?_, ?_⟩
    · simp only [partialEta_def, pTildeRad, pTildeTan]; exact deriv_const δ (pHat δ + 2 * pHat δ)
    · rw [hd_one, inv_mul_cancel₀ hkappaTilde_pos.ne']; norm_num
    · rw [he_one]; norm_num
    · change kappaTilde⁻¹ * partialDelta pTildeRad 1 1 = _
      rw [hd_one, inv_mul_cancel₀ hkappaTilde_pos.ne']; norm_num
    · change kappaTilde⁻¹ * partialEta pTildeRad 1 1 = _; rw [he_one]; norm_num
  have hdyneq : AreDynamicallyEquivalent pRad pTan pTildeRad pTildeTan := by
    rw [areDynamicallyEquivalent_def]
    intro δ hδ η hη
    have ha : aHat pRad δ η = aHat pTildeRad δ η := by
      rw [ha_indep δ hδ η hη, aHat_def]
      exact (partialDelta_eq_of_hasDerivAt (hpHat_deriv δ hδ)).symm
    have hb_tilde : bHat pTildeRad pTildeTan δ η = 0 := by
      by_cases hEq : δ = η
      · subst hEq; rw [bHat_diag]
      · rw [bHat_of_ne hEq, partialEta_def, deriv_const]; simp [pTildeRad, pTildeTan]
    exact ⟨ha, (hb δ hδ η hη).trans hb_tilde.symm⟩
  exact ⟨pTildeRad, pTildeTan,
    ⟨⟨kappaTilde, 1 / 2, hel_tilde⟩, ⟨pHat, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩⟩, hdyneq⟩

end DynamicalEquivalence

end Papers.arxiv_2104_11126
