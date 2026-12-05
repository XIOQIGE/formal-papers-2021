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

public import Papers.arxiv_2104_11126.Constitutive
public import Papers.arxiv_2104_11126.Defs
public import Papers.arxiv_2104_11126.DynamicalEquiv
public import Papers.arxiv_2104_11126.PolytropicBase

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scale-Invariant Constitutive Functions and Derivation of the Polytropic Model

Formalization of Section 3 of Simone Calogero, *On self-gravitating polytropic
elastic balls* (`arXiv:2104.11126`), covering fluid and elastic scale invariance, generalized
polytropic constitutive functions, Propositions `\label{scaleinvpro}`, and
`\label{BEpro}`, the constant boundary shear reduction, three-power shear functions, and the
fluid limit and dynamical equivalence of the polytropic elastic model.

## Main declarations

* **Scale invariance and generalized polytropic models**:
  - `IsFluidScaleInvariant`, `isFluidScaleInvariant_polytropicFluidPressure`,
    `eq_polytropicFluidPressure_of_isFluidScaleInvariant`.
  - `IsScaleInvariantConstitutive`, `IsGeneralizedPolytropicConstitutive`,
    `IsGeneralizedPolytropicBall`.
* **Scale-invariant characterization (Proposition `\label{scaleinvpro}`)**:
  - `scaleInvPRad`, `scaleInvPTan`, `SatisfiesCondF`.
  - `scaleinvpro_forward`, `scaleinvpro_converse`, `scaleinvpro_c2_counterexample`.
* **Constant boundary shear reduction**:
  - `areDynamicallyEquivalent_scaleInv`, `scaleInvCBSPRad`, `scaleInvCBSPTan`.
  - `scaleInv_cbs_pos_unique`, `scaleInv_cbs_zero_unique`,
    `isGloballyStrictlyHyperbolic_scaleInvCBS_iff`, `scaleInvCBS_boundaryShear_unique`.
* **Hyperelastic characterization (Proposition `\label{polypro}`)**:
  - `scaleInvShear`, `scaleInvStoredEnergy`.
  - `isHyperelastic_scaleInvCBS_iff`, `isHyperelasticWith_scaleInvCBS_of_shear`,
    `polypro_converse`.
* **Three-power shear functions**:
  - `threePowerShear`, `threePowerShear_condG`, `eq_threePowerShear_of_linearComb`,
    `threePowerShear_fluid_storedEnergy`, `threePowerShear_fRad_eq`,
    `threePowerShear_eq_polyShear`, `tendsto_polyShear_one`.
* **Polytropic constitutive properties (`\label{abpol}`, Remark, Proposition `\label{BEpro}`)**:
  - `aHat_poly_eq`, `bHat_poly_eq`, `isScaleInvariantConstitutive_poly`,
    `isGloballyStrictlyHyperbolic_poly`, `satisfiesCBSWith_poly`,
    `isGeneralizedPolytropicConstitutive_poly`.
  - `polyPRad_fluidLimit`, `polyPTan_fluidLimit`, `areDynamicallyEquivalent_poly_diag`,
    `not_areDynamicallyEquivalent_poly_diag_same_kappa`.
  - `satisfiesWeakBakerEricksen_poly`, `satisfiesWeakNonnegStoredEnergy_poly`,
    `satisfiesStrongBakerEricksen_poly_iff`, `satisfiesStrongNonnegStoredEnergy_poly_iff`,
    `strongBE_threshold_eq`.

## Source correspondence

* `Polytropic_prestressed12.tex` §3 (`\label{polysec}`, lines 1356–1809):
  - Equations `\label{scaleinvfluid}`–`\label{scaleinvprop}` and Definition (lines 1371–1380).
  - Proposition `\label{scaleinvpro}`.
  - Equations `\label{ybeq}`–`\label{scaleinvconsteq2}` and CBS/hyperbolicity discussion.
  - Proposition `\label{polypro}`.
  - Equations `\label{Sgeneral}`, `\label{functionG}`.
  - Equations `\label{abpol}`, Definition `\label{polytropicdef}`, Remark (line 1735, where
    dynamical equivalence on `β = γ` holds with rescaled bulk modulus
    `κ̃ = 3 * κ * ((1 - ν) / (1 + ν))`), and Proposition `\label{BEpro}`.

## Formalization Notes

* In Proposition `\label{scaleinvpro}` (`Polytropic_prestressed12.tex`, lines 1415–1434), the
  function `g : (0, ∞) → ℝ` is assumed to be `C²`, whereas `\eqref{scaleinvconsteq}` defines
  `\widehat{p}_\mathrm{tan}` in terms of `g'` and Definition `\label{elasticmaterialmodeldef}`
  requires `\widehat{p}_\mathrm{tan}` to be `C²` on `(0, ∞)²`, which holds if and only if
  `g` is `C³` on `(0, ∞)` (`scaleinvpro_c2_counterexample` exhibits a `C²` function `g` for which
  `\widehat{p}_\mathrm{tan}` fails to be `C²`; `scaleinvpro_forward` and `scaleinvpro_converse`
  establish the repaired `C³` characterization).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2104_11126

/-! ### Private Calculus Utilities -/

section Helpers

private lemma isOpen_posProd : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi

private lemma contDiffOn_div_pos {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ p.1 / p.2) (Ioi 0 ×ˢ Ioi 0) :=
  contDiffOn_fst.div contDiffOn_snd fun _ hp ↦ hp.2.ne'

private lemma pos_rpow_add_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma pos_mul_rpow_eq {x b c : ℝ} (hx : 0 < x) (h : 1 + b = c) :
    x * x ^ b = x ^ c := by
  nth_rw 1 [← Real.rpow_one x]; exact pos_rpow_add_eq hx h

private lemma eq_const_on_Ioi_of_deriv_eq_zero {h : ℝ → ℝ}
    (hd : ∀ s > 0, DifferentiableAt ℝ h s) (hz : ∀ s > 0, deriv h s = 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : h x = h y := by
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs ↦ (hd s hs).differentiableWithinAt) (fun s hs ↦ hz s hs)
  rw [hc x hx, hc y hy]

private lemma diffAt_of_contDiffOn_Ioi {f : ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n f (Ioi 0)) {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by positivity) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)

private lemma diffAt_uncurry_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : DifferentiableAt ℝ (Function.uncurry f) (δ, η) :=
  (hf.differentiableOn (by positivity) (δ, η) ⟨hδ, hη⟩).differentiableAt
    (isOpen_posProd.mem_nhds ⟨hδ, hη⟩)

private lemma diffAt_fst_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : DifferentiableAt ℝ (fun s ↦ f s η) δ :=
  ((hf.comp (contDiff_prodMk_left η).contDiffOn fun _ hs ↦ ⟨hs, hη⟩).differentiableOn
    (by positivity) δ hδ).differentiableAt (isOpen_Ioi.mem_nhds hδ)

private lemma diffAt_snd_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : DifferentiableAt ℝ (f δ) η :=
  ((hf.comp (contDiff_prodMk_right δ).contDiffOn fun _ ht ↦ ⟨hδ, ht⟩).differentiableOn
    (by positivity) η hη).differentiableAt (isOpen_Ioi.mem_nhds hη)

private lemma contDiffOn_deriv_of_succ {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) f (Ioi 0)) :
    ContDiffOn ℝ (n : ℕ∞ω) (deriv f) (Ioi 0) :=
  ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1
    (by simpa [Nat.cast_add] using hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f (Ioi 0))).2.2

private lemma hasDerivAt_polytropicFluidPressure {κ γ δ : ℝ} (hγ : γ ≠ 0) (hδ : 0 < δ) :
    HasDerivAt (polytropicFluidPressure κ γ) (κ * δ ^ (γ - 1)) δ :=
  ((((Real.hasDerivAt_rpow_const (Or.inl hδ.ne') (p := γ)).sub_const 1).const_mul (κ / γ)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ polytropicFluidPressure_def _ _ _))
    |>.congr_deriv (by field_simp))

end Helpers

/-! ### 1. Scale Invariance and Generalized Polytropic Constitutive Functions -/

section ScaleInvarianceDefs

/-- Scaling invariance `\label{scaleinvfluid}` (`Polytropic_prestressed12.tex`, line 1359) for a
barotropic fluid pressure function `\widehat{p}` with polytropic exponent `γ`. -/
def IsFluidScaleInvariant (γ : ℝ) (pHat : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ε ^ (1 - γ) * deriv pHat (ε * δ) = deriv pHat δ

/-- Defining equation for `IsFluidScaleInvariant`. -/
theorem isFluidScaleInvariant_def (γ : ℝ) (pHat : ℝ → ℝ) :
    IsFluidScaleInvariant γ pHat ↔
      ∀ ε > 0, ∀ δ > 0, ε ^ (1 - γ) * deriv pHat (ε * δ) = deriv pHat δ := Iff.rfl

/-- The polytropic fluid pressure `\widehat{p}(δ) = (κ / γ)(δ^γ - 1)` satisfies fluid scale
invariance `\label{scaleinvfluid}` for all `γ ≠ 0`. -/
theorem isFluidScaleInvariant_polytropicFluidPressure (κ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    IsFluidScaleInvariant γ (polytropicFluidPressure κ γ) := fun ε hε δ hδ ↦ by
  rw [(hasDerivAt_polytropicFluidPressure hγ (mul_pos hε hδ)).deriv,
    (hasDerivAt_polytropicFluidPressure hγ hδ).deriv, Real.mul_rpow hε.le hδ.le]
  have hε0 : ε ^ (1 - γ) * ε ^ (γ - 1) = 1 := by
    rw [pos_rpow_add_eq hε (show 1 - γ + (γ - 1) = 0 by ring), Real.rpow_zero]
  linear_combination (κ * δ ^ (γ - 1)) * hε0

/-- Converse characterization of `\label{scaleinvfluid}` (line 1357): any `C¹` function on `(0, ∞)`
with `pHat 1 = 0`, `deriv pHat 1 = κ`, and fluid scale invariance of exponent `γ > 0` agrees with
`polytropicFluidPressure κ γ` on `(0, ∞)`. -/
theorem eq_polytropicFluidPressure_of_isFluidScaleInvariant {κ γ : ℝ} {pHat : ℝ → ℝ}
    (hγ : 0 < γ) (hp : ContDiffOn ℝ 1 pHat (Ioi 0)) (hp1 : pHat 1 = 0) (hd1 : deriv pHat 1 = κ)
    (hinv : IsFluidScaleInvariant γ pHat) :
    ∀ δ > 0, pHat δ = polytropicFluidPressure κ γ δ := fun δ hδ ↦ by
  have hconst := eq_const_on_Ioi_of_deriv_eq_zero
    (fun s hs ↦ (diffAt_of_contDiffOn_Ioi le_rfl hp hs).fun_sub
      (hasDerivAt_polytropicFluidPressure hγ.ne' hs).differentiableAt)
    (fun s hs ↦ by
      have hsc := hinv s hs 1 zero_lt_one; rw [mul_one, hd1] at hsc
      have hmul := congrArg (fun x ↦ s ^ (γ - 1) * x) hsc
      rw [← mul_assoc, pos_rpow_add_eq hs (show γ - 1 + (1 - γ) = 0 by ring),
        Real.rpow_zero, one_mul] at hmul
      rw [((diffAt_of_contDiffOn_Ioi le_rfl hp hs).hasDerivAt.fun_sub
        (hasDerivAt_polytropicFluidPressure (κ := κ) hγ.ne' hs)).deriv, hmul]; ring)
    hδ zero_lt_one
  have hpf1 : polytropicFluidPressure κ γ 1 = 0 := by simp [polytropicFluidPressure_def]
  linarith

/-- Elastic scale invariance `\label{scaleinvprop}` (`Polytropic_prestressed12.tex`, line 1365)
with exponent `γ` for a constitutive pair `(pRad, pTan)`. -/
def IsScaleInvariantConstitutive (γ : ℝ) (pRad pTan : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∀ η > 0,
    ε ^ (1 - γ) * aHat pRad (ε * δ) (ε * η) = aHat pRad δ η ∧
    ε ^ (1 - γ) * bHat pRad pTan (ε * δ) (ε * η) = bHat pRad pTan δ η

/-- Defining equation for `IsScaleInvariantConstitutive`. -/
theorem isScaleInvariantConstitutive_def (γ : ℝ) (pRad pTan : ℝ → ℝ → ℝ) :
    IsScaleInvariantConstitutive γ pRad pTan ↔
      ∀ ε > 0, ∀ δ > 0, ∀ η > 0,
        ε ^ (1 - γ) * aHat pRad (ε * δ) (ε * η) = aHat pRad δ η ∧
        ε ^ (1 - γ) * bHat pRad pTan (ε * δ) (ε * η) = bHat pRad pTan δ η := Iff.rfl

/-- Generalized polytropic constitutive function (Definition, `Polytropic_prestressed12.tex`,
lines 1371–1378). -/
def IsGeneralizedPolytropicConstitutive (κ ν γ : ℝ) (pRad pTan : ℝ → ℝ → ℝ) : Prop :=
  IsElasticConstitutive κ ν pRad pTan ∧ IsHyperelastic pRad pTan ∧
  IsGloballyStrictlyHyperbolic pRad ∧ IsScaleInvariantConstitutive γ pRad pTan ∧ SatisfiesCBS pRad

/-- Defining equation for `IsGeneralizedPolytropicConstitutive`. -/
theorem isGeneralizedPolytropicConstitutive_def (κ ν γ : ℝ) (pRad pTan : ℝ → ℝ → ℝ) :
    IsGeneralizedPolytropicConstitutive κ ν γ pRad pTan ↔
      IsElasticConstitutive κ ν pRad pTan ∧ IsHyperelastic pRad pTan ∧
      IsGloballyStrictlyHyperbolic pRad ∧ IsScaleInvariantConstitutive γ pRad pTan ∧
      SatisfiesCBS pRad := Iff.rfl

/-- Generalized polytropic elastic ball (Definition, `Polytropic_prestressed12.tex`, line 1379),
with CBS boundary shear `y_b ≥ 0` and reference pressure `P = -pRadHat y_b 1` (or the right-hand
boundary limit `-lim_{δ → 0⁺} pRadHat δ 1` when `y_b = 0`). -/
def IsGeneralizedPolytropicBall (K T κ ν γ y_b : ℝ) (R : ℝ → ℝ)
    (rho pRad pTan u pRadHat pTanHat : ℝ → ℝ → ℝ) : Prop :=
  IsGeneralizedPolytropicConstitutive κ ν γ pRadHat pTanHat ∧ SatisfiesCBSWith pRadHat y_b ∧
  ∃ P : ℝ, IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat ∧
    ((0 < y_b ∧ P = -pRadHat y_b 1) ∨
      (y_b = 0 ∧ Tendsto (fun δ ↦ pRadHat δ 1) (𝓝[>] 0) (𝓝 (-P))))

/-- Defining equation for `IsGeneralizedPolytropicBall`. -/
theorem isGeneralizedPolytropicBall_def (K T κ ν γ y_b : ℝ) (R : ℝ → ℝ)
    (rho pRad pTan u pRadHat pTanHat : ℝ → ℝ → ℝ) :
    IsGeneralizedPolytropicBall K T κ ν γ y_b R rho pRad pTan u pRadHat pTanHat ↔
      IsGeneralizedPolytropicConstitutive κ ν γ pRadHat pTanHat ∧ SatisfiesCBSWith pRadHat y_b ∧
      ∃ P : ℝ, IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat ∧
        ((0 < y_b ∧ P = -pRadHat y_b 1) ∨
          (y_b = 0 ∧ Tendsto (fun δ ↦ pRadHat δ 1) (𝓝[>] 0) (𝓝 (-P)))) := Iff.rfl

end ScaleInvarianceDefs

/-! ### 2. Scale-Invariant Constitutive Characterization (Proposition `\label{scaleinvpro}`) -/

section ScaleInvPro

/-- General scale-invariant radial pressure `\widehat{p}_\mathrm{rad}` from
`\label{scaleinvconsteq}` (`Polytropic_prestressed12.tex`, line 1429). -/
def scaleInvPRad (κ γ : ℝ) (fRad g : ℝ → ℝ) (δ η : ℝ) : ℝ :=
  κ * (3 * fRad (δ / η) * η ^ γ + g η)

/-- Defining equation for `scaleInvPRad`. -/
theorem scaleInvPRad_def (κ γ : ℝ) (fRad g : ℝ → ℝ) (δ η : ℝ) :
    scaleInvPRad κ γ fRad g δ η = κ * (3 * fRad (δ / η) * η ^ γ + g η) := rfl

/-- General scale-invariant tangential pressure `\widehat{p}_\mathrm{tan}` from
`\label{scaleinvconsteq}` (`Polytropic_prestressed12.tex`, line 1430). -/
def scaleInvPTan (κ γ : ℝ) (fTan g : ℝ → ℝ) (δ η : ℝ) : ℝ :=
  κ * (-(3 / 2) * fTan (δ / η) * η ^ γ + g η - (3 / 2) * (η - δ) * deriv g η)

/-- Defining equation for `scaleInvPTan`. -/
theorem scaleInvPTan_def (κ γ : ℝ) (fTan g : ℝ → ℝ) (δ η : ℝ) :
    scaleInvPTan κ γ fTan g δ η =
      κ * (-(3 / 2) * fTan (δ / η) * η ^ γ + g η - (3 / 2) * (η - δ) * deriv g η) := rfl

/-- Boundary normalization condition `\label{condF}` (`Polytropic_prestressed12.tex`, line 1424)
for the profile functions `fRad, fTan, g`. -/
def SatisfiesCondF (ν : ℝ) (fRad fTan g : ℝ → ℝ) : Prop :=
  fRad 1 = 0 ∧ fTan 1 = 0 ∧ deriv fRad 1 = (1 - ν) / (1 + ν) ∧
  deriv fTan 1 = (1 - ν) / (1 + ν) ∧ g 1 = 0 ∧ deriv g 1 = 1

/-- Defining equation for `SatisfiesCondF`. -/
theorem satisfiesCondF_def (ν : ℝ) (fRad fTan g : ℝ → ℝ) :
    SatisfiesCondF ν fRad fTan g ↔
      fRad 1 = 0 ∧ fTan 1 = 0 ∧ deriv fRad 1 = (1 - ν) / (1 + ν) ∧
      deriv fTan 1 = (1 - ν) / (1 + ν) ∧ g 1 = 0 ∧ deriv g 1 = 1 := Iff.rfl

private lemma hasDerivAt_scaleInvPRad_delta {κ γ δ η : ℝ} {fRad g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ fRad (δ / η)) (hη : 0 < η) :
    HasDerivAt (fun s ↦ scaleInvPRad κ γ fRad g s η)
      (3 * κ * deriv fRad (δ / η) * η ^ (γ - 1)) δ := by
  have hcomp : HasDerivAt (fun s ↦ fRad (s / η)) (deriv fRad (δ / η) * η⁻¹) δ := by
    simpa only [Function.comp_def] using hf.hasDerivAt.comp δ
      (by simpa using (hasDerivAt_id' δ).div_const η : HasDerivAt (fun s ↦ s / η) η⁻¹ δ)
  refine ((((hcomp.const_mul 3).mul_const (η ^ γ)).add_const (g η)).const_mul κ
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      scaleInvPRad_def _ _ _ _ _ _)).congr_deriv ?_
  have hηne := hη.ne'; rw [← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)]; field_simp

private lemma hasDerivAt_scaleInvPRad_eta {κ γ δ η : ℝ} {fRad g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ fRad (δ / η)) (hg : DifferentiableAt ℝ g η) (hη : 0 < η) :
    HasDerivAt (scaleInvPRad κ γ fRad g δ)
      (κ * (3 * (-(δ / η) * deriv fRad (δ / η) + γ * fRad (δ / η)) * η ^ (γ - 1) +
        deriv g η)) η := by
  have hηne := hη.ne'
  have hdiv : HasDerivAt (fun t ↦ δ / t) (-(δ / η ^ 2)) η := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hηne).const_mul δ
  have hcomp : HasDerivAt (fun t ↦ fRad (δ / t)) (deriv fRad (δ / η) * -(δ / η ^ 2)) η := by
    simpa only [Function.comp_def] using hf.hasDerivAt.comp η hdiv
  have hraw := (((hcomp.const_mul 3).fun_mul
    (Real.hasDerivAt_rpow_const (Or.inl hηne) (p := γ))).fun_add hg.hasDerivAt).const_mul κ
  refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
    scaleInvPRad_def _ _ _ _ _ _)).congr_deriv ?_
  rw [← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)]; field_simp

private lemma aHat_scaleInvPRad {κ γ δ η : ℝ} {fRad g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ fRad (δ / η)) (hη : 0 < η) :
    aHat (scaleInvPRad κ γ fRad g) δ η = 3 * κ * deriv fRad (δ / η) * η ^ (γ - 1) := by
  rw [aHat_def, partialDelta_eq_of_hasDerivAt (hasDerivAt_scaleInvPRad_delta hf hη)]

private lemma bHat_scaleInv_of_ne {κ γ δ η : ℝ} {fRad fTan g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ fRad (δ / η)) (hg : DifferentiableAt ℝ g η)
    (hη : 0 < η) (hne : δ ≠ η) :
    bHat (scaleInvPRad κ γ fRad g) (scaleInvPTan κ γ fTan g) δ η =
      κ * η ^ (γ - 1) * ((-3 * fTan (δ / η) - 6 * fRad (δ / η)) / (1 - δ / η) +
        9 * (-(δ / η) * deriv fRad (δ / η) + γ * fRad (δ / η))) := by
  rw [bHat_of_ne hne, partialEta_eq_of_hasDerivAt (hasDerivAt_scaleInvPRad_eta hf hg hη),
    scaleInvPRad_def, scaleInvPTan_def]
  have hηne := hη.ne'; have hsub : η - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h1sub : 1 - δ / η ≠ 0 := fun h0 ↦ hsub (by
    linarith [(div_eq_one_iff_eq hηne).1 (by linarith : δ / η = 1)])
  rw [← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)]; field_simp; ring

private lemma isScaleInvariantConstitutive_scaleInv {κ γ : ℝ} {fRad fTan g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ fRad (Ioi 0)) (hg : DifferentiableOn ℝ g (Ioi 0)) :
    IsScaleInvariantConstitutive γ (scaleInvPRad κ γ fRad g) (scaleInvPTan κ γ fTan g) := by
  intro ε hε δ hδ η hη
  have hεη := mul_pos hε hη; have hdiv : ε * δ / (ε * η) = δ / η := mul_div_mul_left δ η hε.ne'
  have hf_at := (hf (δ / η) (div_pos hδ hη)).differentiableAt (isOpen_Ioi.mem_nhds (div_pos hδ hη))
  have hf_sc : DifferentiableAt ℝ fRad (ε * δ / (ε * η)) := hdiv ▸ hf_at
  have hg_at := (hg η hη).differentiableAt (isOpen_Ioi.mem_nhds hη)
  have hg_sc := (hg (ε * η) hεη).differentiableAt (isOpen_Ioi.mem_nhds hεη)
  have hpow : ε ^ (1 - γ) * (ε * η) ^ (γ - 1) = η ^ (γ - 1) := by
    rw [Real.mul_rpow hε.le hη.le, ← mul_assoc,
      pos_rpow_add_eq hε (show 1 - γ + (γ - 1) = 0 by ring), Real.rpow_zero, one_mul]
  refine ⟨by rw [aHat_scaleInvPRad hf_sc hεη, aHat_scaleInvPRad hf_at hη, hdiv]
             linear_combination (3 * κ * deriv fRad (δ / η)) * hpow, ?_⟩
  by_cases hEq : δ = η
  · subst hEq; rw [bHat_diag, bHat_diag, mul_zero]
  · have hEq' : ε * δ ≠ ε * η := fun h ↦ hEq (mul_left_cancel₀ hε.ne' h)
    rw [bHat_scaleInv_of_ne hf_sc hg_sc hεη hEq', bHat_scaleInv_of_ne hf_at hg_at hη hEq, hdiv]
    linear_combination (κ * ((-3 * fTan (δ / η) - 6 * fRad (δ / η)) / (1 - δ / η) +
      9 * (-(δ / η) * deriv fRad (δ / η) + γ * fRad (δ / η)))) * hpow

/-- Forward direction of Proposition `\label{scaleinvpro}` (`Polytropic_prestressed12.tex`,
lines 1415–1433) under the repaired `C³` hypothesis on `g`: given `κ > 0`, `-1 < ν ≤ 1 / 2`,
`fRad, fTan ∈ C²((0, ∞))`, and `g ∈ C³((0, ∞))` satisfying `SatisfiesCondF ν fRad fTan g`,
`(scaleInvPRad κ γ fRad g, scaleInvPTan κ γ fTan g)` is an elastic constitutive function
satisfying scale invariance of exponent `γ`. -/
theorem scaleinvpro_forward {κ ν γ : ℝ} {fRad fTan g : ℝ → ℝ}
    (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hfR : ContDiffOn ℝ 2 fRad (Ioi 0)) (hfT : ContDiffOn ℝ 2 fTan (Ioi 0))
    (hg : ContDiffOn ℝ 3 g (Ioi 0)) (hF : SatisfiesCondF ν fRad fTan g) :
    IsElasticConstitutive κ ν (scaleInvPRad κ γ fRad g) (scaleInvPTan κ γ fTan g) ∧
    IsScaleInvariantConstitutive γ (scaleInvPRad κ γ fRad g) (scaleInvPTan κ γ fTan g) := by
  have hg2 : ContDiffOn ℝ 2 g (Ioi 0) := hg.of_le (by norm_num)
  have hdg2 : ContDiffOn ℝ 2 (deriv g) (Ioi 0) := contDiffOn_deriv_of_succ (n := 2) hg
  have heta : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.2 ^ γ) (Ioi 0 ×ˢ Ioi 0) :=
    contDiffOn_snd.rpow_const_of_ne fun _ hp ↦ hp.2.ne'
  have hc2_rad : ContDiffOn ℝ 2 (Function.uncurry (scaleInvPRad κ γ fRad g)) (Ioi 0 ×ˢ Ioi 0) :=
    (contDiffOn_const.mul
      (((contDiffOn_const.mul (hfR.comp contDiffOn_div_pos fun _ hp ↦ div_pos hp.1 hp.2)).mul
        heta).add (hg2.comp contDiffOn_snd fun _ hp ↦ hp.2))).congr fun _ _ ↦ rfl
  have hc2_tan : ContDiffOn ℝ 2 (Function.uncurry (scaleInvPTan κ γ fTan g)) (Ioi 0 ×ˢ Ioi 0) :=
    (contDiffOn_const.mul
      ((((contDiffOn_const.mul (hfT.comp contDiffOn_div_pos fun _ hp ↦ div_pos hp.1 hp.2)).mul
        heta).add (hg2.comp contDiffOn_snd fun _ hp ↦ hp.2)).sub
        ((contDiffOn_const.mul (contDiffOn_snd.sub contDiffOn_fst)).mul
          (hdg2.comp contDiffOn_snd fun _ hp ↦ hp.2)))).congr fun _ _ ↦ rfl
  rcases hF with ⟨hfR1, hfT1, hdfR1, hdfT1, hg1, hdg1⟩
  have h1ν : 1 + ν ≠ 0 := by linarith
  have hκne := hκ.ne'
  have hpe_tan_diag : ∀ δ > 0, HasDerivAt (scaleInvPTan κ γ fTan g δ)
      (κ * ((3 / 2) * ((1 - ν) / (1 + ν)) * δ ^ (γ - 1) - (1 / 2) * deriv g δ)) δ := fun δ hδ ↦ by
    have hδne := hδ.ne'
    have hdiv : HasDerivAt (fun t ↦ δ / t) (-(δ / δ ^ 2)) δ := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hδne).const_mul δ
    have hfT_at : DifferentiableAt ℝ fTan (δ / δ) := by
      rw [div_self hδne]; exact diffAt_of_contDiffOn_Ioi (by norm_num) hfT zero_lt_one
    have hcomp : HasDerivAt (fun t ↦ fTan (δ / t)) (deriv fTan (δ / δ) * -(δ / δ ^ 2)) δ := by
      simpa only [Function.comp_def] using hfT_at.hasDerivAt.comp δ hdiv
    have hprod1 := (hcomp.const_mul (-(3 / 2))).fun_mul
      (Real.hasDerivAt_rpow_const (Or.inl hδne) (p := γ))
    have hprod2 := ((hasDerivAt_id' δ).sub_const δ |>.const_mul (3 / 2)).fun_mul
      (diffAt_of_contDiffOn_Ioi (by norm_num) hdg2 hδ).hasDerivAt
    have hraw := ((hprod1.fun_add (diffAt_of_contDiffOn_Ioi (by norm_num) hg2 hδ).hasDerivAt
      |>.fun_sub hprod2)).const_mul κ
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      scaleInvPTan_def _ _ _ _ _ _)).congr_deriv ?_
    rw [div_self hδne, hfT1, hdfT1, ← pos_mul_rpow_eq hδ (show 1 + (γ - 1) = γ by ring)]
    field_simp; ring
  have hpd_tan_one : HasDerivAt (fun s ↦ scaleInvPTan κ γ fTan g s 1)
      (κ * (3 * ν / (1 + ν))) 1 := by
    have hsub : HasDerivAt (fun s : ℝ ↦ (3 / 2) * (1 - s) * deriv g 1)
        (-(3 / 2) * deriv g 1) 1 := by
      simpa using (((hasDerivAt_id' (1 : ℝ)).const_sub 1).const_mul (3 / 2)).mul_const (deriv g 1)
    have hraw := ((((diffAt_of_contDiffOn_Ioi (by norm_num) hfT zero_lt_one).hasDerivAt.const_mul
      (-(3 / 2))).mul_const ((1 : ℝ) ^ γ)).add_const (g 1)).fun_sub hsub |>.const_mul κ
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      rw [scaleInvPTan_def, div_one])).congr_deriv ?_
    rw [Real.one_rpow, hdfT1, hdg1]; field_simp; ring
  have hfR_one : DifferentiableAt ℝ fRad ((1 : ℝ) / 1) := by
    rw [div_one]; exact diffAt_of_contDiffOn_Ioi (by norm_num) hfR zero_lt_one
  refine ⟨⟨hκ, hν1, hν2, hc2_rad, hc2_tan, fun δ hδ ↦ ⟨by
      rw [scaleInvPRad_def, scaleInvPTan_def, div_self hδ.ne', hfR1, hfT1]; ring, by
      have hfR_at : DifferentiableAt ℝ fRad (δ / δ) := by
        rw [div_self hδ.ne']; exact diffAt_of_contDiffOn_Ioi (by norm_num) hfR zero_lt_one
      have hsum := (hasDerivAt_scaleInvPRad_eta (κ := κ) (γ := γ) hfR_at
        (diffAt_of_contDiffOn_Ioi (by norm_num) hg2 hδ) hδ).fun_add
        ((hpe_tan_diag δ hδ).const_mul 2)
      rw [partialEta_eq_of_hasDerivAt hsum, div_self hδ.ne', hfR1, hdfR1]; ring⟩,
    by rw [scaleInvPRad_def, div_one, hfR1, hg1]; ring,
    by rw [scaleInvPTan_def, div_one, hfT1, hg1]; ring,
    by rw [partialDelta_eq_of_hasDerivAt (hasDerivAt_scaleInvPRad_delta hfR_one zero_lt_one),
        div_one, hdfR1, Real.one_rpow]; field_simp,
    by rw [partialEta_eq_of_hasDerivAt (hasDerivAt_scaleInvPRad_eta hfR_one
        (diffAt_of_contDiffOn_Ioi (by norm_num) hg2 zero_lt_one) zero_lt_one),
        div_one, hfR1, hdfR1, hdg1, Real.one_rpow]; field_simp; ring,
    by rw [partialDelta_eq_of_hasDerivAt hpd_tan_one]; field_simp,
    by rw [partialEta_eq_of_hasDerivAt (hpe_tan_diag 1 zero_lt_one), Real.one_rpow, hdg1]
       field_simp; ring⟩,
    isScaleInvariantConstitutive_scaleInv (hfR.differentiableOn (by norm_num))
      (hg2.differentiableOn (by norm_num))⟩

/-- Erratum counterexample for Proposition `\label{scaleinvpro}` (`Polytropic_prestressed12.tex`,
lines 1415–1434): for `κ = 1, ν = 0, γ = 2`, the profiles `fRad y = fTan y = y - 1` and
`g η = (η - 1) + (η - 1)² |η - 1|` are `C²` on `(0, ∞)` and satisfy `SatisfiesCondF 0 fRad fTan g`,
yet `scaleInvPTan 1 2 fTan g` is not `C²` on `(0, ∞)²`, hence fails `IsElasticConstitutive`. -/
theorem scaleinvpro_c2_counterexample :
    let f : ℝ → ℝ := fun y ↦ y - 1
    let g : ℝ → ℝ := fun η ↦ (η - 1) + (η - 1) ^ 2 * |η - 1|
    ContDiffOn ℝ 2 f (Ioi 0) ∧ ContDiffOn ℝ 2 g (Ioi 0) ∧ SatisfiesCondF 0 f f g ∧
    ¬ ContDiffOn ℝ 2 (Function.uncurry (scaleInvPTan 1 2 f g)) (Ioi 0 ×ˢ Ioi 0) ∧
    ¬ IsElasticConstitutive 1 0 (scaleInvPRad 1 2 f g) (scaleInvPTan 1 2 f g) := by
  let f : ℝ → ℝ := fun y ↦ y - 1
  let g : ℝ → ℝ := fun η ↦ (η - 1) + (η - 1) ^ 2 * |η - 1|
  let g' : ℝ → ℝ := fun η ↦ 1 + 3 * (η - 1) * |η - 1|
  let g'' : ℝ → ℝ := fun η ↦ 6 * |η - 1|
  have hg'_deriv : ∀ η : ℝ, HasDerivAt g (g' η) η := fun η ↦ by
    rcases lt_trichotomy η 1 with hlt | rfl | hgt
    · refine ((((hasDerivAt_id' η).sub_const 1).fun_sub (((hasDerivAt_id' η).sub_const 1).pow 3))
        |>.congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds hlt] with t ht
                                     simp only [g, Pi.pow_apply, abs_of_neg (sub_neg.mpr ht)]
                                     ring)).congr_deriv
        (by simp only [g', abs_of_neg (sub_neg.mpr hlt)]; ring)
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t * |t|) (𝓝[≠] 0) (𝓝 (g' 1)) := by
        simpa [g'] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (((continuous_id.mul continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds)
      refine h0.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
                           simp only [g, add_sub_cancel_left, sub_self, zero_pow two_ne_zero,
                             zero_mul, add_zero, sub_zero, smul_eq_mul]; field_simp)
    · refine ((((hasDerivAt_id' η).sub_const 1).fun_add (((hasDerivAt_id' η).sub_const 1).pow 3))
        |>.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hgt] with t ht
                                     simp only [g, Pi.pow_apply, abs_of_pos (sub_pos.mpr ht)]
                                     ring)).congr_deriv
        (by simp only [g', abs_of_pos (sub_pos.mpr hgt)]; ring)
  have hg''_deriv : ∀ η : ℝ, HasDerivAt g' (g'' η) η := fun η ↦ by
    rcases lt_trichotomy η 1 with hlt | rfl | hgt
    · refine ((((((hasDerivAt_id' η).sub_const 1).pow 2).const_mul 3).const_sub 1)
        |>.congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds hlt] with t ht
                                     simp only [g', Pi.pow_apply, abs_of_neg (sub_neg.mpr ht)]
                                     ring)).congr_deriv
        (by simp only [g'', abs_of_neg (sub_neg.mpr hlt)]; ring)
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun t : ℝ ↦ (3 : ℝ) * |t|) (𝓝[≠] 0) (𝓝 (g'' 1)) := by
        simpa [g''] using
          ((continuous_abs.tendsto (0 : ℝ)).const_mul 3).mono_left nhdsWithin_le_nhds
      refine h0.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
                           simp only [g', add_sub_cancel_left, sub_self, mul_zero, smul_eq_mul]
                           field_simp; ring)
    · refine ((((((hasDerivAt_id' η).sub_const 1).pow 2).const_mul 3).const_add 1)
        |>.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hgt] with t ht
                                     simp only [g', Pi.pow_apply, abs_of_pos (sub_pos.mpr ht)]
                                     ring)).congr_deriv
        (by simp only [g'', abs_of_pos (sub_pos.mpr hgt)]; ring)
  have hdg_eq : deriv g = g' := funext fun η ↦ (hg'_deriv η).deriv
  have hddg_eq : deriv g' = g'' := funext fun η ↦ (hg''_deriv η).deriv
  have hg'_c1 : ContDiffOn ℝ 1 g' (Ioi 0) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun η _ ↦ (hg''_deriv η).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), by rw [hddg_eq, contDiffOn_zero]; exact
        (continuous_const.mul (continuous_id.sub continuous_const).abs).continuousOn⟩
  have hg_c2 : ContDiffOn ℝ 2 g (Ioi 0) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun η _ ↦ (hg'_deriv η).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), hdg_eq ▸ hg'_c1⟩
  have hf_c2 : ContDiffOn ℝ 2 f (Ioi 0) := contDiffOn_id.sub contDiffOn_const
  have hF : SatisfiesCondF 0 f f g := by
    have hdf1 : deriv f 1 = 1 := ((hasDerivAt_id' (1 : ℝ)).sub_const 1).deriv
    exact ⟨by simp [f], by simp [f], by rw [hdf1]; norm_num, by rw [hdf1]; norm_num,
      by simp [g], by rw [hdg_eq]; simp [g']⟩
  have hnot_c2 : ¬ ContDiffOn ℝ 2 (Function.uncurry (scaleInvPTan 1 2 f g)) (Ioi 0 ×ˢ Ioi 0) := by
    intro hc2
    have hslice : ContDiffOn ℝ 2 (scaleInvPTan 1 2 f g 2) (Ioo 0 2) :=
      hc2.comp (contDiff_prodMk_right (2 : ℝ)).contDiffOn fun _ ht ↦ ⟨by norm_num, ht.1⟩
    have hdg_c2 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) g' (Ioo 0 2) := by
      have hf_comp : ContDiffOn ℝ 2 (fun η : ℝ ↦ f (2 / η)) (Ioo 0 2) :=
        hf_c2.comp (contDiffOn_const.div contDiffOn_id fun _ ht ↦ ht.1.ne')
          fun _ ht ↦ div_pos (by norm_num) ht.1
      have hnum : ContDiffOn ℝ 2 (fun η : ℝ ↦
          scaleInvPTan 1 2 f g 2 η - g η + (3 / 2) * f (2 / η) * η ^ (2 : ℝ)) (Ioo 0 2) :=
        (hslice.sub (hg_c2.mono Ioo_subset_Ioi_self)).add
          ((contDiffOn_const.mul hf_comp).mul (contDiffOn_id.rpow_const_of_ne fun _ ht ↦ ht.1.ne'))
      have hden : ContDiffOn ℝ 2 (fun η : ℝ ↦ (3 / 2) * (2 - η)) (Ioo 0 2) :=
        contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)
      refine (hnum.div hden fun η hη ↦ mul_ne_zero (by norm_num) (sub_ne_zero.mpr hη.2.ne')).congr
        fun η hη ↦ ?_
      dsimp only [Pi.div_apply]; rw [scaleInvPTan_def, hdg_eq]
      have h2η : 2 - η ≠ 0 := sub_ne_zero.mpr hη.2.ne'; field_simp; ring
    have hddg_c1 : ContDiffOn ℝ 1 g'' (Ioo 0 2) :=
      hddg_eq ▸ ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 hdg_c2).2.2
    have hdiff1 : DifferentiableAt ℝ g'' 1 :=
      (hddg_c1.differentiableOn one_ne_zero 1 ⟨zero_lt_one, by norm_num⟩).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨zero_lt_one, by norm_num⟩)
    have hright : HasDerivWithinAt g'' 6 (Ioi 1) 1 :=
      (by simpa using ((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul 6 :
        HasDerivAt (fun t : ℝ ↦ 6 * (t - 1)) 6 1).hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
            simp only [g'', abs_of_pos (sub_pos.mpr ht)]) (by simp [g''])
    have hleft : HasDerivWithinAt g'' (-6) (Iio 1) 1 :=
      (by simpa using ((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul (-6) :
        HasDerivAt (fun t : ℝ ↦ -6 * (t - 1)) (-6) 1).hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
            simp only [g'', abs_of_neg (sub_neg.mpr ht)]; ring) (by simp [g''])
    have h6 := (hdiff1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1))
      |>.symm.trans (hright.derivWithin (uniqueDiffWithinAt_Ioi 1))
    have hm6 := (hdiff1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 1))
      |>.symm.trans (hleft.derivWithin (uniqueDiffWithinAt_Iio 1))
    linarith
  exact ⟨hf_c2, hg_c2, hF, hnot_c2, fun hel ↦ hnot_c2 hel.contDiffOn_pTan⟩

/-- Converse direction of Proposition `\label{scaleinvpro}` (`Polytropic_prestressed12.tex`,
lines 1433–1458): every elastic constitutive function satisfying `IsScaleInvariantConstitutive γ`
is represented by `(scaleInvPRad κ γ fRad g, scaleInvPTan κ γ fTan g)` on `(0, ∞)²` for some
`fRad, fTan ∈ C²((0, ∞))` and `g ∈ C³((0, ∞))` satisfying `SatisfiesCondF ν fRad fTan g`. -/
theorem scaleinvpro_converse {κ ν γ : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRad pTan)
    (hinv : IsScaleInvariantConstitutive γ pRad pTan) :
    ∃ fRad fTan g : ℝ → ℝ,
      ContDiffOn ℝ 2 fRad (Ioi 0) ∧ ContDiffOn ℝ 2 fTan (Ioi 0) ∧ ContDiffOn ℝ 3 g (Ioi 0) ∧
      SatisfiesCondF ν fRad fTan g ∧
      ∀ δ > 0, ∀ η > 0,
        pRad δ η = scaleInvPRad κ γ fRad g δ η ∧ pTan δ η = scaleInvPTan κ γ fTan g δ η := by
  let fRad : ℝ → ℝ := fun y ↦ (3 * κ)⁻¹ * pRad y 1
  let g : ℝ → ℝ := fun η ↦ κ⁻¹ * pRad η η
  let fTan : ℝ → ℝ := fun y ↦ -(2 / 3) * (κ⁻¹ * pTan y 1) - (1 - y)
  rcases (isElasticConstitutive_def _ _ _ _).1 hel with
    ⟨hκ, _, _, hpR_c2, hpT_c2, _, hp11, hpt11, hdR11, heR11, hdT11, _⟩
  have hκne := hκ.ne'; have h1ν : 1 + ν ≠ 0 := hel.one_add_nu_pos.ne'
  have hfR_c2 : ContDiffOn ℝ 2 fRad (Ioi 0) := contDiffOn_const.mul
    (hpR_c2.comp (contDiff_prodMk_left 1).contDiffOn fun _ hs ↦ ⟨hs, zero_lt_one⟩)
  have hg_c2 : ContDiffOn ℝ 2 g (Ioi 0) := contDiffOn_const.mul
    (hpR_c2.comp (contDiff_id.prodMk contDiff_id).contDiffOn fun _ hη ↦ ⟨hη, hη⟩)
  have hfT_c2 : ContDiffOn ℝ 2 fTan (Ioi 0) :=
    (contDiffOn_const.mul (contDiffOn_const.mul (hpT_c2.comp
      (contDiff_prodMk_left 1).contDiffOn fun _ hs ↦ ⟨hs, zero_lt_one⟩))).sub
      (contDiffOn_const.sub contDiffOn_id)
  have hg_deriv_one : deriv g 1 = 1 := by
    have hdat := diffAt_uncurry_pos (by norm_num) hpR_c2 zero_lt_one zero_lt_one
    have hcur : HasDerivAt (fun t : ℝ ↦ (t, t)) ((1 : ℝ), (1 : ℝ)) 1 :=
      (hasDerivAt_id (1 : ℝ)).prodMk (hasDerivAt_id (1 : ℝ))
    have hcomp := (hdat.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, t)) 1 hcur).const_mul κ⁻¹
    change deriv (fun y ↦ κ⁻¹ * (Function.uncurry pRad ∘ fun t ↦ (t, t)) y) 1 = 1
    rw [hcomp.deriv]; nth_rw 2 [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp]
    rw [map_add, ← partialDelta_eq_fderiv hdat, ← partialEta_eq_fderiv hdat, mul_add, hdR11, heR11]
    field_simp; ring
  have hF : SatisfiesCondF ν fRad fTan g := by
    have hdfR1 : deriv fRad 1 = (1 - ν) / (1 + ν) := by
      rw [((diffAt_fst_pos (by norm_num) hpR_c2 zero_lt_one zero_lt_one).hasDerivAt.const_mul
        (3 * κ)⁻¹).deriv, ← partialDelta_def, mul_inv, mul_assoc, hdR11]; field_simp
    have hdfT1 : deriv fTan 1 = (1 - ν) / (1 + ν) := by
      rw [((((diffAt_fst_pos (by norm_num) hpT_c2 zero_lt_one zero_lt_one).hasDerivAt.const_mul
        κ⁻¹).const_mul (-(2 / 3))).fun_sub ((hasDerivAt_id' 1).const_sub 1)).deriv,
        ← partialDelta_def, hdT11]; field_simp; ring
    exact ⟨by simp [fRad, hp11], by simp [fTan, hpt11], hdfR1, hdfT1, by simp [g, hp11],
      hg_deriv_one⟩
  have hrad : ∀ δ > 0, ∀ η > 0, pRad δ η = scaleInvPRad κ γ fRad g δ η := fun δ hδ η hη ↦ by
    let φ : ℝ → ℝ := fun s ↦ pRad s η - η ^ γ * pRad (s / η) 1
    have hφ_der : ∀ s > 0, HasDerivAt φ 0 s := fun s hs ↦ by
      have hd2 : HasDerivAt (fun x ↦ pRad (x / η) 1) (partialDelta pRad (s / η) 1 * η⁻¹) s := by
        rw [partialDelta_def]; simpa only [Function.comp_def] using
          (diffAt_fst_pos (by norm_num) hpR_c2 (div_pos hs hη) zero_lt_one).hasDerivAt.comp s
            (by simpa using (hasDerivAt_id' s).div_const η : HasDerivAt (fun x ↦ x / η) η⁻¹ s)
      refine ((diffAt_fst_pos (by norm_num) hpR_c2 hs hη).hasDerivAt.fun_sub
        (hd2.const_mul (η ^ γ))).congr_deriv ?_
      have hsc := (hinv η hη (s / η) (div_pos hs hη) 1 zero_lt_one).1
      rw [mul_div_cancel₀ _ hη.ne', mul_one, aHat_def, aHat_def, partialDelta_def] at hsc
      have hmul := congrArg (fun x ↦ η ^ (γ - 1) * x) hsc
      rw [← mul_assoc, pos_rpow_add_eq hη (show γ - 1 + (1 - γ) = 0 by ring),
        Real.rpow_zero, one_mul] at hmul
      rw [hmul, ← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)]
      have hηne := hη.ne'; field_simp; ring
    have hconst := eq_const_on_Ioi_of_deriv_eq_zero (fun s hs ↦ (hφ_der s hs).differentiableAt)
      (fun s hs ↦ (hφ_der s hs).deriv) hδ hη
    dsimp only [φ] at hconst; rw [div_self hη.ne', hp11, mul_zero, sub_zero] at hconst
    rw [scaleInvPRad_def]; dsimp only [fRad, g]; field_simp; linarith
  have htan : ∀ δ > 0, ∀ η > 0, pTan δ η = scaleInvPTan κ γ fTan g δ η := fun δ hδ η hη ↦ by
    by_cases hEq : δ = η
    · subst hEq; rw [← hel.pRad_diag_eq_pTan hδ, hrad δ hδ δ hδ, scaleInvPRad_def, scaleInvPTan_def,
        div_self hδ.ne', hF.1, hF.2.1]; ring
    · have hy := div_pos hδ hη; have hy1 : δ / η ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hη.ne').1 h)
      have hsc := (hinv η hη (δ / η) hy 1 zero_lt_one).2
      rw [mul_div_cancel₀ _ hη.ne', mul_one, bHat_of_ne hEq, bHat_of_ne hy1] at hsc
      have hpe_eq : ∀ s > 0, ∀ t > 0, partialEta pRad s t =
          κ * (3 * (-(s / t) * deriv fRad (s / t) + γ * fRad (s / t)) * t ^ (γ - 1) +
            deriv g t) := fun s hs t ht ↦ by
        rw [partialEta_congr_pos hrad hs ht,
          partialEta_eq_of_hasDerivAt (hasDerivAt_scaleInvPRad_eta
            (diffAt_of_contDiffOn_Ioi (by norm_num) hfR_c2 (div_pos hs ht))
            (diffAt_of_contDiffOn_Ioi (by norm_num) hg_c2 ht) ht)]
      have hpe2 := hpe_eq (δ / η) hy 1 zero_lt_one
      rw [div_one, Real.one_rpow, mul_one, hg_deriv_one] at hpe2
      have hmul := congrArg (fun x ↦ η ^ (γ - 1) * x) hsc
      rw [← mul_assoc, pos_rpow_add_eq hη (show γ - 1 + (1 - γ) = 0 by ring), Real.rpow_zero,
        one_mul, hpe_eq δ hδ η hη, hpe2, hrad δ hδ η hη] at hmul
      have hrad1 : pRad (δ / η) 1 = 3 * κ * fRad (δ / η) := by dsimp only [fRad]; field_simp
      have htan1 : pTan (δ / η) 1 = κ * (-(3 / 2) * fTan (δ / η) - (3 / 2) * (1 - δ / η)) := by
        dsimp only [fTan]; field_simp; ring
      rw [hrad1, htan1, scaleInvPRad_def] at hmul; rw [scaleInvPTan_def]
      have hηne := hη.ne'; have hsub : η - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      have h1sub : 1 - δ / η ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
      rw [← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)] at hmul ⊢
      field_simp at hmul ⊢
      have hfac : η * (2 * pTan δ η - κ * (-(3 * η * η ^ (γ - 1) * fTan (δ / η)) + 2 * g η -
          3 * (η - δ) * deriv g η)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left hηne]
  have hg_c3 : ContDiffOn ℝ 3 g (Ioi 0) := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hg_c2.differentiableOn (by norm_num), fun h ↦ absurd h (by simp), ?_⟩
    have htan_slice : ContDiffOn ℝ 2 (fun η : ℝ ↦ pTan (2 * η) η) (Ioi 0) :=
      hpT_c2.comp ((contDiffOn_const.mul contDiffOn_id).prodMk contDiffOn_id)
        fun η (hη : 0 < η) ↦ ⟨mul_pos two_pos hη, hη⟩
    have hrhs : ContDiffOn ℝ 2 (fun η : ℝ ↦
        (2 / (3 * η)) * (κ⁻¹ * pTan (2 * η) η + (3 / 2) * fTan 2 * η ^ γ - g η)) (Ioi 0) :=
      (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) fun _ (hη : 0 < _) ↦
        mul_ne_zero (by norm_num) hη.ne').mul
        (((contDiffOn_const.mul htan_slice).add (contDiffOn_const.mul
          (contDiffOn_id.rpow_const_of_ne fun _ (hη : 0 < _) ↦ hη.ne'))).sub hg_c2)
    refine hrhs.congr fun η (hη : 0 < η) ↦ ?_
    have h2η := htan (2 * η) (mul_pos two_pos hη) η hη
    rw [scaleInvPTan_def, mul_div_cancel_right₀ (2 : ℝ) hη.ne'] at h2η
    have hηne := hη.ne'; field_simp at h2η ⊢; linarith
  exact ⟨fRad, fTan, g, hfR_c2, hfT_c2, hg_c3, hF, fun δ hδ η hη ↦ ⟨hrad δ hδ η hη, htan δ hδ η hη⟩⟩

end ScaleInvPro

/-! ### 3. Constant Boundary Shear Reduction -/

section CBSReduction

/-- Varying `g` while holding `(fRad, fTan)` fixed yields dynamically equivalent scale-invariant
constitutive functions (`Polytropic_prestressed12.tex`, line 1460). -/
theorem areDynamicallyEquivalent_scaleInv {κ γ : ℝ} {fRad fTan g₁ g₂ : ℝ → ℝ}
    (hfR : DifferentiableOn ℝ fRad (Ioi 0))
    (hg₁ : DifferentiableOn ℝ g₁ (Ioi 0)) (hg₂ : DifferentiableOn ℝ g₂ (Ioi 0)) :
    AreDynamicallyEquivalent (scaleInvPRad κ γ fRad g₁) (scaleInvPTan κ γ fTan g₁)
      (scaleInvPRad κ γ fRad g₂) (scaleInvPTan κ γ fTan g₂) := fun δ hδ η hη ↦ by
  have hf_at := (hfR (δ / η) (div_pos hδ hη)).differentiableAt (isOpen_Ioi.mem_nhds (div_pos hδ hη))
  refine ⟨by rw [aHat_scaleInvPRad hf_at hη, aHat_scaleInvPRad hf_at hη], ?_⟩
  by_cases hEq : δ = η
  · subst hEq; rw [bHat_diag, bHat_diag]
  · rw [bHat_scaleInv_of_ne hf_at ((hg₁ η hη).differentiableAt (isOpen_Ioi.mem_nhds hη)) hη hEq,
      bHat_scaleInv_of_ne hf_at ((hg₂ η hη).differentiableAt (isOpen_Ioi.mem_nhds hη)) hη hEq]

/-- Scale-invariant CBS radial pressure `\widehat{p}_\mathrm{rad}` from `\label{scaleinvconsteq2}`
(`Polytropic_prestressed12.tex`, line 1467). -/
def scaleInvCBSPRad (κ γ : ℝ) (fRad : ℝ → ℝ) (δ η : ℝ) : ℝ :=
  κ * (3 * fRad (δ / η) * η ^ γ + (η ^ γ - 1) / γ)

/-- Defining equation for `scaleInvCBSPRad`. -/
theorem scaleInvCBSPRad_def (κ γ : ℝ) (fRad : ℝ → ℝ) (δ η : ℝ) :
    scaleInvCBSPRad κ γ fRad δ η = κ * (3 * fRad (δ / η) * η ^ γ + (η ^ γ - 1) / γ) := rfl

/-- Scale-invariant CBS tangential pressure `\widehat{p}_\mathrm{tan}` from
`\label{scaleinvconsteq2}` (`Polytropic_prestressed12.tex`, line 1468). -/
def scaleInvCBSPTan (κ γ : ℝ) (fTan : ℝ → ℝ) (δ η : ℝ) : ℝ :=
  κ * (-(3 / 2) * (fTan (δ / η) + 1 - δ / η) * η ^ γ + (η ^ γ - 1) / γ)

/-- Defining equation for `scaleInvCBSPTan`. -/
theorem scaleInvCBSPTan_def (κ γ : ℝ) (fTan : ℝ → ℝ) (δ η : ℝ) :
    scaleInvCBSPTan κ γ fTan δ η =
      κ * (-(3 / 2) * (fTan (δ / η) + 1 - δ / η) * η ^ γ + (η ^ γ - 1) / γ) := rfl

private lemma hasDerivAt_cbsG {γ η : ℝ} (hγ : γ ≠ 0) (hη : 0 < η) :
    HasDerivAt (fun t : ℝ ↦ (t ^ γ - 1) / γ) (η ^ (γ - 1)) η :=
  (((Real.hasDerivAt_rpow_const (Or.inl hη.ne') (p := γ)).sub_const 1).div_const γ).congr_deriv
    (by field_simp)

private lemma scaleInvCBSPRad_eq_scaleInvPRad (κ γ : ℝ) (fRad : ℝ → ℝ) :
    scaleInvCBSPRad κ γ fRad = scaleInvPRad κ γ fRad (fun t ↦ (t ^ γ - 1) / γ) := rfl

private lemma scaleInvCBSPTan_eq_scaleInvPTan {κ γ δ η : ℝ} (hγ : γ ≠ 0) (hη : 0 < η)
    (fTan : ℝ → ℝ) :
    scaleInvCBSPTan κ γ fTan δ η = scaleInvPTan κ γ fTan (fun t ↦ (t ^ γ - 1) / γ) δ η := by
  rw [scaleInvCBSPTan_def, scaleInvPTan_def, (hasDerivAt_cbsG hγ hη).deriv,
    ← pos_mul_rpow_eq hη (show 1 + (γ - 1) = γ by ring)]
  have hηne := hη.ne'; field_simp; ring

private lemma scaleInv_cbs_solve {γ L : ℝ} {g : ℝ → ℝ} (hγ : 0 < γ)
    (hdg1 : HasDerivAt g 1 1) (hg_form : ∀ η > 0, g η = 3 * L * (1 - η ^ γ)) :
    L = -(3 * γ)⁻¹ ∧ ∀ η > 0, g η = (η ^ γ - 1) / γ := by
  have hev : g =ᶠ[𝓝 (1 : ℝ)] fun η ↦ 3 * L * (1 - η ^ γ) :=
    eventually_of_mem (Ioi_mem_nhds zero_lt_one) hg_form
  have hder : HasDerivAt g (-3 * γ * L) 1 :=
    ((((Real.hasDerivAt_rpow_const (Or.inl one_ne_zero) (p := γ)).const_sub 1).const_mul (3 * L)
      |>.congr_of_eventuallyEq hev).congr_deriv (by rw [Real.one_rpow]; ring))
  have hslope : -3 * γ * L = 1 := hder.unique hdg1
  have hγne := hγ.ne'
  have hL : L = -(3 * γ)⁻¹ := by field_simp at hslope ⊢; linarith
  exact ⟨hL, fun η hη ↦ by rw [hg_form η hη, hL]; field_simp; ring⟩

/-- CBS uniqueness (`\label{ybeq}`, lines 1460–1472) for `y_b > 0`: if `scaleInvPRad κ γ fRad g`
satisfies `SatisfiesCBSWith _ y_b`, `g 1 = 0`, `HasDerivAt g 1 1`, `κ ≠ 0`, and `γ > 0`, then
`fRad y_b = -(3 * γ)⁻¹`, `g η = (η ^ γ - 1) / γ` for all `η > 0`, and
`-scaleInvPRad κ γ fRad g y_b 1 = κ / γ`. -/
theorem scaleInv_cbs_pos_unique {κ γ y_b : ℝ} {fRad g : ℝ → ℝ}
    (hκ : κ ≠ 0) (hγ : 0 < γ) (hyb : 0 < y_b) (hg1 : g 1 = 0) (hdg1 : HasDerivAt g 1 1)
    (hcbs : SatisfiesCBSWith (scaleInvPRad κ γ fRad g) y_b) :
    fRad y_b = -(3 * γ)⁻¹ ∧ (∀ η > 0, g η = (η ^ γ - 1) / γ) ∧
    -scaleInvPRad κ γ fRad g y_b 1 = κ / γ := by
  obtain ⟨hfyb, hg_eq⟩ := scaleInv_cbs_solve (L := fRad y_b) hγ hdg1 fun η hη ↦ by
    have h1 := hcbs.eq_at_one hyb hη
    rw [scaleInvPRad_def, scaleInvPRad_def, mul_div_cancel_right₀ y_b hη.ne', div_one,
      Real.one_rpow, mul_one, hg1, add_zero] at h1
    linarith [mul_left_cancel₀ hκ h1]
  refine ⟨hfyb, hg_eq, ?_⟩
  rw [scaleInvPRad_def, div_one, Real.one_rpow, mul_one, hg1, add_zero, hfyb]
  have hγne := hγ.ne'; field_simp

/-- CBS uniqueness (`\label{ybeq}`, lines 1460–1472) for `y_b = 0`: if `fRad y → L` as `y → 0⁺`,
`scaleInvPRad κ γ fRad g` satisfies `SatisfiesCBSWith _ 0`, `g 1 = 0`, `HasDerivAt g 1 1`, `κ ≠ 0`,
and `γ > 0`, then `L = -(3 * γ)⁻¹`, `g η = (η ^ γ - 1) / γ` for all `η > 0`, and
`scaleInvPRad κ γ fRad g δ 1 → -(κ / γ)` as `δ → 0⁺`. -/
theorem scaleInv_cbs_zero_unique {κ γ L : ℝ} {fRad g : ℝ → ℝ}
    (hκ : κ ≠ 0) (hγ : 0 < γ) (hg1 : g 1 = 0) (hdg1 : HasDerivAt g 1 1)
    (hfL : Tendsto fRad (𝓝[>] 0) (𝓝 L))
    (hcbs : SatisfiesCBSWith (scaleInvPRad κ γ fRad g) 0) :
    L = -(3 * γ)⁻¹ ∧ (∀ η > 0, g η = (η ^ γ - 1) / γ) ∧
    Tendsto (fun δ ↦ scaleInvPRad κ γ fRad g δ 1) (𝓝[>] 0) (𝓝 (-(κ / γ))) := by
  rcases hcbs with ⟨h0, _⟩ | ⟨_, c, hc⟩
  · exact absurd h0 (lt_irrefl 0)
  · have hlim_η : ∀ η > 0, κ * (3 * L * η ^ γ + g η) = c := fun η hη ↦ by
      have hdiv : Tendsto (fun δ : ℝ ↦ δ / η) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_id.mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).div_const η,
         eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ div_pos hδ hη⟩
      exact tendsto_nhds_unique
        ((((hfL.comp hdiv).const_mul 3).mul_const (η ^ γ)).add_const (g η) |>.const_mul κ)
        (hc η hη)
    have hc1 := hlim_η 1 zero_lt_one; rw [Real.one_rpow, mul_one, hg1, add_zero] at hc1
    obtain ⟨hL, hg_eq⟩ := scaleInv_cbs_solve (L := L) hγ hdg1 fun η hη ↦ by
      linarith [mul_left_cancel₀ hκ ((hlim_η η hη).trans hc1.symm)]
    have hceq : c = -(κ / γ) := by rw [← hc1, hL]; have hγne := hγ.ne'; field_simp
    exact ⟨hL, hg_eq, hceq ▸ hc 1 zero_lt_one⟩

/-- Global strict hyperbolicity characterization (line 1471): for `κ > 0` and differentiable
`fRad` on `(0, ∞)`, `scaleInvCBSPRad κ γ fRad` is globally strictly hyperbolic iff
`0 < deriv fRad y` for all `y > 0`. -/
theorem isGloballyStrictlyHyperbolic_scaleInvCBS_iff {κ γ : ℝ} {fRad : ℝ → ℝ}
    (hκ : 0 < κ) (hfR : DifferentiableOn ℝ fRad (Ioi 0)) :
    IsGloballyStrictlyHyperbolic (scaleInvCBSPRad κ γ fRad) ↔ ∀ y > 0, 0 < deriv fRad y := by
  have hpd : ∀ δ > 0, ∀ η > 0, partialDelta (scaleInvCBSPRad κ γ fRad) δ η =
      3 * κ * deriv fRad (δ / η) * η ^ (γ - 1) := fun δ hδ η hη ↦ by
    rw [scaleInvCBSPRad_eq_scaleInvPRad, ← aHat_def, aHat_scaleInvPRad
      ((hfR (δ / η) (div_pos hδ hη)).differentiableAt (isOpen_Ioi.mem_nhds (div_pos hδ hη))) hη]
  refine ⟨fun hhyp y hy ↦ ?_, fun hpos δ hδ η hη ↦ by
    rw [hpd δ hδ η hη]
    exact mul_pos (mul_pos (by positivity) (hpos (δ / η) (div_pos hδ hη)))
      (Real.rpow_pos_of_pos hη _)⟩
  have hpos := hhyp y hy 1 zero_lt_one
  rw [hpd y hy 1 zero_lt_one, div_one, Real.one_rpow, mul_one] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Uniqueness of the positive CBS boundary shear solution `fRad y_b = -(3 * γ)⁻¹` under strict
hyperbolicity `∀ y > 0, 0 < deriv fRad y` (line 1471). -/
theorem scaleInvCBS_boundaryShear_unique {γ y₁ y₂ : ℝ} {fRad : ℝ → ℝ}
    (hfR : DifferentiableOn ℝ fRad (Ioi 0)) (hpos : ∀ y > 0, 0 < deriv fRad y)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (h1 : fRad y₁ = -(3 * γ)⁻¹) (h2 : fRad y₂ = -(3 * γ)⁻¹) :
    y₁ = y₂ :=
  (strictMonoOn_of_deriv_pos (convex_Ioi 0) hfR.continuousOn fun x hx ↦
    hpos x (by simpa [interior_Ioi] using hx)).injOn hy₁ hy₂ (h1.trans h2.symm)

end CBSReduction

/-! ### 4. Hyperelastic Scale-Invariant Constitutive Functions (Proposition `\label{polypro}`) -/

section PolyPro

/-- Shear function `S(y) = ∫₁ʸ f_rad(s) / s² ds` from Proposition `\label{polypro}`
(`Polytropic_prestressed12.tex`, line 1538). -/
def scaleInvShear (fRad : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..y, fRad s / s ^ 2

/-- Defining equation for `scaleInvShear`. -/
theorem scaleInvShear_def (fRad : ℝ → ℝ) (y : ℝ) :
    scaleInvShear fRad y = ∫ s in (1 : ℝ)..y, fRad s / s ^ 2 := rfl

/-- Scale-invariant stored energy `\widehat{w}` from `\label{scaleinvariantw}`
(`Polytropic_prestressed12.tex`, lines 1531–1535), branched at `γ = 1`. -/
def scaleInvStoredEnergy (κ γ : ℝ) (S : ℝ → ℝ) (δ η : ℝ) : ℝ :=
  if γ = 1 then
    κ * (3 * S (δ / η) - (δ / η)⁻¹ - Real.log (δ / η) + Real.log δ + δ⁻¹)
  else
    κ * (η ^ (γ - 1) * (3 * S (δ / η) - γ⁻¹ * (δ / η)⁻¹ + (γ - 1)⁻¹) + δ⁻¹ / γ - (γ - 1)⁻¹)

/-- Defining equation for `scaleInvStoredEnergy`. -/
theorem scaleInvStoredEnergy_def (κ γ : ℝ) (S : ℝ → ℝ) (δ η : ℝ) :
    scaleInvStoredEnergy κ γ S δ η =
      if γ = 1 then
        κ * (3 * S (δ / η) - (δ / η)⁻¹ - Real.log (δ / η) + Real.log δ + δ⁻¹)
      else
        κ * (η ^ (γ - 1) * (3 * S (δ / η) - γ⁻¹ * (δ / η)⁻¹ + (γ - 1)⁻¹) +
          δ⁻¹ / γ - (γ - 1)⁻¹) := rfl

private lemma uIcc_one_subset_Ioi {x : ℝ} (hx : 0 < x) : uIcc (1 : ℝ) x ⊆ Ioi 0 := fun _ hs ↦ by
  rw [mem_uIcc] at hs; change 0 < _; rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma hasDerivAt_scaleInvShear {fRad : ℝ → ℝ} (hf : ContinuousOn fRad (Ioi 0))
    {y : ℝ} (hy : 0 < y) : HasDerivAt (scaleInvShear fRad) (fRad y / y ^ 2) y := by
  have hg : ContinuousOn (fun s ↦ fRad s / s ^ 2) (Ioi 0) :=
    hf.div (continuousOn_id.pow 2) fun _ hs ↦ pow_ne_zero 2 (ne_of_gt hs)
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.mono (uIcc_one_subset_Ioi hy)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter isOpen_Ioi y hy) (hg.continuousAt (isOpen_Ioi.mem_nhds hy))

private lemma contDiffOn_scaleInvShear {fRad : ℝ → ℝ} (hf : ContDiffOn ℝ 2 fRad (Ioi 0)) :
    ContDiffOn ℝ 3 (scaleInvShear fRad) (Ioi 0) := by
  rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun y hy ↦ (hasDerivAt_scaleInvShear hf.continuousOn hy).differentiableAt
      |>.differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
  exact (hf.div (contDiffOn_id.pow 2) fun _ hs ↦ pow_ne_zero 2 (ne_of_gt hs)).congr
    fun y hy ↦ (hasDerivAt_scaleInvShear hf.continuousOn hy).deriv

private lemma contDiffOn_scaleInvStoredEnergy {κ γ : ℝ} {S : ℝ → ℝ}
    (hS : ContDiffOn ℝ 3 S (Ioi 0)) :
    ContDiffOn ℝ 3 (Function.uncurry (scaleInvStoredEnergy κ γ S)) (Ioi 0 ×ˢ Ioi 0) := by
  have hSc := hS.comp contDiffOn_div_pos fun _ hp ↦ div_pos hp.1 hp.2
  have hdiv_inv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (p.1 / p.2)⁻¹) (Ioi 0 ×ˢ Ioi 0) :=
    contDiffOn_div_pos.inv fun _ hp ↦ (div_pos hp.1 hp.2).ne'
  have hfst_inv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.1⁻¹) (Ioi 0 ×ˢ Ioi 0) :=
    contDiffOn_fst.inv fun _ hp ↦ hp.1.ne'
  by_cases hγ : γ = 1
  · have hfun : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦
        κ * (3 * S (p.1 / p.2) - (p.1 / p.2)⁻¹ - Real.log (p.1 / p.2) +
          Real.log p.1 + p.1⁻¹)) (Ioi 0 ×ˢ Ioi 0) :=
      contDiffOn_const.mul (((((contDiffOn_const.mul hSc).sub hdiv_inv).sub
        (contDiffOn_div_pos.log fun _ hp ↦ (div_pos hp.1 hp.2).ne')).add
        (contDiffOn_fst.log fun _ hp ↦ hp.1.ne')).add hfst_inv)
    exact hfun.congr fun _ _ ↦ by simp [Function.uncurry, scaleInvStoredEnergy_def, hγ]
  · have heta : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.2 ^ (γ - 1)) (Ioi 0 ×ˢ Ioi 0) :=
      contDiffOn_snd.rpow_const_of_ne fun _ hp ↦ hp.2.ne'
    have hfun : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦
        κ * (p.2 ^ (γ - 1) * (3 * S (p.1 / p.2) - γ⁻¹ * (p.1 / p.2)⁻¹ + (γ - 1)⁻¹) +
          p.1⁻¹ / γ - (γ - 1)⁻¹)) (Ioi 0 ×ˢ Ioi 0) :=
      contDiffOn_const.mul (((heta.mul (((contDiffOn_const.mul hSc).sub
        (contDiffOn_const.mul hdiv_inv)).add contDiffOn_const)).add
        (hfst_inv.div_const γ)).sub contDiffOn_const)
    exact hfun.congr fun _ _ ↦ by simp [Function.uncurry, scaleInvStoredEnergy_def, hγ]

private lemma isHyperelasticWith_scaleInvStoredEnergy {κ γ : ℝ} {S fRad fTan : ℝ → ℝ}
    (hγ : γ ≠ 0) (hS : ContDiffOn ℝ 3 S (Ioi 0)) (hS1 : S 1 = 0)
    (hfR : ∀ y > 0, fRad y = y ^ 2 * deriv S y)
    (hfT : ∀ y > 0, fTan y = fRad y + 3 * (1 - γ) * y * S y) :
    IsHyperelasticWith (scaleInvCBSPRad κ γ fRad) (scaleInvCBSPTan κ γ fTan)
      (scaleInvStoredEnergy κ γ S) := by
  refine ⟨contDiffOn_scaleInvStoredEnergy hS, ?_, fun δ hδ η hη ↦ ?_⟩
  · rw [scaleInvStoredEnergy_def]
    by_cases hγ1 : γ = 1
    · simp [hγ1, hS1]
    · simp only [hγ1, div_one, Real.one_rpow, hS1, mul_zero, inv_one, mul_one, zero_sub,
        one_mul, ↓reduceIte]; ring
  · have hδne := hδ.ne'; have hηne := hη.ne'; have hy : 0 < δ / η := div_pos hδ hη
    have hS_at := diffAt_of_contDiffOn_Ioi (by norm_num) hS hy
    have hdS : deriv S (δ / η) = fRad (δ / η) / (δ / η) ^ 2 := by
      have h1 := hfR (δ / η) hy; have hy2 : (δ / η) ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
      field_simp at h1 ⊢; linarith
    have hdiv_inv_d : HasDerivAt (fun s ↦ (s / η)⁻¹) (-(η / δ ^ 2)) δ :=
      (((hasDerivAt_inv hδne).const_mul η).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by field_simp)
    have hS_d : HasDerivAt (fun s ↦ S (s / η)) (deriv S (δ / η) * η⁻¹) δ := by
      simpa only [Function.comp_def] using hS_at.hasDerivAt.comp δ
        (by simpa using (hasDerivAt_id' δ).div_const η : HasDerivAt (fun s ↦ s / η) η⁻¹ δ)
    have hdiv_e : HasDerivAt (fun t ↦ δ / t) (-(δ / η ^ 2)) η := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hηne).const_mul δ
    have hS_e : HasDerivAt (fun t ↦ S (δ / t)) (deriv S (δ / η) * -(δ / η ^ 2)) η := by
      simpa only [Function.comp_def] using hS_at.hasDerivAt.comp η hdiv_e
    have hdiv_inv_e : HasDerivAt (fun t ↦ (δ / t)⁻¹) δ⁻¹ η :=
      (by simpa using (hasDerivAt_id' η).div_const δ :
        HasDerivAt (fun t ↦ t / δ) δ⁻¹ η).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ inv_div δ t)
    have hft := hfT (δ / η) hy
    by_cases hγ1 : γ = 1
    · subst hγ1
      have hlog_d : HasDerivAt (fun s ↦ Real.log (s / η)) ((δ / η)⁻¹ * η⁻¹) δ :=
        ((by simpa using (hasDerivAt_id' δ).div_const η :
          HasDerivAt (fun s ↦ s / η) η⁻¹ δ).log hy.ne').congr_deriv (by ring)
      have hd_w : HasDerivAt (fun s ↦ scaleInvStoredEnergy κ 1 S s η)
          (scaleInvCBSPRad κ 1 fRad δ η / δ ^ 2) δ := by
        have hraw := (((((hS_d.const_mul 3).fun_sub hdiv_inv_d).fun_sub hlog_d).fun_add
          (Real.hasDerivAt_log hδne)).fun_add (hasDerivAt_inv hδne)).const_mul κ
        refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          simp [scaleInvStoredEnergy_def])).congr_deriv ?_
        rw [scaleInvCBSPRad_def, hdS, Real.rpow_one, div_one]; field_simp; ring
      have he_w : HasDerivAt (scaleInvStoredEnergy κ 1 S δ)
          (κ * (-3 * fRad (δ / η) / δ - δ⁻¹ + η⁻¹)) η := by
        have hlog_e : HasDerivAt (fun t ↦ Real.log (δ / t)) ((δ / η)⁻¹ * -(δ / η ^ 2)) η :=
          (hdiv_e.log hy.ne').congr_deriv (by ring)
        have hraw := (((((hS_e.const_mul 3).fun_sub hdiv_inv_e).fun_sub hlog_e).add_const
          (Real.log δ)).add_const δ⁻¹).const_mul κ
        refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          simp [scaleInvStoredEnergy_def])).congr_deriv ?_
        rw [hdS]; field_simp; ring
      refine ⟨by rw [partialDelta_eq_of_hasDerivAt hd_w]; field_simp, ?_⟩
      rw [partialEta_eq_of_hasDerivAt he_w, scaleInvCBSPTan_def, scaleInvCBSPRad_def, hft,
        Real.rpow_one, div_one]; field_simp; ring
    · have hpow_mul : η * η ^ (γ - 1) = η ^ γ := pos_mul_rpow_eq hη (by ring)
      have hpow_mul2 : η * η ^ (γ - 1 - 1) = η ^ (γ - 1) := pos_mul_rpow_eq hη (by ring)
      have hd_w : HasDerivAt (fun s ↦ scaleInvStoredEnergy κ γ S s η)
          (scaleInvCBSPRad κ γ fRad δ η / δ ^ 2) δ := by
        have hraw := (((((hS_d.const_mul 3).fun_sub (hdiv_inv_d.const_mul γ⁻¹)).add_const
          (γ - 1)⁻¹).const_mul (η ^ (γ - 1))).fun_add ((hasDerivAt_inv hδne).div_const γ)
          |>.sub_const (γ - 1)⁻¹).const_mul κ
        refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
          simp [scaleInvStoredEnergy_def, hγ1])).congr_deriv ?_
        rw [scaleInvCBSPRad_def, hdS, ← hpow_mul]; field_simp; ring
      have he_w : HasDerivAt (scaleInvStoredEnergy κ γ S δ)
          (κ * ((γ - 1) * η ^ (γ - 1 - 1) * (3 * S (δ / η) - γ⁻¹ * (δ / η)⁻¹ + (γ - 1)⁻¹) +
            η ^ (γ - 1) * (-3 * fRad (δ / η) / δ - (γ * δ)⁻¹))) η := by
        have hu := ((hS_e.const_mul 3).fun_sub (hdiv_inv_e.const_mul γ⁻¹)).add_const (γ - 1)⁻¹
        have hraw := (((Real.hasDerivAt_rpow_const (Or.inl hηne) (p := γ - 1)).fun_mul hu
          |>.add_const (δ⁻¹ / γ)).sub_const (γ - 1)⁻¹).const_mul κ
        refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
          simp [scaleInvStoredEnergy_def, hγ1])).congr_deriv ?_
        rw [hdS]; field_simp
      refine ⟨by rw [partialDelta_eq_of_hasDerivAt hd_w]; field_simp, ?_⟩
      rw [partialEta_eq_of_hasDerivAt he_w, scaleInvCBSPTan_def, scaleInvCBSPRad_def, hft]
      have hm : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
      have hpow_g : η * (η * η ^ (γ - 1 - 1)) = η ^ γ := by rw [hpow_mul2, hpow_mul]
      rw [← hpow_g, ← hpow_mul2]; field_simp; ring

/-- Proposition `\label{polypro}` (`\label{scaleinvariantw}`, lines 1521–1539): when `fRad ∈ C²`
and `fTan` satisfies `\label{hypercond}`, `scaleInvStoredEnergy κ γ (scaleInvShear fRad)`
witnesses hyperelasticity of `(scaleInvCBSPRad κ γ fRad, scaleInvCBSPTan κ γ fTan)`. -/
theorem isHyperelasticWith_scaleInvCBS_of_shear {κ γ : ℝ} {fRad fTan : ℝ → ℝ}
    (hγ : γ ≠ 0) (hfR : ContDiffOn ℝ 2 fRad (Ioi 0))
    (hhyper : ∀ y > 0, fTan y = fRad y + 3 * (1 - γ) * y * scaleInvShear fRad y) :
    IsHyperelasticWith (scaleInvCBSPRad κ γ fRad) (scaleInvCBSPTan κ γ fTan)
      (scaleInvStoredEnergy κ γ (scaleInvShear fRad)) :=
  isHyperelasticWith_scaleInvStoredEnergy hγ (contDiffOn_scaleInvShear hfR)
    (by simp [scaleInvShear_def]) (fun y hy ↦ by
      rw [(hasDerivAt_scaleInvShear hfR.continuousOn hy).deriv]
      have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'; field_simp) hhyper

/-- Forward characterization of Proposition `\label{polypro}` (`\label{hypercond}`, lines
1516–1520): under `κ > 0, γ > 0`, `fRad ∈ C²((0, ∞))`, and `fRad 1 = fTan 1 = 0`,
`(scaleInvCBSPRad κ γ fRad, scaleInvCBSPTan κ γ fTan)` is hyperelastic iff
`fTan y = fRad y + 3 * (1 - γ) * y * scaleInvShear fRad y` for all `y > 0`. -/
theorem isHyperelastic_scaleInvCBS_iff {κ γ : ℝ} {fRad fTan : ℝ → ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hfR : ContDiffOn ℝ 2 fRad (Ioi 0))
    (hfR1 : fRad 1 = 0) (hfT1 : fTan 1 = 0) :
    IsHyperelastic (scaleInvCBSPRad κ γ fRad) (scaleInvCBSPTan κ γ fTan) ↔
      ∀ y > 0, fTan y = fRad y + 3 * (1 - γ) * y * scaleInvShear fRad y := by
  refine ⟨?_, fun h ↦ ⟨_, isHyperelasticWith_scaleInvCBS_of_shear hγ.ne' hfR h⟩⟩
  rintro ⟨wHat, hw_c3, _, hw_eq⟩
  let fTan₀ : ℝ → ℝ := fun y ↦ fRad y + 3 * (1 - γ) * y * scaleInvShear fRad y
  let w₀ : ℝ → ℝ → ℝ := scaleInvStoredEnergy κ γ (scaleInvShear fRad)
  have hw₀ : IsHyperelasticWith (scaleInvCBSPRad κ γ fRad) (scaleInvCBSPTan κ γ fTan₀) w₀ :=
    isHyperelasticWith_scaleInvCBS_of_shear hγ.ne' hfR fun _ _ ↦ rfl
  have hdiff_d : ∀ δ > 0, ∀ η > 0, wHat δ η - w₀ δ η = wHat 1 η - w₀ 1 η := fun δ hδ η hη ↦ by
    refine eq_const_on_Ioi_of_deriv_eq_zero (fun s hs ↦
      (diffAt_fst_pos (by norm_num) hw_c3 hs hη).fun_sub
        (diffAt_fst_pos (by norm_num) hw₀.1 hs hη)) (fun s hs ↦ ?_) hδ zero_lt_one
    have hp : partialDelta wHat s η = partialDelta w₀ s η := mul_left_cancel₀
      (pow_ne_zero 2 hs.ne') ((hw_eq s hs η hη).1.symm.trans (hw₀.2.2 s hs η hη).1)
    rw [((diffAt_fst_pos (by norm_num) hw_c3 hs hη).hasDerivAt.fun_sub
      (diffAt_fst_pos (by norm_num) hw₀.1 hs hη).hasDerivAt).deriv,
      ← partialDelta_def, ← partialDelta_def, hp, sub_self]
  have hpe_eq : ∀ δ > 0, ∀ η > 0,
      partialEta wHat δ η - partialEta w₀ δ η = partialEta wHat 1 η - partialEta w₀ 1 η :=
    fun δ hδ η hη ↦ by
      have hev : (fun t ↦ wHat δ t - w₀ δ t) =ᶠ[𝓝 η] fun t ↦ wHat 1 t - w₀ 1 t :=
        eventually_of_mem (Ioi_mem_nhds hη) (hdiff_d δ hδ)
      have hL := ((diffAt_snd_pos (by norm_num) hw_c3 hδ hη).hasDerivAt.fun_sub
        (diffAt_snd_pos (by norm_num) hw₀.1 hδ hη).hasDerivAt).deriv
      have hR := ((diffAt_snd_pos (by norm_num) hw_c3 zero_lt_one hη).hasDerivAt.fun_sub
        (diffAt_snd_pos (by norm_num) hw₀.1 zero_lt_one hη).hasDerivAt).deriv
      rw [partialEta_def, partialEta_def, partialEta_def, partialEta_def, ← hL, ← hR, hev.deriv_eq]
  have hpe1 : partialEta wHat 1 1 = partialEta w₀ 1 1 := by
    have h1 := (hw_eq 1 zero_lt_one 1 zero_lt_one).2
    have h2 := (hw₀.2.2 1 zero_lt_one 1 zero_lt_one).2
    have hT1 : scaleInvCBSPTan κ γ fTan 1 1 = scaleInvCBSPRad κ γ fRad 1 1 := by
      rw [scaleInvCBSPTan_def, scaleInvCBSPRad_def, div_one, hfR1, hfT1]; ring
    have hT0 : scaleInvCBSPTan κ γ fTan₀ 1 1 = scaleInvCBSPRad κ γ fRad 1 1 := by
      rw [scaleInvCBSPTan_def, scaleInvCBSPRad_def, div_one, hfR1]
      simp [fTan₀, hfR1, scaleInvShear_def]
    linarith
  intro y hy
  have hpey : partialEta wHat y 1 = partialEta w₀ y 1 := by
    have := hpe_eq y hy 1 zero_lt_one; linarith
  have htan_eq : scaleInvCBSPTan κ γ fTan y 1 = scaleInvCBSPTan κ γ fTan₀ y 1 := by
    rw [(hw_eq y hy 1 zero_lt_one).2, (hw₀.2.2 y hy 1 zero_lt_one).2, hpey]
  rw [scaleInvCBSPTan_def, scaleInvCBSPTan_def, div_one, Real.one_rpow, mul_one] at htan_eq
  have h2 := mul_left_cancel₀ hκ.ne' htan_eq; dsimp only [fTan₀] at h2; linarith

private lemma isElastic_and_scaleInv_congr_pos {κ ν γ : ℝ} {p₁ q₁ p₂ q₂ : ℝ → ℝ → ℝ}
    (h1 : IsElasticConstitutive κ ν p₁ q₁ ∧ IsScaleInvariantConstitutive γ p₁ q₁)
    (hp : ∀ δ > 0, ∀ η > 0, p₁ δ η = p₂ δ η) (hq : ∀ δ > 0, ∀ η > 0, q₁ δ η = q₂ δ η) :
    IsElasticConstitutive κ ν p₂ q₂ ∧ IsScaleInvariantConstitutive γ p₂ q₂ := by
  rcases h1 with ⟨hel, hinv⟩
  rcases (isElasticConstitutive_def _ _ _ _).1 hel with
    ⟨hκ, hν1, hν2, hp_c2, hq_c2, hdiag, hp1, hq1, hdR, heR, hdT, heT⟩
  have ha_eq : ∀ δ > 0, ∀ η > 0, aHat p₂ δ η = aHat p₁ δ η := fun δ hδ η hη ↦ by
    rw [aHat_def, aHat_def, partialDelta_congr_pos hp hδ hη]
  have hb_eq : ∀ δ > 0, ∀ η > 0, bHat p₂ q₂ δ η = bHat p₁ q₁ δ η := fun δ hδ η hη ↦ by
    by_cases hEq : δ = η
    · subst hEq; rw [bHat_diag, bHat_diag]
    · rw [bHat_of_ne hEq, bHat_of_ne hEq, hp δ hδ η hη, hq δ hδ η hη,
        partialEta_congr_pos hp hδ hη]
  refine ⟨⟨hκ, hν1, hν2, hp_c2.congr fun p hm ↦ (hp p.1 hm.1 p.2 hm.2).symm,
      hq_c2.congr fun p hm ↦ (hq p.1 hm.1 p.2 hm.2).symm, fun δ hδ ↦ ⟨by
        rw [← hp δ hδ δ hδ, ← hq δ hδ δ hδ]; exact (hdiag δ hδ).1, by
        rw [← partialEta_congr_pos (f := fun s t ↦ p₁ s t + 2 * q₁ s t)
          (fun s hs t ht ↦ by rw [hp s hs t ht, hq s hs t ht]) hδ hδ]; exact (hdiag δ hδ).2⟩,
      (hp 1 zero_lt_one 1 zero_lt_one).symm.trans hp1,
      (hq 1 zero_lt_one 1 zero_lt_one).symm.trans hq1,
      by rw [← partialDelta_congr_pos hp zero_lt_one zero_lt_one]; exact hdR,
      by rw [← partialEta_congr_pos hp zero_lt_one zero_lt_one]; exact heR,
      by rw [← partialDelta_congr_pos hq zero_lt_one zero_lt_one]; exact hdT,
      by rw [← partialEta_congr_pos hq zero_lt_one zero_lt_one]; exact heT⟩,
    fun ε hε δ hδ η hη ↦ by
      rw [ha_eq _ (mul_pos hε hδ) _ (mul_pos hε hη), ha_eq δ hδ η hη,
        hb_eq _ (mul_pos hε hδ) _ (mul_pos hε hη), hb_eq δ hδ η hη]
      exact hinv ε hε δ hδ η hη⟩

/-- Converse direction of Proposition `\label{polypro}` (`\label{condG}`,
lines 1540–1547): given `S ∈ C³((0, ∞))` satisfying `S 1 = 0`, `S' 1 = 0`, and
`S'' 1 = (1 - ν) / (1 + ν)`, the functions `fRad y = y² S'(y)` and
`fTan y = fRad y + 3 (1 - γ) y S(y)` yield a scale-invariant elastic constitutive function with
stored energy `scaleInvStoredEnergy κ γ S`. -/
theorem polypro_converse {κ ν γ : ℝ} {S : ℝ → ℝ}
    (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) (hγ : 0 < γ)
    (hS : ContDiffOn ℝ 3 S (Ioi 0))
    (hS0 : S 1 = 0) (hS1 : deriv S 1 = 0) (hS2 : deriv (deriv S) 1 = (1 - ν) / (1 + ν)) :
    let fRad : ℝ → ℝ := fun y ↦ y ^ 2 * deriv S y
    let fTan : ℝ → ℝ := fun y ↦ fRad y + 3 * (1 - γ) * y * S y
    IsElasticConstitutive κ ν (scaleInvCBSPRad κ γ fRad) (scaleInvCBSPTan κ γ fTan) ∧
    IsScaleInvariantConstitutive γ (scaleInvCBSPRad κ γ fRad) (scaleInvCBSPTan κ γ fTan) ∧
    IsHyperelasticWith (scaleInvCBSPRad κ γ fRad) (scaleInvCBSPTan κ γ fTan)
      (scaleInvStoredEnergy κ γ S) := by
  let fRad : ℝ → ℝ := fun y ↦ y ^ 2 * deriv S y
  let fTan : ℝ → ℝ := fun y ↦ fRad y + 3 * (1 - γ) * y * S y
  let g : ℝ → ℝ := fun η ↦ (η ^ γ - 1) / γ
  have hdS2 : ContDiffOn ℝ 2 (deriv S) (Ioi 0) := contDiffOn_deriv_of_succ (n := 2) hS
  have hfR_c2 : ContDiffOn ℝ 2 fRad (Ioi 0) := (contDiffOn_id.pow 2).mul hdS2
  have hfT_c2 : ContDiffOn ℝ 2 fTan (Ioi 0) :=
    hfR_c2.add ((contDiffOn_const.mul contDiffOn_id).mul (hS.of_le (by norm_num)))
  have hg_c3 : ContDiffOn ℝ 3 g (Ioi 0) :=
    ((contDiffOn_id.rpow_const_of_ne fun _ (hη : 0 < _) ↦ hη.ne').sub
      contDiffOn_const).div_const γ
  have hdfR1 : HasDerivAt fRad ((1 - ν) / (1 + ν)) 1 :=
    ((hasDerivAt_pow 2 (1 : ℝ)).fun_mul
      (diffAt_of_contDiffOn_Ioi (by norm_num) hdS2 zero_lt_one).hasDerivAt).congr_deriv
      (by simp [hS1, hS2])
  have hdfT1 : HasDerivAt fTan ((1 - ν) / (1 + ν)) 1 :=
    (hdfR1.fun_add (((hasDerivAt_id' (1 : ℝ)).const_mul (3 * (1 - γ))).fun_mul
      (diffAt_of_contDiffOn_Ioi (by norm_num) hS zero_lt_one).hasDerivAt)).congr_deriv
      (by simp [hS0, hS1])
  have hF : SatisfiesCondF ν fRad fTan g :=
    ⟨by simp [fRad, hS1], by simp [fTan, fRad, hS0, hS1], hdfR1.deriv, hdfT1.deriv,
      by simp [g], (hasDerivAt_cbsG hγ.ne' zero_lt_one).deriv.trans (by simp)⟩
  have hfwd := isElastic_and_scaleInv_congr_pos
    (scaleinvpro_forward hκ hν1 hν2 hfR_c2 hfT_c2 hg_c3 hF)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ hη ↦ (scaleInvCBSPTan_eq_scaleInvPTan hγ.ne' hη fTan).symm)
  exact ⟨hfwd.1, hfwd.2,
    isHyperelasticWith_scaleInvStoredEnergy hγ.ne' hS hS0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

end PolyPro

/-! ### 5. Three-Power Shear -/

section ThreePowerShear

/-- Three-power shear function `S(y)` from `\label{Sgeneral}` (`Polytropic_prestressed12.tex`,
line 1583). -/
def threePowerShear (ν β₁ β₂ β₃ y : ℝ) : ℝ :=
  ((1 - ν) / (1 + ν)) *
    (((β₂ - β₃) * y ^ β₁ - (β₁ - β₃) * y ^ β₂ + (β₁ - β₂) * y ^ β₃) /
      ((β₁ - β₂) * (β₁ - β₃) * (β₂ - β₃)))

/-- Defining equation for `threePowerShear`. -/
theorem threePowerShear_def (ν β₁ β₂ β₃ y : ℝ) :
    threePowerShear ν β₁ β₂ β₃ y =
      ((1 - ν) / (1 + ν)) *
        (((β₂ - β₃) * y ^ β₁ - (β₁ - β₃) * y ^ β₂ + (β₁ - β₂) * y ^ β₃) /
          ((β₁ - β₂) * (β₁ - β₃) * (β₂ - β₃))) := rfl

private lemma deriv_threePowerComb {α₁ α₂ α₃ β₁ β₂ β₃ y : ℝ} (hy : 0 < y) :
    deriv (fun s : ℝ ↦ α₁ * s ^ β₁ + α₂ * s ^ β₂ + α₃ * s ^ β₃) y =
      α₁ * β₁ * y ^ (β₁ - 1) + α₂ * β₂ * y ^ (β₂ - 1) + α₃ * β₃ * y ^ (β₃ - 1) := by
  have hyne := hy.ne'
  exact ((((Real.hasDerivAt_rpow_const (Or.inl hyne) (p := β₁)).const_mul α₁).fun_add
    ((Real.hasDerivAt_rpow_const (Or.inl hyne) (p := β₂)).const_mul α₂)).fun_add
    ((Real.hasDerivAt_rpow_const (Or.inl hyne) (p := β₃)).const_mul α₃)).congr_deriv (by ring)
    |>.deriv

private lemma secondDeriv_threePowerComb_one (α₁ α₂ α₃ β₁ β₂ β₃ : ℝ) :
    deriv (deriv (fun s : ℝ ↦ α₁ * s ^ β₁ + α₂ * s ^ β₂ + α₃ * s ^ β₃)) 1 =
      α₁ * β₁ * (β₁ - 1) + α₂ * β₂ * (β₂ - 1) + α₃ * β₃ * (β₃ - 1) := by
  have hev : deriv (fun s : ℝ ↦ α₁ * s ^ β₁ + α₂ * s ^ β₂ + α₃ * s ^ β₃) =ᶠ[𝓝 (1 : ℝ)]
      fun s ↦ (α₁ * β₁) * s ^ (β₁ - 1) + (α₂ * β₂) * s ^ (β₂ - 1) + (α₃ * β₃) * s ^ (β₃ - 1) :=
    eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun _ hs ↦ deriv_threePowerComb hs
  rw [hev.deriv_eq, deriv_threePowerComb zero_lt_one]; simp

/-- Regularity and boundary conditions `\label{condG}` for `threePowerShear` when `β₁, β₂, β₃`
are pairwise distinct. -/
theorem threePowerShear_condG (ν : ℝ) {β₁ β₂ β₃ : ℝ}
    (h12 : β₁ ≠ β₂) (h13 : β₁ ≠ β₃) (h23 : β₂ ≠ β₃) :
    ContDiffOn ℝ 3 (threePowerShear ν β₁ β₂ β₃) (Ioi 0) ∧
    threePowerShear ν β₁ β₂ β₃ 1 = 0 ∧
    deriv (threePowerShear ν β₁ β₂ β₃) 1 = 0 ∧
    deriv (deriv (threePowerShear ν β₁ β₂ β₃)) 1 = (1 - ν) / (1 + ν) := by
  have hd : (β₁ - β₂) * (β₁ - β₃) * (β₂ - β₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23)
  let c := (1 - ν) / (1 + ν); let D := (β₁ - β₂) * (β₁ - β₃) * (β₂ - β₃)
  have hfun : threePowerShear ν β₁ β₂ β₃ = fun y ↦ (c * (β₂ - β₃) / D) * y ^ β₁ +
      (-(c * (β₁ - β₃) / D)) * y ^ β₂ + (c * (β₁ - β₂) / D) * y ^ β₃ := by
    ext y; rw [threePowerShear_def]; dsimp only [c, D]; ring
  rw [hfun]
  have hp : ∀ p : ℝ, ContDiffOn ℝ 3 (fun y : ℝ ↦ y ^ p) (Ioi 0) :=
    fun _ ↦ contDiffOn_id.rpow_const_of_ne fun _ (h : 0 < _) ↦ h.ne'
  refine ⟨((contDiffOn_const.mul (hp β₁)).add (contDiffOn_const.mul (hp β₂))).add
      (contDiffOn_const.mul (hp β₃)), ?_, ?_, ?_⟩
  · simp only [Real.one_rpow, mul_one]; dsimp only [D]; field_simp; ring
  · rw [deriv_threePowerComb zero_lt_one]; simp only [Real.one_rpow, mul_one]
    dsimp only [D]; field_simp; ring
  · rw [secondDeriv_threePowerComb_one]; dsimp only [c, D]; field_simp; ring

/-- Uniqueness of `\label{Sgeneral}` (lines 1572–1585): if `S(y) = α₁ y^β₁ + α₂ y^β₂ + α₃ y^β₃`
with pairwise distinct `β₁, β₂, β₃` satisfies `\label{condG}`, then `S` equals
`threePowerShear ν β₁ β₂ β₃`. -/
theorem eq_threePowerShear_of_linearComb {ν α₁ α₂ α₃ β₁ β₂ β₃ : ℝ}
    (h12 : β₁ ≠ β₂) (h13 : β₁ ≠ β₃) (h23 : β₂ ≠ β₃)
    (h0 : (fun y : ℝ ↦ α₁ * y ^ β₁ + α₂ * y ^ β₂ + α₃ * y ^ β₃) 1 = 0)
    (h1 : deriv (fun y : ℝ ↦ α₁ * y ^ β₁ + α₂ * y ^ β₂ + α₃ * y ^ β₃) 1 = 0)
    (h2 : deriv (deriv (fun y : ℝ ↦ α₁ * y ^ β₁ + α₂ * y ^ β₂ + α₃ * y ^ β₃)) 1 =
      (1 - ν) / (1 + ν)) :
    ∀ y : ℝ, α₁ * y ^ β₁ + α₂ * y ^ β₂ + α₃ * y ^ β₃ = threePowerShear ν β₁ β₂ β₃ y := by
  simp only [Real.one_rpow, mul_one] at h0
  rw [deriv_threePowerComb zero_lt_one] at h1; simp only [Real.one_rpow, mul_one] at h1
  rw [secondDeriv_threePowerComb_one] at h2
  have hd12 : β₁ - β₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd13 : β₁ - β₃ ≠ 0 := sub_ne_zero.mpr h13
  have hd23 : β₂ - β₃ ≠ 0 := sub_ne_zero.mpr h23
  set c := (1 - ν) / (1 + ν)
  have hsq : α₁ * β₁ ^ 2 + α₂ * β₂ ^ 2 + α₃ * β₃ ^ 2 = c := by linarith
  have e1 : α₁ = c / ((β₁ - β₂) * (β₁ - β₃)) := eq_div_of_mul_eq (mul_ne_zero hd12 hd13) (by
    linear_combination hsq - (β₂ + β₃) * h1 + β₂ * β₃ * h0)
  have e2 : α₂ = -(c / ((β₁ - β₂) * (β₂ - β₃))) := by
    have hα₂ : α₂ * -((β₁ - β₂) * (β₂ - β₃)) = c := by
      linear_combination hsq - (β₁ + β₃) * h1 + β₁ * β₃ * h0
    field_simp at hα₂ ⊢; linarith
  have e3 : α₃ = c / ((β₁ - β₃) * (β₂ - β₃)) := eq_div_of_mul_eq (mul_ne_zero hd13 hd23) (by
    linear_combination hsq - (β₁ + β₂) * h1 + β₁ * β₂ * h0)
  intro y; rw [threePowerShear_def, e1, e2, e3]; field_simp; ring

/-- Fluid stored-energy reduction `\label{prop2}` (`Polytropic_prestressed12.tex`, line 1592):
for `ν = 1 / 2`, `γ > 0`, `γ ≠ 1`, and `(β₁, β₂, β₃) = (γ - 1, -1, 0)`,
`scaleInvStoredEnergy κ γ (threePowerShear (1 / 2) (γ - 1) (-1) 0)` agrees with
`polytropicFluidStoredEnergy κ γ` on `(0, ∞)²`. -/
theorem threePowerShear_fluid_storedEnergy (κ : ℝ) {γ δ η : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hδ : 0 < δ) (hη : 0 < η) :
    scaleInvStoredEnergy κ γ (threePowerShear (1 / 2) (γ - 1) (-1) 0) δ η =
      polytropicFluidStoredEnergy κ γ δ η := by
  have hγne := hγ.ne'; have hm : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  have hδne := hδ.ne'; have hηne := hη.ne'
  have h3S : 3 * threePowerShear (1 / 2) (γ - 1) (-1) 0 (δ / η) =
      (δ / η) ^ (γ - 1) / (γ * (γ - 1)) + (δ / η)⁻¹ / γ - (γ - 1)⁻¹ := by
    rw [threePowerShear_def, Real.rpow_neg_one, Real.rpow_zero]
    simp only [sub_neg_eq_add, sub_add_cancel, sub_zero]; field_simp; ring
  rw [scaleInvStoredEnergy_def, ite_eq_right hγ1, polytropicFluidStoredEnergy_def,
    ite_eq_right hγ1, h3S, Real.div_rpow hδ.le hη.le]
  have hηg : η ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  field_simp; ring

/-- Radial shear formula `\label{fradpolyGEN}` (`Polytropic_prestressed12.tex`, line 1596):
`y² S'(y)` for `S = threePowerShear ν β₁ β₂ β₃`. -/
theorem threePowerShear_fRad_eq (ν β₁ β₂ β₃ : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ 2 * deriv (threePowerShear ν β₁ β₂ β₃) y =
      ((1 - ν) / (1 + ν)) *
        ((β₁ * (β₂ - β₃) * y ^ (β₁ + 1) - β₂ * (β₁ - β₃) * y ^ (β₂ + 1) +
            β₃ * (β₁ - β₂) * y ^ (β₃ + 1)) /
          ((β₁ - β₂) * (β₁ - β₃) * (β₂ - β₃))) := by
  let c := (1 - ν) / (1 + ν); let D := (β₁ - β₂) * (β₁ - β₃) * (β₂ - β₃)
  have hfun : threePowerShear ν β₁ β₂ β₃ = fun s ↦ (c * (β₂ - β₃) / D) * s ^ β₁ +
      (-(c * (β₁ - β₃) / D)) * s ^ β₂ + (c * (β₁ - β₂) / D) * s ^ β₃ := by
    ext s; rw [threePowerShear_def]; dsimp only [c, D]; ring
  have hsq : ∀ p : ℝ, y ^ 2 * y ^ (p - 1) = y ^ (p + 1) := fun p ↦ by
    rw [show (y ^ 2 : ℝ) = y ^ (2 : ℝ) by norm_cast, pos_rpow_add_eq (c := p + 1) hy (by ring)]
  rw [hfun, deriv_threePowerComb hy]
  linear_combination (c * (β₂ - β₃) / D * β₁) * hsq β₁ -
    (c * (β₁ - β₃) / D * β₂) * hsq β₂ + (c * (β₁ - β₂) / D * β₃) * hsq β₃

/-- Specialization of `threePowerShear` at `(β - 1, -1, 0)` equals `polyShear ν β` for
`β ≠ 0, β ≠ 1` (`\label{functionG}`, line 1615). -/
theorem threePowerShear_eq_polyShear (ν : ℝ) {β y : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    threePowerShear ν (β - 1) (-1) 0 y = polyShear ν β y := by
  have hm : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  rw [threePowerShear_def, polyShear_def, ite_eq_right hβ1, Real.rpow_neg_one, Real.rpow_zero]
  simp only [sub_neg_eq_add, sub_add_cancel, sub_zero]; congr 1; field_simp; ring

/-- Continuity limit `polyShear ν β y → polyShear ν 1 y` as `β → 1` for `y > 0`
(`Polytropic_prestressed12.tex`, line 1618). -/
theorem tendsto_polyShear_one (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun β ↦ polyShear ν β y) (𝓝 1) (𝓝 (polyShear ν 1 y)) := by
  have hlog_der : HasDerivAt (fun t : ℝ ↦ y ^ (t - 1)) (Real.log y) 1 :=
    ((((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul (Real.log y)).exp.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ Real.rpow_def_of_pos hy _)).congr_deriv (by simp)
  have hslope : Tendsto (fun β : ℝ ↦ (y ^ (β - 1) - 1) / (β - 1)) (𝓝[≠] 1) (𝓝 (Real.log y)) :=
    (hasDerivAt_iff_tendsto_slope.mp hlog_der).congr fun _ ↦ by simp [slope_def_field]
  have hinv : Tendsto (fun β : ℝ ↦ β⁻¹) (𝓝[≠] 1) (𝓝 1) := by
    simpa using (continuousAt_inv₀ one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := {1}ᶜ))
  have hcomb : Tendsto (fun β : ℝ ↦ ((1 - ν) / (1 + ν)) *
      (β⁻¹ * ((y ^ (β - 1) - 1) / (β - 1) - 1) + y⁻¹ * β⁻¹)) (𝓝[≠] 1)
      (𝓝 (polyShear ν 1 y)) := by
    have ht := ((hinv.mul (hslope.sub_const 1)).add (hinv.const_mul y⁻¹)).const_mul
      ((1 - ν) / (1 + ν))
    exact (by rw [polyShear_def, ite_eq_left rfl]; ring :
      ((1 - ν) / (1 + ν)) * (1 * (Real.log y - 1) + y⁻¹ * 1) = polyShear ν 1 y) ▸ ht
  have hwithin : Tendsto (fun β ↦ polyShear ν β y) (𝓝[≠] 1) (𝓝 (polyShear ν 1 y)) :=
    hcomb.congr' (by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
        β (hβpos : 0 < β) (hβ1 : β ≠ 1)
      have hβ0 : β ≠ 0 := hβpos.ne'; have hm : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
      rw [polyShear_def, ite_eq_right hβ1]; field_simp; ring)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hBall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hwithin ε hε
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ] with β hβ
  rcases eq_or_ne β 1 with rfl | hne
  · simpa using hε
  · exact hBall hne hβ

end ThreePowerShear

/-! ### 6. Polytropic Properties (`\label{abpol}`, Remark, Proposition `\label{BEpro}`) -/

section PolytropicProperties

/-- Dynamical coefficient `\widehat{a}` for the polytropic model (`\label{abpol}`, line 1709). -/
theorem aHat_poly_eq {κ ν γ β δ η : ℝ} (hβ : β ≠ 0) (hδ : 0 < δ) (hη : 0 < η) :
    aHat (polyPRad κ ν γ β) δ η =
      3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1) * η ^ (γ - 1) := by
  rw [aHat_def, partialDelta_polyPRad hβ hδ hη]

/-- Dynamical coefficient `\widehat{b}` for the polytropic model (`\label{abpol}`, line 1710). -/
theorem bHat_poly_eq {κ ν γ β δ η : ℝ} (h : polyAdmissible ν γ β)
    (hδ : 0 < δ) (hη : 0 < η) (hne : δ ≠ η) :
    bHat (polyPRad κ ν γ β) (polyPTan κ ν γ β) δ η =
      9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * (1 - δ / η)⁻¹ * polyB β (δ / η) * η ^ (γ - 1) := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have hγ := h.2.2.1.ne'; have hβ := h.2.2.2.1; have hy := div_pos hδ hη
  have hy1 : δ / η ≠ 1 := fun heq ↦ hne ((div_eq_one_iff_eq hη.ne').1 heq)
  have h1sub : 1 - δ / η ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hfR_der : HasDerivAt (polyFRadShear ν β) (((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1))
      (δ / η) :=
    (((((Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := β)).sub_const 1).div_const β).const_mul
      ((1 - ν) / (1 + ν))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      polyFRadShear_def _ _ _)).congr_deriv (by field_simp)
  have hpe : partialEta (polyPRad κ ν γ β) δ η =
      κ * (3 * (-(δ / η) * (((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1)) +
        γ * polyFRadShear ν β (δ / η)) * η ^ (γ - 1) + η ^ (γ - 1)) := by
    rw [partialEta_congr_pos (fun s _ t _ ↦ polyPRad_eq_shear h s t) hδ hη]
    have hd := hasDerivAt_scaleInvPRad_eta (κ := κ) (γ := γ) hfR_der.differentiableAt
      (hasDerivAt_cbsG hγ hη).differentiableAt hη
    change partialEta (scaleInvPRad κ γ (polyFRadShear ν β) (fun t ↦ (t ^ γ - 1) / γ)) δ η = _
    rw [partialEta_eq_of_hasDerivAt hd, hfR_der.deriv, (hasDerivAt_cbsG hγ hη).deriv]
  rw [bHat_of_ne hne, mul_div_assoc, polyPTan_sub_polyPRad_div hη (Ne.symm hne), hpe,
    polyFRadShear_def, polyQ_def, ite_eq_right hy1, polyB_def]
  have hy_pow : (δ / η) * (δ / η) ^ (β - 1) = (δ / η) ^ β := pos_mul_rpow_eq hy (by ring)
  by_cases hβ1 : β = 1
  · subst hβ1; rw [ite_eq_left rfl, ite_eq_left rfl, sub_self, Real.rpow_one, Real.rpow_zero]
    field_simp; ring
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
    have hy_pow2 : (δ / η) ^ (1 + β) = (δ / η) * (δ / η) ^ β := (pos_mul_rpow_eq hy rfl).symm
    rw [ite_eq_right hβ1, ite_eq_right hβ1, hy_pow2]
    have hmul : -((δ / η) * (((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1))) =
        -((1 - ν) / (1 + ν)) * (δ / η) ^ β := by rw [← hy_pow]; ring
    rw [neg_mul, hmul]; field_simp; ring

/-- The polytropic elastic constitutive function is scale invariant of exponent `γ`
(`Polytropic_prestressed12.tex`, line 1707). -/
theorem isScaleInvariantConstitutive_poly {κ ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    IsScaleInvariantConstitutive γ (polyPRad κ ν γ β) (polyPTan κ ν γ β) := fun ε hε δ hδ η hη ↦ by
  have hdiv : ε * δ / (ε * η) = δ / η := mul_div_mul_left δ η hε.ne'
  have hpow : ε ^ (1 - γ) * (ε * η) ^ (γ - 1) = η ^ (γ - 1) := by
    rw [Real.mul_rpow hε.le hη.le, ← mul_assoc,
      pos_rpow_add_eq hε (show 1 - γ + (γ - 1) = 0 by ring), Real.rpow_zero, one_mul]
  refine ⟨by rw [aHat_poly_eq h.2.2.2.1 (mul_pos hε hδ) (mul_pos hε hη),
                 aHat_poly_eq h.2.2.2.1 hδ hη, hdiv]
             linear_combination (3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1)) * hpow, ?_⟩
  by_cases hEq : δ = η
  · subst hEq; rw [bHat_diag, bHat_diag, mul_zero]
  · have hEq' : ε * δ ≠ ε * η := fun h0 ↦ hEq (mul_left_cancel₀ hε.ne' h0)
    rw [bHat_poly_eq h (mul_pos hε hδ) (mul_pos hε hη) hEq', bHat_poly_eq h hδ hη hEq, hdiv]
    linear_combination (9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * (1 - δ / η)⁻¹ *
      polyB β (δ / η)) * hpow

/-- The polytropic elastic constitutive function is globally strictly hyperbolic for `κ > 0`
and `polyAdmissible ν γ β` (`Polytropic_prestressed12.tex`, line 1714). -/
theorem isGloballyStrictlyHyperbolic_poly {κ ν γ β : ℝ} (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    IsGloballyStrictlyHyperbolic (polyPRad κ ν γ β) :=
  fun _ hδ _ hη ↦ partialDelta_polyPRad_pos hκ h hδ hη

/-- The polytropic elastic constitutive function satisfies the CBS condition with
`y_b = polyBoundaryShear ν γ β` (`\label{ystarpoly}`, lines 1634–1644). -/
theorem satisfiesCBSWith_poly (κ : ℝ) {ν γ β : ℝ} (h : polyAdmissible ν γ β) :
    SatisfiesCBSWith (polyPRad κ ν γ β) (polyBoundaryShear ν γ β) := by
  rcases eq_or_lt_of_le (polyBoundaryShear_mem_Ico h).1 with hyb0 | hybpos
  · right
    refine ⟨hyb0.symm, -(κ / γ), fun η hη ↦ ?_⟩
    have hβpos : 0 < β := by
      rw [(polyBoundaryShear_eq_zero_iff h).1 hyb0.symm]
      exact mul_pos (mul_pos (by positivity) (div_pos (by linarith [h.2.1]) (by linarith [h.1])))
        h.2.2.1
    have hdiv : Tendsto (fun δ : ℝ ↦ (δ / η) ^ β) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun δ : ℝ ↦ δ / η) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).div_const η
      simpa [Function.comp_def, Real.zero_rpow hβpos.ne'] using
        ((Real.continuous_rpow_const hβpos.le).tendsto 0).comp h0
    have hlim := (((hdiv.sub_const (polyBoundaryShear ν γ β ^ β)).const_mul
      (3 * (1 - ν) / (β * (1 + ν)))).mul_const (η ^ γ) |>.sub_const (1 / γ)).const_mul κ
    have heq : κ * (3 * (1 - ν) / (β * (1 + ν)) * (0 - polyBoundaryShear ν γ β ^ β) * η ^ γ -
        1 / γ) = -(κ / γ) := by rw [← hyb0, Real.zero_rpow hβpos.ne']; ring
    exact heq ▸ hlim
  · left; exact ⟨hybpos, -(κ / γ), fun η hη ↦ by
      rw [polyPRad_def, mul_div_cancel_right₀ _ hη.ne']; ring⟩

/-- Every admissible polytropic elastic constitutive function (`κ > 0`, `polyAdmissible ν γ β`) is
a generalized polytropic constitutive function (Definition `\ref{polytropicdef}`). -/
theorem isGeneralizedPolytropicConstitutive_poly {κ ν γ β : ℝ}
    (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    IsGeneralizedPolytropicConstitutive κ ν γ (polyPRad κ ν γ β) (polyPTan κ ν γ β) :=
  ⟨isElasticConstitutive_poly hκ h, ⟨polyStoredEnergy κ ν γ β, isHyperelasticWith_poly h⟩,
   isGloballyStrictlyHyperbolic_poly hκ h, isScaleInvariantConstitutive_poly h,
   (satisfiesCBSWith_poly κ h).satisfiesCBS⟩

/-- Fluid limit of `polyPRad` (Remark, line 1735): at `ν = 1 / 2` and `β = γ > 0`, `polyPRad`
equals `polytropicFluidPRad κ γ` on `(0, ∞)²`. -/
theorem polyPRad_fluidLimit (κ : ℝ) {γ δ η : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) :
    polyPRad κ (1 / 2) γ γ δ η = polytropicFluidPRad κ γ δ η := by
  have hyb0 : polyBoundaryShear (1 / 2) γ γ = 0 :=
    (polyBoundaryShear_eq_zero_iff ⟨by norm_num, le_rfl, hγ, hγ.ne', by linarith⟩).2 (by ring)
  rw [polyPRad_def, hyb0, Real.zero_rpow hγ.ne', sub_zero, Real.div_rpow hδ.le hη.le,
    polytropicFluidPRad_def, polytropicFluidPressure_def]
  have hηg : η ^ γ ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  have hγne := hγ.ne'; field_simp; ring

/-- Fluid limit of `polyPTan` (Remark, line 1735): at `ν = 1 / 2` and `β = γ > 0`, `polyPTan`
equals `polytropicFluidPTan κ γ` on `(0, ∞)²`. -/
theorem polyPTan_fluidLimit (κ : ℝ) {γ δ η : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) :
    polyPTan κ (1 / 2) γ γ δ η = polytropicFluidPTan κ γ δ η := by
  rw [polyPTan_def, polyPRad_fluidLimit κ hγ hδ hη, polyQ_diag (by norm_num) hγ.ne',
    polytropicFluidPRad_def, polytropicFluidPTan_def]; ring

/-- Dynamical equivalence on the diagonal `β = γ` (Remark, line 1735): for `-1 < ν ≤ 1 / 2` and
`γ > 0`, `(polyPRad κ ν γ γ, polyPTan κ ν γ γ)` is dynamically equivalent to the polytropic fluid
model with exponent `γ` and longitudinal modulus `κ̃ = 3 * κ * ((1 - ν) / (1 + ν))`. -/
theorem areDynamicallyEquivalent_poly_diag (κ : ℝ) {ν γ : ℝ}
    (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) (hγ : 0 < γ) :
    AreDynamicallyEquivalent (polyPRad κ ν γ γ) (polyPTan κ ν γ γ)
      (polytropicFluidPRad (3 * κ * ((1 - ν) / (1 + ν))) γ)
      (polytropicFluidPTan (3 * κ * ((1 - ν) / (1 + ν))) γ) := by
  have h1ν : 0 < 1 + ν := by linarith
  have hadm : polyAdmissible ν γ γ := ⟨hν1, hν2, hγ, hγ.ne', by
    have hge : 1 ≤ 3 * ((1 - ν) / (1 + ν)) := by rw [← mul_div_assoc, le_div_iff₀ h1ν]; linarith
    nlinarith⟩
  intro δ hδ η hη
  refine ⟨by rw [aHat_poly_eq hγ.ne' hδ hη, aHat_def,
      partialDelta_eq_of_hasDerivAt (hasDerivAt_polytropicFluidPressure hγ.ne' hδ),
      Real.div_rpow hδ.le hη.le]
             have hηg : η ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'; field_simp, ?_⟩
  by_cases hEq : δ = η
  · subst hEq; rw [bHat_diag, bHat_diag]
  · have hpe0 : partialEta (polytropicFluidPRad (3 * κ * ((1 - ν) / (1 + ν))) γ) δ η = 0 := by
      rw [partialEta_def]; exact deriv_const η _
    rw [bHat_poly_eq hadm hδ hη hEq, sub_self, mul_zero, zero_mul, zero_mul, zero_mul,
      bHat_of_ne hEq, polytropicFluidPRad_def, polytropicFluidPTan_def, hpe0]; ring

/-- Sharpness of the rescaled bulk modulus in `areDynamicallyEquivalent_poly_diag`: for `κ > 0`,
`-1 < ν < 1 / 2`, and `γ > 0`, `(polyPRad κ ν γ γ, polyPTan κ ν γ γ)` is not dynamically
equivalent to `(polytropicFluidPRad κ γ, polytropicFluidPTan κ γ)` with the unrescaled `κ`. -/
theorem not_areDynamicallyEquivalent_poly_diag_same_kappa {κ ν γ : ℝ}
    (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (hγ : 0 < γ) :
    ¬ AreDynamicallyEquivalent (polyPRad κ ν γ γ) (polyPTan κ ν γ γ)
      (polytropicFluidPRad κ γ) (polytropicFluidPTan κ γ) := by
  intro heq
  have ha := (heq 1 zero_lt_one 1 zero_lt_one).1
  rw [aHat_poly_eq hγ.ne' zero_lt_one zero_lt_one, aHat_def,
    partialDelta_eq_of_hasDerivAt (hasDerivAt_polytropicFluidPressure hγ.ne' zero_lt_one)] at ha
  simp only [div_one, Real.one_rpow, mul_one] at ha
  have hfrac : 1 < 3 * ((1 - ν) / (1 + ν)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]; linarith
  nlinarith

/-- Piecewise evaluation of the strong Baker–Ericksen threshold `\label{condgamma}`
(`Polytropic_prestressed12.tex`, line 1756). -/
theorem strongBE_threshold_eq {ν γ : ℝ} (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) :
    min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) =
      if 1 ≤ γ then γ else 3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν) := by
  have h1ν : 0 < 1 + ν := by linarith
  have hdiff : 3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν) - γ =
      2 * (1 - 2 * ν) / (1 + ν) * (γ - 1) := by have := h1ν.ne'; field_simp; ring
  have hc : 0 ≤ 2 * (1 - 2 * ν) / (1 + ν) := div_nonneg (by linarith) h1ν.le
  split_ifs with hγ
  · exact min_eq_left (by nlinarith [sub_nonneg.mpr hγ])
  · push Not at hγ; exact min_eq_right (by nlinarith [sub_neg.mpr hγ])

/-- Proposition `\label{BEpro}` (weak Baker–Ericksen): every admissible polytropic elastic
constitutive function satisfies the weak Baker–Ericksen inequality. -/
theorem satisfiesWeakBakerEricksen_poly {κ ν γ β : ℝ} (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    SatisfiesWeakBakerEricksen (polyPRad κ ν γ β) (polyPTan κ ν γ β) := by
  rw [satisfiesWeakBakerEricksen_iff_le (isElasticConstitutive_poly hκ h)]
  intro δ hδ η hη
  have hηpos : 0 < η := lt_of_lt_of_le hδ hη
  have hy1 : δ / η ≤ 1 := (div_le_one hηpos).mpr hη
  have hsub : 0 ≤ polyPTan κ ν γ β δ η - polyPRad κ ν γ β δ η := by
    rw [polyPTan_sub_polyPRad]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hy1))
      (polyQ_nonneg_of_le_one h (div_pos hδ hηpos) hy1)) (Real.rpow_nonneg hηpos.le _)
  linarith

/-- Proposition `\label{BEpro}` (weak non-negative stored energy): every admissible polytropic
elastic constitutive function satisfies the weak non-negative stored energy condition. -/
theorem satisfiesWeakNonnegStoredEnergy_poly {κ ν γ β : ℝ}
    (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    SatisfiesWeakNonnegStoredEnergy (polyStoredEnergy κ ν γ β) :=
  fun _ hδ _ hη ↦ polyStoredEnergy_nonneg_of_le hκ h hδ hη

/-- Proposition `\label{BEpro}` (strong Baker–Ericksen): an admissible
polytropic elastic constitutive function satisfies the strong Baker–Ericksen inequality iff
`min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) ≤ β`. -/
theorem satisfiesStrongBakerEricksen_poly_iff {κ ν γ β : ℝ}
    (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    SatisfiesStrongBakerEricksen (polyPRad κ ν γ β) (polyPTan κ ν γ β) ↔
      min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) ≤ β := by
  rw [satisfiesStrongBakerEricksen_iff_mul_nonneg (isElasticConstitutive_poly hκ h),
    ← polyQ_nonneg_iff h]
  refine ⟨fun hmul y hy ↦ ?_, fun hQ δ hδ η hη ↦ ?_⟩
  · rcases eq_or_ne y 1 with rfl | hy1
    · rw [polyQ_one]; exact div_nonneg (by linarith [h.2.1]) (by linarith [h.1])
    · have h1 := hmul y hy 1 zero_lt_one
      rw [polyPTan_sub_polyPRad, div_one, Real.one_rpow, mul_one] at h1
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (3 * κ * (1 - y) ^ 2) * polyQ ν γ β y)
        (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hy1))))
  · rw [polyPTan_sub_polyPRad, show η - δ = η * (1 - δ / η) by have := hη.ne'; field_simp]
    rw [show η * (1 - δ / η) * (3 * κ * (1 - δ / η) * polyQ ν γ β (δ / η) * η ^ γ) =
        3 * κ * (1 - δ / η) ^ 2 * polyQ ν γ β (δ / η) * (η * η ^ γ) by ring]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (hQ (δ / η) (div_pos hδ hη))) (mul_nonneg hη.le (Real.rpow_nonneg hη.le _))

/-- Proposition `\label{BEpro}` (strong non-negative stored energy): an
admissible polytropic elastic constitutive function satisfies the strong non-negative stored energy
condition iff `min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) ≤ β`. -/
theorem satisfiesStrongNonnegStoredEnergy_poly_iff {κ ν γ β : ℝ}
    (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    SatisfiesStrongNonnegStoredEnergy (polyStoredEnergy κ ν γ β) ↔
      min γ (3 * ((1 - ν) / (1 + ν)) * γ - 2 * (1 - 2 * ν) / (1 + ν)) ≤ β :=
  polyStoredEnergy_nonneg_iff hκ h

end PolytropicProperties

end Papers.arxiv_2104_11126
