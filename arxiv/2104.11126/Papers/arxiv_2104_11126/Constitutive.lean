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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2104_11126.Defs
public import Papers.arxiv_2104_11126.DynamicalEquiv
public import Papers.arxiv_2104_11126.PolytropicBase

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Hyperelasticity Characterization, Lagrangian Equivalence, Constitutive Inequalities, and CBS

Formalization of `\label{equivhyper}` (§2), `\label{servonodopo}` (§2.3), §2.4,
and §2.5 of Simone Calogero, *On self-gravitating polytropic elastic balls*
(`arXiv:2104.11126`).

## Formalization Notes
* Line 996: eigenvalues of `A(v)` (line 982) are printed
  `u ± √(\widehat{a})` instead of `u ± √(\widehat{a} / K)`.
* Line 1183: `(y_b ∂_δ \prad + ∂_η \prad)(y_b η, η) = 0` is printed with `\ptan`
  in the second term (`cbs_printed_pTan_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff unitInterval

namespace Papers.arxiv_2104_11126

private lemma isOpen_posProd : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi

private lemma uIcc_one_subset_Ioi {x : ℝ} (hx : 0 < x) : uIcc (1 : ℝ) x ⊆ Ioi 0 := fun _ hs ↦ by
  rw [mem_uIcc] at hs; change 0 < _; rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma one_add_mul_sub_one_pos {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + t * (x - 1) := by rcases eq_or_lt_of_le ht.1 with rfl | h <;> nlinarith [ht.2]

private lemma diffAt_uncurry_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0)) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) : DifferentiableAt ℝ (Function.uncurry f) (δ, η) :=
  (hf.differentiableOn (by positivity) (δ, η) ⟨hδ, hη⟩).differentiableAt
    (isOpen_posProd.mem_nhds ⟨hδ, hη⟩)

private lemma diffAt_fst_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0)) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) : DifferentiableAt ℝ (fun s ↦ f s η) δ :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry (diffAt_uncurry_pos hn hf hδ hη)).differentiableAt

private lemma diffAt_snd_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0)) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) : DifferentiableAt ℝ (f δ) η :=
  (TauCeti.hasDerivAt_timeSlice_uncurry (diffAt_uncurry_pos hn hf hδ hη)).differentiableAt

private lemma fderiv_uncurry_apply {f : ℝ → ℝ → ℝ} {δ η a b : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (δ, η)) :
    fderiv ℝ (Function.uncurry f) (δ, η) (a, b) =
      a * partialDelta f δ η + b * partialEta f δ η := by
  rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← partialDelta_eq_fderiv hf,
    ← partialEta_eq_fderiv hf]

private lemma hasDerivAt_uncurry_comp {f : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {t a b : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (g₁ t, g₂ t))
    (h₁ : HasDerivAt g₁ a t) (h₂ : HasDerivAt g₂ b t) :
    HasDerivAt (fun s ↦ f (g₁ s) (g₂ s))
      (a * partialDelta f (g₁ t) (g₂ t) + b * partialEta f (g₁ t) (g₂ t)) t := by
  have hcur : HasDerivAt (fun s ↦ (g₁ s, g₂ s)) (a, b) t := h₁.prodMk h₂
  simpa only [Function.comp_def, Function.uncurry, fderiv_uncurry_apply hf] using
    hf.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (g₁ s, g₂ s)) t hcur

private lemma hasDerivAt_integral_one_right {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {x : ℝ} (hx : 0 < x) : HasDerivAt (fun r ↦ ∫ t in (1 : ℝ)..r, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right ((hg.mono (uIcc_one_subset_Ioi hx)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hg.continuousAt (isOpen_Ioi.mem_nhds hx))

/-! ### 1. Exact-Form Characterization of Hyperelasticity -/

/-- First 1-form component `h₁(δ, η) = δ⁻² \widehat{p}_\mathrm{rad}(δ, η)` (line 468). -/
def hyperFormH1 (pRad : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ := δ⁻¹ ^ 2 * pRad δ η

/-- Defining equation for `hyperFormH1`. -/
theorem hyperFormH1_def (pRad : ℝ → ℝ → ℝ) (δ η : ℝ) :
    hyperFormH1 pRad δ η = δ⁻¹ ^ 2 * pRad δ η := rfl

/-- Second 1-form component `h₂(δ, η) = (2/3) (δ η)⁻¹ (pTan δ η - pRad δ η)` (line 468). -/
def hyperFormH2 (pRad pTan : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  (2 / 3) * (δ * η)⁻¹ * (pTan δ η - pRad δ η)

/-- Defining equation for `hyperFormH2`. -/
theorem hyperFormH2_def (pRad pTan : ℝ → ℝ → ℝ) (δ η : ℝ) :
    hyperFormH2 pRad pTan δ η = (2 / 3) * (δ * η)⁻¹ * (pTan δ η - pRad δ η) := rfl

private lemma intervalIntegral_one_eq_mul_unitInterval (f : ℝ → ℝ) (x : ℝ) :
    ∫ s in (1 : ℝ)..x, f s = (x - 1) * ∫ u : unitInterval, f (1 + (u : ℝ) * (x - 1)) := by
  rcases eq_or_ne x 1 with rfl | hx
  · simp
  · have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
    rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (fun u ↦ f (1 + u * (x - 1)))]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f hne 1
    simp only [mul_zero, zero_add, mul_one, add_comm (x - 1) 1, add_sub_cancel,
      smul_eq_mul] at hcomp
    rw [show (fun u : ℝ ↦ f (1 + u * (x - 1))) = fun u ↦ f ((x - 1) * u + 1) by ext u; ring_nf,
      hcomp, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Remark `\label{equivhyper}` (lines 465–474): a `C²` pair `(pRad, pTan)` on `(0, ∞)²` is
hyperelastic iff `∂_η h₁ = ∂_δ h₂` on `(0, ∞)²`. -/
theorem isHyperelastic_iff_crossPartial {pRad pTan : ℝ → ℝ → ℝ}
    (hpRad : ContDiffOn ℝ 2 (Function.uncurry pRad) (Ioi 0 ×ˢ Ioi 0))
    (hpTan : ContDiffOn ℝ 2 (Function.uncurry pTan) (Ioi 0 ×ˢ Ioi 0)) :
    IsHyperelastic pRad pTan ↔
      ∀ δ > 0, ∀ η > 0,
        partialEta (hyperFormH1 pRad) δ η = partialDelta (hyperFormH2 pRad pTan) δ η := by
  set h₁ := hyperFormH1 pRad; set h₂ := hyperFormH2 pRad pTan
  constructor
  · rintro ⟨wHat, hw_c3, _, hrel⟩ δ hδ η hη
    rw [partialEta_congr_pos (g := partialDelta wHat) (fun s hs t ht ↦ by
          have := hs.ne'; dsimp only [h₁, hyperFormH1]; rw [(hrel s hs t ht).1]; field_simp) hδ hη,
        partialDelta_congr_pos (g := partialEta wHat) (fun s hs t ht ↦ by
          have := hs.ne'; have := ht.ne'
          dsimp only [h₂, hyperFormH2]; rw [(hrel s hs t ht).2]; field_simp; ring) hδ hη]
    exact partialEta_partialDelta_eq_partialDelta_partialEta
      (hw_c3.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) hδ hη
  · intro hcross
    let posProd : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
    have hfst : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.1) posProd := contDiffOn_fst
    have hh₁_c2 : ContDiffOn ℝ 2 (Function.uncurry h₁) posProd :=
      ((hfst.inv fun _ hp ↦ hp.1.ne').pow 2).mul hpRad
    have hh₂_c2 : ContDiffOn ℝ 2 (Function.uncurry h₂) posProd :=
      (contDiffOn_const.mul ((hfst.mul contDiffOn_snd).inv
        fun _ hp ↦ mul_ne_zero hp.1.ne' hp.2.ne')).mul (hpTan.sub hpRad)
    let wHat : ℝ → ℝ → ℝ := fun δ η ↦ (∫ s in (1 : ℝ)..δ, h₁ s η) + (∫ t in (1 : ℝ)..η, h₂ 1 t)
    have hslice2 : ContinuousOn (h₂ 1) (Ioi 0) := hh₂_c2.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨zero_lt_one, ht⟩
    have hpartDelta : ∀ δ > 0, ∀ η > 0, HasDerivAt (fun s ↦ wHat s η) (h₁ δ η) δ :=
      fun δ hδ η hη ↦ (hasDerivAt_integral_one_right (hh₁_c2.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, hη⟩) hδ).add_const _
    have hpartEta : ∀ δ > 0, ∀ η > 0, HasDerivAt (wHat δ) (h₂ δ η) η := fun δ hδ η hη ↦ by
      let G : ℝ × ℝ → ℝ := Function.uncurry fun r x ↦ h₁ x r
      have hG_c1 : ContDiffOn ℝ 1 G posProd := (hh₁_c2.of_le (by norm_num)).comp
        (contDiffOn_snd.prodMk contDiffOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
      have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_posProd hG_c1
        (fun ⟨_, s⟩ ⟨hr, hs⟩ ↦ ⟨(mem_singleton_iff.mp hr) ▸ hη, uIcc_one_subset_Ioi hδ hs⟩)).2
      have hcont : ContinuousOn (fun s ↦ partialDelta h₂ s η) (Ioi 0) :=
        (contDiffOn_partialDelta (n := 1) hh₂_c2).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, hη⟩
      have hint_eq : ∫ s in (1 : ℝ)..δ, fderiv ℝ G (η, s) (1, 0) = h₂ δ η - h₂ 1 η := by
        rw [intervalIntegral.integral_congr (g := fun s ↦ partialDelta h₂ s η) fun s hs ↦ by
          dsimp only; have hs_pos := uIcc_one_subset_Ioi hδ hs
          have hGdiff := (hG_c1.differentiableOn one_ne_zero (η, s)
            ⟨hη, hs_pos⟩).differentiableAt (isOpen_posProd.mem_nhds ⟨hη, hs_pos⟩)
          rw [← hcross s hs_pos η hη, partialEta_def,
            ← (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun r x ↦ h₁ x r) hGdiff).deriv]]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ h₂ s η)
          (fun s hs ↦ by rw [partialDelta_def]; exact
            (diffAt_fst_pos (by norm_num) hh₂_c2 (uIcc_one_subset_Ioi hδ hs) hη).hasDerivAt)
          (hcont.mono (uIcc_one_subset_Ioi hδ)).intervalIntegrable
      exact ((hparam.congr_deriv hint_eq).add
        (hasDerivAt_integral_one_right hslice2 hη)).congr_deriv (by ring)
    have hw_c1 : ContDiffOn ℝ 1 (Function.uncurry wHat) posProd := by
      let W : Set ((ℝ × ℝ) × ℝ) := { q | 0 < 1 + q.2 * (q.1.1 - 1) ∧ 0 < q.1.2 }
      have hW_open : IsOpen W :=
        (isOpen_Ioi.preimage (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
          1 + q.2 * (q.1.1 - 1))).inter
          (isOpen_Ioi.preimage (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ q.1.2))
      have hF_c1 : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ h₁ (1 + q.2 * (q.1.1 - 1)) q.1.2) W :=
        (hh₁_c2.of_le (by norm_num)).comp (by fun_prop : ContDiff ℝ 1 fun q : (ℝ × ℝ) × ℝ ↦
          (1 + q.2 * (q.1.1 - 1), q.1.2)).contDiffOn fun _ hq ↦ ⟨hq.1, hq.2⟩
      have hJ_c1 : ContDiffOn ℝ 1
          (fun p : ℝ × ℝ ↦ ∫ u : unitInterval, h₁ (1 + (u : ℝ) * (p.1 - 1)) p.2) posProd :=
        (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure unitInterval))
          (integrable_const (1 : ℝ)) continuous_subtype_val hW_open hF_c1
          (fun (p : ℝ × ℝ) (hp : p ∈ posProd) (u : I) ↦
            ⟨one_add_mul_sub_one_pos hp.1 u.2, hp.2⟩)).congr fun _ _ ↦ by simp
      have hterm1_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ∫ s in (1 : ℝ)..p.1, h₁ s p.2) posProd :=
        (((hfst.of_le (by norm_num)).sub (contDiffOn_const (c := (1 : ℝ)))).mul hJ_c1).congr
          fun p _ ↦ intervalIntegral_one_eq_mul_unitInterval (fun s ↦ h₁ s p.2) p.1
      have hterm2_1d : ContDiffOn ℝ 1 (fun η ↦ ∫ t in (1 : ℝ)..η, h₂ 1 t) (Ioi 0) := by
        rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        exact ⟨fun η hη ↦
            (hasDerivAt_integral_one_right hslice2 hη).differentiableAt.differentiableWithinAt,
          fun h ↦ absurd h (by simp), (contDiffOn_zero.mpr hslice2).congr
            fun η hη ↦ (hasDerivAt_integral_one_right hslice2 hη).deriv⟩
      exact (hterm1_c1.add (hterm2_1d.comp contDiffOn_snd fun _ hp ↦ hp.2)).congr fun _ _ ↦ rfl
    have hw_c3 : ContDiffOn ℝ 3 (Function.uncurry wHat) posProd := by
      rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen isOpen_posProd]
      refine ⟨hw_c1.differentiableOn one_ne_zero, fun h ↦ absurd h (by simp),
        ((hh₁_c2.smul contDiffOn_const).add (hh₂_c2.smul contDiffOn_const) : ContDiffOn ℝ 2
          (fun p : ℝ × ℝ ↦ h₁ p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
            h₂ p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) posProd).congr
          fun p hp ↦ ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_⟩
      rw [fderiv_uncurry_apply (diffAt_uncurry_pos le_rfl hw_c1 hp.1 hp.2),
        partialDelta_eq_of_hasDerivAt (hpartDelta p.1 hp.1 p.2 hp.2),
        partialEta_eq_of_hasDerivAt (hpartEta p.1 hp.1 p.2 hp.2)]; simp [Function.uncurry]; ring
    refine ⟨wHat, hw_c3, by simp [wHat], fun δ hδ η hη ↦ ?_⟩
    have := hδ.ne'; have := hη.ne'
    exact ⟨by rw [partialDelta_eq_of_hasDerivAt (hpartDelta δ hδ η hη),
        show h₁ δ η = δ⁻¹ ^ 2 * pRad δ η from rfl]; field_simp,
      by rw [partialEta_eq_of_hasDerivAt (hpartEta δ hδ η hη),
        show h₂ δ η = (2 / 3) * (δ * η)⁻¹ * (pTan δ η - pRad δ η) from rfl]; field_simp; ring⟩

/-- Corollary of `\label{equivhyper}` for an elastic constitutive function `(pRad, pTan)`. -/
theorem IsElasticConstitutive.isHyperelastic_iff_crossPartial {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) :
    IsHyperelastic pRad pTan ↔
      ∀ δ > 0, ∀ η > 0,
        partialEta (hyperFormH1 pRad) δ η = partialDelta (hyperFormH2 pRad pTan) δ η :=
  Papers.arxiv_2104_11126.isHyperelastic_iff_crossPartial h.contDiffOn_pRad h.contDiffOn_pTan

/-! ### 2. Lagrangian Stored Energy and Principal Pressures -/

/-- Eulerian stored energy `\widehat{w}(δ, η) = \widehat{W}(δ⁻¹ η^{2/3}, η^{-1/3})` (line 933). -/
def eulerStoredEnergyOfLag (W : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  W (δ⁻¹ * η ^ ((2 : ℝ) / 3)) (η ^ (-(1 : ℝ) / 3))

/-- Defining equation for `eulerStoredEnergyOfLag`. -/
theorem eulerStoredEnergyOfLag_def (W : ℝ → ℝ → ℝ) (δ η : ℝ) :
    eulerStoredEnergyOfLag W δ η = W (δ⁻¹ * η ^ ((2 : ℝ) / 3)) (η ^ (-(1 : ℝ) / 3)) := rfl

/-- Lagrangian radial pressure `\widehat{P}_\mathrm{rad} = -∂₁ \widehat{W}` (line 951). -/
def lagPRadOfW (W : ℝ → ℝ → ℝ) (L₁ L₂ : ℝ) : ℝ := -partialDelta W L₁ L₂

/-- Defining equation for `lagPRadOfW`. -/
theorem lagPRadOfW_def (W : ℝ → ℝ → ℝ) (L₁ L₂ : ℝ) :
    lagPRadOfW W L₁ L₂ = -partialDelta W L₁ L₂ := rfl

/-- Lagrangian tangential pressure `\widehat{P}_\mathrm{tan} = -(1/2) ∂₂ \widehat{W}` (line 951). -/
def lagPTanOfW (W : ℝ → ℝ → ℝ) (L₁ L₂ : ℝ) : ℝ := -(1 / 2) * partialEta W L₁ L₂

/-- Defining equation for `lagPTanOfW`. -/
theorem lagPTanOfW_def (W : ℝ → ℝ → ℝ) (L₁ L₂ : ℝ) :
    lagPTanOfW W L₁ L₂ = -(1 / 2) * partialEta W L₁ L₂ := rfl

/-- Lagrangian SVK stored energy `\widehat{W}_\mathrm{SVK}(Λ₁, Λ₂)` (line 938). -/
def svkLagStoredEnergy (κ ν L₁ L₂ : ℝ) : ℝ :=
  κ * (-(3 / 4) * (L₁ ^ 2 + 2 * L₂ ^ 2) +
    3 * (1 - ν) / (8 * (1 + ν)) * (L₁ ^ 4 + 2 * L₂ ^ 4) +
    3 * ν / (4 * (1 + ν)) * (L₂ ^ 4 + 2 * L₁ ^ 2 * L₂ ^ 2) + 9 / 8)

/-- Defining equation for `svkLagStoredEnergy`. -/
theorem svkLagStoredEnergy_def (κ ν L₁ L₂ : ℝ) :
    svkLagStoredEnergy κ ν L₁ L₂ =
      κ * (-(3 / 4) * (L₁ ^ 2 + 2 * L₂ ^ 2) +
        3 * (1 - ν) / (8 * (1 + ν)) * (L₁ ^ 4 + 2 * L₂ ^ 4) +
        3 * ν / (4 * (1 + ν)) * (L₂ ^ 4 + 2 * L₁ ^ 2 * L₂ ^ 2) + 9 / 8) := rfl

/-- Verification of `\label{SVK}` (lines 938–946): Eulerian and Lagrangian SVK energies agree. -/
theorem svkStoredEnergy_eq_eulerOfLag (κ ν δ : ℝ) {η : ℝ} (hη : 0 < η) :
    svkStoredEnergy κ ν δ η = eulerStoredEnergyOfLag (svkLagStoredEnergy κ ν) δ η := by
  rw [svkStoredEnergy_def, eulerStoredEnergyOfLag_def, svkLagStoredEnergy_def]
  set u := η ^ ((1 : ℝ) / 3); have hu : u ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  have hp : ∀ n : ℤ, η ^ ((n : ℝ) / 3) = u ^ n := fun n ↦ by
    dsimp only [u]; rw [← Real.rpow_intCast, ← Real.rpow_mul hη.le]; congr 1; ring
  have hη3 : η = u ^ 3 := by have := hp 3; norm_num at this; exact this
  have hz : ∀ n : ℕ, (δ / η) ^ (-(n : ℤ)) = (δ⁻¹) ^ n * (u ^ 3) ^ n := fun n ↦ by
    rw [zpow_neg, div_zpow, inv_div, div_eq_mul_inv, inv_pow, mul_comm, hη3]; norm_cast
  rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, show (-2 : ℤ) = -(2 : ℕ) from rfl, hz 4, hz 2,
    show -(4 / 3 : ℝ) = ((-4 : ℤ) : ℝ) / 3 by norm_num,
    show -(2 / 3 : ℝ) = ((-2 : ℤ) : ℝ) / 3 by norm_num,
    show (2 : ℝ) / 3 = ((2 : ℤ) : ℝ) / 3 by norm_num,
    show -(1 : ℝ) / 3 = ((-1 : ℤ) : ℝ) / 3 by norm_num, hp (-4), hp (-2), hp 2, hp (-1)]
  simp only [zpow_neg, zpow_one, div_eq_mul_inv, mul_inv]; norm_cast
  set x := δ⁻¹; set c := (1 + ν)⁻¹; field_simp; ring

/-- Equivalence `\label{servonodopo}` (lines 949–958) between Eulerian and Lagrangian principal
pressure formulas for any `C³` Lagrangian stored energy `W` on `(0, ∞)²`. -/
theorem servonodopo_equiv {W : ℝ → ℝ → ℝ}
    (hW : ContDiffOn ℝ 3 (Function.uncurry W) (Ioi 0 ×ˢ Ioi 0)) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) :
    let wHat := eulerStoredEnergyOfLag W
    δ ^ 2 * partialDelta wHat δ η =
        η ^ ((2 : ℝ) / 3) * lagPRadOfW W (δ⁻¹ * η ^ ((2 : ℝ) / 3)) (η ^ (-(1 : ℝ) / 3)) ∧
      δ ^ 2 * partialDelta wHat δ η + (3 / 2) * δ * η * partialEta wHat δ η =
        (δ / η ^ ((1 : ℝ) / 3)) * lagPTanOfW W (δ⁻¹ * η ^ ((2 : ℝ) / 3)) (η ^ (-(1 : ℝ) / 3)) := by
  dsimp only; let L₁ := δ⁻¹ * η ^ ((2 : ℝ) / 3); let L₂ := η ^ (-(1 : ℝ) / 3)
  have hL₁ : 0 < L₁ := mul_pos (inv_pos.mpr hδ) (Real.rpow_pos_of_pos hη _)
  have hL₂ : 0 < L₂ := Real.rpow_pos_of_pos hη _
  have hWdiff := diffAt_uncurry_pos (by norm_num) hW hL₁ hL₂
  have hpd : partialDelta (eulerStoredEnergyOfLag W) δ η =
      -(δ ^ 2)⁻¹ * η ^ ((2 : ℝ) / 3) * partialDelta W L₁ L₂ := by
    have hder : HasDerivAt (fun s ↦ eulerStoredEnergyOfLag W s η)
        (-(δ ^ 2)⁻¹ * η ^ ((2 : ℝ) / 3) * partialDelta W L₁ L₂ + 0 * partialEta W L₁ L₂) δ :=
      hasDerivAt_uncurry_comp (f := W) hWdiff
        ((hasDerivAt_inv hδ.ne').mul_const _) (hasDerivAt_const δ L₂)
    rw [partialDelta_eq_of_hasDerivAt (f := eulerStoredEnergyOfLag W) hder]
    ring
  have hpe : partialEta (eulerStoredEnergyOfLag W) δ η =
      δ⁻¹ * ((2 / 3) * η ^ (-(1 : ℝ) / 3)) * partialDelta W L₁ L₂ +
      (-(1 / 3) * η ^ (-(4 : ℝ) / 3)) * partialEta W L₁ L₂ := by
    rw [partialEta_eq_of_hasDerivAt (hasDerivAt_uncurry_comp (f := W) hWdiff
      ((Real.hasDerivAt_rpow_const (Or.inl hη.ne')).const_mul δ⁻¹)
      (Real.hasDerivAt_rpow_const (Or.inl hη.ne')) :
      HasDerivAt (fun t ↦ eulerStoredEnergyOfLag W δ t) _ η),
      show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num,
      show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num]; ring
  have hpow1 : η * η ^ (-(1 : ℝ) / 3) = η ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_one_add' hη.le (by norm_num)]; norm_num
  have hpow2 : η * η ^ (-(4 : ℝ) / 3) = (η ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [← Real.rpow_neg hη.le, ← Real.rpow_one_add' hη.le (by norm_num)]; norm_num
  have hδne := hδ.ne'
  have hrad : δ ^ 2 * partialDelta (eulerStoredEnergyOfLag W) δ η =
      η ^ ((2 : ℝ) / 3) * lagPRadOfW W L₁ L₂ := by rw [hpd, lagPRadOfW_def]; field_simp
  refine ⟨hrad, ?_⟩
  change _ = (δ / η ^ ((1 : ℝ) / 3)) * lagPTanOfW W L₁ L₂
  rw [hrad, hpe, lagPRadOfW_def, lagPTanOfW_def, show η ^ ((2 : ℝ) / 3) * -partialDelta W L₁ L₂ +
      3 / 2 * δ * η * (δ⁻¹ * (2 / 3 * η ^ (-(1 : ℝ) / 3)) * partialDelta W L₁ L₂ +
        -(1 / 3) * η ^ (-(4 : ℝ) / 3) * partialEta W L₁ L₂) =
      η ^ ((2 : ℝ) / 3) * -partialDelta W L₁ L₂ +
        (δ * δ⁻¹) * (η * η ^ (-(1 : ℝ) / 3)) * partialDelta W L₁ L₂ -
        1 / 2 * δ * (η * η ^ (-(4 : ℝ) / 3)) * partialEta W L₁ L₂ by ring,
    mul_inv_cancel₀ hδne, hpow1, hpow2, div_eq_mul_inv]; ring

/-- Any `C³` Lagrangian stored energy `W` on `(0, ∞)²` with `W 1 1 = 0` induces a hyperelastic
Eulerian constitutive function via `\label{servonodopo}`. -/
theorem isHyperelasticWith_eulerOfLag {W : ℝ → ℝ → ℝ}
    (hW : ContDiffOn ℝ 3 (Function.uncurry W) (Ioi 0 ×ˢ Ioi 0)) (hW1 : W 1 1 = 0) :
    IsHyperelasticWith
      (fun δ η ↦ η ^ ((2 : ℝ) / 3) * lagPRadOfW W (δ⁻¹ * η ^ ((2 : ℝ) / 3)) (η ^ (-(1 : ℝ) / 3)))
      (fun δ η ↦ (δ / η ^ ((1 : ℝ) / 3)) *
        lagPTanOfW W (δ⁻¹ * η ^ ((2 : ℝ) / 3)) (η ^ (-(1 : ℝ) / 3)))
      (eulerStoredEnergyOfLag W) := by
  let posProd : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hfst : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.1) posProd := contDiffOn_fst
  have hsnd : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.2) posProd := contDiffOn_snd
  refine ⟨hW.comp (((hfst.inv fun _ hp ↦ hp.1.ne').mul
      (hsnd.rpow_const_of_ne fun _ hp ↦ hp.2.ne')).prodMk
      (hsnd.rpow_const_of_ne fun _ hp ↦ hp.2.ne'))
      fun _ hp ↦ ⟨mul_pos (inv_pos.mpr hp.1) (Real.rpow_pos_of_pos hp.2 _),
        Real.rpow_pos_of_pos hp.2 _⟩,
    by simp [eulerStoredEnergyOfLag_def, hW1], fun δ hδ η hη ↦ ?_⟩
  obtain ⟨h1, h2⟩ := servonodopo_equiv hW hδ hη; dsimp only; exact ⟨h1.symm, by rw [← h2, h1]⟩

/-! ### 3. Constitutive Inequalities -/

/-- Principal-symbol matrix `A(v)` of `∂_t v + A(v) ∂_r v = F(r, v)` (line 982). -/
def hyperbolicityMatrix (K δ _η q a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, q / δ, 0; -(q / δ) ^ 2 + a / K, b / (3 * K), 2 * q / δ]

/-- Defining equation for `hyperbolicityMatrix`. -/
theorem hyperbolicityMatrix_def (K δ η q a b : ℝ) :
    hyperbolicityMatrix K δ η q a b =
      !![0, 0, 1; 0, q / δ, 0; -(q / δ) ^ 2 + a / K, b / (3 * K), 2 * q / δ] := rfl

/-- Characteristic polynomial factorization `charpoly (A(v)) = (X - u) ((X - u)² - a / K)`
(lines 982–996, with `u = q / δ`). -/
theorem charpoly_hyperbolicityMatrix (K δ η q a b : ℝ) :
    (hyperbolicityMatrix K δ η q a b).charpoly =
      (Polynomial.X - Polynomial.C (q / δ)) *
        ((Polynomial.X - Polynomial.C (q / δ)) ^ 2 - Polynomial.C (a / K)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, hyperbolicityMatrix_def, mul_div_assoc, Polynomial.C_ofNat]; ring

/-- Linear splitting of `charpoly (hyperbolicityMatrix K δ η q a b)` for `K > 0, a ≥ 0`. -/
theorem charpoly_hyperbolicityMatrix_eq_prod {K δ η q a b : ℝ} (hK : 0 < K) (ha : 0 ≤ a) :
    (hyperbolicityMatrix K δ η q a b).charpoly =
      (Polynomial.X - Polynomial.C (q / δ)) *
      (Polynomial.X - Polynomial.C (q / δ - Real.sqrt (a / K))) *
      (Polynomial.X - Polynomial.C (q / δ + Real.sqrt (a / K))) := by
  rw [charpoly_hyperbolicityMatrix, Polynomial.C_sub, Polynomial.C_add,
    ← show Polynomial.C (Real.sqrt (a / K)) ^ 2 = Polynomial.C (a / K) by
      rw [← Polynomial.C_pow, Real.sq_sqrt (div_nonneg ha hK.le)]]; ring

/-- Root characterization of `charpoly (hyperbolicityMatrix K δ η q a b)` for `K > 0, a ≥ 0`. -/
theorem eval_charpoly_hyperbolicityMatrix_eq_zero_iff {K δ η q a b t : ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) :
    (hyperbolicityMatrix K δ η q a b).charpoly.eval t = 0 ↔
      t = q / δ ∨ t = q / δ - Real.sqrt (a / K) ∨ t = q / δ + Real.sqrt (a / K) := by
  rw [charpoly_hyperbolicityMatrix_eq_prod hK ha]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero, or_assoc]

/-- The eigenvalues `u, u - √(a / K), u + √(a / K)` are pairwise distinct iff `a > 0`. -/
theorem hyperbolicityMatrix_eigenvalues_distinct_iff {K δ q a : ℝ} (hK : 0 < K) (ha : 0 ≤ a) :
    let u := q / δ; let c := Real.sqrt (a / K)
    (u ≠ u - c ∧ u ≠ u + c ∧ u - c ≠ u + c) ↔ 0 < a := by
  dsimp only; refine ⟨fun ⟨h1, _, _⟩ ↦ ?_, fun hapos ↦ ?_⟩
  · exact (div_pos_iff_of_pos_right hK).mp <| lt_of_le_of_ne (div_nonneg ha hK.le) fun h0 ↦
      h1 (by rw [← h0, Real.sqrt_zero, sub_zero])
  · have := Real.sqrt_pos.mpr (div_pos hapos hK); exact ⟨by linarith, by linarith, by linarith⟩

/-- Global strict hyperbolicity (Definition `\ref{hyperdef}`, line 1005). -/
def IsGloballyStrictlyHyperbolic (pRad : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∀ η > 0, 0 < partialDelta pRad δ η

/-- Defining equation for `IsGloballyStrictlyHyperbolic`. -/
theorem isGloballyStrictlyHyperbolic_def (pRad : ℝ → ℝ → ℝ) :
    IsGloballyStrictlyHyperbolic pRad ↔ ∀ δ > 0, ∀ η > 0, 0 < partialDelta pRad δ η := Iff.rfl

/-- Bridge between `IsGloballyStrictlyHyperbolic` and positivity of `aHat`. -/
theorem isGloballyStrictlyHyperbolic_iff_aHat (pRad : ℝ → ℝ → ℝ) :
    IsGloballyStrictlyHyperbolic pRad ↔ ∀ δ > 0, ∀ η > 0, 0 < aHat pRad δ η := Iff.rfl

/-- Weak Baker–Ericksen inequality (Definition `\ref{BEdef}`, lines 1021–1030). -/
def SatisfiesWeakBakerEricksen (pRad pTan : ℝ → ℝ → ℝ) : Prop :=
  (∀ δ > 0, ∀ η > δ, 0 ≤ (pTan δ η - pRad δ η) / (η - δ)) ∧
  (∀ δ > 0, 0 ≤ partialEta (fun s t ↦ pTan s t - pRad s t) δ δ)

/-- Defining equation for `SatisfiesWeakBakerEricksen`. -/
theorem satisfiesWeakBakerEricksen_def (pRad pTan : ℝ → ℝ → ℝ) :
    SatisfiesWeakBakerEricksen pRad pTan ↔
      (∀ δ > 0, ∀ η > δ, 0 ≤ (pTan δ η - pRad δ η) / (η - δ)) ∧
      (∀ δ > 0, 0 ≤ partialEta (fun s t ↦ pTan s t - pRad s t) δ δ) := Iff.rfl

/-- Strong Baker–Ericksen inequality (Definition `\ref{BEdef}`, lines 1021–1030). -/
def SatisfiesStrongBakerEricksen (pRad pTan : ℝ → ℝ → ℝ) : Prop :=
  (∀ δ > 0, ∀ η > 0, η ≠ δ → 0 ≤ (pTan δ η - pRad δ η) / (η - δ)) ∧
  (∀ δ > 0, 0 ≤ partialEta (fun s t ↦ pTan s t - pRad s t) δ δ)

/-- Defining equation for `SatisfiesStrongBakerEricksen`. -/
theorem satisfiesStrongBakerEricksen_def (pRad pTan : ℝ → ℝ → ℝ) :
    SatisfiesStrongBakerEricksen pRad pTan ↔
      (∀ δ > 0, ∀ η > 0, η ≠ δ → 0 ≤ (pTan δ η - pRad δ η) / (η - δ)) ∧
      (∀ δ > 0, 0 ≤ partialEta (fun s t ↦ pTan s t - pRad s t) δ δ) := Iff.rfl

/-- Strong Baker–Ericksen implies weak Baker–Ericksen. -/
theorem SatisfiesStrongBakerEricksen.weak {pRad pTan : ℝ → ℝ → ℝ}
    (h : SatisfiesStrongBakerEricksen pRad pTan) : SatisfiesWeakBakerEricksen pRad pTan :=
  ⟨fun δ hδ η hη ↦ h.1 δ hδ η (lt_trans hδ hη) hη.ne', h.2⟩

/-- For an elastic constitutive function, weak Baker–Ericksen is equivalent to
`pRad δ η ≤ pTan δ η` for `0 < δ ≤ η`. -/
theorem satisfiesWeakBakerEricksen_iff_le {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) :
    SatisfiesWeakBakerEricksen pRad pTan ↔ ∀ δ > 0, ∀ η ≥ δ, pRad δ η ≤ pTan δ η := by
  refine ⟨fun hBE δ hδ η hη ↦ ?_, fun hle ↦ ⟨fun δ hδ η hη ↦
    div_nonneg (sub_nonneg.mpr (hle δ hδ η hη.le)) (sub_pos.mpr hη).le, fun δ hδ ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hη with rfl | hlt
    · exact (h.pRad_diag_eq_pTan hδ).le
    · linarith [(div_nonneg_iff.mp (hBE.1 δ hδ η hlt)).resolve_right
        fun hc ↦ by linarith [hc.2, sub_pos.mpr hlt]]
  · have hg := (diffAt_snd_pos (by norm_num) h.contDiffOn_pTan hδ hδ).sub
      (diffAt_snd_pos (by norm_num) h.contDiffOn_pRad hδ hδ)
    rw [partialEta_def]; refine ge_of_tendsto hg.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [smul_eq_mul, Pi.sub_apply, h.pRad_diag_eq_pTan hδ, sub_self, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hle δ hδ (δ + t) (by linarith)))

/-- For an elastic constitutive function, strong Baker–Ericksen is equivalent to
`0 ≤ (η - δ) * (pTan δ η - pRad δ η)` on `(0, ∞)²`. -/
theorem satisfiesStrongBakerEricksen_iff_mul_nonneg {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) :
    SatisfiesStrongBakerEricksen pRad pTan ↔
      ∀ δ > 0, ∀ η > 0, 0 ≤ (η - δ) * (pTan δ η - pRad δ η) := by
  refine ⟨fun hBE δ hδ η hη ↦ ?_, fun hmul ↦ ?_⟩
  · rcases eq_or_ne η δ with rfl | hEq
    · simp
    · have : η - δ ≠ 0 := sub_ne_zero.mpr hEq
      rw [show (η - δ) * (pTan δ η - pRad δ η) =
        (η - δ) ^ 2 * ((pTan δ η - pRad δ η) / (η - δ)) by field_simp]
      exact mul_nonneg (sq_nonneg _) (hBE.1 δ hδ η hη hEq)
  · have hquot : ∀ δ > 0, ∀ η > 0, η ≠ δ → 0 ≤ (pTan δ η - pRad δ η) / (η - δ) :=
      fun δ hδ η hη hne ↦ by
        have : η - δ ≠ 0 := sub_ne_zero.mpr hne
        rw [show (pTan δ η - pRad δ η) / (η - δ) =
          (η - δ) * (pTan δ η - pRad δ η) / (η - δ) ^ 2 by field_simp]
        exact div_nonneg (hmul δ hδ η hη) (sq_nonneg _)
    refine ⟨hquot, ((satisfiesWeakBakerEricksen_iff_le h).2 fun δ hδ η hη ↦ ?_).2⟩
    rcases eq_or_lt_of_le hη with rfl | hlt
    · exact (h.pRad_diag_eq_pTan hδ).le
    · linarith [(div_nonneg_iff.mp (hquot δ hδ η (lt_trans hδ hlt) hlt.ne')).resolve_right
        fun hc ↦ by linarith [hc.2]]

/-- Reference-state stationarity `∇ \widehat{w}(1, 1) = 0` (line 1032). -/
theorem IsHyperelasticWith.grad_one_one {κ ν : ℝ} {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRad pTan) (hhyp : IsHyperelasticWith pRad pTan wHat) :
    partialDelta wHat 1 1 = 0 ∧ partialEta wHat 1 1 = 0 := by
  obtain ⟨h1, h2⟩ := hhyp.2.2 1 zero_lt_one 1 zero_lt_one
  rw [hel.2.2.2.2.2.2.1, one_pow, one_mul] at h1
  rw [hel.2.2.2.2.2.2.2.1, hel.2.2.2.2.2.2.1, mul_one, mul_one, zero_add] at h2
  exact ⟨h1.symm, by linarith⟩

/-- Second partial derivatives of `\widehat{w}` at `(1, 1)` (line 1034). -/
theorem IsHyperelasticWith.hessian_one_one {κ ν : ℝ} {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRad pTan) (hhyp : IsHyperelasticWith pRad pTan wHat) :
    partialDelta (partialDelta wHat) 1 1 = κ * (3 * (1 - ν) / (1 + ν)) ∧
    partialEta (partialDelta wHat) 1 1 = -(κ * (2 * (1 - 2 * ν) / (1 + ν))) ∧
    partialDelta (partialEta wHat) 1 1 = -(κ * (2 * (1 - 2 * ν) / (1 + ν))) ∧
    partialEta (partialEta wHat) 1 1 = κ * (2 * (1 - 2 * ν) / (1 + ν)) := by
  rcases hel with ⟨hκ, _, _, hpR_c2, hpT_c2, _, hpR, hpT, hdR, heR, _, heT⟩
  have := hκ.ne'
  have hdpR : partialDelta pRad 1 1 = κ * (3 * (1 - ν) / (1 + ν)) := by rw [← hdR]; field_simp
  have hepR : partialEta pRad 1 1 = -(κ * (2 * (1 - 2 * ν) / (1 + ν))) := by
    rw [← neg_neg (κ * _), ← mul_neg, ← heR]; field_simp
  have hepT : partialEta pTan 1 1 = κ * ((1 - 2 * ν) / (1 + ν)) := by rw [← heT]; field_simp
  have hed : partialEta (partialDelta wHat) 1 1 = -(κ * (2 * (1 - 2 * ν) / (1 + ν))) := by
    have hev : partialDelta wHat 1 =ᶠ[𝓝 1] pRad 1 := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      simpa using (hhyp.2.2 1 zero_lt_one t ht).1.symm
    rw [partialEta_def, hev.deriv_eq, ← partialEta_def, hepR]
  refine ⟨?_, hed, ?_, ?_⟩
  · have hev : (fun s ↦ partialDelta wHat s 1) =ᶠ[𝓝 1] fun s ↦ pRad s 1 / s ^ 2 := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
      have := hs.ne'; rw [(hhyp.2.2 s hs 1 zero_lt_one).1]; field_simp
    have hd := (diffAt_fst_pos (by norm_num) hpR_c2 zero_lt_one zero_lt_one).hasDerivAt
    rw [partialDelta_def, hev.deriv_eq, (hd.fun_div (hasDerivAt_pow 2 1) (by norm_num)).deriv,
      ← partialDelta_def, hpR, hdpR]; ring
  · rw [← partialEta_partialDelta_eq_partialDelta_partialEta
      (hhyp.1.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) zero_lt_one zero_lt_one, hed]
  · have hev : partialEta wHat 1 =ᶠ[𝓝 1] fun t ↦ (2 / 3) * (pTan 1 t - pRad 1 t) / t := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      have := ht.ne'; rw [(hhyp.2.2 1 zero_lt_one t ht).2]; field_simp; ring
    have hT := (diffAt_snd_pos (by norm_num) hpT_c2 zero_lt_one zero_lt_one).hasDerivAt
    have hR := (diffAt_snd_pos (by norm_num) hpR_c2 zero_lt_one zero_lt_one).hasDerivAt
    rw [partialEta_def, hev.deriv_eq,
      (((hT.fun_sub hR).const_mul (2 / 3)).fun_div (hasDerivAt_id' 1) one_ne_zero).deriv,
      ← partialEta_def, ← partialEta_def, hpT, hpR, hepT, hepR]; ring

/-- Positive definiteness of `∇² \widehat{w}(1, 1)` for `-1 < ν < 1 / 2` (line 1036). -/
theorem IsHyperelasticWith.hessian_one_one_posDef {κ ν : ℝ} {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRad pTan) (hhyp : IsHyperelasticWith pRad pTan wHat)
    (hν : ν < 1 / 2) :
    ∀ h₁ h₂ : ℝ, (h₁ ≠ 0 ∨ h₂ ≠ 0) →
      0 < partialDelta (partialDelta wHat) 1 1 * h₁ ^ 2 +
        (partialEta (partialDelta wHat) 1 1 + partialDelta (partialEta wHat) 1 1) * h₁ * h₂ +
        partialEta (partialEta wHat) 1 1 * h₂ ^ 2 := by
  obtain ⟨hdd, hed, hde, hee⟩ := hhyp.hessian_one_one hel
  have hκ := hel.kappa_pos; have h1ν := hel.one_add_nu_pos; have := h1ν.ne'
  have hc : 0 < κ * (2 * (1 - 2 * ν) / (1 + ν)) := mul_pos hκ (div_pos (by linarith) h1ν)
  intro h₁ h₂ hne
  rw [hdd, hed, hde, hee, show κ * (3 * (1 - ν) / (1 + ν)) * h₁ ^ 2 +
      (-(κ * (2 * (1 - 2 * ν) / (1 + ν))) + -(κ * (2 * (1 - 2 * ν) / (1 + ν)))) * h₁ * h₂ +
      κ * (2 * (1 - 2 * ν) / (1 + ν)) * h₂ ^ 2 =
      κ * h₁ ^ 2 + κ * (2 * (1 - 2 * ν) / (1 + ν)) * (h₁ - h₂) ^ 2 by field_simp; ring]
  rcases eq_or_ne h₁ 0 with rfl | h1ne
  · simpa using mul_pos hc (sq_pos_of_ne_zero (hne.resolve_left (not_not.mpr rfl)))
  · exact add_pos_of_pos_of_nonneg (mul_pos hκ (sq_pos_of_ne_zero h1ne))
      (mul_nonneg hc.le (sq_nonneg _))

/-- Weak non-negative stored energy condition (Definition `\ref{posenergy}`, line 1045). -/
def SatisfiesWeakNonnegStoredEnergy (wHat : ℝ → ℝ → ℝ) : Prop := ∀ δ > 0, ∀ η ≥ δ, 0 ≤ wHat δ η

/-- Defining equation for `SatisfiesWeakNonnegStoredEnergy`. -/
theorem satisfiesWeakNonnegStoredEnergy_def (wHat : ℝ → ℝ → ℝ) :
    SatisfiesWeakNonnegStoredEnergy wHat ↔ ∀ δ > 0, ∀ η ≥ δ, 0 ≤ wHat δ η := Iff.rfl

/-- Strong non-negative stored energy condition (Definition `\ref{posenergy}`, line 1045). -/
def SatisfiesStrongNonnegStoredEnergy (wHat : ℝ → ℝ → ℝ) : Prop := ∀ δ > 0, ∀ η > 0, 0 ≤ wHat δ η

/-- Defining equation for `SatisfiesStrongNonnegStoredEnergy`. -/
theorem satisfiesStrongNonnegStoredEnergy_def (wHat : ℝ → ℝ → ℝ) :
    SatisfiesStrongNonnegStoredEnergy wHat ↔ ∀ δ > 0, ∀ η > 0, 0 ≤ wHat δ η := Iff.rfl

/-- Strong non-negative stored energy implies weak non-negative stored energy. -/
theorem SatisfiesStrongNonnegStoredEnergy.weak {wHat : ℝ → ℝ → ℝ}
    (h : SatisfiesStrongNonnegStoredEnergy wHat) : SatisfiesWeakNonnegStoredEnergy wHat :=
  fun δ hδ η hη ↦ h δ hδ η (lt_of_lt_of_le hδ hη)

/-- Remark (line 1052): polytropic fluids are globally strictly hyperbolic for `κ > 0, γ > 0`. -/
theorem isGloballyStrictlyHyperbolic_polytropicFluid {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) :
    IsGloballyStrictlyHyperbolic (polytropicFluidPRad κ γ) := fun δ hδ η _ ↦ by
  have := hγ.ne'
  have hder : HasDerivAt (fun s ↦ polytropicFluidPRad κ γ s η) (κ * δ ^ (γ - 1)) δ :=
    (((Real.hasDerivAt_rpow_const (Or.inl hδ.ne') (p := γ)).sub_const 1).const_mul
      (κ / γ)).congr_deriv (by field_simp)
  rw [partialDelta_eq_of_hasDerivAt (f := polytropicFluidPRad κ γ) hder]
  exact mul_pos hκ (Real.rpow_pos_of_pos hδ _)

/-- Remark (line 1052): polytropic fluids satisfy the strong Baker–Ericksen inequality. -/
theorem satisfiesStrongBakerEricksen_polytropicFluid (κ γ : ℝ) :
    SatisfiesStrongBakerEricksen (polytropicFluidPRad κ γ) (polytropicFluidPTan κ γ) :=
  ⟨fun _ _ _ _ _ ↦ by simp [polytropicFluidPRad_def, polytropicFluidPTan_def],
   fun _ _ ↦ by simp [polytropicFluidPRad_def, polytropicFluidPTan_def, partialEta_def]⟩

/-- Remark (line 1052): polytropic fluids satisfy strong non-negative stored energy (`κ, γ > 0`). -/
theorem satisfiesStrongNonnegStoredEnergy_polytropicFluid {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) :
    SatisfiesStrongNonnegStoredEnergy (polytropicFluidStoredEnergy κ γ) := fun δ hδ _ _ ↦ by
  have h := polyStoredEnergy_nonneg_of_le hκ
    ⟨by norm_num, le_rfl, hγ, hγ.ne', by linarith⟩ hδ le_rfl
  rw [polyStoredEnergy_diag hγ.ne' hγ.ne' hδ] at h; simpa [polytropicFluidStoredEnergy_def] using h

/-- Remark (line 1056): the SVK model is not globally strictly hyperbolic for `κ > 0, -1 < ν ≤ 1/2`
(failing at `(δ, η) = (2, 1)`). -/
theorem not_isGloballyStrictlyHyperbolic_svk {κ ν : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν)
    (hν2 : ν ≤ 1 / 2) : ¬ IsGloballyStrictlyHyperbolic (svkPRad κ ν) := fun hhyp ↦ by
  have h1ν : 0 < 1 + ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  have := h1ν.ne'
  have hev : (fun s ↦ svkPRad κ ν s 1) =ᶠ[𝓝 (2 : ℝ)]
      fun s ↦ κ * (3 * (1 - ν) / (2 * (1 + ν))) * (s⁻¹ - (s ^ 3)⁻¹) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with s _
    rw [svkPRad_def]; simp only [Real.one_rpow, mul_one]; field_simp; ring
  have hder : HasDerivAt (fun s ↦ svkPRad κ ν s 1) (-(3 * κ * (1 - ν) / (32 * (1 + ν)))) 2 :=
    ((((hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)).fun_sub
      (((hasDerivAt_pow 3 (2 : ℝ)).inv (by norm_num)).congr_deriv (by norm_num) :
        HasDerivAt (fun s : ℝ ↦ (s ^ 3)⁻¹) (-(3 / 16)) 2)).const_mul
      (κ * (3 * (1 - ν) / (2 * (1 + ν))))).congr_of_eventuallyEq hev).congr_deriv
      (by field_simp; ring)
  have hpos := hhyp 2 (by norm_num) 1 zero_lt_one
  rw [partialDelta_eq_of_hasDerivAt (f := svkPRad κ ν) hder] at hpos
  linarith [show 0 < 3 * κ * (1 - ν) / (32 * (1 + ν)) by positivity]

/-- Remark (line 1056): the SVK model violates weak Baker–Ericksen for `κ > 0, -1 < ν ≤ 1/2`. -/
theorem not_satisfiesWeakBakerEricksen_svk {κ ν : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν)
    (hν2 : ν ≤ 1 / 2) : ¬ SatisfiesWeakBakerEricksen (svkPRad κ ν) (svkPTan κ ν) := fun hBE ↦ by
  have h1ν : 0 < 1 + ν := by linarith
  let r : ℝ := (5 - 4 * ν) / (1 + ν)
  have hr : 0 < r := div_pos (by linarith) h1ν
  let t : ℝ := r + 1
  have htpos : 0 < t := by linarith
  let δ : ℝ := t ^ 3 / 2
  let η : ℝ := t ^ 3
  have hδ : 0 < δ := by positivity
  have hδη : δ < η := by dsimp [δ, η]; linarith [pow_pos htpos 3]
  have hp : ∀ a : ℝ, η ^ a = t ^ ((3 : ℝ) * a) := fun a ↦ by
    dsimp only [η]; rw [← Real.rpow_natCast t 3, ← Real.rpow_mul htpos.le]; push_cast; rfl
  have hdiff : svkPTan κ ν δ η - svkPRad κ ν δ η = κ * (9 / (4 * t)) * (r - t ^ 2) := by
    rw [svkPTan_def, svkPRad_def, hp, hp, hp, hp, hp]; norm_num only
    rw [Real.rpow_neg htpos.le, Real.rpow_neg htpos.le]; norm_cast
    dsimp only [δ, r]; have := h1ν.ne'; have := htpos.ne'; field_simp; ring
  have hrt : r - t ^ 2 < 0 := by
    have : t ^ 2 - r = r ^ 2 + r + 1 := by dsimp only [t]; ring
    nlinarith [sq_nonneg r]
  linarith [hBE.1 δ hδ η hδη, div_neg_of_neg_of_pos
    (hdiff ▸ mul_neg_of_pos_of_neg (mul_pos hκ (by positivity)) hrt) (sub_pos.mpr hδη)]

private lemma partialEta_eq_of_hyperelastic {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hhyp : IsHyperelasticWith pRad pTan wHat) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    partialEta wHat δ t = (2 / (3 * δ * t)) * (pTan δ t - pRad δ t) := by
  have := hδ.ne'; have := ht.ne'; rw [(hhyp.2.2 δ hδ t ht).2]; field_simp; ring

/-- Lemma `\label{wposlemma}` (lines 1083–1092), weak case: weak Baker–Ericksen implies
`\widehat{w}(δ, δ) ≤ \widehat{w}(δ, η)` for `0 < δ ≤ η`. -/
theorem IsHyperelasticWith.storedEnergy_ge_diag_of_weakBE {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hhyp : IsHyperelasticWith pRad pTan wHat) (hBE : SatisfiesWeakBakerEricksen pRad pTan) :
    ∀ δ > 0, ∀ η ≥ δ, wHat δ δ ≤ wHat δ η := fun δ hδ η hη ↦
  (monotoneOn_of_hasDerivWithinAt_nonneg (f' := partialEta wHat δ) (convex_Ici δ)
    (hhyp.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hδ, lt_of_lt_of_le hδ ht⟩)
    (fun t ht ↦ by rw [interior_Ici] at ht; rw [partialEta_def]; exact
      (diffAt_snd_pos (by norm_num) hhyp.1 hδ (lt_trans hδ ht)).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; have := lt_trans hδ ht
      rw [partialEta_eq_of_hyperelastic hhyp hδ this]
      exact mul_nonneg (by positivity) (((div_nonneg_iff.mp (hBE.1 δ hδ t ht)).resolve_right
        fun hc ↦ by linarith [hc.2, sub_pos.mpr ht]).1))) le_rfl hη hη

/-- Lemma `\label{wposlemma}` (lines 1083–1092), strong case: strong Baker–Ericksen implies
`\widehat{w}(δ, δ) ≤ \widehat{w}(δ, η)` on `(0, ∞)²`. -/
theorem IsHyperelasticWith.storedEnergy_ge_diag_of_strongBE {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hhyp : IsHyperelasticWith pRad pTan wHat) (hBE : SatisfiesStrongBakerEricksen pRad pTan) :
    ∀ δ > 0, ∀ η > 0, wHat δ δ ≤ wHat δ η := fun δ hδ η hη ↦ by
  rcases le_or_gt δ η with hδη | hηδ
  · exact hhyp.storedEnergy_ge_diag_of_weakBE hBE.weak δ hδ η hδη
  · exact (antitoneOn_of_hasDerivWithinAt_nonpos (f' := partialEta wHat δ) (convex_Ioc 0 δ)
      (hhyp.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht ↦ ⟨hδ, ht.1⟩)
      (fun t ht ↦ by rw [interior_Ioc] at ht; rw [partialEta_def]; exact
        (diffAt_snd_pos (by norm_num) hhyp.1 hδ ht.1).hasDerivAt.hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht; have htpos : 0 < t := ht.1
        rw [partialEta_eq_of_hyperelastic hhyp hδ htpos]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (((div_nonneg_iff.mp (hBE.1 δ hδ t htpos ht.2.ne)).resolve_left
            fun hc ↦ by linarith [hc.2, sub_neg.mpr ht.2]).1))) ⟨hη, hηδ.le⟩ ⟨hδ, le_rfl⟩ hηδ.le

/-- Corollary of Lemma `\label{wposlemma}` (line 1094), weak case. -/
theorem IsHyperelasticWith.satisfiesWeakNonnegStoredEnergy_of_weakBE {pRad pTan wHat : ℝ → ℝ → ℝ}
    (hhyp : IsHyperelasticWith pRad pTan wHat) (hBE : SatisfiesWeakBakerEricksen pRad pTan)
    (hdiag : ∀ δ > 0, 0 ≤ wHat δ δ) : SatisfiesWeakNonnegStoredEnergy wHat :=
  fun δ hδ η hη ↦ (hdiag δ hδ).trans (hhyp.storedEnergy_ge_diag_of_weakBE hBE δ hδ η hη)

/-- Corollary of Lemma `\label{wposlemma}` (line 1094), strong case. -/
theorem IsHyperelasticWith.satisfiesStrongNonnegStoredEnergy_of_strongBE
    {pRad pTan wHat : ℝ → ℝ → ℝ} (hhyp : IsHyperelasticWith pRad pTan wHat)
    (hBE : SatisfiesStrongBakerEricksen pRad pTan) (hdiag : ∀ δ > 0, 0 ≤ wHat δ δ) :
    SatisfiesStrongNonnegStoredEnergy wHat :=
  fun δ hδ η hη ↦ (hdiag δ hδ).trans (hhyp.storedEnergy_ge_diag_of_strongBE hBE δ hδ η hη)

/-! ### 4. Constant Boundary Shear Condition -/

/-- Constant Boundary Shear (CBS) condition with parameter `y_b ≥ 0` (Definition `\ref{CBSdef}`). -/
def SatisfiesCBSWith (pRad : ℝ → ℝ → ℝ) (y_b : ℝ) : Prop :=
  (0 < y_b ∧ ∃ c : ℝ, ∀ η > 0, pRad (y_b * η) η = c) ∨
  (y_b = 0 ∧ ∃ c : ℝ, ∀ η > 0, Tendsto (fun δ ↦ pRad δ η) (𝓝[>] 0) (𝓝 c))

/-- Defining equation for `SatisfiesCBSWith`. -/
theorem satisfiesCBSWith_def (pRad : ℝ → ℝ → ℝ) (y_b : ℝ) :
    SatisfiesCBSWith pRad y_b ↔
      (0 < y_b ∧ ∃ c : ℝ, ∀ η > 0, pRad (y_b * η) η = c) ∨
      (y_b = 0 ∧ ∃ c : ℝ, ∀ η > 0, Tendsto (fun δ ↦ pRad δ η) (𝓝[>] 0) (𝓝 c)) := Iff.rfl

/-- Constant Boundary Shear (CBS) condition (Definition `\ref{CBSdef}`). -/
def SatisfiesCBS (pRad : ℝ → ℝ → ℝ) : Prop := ∃ y_b ≥ 0, SatisfiesCBSWith pRad y_b

/-- Defining equation for `SatisfiesCBS`. -/
theorem satisfiesCBS_def (pRad : ℝ → ℝ → ℝ) :
    SatisfiesCBS pRad ↔ ∃ y_b ≥ 0, SatisfiesCBSWith pRad y_b := Iff.rfl

/-- Every CBS parameter `y_b` satisfies `0 ≤ y_b`. -/
theorem SatisfiesCBSWith.nonneg {pRad : ℝ → ℝ → ℝ} {y_b : ℝ}
    (h : SatisfiesCBSWith pRad y_b) : 0 ≤ y_b := by rcases h with ⟨hy, _⟩ | ⟨rfl, _⟩ <;> linarith

/-- `SatisfiesCBSWith` implies `SatisfiesCBS`. -/
theorem SatisfiesCBSWith.satisfiesCBS {pRad : ℝ → ℝ → ℝ} {y_b : ℝ}
    (h : SatisfiesCBSWith pRad y_b) : SatisfiesCBS pRad := ⟨y_b, h.nonneg, h⟩

/-- For `y_b > 0`, `SatisfiesCBSWith pRad y_b` fixes the boundary value to `pRad y_b 1`
(`\label{eqP}`, line 1189). -/
theorem SatisfiesCBSWith.eq_at_one {pRad : ℝ → ℝ → ℝ} {y_b : ℝ}
    (h : SatisfiesCBSWith pRad y_b) (hy : 0 < y_b) {η : ℝ} (hη : 0 < η) :
    pRad (y_b * η) η = pRad y_b 1 := by
  rcases h with ⟨_, c, hc⟩ | ⟨h0, _⟩
  · rw [hc η hη, ← mul_one y_b, hc 1 zero_lt_one]
  · linarith

/-- Differential characterization of `SatisfiesCBSWith` for `C¹` `pRad` and `y_b > 0`
(repaired `\label{CBSeq}`, line 1183). -/
theorem satisfiesCBSWith_pos_iff_deriv {pRad : ℝ → ℝ → ℝ} {y_b : ℝ}
    (hpRad : ContDiffOn ℝ 1 (Function.uncurry pRad) (Ioi 0 ×ˢ Ioi 0)) (hy : 0 < y_b) :
    SatisfiesCBSWith pRad y_b ↔
      ∀ η > 0, y_b * partialDelta pRad (y_b * η) η + partialEta pRad (y_b * η) η = 0 := by
  let φ : ℝ → ℝ := fun η ↦ pRad (y_b * η) η
  have hφ_deriv : ∀ η > 0, HasDerivAt φ
      (y_b * partialDelta pRad (y_b * η) η + partialEta pRad (y_b * η) η) η := fun η hη ↦ by
    simpa only [one_mul] using hasDerivAt_uncurry_comp (f := pRad)
      (diffAt_uncurry_pos le_rfl hpRad (mul_pos hy hη) hη)
      (((hasDerivAt_id' η).const_mul y_b).congr_deriv (mul_one y_b)) (hasDerivAt_id' η)
  refine ⟨fun hcbs η hη ↦ ?_, fun hzero ↦ Or.inl ⟨hy, ?_⟩⟩
  · rcases hcbs with ⟨_, c, hc⟩ | ⟨_, _⟩
    · rw [← (hφ_deriv η hη).deriv, (EventuallyEq.filter_mono
        (Filter.eventually_of_mem (Ioi_mem_nhds hη) hc) le_rfl : φ =ᶠ[𝓝 η] fun _ ↦ c).deriv_eq,
        deriv_const]
    · linarith
  · exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hφ_deriv t ht).deriv.trans (hzero t ht))

/-- Counterexample to the printed `\ptan` typo in `\label{CBSeq}` (line 1183) on the polytropic
elastic model `κ = 1, ν = 0, γ = 2, β = 1` (`y_b = 5 / 6`). -/
theorem cbs_printed_pTan_counterexample :
    let pRad := polyPRad 1 0 2 1; let pTan := polyPTan 1 0 2 1; let y_b := polyBoundaryShear 0 2 1
    IsElasticConstitutive 1 0 pRad pTan ∧ IsHyperelastic pRad pTan ∧ y_b = 5 / 6 ∧
    SatisfiesCBSWith pRad y_b ∧
    y_b * partialDelta pRad (y_b * 1) 1 + partialEta pRad (y_b * 1) 1 = 0 ∧
    y_b * partialDelta pRad (y_b * 1) 1 + partialEta pTan (y_b * 1) 1 ≠ 0 := by
  dsimp only
  have hadm : polyAdmissible 0 2 1 := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hel := isElasticConstitutive_poly zero_lt_one hadm
  have hyb : polyBoundaryShear 0 2 1 = 5 / 6 := by rw [polyBoundaryShear_def]; norm_num
  have hpRad_eq : ∀ δ η : ℝ, η ≠ 0 →
      polyPRad 1 0 2 1 δ η = 3 * δ * η - (5 / 2) * η ^ 2 - 1 / 2 := fun δ η hη ↦ by
    rw [polyPRad_def, hyb, Real.rpow_one, Real.rpow_one, show η ^ (2 : ℝ) = η ^ 2 by norm_cast]
    field_simp; ring
  have hcbs : SatisfiesCBSWith (polyPRad 1 0 2 1) (polyBoundaryShear 0 2 1) :=
    Or.inl ⟨by rw [hyb]; norm_num, -(1 / 2), fun η hη ↦ by rw [hpRad_eq _ η hη.ne', hyb]; ring⟩
  have htan_ev : polyPTan 1 0 2 1 (5 / 6) =ᶠ[𝓝 (1 : ℝ)]
      fun t ↦ (15 / 4) * (t * (Real.log (5 / 6) - Real.log t)) + 5 * t ^ 2 - (15 / 4) * t -
        1 / 2 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (5 / 6 : ℝ) < 1)] with t (ht : 5 / 6 < t)
    have htne := (lt_trans (by norm_num : (0 : ℝ) < 5 / 6) ht).ne'
    have hdiv_ne : (5 / 6 : ℝ) / t ≠ 1 := fun h ↦ by linarith [(div_eq_one_iff_eq htne).mp h]
    have h6t : (6 : ℝ) * t - 5 ≠ 0 := by linarith
    rw [polyPTan_def, hpRad_eq _ t htne, polyQ_def, ite_eq_right hdiv_ne, ite_eq_left rfl,
      show t ^ (2 : ℝ) = t ^ 2 by norm_cast, Real.log_div (by norm_num) htne,
      show 1 - (5 / 6 : ℝ) / t = (6 * t - 5) / (6 * t) by field_simp]
    field_simp; ring
  have ht_mul_log : HasDerivAt (fun t : ℝ ↦ t * (Real.log (5 / 6) - Real.log t))
      (Real.log (5 / 6) - 1) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).fun_mul
      (by simpa using (Real.hasDerivAt_log one_ne_zero).const_sub (Real.log (5 / 6)) :
        HasDerivAt (fun t : ℝ ↦ Real.log (5 / 6) - Real.log t) (-1) 1)).congr_deriv
      (by simp [Real.log_one]; ring)
  have htan_der : HasDerivAt (polyPTan 1 0 2 1 (5 / 6))
      ((15 / 4) * Real.log (5 / 6) + 5 / 2) 1 :=
    (((((ht_mul_log.const_mul (15 / 4)).fun_add ((hasDerivAt_pow 2 1).const_mul 5)).fun_sub
      ((hasDerivAt_id' 1).const_mul (15 / 4))).sub_const (1 / 2)).congr_of_eventuallyEq
      htan_ev).congr_deriv (by ring)
  refine ⟨hel, ⟨polyStoredEnergy 1 0 2 1, isHyperelasticWith_poly hadm⟩, hyb, hcbs,
    (satisfiesCBSWith_pos_iff_deriv (hel.contDiffOn_pRad.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
      (by rw [hyb]; norm_num)).1 hcbs 1 zero_lt_one, ?_⟩
  rw [hyb, mul_one, partialDelta_polyPRad one_ne_zero (by norm_num) zero_lt_one,
    partialEta_eq_of_hasDerivAt htan_der]
  norm_num only
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 / 5 by norm_num),
    show Real.log (5 / 6 : ℝ) = -Real.log (6 / 5) by rw [← Real.log_inv, inv_div]]

/-- Boundary limit `polytropicFluidPRad κ γ δ η → -polytropicFluidRefPressure κ γ` (line 1192). -/
theorem tendsto_polytropicFluidPRad_zero (κ : ℝ) {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    Tendsto (fun δ ↦ polytropicFluidPRad κ γ δ η) (𝓝[>] 0)
      (𝓝 (-polytropicFluidRefPressure κ γ)) := by
  have h0 : Tendsto (fun δ : ℝ ↦ δ ^ γ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using
      ((Real.continuous_rpow_const hγ.le).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [show -polytropicFluidRefPressure κ γ = (κ / γ) * ((0 : ℝ) - 1) by
    rw [polytropicFluidRefPressure_def]; ring]
  simpa only [polytropicFluidPRad_def, polytropicFluidPressure_def] using
    (h0.sub_const 1).const_mul (κ / γ)

/-- Remark (line 1192): polytropic fluids satisfy `SatisfiesCBSWith` with `y_b = 0`. -/
theorem satisfiesCBSWith_polytropicFluid (κ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    SatisfiesCBSWith (polytropicFluidPRad κ γ) 0 :=
  Or.inr ⟨rfl, -polytropicFluidRefPressure κ γ, fun η _ ↦ tendsto_polytropicFluidPRad_zero κ hγ η⟩

/-- Polytropic fluids satisfy the CBS condition for all `γ > 0`. -/
theorem satisfiesCBS_polytropicFluid (κ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    SatisfiesCBS (polytropicFluidPRad κ γ) :=
  (satisfiesCBSWith_polytropicFluid κ hγ).satisfiesCBS

/-- Homologous boundary shear constancy remark (lines 1169–1173): for `w(t) > 0`,
`δ(t, R) / η(t, R) = δ₀(Z) / η₀(Z)` under `δ = w⁻³ δ₀(·/w)`, `η = w⁻³ η₀(·/w)`, `R = Z w`. -/
theorem homologous_boundaryShear_const {w δ₀ η₀ R : ℝ → ℝ} {δ η : ℝ → ℝ → ℝ} {Z t : ℝ}
    (hw : 0 < w t) (hδ : δ t (R t) = (w t ^ 3)⁻¹ * δ₀ (R t / w t))
    (hη : η t (R t) = (w t ^ 3)⁻¹ * η₀ (R t / w t)) (hR : R t = Z * w t) :
    δ t (R t) / η t (R t) = δ₀ Z / η₀ Z := by
  rw [hδ, hη, hR, mul_div_cancel_right₀ Z hw.ne',
    mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 3 hw.ne'))]

end Papers.arxiv_2104_11126
