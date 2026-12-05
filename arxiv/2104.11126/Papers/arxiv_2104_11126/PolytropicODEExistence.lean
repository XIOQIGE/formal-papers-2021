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


public import Papers.arxiv_2104_11126.PolytropicODE

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Local Existence, Uniqueness, and Maximal Extension for the Polytropic Radial ODE

Banach-contraction local existence, global uniqueness, maximal extension, and the compact-exit
dichotomy for the unified polytropic radial ODE (`\eqref{deltastat}` and `\eqref{deltahom}`) in
Simone Calogero, *On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`, §4.1–§4.2,
Appendix Proposition `\label{teoremone}`).

## Main declarations

* `exists_local_isPolyRadialSol`: local existence of a regular solution near `r = 0`.
* `eqOn_of_isPolyRadialSol`: uniqueness of regular solutions with matching central density
  `\delta_c`.
* `existsUnique_maximalPolyRadialSol`: unique strongly regular maximal solution on `[0, R_max)`.
* `IsMaximalPolyRadialSol.compact_exit`: finite-radius compact-exit dichotomy.

## Source correspondence

* `Polytropic_prestressed12.tex` §4.2 (line 1995), Appendix Proposition `\label{teoremone}`
  (first claim: existence and uniqueness of maximal strongly regular solutions).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff unitInterval NNReal

namespace Papers.arxiv_2104_11126

private lemma exists_pos_lt_of_pos_withTop {R : WithTop ℝ} (hR : 0 < R) :
    ∃ r₀ > (0 : ℝ), (r₀ : WithTop ℝ) < R := by
  cases R with
  | top => exact ⟨1, zero_lt_one, WithTop.coe_lt_top 1⟩
  | coe R₀ =>
    have hR₀ : (0 : ℝ) < R₀ := by exact_mod_cast hR
    exact ⟨R₀ / 2, half_pos hR₀, WithTop.coe_lt_coe.mpr (half_lt_self hR₀)⟩

private lemma hasDerivAt_integral_zero_of_continuousOn_Ioo {f : ℝ → ℝ} {a r : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 a)) (hr : r ∈ Set.Ioo 0 a) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hf.mono Set.Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))

private lemma rpow_add_one_eq {x p q : ℝ} (hx : 0 < x) (h : p + 1 = q) : x ^ p * x = x ^ q := by
  rw [← h, Real.rpow_add hx, Real.rpow_one]

/-! ### 4. Local Existence and Uniqueness via Banach Contraction -/

section LocalExistenceUniqueness

private abbrev BCF (r₁ : ℝ) := BoundedContinuousFunction (Set.Icc (0 : ℝ) r₁) ℝ

private def odeDomain : Set (ℝ × ℝ × ℝ) := Set.Ioi 0 ×ˢ (Set.Ioi 0 ×ˢ Set.Ioi 0)

private def odeVF (γ β θ α : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1, polyRadialRHS γ β θ α x.1 x.2.1 x.2.2, -(3 / x.1) * (x.2.2 - x.2.1))

private lemma isOpen_odeDomain : IsOpen odeDomain :=
  isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)

private lemma contDiffOn_odeVF {γ β θ α : ℝ} (hβ : β ≠ 0) :
    ContDiffOn ℝ 1 (odeVF γ β θ α) odeDomain := by
  have hr : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.1) odeDomain := contDiffOn_fst
  have hδ : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.2.1) odeDomain :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hη : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.2.2) odeDomain :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hy : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.2.1 / x.2.2) odeDomain :=
    hδ.div hη fun _ hx ↦ hx.2.2.ne'
  have hH : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ polyH β (x.2.1 / x.2.2)) odeDomain :=
    ((contDiffOn_polyH β).of_le (by simp)).comp hy fun _ hx ↦ div_pos hx.2.1 hx.2.2
  have h2 : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ polyRadialRHS γ β θ α x.1 x.2.1 x.2.2)
      odeDomain :=
    ((hy.rpow_const_of_ne fun _ hx ↦ (div_pos hx.2.1 hx.2.2).ne').mul
      (((((contDiffOn_const.mul hH).div hη fun _ hx ↦ hx.2.2.ne').mul
        (((hη.sub hδ).pow 2).div hr fun _ hx ↦ hx.1.ne'))).sub
        (((((contDiffOn_const.mul hr).mul
          (hη.rpow_const_of_ne fun _ hx ↦ hx.2.2.ne')).mul hδ).mul
          (hη.add contDiffOn_const))))).congr fun x hx ↦
        polyRadialRHS_eq_polyH hβ hx.2.1 hx.2.2
  have h3 : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ -(3 / x.1) * (x.2.2 - x.2.1)) odeDomain :=
    ((contDiffOn_const.div hr fun _ hx ↦ hx.1.ne').neg).mul (hη.sub hδ)
  exact contDiffOn_const.prodMk (h2.prodMk h3)

private lemma locallyLipschitzOn_odeVF {γ β θ α : ℝ} (hβ : β ≠ 0) :
    LocallyLipschitzOn odeDomain (odeVF γ β θ α) := fun x hx ↦ by
  obtain ⟨K, t, ht, hlip⟩ :=
    ((contDiffOn_odeVF hβ).contDiffAt (isOpen_odeDomain.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := by
    rw [interior_Icc]; exact fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt
  have hder : ∀ x ∈ interior (Set.Icc a b), deriv f x = 0 := by
    rw [interior_Icc]; exact fun x hx ↦ (hd x hx).deriv
  exact le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hdiff (fun x hx ↦ (hder x hx).le)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    (monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hdiff (fun x hx ↦ (hder x hx).ge)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

private lemma isLocalForwardODESol_of_isPolyRadialSol {γ β θ α a T : ℝ} {R : WithTop ℝ}
    {δ : ℝ → ℝ} (ha : 0 < a) (hT : 0 ≤ T) (hRT : ((a + T : ℝ) : WithTop ℝ) < R)
    (hsol : IsPolyRadialSol γ β θ α R δ) :
    ODE.IsLocalForwardODESol (odeVF γ β θ α) odeDomain (a, δ a, avgDensityStatic δ a) T
      (fun t ↦ (t + a, δ (t + a), avgDensityStatic δ (t + a))) := by
  refine ⟨hT, by simp, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsO : t + a ∈ staticIntervalOpen R :=
      ⟨by linarith [ht.1], lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by linarith [ht.2])) hRT⟩
    exact ⟨hsO.1, hsol.2.2.2.1 _ (staticIntervalOpen_subset_staticInterval R hsO),
      hsol.avgDensityStatic_pos (staticIntervalOpen_subset_staticInterval R hsO)⟩
  · have hsO : t + a ∈ staticIntervalOpen R :=
      ⟨by linarith [ht.1], lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by linarith [ht.2])) hRT⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := by
      simpa using (hasDerivAt_id' t).add_const a
    have hd1 : HasDerivAt (fun s ↦ δ (s + a))
        (polyRadialRHS γ β θ α (t + a) (δ (t + a)) (avgDensityStatic δ (t + a))) t := by
      simpa [Function.comp_def] using (hsol.2.2.2.2 (t + a) hsO).comp t hlin
    have hd2 : HasDerivAt (fun s ↦ avgDensityStatic δ (s + a))
        (-(3 / (t + a)) * (avgDensityStatic δ (t + a) - δ (t + a))) t := by
      simpa [Function.comp_def] using (hsol.hasDerivAt_avgDensityStatic hsO).comp t hlin
    exact (HasDerivAt.prodMk hlin (HasDerivAt.prodMk hd1 hd2)).hasDerivWithinAt

private lemma integral_mul_eq_sq_mul_unit {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    ∫ s in (0 : ℝ)..r, s * g s = r ^ 2 * ∫ t : I, (t : ℝ) * g (r * t) := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (f := fun t ↦ t * g (r * t))]
  have h := intervalIntegral.integral_comp_mul_left (f := fun s ↦ s * g s) (a := (0 : ℝ)) (b := 1)
    hr.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have h1 : ∫ t in (0 : ℝ)..1, (r * t) * g (r * t) = r * ∫ t in (0 : ℝ)..1, t * g (r * t) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [h1] at h
  have h2 : r * (r * ∫ t in (0 : ℝ)..1, t * g (r * t)) = ∫ s in (0 : ℝ)..r, s * g s := by
    field_simp [hr.ne'] at h; linarith
  rw [← h2]; ring

private def odeC0 (γ θ α δc : ℝ) : ℝ := -(1 / 2) * θ * δc ^ (2 - γ) * (δc + α)

private def odeBox (δc : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-(δc / 2)) (δc / 2) ×ˢ Set.Icc (-(δc / 2)) (δc / 2)

private def clampBox (δc : ℝ) (hδc : 0 < δc) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((Set.projIcc (-(δc / 2)) (δc / 2) (by linarith) p.1 : ℝ),
   (Set.projIcc (-(δc / 2)) (δc / 2) (by linarith) p.2 : ℝ))

private def odeTheta (γ β δc : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((δc + p.1) / (δc + p.2)) ^ (1 - β) *
    (3 * (β - γ) * polyH β ((δc + p.1) / (δc + p.2)) / (δc + p.2))

private def odePsi (γ β θ α δc : ℝ) (p : ℝ × ℝ) : ℝ :=
  -((δc + p.1) / (δc + p.2)) ^ (1 - β) *
    (θ * (δc + p.2) ^ (1 - γ) * (δc + p.1) * (δc + p.2 + α))

private def odeF (γ β θ α δc : ℝ) (hδc : 0 < δc) (r u w : ℝ) : ℝ :=
  let q := clampBox δc hδc (r ^ 2 * u, r ^ 2 * w)
  r ^ 2 * (w - u) ^ 2 * odeTheta γ β δc q + odePsi γ β θ α δc q

private def odeW (r₁ : ℝ) (hr₁ : 0 ≤ r₁) (u : BCF r₁) (s : ℝ) : ℝ :=
  3 * ∫ τ : I, (τ : ℝ) ^ 4 * u (Set.projIcc 0 r₁ hr₁ (s * τ))

private def odeTfn (γ β θ α δc : ℝ) (hδc : 0 < δc) {r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (u : BCF r₁) (s : ℝ) : ℝ :=
  ∫ t : I, (t : ℝ) * odeF γ β θ α δc hδc (s * t) (u (Set.projIcc 0 r₁ hr₁ (s * t)))
    (odeW r₁ hr₁ u (s * t))

private lemma clampBox_of_mem {δc : ℝ} (hδc : 0 < δc) {p : ℝ × ℝ} (hp : p ∈ odeBox δc) :
    clampBox δc hδc p = p := by
  have hle : -(δc / 2) ≤ δc / 2 := by linarith
  simp [clampBox, Set.projIcc_of_mem hle hp.1, Set.projIcc_of_mem hle hp.2]

private lemma contDiffOn_odeTheta_odePsi {γ β θ α δc : ℝ} (hδc : 0 < δc) :
    ContDiffOn ℝ 1 (odeTheta γ β δc) (odeBox δc) ∧
      ContDiffOn ℝ 1 (odePsi γ β θ α δc) (odeBox δc) := by
  have hp1 : ∀ p ∈ odeBox δc, 0 < δc + p.1 := fun p hp ↦ by linarith [hp.1.1]
  have hp2 : ∀ p ∈ odeBox δc, 0 < δc + p.2 := fun p hp ↦ by linarith [hp.2.1]
  have hf1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ δc + p.1) (odeBox δc) :=
    contDiffOn_const.add contDiffOn_fst
  have hf2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ δc + p.2) (odeBox δc) :=
    contDiffOn_const.add contDiffOn_snd
  have hrat : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (δc + p.1) / (δc + p.2)) (odeBox δc) :=
    hf1.div hf2 fun p hp ↦ (hp2 p hp).ne'
  have hrpow : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ((δc + p.1) / (δc + p.2)) ^ (1 - β)) (odeBox δc) :=
    hrat.rpow_const_of_ne fun p hp ↦ (div_pos (hp1 p hp) (hp2 p hp)).ne'
  have hH : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ polyH β ((δc + p.1) / (δc + p.2))) (odeBox δc) :=
    ((contDiffOn_polyH β).of_le (by simp)).comp hrat fun p hp ↦ div_pos (hp1 p hp) (hp2 p hp)
  exact ⟨hrpow.mul ((contDiffOn_const.mul hH).div hf2 fun p hp ↦ (hp2 p hp).ne'),
    hrpow.neg.mul (((contDiffOn_const.mul
      (hf2.rpow_const_of_ne fun p hp ↦ (hp2 p hp).ne')).mul hf1).mul
      (hf2.add contDiffOn_const))⟩

private lemma odePsi_zero {γ β θ α δc : ℝ} (hδc : 0 < δc) :
    odePsi γ β θ α δc (0, 0) = 2 * odeC0 γ θ α δc := by
  simp only [odePsi, odeC0, add_zero, div_self hδc.ne', Real.one_rpow, neg_mul, one_mul]
  rw [show θ * δc ^ (1 - γ) * δc * (δc + α) = θ * (δc ^ (1 - γ) * δc) * (δc + α) by ring,
    rpow_add_one_eq hδc (by ring : 1 - γ + 1 = 2 - γ)]; ring

private lemma integral_unit_pow4 : ∫ τ : I, (τ : ℝ) ^ 4 = 1 / 5 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (f := fun τ : ℝ ↦ τ ^ 4), integral_pow]
  norm_num

private lemma integral_unit_id : ∫ t : I, (t : ℝ) = 1 / 2 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (f := fun t : ℝ ↦ t)]
  simp [integral_id]

private lemma continuous_odeW {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (u : BCF r₁) :
    Continuous (odeW r₁ hr₁ u) := by
  have hg : Integrable (fun τ : I ↦ (3 : ℝ) * (τ : ℝ) ^ 4) (volume : Measure I) :=
    (continuous_const.mul (continuous_subtype_val.pow 4)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF : Continuous (fun p : ℝ × ℝ ↦ u (Set.projIcc 0 r₁ hr₁ (p.1 * p.2))) :=
    u.continuous.comp (continuous_projIcc.comp (continuous_fst.mul continuous_snd))
  refine (continuous_iff_continuousAt.mpr fun s ↦ TauCeti.continuousAt_integral_smul_of_continuousOn
    hg continuous_subtype_val isOpen_univ hF.continuousOn fun _ ↦ trivial).congr fun s ↦ ?_
  simp only [odeW, smul_eq_mul, ← integral_const_mul, mul_assoc]

private lemma continuous_odeF_eval {γ β θ α δc : ℝ} (hδc : 0 < δc) {r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (u : BCF r₁) :
    Continuous fun s ↦ odeF γ β θ α δc hδc s (u (Set.projIcc 0 r₁ hr₁ s)) (odeW r₁ hr₁ u s) := by
  obtain ⟨hΘ, hΨ⟩ := contDiffOn_odeTheta_odePsi (γ := γ) (β := β) (θ := θ) (α := α) hδc
  have hcl : Continuous (clampBox δc hδc) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hmem : ∀ p, clampBox δc hδc p ∈ odeBox δc := fun p ↦
    ⟨(Set.projIcc (-(δc / 2)) (δc / 2) (by linarith) p.1).2,
     (Set.projIcc (-(δc / 2)) (δc / 2) (by linarith) p.2).2⟩
  have hu : Continuous fun s ↦ u (Set.projIcc 0 r₁ hr₁ s) := u.continuous.comp continuous_projIcc
  have hw : Continuous (odeW r₁ hr₁ u) := continuous_odeW hr₁ u
  have hp : Continuous fun s ↦ (s ^ 2 * u (Set.projIcc 0 r₁ hr₁ s), s ^ 2 * odeW r₁ hr₁ u s) :=
    ((continuous_pow 2).mul hu).prodMk ((continuous_pow 2).mul hw)
  exact ((((continuous_pow 2).mul ((hw.sub hu).pow 2)).mul
    ((hΘ.continuousOn.comp_continuous hcl hmem).comp hp)).add
    ((hΨ.continuousOn.comp_continuous hcl hmem).comp hp))

private lemma continuous_odeTfn {γ β θ α δc : ℝ} (hδc : 0 < δc) {r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (u : BCF r₁) : Continuous (odeTfn γ β θ α δc hδc hr₁ u) := by
  have hg : Integrable (fun t : I ↦ (t : ℝ)) (volume : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF := (continuous_odeF_eval (γ := γ) (β := β) (θ := θ) (α := α) hδc hr₁ u).comp
    (continuous_fst.mul continuous_snd)
  exact (continuous_iff_continuousAt.mpr fun s ↦ TauCeti.continuousAt_integral_smul_of_continuousOn
    hg continuous_subtype_val isOpen_univ hF.continuousOn fun _ ↦ trivial).congr fun s ↦ by
      simp [odeTfn]

private def odeT (γ β θ α δc : ℝ) (hδc : 0 < δc) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (u : BCF r₁) : BCF r₁ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun r ↦ odeTfn γ β θ α δc hδc hr₁ u r.1,
      (continuous_odeTfn hδc hr₁ u).comp continuous_subtype_val⟩

private lemma abs_mem_closedBall_le {r₁ c₀ : ℝ} {u : BCF r₁}
    (hu : u ∈ Metric.closedBall (BoundedContinuousFunction.const _ c₀) 1) (x : Set.Icc (0 : ℝ) r₁) :
    |u x| ≤ |c₀| + 1 := by
  have h1 : |u x - c₀| ≤ 1 := by
    simpa [Real.dist_eq] using (BoundedContinuousFunction.dist_coe_le_dist x).trans
      (Metric.mem_closedBall.mp hu)
  calc |u x| = |(u x - c₀) + c₀| := by ring_nf
    _ ≤ |u x - c₀| + |c₀| := abs_add_le _ _
    _ ≤ |c₀| + 1 := by linarith

private lemma abs_odeW_le {r₁ M : ℝ} (hr₁ : 0 ≤ r₁) (hM : 0 ≤ M) {u : BCF r₁}
    (hu : ∀ x, |u x| ≤ M) (s : ℝ) : |odeW r₁ hr₁ u s| ≤ M := by
  have hn : ‖∫ τ : I, (τ : ℝ) ^ 4 * u (Set.projIcc 0 r₁ hr₁ (s * τ))‖ ≤ ∫ τ : I, (τ : ℝ) ^ 4 * M :=
    norm_integral_le_of_norm_le
      (((continuous_subtype_val.pow 4).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun τ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg τ.2.1 4)]
      exact mul_le_mul_of_nonneg_left (hu _) (pow_nonneg τ.2.1 4))
  rw [integral_mul_const, integral_unit_pow4, Real.norm_eq_abs] at hn
  rw [odeW, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith

private lemma abs_odeW_sub_le {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (u v : BCF r₁) (s : ℝ) :
    |odeW r₁ hr₁ u s - odeW r₁ hr₁ v s| ≤ dist u v := by
  have hi : ∀ z : BCF r₁, Integrable (fun τ : I ↦ (τ : ℝ) ^ 4 *
      z (Set.projIcc 0 r₁ hr₁ (s * τ))) (volume : Measure I) := fun z ↦
    ((continuous_subtype_val.pow 4).mul (z.continuous.comp
      (continuous_projIcc.comp (continuous_const.mul continuous_subtype_val))))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : odeW r₁ hr₁ u s - odeW r₁ hr₁ v s = 3 * ∫ τ : I, (τ : ℝ) ^ 4 *
      (u (Set.projIcc 0 r₁ hr₁ (s * τ)) - v (Set.projIcc 0 r₁ hr₁ (s * τ))) := by
    simp only [odeW, ← mul_sub]; congr 1; rw [← integral_sub (hi u) (hi v)]
    congr 1; ext τ; ring
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hn : ‖∫ τ : I, (τ : ℝ) ^ 4 * (u (Set.projIcc 0 r₁ hr₁ (s * τ)) -
      v (Set.projIcc 0 r₁ hr₁ (s * τ)))‖ ≤ ∫ τ : I, (τ : ℝ) ^ 4 * dist u v :=
    norm_integral_le_of_norm_le
      (((continuous_subtype_val.pow 4).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun τ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg τ.2.1 4)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) _) (pow_nonneg τ.2.1 4))
  rw [integral_mul_const, integral_unit_pow4, Real.norm_eq_abs] at hn
  linarith [dist_nonneg (x := u) (y := v)]

private lemma exists_contraction_radius {γ β θ α δc : ℝ} (hδc : 0 < δc) :
    ∃ r₀ > (0 : ℝ), r₀ ≤ 1 ∧ r₀ ^ 2 * (|odeC0 γ θ α δc| + 1) ≤ δc / 2 ∧
      ∀ {r₁ : ℝ} (hr₁ : 0 < r₁), r₁ ≤ r₀ →
        let K : Set (BCF r₁) :=
          Metric.closedBall (BoundedContinuousFunction.const _ (odeC0 γ θ α δc)) 1
        MapsTo (odeT γ β θ α δc hδc hr₁.le) K K ∧
          ∀ hmaps : MapsTo (odeT γ β θ α δc hδc hr₁.le) K K,
            ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict (odeT γ β θ α δc hδc hr₁.le) K K) := by
  let c₀ : ℝ := odeC0 γ θ α δc
  let M₀ : ℝ := |c₀| + 1
  have hM₀ : 1 ≤ M₀ := by dsimp [M₀]; linarith [abs_nonneg c₀]
  have hP_comp : IsCompact (odeBox δc) := isCompact_Icc.prod isCompact_Icc
  have hP_conv : Convex ℝ (odeBox δc) := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨hΘ, hΨ⟩ := contDiffOn_odeTheta_odePsi (γ := γ) (β := β) (θ := θ) (α := α) hδc
  obtain ⟨CΘ', hCΘ'⟩ := hP_comp.exists_bound_of_continuousOn hΘ.continuousOn
  let CΘ : ℝ := max CΘ' 0
  have hΘ_bdd : ∀ p ∈ odeBox δc, |odeTheta γ β δc p| ≤ CΘ := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hCΘ' p hp).trans (le_max_left _ _)
  obtain ⟨LΘ, hLΘ⟩ := hΘ.exists_lipschitzOnWith one_ne_zero hP_conv hP_comp
  obtain ⟨LΨ, hLΨ⟩ := hΨ.exists_lipschitzOnWith one_ne_zero hP_conv hP_comp
  let D : ℝ := max 1 (max (2 * M₀ / δc)
    (max (4 * M₀ ^ 2 * CΘ + (LΨ : ℝ) * M₀)
      (8 * M₀ * CΘ + 4 * M₀ ^ 2 * (LΘ : ℝ) + (LΨ : ℝ))))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := by linarith
  let r₀ : ℝ := 1 / D
  have hr₀_pos : 0 < r₀ := div_pos one_pos hDpos
  have hr₀_le1 : r₀ ≤ 1 := div_le_one_of_le₀ hD1 hDpos.le
  have hr₀_sq : r₀ ^ 2 ≤ 1 / D := by
    have : r₀ ^ 2 = r₀ * r₀ := sq r₀; nlinarith [show r₀ = 1 / D from rfl]
  have hr₀_box : r₀ ^ 2 * M₀ ≤ δc / 2 := by
    have hD_δc : 2 * M₀ / δc ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hδc] at hD_δc
    have h1 : 1 / D * M₀ ≤ δc / 2 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hDpos]; linarith
    exact (mul_le_mul_of_nonneg_right hr₀_sq (by linarith)).trans h1
  refine ⟨r₀, hr₀_pos, hr₀_le1, hr₀_box, fun {r₁} hr₁ hr₁_le ↦ ?_⟩
  let K : Set (BCF r₁) := Metric.closedBall (BoundedContinuousFunction.const _ c₀) 1
  have hr₁_sq : r₁ ^ 2 ≤ 1 / D := (sq_le_sq' (by linarith) hr₁_le).trans hr₀_sq
  have hbox_mem : ∀ {s a b : ℝ}, 0 ≤ s → s ≤ r₁ → |a| ≤ M₀ → |b| ≤ M₀ →
      (s ^ 2 * a, s ^ 2 * b) ∈ odeBox δc := fun {s a b} hs0 hsr ha hb ↦ by
    have hsq : s ^ 2 * M₀ ≤ δc / 2 :=
      (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (hsr.trans hr₁_le))
        (by linarith)).trans hr₀_box
    exact ⟨abs_le.mp (by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; exact
      (mul_le_mul_of_nonneg_left ha (sq_nonneg s)).trans hsq),
      abs_le.mp (by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; exact
      (mul_le_mul_of_nonneg_left hb (sq_nonneg s)).trans hsq)⟩
  have hint_z : ∀ (z : BCF r₁) (r : ℝ), Integrable (fun t : I ↦ (t : ℝ) *
      odeF γ β θ α δc hδc (r * t) (z (Set.projIcc 0 r₁ hr₁.le (r * t)))
        (odeW r₁ hr₁.le z (r * t))) (volume : Measure I) := fun z r ↦
    (continuous_subtype_val.mul ((continuous_odeF_eval hδc hr₁.le z).comp
      (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmaps : MapsTo (odeT γ β θ α δc hδc hr₁.le) K K := by
    intro u hu
    rw [Metric.mem_closedBall, BoundedContinuousFunction.dist_le zero_le_one]; intro r
    have hdiff : odeT γ β θ α δc hδc hr₁.le u r - c₀ = ∫ t : I, (t : ℝ) *
        (odeF γ β θ α δc hδc (r.1 * t) (u (Set.projIcc 0 r₁ hr₁.le (r.1 * t)))
          (odeW r₁ hr₁.le u (r.1 * t)) - 2 * c₀) := by
      change odeTfn γ β θ α δc hδc hr₁.le u r.1 - c₀ = _
      have hc0 : c₀ = ∫ t : I, (t : ℝ) * (2 * c₀) := by
        rw [integral_mul_const, integral_unit_id]; ring
      rw [odeTfn]; nth_rw 1 [hc0]
      rw [← integral_sub (hint_z u r.1)
        ((by fun_prop : Continuous fun t : I ↦ (t : ℝ) * (2 * c₀)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      congr 1; ext t; ring
    rw [Real.dist_eq, BoundedContinuousFunction.const_apply, hdiff]
    have hnorm : ‖∫ t : I, (t : ℝ) * (odeF γ β θ α δc hδc (r.1 * t)
        (u (Set.projIcc 0 r₁ hr₁.le (r.1 * t))) (odeW r₁ hr₁.le u (r.1 * t)) - 2 * c₀)‖ ≤
        ∫ t : I, (t : ℝ) * 1 := by
      refine norm_integral_le_of_norm_le
        ((continuous_subtype_val.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1]
      refine mul_le_mul_of_nonneg_left ?_ t.2.1
      set s := r.1 * t; set ua := u (Set.projIcc 0 r₁ hr₁.le s); set wa := odeW r₁ hr₁.le u s
      have hsr : s ≤ r₁ := (mul_le_of_le_one_right r.2.1 t.2.2).trans r.2.2
      have hsq : s ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by nlinarith [r.2.1, t.2.1]) hsr
      have hua : |ua| ≤ M₀ := abs_mem_closedBall_le hu _
      have hwa : |wa| ≤ M₀ := abs_odeW_le hr₁.le (by linarith) (abs_mem_closedBall_le hu) s
      have hp := hbox_mem (mul_nonneg r.2.1 t.2.1) hsr hua hwa
      have h0p : ((0 : ℝ), (0 : ℝ)) ∈ odeBox δc :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [odeF, clampBox_of_mem hδc hp, ← odePsi_zero (β := β) hδc, add_sub_assoc]
      have hwu : (wa - ua) ^ 2 ≤ 4 * M₀ ^ 2 := by
        have : |wa - ua| ≤ 2 * M₀ := (abs_sub wa ua).trans (by linarith)
        simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (by ring)
      have h1 : |s ^ 2 * (wa - ua) ^ 2 * odeTheta γ β δc (s ^ 2 * ua, s ^ 2 * wa)| ≤
          r₁ ^ 2 * (4 * M₀ ^ 2 * CΘ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_nonneg (sq_nonneg _)]
        calc s ^ 2 * (wa - ua) ^ 2 * |odeTheta γ β δc (s ^ 2 * ua, s ^ 2 * wa)|
            ≤ r₁ ^ 2 * (4 * M₀ ^ 2) * CΘ := by gcongr; exact hΘ_bdd _ hp
          _ = r₁ ^ 2 * (4 * M₀ ^ 2 * CΘ) := by ring
      have h2 : |odePsi γ β θ α δc (s ^ 2 * ua, s ^ 2 * wa) - odePsi γ β θ α δc (0, 0)| ≤
          r₁ ^ 2 * ((LΨ : ℝ) * M₀) := by
        have hl := hLΨ.dist_le_mul _ hp _ h0p; rw [Real.dist_eq, Prod.dist_eq] at hl
        have hd : max (dist (s ^ 2 * ua) 0) (dist (s ^ 2 * wa) 0) ≤ r₁ ^ 2 * M₀ := max_le
          (by rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg s)]; exact
            mul_le_mul hsq hua (abs_nonneg _) (sq_nonneg r₁))
          (by rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg s)]; exact
            mul_le_mul hsq hwa (abs_nonneg _) (sq_nonneg r₁))
        calc _ ≤ (LΨ : ℝ) * (r₁ ^ 2 * M₀) := hl.trans (by gcongr)
          _ = r₁ ^ 2 * ((LΨ : ℝ) * M₀) := by ring
      have hD_self : 4 * M₀ ^ 2 * CΘ + (LΨ : ℝ) * M₀ ≤ D :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc _ ≤ r₁ ^ 2 * (4 * M₀ ^ 2 * CΘ + (LΨ : ℝ) * M₀) :=
            (abs_add_le _ _).trans (by linarith)
        _ ≤ (1 / D) * D := mul_le_mul hr₁_sq hD_self (by positivity) (by positivity)
        _ = 1 := one_div_mul_cancel hDpos.ne'
    rw [integral_mul_const, integral_unit_id, Real.norm_eq_abs] at hnorm; linarith
  refine ⟨hmaps, fun hmaps' ↦ ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩⟩
  change dist (odeT γ β θ α δc hδc hr₁.le u.1) (odeT γ β θ α δc hδc hr₁.le v.1) ≤
    (1 / 2 : ℝ) * dist u.1 v.1
  rw [BoundedContinuousFunction.dist_le (by positivity)]; intro r
  have hdiff : odeT γ β θ α δc hδc hr₁.le u.1 r - odeT γ β θ α δc hδc hr₁.le v.1 r =
      ∫ t : I, (t : ℝ) * (odeF γ β θ α δc hδc (r.1 * t) (u.1 (Set.projIcc 0 r₁ hr₁.le (r.1 * t)))
        (odeW r₁ hr₁.le u.1 (r.1 * t)) - odeF γ β θ α δc hδc (r.1 * t)
        (v.1 (Set.projIcc 0 r₁ hr₁.le (r.1 * t))) (odeW r₁ hr₁.le v.1 (r.1 * t))) := by
    change odeTfn γ β θ α δc hδc hr₁.le u.1 r.1 - odeTfn γ β θ α δc hδc hr₁.le v.1 r.1 = _
    rw [odeTfn, odeTfn, ← integral_sub (hint_z u.1 r.1) (hint_z v.1 r.1)]; congr 1; ext t; ring
  rw [Real.dist_eq, hdiff]
  have hnorm : ‖∫ t : I, (t : ℝ) * (odeF γ β θ α δc hδc (r.1 * t)
      (u.1 (Set.projIcc 0 r₁ hr₁.le (r.1 * t))) (odeW r₁ hr₁.le u.1 (r.1 * t)) -
      odeF γ β θ α δc hδc (r.1 * t)
      (v.1 (Set.projIcc 0 r₁ hr₁.le (r.1 * t))) (odeW r₁ hr₁.le v.1 (r.1 * t)))‖ ≤
      ∫ t : I, (t : ℝ) * dist u.1 v.1 := by
    refine norm_integral_le_of_norm_le
      ((continuous_subtype_val.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1]
    refine mul_le_mul_of_nonneg_left ?_ t.2.1
    set s := r.1 * t; set u1 := u.1 (Set.projIcc 0 r₁ hr₁.le s)
    set u2 := v.1 (Set.projIcc 0 r₁ hr₁.le s); set w1 := odeW r₁ hr₁.le u.1 s
    set w2 := odeW r₁ hr₁.le v.1 s; set d := dist u.1 v.1
    have hsr : s ≤ r₁ := (mul_le_of_le_one_right r.2.1 t.2.2).trans r.2.2
    have hsq : s ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by nlinarith [r.2.1, t.2.1]) hsr
    have hu1 := abs_mem_closedBall_le u.2 (Set.projIcc 0 r₁ hr₁.le s)
    have hu2 := abs_mem_closedBall_le v.2 (Set.projIcc 0 r₁ hr₁.le s)
    have hw1 := abs_odeW_le hr₁.le (by linarith) (abs_mem_closedBall_le u.2) s
    have hw2 := abs_odeW_le hr₁.le (by linarith) (abs_mem_closedBall_le v.2) s
    have hp1 := hbox_mem (mul_nonneg r.2.1 t.2.1) hsr hu1 hw1
    have hp2 := hbox_mem (mul_nonneg r.2.1 t.2.1) hsr hu2 hw2
    have hdu : |u1 - u2| ≤ d := by
      simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := u.1) (g := v.1) _
    have hdw : |w1 - w2| ≤ d := abs_odeW_sub_le hr₁.le u.1 v.1 s
    have hpdist : dist (s ^ 2 * u1, s ^ 2 * w1) (s ^ 2 * u2, s ^ 2 * w2) ≤ r₁ ^ 2 * d := by
      rw [Prod.dist_eq]; refine max_le ?_ ?_
      · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact mul_le_mul hsq hdu (abs_nonneg _) (sq_nonneg r₁)
      · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact mul_le_mul hsq hdw (abs_nonneg _) (sq_nonneg r₁)
    rw [odeF, odeF, clampBox_of_mem hδc hp1, clampBox_of_mem hδc hp2]
    have hsq_diff : |(w1 - u1) ^ 2 - (w2 - u2) ^ 2| ≤ 8 * M₀ * d := by
      rw [show (w1 - u1) ^ 2 - (w2 - u2) ^ 2 = ((w1 - u1) + (w2 - u2)) * ((w1 - w2) - (u1 - u2))
        by ring, abs_mul]
      have ha : |(w1 - u1) + (w2 - u2)| ≤ 4 * M₀ :=
        (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans (by linarith))
      have hb : |(w1 - w2) - (u1 - u2)| ≤ 2 * d := (abs_sub _ _).trans (by linarith)
      calc _ ≤ (4 * M₀) * (2 * d) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
        _ = 8 * M₀ * d := by ring
    have hw2u2 : (w2 - u2) ^ 2 ≤ 4 * M₀ ^ 2 := by
      have : |w2 - u2| ≤ 2 * M₀ := (abs_sub w2 u2).trans (by linarith)
      simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (by ring)
    have h1 : |s ^ 2 * (w1 - u1) ^ 2 * odeTheta γ β δc (s ^ 2 * u1, s ^ 2 * w1) -
        s ^ 2 * (w2 - u2) ^ 2 * odeTheta γ β δc (s ^ 2 * u2, s ^ 2 * w2)| ≤
        r₁ ^ 2 * (8 * M₀ * CΘ + 4 * M₀ ^ 2 * (LΘ : ℝ)) * d := by
      rw [show s ^ 2 * (w1 - u1) ^ 2 * odeTheta γ β δc (s ^ 2 * u1, s ^ 2 * w1) -
          s ^ 2 * (w2 - u2) ^ 2 * odeTheta γ β δc (s ^ 2 * u2, s ^ 2 * w2) =
          s ^ 2 * (((w1 - u1) ^ 2 - (w2 - u2) ^ 2) * odeTheta γ β δc (s ^ 2 * u1, s ^ 2 * w1) +
            (w2 - u2) ^ 2 * (odeTheta γ β δc (s ^ 2 * u1, s ^ 2 * w1) -
              odeTheta γ β δc (s ^ 2 * u2, s ^ 2 * w2))) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg s)]
      have htA : |((w1 - u1) ^ 2 - (w2 - u2) ^ 2) * odeTheta γ β δc (s ^ 2 * u1, s ^ 2 * w1)| ≤
          8 * M₀ * CΘ * d := by
        rw [abs_mul]
        calc _ ≤ (8 * M₀ * d) * CΘ :=
            mul_le_mul hsq_diff (hΘ_bdd _ hp1) (abs_nonneg _) (by positivity)
          _ = 8 * M₀ * CΘ * d := by ring
      have htB : |(w2 - u2) ^ 2 * (odeTheta γ β δc (s ^ 2 * u1, s ^ 2 * w1) -
          odeTheta γ β δc (s ^ 2 * u2, s ^ 2 * w2))| ≤ 4 * M₀ ^ 2 * (LΘ : ℝ) * d := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hlΘ := (hLΘ.dist_le_mul _ hp1 _ hp2).trans
          (mul_le_mul_of_nonneg_left hpdist (NNReal.coe_nonneg LΘ))
        rw [Real.dist_eq] at hlΘ
        have hr1 : r₁ ^ 2 * d ≤ d := by
          have : r₁ ^ 2 ≤ 1 := by have := hr₁_le.trans hr₀_le1; nlinarith
          nlinarith [dist_nonneg (x := u.1) (y := v.1)]
        calc _ ≤ (4 * M₀ ^ 2) * ((LΘ : ℝ) * d) :=
            mul_le_mul hw2u2 (hlΘ.trans (mul_le_mul_of_nonneg_left hr1 (NNReal.coe_nonneg LΘ)))
              (abs_nonneg _) (by positivity)
          _ = 4 * M₀ ^ 2 * (LΘ : ℝ) * d := by ring
      calc _ ≤ r₁ ^ 2 * (8 * M₀ * CΘ * d + 4 * M₀ ^ 2 * (LΘ : ℝ) * d) :=
            mul_le_mul hsq ((abs_add_le _ _).trans (add_le_add htA htB))
              (abs_nonneg _) (sq_nonneg r₁)
        _ = r₁ ^ 2 * (8 * M₀ * CΘ + 4 * M₀ ^ 2 * (LΘ : ℝ)) * d := by ring
    have h2 : |odePsi γ β θ α δc (s ^ 2 * u1, s ^ 2 * w1) -
        odePsi γ β θ α δc (s ^ 2 * u2, s ^ 2 * w2)| ≤ r₁ ^ 2 * (LΨ : ℝ) * d := by
      have hlΨ := (hLΨ.dist_le_mul _ hp1 _ hp2).trans
        (mul_le_mul_of_nonneg_left hpdist (NNReal.coe_nonneg LΨ))
      rw [Real.dist_eq] at hlΨ; linarith
    have hD_lip : 8 * M₀ * CΘ + 4 * M₀ ^ 2 * (LΘ : ℝ) + (LΨ : ℝ) ≤ D :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc _ ≤ |s ^ 2 * (w1 - u1) ^ 2 * odeTheta γ β δc (s ^ 2 * u1, s ^ 2 * w1) -
          s ^ 2 * (w2 - u2) ^ 2 * odeTheta γ β δc (s ^ 2 * u2, s ^ 2 * w2)| +
          |odePsi γ β θ α δc (s ^ 2 * u1, s ^ 2 * w1) -
          odePsi γ β θ α δc (s ^ 2 * u2, s ^ 2 * w2)| := by
            rw [show ∀ a b c e : ℝ, a + b - (c + e) = (a - c) + (b - e) by intros; ring]
            exact abs_add_le _ _
      _ ≤ r₁ ^ 2 * (8 * M₀ * CΘ + 4 * M₀ ^ 2 * (LΘ : ℝ) + (LΨ : ℝ)) * d := by linarith
      _ ≤ (1 / D) * D * d := by gcongr
      _ = d := by rw [one_div_mul_cancel hDpos.ne', one_mul]
  rw [integral_mul_const, integral_unit_id, Real.norm_eq_abs] at hnorm; linarith

private lemma odeF_eq_polyRadialRHS {γ β θ α δc r u w : ℝ} (hβ : β ≠ 0) (hδc : 0 < δc)
    (hr : 0 < r) (hp : (r ^ 2 * u, r ^ 2 * w) ∈ odeBox δc) :
    r * odeF γ β θ α δc hδc r u w =
      polyRadialRHS γ β θ α r (δc + r ^ 2 * u) (δc + r ^ 2 * w) := by
  have hδp : 0 < δc + r ^ 2 * u := by linarith [hp.1.1]
  have hηp : 0 < δc + r ^ 2 * w := by linarith [hp.2.1]
  rw [odeF, clampBox_of_mem hδc hp, odeTheta, odePsi, polyRadialRHS_eq_polyH hβ hδp hηp]
  have hsq : ((δc + r ^ 2 * w) - (δc + r ^ 2 * u)) ^ 2 / r = r ^ 3 * (w - u) ^ 2 := by
    field_simp [hr.ne']; ring
  rw [hsq]; ring

private lemma avgDensityStatic_quad {r₁ δc : ℝ} (hr₁ : 0 ≤ r₁) (u : BCF r₁) {r : ℝ} (hr : 0 ≤ r) :
    avgDensityStatic (fun s ↦ δc + s ^ 2 * u (Set.projIcc 0 r₁ hr₁ s)) r =
      δc + r ^ 2 * odeW r₁ hr₁ u r := by
  rw [avgDensityStatic_eq_unit_integral _ hr, odeW,
    ← TauCeti.intervalIntegral_eq_integral_unitInterval
      (f := fun τ : ℝ ↦ τ ^ 4 * u (Set.projIcc 0 r₁ hr₁ (r * τ)))]
  have hc1 : ContinuousOn (fun τ : ℝ ↦ δc * τ ^ 2) (Set.Icc 0 1) := by fun_prop
  have hc2 : ContinuousOn (fun τ : ℝ ↦ r ^ 2 * (τ ^ 4 * u (Set.projIcc 0 r₁ hr₁ (r * τ))))
      (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_id.pow 4).mul
      (u.continuous.comp (continuous_projIcc.comp
        (continuous_const.mul continuous_id))).continuousOn)
  have hrew : ∫ τ in (0 : ℝ)..1, (δc + (r * τ) ^ 2 * u (Set.projIcc 0 r₁ hr₁ (r * τ))) * τ ^ 2 =
      (∫ τ in (0 : ℝ)..1, δc * τ ^ 2) +
        r ^ 2 * ∫ τ in (0 : ℝ)..1, τ ^ 4 * u (Set.projIcc 0 r₁ hr₁ (r * τ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hc1.intervalIntegrable_of_Icc zero_le_one) (hc2.intervalIntegrable_of_Icc zero_le_one)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

private lemma mem_odeBox_of_mem_ball {γ θ α δc r₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₀)
    (hr₀_box : r₀ ^ 2 * (|odeC0 γ θ α δc| + 1) ≤ δc / 2) {u : BCF r₁}
    (hu : u ∈ Metric.closedBall (BoundedContinuousFunction.const _ (odeC0 γ θ α δc)) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) r₁) :
    (s ^ 2 * u (Set.projIcc 0 r₁ hr₁ s), s ^ 2 * odeW r₁ hr₁ u s) ∈ odeBox δc := by
  have hsq : s ^ 2 * (|odeC0 γ θ α δc| + 1) ≤ δc / 2 :=
    (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hs.1]) (hs.2.trans hle))
      (by positivity)).trans hr₀_box
  exact ⟨abs_le.mp (by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; exact
    (mul_le_mul_of_nonneg_left (abs_mem_closedBall_le hu _) (sq_nonneg s)).trans hsq),
    abs_le.mp (by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; exact
    (mul_le_mul_of_nonneg_left (abs_odeW_le hr₁ (by positivity)
      (abs_mem_closedBall_le hu) s) (sq_nonneg s)).trans hsq)⟩

/-- Local existence of a strongly regular polytropic radial solution for any `γ, θ, α ∈ ℝ`,
`β ≠ 0`, and `δc > 0`. -/
theorem exists_local_isPolyRadialSol {γ β θ α δc : ℝ} (hβ : β ≠ 0) (hδc : 0 < δc) :
    ∃ r₀ > (0 : ℝ), ∃ δ : ℝ → ℝ,
      IsStronglyRegularPolyRadialSol γ β θ α (r₀ : WithTop ℝ) δ ∧ δ 0 = δc := by
  obtain ⟨r₀, hr₀, _, hr₀_box, hcontr⟩ := exists_contraction_radius (γ := γ) (β := β) (θ := θ)
    (α := α) hδc
  obtain ⟨hmaps, hcw⟩ := hcontr hr₀ le_rfl
  let u₀ : BCF r₀ := BoundedContinuousFunction.const _ (odeC0 γ θ α δc)
  obtain ⟨u, huK, hfix, _, _⟩ :=
    (hcw hmaps).exists_fixedPoint' Metric.isClosed_closedBall.isComplete
      hmaps (x := u₀) (Metric.mem_closedBall_self zero_le_one) (edist_ne_top _ _)
  let δ : ℝ → ℝ := fun r ↦ δc + r ^ 2 * u (Set.projIcc 0 r₀ hr₀.le r)
  let g : ℝ → ℝ := fun s ↦ s * odeF γ β θ α δc hδc s (u (Set.projIcc 0 r₀ hr₀.le s))
    (odeW r₀ hr₀.le u s)
  have hg_cont : Continuous g := continuous_id.mul (continuous_odeF_eval hδc hr₀.le u)
  have hδ_int : ∀ r ∈ Set.Ioo (0 : ℝ) r₀, δ r = δc + ∫ s in (0 : ℝ)..r, g s := fun r hr ↦ by
    have hfix_r := congrArg (fun f : BCF r₀ ↦ f ⟨r, ⟨hr.1.le, hr.2.le⟩⟩) hfix
    rw [integral_mul_eq_sq_mul_unit hr.1]
    dsimp only [δ]; rw [Set.projIcc_of_mem _ ⟨hr.1.le, hr.2.le⟩, ← hfix_r]; rfl
  have hderiv_g : ∀ r ∈ staticIntervalOpen (r₀ : WithTop ℝ), HasDerivAt δ (g r) r := fun r hr ↦ by
    rw [staticIntervalOpen_coe] at hr
    have hF : HasDerivAt (fun x ↦ δc + ∫ s in (0 : ℝ)..x, g s) (g r) r := by
      simpa using (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add δc
    exact hF.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) hδ_int)
  have hsol : IsPolyRadialSol γ β θ α (r₀ : WithTop ℝ) δ := by
    refine ⟨WithTop.coe_pos.mpr hr₀,
      (continuous_const.add
        ((continuous_pow 2).mul (u.continuous.comp continuous_projIcc))).continuousOn,
      (contDiffOn_one_iff_derivWithin (isOpen_staticIntervalOpen _).uniqueDiffOn).mpr
        ⟨fun r hr ↦ (hderiv_g r hr).differentiableAt.differentiableWithinAt,
          hg_cont.continuousOn.congr fun r hr ↦ by
            rw [derivWithin_of_isOpen (isOpen_staticIntervalOpen _) hr, (hderiv_g r hr).deriv]⟩,
      fun r hr ↦ by
        rw [staticInterval_coe] at hr
        linarith [(mem_odeBox_of_mem_ball hr₀.le le_rfl hr₀_box huK ⟨hr.1, hr.2.le⟩).1.1],
      fun r hr ↦ ?_⟩
    rw [staticIntervalOpen_coe] at hr
    refine (hderiv_g r (by simpa using hr)).congr_deriv ?_
    rw [avgDensityStatic_quad hr₀.le u hr.1.le]
    exact odeF_eq_polyRadialRHS hβ hδc hr.1
      (mem_odeBox_of_mem_ball hr₀.le le_rfl hr₀_box huK ⟨hr.1.le, hr.2.le⟩)
  exact ⟨r₀, hr₀, δ, (hsol.stronglyRegular_and_secondDeriv hβ).1, by simp [δ]⟩

/-- Uniqueness of regular polytropic radial solutions on `staticInterval (min R₁ R₂)`. -/
theorem eqOn_of_isPolyRadialSol {γ β θ α δc : ℝ} {R₁ R₂ : WithTop ℝ} {δ₁ δ₂ : ℝ → ℝ}
    (hβ : β ≠ 0) (h₁ : IsPolyRadialSol γ β θ α R₁ δ₁) (h₂ : IsPolyRadialSol γ β θ α R₂ δ₂)
    (h₀₁ : δ₁ 0 = δc) (h₀₂ : δ₂ 0 = δc) :
    Set.EqOn δ₁ δ₂ (staticInterval (min R₁ R₂)) := by
  have hδc : 0 < δc := h₀₁ ▸ h₁.pos_zero
  let R : WithTop ℝ := min R₁ R₂
  have hR_pos : 0 < R := lt_min h₁.1 h₂.1
  have hsol₁ : IsPolyRadialSol γ β θ α R δ₁ := h₁.mono hR_pos (min_le_left _ _)
  have hsol₂ : IsPolyRadialSol γ β θ α R δ₂ := h₂.mono hR_pos (min_le_right _ _)
  let c₀ : ℝ := odeC0 γ θ α δc
  obtain ⟨r₀, hr₀, _, hr₀_box, hcontr⟩ := exists_contraction_radius (γ := γ) (β := β) (θ := θ)
    (α := α) hδc
  have ht1 : Tendsto (fun r ↦ (δ₁ r - δc) / r ^ 2) (𝓝[>] 0) (𝓝 c₀) := by
    simpa [c₀, odeC0, h₀₁] using (hsol₁.stronglyRegular_and_secondDeriv hβ).2.2.2.1
  have ht2 : Tendsto (fun r ↦ (δ₂ r - δc) / r ^ 2) (𝓝[>] 0) (𝓝 c₀) := by
    simpa [c₀, odeC0, h₀₂] using (hsol₂.stronglyRegular_and_secondDeriv hβ).2.2.2.1
  obtain ⟨d₁, hd₁, hcl₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht1 1 zero_lt_one
  obtain ⟨d₂, hd₂, hcl₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht2 1 zero_lt_one
  obtain ⟨rₐ, hrₐ, hrₐR⟩ := exists_pos_lt_of_pos_withTop hR_pos
  let r₁ : ℝ := min r₀ (min rₐ (min (d₁ / 2) (d₂ / 2)))
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (lt_min hrₐ (lt_min (half_pos hd₁) (half_pos hd₂)))
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁R : (r₁ : WithTop ℝ) < R :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr ((min_le_right _ _).trans (min_le_left _ _))) hrₐR
  have mkU : ∀ (δ : ℝ → ℝ), IsPolyRadialSol γ β θ α R δ → δ 0 = δc →
      (∀ r ∈ Set.Ioo (0 : ℝ) r₁, |(δ r - δc) / r ^ 2 - c₀| ≤ 1) →
      (Tendsto (fun r ↦ (δ r - δc) / r ^ 2) (𝓝[>] 0) (𝓝 c₀)) →
      ∃ U : BCF r₁, (∀ r : Set.Icc (0 : ℝ) r₁, δ r.1 = δc + r.1 ^ 2 * U r) ∧
        U ∈ Metric.closedBall (BoundedContinuousFunction.const _ c₀) 1 ∧
        Function.IsFixedPt (odeT γ β θ α δc hδc hr₁_pos.le) U := by
    intro δ hsol h0 hbd ht
    let u : ℝ → ℝ := fun r ↦ if r = 0 then c₀ else (δ r - δc) / r ^ 2
    have hu_cont : ContinuousOn u (Set.Icc 0 r₁) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hrpos
      · refine (continuousWithinAt_zero_of_tendsto_nhdsGT (R := ((r₁ + 1 : ℝ) : WithTop ℝ))
          (by
            have heq : u =ᶠ[𝓝[>] 0] fun s ↦ (δ s - δc) / s ^ 2 :=
              eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by simp [u, hs.ne']
            simpa [u] using ht.congr' heq.symm)).mono fun s hs ↦ by
          rw [staticInterval_coe]; exact ⟨hs.1, lt_of_le_of_lt hs.2 (lt_add_one r₁)⟩
      · have hδc' : ContinuousOn δ (Set.Icc 0 r₁) := hsol.2.1.mono fun s hs ↦
          ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hr₁R⟩
        refine (((hδc' r hr).sub (continuousWithinAt_const (b := δc))).div
          (continuousWithinAt_id.pow 2) (pow_ne_zero 2 hrpos.ne')).congr_of_eventuallyEq
          ?_ (by simp [u, hrpos.ne'])
        exact Filter.mem_of_superset (nhdsWithin_le_nhds (Ioi_mem_nhds hrpos)) fun s (hs : 0 < s) ↦
          by simp [u, hs.ne']
    let U : BCF r₁ := BoundedContinuousFunction.mkOfCompact ⟨fun r ↦ u r.1, hu_cont.domRestrict⟩
    have hδU : ∀ r : Set.Icc (0 : ℝ) r₁, δ r.1 = δc + r.1 ^ 2 * U r := fun r ↦ by
      rcases eq_or_lt_of_le r.2.1 with h0r | hrp
      · change δ r.1 = δc + r.1 ^ 2 * u r.1; rw [← h0r, h0]; ring
      · change δ r.1 = δc + r.1 ^ 2 * u r.1; simp only [u, hrp.ne', ↓reduceIte]
        field_simp [hrp.ne']; ring
    have hUK : U ∈ Metric.closedBall (BoundedContinuousFunction.const _ c₀) 1 := by
      rw [Metric.mem_closedBall, BoundedContinuousFunction.dist_le zero_le_one]
      intro r; rw [Real.dist_eq]; change |u r.1 - c₀| ≤ 1
      rcases eq_or_lt_of_le r.2.1 with h0r | hrp
      · simp [u, ← h0r]
      · rcases eq_or_lt_of_le r.2.2 with hr1 | hrlt
        · have hlim : Tendsto (fun s ↦ |u s - c₀|) (𝓝[<] r₁) (𝓝 |u r₁ - c₀|) :=
            ((hu_cont r₁ ⟨hr₁_pos.le, le_rfl⟩).sub continuousWithinAt_const).abs.tendsto.mono_left
              (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
                (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₁_pos) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)))
          have := le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₁_pos) fun s hs ↦
            by simpa [u, hs.1.ne'] using hbd s hs)
          simpa [hr1] using this
        · simpa [u, hrp.ne'] using hbd r.1 ⟨hrp, hrlt⟩
    have hfix : odeT γ β θ α δc hδc hr₁_pos.le U = U := by
      ext r; change odeTfn γ β θ α δc hδc hr₁_pos.le U r.1 = U r
      rcases eq_or_lt_of_le r.2.1 with h0r | hrp
      · have hr0 : r.1 = 0 := h0r.symm
        have hcl0 : clampBox δc hδc (0, 0) = (0, 0) :=
          clampBox_of_mem hδc ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [hr0, odeTfn]
        have : ∀ t : I, (t : ℝ) * odeF γ β θ α δc hδc (0 * t)
            (U (Set.projIcc 0 r₁ hr₁_pos.le (0 * t))) (odeW r₁ hr₁_pos.le U (0 * t)) =
            (t : ℝ) * (2 * c₀) := fun t ↦ by
          simp only [zero_mul, odeF, zero_pow two_ne_zero, hcl0, zero_add, odePsi_zero hδc, c₀]
        simp_rw [this]; rw [integral_mul_const, integral_unit_id]
        change 1 / 2 * (2 * c₀) = u r.1; rw [hr0]; simp [u]
      · let g : ℝ → ℝ := fun s ↦ s * odeF γ β θ α δc hδc s (U (Set.projIcc 0 r₁ hr₁_pos.le s))
          (odeW r₁ hr₁_pos.le U s)
        have hg_cont : Continuous g := continuous_id.mul (continuous_odeF_eval hδc hr₁_pos.le U)
        let φ : ℝ → ℝ := fun s ↦ δ s - δc - ∫ x in (0 : ℝ)..s, g x
        have hφ_cont : ContinuousOn φ (Set.Icc 0 r.1) := by
          have hδc' : ContinuousOn δ (Set.Icc 0 r.1) := hsol.2.1.mono fun s hs ↦
            ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hs.2.trans r.2.2)) hr₁R⟩
          have hIc : ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..s, g x) (Set.Icc 0 r.1) :=
            Set.uIcc_of_le hrp.le ▸ intervalIntegral.continuousOn_primitive_interval (μ := volume)
              (by rw [Set.uIcc_of_le hrp.le]; exact hg_cont.continuousOn.integrableOn_Icc)
          exact (hδc'.sub continuousOn_const).sub hIc
        have hφ_der : ∀ s ∈ Set.Ioo 0 r.1, HasDerivAt φ 0 s := fun s hs ↦ by
          have hsIcc : s ∈ Set.Icc 0 r₁ := ⟨hs.1.le, hs.2.le.trans r.2.2⟩
          have hsO : s ∈ staticIntervalOpen R :=
            ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hsIcc.2) hr₁R⟩
          have hδ_eq : δ s = δc + s ^ 2 * U (Set.projIcc 0 r₁ hr₁_pos.le s) := by
            simpa [Set.projIcc_of_mem _ hsIcc] using hδU ⟨s, hsIcc⟩
          have hη_eq : avgDensityStatic δ s = δc + s ^ 2 * odeW r₁ hr₁_pos.le U s := by
            have hcongr : Set.EqOn δ (fun x ↦ δc + x ^ 2 * U (Set.projIcc 0 r₁ hr₁_pos.le x))
                (staticInterval (r₁ : WithTop ℝ)) := fun x hx ↦ by
              rw [staticInterval_coe] at hx
              simpa [Set.projIcc_of_mem _ ⟨hx.1, hx.2.le⟩] using hδU ⟨x, ⟨hx.1, hx.2.le⟩⟩
            rw [avgDensityStatic_congr hcongr (by rw [staticInterval_coe]; exact
              ⟨hs.1.le, hs.2.trans_le r.2.2⟩), avgDensityStatic_quad hr₁_pos.le U hs.1.le]
          have hIder : HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, g y) (g s) s :=
            intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
              (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
          refine (((hsol.2.2.2.2 s hsO).sub_const δc).fun_sub hIder).congr_deriv ?_
          rw [hδ_eq, hη_eq, ← odeF_eq_polyRadialRHS hβ hδc hs.1
            (mem_odeBox_of_mem_ball hr₁_pos.le hr₁_le_r₀ hr₀_box hUK hsIcc)]; simp [g]
        have hφ_eq := eq_of_continuousOn_Icc_hasDerivAt_zero hrp.le hφ_cont hφ_der
        have hφ0 : φ 0 = 0 := by simp [φ, h0]
        rw [hφ0] at hφ_eq
        have hint_eq : δ r.1 - δc = r.1 ^ 2 * odeTfn γ β θ α δc hδc hr₁_pos.le U r.1 := by
          rw [sub_eq_zero.mp hφ_eq, integral_mul_eq_sq_mul_unit hrp]; rfl
        have hδr := hδU r
        exact mul_left_cancel₀ (pow_ne_zero 2 hrp.ne') (by linarith)
    exact ⟨U, hδU, hUK, hfix⟩
  have hbd₁ : ∀ r ∈ Set.Ioo (0 : ℝ) r₁, |(δ₁ r - δc) / r ^ 2 - c₀| ≤ 1 := fun r hr ↦ by
    have hd : dist r 0 < d₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans (((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))).trans_lt (half_lt_self hd₁))
    exact (by simpa [Real.dist_eq] using hcl₁ hr.1 hd : |(δ₁ r - δc) / r ^ 2 - c₀| < 1).le
  have hbd₂ : ∀ r ∈ Set.Ioo (0 : ℝ) r₁, |(δ₂ r - δc) / r ^ 2 - c₀| ≤ 1 := fun r hr ↦ by
    have hd : dist r 0 < d₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans (((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))).trans_lt (half_lt_self hd₂))
    exact (by simpa [Real.dist_eq] using hcl₂ hr.1 hd : |(δ₂ r - δc) / r ^ 2 - c₀| < 1).le
  obtain ⟨U₁, hδU₁, hU₁K, hfix₁⟩ := mkU δ₁ hsol₁ h₀₁ hbd₁ ht1
  obtain ⟨U₂, hδU₂, hU₂K, hfix₂⟩ := mkU δ₂ hsol₂ h₀₂ hbd₂ ht2
  obtain ⟨hmaps, hcw⟩ := hcontr hr₁_pos hr₁_le_r₀
  have hU_eq : U₁ = U₂ := congrArg Subtype.val <| (hcw hmaps).fixedPoint_unique'
    (x := ⟨U₁, hU₁K⟩) (y := ⟨U₂, hU₂K⟩) (Subtype.ext hfix₁) (Subtype.ext hfix₂)
  have heq_small : ∀ r ∈ Set.Icc (0 : ℝ) r₁, δ₁ r = δ₂ r := fun r hr ↦ by
    rw [hδU₁ ⟨r, hr⟩, hδU₂ ⟨r, hr⟩, hU_eq]
  have hη_r₁ : avgDensityStatic δ₁ r₁ = avgDensityStatic δ₂ r₁ := by
    rw [avgDensityStatic_of_pos _ hr₁_pos, avgDensityStatic_of_pos _ hr₁_pos]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr₁_pos.le] at hs; rw [heq_small s hs]
  intro r hr
  by_cases hle : r ≤ r₁
  · exact heq_small r ⟨hr.1, hle⟩
  · push Not at hle
    have hT : 0 ≤ r - r₁ := sub_nonneg.mpr hle.le
    have hRT : ((r₁ + (r - r₁) : ℝ) : WithTop ℝ) < R := by rw [add_sub_cancel]; exact hr.2
    have hx₁ := isLocalForwardODESol_of_isPolyRadialSol hr₁_pos hT hRT hsol₁
    have hx₂ := isLocalForwardODESol_of_isPolyRadialSol hr₁_pos hT hRT hsol₂
    rw [← heq_small r₁ ⟨hr₁_pos.le, le_rfl⟩, ← hη_r₁] at hx₂
    have := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1)
      (ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_odeVF hβ) hx₁ hx₂ ⟨hT, le_rfl⟩)
    simpa using this

end LocalExistenceUniqueness

/-! ### 5. Maximal Extension and Compact-Exit Dichotomy -/

section MaximalExtension

private lemma glue_polyRadialSol {γ β θ α r₀ a : ℝ} {T_max : WithTop ℝ}
    {δ_loc : ℝ → ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hβ : β ≠ 0) (ha_pos : 0 < a) (ha_lt : a < r₀)
    (hT_pos : 0 < T_max) (hloc : IsPolyRadialSol γ β θ α (r₀ : WithTop ℝ) δ_loc)
    (hx0 : x 0 = (a, δ_loc a, avgDensityStatic δ_loc a))
    (hx_dom : ∀ t ∈ staticInterval T_max, x t ∈ odeDomain)
    (hx_der : ∀ t ∈ staticInterval T_max,
      HasDerivWithinAt x (odeVF γ β θ α (x t)) (staticInterval T_max) t) :
    let R_max : WithTop ℝ := T_max + (a : WithTop ℝ)
    let δ : ℝ → ℝ := fun r ↦ if r ≤ a then δ_loc r else (x (r - a)).2.1
    IsStronglyRegularPolyRadialSol γ β θ α R_max δ ∧ δ 0 = δ_loc 0 ∧
      (∀ t ∈ staticInterval T_max,
        x t = (t + a, δ (t + a), avgDensityStatic δ (t + a))) := by
  let R_max : WithTop ℝ := T_max + (a : WithTop ℝ)
  let δ : ℝ → ℝ := fun r ↦ if r ≤ a then δ_loc r else (x (r - a)).2.1
  have hx_cont : ContinuousOn x (staticInterval T_max) :=
    fun t ht ↦ (hx_der t ht).continuousWithinAt
  have hx_hd_open : ∀ t ∈ staticIntervalOpen T_max, HasDerivAt x (odeVF γ β θ α (x t)) t :=
    fun t ht ↦ (hx_der t (staticIntervalOpen_subset_staticInterval _ ht)).hasDerivAt
      (Filter.mem_of_superset ((isOpen_staticIntervalOpen T_max).mem_nhds ht)
        (staticIntervalOpen_subset_staticInterval T_max))
  have hx1 : ∀ t ∈ staticInterval T_max, (x t).1 = t + a := fun t ht ↦ by
    have hc : ContinuousOn (fun s ↦ (x s).1 - (s + a)) (Set.Icc 0 t) :=
      (continuous_fst.comp_continuousOn (hx_cont.mono (icc_subset_staticInterval ht))).sub
        (continuousOn_id.add continuousOn_const)
    have hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun u ↦ (x u).1 - (u + a)) 0 s := fun s hs ↦ by
      have hsO : s ∈ staticIntervalOpen T_max :=
        ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) ht.2⟩
      have h1 : HasDerivAt (fun u ↦ (x u).1) 1 s :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ (hx_hd_open s hsO)
      have h2 : HasDerivAt (fun u : ℝ ↦ u + a) 1 s := by simpa using (hasDerivAt_id' s).add_const a
      simpa using h1.fun_sub h2
    have h0 := eq_of_continuousOn_Icc_hasDerivAt_zero ht.1 hc hd
    simp only [hx0, zero_add, sub_self] at h0; linarith
  obtain ⟨t₁, ht₁, ht₁T⟩ := exists_pos_lt_of_pos_withTop hT_pos
  let ε : ℝ := min ((r₀ - a) / 2) (t₁ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr ha_lt)) (half_pos ht₁)
  have haε_lt : a + ε < r₀ := by have : ε ≤ (r₀ - a) / 2 := min_le_left _ _; linarith
  have hεT : (ε : WithTop ℝ) < T_max :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ((min_le_right _ _).trans_lt (half_lt_self ht₁))) ht₁T.le
  have hx_eq_loc : Set.EqOn x (fun t ↦ (t + a, δ_loc (t + a), avgDensityStatic δ_loc (t + a)))
      (Set.Icc 0 ε) :=
    ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_odeVF hβ)
      ⟨hε_pos.le, hx0, fun t ht ↦ hx_dom t ⟨ht.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hεT⟩,
        fun t ht ↦ (hx_der t ⟨ht.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hεT⟩).mono
          fun s hs ↦ ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hεT⟩⟩
      (isLocalForwardODESol_of_isPolyRadialSol ha_pos hε_pos.le (WithTop.coe_lt_coe.mpr haε_lt)
        hloc)
  have hδ_loc_eq : ∀ r ∈ Set.Icc (0 : ℝ) (a + ε), δ r = δ_loc r := fun r hr ↦ by
    dsimp only [δ]; split_ifs with hle
    · rfl
    · have := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1)
        (hx_eq_loc (x := r - a) ⟨by linarith, by linarith [hr.2]⟩)
      simpa using this
  have hsub_R : ∀ {r : ℝ}, a ≤ r → (r : WithTop ℝ) < R_max → r - a ∈ staticInterval T_max := by
    intro r har hrR; refine ⟨sub_nonneg.mpr har, ?_⟩
    cases T_max with
    | top => exact WithTop.coe_lt_top _
    | coe T₀ =>
      have : r < T₀ + a := by simpa [R_max, ← WithTop.coe_add, WithTop.coe_lt_coe] using hrR
      exact WithTop.coe_lt_coe.mpr (by linarith)
  have hδ_cont : ContinuousOn δ (staticInterval R_max) := by
    intro r hr
    by_cases hlt : r < a + ε
    · have hc : ContinuousWithinAt δ_loc (staticInterval R_max) r :=
        (hloc.2.1 r (by rw [staticInterval_coe]; exact ⟨hr.1, hlt.trans haε_lt⟩)
          ).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun s hs ↦ by
            rw [staticInterval_coe]; exact ⟨hs.1.1, hs.2.trans haε_lt⟩)
      exact hc.congr_of_eventuallyEq (Filter.mem_of_superset (inter_mem_nhdsWithin _
        (Iio_mem_nhds hlt)) fun s hs ↦ hδ_loc_eq s ⟨hs.1.1, hs.2.le⟩) (hδ_loc_eq r ⟨hr.1, hlt.le⟩)
    · have hgt : a < r := by linarith
      have hc0 : ContinuousOn (fun s ↦ (x (s - a)).2.1) (staticInterval R_max ∩ Set.Ioi a) :=
        (continuous_fst.comp continuous_snd).comp_continuousOn <|
          hx_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ hsub_R hs.2.le hs.1.2
      have hc : ContinuousWithinAt (fun s ↦ (x (s - a)).2.1) (staticInterval R_max) r :=
        (hc0 r ⟨hr, hgt⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
      exact hc.congr_of_eventuallyEq (Filter.mem_of_superset (inter_mem_nhdsWithin _
        (Ioi_mem_nhds hgt)) fun s hs ↦ by simp [δ, not_le.mpr hs.2]) (by simp [δ, not_le.mpr hgt])
  have hη_eq : ∀ {r : ℝ}, a ≤ r → (r : WithTop ℝ) < R_max →
      avgDensityStatic δ r = (x (r - a)).2.2 := by
    intro r har hrR
    let g : ℝ → ℝ := fun s ↦ s ^ 3 * (x (s - a)).2.2 - 3 * ∫ u in (0 : ℝ)..s, δ u * u ^ 2
    have hδc : ContinuousOn (fun u ↦ δ u * u ^ 2) (Set.Icc 0 r) :=
      (hδ_cont.mono (icc_subset_staticInterval ⟨ha_pos.le.trans har, hrR⟩)).mul
        (continuousOn_id.pow 2)
    have hg_cont : ContinuousOn g (Set.Icc a r) := by
      have hx2 : ContinuousOn (fun s ↦ (x (s - a)).2.2) (Set.Icc a r) :=
        (continuous_snd.comp continuous_snd).comp_continuousOn <|
          hx_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
            hsub_R hs.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hrR)
      have hIc : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, δ u * u ^ 2) (Set.Icc a r) :=
        (Set.uIcc_of_le (ha_pos.le.trans har) ▸ intervalIntegral.continuousOn_primitive_interval
          (μ := volume) (by rw [Set.uIcc_of_le (ha_pos.le.trans har)]; exact hδc.integrableOn_Icc))
          |>.mono (Set.Icc_subset_Icc_left ha_pos.le)
      exact ((continuousOn_id.pow 3).mul hx2).sub (continuousOn_const.mul hIc)
    have hg_der : ∀ s ∈ Set.Ioo a r, HasDerivAt g 0 s := fun s hs ↦ by
      have hsT : s - a ∈ staticIntervalOpen T_max :=
        ⟨sub_pos.mpr hs.1, (hsub_R hs.1.le (lt_trans (WithTop.coe_lt_coe.mpr hs.2) hrR)).2⟩
      have hlin : HasDerivAt (fun u : ℝ ↦ u - a) 1 s := by
        simpa using (hasDerivAt_id' s).sub_const a
      have hx2_der : HasDerivAt (fun u ↦ (x (u - a)).2.2)
          (-(3 / s) * ((x (s - a)).2.2 - (x (s - a)).2.1)) s := by
        have hproj : HasDerivAt (fun u ↦ (x u).2.2) (odeVF γ β θ α (x (s - a))).2.2 (s - a) :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _
            (hx_hd_open (s - a) hsT)
        have hxs : (x (s - a)).1 = s := by
          have := hx1 (s - a) (staticIntervalOpen_subset_staticInterval _ hsT); linarith
        simpa [odeVF, hxs, Function.comp_def] using hproj.comp s hlin
      have hδs : δ s = (x (s - a)).2.1 := by simp [δ, not_le.mpr hs.1]
      have hI_der := hasDerivAt_integral_zero_of_continuousOn_Ioo hδc ⟨ha_pos.trans hs.1, hs.2⟩
      refine (((show HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * s ^ 2) s by
        simpa using hasDerivAt_pow 3 s).fun_mul hx2_der).fun_sub
        (hI_der.const_mul 3)).congr_deriv ?_
      rw [hδs]; field_simp [(ha_pos.trans hs.1).ne']; ring
    have hg_eq := eq_of_continuousOn_Icc_hasDerivAt_zero har hg_cont hg_der
    have hga : g a = 0 := by
      have hint : ∫ u in (0 : ℝ)..a, δ u * u ^ 2 = ∫ u in (0 : ℝ)..a, δ_loc u * u ^ 2 :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le ha_pos.le] at hu; rw [hδ_loc_eq u ⟨hu.1, hu.2.trans (by linarith)⟩]
      dsimp only [g]; rw [sub_self, hx0, hint, avgDensityStatic_of_pos _ ha_pos]
      field_simp [ha_pos.ne']; ring
    rw [hga] at hg_eq
    have hrp : 0 < r := ha_pos.trans_le har
    rw [avgDensityStatic_of_pos _ hrp]
    have hmul : r ^ 3 * (x (r - a)).2.2 = 3 * ∫ u in (0 : ℝ)..r, δ u * u ^ 2 := sub_eq_zero.mp hg_eq
    field_simp [hrp.ne']; linarith
  have hR_pos : 0 < R_max := by
    cases T_max with
    | top => simp [R_max]
    | coe T₀ =>
      exact WithTop.coe_pos.mpr (add_pos (WithTop.coe_pos.mp hT_pos) ha_pos)
  have hδ_pos : ∀ r ∈ staticInterval R_max, 0 < δ r := fun r hr ↦ by
    dsimp only [δ]; split_ifs with hle
    · exact hloc.2.2.2.1 r (by rw [staticInterval_coe]; exact ⟨hr.1, hle.trans_lt ha_lt⟩)
    · exact (hx_dom (r - a) (hsub_R (not_le.mp hle).le hr.2)).2.1
  have hderiv : ∀ r ∈ staticIntervalOpen R_max,
      HasDerivAt δ (polyRadialRHS γ β θ α r (δ r) (avgDensityStatic δ r)) r := fun r hr ↦ by
    by_cases hlt : r < a + ε
    · have hrO : r ∈ staticIntervalOpen (r₀ : WithTop ℝ) := by
        rw [staticIntervalOpen_coe]; exact ⟨hr.1, hlt.trans haε_lt⟩
      have hη_loc : avgDensityStatic δ r = avgDensityStatic δ_loc r := by
        rw [avgDensityStatic_of_pos _ hr.1, avgDensityStatic_of_pos _ hr.1]
        congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hr.1.le] at hs; rw [hδ_loc_eq s ⟨hs.1, hs.2.trans hlt.le⟩]
      rw [hδ_loc_eq r ⟨hr.1.le, hlt.le⟩, hη_loc]
      exact (hloc.2.2.2.2 r hrO).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hlt) fun s hs ↦ hδ_loc_eq s ⟨hs.1.le, hs.2.le⟩)
    · have hgt : a < r := by linarith
      have hrT : r - a ∈ staticIntervalOpen T_max := ⟨sub_pos.mpr hgt, (hsub_R hgt.le hr.2).2⟩
      have hlin : HasDerivAt (fun s : ℝ ↦ s - a) 1 r := by
        simpa using (hasDerivAt_id' r).sub_const a
      have hproj : HasDerivAt (fun u ↦ (x u).2.1) (odeVF γ β θ α (x (r - a))).2.1 (r - a) :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _
          (hx_hd_open (r - a) hrT)
      have hd := hproj.comp r hlin
      have hxr : (x (r - a)).1 = r := by
        have := hx1 (r - a) (staticIntervalOpen_subset_staticInterval _ hrT); linarith
      have hδr : δ r = (x (r - a)).2.1 := by simp [δ, not_le.mpr hgt]
      have hηr : avgDensityStatic δ r = (x (r - a)).2.2 := hη_eq hgt.le hr.2
      refine (hd.congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp [δ, not_le.mpr hs])).congr_deriv ?_
      simp [odeVF, hxr, hδr, hηr]
  have hC1 : ContDiffOn ℝ 1 δ (staticIntervalOpen R_max) := by
    have htrip : ContinuousOn (fun r ↦ (r, δ r, avgDensityStatic δ r))
        (staticIntervalOpen R_max) :=
      continuousOn_id.prodMk ((hδ_cont.mono (staticIntervalOpen_subset_staticInterval R_max)).prodMk
        ((continuousOn_avgDensityStatic hδ_cont).mono
          (staticIntervalOpen_subset_staticInterval R_max)))
    have hrhs : ContinuousOn (fun r ↦ polyRadialRHS γ β θ α r (δ r) (avgDensityStatic δ r))
        (staticIntervalOpen R_max) :=
      (continuous_fst.comp continuous_snd).comp_continuousOn
        ((contDiffOn_odeVF hβ).continuousOn.comp htrip fun r hr ↦
          ⟨hr.1, hδ_pos r (staticIntervalOpen_subset_staticInterval R_max hr),
            avgDensityStatic_pos hδ_cont hδ_pos
              (staticIntervalOpen_subset_staticInterval R_max hr)⟩)
    refine (contDiffOn_one_iff_derivWithin (isOpen_staticIntervalOpen R_max).uniqueDiffOn).mpr
      ⟨fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt,
        hrhs.congr fun r hr ↦ by
          rw [derivWithin_of_isOpen (isOpen_staticIntervalOpen R_max) hr, (hderiv r hr).deriv]⟩
  have hsol : IsPolyRadialSol γ β θ α R_max δ := ⟨hR_pos, hδ_cont, hC1, hδ_pos, hderiv⟩
  refine ⟨(hsol.stronglyRegular_and_secondDeriv hβ).1, by simp [ha_pos.le], fun t ht ↦ ?_⟩
  have hta_lt : ((t + a : ℝ) : WithTop ℝ) < R_max := by
    cases T_max with
    | top => exact WithTop.coe_lt_top _
    | coe T₀ => simpa [R_max, ← WithTop.coe_add, WithTop.coe_lt_coe] using
        add_lt_add_right (WithTop.coe_lt_coe.mp ht.2) a
  have hδta : δ (t + a) = (x t).2.1 := by
    dsimp only [δ]; split_ifs with hle
    · rw [le_antisymm (by linarith) ht.1, zero_add, hx0]
    · simp
  have hηta : avgDensityStatic δ (t + a) = (x t).2.2 := by
    simpa using hη_eq (by linarith [ht.1]) hta_lt
  exact Prod.ext (hx1 t ht) (Prod.ext hδta.symm hηta.symm)

private lemma exists_maximalPolyRadialSol_with_exit {γ β θ α δc : ℝ}
    (hβ : β ≠ 0) (hδc : 0 < δc) :
    ∃ R_max : WithTop ℝ, ∃ δ : ℝ → ℝ, IsMaximalPolyRadialSol γ β θ α δc R_max δ ∧
      ∀ (R₀ : ℝ), R_max = (R₀ : WithTop ℝ) → ∀ {K : Set (ℝ × ℝ × ℝ)}, IsCompact K →
        K ⊆ odeDomain → ∀ᶠ r in 𝓝[<] R₀, (r, δ r, avgDensityStatic δ r) ∉ K := by
  obtain ⟨r₀, hr₀, δ_loc, hloc_reg, hloc0⟩ := exists_local_isPolyRadialSol (γ := γ) (θ := θ)
    (α := α) hβ hδc
  let a : ℝ := r₀ / 2
  have ha_pos : 0 < a := half_pos hr₀
  have ha_lt : a < r₀ := half_lt_self hr₀
  have ha_mem : a ∈ staticInterval (r₀ : WithTop ℝ) := by
    rw [staticInterval_coe]; exact ⟨ha_pos.le, ha_lt⟩
  let x₀ : ℝ × ℝ × ℝ := (a, δ_loc a, avgDensityStatic δ_loc a)
  have hx₀ : x₀ ∈ odeDomain :=
    ⟨ha_pos, hloc_reg.1.2.2.2.1 a ha_mem, hloc_reg.1.avgDensityStatic_pos ha_mem⟩
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_odeDomain
      (locallyLipschitzOn_odeVF hβ) hx₀ with
    ⟨x, hx_glob, _⟩ | ⟨T₀, hT₀, x, hS_eq, hx_ico, _, hexit⟩
  · obtain ⟨hreg, h0, _⟩ := glue_polyRadialSol hβ ha_pos ha_lt (T_max := ⊤)
      (WithTop.coe_lt_top 0) hloc_reg.1 hx_glob.apply_zero
      (fun t ht ↦ hx_glob.mem_domain (by simpa using ht))
      (fun t ht ↦ by simpa [staticInterval_top] using hx_glob.hasDerivWithinAt (by simpa using ht))
    refine ⟨⊤, _, ⟨hreg, h0.trans hloc0, fun R' δ' hsol' h0' ↦
      ⟨le_top, by simpa [min_eq_left le_top] using
        eqOn_of_isPolyRadialSol hβ hsol' hreg.1 h0' (h0.trans hloc0)⟩⟩,
      fun R₀ hR₀ ↦ (WithTop.top_ne_coe hR₀).elim⟩
  · obtain ⟨hreg, h0, hxt⟩ := glue_polyRadialSol hβ ha_pos ha_lt (T_max := (T₀ : WithTop ℝ))
      (WithTop.coe_pos.mpr hT₀) hloc_reg.1 hx_ico.apply_zero
      (fun t ht ↦ hx_ico.mem_domain (by simpa using ht))
      (fun t ht ↦ by simpa [staticInterval_coe] using hx_ico.hasDerivWithinAt (by simpa using ht))
    let R_max : WithTop ℝ := ((T₀ + a : ℝ) : WithTop ℝ)
    have hR_eq : (T₀ : WithTop ℝ) + (a : WithTop ℝ) = R_max := rfl
    rw [hR_eq] at hreg
    refine ⟨R_max, _, ⟨hreg, h0.trans hloc0, fun R' δ' hsol' h0' ↦ ?_⟩, fun R₀ hR₀ K hK hKΩ ↦ ?_⟩
    · have hR'_le : R' ≤ R_max := by
        by_contra hlt; push Not at hlt
        have heq_a := eqOn_of_isPolyRadialSol hβ hsol' hloc_reg.1 h0' hloc0
        have ha_mem' : a ∈ staticInterval (min R' (r₀ : WithTop ℝ)) :=
          ⟨ha_pos.le, lt_min (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by linarith)) hlt.le)
            (WithTop.coe_lt_coe.mpr ha_lt)⟩
        have hsolT := isLocalForwardODESol_of_isPolyRadialSol ha_pos hT₀.le
          (show ((a + T₀ : ℝ) : WithTop ℝ) < R' by simpa [R_max, add_comm] using hlt) hsol'
        rw [heq_a ha_mem', avgDensityStatic_congr heq_a ha_mem'] at hsolT
        have hT₀_mem : T₀ ∈ ODE.forwardExistenceSet (odeVF γ β θ α) odeDomain x₀ := ⟨_, hsolT⟩
        rw [hS_eq] at hT₀_mem; exact lt_irrefl T₀ hT₀_mem.2
      exact ⟨hR'_le, by simpa [min_eq_left hR'_le] using
        eqOn_of_isPolyRadialSol hβ hsol' hreg.1 h0' (h0.trans hloc0)⟩
    · have hR₀_eq : R₀ = T₀ + a := WithTop.coe_injective hR₀.symm; subst hR₀_eq
      obtain ⟨t₀, ht₀, hout⟩ := hexit K hK hKΩ
      refine Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith [ht₀.2] : t₀ + a < T₀ + a))
        fun r hr ↦ ?_
      have hra : r - a ∈ Set.Ico t₀ T₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hEq := hxt (r - a) (by rw [staticInterval_coe]; exact ⟨ht₀.1.trans hra.1, hra.2⟩)
      rw [sub_add_cancel] at hEq
      change (r, _, _) ∉ K; rw [← hEq]; exact hout (r - a) hra

/-- Existence and uniqueness of the maximal strongly regular polytropic radial solution for any
`γ, θ, α ∈ ℝ`, `β ≠ 0`, and `δc > 0` (`§2.6`, `§4.1`, `§4.2`). -/
theorem existsUnique_maximalPolyRadialSol {γ β θ α δc : ℝ} (hβ : β ≠ 0) (hδc : 0 < δc) :
    ∃ R_max : WithTop ℝ, 0 < R_max ∧ ∃ δ : ℝ → ℝ, IsMaximalPolyRadialSol γ β θ α δc R_max δ ∧
      ∀ (R' : WithTop ℝ) (δ' : ℝ → ℝ), IsMaximalPolyRadialSol γ β θ α δc R' δ' →
        R' = R_max ∧ Set.EqOn δ' δ (staticInterval R_max) := by
  obtain ⟨R_max, δ, hmax, _⟩ := exists_maximalPolyRadialSol_with_exit (γ := γ) (θ := θ) (α := α)
    hβ hδc
  refine ⟨R_max, hmax.1.1.1, δ, hmax, fun R' δ' hmax' ↦ ?_⟩
  obtain ⟨h1, heq⟩ := hmax.2.2 R' δ' hmax'.1.1 hmax'.2.1
  obtain ⟨h2, _⟩ := hmax'.2.2 R_max δ hmax.1.1 hmax.2.1
  have hR : R' = R_max := le_antisymm h1 h2
  exact ⟨hR, hR ▸ heq⟩

/-- Compact-exit property for any maximal polytropic radial solution with finite maximal radius
`R_max = (R₀ : ℝ)`: the trajectory `(r, δ(r), η(r))` eventually permanently leaves every compact
subset of `(0, ∞)³` as `r → R₀⁻`. -/
theorem IsMaximalPolyRadialSol.compact_exit {γ β θ α δc R₀ : ℝ} {δ : ℝ → ℝ}
    (hβ : β ≠ 0) (hmax : IsMaximalPolyRadialSol γ β θ α δc (R₀ : WithTop ℝ) δ)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hKΩ : K ⊆ Set.Ioi 0 ×ˢ (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    ∀ᶠ r in 𝓝[<] R₀, (r, δ r, avgDensityStatic δ r) ∉ K := by
  have hδc : 0 < δc := hmax.2.1 ▸ hmax.1.1.pos_zero
  obtain ⟨R_m, δ_m, hmax_m, hexit⟩ := exists_maximalPolyRadialSol_with_exit (γ := γ) (θ := θ)
    (α := α) hβ hδc
  obtain ⟨h1, heq⟩ := hmax_m.2.2 (R₀ : WithTop ℝ) δ hmax.1.1 hmax.2.1
  obtain ⟨h2, _⟩ := hmax.2.2 R_m δ_m hmax_m.1.1 hmax_m.2.1
  have hR_eq : R_m = (R₀ : WithTop ℝ) := le_antisymm h2 h1
  have hR₀_pos : 0 < R₀ := WithTop.coe_pos.mp hmax.1.1.1
  filter_upwards [hexit R₀ hR_eq hK hKΩ, Ioo_mem_nhdsLT hR₀_pos] with r hr_out hr_mem
  have hrI : r ∈ staticInterval (R₀ : WithTop ℝ) := by
    rw [staticInterval_coe]; exact ⟨hr_mem.1.le, hr_mem.2⟩
  rwa [heq hrI, avgDensityStatic_congr heq hrI]

end MaximalExtension


end Papers.arxiv_2104_11126
