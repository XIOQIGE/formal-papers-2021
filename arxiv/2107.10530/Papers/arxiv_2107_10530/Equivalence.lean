module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/


public import Papers.arxiv_2107_10530.Sufficiency
public import PaperLib.Analysis.ODE.SingularFirstOrder.Threshold

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equivalence Correspondences and Speed Interval for `α = γ`

Establishes the one-to-one quotient correspondences between wavefront profiles and solutions of
`(3.6)` / `(3.7)` (Corollary 3.1) and the interval property of admissible speeds at `α = γ`
without reaction steepness (Remark 5.1) for Diego Berti, Andrea Corli, and Luisa Malaguti,
*Diffusion-convection reaction equations with sign-changing diffusivity and bistable reaction
term* (`arXiv:2107.10530v1`, Sections 3 and 5).

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **Plateau uniqueness and quotient correspondences (``)**:
  `existsUnique_eq_alpha_of_wavefront`, `wavefrontShiftSetoid`, `wavefrontShiftStretchSetoid`,
  `wavefrontZeroGammaSetoid`, `redSolSetoid`, `redSolPrimeZeroSetoid`,
  `isUniqueUpToShift_of_firstOrderRedSol_ne`,
  `isUniqueUpToShiftAndStretch_of_firstOrderRedSol_eq`,
  `isUniqueUpToShiftAndStretch_of_firstOrderRedSolPrime_zero`,
  `cor_equivalence_gt`, `cor_equivalence_eq`, `cor_equivalence_lt_sublinear`,
  `cor_equivalence_lt_steep`.
* **Speed interval property at `α = γ` (``)**:
  `isWavefront_mem_Icc_of_alpha_eq_gamma`.

## Source correspondence (`BCM3_21_07_21.tex`, `arXiv:2107.10530v1`)

* Section 3 (``, L902–914): `cor_equivalence_gt`, `cor_equivalence_eq`,
  `cor_equivalence_lt_sublinear`, `cor_equivalence_lt_steep`.
* Section 5 (``, ``, L1605–1618):
  `isWavefront_mem_Icc_of_alpha_eq_gamma`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 3. Plateau Uniqueness, Quotient Setoids, and Correspondences -/

section EquivalenceCorrespondence

/-- When `α ≠ γ`, any wavefront `φ` of a sign-changing bistable system attains level `α` at a
unique point `ξ_α ∈ ℝ`. -/
theorem existsUnique_eq_alpha_of_wavefront {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hne : α ≠ γ)
    (hwf : IsWavefront f D g c φ) : ∃! ξ_α : ℝ, φ ξ_α = α := by
  obtain ⟨a, b, hab, hlt_a, hIcc, hgt_b⟩ :=
    wavefront_level_bounds_eq hwf hs.diffusivity.alpha_mem
  have heq : a = b := by
    by_contra hne_ab; have hlt : a < b := lt_of_le_of_ne hab hne_ab
    let m : ℝ := (a + b) / 2; let r : ℝ := (b - a) / 3
    have hr_pos : 0 < r := by dsimp [r]; linarith
    let B : ContDiffBump m := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    have hball_sub : Metric.closedBall m r ⊆ Ioo a b := fun x hx ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      exact ⟨by dsimp [m, r] at hx; linarith, by dsimp [m, r] at hx; linarith⟩
    have hweak := hwf.globalTW.weak_eq (B.contDiff (n := ⊤)) B.hasCompactSupport (subset_univ _)
    have hB_zero : ∀ x, x ∉ Ioo a b → B x = 0 ∧ deriv B x = 0 := fun x hx ↦
      let hnot : x ∉ tsupport B := fun h ↦ hx (hball_sub (by rwa [← B.tsupport_eq]))
      ⟨image_eq_zero_of_notMem_tsupport hnot,
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_deriv_subset h)⟩
    have hd_cs : HasCompactSupport (deriv B) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall m B.rOut) fun _ hx ↦
        B.tsupport_eq ▸ tsupport_deriv_subset (subset_tsupport (deriv B) hx)
    have hderiv_int : ∫ ξ, deriv B ξ = 0 := by
      rw [show ∫ ξ, deriv B ξ = ∫ ξ in a..b, deriv B ξ by
          rw [intervalIntegral.integral_of_le hlt.le,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero]
          exact fun x hx ↦ (hB_zero x fun hm ↦ hx (mem_Ioc.mpr ⟨hm.1, hm.2.le⟩)).2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ ((B.contDiff (n := ⊤)).differentiable (by simp) x).hasDerivAt)
          (((B.contDiff (n := ⊤)).continuous_deriv (by simp)).intervalIntegrable a b),
        (hB_zero b fun h ↦ h.2.ne rfl).1, (hB_zero a fun h ↦ h.1.ne rfl).1, sub_self]
    have heq_int : (fun ξ ↦ (D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv B ξ -
        g (φ ξ) * B ξ) = fun ξ ↦ (-f α + c * α) * deriv B ξ - g α * B ξ := by
      ext ξ; by_cases hξ : ξ ∈ Ioo a b
      · have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ α :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht ↦ hIcc t (Ioo_subset_Icc_self ht)
        rw [hev.eq_of_nhds, hev.deriv_eq, deriv_const, mul_zero, zero_sub]
      · simp [(hB_zero ξ hξ).1, (hB_zero ξ hξ).2]
    have hint1 : Integrable (fun ξ ↦ (-f α + c * α) * deriv B ξ) volume :=
      (((B.contDiff (n := ⊤)).continuous_deriv (by simp)).integrable_of_hasCompactSupport
        hd_cs).const_mul _
    rw [heq_int, integral_sub hint1 ((B.integrable (μ := volume)).const_mul _),
      integral_const_mul, integral_const_mul, hderiv_int, mul_zero, zero_sub, neg_eq_zero,
      mul_eq_zero] at hweak
    rcases (hs.reaction.eq_zero_iff (Ioo_subset_Icc_self hs.diffusivity.alpha_mem)).mp
        (hweak.resolve_right B.integral_pos.ne') with h0 | hγ | h1
    · exact hs.diffusivity.alpha_pos.ne' h0
    · exact hne hγ
    · exact hs.diffusivity.alpha_lt_one.ne h1
  subst heq; refine ⟨a, hIcc a ⟨le_rfl, le_rfl⟩, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y a with hlt | rfl | hgt
  · exact absurd hy (hlt_a y hlt).ne'
  · rfl
  · exact absurd hy (hgt_b y hgt).ne

private lemma wavefront_level_strict {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsWavefront f D g c φ) {u ξ₀ : ℝ} (hξ₀ : φ ξ₀ = u)
    (huniq : ∀ y, φ y = u → y = ξ₀) :
    (∀ ξ < ξ₀, u < φ ξ) ∧ (∀ ξ > ξ₀, φ ξ < u) :=
  ⟨fun ξ hξ ↦ lt_of_le_of_ne (hξ₀ ▸ hwf.antitone hξ.le) fun h ↦ hξ.ne (huniq ξ h.symm),
   fun ξ hξ ↦ lt_of_le_of_ne (hξ₀ ▸ hwf.antitone hξ.le) fun h ↦ hξ.ne' (huniq ξ h)⟩

private lemma branchProfile_agree_Ioo_of_wavefront {f D g z : ℝ → ℝ} {α γ c a b : ℝ}
    {φ : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b ≤ 1) (hD_ne : ∀ t ∈ Ioo a b, D t ≠ 0) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) :
    ∃ τ : ℝ, ∀ ξ : ℝ, φ ξ ∈ Ioo a b →
      ξ + τ ∈ branchDomain D z a b ∧ φ ξ = branchProfile D z a b (ξ + τ) := by
  have hJ_open : IsOpen {ξ : ℝ | φ ξ ∈ Ioo a b} := isOpen_Ioo.preimage hwf.continuous
  have hJ_conv : Convex ℝ {ξ : ℝ | φ ξ ∈ Ioo a b} := convex_iff_ordConnected.mpr <|
    ordConnected_iff.mpr fun _ hx _ hy _ _ hz ↦
      ⟨lt_of_lt_of_le hy.1 (hwf.antitone hz.2), lt_of_le_of_lt (hwf.antitone hz.1) hx.2⟩
  obtain ⟨ξ₀, hξ₀⟩ := wavefront_exists_eq hwf (u := (a + b) / 2) ⟨by linarith, by linarith⟩
  have hopen_Dne : IsOpen {t : ℝ | D (φ t) ≠ 0} := isOpen_ne_fun
    (hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc)
    continuous_const
  refine branchProfile_unique_shift hJ_open hJ_conv
    ⟨ξ₀, by dsimp; rw [hξ₀]; exact ⟨by linarith, by linarith⟩⟩
    (hs.diffusivity.continuousOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha0 hb1)))
    hD_ne hz_cont hz_ne hneg (fun _ h ↦ h) fun ξ hξ ↦ ?_
  have hDξ : D (φ ξ) ≠ 0 := hD_ne _ hξ
  exact ⟨(hasDerivAt_flux_of_isTravelingWave_ne_zero hs.convection.contDiffOn
    hs.diffusivity.contDiffOn hs.reaction.continuousOn
    (hwf.globalTW.mono hopen_Dne (subset_univ _)) (fun _ ht ↦ ht) hDξ).1, (hflux ξ hDξ).symm⟩

private lemma branchRightBound_eq_of_level {D z φ : ℝ → ℝ} {a b τ u : ℝ}
    (hab : a < b) (hD_oo : ContinuousOn D (Ioo a b)) (hz_oo : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hφ_cont : Continuous φ)
    (hagree : ∀ ξ : ℝ, φ ξ ∈ Ioo a b →
      ξ + τ ∈ branchDomain D z a b ∧ φ ξ = branchProfile D z a b (ξ + τ))
    (hu : φ u = a) (hgt : ∀ ξ < u, a < φ ξ) :
    branchRightBound D z a b = ((u + τ : ℝ) : EReal) ∧ φ u = branchProfile D z a b (u + τ) := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (hφ_cont.continuousAt.eventually (gt_mem_nhds (by rw [hu]; exact hab)))
  have hsub : ∀ t ∈ Ioo (u - δ) u, φ t ∈ Ioo a b := fun t ht ↦ ⟨hgt t ht.2, hball (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩
  have hψ_cont := branchProfile_continuous hab hD_oo hz_oo hz_ne hneg
  have hne : (𝓝[Ioo (u - δ) u] u).NeBot := right_nhdsWithin_Ioo_neBot (sub_lt_self u hδ_pos)
  have hprof_u : φ u = branchProfile D z a b (u + τ) := tendsto_nhds_unique
    (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hψ_cont.comp (continuous_id.add_const τ)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (hagree t (hsub t ht)).2.symm))
  refine ⟨le_antisymm (le_of_not_gt fun hlt' ↦ ?_) (le_of_not_gt fun hlt' ↦ ?_), hprof_u⟩
  · have hdom : u + τ ∈ branchDomain D z a b :=
      ⟨(hagree (u - δ / 2) (hsub _ ⟨by linarith, by linarith⟩)).1.1.trans
        (EReal.coe_lt_coe_iff.mpr (by linarith)), hlt'⟩
    linarith [(branchProfile_mem_Ioo_and_time hD_oo hz_oo hz_ne hneg hdom).1.1, hprof_u, hu]
  · lift branchRightBound D z a b to ℝ using ⟨hlt'.ne_top, (EReal.bot_lt_coe 0 |>.trans
      (branchRightBound_pos hab hD_oo hz_oo hz_ne hneg)).ne'⟩ with r hr
    have hr_lt : r < u + τ := EReal.coe_lt_coe_iff.mp hlt'
    let t := max (u - δ / 2) ((r - τ + u) / 2)
    have hrt : t + τ < r := EReal.coe_lt_coe_iff.mp (hr ▸ (hagree t (hsub t
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩)).1.2)
    linarith [le_max_right (u - δ / 2) ((r - τ + u) / 2)]

private lemma branchLeftBound_eq_of_level {D z φ : ℝ → ℝ} {a b τ v : ℝ}
    (hab : a < b) (hD_oo : ContinuousOn D (Ioo a b)) (hz_oo : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hφ_cont : Continuous φ)
    (hagree : ∀ ξ : ℝ, φ ξ ∈ Ioo a b →
      ξ + τ ∈ branchDomain D z a b ∧ φ ξ = branchProfile D z a b (ξ + τ))
    (hv : φ v = b) (hlt : ∀ ξ > v, φ ξ < b) :
    branchLeftBound D z a b = ((v + τ : ℝ) : EReal) ∧ φ v = branchProfile D z a b (v + τ) := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (hφ_cont.continuousAt.eventually (lt_mem_nhds (by rw [hv]; exact hab)))
  have hsub : ∀ t ∈ Ioo v (v + δ), φ t ∈ Ioo a b := fun t ht ↦ ⟨hball (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩), hlt t ht.1⟩
  have hψ_cont := branchProfile_continuous hab hD_oo hz_oo hz_ne hneg
  have hne : (𝓝[Ioo v (v + δ)] v).NeBot :=
    left_nhdsWithin_Ioo_neBot (lt_add_of_pos_right v hδ_pos)
  have hprof_v : φ v = branchProfile D z a b (v + τ) := tendsto_nhds_unique
    (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hψ_cont.comp (continuous_id.add_const τ)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (hagree t (hsub t ht)).2.symm))
  refine ⟨le_antisymm (le_of_not_gt fun hlt' ↦ ?_) (le_of_not_gt fun hlt' ↦ ?_), hprof_v⟩
  · lift branchLeftBound D z a b to ℝ using
      ⟨((branchLeftBound_neg hab hD_oo hz_oo hz_ne hneg).trans (EReal.coe_lt_top 0)).ne,
       hlt'.ne_bot⟩ with l hl
    have hl_gt : v + τ < l := EReal.coe_lt_coe_iff.mp hlt'
    let t := min (v + δ / 2) ((l - τ + v) / 2)
    have hlt_t : l < t + τ := EReal.coe_lt_coe_iff.mp (hl ▸ (hagree t (hsub t
      ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩)).1.1)
    linarith [min_le_right (v + δ / 2) ((l - τ + v) / 2)]
  · have hdom : v + τ ∈ branchDomain D z a b :=
      ⟨hlt', (EReal.coe_lt_coe_iff.mpr (by linarith)).trans
        (hagree (v + δ / 2) (hsub _ ⟨by linarith, by linarith⟩)).1.2⟩
    linarith [(branchProfile_mem_Ioo_and_time hD_oo hz_oo hz_ne hneg hdom).1.2, hprof_v, hv]

private lemma branchProfile_agree_Iic_of_wavefront {f D g z : ℝ → ℝ} {α γ c a : ℝ}
    {φ : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hD_ne : ∀ t ∈ Ioo a 1, D t ≠ 0) (hz_cont : ContinuousOn z (Ioo a 1))
    (hz_ne : ∀ t ∈ Ioo a 1, z t ≠ 0) (hneg : ∀ t ∈ Ioo a 1, z t / D t < 0)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ)
    {u : ℝ} (hu : φ u = a) (hgt : ∀ ξ < u, a < φ ξ) :
    ∃ τ : ℝ, branchRightBound D z a 1 = ((u + τ : ℝ) : EReal) ∧
      ∀ ξ ≤ u, φ ξ = branchProfile D z a 1 (ξ + τ) := by
  have hD_oo := hs.diffusivity.continuousOn.mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha.1.le))
  obtain ⟨τ, hagree⟩ := branchProfile_agree_Ioo_of_wavefront hs ha.1.le ha.2 le_rfl
    hD_ne hz_cont hz_ne hneg hwf hflux
  obtain ⟨hrb, hprof_u⟩ := branchRightBound_eq_of_level ha.2 hD_oo hz_cont hz_ne hneg
    hwf.continuous hagree hu hgt
  refine ⟨τ, hrb, fun ξ hξ ↦ ?_⟩
  by_cases hJ : φ ξ ∈ Ioo a 1
  · exact (hagree ξ hJ).2
  · rcases eq_or_lt_of_le hξ with rfl | hlt_u
    · exact hprof_u
    · have hφξ : φ ξ = 1 :=
        le_antisymm (hwf.range_subset_Icc ξ).2 (not_lt.mp fun hlt ↦ hJ ⟨hgt ξ hlt_u, hlt⟩)
      have hleL : ((ξ + τ : ℝ) : EReal) ≤ branchLeftBound D z a 1 := by
        by_contra hgtL
        have hdom : ξ + τ ∈ branchDomain D z a 1 :=
          ⟨not_le.mp hgtL, hrb ▸ EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        obtain ⟨hρ, _⟩ := branchProfile_mem_Ioo_and_time hD_oo hz_cont hz_ne hneg hdom
        obtain ⟨η, hη, hφη⟩ := intermediate_value_Icc' hlt_u.le hwf.continuous.continuousOn
          (⟨hu ▸ hρ.1.le, hφξ ▸ hρ.2.le⟩ : branchProfile D z a 1 (ξ + τ) ∈ Icc (φ u) (φ ξ))
        have hη_lt : ξ < η := lt_of_le_of_ne hη.1 fun h ↦ hρ.2.ne (by rw [← hφη, ← h, hφξ])
        have hη_ag := hagree η (hφη ▸ hρ)
        exact (branchProfile_strictAntiOn hD_oo hz_cont hz_ne hneg hdom hη_ag.1
          (by linarith)).ne' (hφη.symm.trans hη_ag.2)
      rw [hφξ, branchProfile_eq_left_of_le hD_oo hz_cont hz_ne hneg hleL]

private lemma branchProfile_agree_Ici_of_wavefront {f D g z : ℝ → ℝ} {α γ c b : ℝ}
    {φ : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hD_ne : ∀ t ∈ Ioo 0 b, D t ≠ 0) (hz_cont : ContinuousOn z (Ioo 0 b))
    (hz_ne : ∀ t ∈ Ioo 0 b, z t ≠ 0) (hneg : ∀ t ∈ Ioo 0 b, z t / D t < 0)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ)
    {v : ℝ} (hv : φ v = b) (hlt : ∀ ξ > v, φ ξ < b) :
    ∃ τ : ℝ, branchLeftBound D z 0 b = ((v + τ : ℝ) : EReal) ∧
      ∀ ξ ≥ v, φ ξ = branchProfile D z 0 b (ξ + τ) := by
  have hD_oo := hs.diffusivity.continuousOn.mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hb.2.le))
  obtain ⟨τ, hagree⟩ := branchProfile_agree_Ioo_of_wavefront hs le_rfl hb.1 hb.2.le
    hD_ne hz_cont hz_ne hneg hwf hflux
  obtain ⟨hlb, hprof_v⟩ := branchLeftBound_eq_of_level hb.1 hD_oo hz_cont hz_ne hneg
    hwf.continuous hagree hv hlt
  refine ⟨τ, hlb, fun ξ hξ ↦ ?_⟩
  by_cases hJ : φ ξ ∈ Ioo 0 b
  · exact (hagree ξ hJ).2
  · rcases eq_or_lt_of_le hξ with rfl | hgt_v
    · exact hprof_v
    · have hφξ : φ ξ = 0 :=
        le_antisymm (not_lt.mp fun hpos ↦ hJ ⟨hpos, hlt ξ hgt_v⟩) (hwf.range_subset_Icc ξ).1
      have hR_le : branchRightBound D z 0 b ≤ ((ξ + τ : ℝ) : EReal) := by
        by_contra hltR
        have hdom : ξ + τ ∈ branchDomain D z 0 b :=
          ⟨hlb ▸ EReal.coe_lt_coe_iff.mpr (by linarith), not_le.mp hltR⟩
        obtain ⟨hρ, _⟩ := branchProfile_mem_Ioo_and_time hD_oo hz_cont hz_ne hneg hdom
        obtain ⟨η, hη, hφη⟩ := intermediate_value_Icc' hgt_v.le hwf.continuous.continuousOn
          (⟨hφξ ▸ hρ.1.le, hv ▸ hρ.2.le⟩ : branchProfile D z 0 b (ξ + τ) ∈ Icc (φ ξ) (φ v))
        have hη_lt : η < ξ := lt_of_le_of_ne hη.2 fun h ↦ hρ.1.ne' (by rw [← hφη, h, hφξ])
        have hη_ag := hagree η (hφη ▸ hρ)
        exact (branchProfile_strictAntiOn hD_oo hz_cont hz_ne hneg hη_ag.1 hdom
          (by linarith)).ne' (hη_ag.2.symm.trans hφη)
      rw [hφξ, branchProfile_eq_right_of_le hb.1 hD_oo hz_cont hz_ne hneg hR_le]

private lemma branchProfile_agree_Icc_of_wavefront {f D g z : ℝ → ℝ} {α γ c a b : ℝ}
    {φ : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b ≤ 1) (hD_ne : ∀ t ∈ Ioo a b, D t ≠ 0) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ)
    {v u : ℝ} (hv : φ v = b) (hlt : ∀ ξ > v, φ ξ < b)
    (hu : φ u = a) (hgt : ∀ ξ < u, a < φ ξ) :
    ∃ τ : ℝ, branchLeftBound D z a b = ((v + τ : ℝ) : EReal) ∧
      branchRightBound D z a b = ((u + τ : ℝ) : EReal) ∧
      ∀ ξ ∈ Icc v u, φ ξ = branchProfile D z a b (ξ + τ) := by
  have hD_oo :=
    hs.diffusivity.continuousOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha0 hb1))
  obtain ⟨τ, hagree⟩ := branchProfile_agree_Ioo_of_wavefront hs ha0 hab hb1
    hD_ne hz_cont hz_ne hneg hwf hflux
  obtain ⟨hlb, hprof_v⟩ := branchLeftBound_eq_of_level hab hD_oo hz_cont hz_ne hneg
    hwf.continuous hagree hv hlt
  obtain ⟨hrb, hprof_u⟩ := branchRightBound_eq_of_level hab hD_oo hz_cont hz_ne hneg
    hwf.continuous hagree hu hgt
  refine ⟨τ, hlb, hrb, fun ξ hξ ↦ ?_⟩
  rcases eq_or_lt_of_le hξ.1 with rfl | hgt_v
  · exact hprof_v
  · exact (eq_or_lt_of_le hξ.2).elim (fun h ↦ h ▸ hprof_u)
      fun hlt_u ↦ (hagree ξ ⟨hgt ξ hlt_u, hlt ξ hgt_v⟩).2

private lemma branchProfile_agree_right_redSol {f D g z : ℝ → ℝ} {α γ c u : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hz : IsFirstOrderRedSol f D g α c z)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ)
    (hu : φ u = α) (hgt : ∀ ξ < u, α < φ ξ) :
    ∃ τ : ℝ, branchRightBound D z α 1 = ((u + τ : ℝ) : EReal) ∧
      ∀ ξ ≤ u, φ ξ = branchProfile D z α 1 (ξ + τ) :=
  branchProfile_agree_Iic_of_wavefront hs hs.diffusivity.alpha_mem
    (fun _ ht ↦ (hs.diffusivity.neg_right ht).ne)
    ((hz.1.mono (Icc_subset_Icc_left hs.diffusivity.alpha_pos.le)).mono Ioo_subset_Icc_self)
    (fun _ ht ↦ (hz.2.2.1 _ ht).ne')
    (fun _ ht ↦ div_neg_of_pos_of_neg (hz.2.2.1 _ ht) (hs.diffusivity.neg_right ht))
    hwf hflux hu hgt

private lemma branchProfile_agree_left_redSol {f D g z : ℝ → ℝ} {α γ c v : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hz : IsFirstOrderRedSol f D g α c z)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ)
    (hv : φ v = α) (hlt : ∀ ξ > v, φ ξ < α) :
    ∃ τ : ℝ, branchLeftBound D z 0 α = ((v + τ : ℝ) : EReal) ∧
      ∀ ξ ≥ v, φ ξ = branchProfile D z 0 α (ξ + τ) :=
  branchProfile_agree_Ici_of_wavefront hs hs.diffusivity.alpha_mem
    (fun _ ht ↦ (hs.diffusivity.pos_left ht).ne')
    ((hz.1.mono (Icc_subset_Icc_right hs.diffusivity.alpha_lt_one.le)).mono Ioo_subset_Icc_self)
    (fun _ ht ↦ (hz.2.1 _ ht).ne)
    (fun _ ht ↦ div_neg_of_neg_of_pos (hz.2.1 _ ht) (hs.diffusivity.pos_left ht))
    hwf hflux hv hlt

private lemma eqOn_Icc_of_flux_stretch {f D g z₁ z₂ φ₁ φ₂ : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf₂ : IsWavefront f D g c φ₂)
    (hz₁_cont : ContinuousOn z₁ (Icc 0 1)) (hz₂_cont : ContinuousOn z₂ (Icc 0 1))
    (hflux₁ : ∀ ξ : ℝ, D (φ₁ ξ) ≠ 0 → z₁ (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hflux₂ : ∀ ξ : ℝ, D (φ₂ ξ) ≠ 0 → z₂ (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ)
    (hrel : IsUniqueUpToShiftAndStretch γ φ₁ φ₂) :
    EqOn z₁ z₂ (Icc 0 1) := by
  have hIoo_off : ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ α → u ≠ γ → z₁ u = z₂ u := fun u hu huα huγ ↦ by
    obtain ⟨ξ, hξ⟩ := wavefront_exists_eq hwf₂ hu
    have hDu : D u ≠ 0 := (lt_or_gt_of_ne huα).elim
      (fun h ↦ (hs.diffusivity.pos_left ⟨hu.1, h⟩).ne')
      (fun h ↦ (hs.diffusivity.neg_right ⟨h, hu.2⟩).ne)
    have hmatch : ∀ τ : ℝ, (φ₂ =ᶠ[𝓝 ξ] fun t ↦ φ₁ (t + τ)) → z₁ u = z₂ u := fun τ hev ↦ by
      have hd : deriv φ₂ ξ = deriv φ₁ (ξ + τ) := by rw [hev.deriv_eq, deriv_comp_add_const]
      have h1 := hflux₁ (ξ + τ) (by rw [← hev.eq_of_nhds, hξ]; exact hDu)
      have h2 := hflux₂ ξ (by rw [hξ]; exact hDu)
      rw [← hev.eq_of_nhds, hξ] at h1; rw [hξ] at h2; rw [h1, h2, hd]
    rcases lt_or_gt_of_ne huγ with hltγ | hgtγ
    · obtain ⟨τ₂, hτ₂⟩ := hrel.2
      exact hmatch τ₂ (eventually_of_mem ((isOpen_lt hwf₂.continuous continuous_const).mem_nhds
        (show φ₂ ξ < γ from hξ ▸ hltγ)) fun t ht ↦ hτ₂ t (Or.inl ht))
    · obtain ⟨τ₁, hτ₁⟩ := hrel.1
      exact hmatch τ₁ (eventually_of_mem ((isOpen_lt continuous_const hwf₂.continuous).mem_nhds
        (show γ < φ₂ ξ from hξ ▸ hgtγ)) fun t ht ↦ hτ₁ t (Or.inl ht))
  have hlim : ∀ {u a b : ℝ}, u ∈ Icc (0 : ℝ) 1 → (𝓝[Ioo a b] u).NeBot →
      (∀ t ∈ Ioo a b, t ∈ Ioo (0 : ℝ) 1 ∧ t ≠ α ∧ t ≠ γ) → z₁ u = z₂ u :=
    fun {u a b} hu _ hsub ↦ tendsto_nhds_unique
      ((hz₁_cont u hu).tendsto.mono_left
        (nhdsWithin_mono u fun t ht ↦ ⟨(hsub t ht).1.1.le, (hsub t ht).1.2.le⟩))
      (((hz₂_cont u hu).tendsto.mono_left
        (nhdsWithin_mono u fun t ht ↦ ⟨(hsub t ht).1.1.le, (hsub t ht).1.2.le⟩)).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
          (hIoo_off t (hsub t ht).1 (hsub t ht).2.1 (hsub t ht).2.2).symm))
  intro u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt1
  · exact hlim hu (right_nhdsWithin_Ioo_neBot
      (max_lt hs.diffusivity.alpha_lt_one hs.reaction.gamma_lt_one)) fun t ht ↦
      ⟨⟨hs.diffusivity.alpha_pos.le.trans_lt ((le_max_left α γ).trans_lt ht.1), ht.2⟩,
       ((le_max_left α γ).trans_lt ht.1).ne', ((le_max_right α γ).trans_lt ht.1).ne'⟩
  · let r : ℝ := min (if u < α then α else 1) (if u < γ then γ else 1)
    have hα_lt : u < (if u < α then α else 1) := by split_ifs <;> assumption
    have hγ_lt : u < (if u < γ then γ else 1) := by split_ifs <;> assumption
    refine hlim hu (left_nhdsWithin_Ioo_neBot (lt_min hα_lt hγ_lt)) fun t ht ↦ ?_
    have hr1 : r ≤ 1 := (min_le_left _ _).trans
      (by split_ifs <;> [exact hs.diffusivity.alpha_lt_one.le; exact le_rfl])
    refine ⟨⟨hu.1.trans_lt ht.1, ht.2.trans_le hr1⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hle : r ≤ (if u < α then α else 1) := min_le_left _ _
      subst h; split_ifs at hle <;> linarith [ht.1, ht.2]
    · have hle : r ≤ (if u < γ then γ else 1) := min_le_right _ _
      subst h; split_ifs at hle <;> linarith [ht.1, ht.2]

private lemma equivalence_shift : Equivalence (fun φ₁ φ₂ : ℝ → ℝ ↦ IsUniqueUpToShift φ₁ φ₂) :=
  ⟨fun _ ↦ ⟨0, fun ξ ↦ by simp⟩,
   fun ⟨τ, hτ⟩ ↦ ⟨-τ, fun ξ ↦ by simpa [sub_eq_add_neg, add_assoc] using (hτ (ξ - τ)).symm⟩,
   fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦ ⟨τ₂ + τ₁, fun ξ ↦ by rw [h₂ ξ, h₁ (ξ + τ₂), add_assoc]⟩⟩

private lemma equivalence_shiftStretch (γ : ℝ) :
    Equivalence (fun φ₁ φ₂ : ℝ → ℝ ↦ IsUniqueUpToShiftAndStretch γ φ₁ φ₂) := by
  refine ⟨fun _ ↦ ⟨⟨0, fun _ _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩⟩,
    fun ⟨⟨τ₁, h₁⟩, ⟨τ₂, h₂⟩⟩ ↦ ⟨⟨-τ₁, fun ξ h ↦ ?_⟩, ⟨-τ₂, fun ξ h ↦ ?_⟩⟩,
    fun ⟨⟨τ₁₂, h₁₂⟩, ⟨σ₁₂, k₁₂⟩⟩ ⟨⟨τ₂₃, h₂₃⟩, ⟨σ₂₃, k₂₃⟩⟩ ↦
      ⟨⟨τ₂₃ + τ₁₂, fun ξ h ↦ ?_⟩, ⟨σ₂₃ + σ₁₂, fun ξ h ↦ ?_⟩⟩⟩
  · simpa [sub_eq_add_neg, add_assoc] using
      (h₁ (ξ - τ₁) (by simpa [sub_eq_add_neg, add_assoc, or_comm] using h)).symm
  · simpa [sub_eq_add_neg, add_assoc] using
      (h₂ (ξ - τ₂) (by simpa [sub_eq_add_neg, add_assoc, or_comm] using h)).symm
  · rcases h with h | h
    · have h23 := h₂₃ ξ (Or.inl h)
      exact h23.trans (h₁₂ (ξ + τ₂₃) (Or.inl (h23 ▸ h))) |>.trans (by rw [add_assoc])
    · rw [← add_assoc] at h ⊢; have h12 := h₁₂ (ξ + τ₂₃) (Or.inr h)
      exact (h₂₃ ξ (Or.inr (h12 ▸ h))).trans h12
  · rcases h with h | h
    · have k23 := k₂₃ ξ (Or.inl h)
      exact k23.trans (k₁₂ (ξ + σ₂₃) (Or.inl (k23 ▸ h))) |>.trans (by rw [add_assoc])
    · rw [← add_assoc] at h ⊢; have k12 := k₁₂ (ξ + σ₂₃) (Or.inr h)
      exact (k₂₃ ξ (Or.inr (k12 ▸ h))).trans k12

/-- Setoid on wavefronts modulo spatial shifts (`IsUniqueUpToShift`). -/
def wavefrontShiftSetoid (f D g : ℝ → ℝ) (c : ℝ) :
    Setoid {φ : ℝ → ℝ // IsWavefront f D g c φ} where
  r φ₁ φ₂ := IsUniqueUpToShift φ₁.1 φ₂.1
  iseqv := ⟨fun _ ↦ equivalence_shift.1 _, fun h ↦ equivalence_shift.symm h,
    fun h₁ h₂ ↦ equivalence_shift.trans h₁ h₂⟩

theorem wavefrontShiftSetoid_r_def (f D g : ℝ → ℝ) (c : ℝ)
    (φ₁ φ₂ : {φ : ℝ → ℝ // IsWavefront f D g c φ}) :
    (wavefrontShiftSetoid f D g c).r φ₁ φ₂ = IsUniqueUpToShift φ₁.1 φ₂.1 := by rfl

@[simp, grind =]
theorem wavefrontShiftSetoid_r_iff {f D g : ℝ → ℝ} {c : ℝ}
    {φ₁ φ₂ : {φ : ℝ → ℝ // IsWavefront f D g c φ}} :
    (wavefrontShiftSetoid f D g c).r φ₁ φ₂ ↔ IsUniqueUpToShift φ₁.1 φ₂.1 := by rfl

/-- Setoid on wavefronts modulo spatial shifts and plateau stretchings at level `γ`
(`IsUniqueUpToShiftAndStretch γ`). -/
def wavefrontShiftStretchSetoid (f D g : ℝ → ℝ) (γ c : ℝ) :
    Setoid {φ : ℝ → ℝ // IsWavefront f D g c φ} where
  r φ₁ φ₂ := IsUniqueUpToShiftAndStretch γ φ₁.1 φ₂.1
  iseqv := ⟨fun _ ↦ (equivalence_shiftStretch γ).1 _,
    fun h ↦ (equivalence_shiftStretch γ).symm h,
    fun h₁ h₂ ↦ (equivalence_shiftStretch γ).trans h₁ h₂⟩

theorem wavefrontShiftStretchSetoid_r_def (f D g : ℝ → ℝ) (γ c : ℝ)
    (φ₁ φ₂ : {φ : ℝ → ℝ // IsWavefront f D g c φ}) :
    (wavefrontShiftStretchSetoid f D g γ c).r φ₁ φ₂ =
      IsUniqueUpToShiftAndStretch γ φ₁.1 φ₂.1 := by rfl

@[simp]
theorem wavefrontShiftStretchSetoid_r_iff {f D g : ℝ → ℝ} {γ c : ℝ}
    {φ₁ φ₂ : {φ : ℝ → ℝ // IsWavefront f D g c φ}} :
    (wavefrontShiftStretchSetoid f D g γ c).r φ₁ φ₂ ↔
      IsUniqueUpToShiftAndStretch γ φ₁.1 φ₂.1 := by rfl

/-- Setoid on wavefronts with zero slope at `γ`, modulo shifts and stretchings at `γ`. -/
def wavefrontZeroGammaSetoid (f D g : ℝ → ℝ) (γ c : ℝ) :
    Setoid {φ : ℝ → ℝ // IsWavefront f D g c φ ∧ IsZeroSlopeAtGamma γ φ} where
  r φ₁ φ₂ := IsUniqueUpToShiftAndStretch γ φ₁.1 φ₂.1
  iseqv := ⟨fun _ ↦ (equivalence_shiftStretch γ).1 _,
    fun h ↦ (equivalence_shiftStretch γ).symm h,
    fun h₁ h₂ ↦ (equivalence_shiftStretch γ).trans h₁ h₂⟩

theorem wavefrontZeroGammaSetoid_r_def (f D g : ℝ → ℝ) (γ c : ℝ)
    (φ₁ φ₂ : {φ : ℝ → ℝ // IsWavefront f D g c φ ∧ IsZeroSlopeAtGamma γ φ}) :
    (wavefrontZeroGammaSetoid f D g γ c).r φ₁ φ₂ =
      IsUniqueUpToShiftAndStretch γ φ₁.1 φ₂.1 := by rfl

@[simp, grind =]
theorem wavefrontZeroGammaSetoid_r_iff {f D g : ℝ → ℝ} {γ c : ℝ}
    {φ₁ φ₂ : {φ : ℝ → ℝ // IsWavefront f D g c φ ∧ IsZeroSlopeAtGamma γ φ}} :
    (wavefrontZeroGammaSetoid f D g γ c).r φ₁ φ₂ ↔
      IsUniqueUpToShiftAndStretch γ φ₁.1 φ₂.1 := by rfl

/-- Setoid on solutions of `(3.6)` identifying functions that agree on `[0, 1]`. -/
def redSolSetoid (f D g : ℝ → ℝ) (α c : ℝ) :
    Setoid {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z} where
  r z₁ z₂ := EqOn z₁.1 z₂.1 (Icc 0 1)
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h _ hx ↦ (h hx).symm, fun h₁ h₂ _ hx ↦ (h₁ hx).trans (h₂ hx)⟩

theorem redSolSetoid_r_def (f D g : ℝ → ℝ) (α c : ℝ)
    (z₁ z₂ : {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z}) :
    (redSolSetoid f D g α c).r z₁ z₂ = EqOn z₁.1 z₂.1 (Icc 0 1) := by rfl

@[simp, grind =]
theorem redSolSetoid_r_iff {f D g : ℝ → ℝ} {α c : ℝ}
    {z₁ z₂ : {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z}} :
    (redSolSetoid f D g α c).r z₁ z₂ ↔ EqOn z₁.1 z₂.1 (Icc 0 1) := by rfl

/-- Setoid on solutions of `(3.7)` with `z γ = 0`, identifying functions agreeing on `[0, 1]`. -/
def redSolPrimeZeroSetoid (f D g : ℝ → ℝ) (α γ c : ℝ) :
    Setoid {z : ℝ → ℝ // IsFirstOrderRedSolPrime f D g α γ c z ∧ z γ = 0} where
  r z₁ z₂ := EqOn z₁.1 z₂.1 (Icc 0 1)
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h _ hx ↦ (h hx).symm, fun h₁ h₂ _ hx ↦ (h₁ hx).trans (h₂ hx)⟩

theorem redSolPrimeZeroSetoid_r_def (f D g : ℝ → ℝ) (α γ c : ℝ)
    (z₁ z₂ : {z : ℝ → ℝ // IsFirstOrderRedSolPrime f D g α γ c z ∧ z γ = 0}) :
    (redSolPrimeZeroSetoid f D g α γ c).r z₁ z₂ = EqOn z₁.1 z₂.1 (Icc 0 1) := by rfl

@[simp, grind =]
theorem redSolPrimeZeroSetoid_r_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    {z₁ z₂ : {z : ℝ → ℝ // IsFirstOrderRedSolPrime f D g α γ c z ∧ z γ = 0}} :
    (redSolPrimeZeroSetoid f D g α γ c).r z₁ z₂ ↔ EqOn z₁.1 z₂.1 (Icc 0 1) := by rfl

/-- When `α ≠ γ`, any two wavefronts realizing the same solution `z` of `(3.6)` agree up to a
single spatial shift. -/
theorem isUniqueUpToShift_of_firstOrderRedSol_ne {f D g z φ₁ φ₂ : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hne : α ≠ γ)
    (hz : IsFirstOrderRedSol f D g α c z)
    (hwf₁ : IsWavefront f D g c φ₁) (hwf₂ : IsWavefront f D g c φ₂)
    (hflux₁ : ∀ ξ : ℝ, D (φ₁ ξ) ≠ 0 → z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hflux₂ : ∀ ξ : ℝ, D (φ₂ ξ) ≠ 0 → z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    IsUniqueUpToShift φ₁ φ₂ := by
  obtain ⟨ξ₁, hξ₁, huniq₁⟩ := existsUnique_eq_alpha_of_wavefront hs hne hwf₁
  obtain ⟨ξ₂, hξ₂, huniq₂⟩ := existsUnique_eq_alpha_of_wavefront hs hne hwf₂
  obtain ⟨hgt₁, hlt₁⟩ := wavefront_level_strict hwf₁ hξ₁ huniq₁
  obtain ⟨hgt₂, hlt₂⟩ := wavefront_level_strict hwf₂ hξ₂ huniq₂
  obtain ⟨τ₁R, hrb₁, hIic₁⟩ := branchProfile_agree_right_redSol hs hz hwf₁ hflux₁ hξ₁ hgt₁
  obtain ⟨τ₂R, hrb₂, hIic₂⟩ := branchProfile_agree_right_redSol hs hz hwf₂ hflux₂ hξ₂ hgt₂
  obtain ⟨τ₁L, hlb₁, hIci₁⟩ := branchProfile_agree_left_redSol hs hz hwf₁ hflux₁ hξ₁ hlt₁
  obtain ⟨τ₂L, hlb₂, hIci₂⟩ := branchProfile_agree_left_redSol hs hz hwf₂ hflux₂ hξ₂ hlt₂
  have hsumR : ξ₁ + τ₁R = ξ₂ + τ₂R := EReal.coe_eq_coe_iff.mp (hrb₁.symm.trans hrb₂)
  have hsumL : ξ₁ + τ₁L = ξ₂ + τ₂L := EReal.coe_eq_coe_iff.mp (hlb₁.symm.trans hlb₂)
  refine ⟨ξ₁ - ξ₂, fun ξ ↦ (le_total ξ ξ₂).elim (fun hle ↦ ?_) fun hge ↦ ?_⟩
  · rw [hIic₂ ξ hle, hIic₁ (ξ + (ξ₁ - ξ₂)) (by linarith),
      show ξ + (ξ₁ - ξ₂) + τ₁R = ξ + τ₂R by linarith]
  · rw [hIci₂ ξ hge, hIci₁ (ξ + (ξ₁ - ξ₂)) (by linarith),
      show ξ + (ξ₁ - ξ₂) + τ₁L = ξ + τ₂L by linarith]

private lemma lt_left_bound_of_or {φ₁ φ₂ : ℝ → ℝ} (ha₁ : Antitone φ₁) (ha₂ : Antitone φ₂)
    {u ξ₁L ξ₂L ξ : ℝ} (hφ₁ : φ₁ ξ₁L = u) (hφ₂ : φ₂ ξ₂L = u)
    (h : u < φ₂ ξ ∨ u < φ₁ (ξ + (ξ₁L - ξ₂L))) : ξ < ξ₂L :=
  h.elim (fun _ ↦ by by_contra hge; linarith [ha₂ (not_lt.mp hge)])
    fun _ ↦ by by_contra hge; linarith [ha₁ (by linarith [not_lt.mp hge] : ξ₁L ≤ ξ + (ξ₁L - ξ₂L))]

private lemma gt_right_bound_of_or {φ₁ φ₂ : ℝ → ℝ} (ha₁ : Antitone φ₁) (ha₂ : Antitone φ₂)
    {u ξ₁R ξ₂R ξ : ℝ} (hφ₁ : φ₁ ξ₁R = u) (hφ₂ : φ₂ ξ₂R = u)
    (h : φ₂ ξ < u ∨ φ₁ (ξ + (ξ₁R - ξ₂R)) < u) : ξ₂R < ξ :=
  h.elim (fun _ ↦ by by_contra hle; linarith [ha₂ (not_lt.mp hle)])
    fun _ ↦ by by_contra hle; linarith [ha₁ (by linarith [not_lt.mp hle] : ξ + (ξ₁R - ξ₂R) ≤ ξ₁R)]

/-- When `α = γ`, any two wavefronts realizing the same solution `z` of `(3.6)` agree up to
spatial shifts and plateau stretchings at level `γ`. -/
theorem isUniqueUpToShiftAndStretch_of_firstOrderRedSol_eq {f D g z φ₁ φ₂ : ℝ → ℝ}
    {α γ c : ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hz : IsFirstOrderRedSol f D g α c z)
    (hwf₁ : IsWavefront f D g c φ₁) (hwf₂ : IsWavefront f D g c φ₂)
    (hflux₁ : ∀ ξ : ℝ, D (φ₁ ξ) ≠ 0 → z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hflux₂ : ∀ ξ : ℝ, D (φ₂ ξ) ≠ 0 → z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    IsUniqueUpToShiftAndStretch γ φ₁ φ₂ := by
  subst hαγ; have hα := hs.diffusivity.alpha_mem
  obtain ⟨ξ₁L, ξ₁R, hξ₁_le, hgt₁, hIcc₁, hlt₁⟩ := wavefront_level_bounds_eq hwf₁ hα
  obtain ⟨ξ₂L, ξ₂R, hξ₂_le, hgt₂, hIcc₂, hlt₂⟩ := wavefront_level_bounds_eq hwf₂ hα
  have hφ₁L := hIcc₁ ξ₁L ⟨le_rfl, hξ₁_le⟩; have hφ₁R := hIcc₁ ξ₁R ⟨hξ₁_le, le_rfl⟩
  have hφ₂L := hIcc₂ ξ₂L ⟨le_rfl, hξ₂_le⟩; have hφ₂R := hIcc₂ ξ₂R ⟨hξ₂_le, le_rfl⟩
  obtain ⟨τ₁R, hrb₁, hIic₁⟩ := branchProfile_agree_right_redSol hs hz hwf₁ hflux₁ hφ₁L hgt₁
  obtain ⟨τ₂R, hrb₂, hIic₂⟩ := branchProfile_agree_right_redSol hs hz hwf₂ hflux₂ hφ₂L hgt₂
  obtain ⟨τ₁L, hlb₁, hIci₁⟩ := branchProfile_agree_left_redSol hs hz hwf₁ hflux₁ hφ₁R hlt₁
  obtain ⟨τ₂L, hlb₂, hIci₂⟩ := branchProfile_agree_left_redSol hs hz hwf₂ hflux₂ hφ₂R hlt₂
  have hsumR : ξ₁L + τ₁R = ξ₂L + τ₂R := EReal.coe_eq_coe_iff.mp (hrb₁.symm.trans hrb₂)
  have hsumL : ξ₁R + τ₁L = ξ₂R + τ₂L := EReal.coe_eq_coe_iff.mp (hlb₁.symm.trans hlb₂)
  refine ⟨⟨ξ₁L - ξ₂L, fun ξ h ↦ ?_⟩, ⟨ξ₁R - ξ₂R, fun ξ h ↦ ?_⟩⟩
  · have hlt := lt_left_bound_of_or hwf₁.antitone hwf₂.antitone hφ₁L hφ₂L h
    rw [hIic₂ ξ hlt.le, hIic₁ (ξ + (ξ₁L - ξ₂L)) (by linarith),
      show ξ + (ξ₁L - ξ₂L) + τ₁R = ξ + τ₂R by linarith]
  · have hgt := gt_right_bound_of_or hwf₁.antitone hwf₂.antitone hφ₁R hφ₂R h
    rw [hIci₂ ξ hgt.le, hIci₁ (ξ + (ξ₁R - ξ₂R)) (by linarith),
      show ξ + (ξ₁R - ξ₂R) + τ₁L = ξ + τ₂L by linarith]

/-- When `α < γ`, any two wavefronts realizing the same solution `z` of `(3.7)` with `z γ = 0`
agree up to spatial shifts and plateau stretchings at level `γ`. -/
theorem isUniqueUpToShiftAndStretch_of_firstOrderRedSolPrime_zero {f D g z φ₁ φ₂ : ℝ → ℝ}
    {α γ c : ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hz : IsFirstOrderRedSolPrime f D g α γ c z) (_hzγ : z γ = 0)
    (hwf₁ : IsWavefront f D g c φ₁) (hwf₂ : IsWavefront f D g c φ₂)
    (hflux₁ : ∀ ξ : ℝ, D (φ₁ ξ) ≠ 0 → z (φ₁ ξ) = D (φ₁ ξ) * deriv φ₁ ξ)
    (hflux₂ : ∀ ξ : ℝ, D (φ₂ ξ) ≠ 0 → z (φ₂ ξ) = D (φ₂ ξ) * deriv φ₂ ξ) :
    IsUniqueUpToShiftAndStretch γ φ₁ φ₂ := by
  have hα := hs.diffusivity.alpha_mem; have hγ := hs.reaction.gamma_mem
  have hz3 := (hz.1.mono (Icc_subset_Icc_left hγ.1.le)).mono Ioo_subset_Icc_self
  have hz2 := (hz.1.mono (Icc_subset_Icc hα.1.le hγ.2.le)).mono Ioo_subset_Icc_self
  have hz1 := (hz.1.mono (Icc_subset_Icc_right hα.2.le)).mono Ioo_subset_Icc_self
  have hD3 : ∀ t ∈ Ioo γ 1, D t ≠ 0 :=
    fun _ h ↦ (hs.diffusivity.neg_right ⟨hαγ.trans h.1, h.2⟩).ne
  have hD2 : ∀ t ∈ Ioo α γ, D t ≠ 0 :=
    fun _ h ↦ (hs.diffusivity.neg_right ⟨h.1, h.2.trans hγ.2⟩).ne
  have hD1 : ∀ t ∈ Ioo 0 α, D t ≠ 0 := fun _ h ↦ (hs.diffusivity.pos_left h).ne'
  have hz3_ne : ∀ t ∈ Ioo γ 1, z t ≠ 0 := fun _ h ↦ (hz.2.2.1 _ (Or.inr h)).ne'
  have hz2_ne : ∀ t ∈ Ioo α γ, z t ≠ 0 := fun _ h ↦ (hz.2.2.1 _ (Or.inl h)).ne'
  have hz1_ne : ∀ t ∈ Ioo 0 α, z t ≠ 0 := fun _ h ↦ (hz.2.1 _ h).ne
  have hneg3 : ∀ t ∈ Ioo γ 1, z t / D t < 0 := fun _ h ↦
    div_neg_of_pos_of_neg (hz.2.2.1 _ (Or.inr h)) (hs.diffusivity.neg_right ⟨hαγ.trans h.1, h.2⟩)
  have hneg2 : ∀ t ∈ Ioo α γ, z t / D t < 0 := fun _ h ↦
    div_neg_of_pos_of_neg (hz.2.2.1 _ (Or.inl h)) (hs.diffusivity.neg_right ⟨h.1, h.2.trans hγ.2⟩)
  have hneg1 : ∀ t ∈ Ioo 0 α, z t / D t < 0 :=
    fun _ h ↦ div_neg_of_neg_of_pos (hz.2.1 _ h) (hs.diffusivity.pos_left h)
  obtain ⟨ξ₁_α, hξ₁_α, huniq₁_α⟩ := existsUnique_eq_alpha_of_wavefront hs hαγ.ne hwf₁
  obtain ⟨ξ₂_α, hξ₂_α, huniq₂_α⟩ := existsUnique_eq_alpha_of_wavefront hs hαγ.ne hwf₂
  obtain ⟨hgt₁_α, hlt₁_α⟩ := wavefront_level_strict hwf₁ hξ₁_α huniq₁_α
  obtain ⟨hgt₂_α, hlt₂_α⟩ := wavefront_level_strict hwf₂ hξ₂_α huniq₂_α
  obtain ⟨ξ₁_γL, ξ₁_γR, hξ₁_γ, hgt₁_γ, hIcc₁_γ, hlt₁_γ⟩ := wavefront_level_bounds_eq hwf₁ hγ
  obtain ⟨ξ₂_γL, ξ₂_γR, hξ₂_γ, hgt₂_γ, hIcc₂_γ, hlt₂_γ⟩ := wavefront_level_bounds_eq hwf₂ hγ
  have hφ₁_γL := hIcc₁_γ ξ₁_γL ⟨le_rfl, hξ₁_γ⟩; have hφ₁_γR := hIcc₁_γ ξ₁_γR ⟨hξ₁_γ, le_rfl⟩
  have hφ₂_γL := hIcc₂_γ ξ₂_γL ⟨le_rfl, hξ₂_γ⟩; have hφ₂_γR := hIcc₂_γ ξ₂_γR ⟨hξ₂_γ, le_rfl⟩
  obtain ⟨τ₁_3, hrb₁_3, hIic₁⟩ := branchProfile_agree_Iic_of_wavefront hs hγ hD3 hz3 hz3_ne hneg3
    hwf₁ hflux₁ hφ₁_γL hgt₁_γ
  obtain ⟨τ₂_3, hrb₂_3, hIic₂⟩ := branchProfile_agree_Iic_of_wavefront hs hγ hD3 hz3 hz3_ne hneg3
    hwf₂ hflux₂ hφ₂_γL hgt₂_γ
  obtain ⟨τ₁_2, hlb₁_2, hrb₁_2, hIcc₁_2⟩ := branchProfile_agree_Icc_of_wavefront hs hα.1.le hαγ
    hγ.2.le hD2 hz2 hz2_ne hneg2 hwf₁ hflux₁ hφ₁_γR hlt₁_γ hξ₁_α hgt₁_α
  obtain ⟨τ₂_2, hlb₂_2, hrb₂_2, hIcc₂_2⟩ := branchProfile_agree_Icc_of_wavefront hs hα.1.le hαγ
    hγ.2.le hD2 hz2 hz2_ne hneg2 hwf₂ hflux₂ hφ₂_γR hlt₂_γ hξ₂_α hgt₂_α
  obtain ⟨τ₁_1, hlb₁_1, hIci₁⟩ := branchProfile_agree_Ici_of_wavefront hs hα hD1 hz1 hz1_ne hneg1
    hwf₁ hflux₁ hξ₁_α hlt₁_α
  obtain ⟨τ₂_1, hlb₂_1, hIci₂⟩ := branchProfile_agree_Ici_of_wavefront hs hα hD1 hz1 hz1_ne hneg1
    hwf₂ hflux₂ hξ₂_α hlt₂_α
  have hsum3 : ξ₁_γL + τ₁_3 = ξ₂_γL + τ₂_3 := EReal.coe_eq_coe_iff.mp (hrb₁_3.symm.trans hrb₂_3)
  have hsum2L : ξ₁_γR + τ₁_2 = ξ₂_γR + τ₂_2 := EReal.coe_eq_coe_iff.mp (hlb₁_2.symm.trans hlb₂_2)
  have hsum2R : ξ₁_α + τ₁_2 = ξ₂_α + τ₂_2 := EReal.coe_eq_coe_iff.mp (hrb₁_2.symm.trans hrb₂_2)
  have hsum1 : ξ₁_α + τ₁_1 = ξ₂_α + τ₂_1 := EReal.coe_eq_coe_iff.mp (hlb₁_1.symm.trans hlb₂_1)
  refine ⟨⟨ξ₁_γL - ξ₂_γL, fun ξ h ↦ ?_⟩, ⟨ξ₁_γR - ξ₂_γR, fun ξ h ↦ ?_⟩⟩
  · have hlt := lt_left_bound_of_or hwf₁.antitone hwf₂.antitone hφ₁_γL hφ₂_γL h
    rw [hIic₂ ξ hlt.le, hIic₁ (ξ + (ξ₁_γL - ξ₂_γL)) (by linarith),
      show ξ + (ξ₁_γL - ξ₂_γL) + τ₁_3 = ξ + τ₂_3 by linarith]
  · have hgt := gt_right_bound_of_or hwf₁.antitone hwf₂.antitone hφ₁_γR hφ₂_γR h
    rcases le_total ξ ξ₂_α with hle | hge
    · rw [hIcc₂_2 ξ ⟨hgt.le, hle⟩, hIcc₁_2 (ξ + (ξ₁_γR - ξ₂_γR)) ⟨by linarith, by linarith⟩,
        show ξ + (ξ₁_γR - ξ₂_γR) + τ₁_2 = ξ + τ₂_2 by linarith]
    · rw [hIci₂ ξ hge, hIci₁ (ξ + (ξ₁_γR - ξ₂_γR)) (by linarith),
        show ξ + (ξ₁_γR - ξ₂_γR) + τ₁_1 = ξ + τ₂_1 by linarith]

private noncomputable def mkFluxQuotientEquiv {f D g : ℝ → ℝ} {α γ c : ℝ}
    {W Z : Type*} (S₁ : Setoid W) (S₂ : Setoid Z) (wProf : W → ℝ → ℝ) (zFun : Z → ℝ → ℝ)
    (hwf : ∀ w : W, IsWavefront f D g c (wProf w))
    (hz_cont : ∀ z : Z, ContinuousOn (zFun z) (Icc 0 1))
    (hS₁_stretch : ∀ w₁ w₂, S₁.r w₁ w₂ → IsUniqueUpToShiftAndStretch γ (wProf w₁) (wProf w₂))
    (hS₂_iff : ∀ z₁ z₂, S₂.r z₁ z₂ ↔ EqOn (zFun z₁) (zFun z₂) (Icc 0 1))
    (hs : IsSignChangingBistableSystem f D g α γ)
    (toEx : ∀ w : W, ∃ z : Z, ∀ ξ, D (wProf w ξ) ≠ 0 →
      zFun z (wProf w ξ) = D (wProf w ξ) * deriv (wProf w) ξ)
    (invEx : ∀ z : Z, ∃ w : W, ∀ ξ, D (wProf w ξ) ≠ 0 →
      zFun z (wProf w ξ) = D (wProf w ξ) * deriv (wProf w) ξ)
    (huniq : ∀ w₁ w₂ : W, ∀ z : Z,
      (∀ ξ, D (wProf w₁ ξ) ≠ 0 → zFun z (wProf w₁ ξ) = D (wProf w₁ ξ) * deriv (wProf w₁) ξ) →
      (∀ ξ, D (wProf w₂ ξ) ≠ 0 → zFun z (wProf w₂ ξ) = D (wProf w₂ ξ) * deriv (wProf w₂) ξ) →
      S₁.r w₁ w₂) :
    Quotient S₁ ≃ Quotient S₂ where
  toFun := Quotient.map (fun w ↦ (toEx w).choose) fun w₁ w₂ hw ↦ (hS₂_iff _ _).mpr <|
    eqOn_Icc_of_flux_stretch hs (hwf w₂) (hz_cont _) (hz_cont _) (toEx w₁).choose_spec
      (toEx w₂).choose_spec (hS₁_stretch w₁ w₂ hw)
  invFun := Quotient.map (fun z ↦ (invEx z).choose) fun z₁ z₂ hz ↦
    huniq (invEx z₁).choose (invEx z₂).choose z₁ (invEx z₁).choose_spec fun ξ hD ↦ by
      rw [(hS₂_iff z₁ z₂).mp hz ((hwf (invEx z₂).choose).range_subset_Icc ξ),
        (invEx z₂).choose_spec ξ hD]
  left_inv := Quotient.ind fun w ↦ Quotient.sound <|
    huniq (invEx (toEx w).choose).choose w (toEx w).choose
      (invEx (toEx w).choose).choose_spec (toEx w).choose_spec
  right_inv := Quotient.ind fun z ↦ Quotient.sound <| (hS₂_iff _ _).mpr <|
    eqOn_Icc_of_flux_stretch hs (hwf (invEx z).choose) (hz_cont _) (hz_cont _)
      (toEx (invEx z).choose).choose_spec (invEx z).choose_spec ((equivalence_shiftStretch γ).1 _)

private lemma mkFluxQuotientEquiv_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    {W Z : Type*} {S₁ : Setoid W} {S₂ : Setoid Z} (wProf : W → ℝ → ℝ) (zFun : Z → ℝ → ℝ)
    (hwf : ∀ w : W, IsWavefront f D g c (wProf w))
    (hz_cont : ∀ z : Z, ContinuousOn (zFun z) (Icc 0 1))
    (hS₁_stretch : ∀ w₁ w₂, S₁.r w₁ w₂ → IsUniqueUpToShiftAndStretch γ (wProf w₁) (wProf w₂))
    (hS₂_iff : ∀ z₁ z₂, S₂.r z₁ z₂ ↔ EqOn (zFun z₁) (zFun z₂) (Icc 0 1))
    (hs : IsSignChangingBistableSystem f D g α γ)
    (toEx : ∀ w : W, ∃ z : Z, ∀ ξ, D (wProf w ξ) ≠ 0 →
      zFun z (wProf w ξ) = D (wProf w ξ) * deriv (wProf w) ξ)
    (invEx : ∀ z : Z, ∃ w : W, ∀ ξ, D (wProf w ξ) ≠ 0 →
      zFun z (wProf w ξ) = D (wProf w ξ) * deriv (wProf w) ξ)
    (huniq : ∀ w₁ w₂ : W, ∀ z : Z,
      (∀ ξ, D (wProf w₁ ξ) ≠ 0 → zFun z (wProf w₁ ξ) = D (wProf w₁ ξ) * deriv (wProf w₁) ξ) →
      (∀ ξ, D (wProf w₂ ξ) ≠ 0 → zFun z (wProf w₂ ξ) = D (wProf w₂ ξ) * deriv (wProf w₂) ξ) →
      S₁.r w₁ w₂) (w : W) (z : Z) :
    mkFluxQuotientEquiv S₁ S₂ wProf zFun hwf hz_cont hS₁_stretch hS₂_iff hs
        toEx invEx huniq ⟦w⟧ = ⟦z⟧ ↔
      ∀ ξ : ℝ, D (wProf w ξ) ≠ 0 → zFun z (wProf w ξ) = D (wProf w ξ) * deriv (wProf w) ξ := by
  change (⟦(toEx w).choose⟧ : Quotient S₂) = ⟦z⟧ ↔ _
  rw [Quotient.eq, hS₂_iff]
  exact ⟨fun hEq ξ hD ↦ by rw [← hEq ((hwf w).range_subset_Icc ξ), (toEx w).choose_spec ξ hD],
    fun hz_flux ↦ eqOn_Icc_of_flux_stretch hs (hwf w) (hz_cont _) (hz_cont z)
      (toEx w).choose_spec hz_flux ((equivalence_shiftStretch γ).1 _)⟩

/-- **Equivalence correspondence (``, case `γ < α`)**:
wavefronts modulo spatial shifts are in bijection with solutions of `(3.6)` modulo `EqOn` on
`[0, 1]`. -/
noncomputable def cor_equivalence_gt {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) :
    Quotient (wavefrontShiftSetoid f D g c) ≃ Quotient (redSolSetoid f D g α c) :=
  mkFluxQuotientEquiv (wavefrontShiftSetoid f D g c) (redSolSetoid f D g α c)
    Subtype.val Subtype.val (fun w ↦ w.2) (fun z ↦ z.2.1)
    (fun _ _ h ↦ h.toShiftAndStretch γ) (fun _ _ ↦ redSolSetoid_r_iff) hs
    (fun φ ↦
      let ⟨z, hz, hf⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.le φ.2; ⟨⟨z, hz⟩, hf⟩)
    (fun z ↦ let ⟨φ, hw, hf⟩ := wavefront_of_firstOrderRedSol_ne hs hαγ.ne' z.2; ⟨⟨φ, hw⟩, hf⟩)
    (fun φ₁ φ₂ z ↦ isUniqueUpToShift_of_firstOrderRedSol_ne hs hαγ.ne' z.2 φ₁.2 φ₂.2)

theorem cor_equivalence_gt_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (φ : {φ : ℝ → ℝ // IsWavefront f D g c φ})
    (z : {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z}) :
    cor_equivalence_gt hs hαγ ⟦φ⟧ = ⟦z⟧ ↔
      ∀ ξ : ℝ, D (φ.1 ξ) ≠ 0 → z.1 (φ.1 ξ) = D (φ.1 ξ) * deriv φ.1 ξ :=
  mkFluxQuotientEquiv_apply_eq_iff _ _ _ _ _ _ _ _ _ _ φ z

theorem cor_equivalence_gt_symm_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (z : {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z})
    (φ : {φ : ℝ → ℝ // IsWavefront f D g c φ}) :
    (cor_equivalence_gt hs hαγ).symm ⟦z⟧ = ⟦φ⟧ ↔
      ∀ ξ : ℝ, D (φ.1 ξ) ≠ 0 → z.1 (φ.1 ξ) = D (φ.1 ξ) * deriv φ.1 ξ := by
  rw [Equiv.symm_apply_eq, eq_comm, cor_equivalence_gt_apply_eq_iff]

/-- **Equivalence correspondence (``, case `α = γ`)**:
when `α = γ` and `(2.2)` holds, wavefronts modulo shifts and plateau stretchings at `γ` are in
bijection with solutions of `(3.6)` modulo `EqOn` on `[0, 1]`. -/
noncomputable def cor_equivalence_eq {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hsteep : IsIntegrableSteepAtGamma g γ) :
    Quotient (wavefrontShiftStretchSetoid f D g γ c) ≃ Quotient (redSolSetoid f D g α c) :=
  mkFluxQuotientEquiv (wavefrontShiftStretchSetoid f D g γ c) (redSolSetoid f D g α c)
    Subtype.val Subtype.val (fun w ↦ w.2) (fun z ↦ z.2.1)
    (fun _ _ h ↦ h) (fun _ _ ↦ redSolSetoid_r_iff) hs
    (fun φ ↦
      let ⟨z, hz, hf⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.ge φ.2; ⟨⟨z, hz⟩, hf⟩)
    (fun z ↦
      let ⟨φ, hw, hf, _⟩ := wavefront_of_firstOrderRedSol_eq hs hαγ hsteep z.2; ⟨⟨φ, hw⟩, hf⟩)
    (fun φ₁ φ₂ z ↦ isUniqueUpToShiftAndStretch_of_firstOrderRedSol_eq hs hαγ z.2 φ₁.2 φ₂.2)

theorem cor_equivalence_eq_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hsteep : IsIntegrableSteepAtGamma g γ) (φ : {φ : ℝ → ℝ // IsWavefront f D g c φ})
    (z : {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z}) :
    cor_equivalence_eq hs hαγ hsteep ⟦φ⟧ = ⟦z⟧ ↔
      ∀ ξ : ℝ, D (φ.1 ξ) ≠ 0 → z.1 (φ.1 ξ) = D (φ.1 ξ) * deriv φ.1 ξ :=
  mkFluxQuotientEquiv_apply_eq_iff _ _ _ _ _ _ _ _ _ _ φ z

theorem cor_equivalence_eq_symm_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hsteep : IsIntegrableSteepAtGamma g γ)
    (z : {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z})
    (φ : {φ : ℝ → ℝ // IsWavefront f D g c φ}) :
    (cor_equivalence_eq hs hαγ hsteep).symm ⟦z⟧ = ⟦φ⟧ ↔
      ∀ ξ : ℝ, D (φ.1 ξ) ≠ 0 → z.1 (φ.1 ξ) = D (φ.1 ξ) * deriv φ.1 ξ := by
  rw [Equiv.symm_apply_eq, eq_comm, cor_equivalence_eq_apply_eq_iff]

/-- **Equivalence correspondence (``, case `α < γ` under `(2.1)`)**:
wavefronts modulo spatial shifts are in bijection with solutions of `(3.6)` modulo `EqOn` on
`[0, 1]`. -/
noncomputable def cor_equivalence_lt_sublinear {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsub : IsSublinearAtGamma g γ) :
    Quotient (wavefrontShiftSetoid f D g c) ≃ Quotient (redSolSetoid f D g α c) :=
  mkFluxQuotientEquiv (wavefrontShiftSetoid f D g c) (redSolSetoid f D g α c)
    Subtype.val Subtype.val (fun w ↦ w.2) (fun z ↦ z.2.1)
    (fun _ _ h ↦ h.toShiftAndStretch γ) (fun _ _ ↦ redSolSetoid_r_iff) hs
    (fun φ ↦ let ⟨z, _, hz, hf⟩ :=
      exists_firstOrderRedSol_of_wavefront_lt_of_sublinear hs hαγ hsub φ.2; ⟨⟨z, hz⟩, hf⟩)
    (fun z ↦ let ⟨φ, hw, hf⟩ := wavefront_of_firstOrderRedSol_ne hs hαγ.ne z.2; ⟨⟨φ, hw⟩, hf⟩)
    (fun φ₁ φ₂ z ↦ isUniqueUpToShift_of_firstOrderRedSol_ne hs hαγ.ne z.2 φ₁.2 φ₂.2)

theorem cor_equivalence_lt_sublinear_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsub : IsSublinearAtGamma g γ) (φ : {φ : ℝ → ℝ // IsWavefront f D g c φ})
    (z : {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z}) :
    cor_equivalence_lt_sublinear hs hαγ hsub ⟦φ⟧ = ⟦z⟧ ↔
      ∀ ξ : ℝ, D (φ.1 ξ) ≠ 0 → z.1 (φ.1 ξ) = D (φ.1 ξ) * deriv φ.1 ξ :=
  mkFluxQuotientEquiv_apply_eq_iff _ _ _ _ _ _ _ _ _ _ φ z

theorem cor_equivalence_lt_sublinear_symm_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsub : IsSublinearAtGamma g γ)
    (z : {z : ℝ → ℝ // IsFirstOrderRedSol f D g α c z})
    (φ : {φ : ℝ → ℝ // IsWavefront f D g c φ}) :
    (cor_equivalence_lt_sublinear hs hαγ hsub).symm ⟦z⟧ = ⟦φ⟧ ↔
      ∀ ξ : ℝ, D (φ.1 ξ) ≠ 0 → z.1 (φ.1 ξ) = D (φ.1 ξ) * deriv φ.1 ξ := by
  rw [Equiv.symm_apply_eq, eq_comm, cor_equivalence_lt_sublinear_apply_eq_iff]

/-- **Equivalence correspondence (``, case `α < γ` under `(2.2)` with
zero slope at `γ`)**: wavefronts with zero slope at `γ`, modulo shifts and plateau stretchings at
`γ`, are in bijection with solutions of `(3.7)` satisfying `z γ = 0` modulo `EqOn` on `[0, 1]`. -/
noncomputable def cor_equivalence_lt_steep {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsteep : IsIntegrableSteepAtGamma g γ) :
    Quotient (wavefrontZeroGammaSetoid f D g γ c) ≃
      Quotient (redSolPrimeZeroSetoid f D g α γ c) :=
  mkFluxQuotientEquiv (wavefrontZeroGammaSetoid f D g γ c) (redSolPrimeZeroSetoid f D g α γ c)
    Subtype.val Subtype.val (fun w ↦ w.2.1) (fun z ↦ z.2.1.1)
    (fun _ _ h ↦ h) (fun _ _ ↦ redSolPrimeZeroSetoid_r_iff) hs
    (fun φ ↦ let ⟨z, hz, hf, _⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ φ.2.1
      ⟨⟨z, hz, (isZeroSlopeAtGamma_iff_redSol_apply_gamma_eq_zero hs hαγ φ.2.1 hf).mp φ.2.2⟩, hf⟩)
    (fun z ↦ let ⟨φ, hw, hf, _, hd0⟩ :=
        wavefront_of_firstOrderRedSolPrime_zero hs hαγ hsteep z.2.1 z.2.2
      ⟨⟨φ, hw, isZeroSlopeAtGamma_iff.mpr fun ξ hξ ↦ (hd0 ξ hξ).deriv⟩, hf⟩)
    (fun φ₁ φ₂ z ↦ isUniqueUpToShiftAndStretch_of_firstOrderRedSolPrime_zero hs hαγ z.2.1 z.2.2
      φ₁.2.1 φ₂.2.1)

theorem cor_equivalence_lt_steep_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsteep : IsIntegrableSteepAtGamma g γ)
    (φ : {φ : ℝ → ℝ // IsWavefront f D g c φ ∧ IsZeroSlopeAtGamma γ φ})
    (z : {z : ℝ → ℝ // IsFirstOrderRedSolPrime f D g α γ c z ∧ z γ = 0}) :
    cor_equivalence_lt_steep hs hαγ hsteep ⟦φ⟧ = ⟦z⟧ ↔
      ∀ ξ : ℝ, D (φ.1 ξ) ≠ 0 → z.1 (φ.1 ξ) = D (φ.1 ξ) * deriv φ.1 ξ :=
  mkFluxQuotientEquiv_apply_eq_iff _ _ _ _ _ _ _ _ _ _ φ z

theorem cor_equivalence_lt_steep_symm_apply_eq_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsteep : IsIntegrableSteepAtGamma g γ)
    (z : {z : ℝ → ℝ // IsFirstOrderRedSolPrime f D g α γ c z ∧ z γ = 0})
    (φ : {φ : ℝ → ℝ // IsWavefront f D g c φ ∧ IsZeroSlopeAtGamma γ φ}) :
    (cor_equivalence_lt_steep hs hαγ hsteep).symm ⟦z⟧ = ⟦φ⟧ ↔
      ∀ ξ : ℝ, D (φ.1 ξ) ≠ 0 → z.1 (φ.1 ξ) = D (φ.1 ξ) * deriv φ.1 ξ := by
  rw [Equiv.symm_apply_eq, eq_comm, cor_equivalence_lt_steep_apply_eq_iff]

end EquivalenceCorrespondence

/-! ### 4. Speed Interval at `α = γ` Without Steepness `(2.2)` -/

section SpeedIntervalAlphaEqGamma

private lemma intervalIntegrable_of_branchLeftBound_ne_bot {D z : ℝ → ℝ} {a b l : ℝ} (hab : a < b)
    (hD : ContinuousOn D (Ioo a b)) (hz : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hl : branchLeftBound D z a b = (l : EReal)) :
    IntervalIntegrable (fun s ↦ D s / z s) volume ((a + b) / 2) b := by
  let m := (a + b) / 2; have ha_m : a < m := by dsimp [m]; linarith
  have hm_b : m < b := by dsimp [m]; linarith
  let bSeq : ℕ → ℝ := fun n ↦ b - (b - m) / ((n : ℝ) + 2)
  have hbSeq : ∀ n : ℕ, bSeq n ∈ Ioo m b := fun n ↦
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    ⟨by dsimp [bSeq]; linarith [div_lt_self (sub_pos.mpr hm_b) h2],
      by dsimp [bSeq]; linarith [div_pos (sub_pos.mpr hm_b) (zero_lt_one.trans h2)]⟩
  have hbTend : Tendsto bSeq atTop (𝓝 b) := by
    simpa [bSeq] using (tendsto_const_nhds (x := b)).sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hint_on : ∀ n, IntegrableOn (fun s ↦ D s / z s) (Ioc m (bSeq n)) volume := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hbSeq n).1.le).mp <|
      ((hD.div hz hz_ne).mono (uIcc_of_le (hbSeq n).1.le ▸
        Icc_subset_Ioo ha_m (hbSeq n).2)).intervalIntegrable
  have hbd : ∀ᶠ n in atTop, ∫ s in Ioc m (bSeq n), ‖D s / z s‖ ≤ -l :=
    Eventually.of_forall fun n ↦ by
      have hle : l ≤ branchTimeMap D z a b (bSeq n) := EReal.coe_le_coe_iff.mp
        (hl ▸ sInf_le ⟨_, ⟨bSeq n, ⟨ha_m.trans (hbSeq n).1, (hbSeq n).2⟩, rfl⟩, rfl⟩)
      have hneg_eq : ∫ s in Ioc m (bSeq n), ‖D s / z s‖ = -branchTimeMap D z a b (bSeq n) := by
        rw [branchTimeMap_apply, intervalIntegral.integral_of_le (hbSeq n).1.le, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs_neg : D s / z s < 0 := by
          simpa using inv_lt_zero.mpr (hneg s ⟨ha_m.trans hs.1, hs.2.trans_lt (hbSeq n).2⟩)
        rw [Real.norm_eq_abs, abs_of_neg hs_neg]
      linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm_b.le]
  exact integrableOn_Ioc_of_intervalIntegral_norm_bounded_right hint_on hbTend hbd

private lemma intervalIntegrable_of_branchRightBound_ne_top {D z : ℝ → ℝ} {a b r : ℝ}
    (hab : a < b) (hD : ContinuousOn D (Ioo a b)) (hz : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hr : branchRightBound D z a b = (r : EReal)) :
    IntervalIntegrable (fun s ↦ D s / z s) volume a ((a + b) / 2) := by
  let m := (a + b) / 2; have ha_m : a < m := by dsimp [m]; linarith
  have hm_b : m < b := by dsimp [m]; linarith
  let aSeq : ℕ → ℝ := fun n ↦ a + (m - a) / ((n : ℝ) + 2)
  have haSeq : ∀ n : ℕ, aSeq n ∈ Ioo a m := fun n ↦
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    ⟨by dsimp [aSeq]; linarith [div_pos (sub_pos.mpr ha_m) (zero_lt_one.trans h2)],
      by dsimp [aSeq]; linarith [div_lt_self (sub_pos.mpr ha_m) h2]⟩
  have haTend : Tendsto aSeq atTop (𝓝 a) := by
    simpa [aSeq] using (tendsto_const_nhds (x := a)).add (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hint_on : ∀ n, IntegrableOn (fun s ↦ D s / z s) (Ioc (aSeq n) m) volume := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (haSeq n).2.le).mp <|
      ((hD.div hz hz_ne).mono (uIcc_of_le (haSeq n).2.le ▸
        Icc_subset_Ioo (haSeq n).1 hm_b)).intervalIntegrable
  have hbd : ∀ᶠ n in atTop, ∫ s in Ioc (aSeq n) m, ‖D s / z s‖ ≤ r :=
    Eventually.of_forall fun n ↦ by
      have hle : branchTimeMap D z a b (aSeq n) ≤ r := EReal.coe_le_coe_iff.mp
        (hr ▸ le_sSup ⟨_, ⟨aSeq n, ⟨(haSeq n).1, (haSeq n).2.trans hm_b⟩, rfl⟩, rfl⟩)
      have hpos_eq : ∫ s in Ioc (aSeq n) m, ‖D s / z s‖ = branchTimeMap D z a b (aSeq n) := by
        rw [branchTimeMap_apply, intervalIntegral.integral_symm,
          intervalIntegral.integral_of_le (haSeq n).2.le, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs_neg : D s / z s < 0 := by
          simpa using inv_lt_zero.mpr (hneg s ⟨(haSeq n).1.trans hs.1, hs.2.trans_lt hm_b⟩)
        rw [Real.norm_eq_abs, abs_of_neg hs_neg]
      linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_m.le]
  exact integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hint_on haTend hbd

/-- **Speed interval property at `α = γ` without `(2.2)` (``,
``)**: if `α = γ` and `c₁, c₂ ∈ admissibleSpeedSet f D g` with `c₁ ≤ c ≤ c₂`, then
`c ∈ admissibleSpeedSet f D g`. -/
theorem isWavefront_mem_Icc_of_alpha_eq_gamma {f D g : ℝ → ℝ} {α γ c₁ c c₂ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hc₁ : c₁ ∈ admissibleSpeedSet f D g) (hc₂ : c₂ ∈ admissibleSpeedSet f D g)
    (h1 : c₁ ≤ c) (h2 : c ≤ c₂) :
    c ∈ admissibleSpeedSet f D g := by
  obtain ⟨φ₁, hwf₁⟩ := hc₁; obtain ⟨φ₂, hwf₂⟩ := hc₂
  obtain ⟨z₁, hz₁, hflux₁⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.ge hwf₁
  obtain ⟨z₂, hz₂, hflux₂⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.ge hwf₂
  have hα := hs.diffusivity.alpha_mem
  have hint₁ : IntervalIntegrable (fun s ↦ D s / z₁ s) volume (α / 2) α := by
    obtain ⟨_, ξ₁R, hξ₁_le, _, hIcc₁, hlt₁⟩ := wavefront_level_bounds_eq hwf₁ hα
    obtain ⟨_, hlb₁, _⟩ := branchProfile_agree_left_redSol hs hz₁ hwf₁ hflux₁
      (hIcc₁ ξ₁R ⟨hξ₁_le, le_rfl⟩) hlt₁
    simpa only [zero_add] using intervalIntegrable_of_branchLeftBound_ne_bot hα.1
      (hs.diffusivity.continuousOn.mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hα.2.le)))
      ((hz₁.1.mono (Icc_subset_Icc_right hα.2.le)).mono Ioo_subset_Icc_self)
      (fun t ht ↦ (hz₁.2.1 t ht).ne)
      (fun t ht ↦ div_neg_of_neg_of_pos (hz₁.2.1 t ht) (hs.diffusivity.pos_left ht)) hlb₁
  have hint₂ : IntervalIntegrable (fun s ↦ D s / z₂ s) volume α ((α + 1) / 2) := by
    obtain ⟨ξ₂L, _, hξ₂_le, hgt₂, hIcc₂, _⟩ := wavefront_level_bounds_eq hwf₂ hα
    obtain ⟨_, hrb₂, _⟩ := branchProfile_agree_right_redSol hs hz₂ hwf₂ hflux₂
      (hIcc₂ ξ₂L ⟨le_rfl, hξ₂_le⟩) hgt₂
    exact intervalIntegrable_of_branchRightBound_ne_top hα.2
      (hs.diffusivity.continuousOn.mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hα.1.le)))
      ((hz₂.1.mono (Icc_subset_Icc_left hα.1.le)).mono Ioo_subset_Icc_self)
      (fun t ht ↦ (hz₂.2.2.1 t ht).ne')
      (fun t ht ↦ div_neg_of_pos_of_neg (hz₂.2.2.1 t ht) (hs.diffusivity.neg_right ht)) hrb₂
  let qL : ℝ → ℝ := fun θ ↦ -(D (-θ) * g (-θ))
  let hL : ℝ → ℝ := fun θ ↦ -derivWithin f (Icc 0 1) (-θ)
  have hmapsL : MapsTo (fun θ : ℝ ↦ -θ) (Icc (-α) 0) (Icc 0 1) :=
    fun _ hθ ↦ ⟨by linarith [hθ.2], by linarith [hθ.1, hα.2]⟩
  have hhL : ContinuousOn hL (Icc (-α) 0) :=
    (hs.convection.continuousOn_derivWithin.comp continuous_neg.continuousOn hmapsL).neg
  have hqL : ContinuousOn qL (Icc (-α) 0) :=
    ((hs.diffusivity.continuousOn.comp continuous_neg.continuousOn hmapsL).mul
      (hs.reaction.continuousOn.comp continuous_neg.continuousOn hmapsL)).neg
  have hqL_pos : ∀ θ ∈ Ioo (-α) 0, 0 < qL θ := fun θ hθ ↦ neg_pos.mpr
    (mul_neg_of_pos_of_neg (hs.diffusivity.pos_left ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
      (hs.reaction.neg_left ⟨by linarith [hθ.2], by linarith [hθ.1, hαγ]⟩))
  have hnegL_of : ∀ {c₀ z₀}, IsFirstOrderRedSol f D g α c₀ z₀ →
      ODE.IsSingularFirstOrderNegSol qL hL (-α) 0 (-c₀) fun θ ↦ z₀ (-θ) := fun {c₀ z₀} hz₀ ↦
    ⟨neg_lt_zero.mpr hα.1, hz₀.1.comp continuous_neg.continuousOn hmapsL,
     fun θ hθ ↦ hz₀.2.1 (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
     fun θ hθ ↦ ((hz₀.2.2.2.2.2.2 (-θ) ⟨⟨by linarith [hθ.2], by linarith [hθ.1, hα.2]⟩,
       (by linarith [hθ.1] : -θ < α).ne⟩).comp θ (hasDerivAt_neg θ)).congr_deriv
       (by dsimp [hL, qL]; ring)⟩
  have hz₁L := ODE.eqOn_rightZeroSol_of_right_zero hhL hqL hqL_pos (hnegL_of hz₁)
    (by simp [hz₁.2.2.2.1])
  have hz₂L := ODE.eqOn_rightZeroSol_of_right_zero hhL hqL hqL_pos (hnegL_of hz₂)
    (by simp [hz₂.2.2.2.1])
  let wL := ODE.rightZeroSol qL hL (-α) 0 (-c)
  have hwL_sol := ODE.isSingularFirstOrderNegSol_rightZeroSol (neg_lt_zero.mpr hα.1) hhL hqL
    hqL_pos (-c)
  have hchainL : ∀ φ ∈ Icc 0 α, z₂ φ ≤ wL (-φ) ∧ wL (-φ) ≤ z₁ φ := fun φ hφ ↦ by
    have hθ : -φ ∈ Icc (-α) 0 := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have h1' := ODE.rightZeroSol_mono_c qL hL (-α) 0 (neg_le_neg h1) hθ
    have h2' := ODE.rightZeroSol_mono_c qL hL (-α) 0 (neg_le_neg h2) hθ
    rw [← hz₁L hθ] at h1'; rw [← hz₂L hθ] at h2'
    dsimp only at h1' h2'; rw [neg_neg] at h1' h2'; exact ⟨h2', h1'⟩
  let qR : ℝ → ℝ := fun θ ↦ -(D (1 - θ) * g (1 - θ))
  let hR : ℝ → ℝ := fun θ ↦ derivWithin f (Icc 0 1) (1 - θ)
  have hmapsR : MapsTo (fun θ : ℝ ↦ 1 - θ) (Icc 0 (1 - α)) (Icc 0 1) :=
    fun _ hθ ↦ ⟨by linarith [hθ.2, hα.1], by linarith [hθ.1]⟩
  have hcont_sub : Continuous (fun θ : ℝ ↦ 1 - θ) := by fun_prop
  have hhR : ContinuousOn hR (Icc 0 (1 - α)) :=
    hs.convection.continuousOn_derivWithin.comp hcont_sub.continuousOn hmapsR
  have hqR : ContinuousOn qR (Icc 0 (1 - α)) :=
    ((hs.diffusivity.continuousOn.comp hcont_sub.continuousOn hmapsR).mul
      (hs.reaction.continuousOn.comp hcont_sub.continuousOn hmapsR)).neg
  have hqR_pos : ∀ θ ∈ Ioo 0 (1 - α), 0 < qR θ := fun θ hθ ↦ neg_pos.mpr
    (mul_neg_of_neg_of_pos (hs.diffusivity.neg_right ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
      (hs.reaction.pos_right ⟨by linarith [hθ.2, hαγ], by linarith [hθ.1]⟩))
  have hnegR_of : ∀ {c₀ z₀}, IsFirstOrderRedSol f D g α c₀ z₀ →
      ODE.IsSingularFirstOrderNegSol qR hR 0 (1 - α) c₀ fun θ ↦ -z₀ (1 - θ) := fun {c₀ z₀} hz₀ ↦
    ⟨sub_pos.mpr hα.2, (hz₀.1.comp hcont_sub.continuousOn hmapsR).neg,
     fun θ hθ ↦ neg_lt_zero.mpr (hz₀.2.2.1 (1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩),
     fun θ hθ ↦ by
       have hne : z₀ (1 - θ) ≠ 0 :=
         (hz₀.2.2.1 (1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩).ne'
       exact (((hz₀.2.2.2.2.2.2 (1 - θ) ⟨⟨by linarith [hθ.2, hα.1], by linarith [hθ.1]⟩,
         show 1 - θ ≠ α by linarith [hθ.2]⟩).comp θ
         ((hasDerivAt_id' θ).const_sub 1)).neg).congr_deriv
         (by dsimp [hR, qR]; field_simp [hne])⟩
  have hz₁R := ODE.eqOn_rightZeroSol_of_right_zero hhR hqR hqR_pos (hnegR_of hz₁)
    (by simp [sub_sub_cancel, hz₁.2.2.2.2.1])
  have hz₂R := ODE.eqOn_rightZeroSol_of_right_zero hhR hqR hqR_pos (hnegR_of hz₂)
    (by simp [sub_sub_cancel, hz₂.2.2.2.2.1])
  let wR := ODE.rightZeroSol qR hR 0 (1 - α) c
  have hwR_sol := ODE.isSingularFirstOrderNegSol_rightZeroSol (sub_pos.mpr hα.2) hhR hqR hqR_pos c
  have hchainR : ∀ φ ∈ Icc α 1, z₂ φ ≤ -wR (1 - φ) ∧ -wR (1 - φ) ≤ z₁ φ := fun φ hφ ↦ by
    have hθ : 1 - φ ∈ Icc 0 (1 - α) := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have h1' := ODE.rightZeroSol_mono_c qR hR 0 (1 - α) h1 hθ
    have h2' := ODE.rightZeroSol_mono_c qR hR 0 (1 - α) h2 hθ
    rw [← hz₁R hθ] at h1'; rw [← hz₂R hθ] at h2'
    simp only [sub_sub_cancel] at h1' h2'; exact ⟨by linarith, by linarith⟩
  let zc : ℝ → ℝ := fun φ ↦ if φ ≤ α then wL (-φ) else -wR (1 - φ)
  have hzc_L : ∀ {φ}, φ ≤ α → zc φ = wL (-φ) := fun h ↦ ite_eq_left_iff.mpr fun h1 ↦ absurd h h1
  have hzc_R : ∀ {φ}, α < φ → zc φ = -wR (1 - φ) :=
    fun h ↦ ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h.not_ge
  have hwL_α : wL (-α) = 0 := by
    have := hchainL α ⟨hα.1.le, le_rfl⟩; linarith [hz₁.2.2.2.2.1, hz₂.2.2.2.2.1]
  have hwR_α : wR (1 - α) = 0 := ODE.rightZeroSol_right qR hR 0 (1 - α) c
  have hzc_α : zc α = 0 := by rw [hzc_L le_rfl, hwL_α]
  have hzc_0 : zc 0 = 0 := by rw [hzc_L hα.1.le, neg_zero]; exact ODE.rightZeroSol_right _ _ _ _ _
  have hzc_1 : zc 1 = 0 := by
    rw [hzc_R hα.2]; have := hchainR 1 ⟨hα.2.le, le_rfl⟩
    linarith [hz₁.2.2.2.2.2.1, hz₂.2.2.2.2.2.1]
  have hzc_cont : ContinuousOn zc (Icc 0 1) := by
    have hL_cont : ContinuousOn zc (Icc 0 α) :=
      (hwL_sol.continuousOn.comp continuous_neg.continuousOn
        (fun φ (hφ : φ ∈ Icc 0 α) ↦ ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)).congr
          fun _ ht ↦ hzc_L ht.2
    have hR_cont : ContinuousOn zc (Icc α 1) :=
      (hwR_sol.continuousOn.comp hcont_sub.continuousOn
        (fun φ (hφ : φ ∈ Icc α 1) ↦ ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)).neg.congr
          fun φ hφ ↦ (eq_or_lt_of_le hφ.1).elim
            (fun h ↦ by simp [← h, hzc_α, ODE.rightZeroSol_right]) hzc_R
    exact (hL_cont.union_of_isClosed hR_cont isClosed_Icc isClosed_Icc).mono
      fun φ hφ ↦ (le_total φ α).imp (fun h ↦ ⟨hφ.1, h⟩) fun h ↦ ⟨h, hφ.2⟩
  have hzc_sol : IsFirstOrderRedSol f D g α c zc := by
    refine ⟨hzc_cont, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, hzc_0, hzc_α, hzc_1, fun φ hφ ↦ ?_⟩
    · rw [hzc_L hφ.2.le]; exact hwL_sol.neg_on_Ioo ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    · rw [hzc_R hφ.1]
      exact neg_pos.mpr (hwR_sol.neg_on_Ioo ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)
    · rcases lt_or_gt_of_ne hφ.2 with hlt | hgt
      · have hev : zc =ᶠ[𝓝 φ] fun t ↦ wL (-t) :=
          eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ hzc_L ht.le
        have hd_neg : HasDerivAt (fun x : ℝ ↦ -x) (-1) φ := hasDerivAt_neg φ
        have hd := (hwL_sol.hasDerivAt ⟨by linarith [hlt], by linarith [hφ.1.1]⟩).comp φ hd_neg
        rw [hzc_L hlt.le]
        exact (hd.congr_of_eventuallyEq (by filter_upwards [hev] with t ht; exact ht)).congr_deriv
          (by dsimp only [wL, hL, qL]; simp only [neg_neg]; ring)
      · have hev : zc =ᶠ[𝓝 φ] fun t ↦ -wR (1 - t) :=
          eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ hzc_R ht
        have hd := ((hwR_sol.hasDerivAt ⟨by linarith [hφ.1.2], by linarith [hgt]⟩).comp φ
          ((hasDerivAt_id' φ).const_sub 1)).neg
        have hne : wR (1 - φ) ≠ 0 :=
          (hwR_sol.neg_on_Ioo ⟨by linarith [hφ.1.2], by linarith [hgt]⟩).ne
        rw [hzc_R hgt]
        exact (hd.congr_of_eventuallyEq
          (by filter_upwards [hev] with t ht; exact ht)).congr_deriv
          (by dsimp only [wR, hR, qR] at hne ⊢; simp only [sub_sub_cancel]; field_simp [hne])
  have hint_cL : IntervalIntegrable (fun s ↦ D s / zc s) volume (α / 2) α := by
    have hIoo_ae : volume.restrict (uIoc (α / 2) α) = volume.restrict (Ioo (α / 2) α) :=
      uIoc_of_le (a := α / 2) (b := α) (by linarith [hα.1]) ▸
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    refine hint₁.mono_fun ?_ ?_
    · rw [hIoo_ae]
      exact ((hs.diffusivity.continuousOn.mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc (half_pos hα.1).le hα.2.le))).div
        (hzc_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (half_pos hα.1).le hα.2.le)))
        fun s hm ↦ (hzc_sol.2.1 s ⟨(half_pos hα.1).trans hm.1, hm.2⟩).ne)
        |>.aestronglyMeasurable measurableSet_Ioo
    · rw [hIoo_ae]; filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hm
      have hs0α : s ∈ Ioo 0 α := ⟨(half_pos hα.1).trans hm.1, hm.2⟩
      have hDs := hs.diffusivity.pos_left hs0α; have hz₁s := hz₁.2.1 s hs0α
      have hle_neg : -z₁ s ≤ -zc s := by
        have := (hchainL s (Ioo_subset_Icc_self hs0α)).2; rw [hzc_L hs0α.2.le]; linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hDs,
        abs_of_neg (hzc_sol.2.1 s hs0α), abs_of_neg hz₁s]
      exact div_le_div_of_nonneg_left hDs.le (neg_pos.mpr hz₁s) hle_neg
  have hint_cR : IntervalIntegrable (fun s ↦ D s / zc s) volume α ((α + 1) / 2) := by
    have hIoo_ae : volume.restrict (uIoc α ((α + 1) / 2)) =
        volume.restrict (Ioo α ((α + 1) / 2)) :=
      uIoc_of_le (a := α) (b := (α + 1) / 2) (by linarith [hα.2]) ▸
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    refine hint₂.mono_fun ?_ ?_
    · rw [hIoo_ae]
      exact ((hs.diffusivity.continuousOn.mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc hα.1.le (by linarith [hα.2])))).div
        (hzc_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hα.1.le (by linarith [hα.2]))))
        fun s hm ↦ (hzc_sol.2.2.1 s ⟨hm.1, hm.2.trans (by linarith [hα.2])⟩).ne')
        |>.aestronglyMeasurable measurableSet_Ioo
    · rw [hIoo_ae]; filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hm
      have hsα1 : s ∈ Ioo α 1 := ⟨hm.1, hm.2.trans (by linarith [hα.2])⟩
      have hDs := hs.diffusivity.neg_right hsα1; have hz₂s := hz₂.2.2.1 s hsα1
      have hle_pos : z₂ s ≤ zc s := by
        have := (hchainR s (Ioo_subset_Icc_self hsα1)).1; rw [hzc_R hsα1.1]; exact this
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_neg hDs,
        abs_of_pos (hzc_sol.2.2.1 s hsα1), abs_of_pos hz₂s]
      exact div_le_div_of_nonneg_left (neg_pos.mpr hDs).le hz₂s hle_pos
  obtain ⟨φ, hwf, _⟩ := wavefront_of_firstOrderRedSol_of_integrable hs hzc_sol hint_cL hint_cR
  exact ⟨φ, hwf⟩

end SpeedIntervalAlphaEqGamma

end Papers.arxiv_2107_10530

end
