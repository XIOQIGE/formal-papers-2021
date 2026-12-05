module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.MomentBoundsAndErrata
public import Papers.arxiv_2111_04583.ReflectedFieldBounds
public import Papers.arxiv_2111_04583.CornerCompatibility
public import Papers.arxiv_2111_04583.MaxwellVolterra
public import TauCeti.Analysis.ODE.Gronwall.Interior

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Finite-Time Uniqueness and Non-Vacuous Smooth Plasma Initial Data

This module formalizes Section 6 finite-time uniqueness of classical $C^1$ solutions to the
axisymmetric relativistic Vlasov–Maxwell initial-boundary value problem (`ibvp_unique_on`,
`\eqref{uniqueness}`–`\eqref{ftilde}`) and constructs an explicit $C^2$ compactly supported
non-vacuous plasma setup (`plasmaBumpF0`, `exists_nonvacuous_plasma_setup`) for Jang, Strain, and
Wong (`arXiv:2111.04583`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».ibvp_unique_on`:
  uniqueness on $[0, T] \times [r_1, r_2] \times \mathbb{R}^2$ of classical $C^1$ solutions to
  `IsVlasovMaxwellIBVPOn` for compactly supported initial data `f₀` and $C^1$ external magnetic
  field `Bext`.
- `Papers.«arxiv-2111.04583».plasmaBumpF0`, `Papers.«arxiv-2111.04583».plasmaBumpF0_def`,
  `Papers.«arxiv-2111.04583».plasmaBumpF0_apply`,
  `Papers.«arxiv-2111.04583».exists_nonvacuous_plasma_setup`:
  concrete smooth non-negative compactly supported initial plasma configuration on $[1, 4]$ with
  strictly positive angular current, corner compatibility, and prototype base potential.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\eqref{uniqueness}`, `\eqref{ftilde}`, Section 6 Uniqueness (`mainNoColors.tex:1338-1360`):
  `ibvp_unique_on`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Backward characteristics, compact momentum support, and radial electric stability -/

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc_gu {a b u v : ℝ} {g g' : ℝ → ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hg : ∀ y ∈ Icc a b, HasDerivWithinAt g (g' y) (Icc a b) y)
    (hg' : ContinuousOn g' (Icc a b)) :
    (∫ y in u..v, g' y) = g v - g u := by
  rcases le_total u v with huv | hvu
  · exact integral_eq_sub_of_hasDerivWithinAt_Icc huv
      (fun y hy ↦ (hg y (Icc_subset_Icc hu.1 hv.2 hy)).mono (Icc_subset_Icc hu.1 hv.2))
      (hg'.mono (Icc_subset_Icc hu.1 hv.2))
  · rw [intervalIntegral.integral_symm,
      integral_eq_sub_of_hasDerivWithinAt_Icc hvu
        (fun y hy ↦ (hg y (Icc_subset_Icc hv.1 hu.2 hy)).mono (Icc_subset_Icc hv.1 hu.2))
        (hg'.mono (Icc_subset_Icc hv.1 hu.2))]
    ring

private lemma max_electric_norm_bound {r₁ r₂ T : ℝ} {Er Eθ : ℝ → ℝ → ℝ}
    (hEr : ContinuousOn (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hEθ : ContinuousOn (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂)) :
    ∃ ME ≥ 0,
      ∀ q ∈ Icc 0 T ×ˢ Icc r₁ r₂, Real.sqrt (Er q.1 q.2 ^ 2 + Eθ q.1 q.2 ^ 2) ≤ ME := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sqrt (Er q.1 q.2 ^ 2 + Eθ q.1 q.2 ^ 2))
      (Icc 0 T ×ˢ Icc r₁ r₂) := ((hEr.pow 2).add (hEθ.pow 2)).sqrt
  obtain ⟨ME₀, hME₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  exact ⟨max ME₀ 0, le_max_right _ _, fun q hq ↦
    (Real.le_norm_self _).trans ((hME₀ q hq).trans (le_max_left _ _))⟩

private lemma characteristic_norm_momentum_endpoint_bound {r₁ r₂ a t ME : ℝ}
    {Er Eθ Bbar : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hat : a ≤ t) (hME : 0 ≤ ME)
    (hchar : IsCharacteristicOn r₁ r₂ a t Er Eθ Bbar R P)
    (hEr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc a t ×ˢ Icc r₁ r₂))
    (hEθ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc a t ×ˢ Icc r₁ r₂))
    (hE : ∀ τ ∈ Icc a t, Real.sqrt (Er τ (R τ) ^ 2 + Eθ τ (R τ) ^ 2) ≤ ME) :
    ∀ u ∈ Icc a t, ∀ v ∈ Icc a t, ‖P u‖ ≤ ‖P v‖ + 2 * ME * (t - a) := by
  have hP_cont : ContinuousOn P (Icc a t) := hchar.continuousOn_P
  have hnorm_cont : ContinuousOn (fun u ↦ ‖P u‖) (Icc a t) :=
    continuous_norm.comp_continuousOn hP_cont
  have hne : ((fun u ↦ ‖P u‖) '' Icc a t).Nonempty := ⟨‖P t‖, t, right_mem_Icc.mpr hat, rfl⟩
  have hbdd : BddAbove ((fun u ↦ ‖P u‖) '' Icc a t) := isCompact_Icc.bddAbove_image hnorm_cont
  let MP : ℝ := sSup ((fun u ↦ ‖P u‖) '' Icc a t)
  have hle_MP : ∀ u ∈ Icc a t, ‖P u‖ ≤ MP := fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩
  have hMP_nn : 0 ≤ MP := (norm_nonneg _).trans (hle_MP t (right_mem_Icc.mpr hat))
  let g : ℝ → ℝ := fun u ↦ 2 * (P u 0 * Er u (R u) + P u 1 * Eθ u (R u))
  have hErR_cont : ContinuousOn (fun u ↦ Er u (R u)) (Icc a t) :=
    hEr_cont.comp (continuousOn_id.prodMk hchar.continuousOn_R) fun u hu ↦ ⟨hu, (hchar u hu).1⟩
  have hEθR_cont : ContinuousOn (fun u ↦ Eθ u (R u)) (Icc a t) :=
    hEθ_cont.comp (continuousOn_id.prodMk hchar.continuousOn_R) fun u hu ↦ ⟨hu, (hchar u hu).1⟩
  have hP0_cont : ContinuousOn (fun u ↦ P u 0) (Icc a t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hP_cont
  have hP1_cont : ContinuousOn (fun u ↦ P u 1) (Icc a t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hP_cont
  have hg_cont : ContinuousOn g (Icc a t) :=
    continuousOn_const.mul ((hP0_cont.mul hErR_cont).add (hP1_cont.mul hEθR_cont))
  have hg_bound : ∀ u ∈ Icc a t, |g u| ≤ 2 * ME * MP := fun u hu ↦ by
    have hcs := abs_real_inner_le_norm (vec2 (Er u (R u)) (Eθ u (R u))) (P u)
    rw [inner_vec2_eq, vec2_zero_apply, vec2_one_apply, mul_comm (Er u (R u)),
      mul_comm (Eθ u (R u))] at hcs
    have hE_norm : ‖vec2 (Er u (R u)) (Eθ u (R u))‖ ≤ ME := by rw [norm_vec2]; exact hE u hu
    have hprod := mul_le_mul hE_norm (hle_MP u hu) (norm_nonneg _) hME
    dsimp only [g]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, right_mem_Icc.mpr hat⟩ hnorm_cont
  have hMP_eq : MP = ‖P τ₀‖ :=
    le_antisymm (csSup_le hne fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hmax hu) (le_csSup hbdd ⟨τ₀, hτ₀, rfl⟩)
  intro u hu v hv
  have hsq_le : ‖P τ₀‖ ^ 2 ≤ ‖P v‖ ^ 2 + 2 * ME * MP * (t - a) := by
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc_gu hv hτ₀
      (fun _ hs ↦ hasDerivWithinAt_norm_momentum_sq hchar hs) hg_cont
    have hint_le : |∫ s in v..τ₀, g s| ≤ 2 * ME * MP * (t - a) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := τ₀)
        (C := 2 * ME * MP) fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact hg_bound s (uIcc_subset_Icc hv hτ₀ (uIoc_subset_uIcc hs))
      rw [Real.norm_eq_abs] at hbd
      have hsub : |τ₀ - v| ≤ t - a :=
        abs_sub_le_iff.mpr ⟨by linarith [hτ₀.2, hv.1], by linarith [hv.2, hτ₀.1]⟩
      exact hbd.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    linarith [(le_abs_self (∫ s in v..τ₀, g s)).trans hint_le]
  have hMP_le : MP ≤ ‖P v‖ + 2 * ME * (t - a) := by
    by_cases hle0 : MP ≤ ‖P v‖
    · have htail_nn : 0 ≤ 2 * ME * (t - a) := by positivity
      linarith
    · push Not at hle0
      have hMP_pos : 0 < MP := lt_of_le_of_lt (norm_nonneg _) hle0
      have hquad : MP * MP ≤ (‖P v‖ + 2 * ME * (t - a)) * MP := by
        rw [← hMP_eq, sq MP, sq ‖P v‖] at hsq_le
        have hpv_le := mul_le_mul_of_nonneg_left hle0.le (norm_nonneg (P v))
        linarith
      exact le_of_mul_le_mul_right hquad hMP_pos
  exact (hle_MP u hu).trans hMP_le

private lemma exists_backward_clamped_characteristic_general {r₁ r₂ T ME : ℝ}
    {Er Eθ Bbar : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hME : 0 ≤ ME)
    (hEr : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hEθ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hBbar : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bbar q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hE : ∀ q ∈ Icc 0 T ×ˢ Icc r₁ r₂, Real.sqrt (Er q.1 q.2 ^ 2 + Eθ q.1 q.2 ^ 2) ≤ ME)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) (p : Vec2) :
    ∃ (aStar : ℝ) (R : ℝ → ℝ) (P : ℝ → Vec2),
      aStar ∈ Icc 0 t ∧
      IsCharacteristicOn r₁ r₂ aStar t Er Eθ Bbar R P ∧
      R t = r ∧ P t = p ∧
      (0 < aStar → (R aStar = r₁ ∧ 0 ≤ P aStar 0) ∨ (R aStar = r₂ ∧ P aStar 0 ≤ 0)) ∧
      ∀ τ ∈ Icc aStar t, ‖P τ‖ ≤ ‖p‖ + 2 * ME * t := by
  have ht0 : 0 ≤ t := ht.1
  let p_max : ℝ := ‖p‖ + 2 * ME * t + 1
  have hp_max_nn : 0 ≤ p_max := by dsimp only [p_max]; positivity
  let F := clampedCharField r₁ r₂ r₁ r₂ p_max Er Eθ Bbar
  obtain ⟨hF_cont, K, _, hF_lip⟩ :=
    continuousOn_and_lipschitz_clampedCharField hr₁ hr hT hp_max_nn hEr hEθ hBbar
  let γ : ℝ → ℝ × Vec2 := ODE.nonautFlow F 0 T t (r, p)
  let R : ℝ → ℝ := fun τ ↦ (γ τ).1
  let P : ℝ → Vec2 := fun τ ↦ (γ τ).2
  have hγ_init : γ t = (r, p) := ODE.nonautFlow_init F ht (r, p)
  have hγ_cont : ContinuousOn γ (Icc 0 T) := ODE.continuousOn_nonautFlow ht hF_cont hF_lip (r, p)
  have hR_cont : ContinuousOn R (Icc 0 T) := continuous_fst.comp_continuousOn hγ_cont
  have hP_cont : ContinuousOn P (Icc 0 T) := continuous_snd.comp_continuousOn hγ_cont
  have hγ_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt γ (F τ (γ τ)) (Icc 0 T) τ :=
    fun τ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ht hF_cont hF_lip (r, p) hτ
  have hRt : R t = r := congrArg Prod.fst hγ_init
  have hPt : P t = p := congrArg Prod.snd hγ_init
  have hchar_on_sub : ∀ {a : ℝ}, a ∈ Icc 0 t →
      (∀ τ ∈ Icc a t, R τ ∈ Icc r₁ r₂ ∧ ‖P τ‖ ≤ p_max) →
      IsCharacteristicOn r₁ r₂ a t Er Eθ Bbar R P := fun {a} ha hbox τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T := ⟨ha.1.trans hτ.1, hτ.2.trans ht.2⟩
    have hsub : Icc a t ⊆ Icc 0 T := fun u hu ↦ ⟨ha.1.trans hu.1, hu.2.trans ht.2⟩
    have hd := (hγ_deriv τ hτT).mono hsub
    dsimp only [F] at hd
    rw [clampedCharField_eq_of_mem le_rfl le_rfl hp_max_nn Er Eθ Bbar τ
      (hbox τ hτ).1 (hbox τ hτ).2] at hd
    exact ⟨(hbox τ hτ).1,
      (ContinuousLinearMap.fst ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt τ hd,
      (ContinuousLinearMap.snd ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt τ hd⟩
  let G : Set ℝ := {a ∈ Icc 0 t | ∀ τ ∈ Icc a t, R τ ∈ Icc r₁ r₂ ∧ ‖P τ‖ ≤ p_max}
  have ht_mem_G : t ∈ G := ⟨right_mem_Icc.mpr ht0, fun τ hτ ↦ by
    have hτt : τ = t := le_antisymm hτ.2 hτ.1
    subst τ
    exact ⟨hRt ▸ hr_mem, by
      rw [hPt]; dsimp only [p_max]; linarith [show 0 ≤ 2 * ME * t by positivity]⟩⟩
  have hG_bdd : BddBelow G := ⟨0, fun _ ha ↦ ha.1.1⟩
  let aStar : ℝ := sInf G
  have haStar_Icc : aStar ∈ Icc 0 t :=
    ⟨le_csInf ⟨t, ht_mem_G⟩ fun _ ha ↦ ha.1.1, csInf_le hG_bdd ht_mem_G⟩
  have hIoc_aStar : ∀ τ ∈ Ioc aStar t, R τ ∈ Icc r₁ r₂ ∧ ‖P τ‖ ≤ p_max := fun τ hτ ↦ by
    obtain ⟨a, haG, hlt⟩ := (csInf_lt_iff hG_bdd ⟨t, ht_mem_G⟩).mp hτ.1
    exact haG.2 τ ⟨hlt.le, hτ.2⟩
  have haStar_in_G : aStar ∈ G := by
    rcases eq_or_lt_of_le haStar_Icc.2 with hteq | haStar_lt_t
    · exact hteq ▸ ht_mem_G
    · have hIcc_gt : Icc 0 T ∈ 𝓝[>] aStar := Filter.mem_of_superset (Icc_mem_nhdsGT haStar_lt_t)
        fun _ hu ↦ ⟨haStar_Icc.1.trans hu.1, hu.2.trans ht.2⟩
      have hR_aStar : R aStar ∈ Icc r₁ r₂ := isClosed_Icc.mem_of_tendsto
        ((hR_cont aStar ⟨haStar_Icc.1, haStar_Icc.2.trans ht.2⟩).mono_of_mem_nhdsWithin hIcc_gt)
        (Filter.Eventually.mono (Ioc_mem_nhdsGT haStar_lt_t) fun u hu ↦ (hIoc_aStar u hu).1)
      have hP_aStar : ‖P aStar‖ ≤ p_max := isClosed_Iic.mem_of_tendsto
        (((continuous_norm.comp_continuousOn hP_cont) aStar
          ⟨haStar_Icc.1, haStar_Icc.2.trans ht.2⟩).mono_of_mem_nhdsWithin hIcc_gt)
        (Filter.Eventually.mono (Ioc_mem_nhdsGT haStar_lt_t) fun u hu ↦ (hIoc_aStar u hu).2)
      refine ⟨haStar_Icc, fun τ hτ ↦ ?_⟩
      rcases eq_or_lt_of_le hτ.1 with rfl | hgt
      · exact ⟨hR_aStar, hP_aStar⟩
      · exact hIoc_aStar τ ⟨hgt, hτ.2⟩
  have hchar_aStar := hchar_on_sub haStar_Icc haStar_in_G.2
  have hP_bd : ∀ τ ∈ Icc aStar t, ‖P τ‖ ≤ ‖p‖ + 2 * ME * t := fun τ hτ ↦ by
    have hsub_prod : Icc aStar t ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ :=
      fun q hq ↦ ⟨⟨haStar_Icc.1.trans hq.1.1, hq.1.2.trans ht.2⟩, hq.2⟩
    have hb := characteristic_norm_momentum_endpoint_bound haStar_Icc.2 hME hchar_aStar
      (hEr.continuousOn.mono hsub_prod) (hEθ.continuousOn.mono hsub_prod)
      (fun u hu ↦ hE (u, R u) ⟨⟨haStar_Icc.1.trans hu.1, hu.2.trans ht.2⟩,
        (hchar_aStar u hu).1⟩) τ hτ t (right_mem_Icc.mpr haStar_Icc.2)
    rw [hPt] at hb
    linarith [show 2 * ME * (t - aStar) ≤ 2 * ME * t by nlinarith [haStar_Icc.1]]
  refine ⟨aStar, R, P, haStar_Icc, hchar_aStar, hRt, hPt, fun haStar_pos ↦ ?_, hP_bd⟩
  have haStar_T : aStar ∈ Icc 0 T := ⟨haStar_Icc.1, haStar_Icc.2.trans ht.2⟩
  have hIcc_lt : Icc 0 T ∈ 𝓝[<] aStar := Filter.mem_of_superset (Icc_mem_nhdsLT haStar_pos)
    fun _ hu ↦ ⟨hu.1, hu.2.trans haStar_T.2⟩
  have hR_lim : Tendsto R (𝓝[<] aStar) (𝓝 (R aStar)) :=
    (hR_cont aStar haStar_T).mono_of_mem_nhdsWithin hIcc_lt
  have hP_ev : ∀ᶠ τ in 𝓝[<] aStar, ‖P τ‖ ≤ p_max := by
    have hP_lim : Tendsto (fun u ↦ ‖P u‖) (𝓝[<] aStar) (𝓝 ‖P aStar‖) :=
      ((continuous_norm.comp_continuousOn hP_cont) aStar
        haStar_T).mono_of_mem_nhdsWithin hIcc_lt
    have hPa := hP_bd aStar (left_mem_Icc.mpr haStar_Icc.2)
    exact (hP_lim.eventually (Iio_mem_nhds (by dsimp only [p_max]; linarith))).mono fun _ h ↦ h.le
  have hRaStar_mem := (haStar_in_G.2 aStar (left_mem_Icc.mpr haStar_Icc.2)).1
  have hslope_lim : Tendsto (slope R aStar) (𝓝[<] aStar) (𝓝 (relVelR (P aStar))) := by
    have hdT := (ContinuousLinearMap.fst ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt aStar
      (hγ_deriv aStar haStar_T)
    dsimp only [F] at hdT
    rw [clampedCharField_eq_of_mem le_rfl le_rfl hp_max_nn Er Eθ Bbar aStar
      hRaStar_mem (haStar_in_G.2 aStar (left_mem_Icc.mpr haStar_Icc.2)).2] at hdT
    have hle_nhds : 𝓝[<] aStar ≤ 𝓝[Icc 0 T \ {aStar}] aStar :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT haStar_pos)
        fun u hu ↦ ⟨⟨hu.1.le, hu.2.le.trans haStar_T.2⟩, hu.2.ne⟩)
    exact (hasDerivWithinAt_iff_tendsto_slope.mp hdT).mono_left hle_nhds
  have hcontra : (∀ᶠ τ in 𝓝[<] aStar, R τ ∈ Icc r₁ r₂) → False := fun hR_ev ↦ by
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp (hR_ev.and hP_ev)
    let a' : ℝ := max 0 ((aStar - ε + aStar) / 2)
    have ha'_lt : a' < aStar := max_lt haStar_pos (by linarith)
    have ha'_mem_G : a' ∈ G := ⟨⟨le_max_left _ _, ha'_lt.le.trans haStar_Icc.2⟩, fun τ hτ ↦ by
      rcases le_or_gt aStar τ with hge | hlt
      · exact haStar_in_G.2 τ ⟨hge, hτ.2⟩
      · have hdist : dist τ aStar < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
          linarith [le_max_right 0 ((aStar - ε + aStar) / 2), hτ.1]
        exact hε ⟨Metric.mem_ball.mpr hdist, hlt⟩⟩
    exact not_lt_of_ge (csInf_le hG_bdd ha'_mem_G) ha'_lt
  rcases eq_or_lt_of_le hRaStar_mem.1 with hr1_eq | hr1_lt
  · refine Or.inl ⟨hr1_eq.symm, ?_⟩
    by_contra hP0_lt
    push Not at hP0_lt
    have hvel_neg : relVelR (P aStar) < 0 := by
      rw [relVelR_apply]
      exact div_neg_of_neg_of_pos hP0_lt (MeasureTheory.lorentzFactor_pos (P aStar))
    refine hcontra (((hslope_lim.eventually (Iio_mem_nhds hvel_neg)).and
      self_mem_nhdsWithin).and (hR_lim.eventually (Iio_mem_nhds (hr1_eq ▸ hr))) |>.mono
      fun τ ⟨⟨hsl, hτ_lt⟩, hr2⟩ ↦ ?_)
    rw [slope_def_field] at hsl
    have hsub_neg : τ - aStar < 0 := sub_neg.mpr hτ_lt
    have hnum_pos : 0 < R τ - R aStar :=
      (div_neg_iff.mp hsl).elim And.left fun ⟨_, hb⟩ ↦ by linarith
    exact ⟨by linarith [hr1_eq], hr2.le⟩
  · rcases eq_or_lt_of_le hRaStar_mem.2 with hr2_eq | hr2_lt
    · refine Or.inr ⟨hr2_eq, ?_⟩
      by_contra hP0_gt
      push Not at hP0_gt
      have hvel_pos : 0 < relVelR (P aStar) := by
        rw [relVelR_apply]
        exact div_pos hP0_gt (MeasureTheory.lorentzFactor_pos (P aStar))
      refine hcontra (((hslope_lim.eventually (Ioi_mem_nhds hvel_pos)).and
        self_mem_nhdsWithin).and (hR_lim.eventually (Ioi_mem_nhds (hr2_eq ▸ hr))) |>.mono
        fun τ ⟨⟨hsl, hτ_lt⟩, hr1⟩ ↦ ?_)
      rw [slope_def_field] at hsl
      have hsub_neg : τ - aStar < 0 := sub_neg.mpr hτ_lt
      have hnum_neg : R τ - R aStar < 0 :=
        (div_pos_iff.mp hsl).elim (fun ⟨_, hb⟩ ↦ by linarith) And.left
      exact ⟨hr1.le, by linarith [hr2_eq]⟩
    · exact False.elim (hcontra ((hR_lim.eventually (Ioo_mem_nhds hr1_lt hr2_lt)).mono
        fun _ h ↦ ⟨h.1.le, h.2.le⟩))

private lemma compact_momentum_support_of_ibvp {r₁ r₂ T lam δ₀ M₀ : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hBext : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B) :
    ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0 := by
  obtain ⟨hvlasov, hmax, hf₀, _, _, _, _, hbc⟩ := isVlasovMaxwellIBVPOn_iff.mp hibvp
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, _, _, _, _⟩ := isMaxwellSolutionOn_def r₁ r₂ T f Er Eθ B ▸ hmax
  obtain ⟨ME, hME_nn, hE_bound⟩ := max_electric_norm_bound hEr_c1.continuousOn hEθ_c1.continuousOn
  let Rp : ℝ := max M₀ 0 + 2 * ME * T
  have hRp_nn : 0 ≤ Rp := by dsimp only [Rp]; positivity
  refine ⟨Rp, hRp_nn, fun t ht r hr_mem p hp_gt ↦ ?_⟩
  by_contra hf_ne
  obtain ⟨aStar, R, P, haStar, hchar, hRt, hPt, hbdry_exit, _⟩ :=
    exists_backward_clamped_characteristic_general hr₁ hr hT hME_nn hEr_c1 hEθ_c1
      (Bbar := fun τ s ↦ B τ s + Bext τ s) (hB_c1.add hBext) hE_bound ht hr_mem p
  have hconst := vlasov_const_along_characteristic hr haStar.2
    (fun u hu ↦ ⟨haStar.1.trans hu.1, hu.2.trans ht.2⟩) hvlasov hchar t
    (right_mem_Icc.mpr haStar.2)
  rw [hRt, hPt] at hconst
  rcases eq_or_lt_of_le haStar.1 with h0eq | haStar_pos
  · have hsub_prod : Icc 0 t ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ :=
      fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, hq.2⟩
    have hchar0 : IsCharacteristicOn r₁ r₂ 0 t Er Eθ (fun τ s ↦ B τ s + Bext τ s) R P :=
      h0eq ▸ hchar
    have hb := characteristic_norm_momentum_endpoint_bound ht.1 hME_nn hchar0
      (hEr_c1.continuousOn.mono hsub_prod) (hEθ_c1.continuousOn.mono hsub_prod)
      (fun u hu ↦ hE_bound (u, R u) ⟨⟨hu.1, hu.2.trans ht.2⟩, (hchar0 u hu).1⟩)
      t (right_mem_Icc.mpr ht.1) 0 (left_mem_Icc.mpr ht.1)
    rw [hPt] at hb
    have hRa0_mem : R 0 ∈ Icc r₁ r₂ := (hchar0 0 (left_mem_Icc.mpr ht.1)).1
    have hf₀_ne : f₀ (R 0) (P 0) ≠ 0 := by
      have h0eq_eval : f 0 (R 0) (P 0) = f t r p := by
        have hc := h0eq ▸ hconst
        exact hc.symm
      rw [← hf₀ (R 0) hRa0_mem (P 0), h0eq_eval]
      exact hf_ne
    have hP0_le : ‖P 0‖ ≤ M₀ := (hasInitialSupport_iff.mp hsupp₀ (R 0) (P 0) hf₀_ne).2
    have hM₀_le : M₀ ≤ max M₀ 0 := le_max_left _ _
    have hmt_le : 2 * ME * t ≤ 2 * ME * T := by nlinarith [ht.2]
    dsimp only [Rp] at hp_gt
    linarith
  · have haStar_T : aStar ∈ Icc 0 T := ⟨haStar.1, haStar.2.trans ht.2⟩
    have hf_aStar_ne : f aStar (R aStar) (P aStar) ≠ 0 := hconst ▸ hf_ne
    rcases hbdry_exit haStar_pos with ⟨hR1, hP0⟩ | ⟨hR2, hP0⟩
    · exact hf_aStar_ne (hR1 ▸ (hbc aStar haStar_T (P aStar)).1 hP0)
    · exact hf_aStar_ne (hR2 ▸ (hbc aStar haStar_T (P aStar)).2 hP0)

private lemma fderiv_slice_eq_fderivWithin {r₁ r₂ T₀ : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ))
    {t r : ℝ} (ht : t ∈ Icc 0 T₀) (hr_m : r ∈ Icc r₁ r₂) (p v : Vec2) :
    fderiv ℝ (fun q : Vec2 ↦ f t r q) p v =
      fderivWithin ℝ (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
        (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ) (t, r, p) (0, 0, v) := by
  let S : Set (ℝ × ℝ × Vec2) := Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ
  let ι : Vec2 →L[ℝ] ℝ × ℝ × Vec2 :=
    (0 : Vec2 →L[ℝ] ℝ).prod ((0 : Vec2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec2))
  have hin : HasFDerivAt (fun q : Vec2 ↦ (t, r, q)) ι p :=
    (hasFDerivAt_const t p).prodMk ((hasFDerivAt_const r p).prodMk (hasFDerivAt_id _))
  have hmaps : MapsTo (fun q : Vec2 ↦ (t, r, q)) univ S := fun _ _ ↦ ⟨ht, hr_m, mem_univ _⟩
  have hFL := (hf.differentiableOn (by simp) (t, r, p) ⟨ht, hr_m, mem_univ _⟩).hasFDerivWithinAt
  have hq : HasFDerivAt (fun q : Vec2 ↦ f t r q)
      ((fderivWithin ℝ (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2) S (t, r, p)).comp ι) p := by
    rw [← hasFDerivWithinAt_univ]
    exact hFL.comp p hin.hasFDerivWithinAt hmaps
  simpa [ι] using DFunLike.congr_fun hq.fderiv v

private lemma abs_integral_diff_ball_le {Rp M : ℝ} (hRp : 0 ≤ Rp) (hM : 0 ≤ M)
    {w : Vec2 → ℝ} (hw_cont : Continuous w) (hw_le : ∀ p : Vec2, |w p| ≤ M)
    {g₁ g₂ : Vec2 → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hsupp₁ : ∀ p : Vec2, Rp < ‖p‖ → g₁ p = 0)
    (hsupp₂ : ∀ p : Vec2, Rp < ‖p‖ → g₂ p = 0)
    {u : ℝ} (hdiff : ∀ p ∈ closedBall (0 : Vec2) Rp, |g₁ p - g₂ p| ≤ u) :
    |(∫ p : Vec2, w p * g₁ p) - ∫ p : Vec2, w p * g₂ p| ≤ Real.pi * Rp ^ 2 * M * u := by
  have hint₁ : Integrable (fun p : Vec2 ↦ w p * g₁ p) volume :=
    integrable_vec2_of_norm_gt (hw_cont.mul hg₁) hRp fun p hp ↦ by rw [hsupp₁ p hp, mul_zero]
  have hint₂ : Integrable (fun p : Vec2 ↦ w p * g₂ p) volume :=
    integrable_vec2_of_norm_gt (hw_cont.mul hg₂) hRp fun p hp ↦ by rw [hsupp₂ p hp, mul_zero]
  have hzero_out : ∀ p ∉ closedBall (0 : Vec2) Rp, w p * g₁ p - w p * g₂ p = 0 := fun p hp ↦ by
    have hgt : Rp < ‖p‖ := not_le.mp fun hle ↦
      hp (by simpa only [mem_closedBall, dist_zero_right] using hle)
    simp [hsupp₁ p hgt, hsupp₂ p hgt]
  rw [← MeasureTheory.integral_sub hint₁ hint₂, ← Real.norm_eq_abs,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (s := closedBall (0 : Vec2) Rp)
    (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec2)) (r := Rp))
    (fun p hp ↦ show ‖w p * g₁ p - w p * g₂ p‖ ≤ M * u by
      rw [Real.norm_eq_abs, show w p * g₁ p - w p * g₂ p = w p * (g₁ p - g₂ p) by ring, abs_mul]
      exact mul_le_mul (hw_le p) (hdiff p hp) (abs_nonneg _) hM)
  have hvol : volume.real (closedBall (0 : Vec2) Rp) = Real.pi * Rp ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two (0 : Vec2) Rp,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hRp,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [hvol] at hbd
  nlinarith

private lemma abs_sub_radialElectric_of_maxwell_le {r₁ r₂ T₀ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    {ρ₁ Jr₁ Jθ₁ Er₁ Eθ₁ B₁ ρ₂ Jr₂ Jθ₂ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsLinearMaxwellSolutionOn r₁ r₂ T₀ ρ₁ Jr₁ Jθ₁ Er₁ Eθ₁ B₁)
    (hsol₂ : IsLinearMaxwellSolutionOn r₁ r₂ T₀ ρ₂ Jr₂ Jθ₂ Er₂ Eθ₂ B₂)
    (hEr₀ : Er₁ 0 r₁ = Er₂ 0 r₁)
    {Mρ MJr : ℝ → ℝ}
    (_hρ_cont : ContinuousOn Mρ (Icc 0 T₀)) (hJr_cont : ContinuousOn MJr (Icc 0 T₀))
    (hdiff_ρ : ∀ τ ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, |ρ₁ τ r - ρ₂ τ r| ≤ Mρ τ)
    (hdiff_Jr : ∀ τ ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, |Jr₁ τ r - Jr₂ τ r| ≤ MJr τ)
    {t R : ℝ} (ht : t ∈ Icc 0 T₀) (hR : R ∈ Icc r₁ r₂) :
    |Er₁ t R - Er₂ t R| ≤
      (∫ τ in (0 : ℝ)..t, MJr τ) + ((r₂ ^ 2 - r₁ ^ 2) / (2 * r₁)) * Mρ t := by
  obtain ⟨hEr₁, _, _, hG₁, hA₁, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hsol₁
  obtain ⟨hEr₂, _, _, hG₂, hA₂, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hsol₂
  have hr₁_mem : r₁ ∈ Icc r₁ r₂ := ⟨le_rfl, hr.le⟩
  obtain ⟨hdEr_t_c, _, _, _⟩ := partials_of_contDiffOn_rect (u := fun τ s ↦ Er₁ τ s - Er₂ τ s)
    hT₀ hr (hEr₁.sub hEr₂)
  obtain ⟨_, hdrEr_r_c, _, _⟩ := partials_of_contDiffOn_rect
    (u := fun τ s ↦ s * (Er₁ τ s - Er₂ τ s)) hT₀ hr (contDiffOn_snd.mul (hEr₁.sub hEr₂))
  have hd_t_eq : ∀ τ ∈ Icc 0 T₀,
      HasDerivWithinAt (fun u ↦ Er₁ u r₁ - Er₂ u r₁) (-(Jr₁ τ r₁ - Jr₂ τ r₁)) (Icc 0 T₀) τ :=
    fun τ hτ ↦ ((hasDerivWithinAt_fst_of_contDiffOn_prod hT₀ hr hEr₁ hτ hr₁_mem).sub
      (hasDerivWithinAt_fst_of_contDiffOn_prod hT₀ hr hEr₂ hτ hr₁_mem)).congr_deriv (by
        rw [hA₁ τ hτ r₁ hr₁_mem, hA₂ τ hτ r₁ hr₁_mem]; ring)
  have hd_t_cont : ContinuousOn (fun τ ↦ -(Jr₁ τ r₁ - Jr₂ τ r₁)) (Icc 0 T₀) :=
    (hdEr_t_c.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hr₁_mem⟩).congr
      fun τ hτ ↦ ((hd_t_eq τ hτ).derivWithin (uniqueDiffOn_Icc hT₀ τ hτ)).symm
  have hftc_r₁ : Er₁ t r₁ - Er₂ t r₁ = ∫ τ in (0 : ℝ)..t, -(Jr₁ τ r₁ - Jr₂ τ r₁) := by
    have hev := integral_eq_sub_of_hasDerivWithinAt_Icc ht.1
      (fun τ hτ ↦ (hd_t_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
      (hd_t_cont.mono (Icc_subset_Icc_right ht.2))
    rw [hEr₀, sub_self, sub_zero] at hev
    exact hev.symm
  have hbd_r₁ : |Er₁ t r₁ - Er₂ t r₁| ≤ ∫ τ in (0 : ℝ)..t, MJr τ := by
    rw [hftc_r₁, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1
        ((hd_t_cont.mono (Icc_subset_Icc_right ht.2)).norm.intervalIntegrable_of_Icc ht.1)
        ((hJr_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_neg]
          exact hdiff_Jr τ ⟨hτ.1, hτ.2.trans ht.2⟩ r₁ hr₁_mem)
  have hd_r_eq : ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * (Er₁ t s - Er₂ t s)) (r * (ρ₁ t r - ρ₂ t r)) (Icc r₁ r₂) r :=
    fun r hr_m ↦ by
      have h1 := hasDerivWithinAt_snd_of_contDiffOn_prod
        (u := fun τ s ↦ s * Er₁ τ s) hT₀ hr (contDiffOn_snd.mul hEr₁) ht hr_m
      have h2 := hasDerivWithinAt_snd_of_contDiffOn_prod
        (u := fun τ s ↦ s * Er₂ τ s) hT₀ hr (contDiffOn_snd.mul hEr₂) ht hr_m
      refine ((h1.sub h2).congr (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring)
        (by dsimp only [Pi.sub_apply]; ring)).congr_deriv ?_
      have hg1 := congrArg (r * ·) (hG₁ t ht r hr_m)
      have hg2 := congrArg (r * ·) (hG₂ t ht r hr_m)
      field_simp [(hr₁.trans_le hr_m.1).ne'] at hg1 hg2
      linarith
  have hd_r_cont : ContinuousOn (fun r ↦ r * (ρ₁ t r - ρ₂ t r)) (Icc r₁ r₂) :=
    (hdrEr_r_c.comp (continuousOn_const.prodMk continuousOn_id) fun r hr_m ↦ ⟨ht, hr_m⟩).congr
      fun r hr_m ↦ ((hd_r_eq r hr_m).derivWithin (uniqueDiffOn_Icc hr r hr_m)).symm
  have hftc_R : R * (Er₁ t R - Er₂ t R) - r₁ * (Er₁ t r₁ - Er₂ t r₁) =
      ∫ r in r₁..R, r * (ρ₁ t r - ρ₂ t r) :=
    (integral_eq_sub_of_hasDerivWithinAt_Icc_gu hr₁_mem hR hd_r_eq hd_r_cont).symm
  have hMρ_nn : 0 ≤ Mρ t := (abs_nonneg _).trans (hdiff_ρ t ht r₁ hr₁_mem)
  have hbd_int : |∫ r in r₁..R, r * (ρ₁ t r - ρ₂ t r)| ≤ ((r₂ ^ 2 - r₁ ^ 2) / 2) * Mρ t := by
    rw [← Real.norm_eq_abs]
    have h1 := (intervalIntegral.norm_integral_le_integral_norm hR.1).trans
      (intervalIntegral.integral_mono_on hR.1
        ((hd_r_cont.mono (Icc_subset_Icc le_rfl hR.2)).norm.intervalIntegrable_of_Icc
          (μ := volume) hR.1)
        ((continuous_id.fun_mul continuous_const).intervalIntegrable (μ := volume) r₁ R)
        fun r hr_m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hr₁.trans_le hr_m.1)]
          exact mul_le_mul_of_nonneg_left
            (hdiff_ρ t ht r ⟨hr_m.1, hr_m.2.trans hR.2⟩) (hr₁.le.trans hr_m.1))
    have heval : (∫ r in r₁..R, r * Mρ t) = ((R ^ 2 - r₁ ^ 2) / 2) * Mρ t := by
      have hprim : ∀ r : ℝ, HasDerivAt (fun x ↦ (x ^ 2 / 2) * Mρ t) (r * Mρ t) r := fun r ↦ by
        convert (((hasDerivAt_pow 2 r).div_const 2).mul_const (Mρ t)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hprim r)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    simp_rw [id_eq] at h1
    rw [heval] at h1
    have hdiv : (R ^ 2 - r₁ ^ 2) / 2 ≤ (r₂ ^ 2 - r₁ ^ 2) / 2 := by nlinarith [hR.1, hR.2, hr₁]
    exact h1.trans (mul_le_mul_of_nonneg_right hdiv hMρ_nn)
  have hR_pos : 0 < R := hr₁.trans_le hR.1
  have hmul_R : R * |Er₁ t R - Er₂ t R| ≤
      r₁ * (∫ τ in (0 : ℝ)..t, MJr τ) + ((r₂ ^ 2 - r₁ ^ 2) / 2) * Mρ t := by
    have heq : R * (Er₁ t R - Er₂ t R) =
        r₁ * (Er₁ t r₁ - Er₂ t r₁) + ∫ r in r₁..R, r * (ρ₁ t r - ρ₂ t r) := by linarith
    have htri := (congrArg abs heq).le.trans (abs_add_le _ _)
    rw [abs_mul, abs_of_pos hR_pos, abs_mul, abs_of_pos hr₁] at htri
    nlinarith [mul_le_mul_of_nonneg_left hbd_r₁ hr₁.le]
  have h1 : (r₁ / R) * (∫ τ in (0 : ℝ)..t, MJr τ) ≤ ∫ τ in (0 : ℝ)..t, MJr τ := by
    have hJ_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, MJr τ :=
      intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦
        (abs_nonneg _).trans (hdiff_Jr τ ⟨hτ.1, hτ.2.trans ht.2⟩ r₁ hr₁_mem)
    exact mul_le_of_le_one_left hJ_nn ((div_le_one hR_pos).mpr hR.1)
  have h2 : ((r₂ ^ 2 - r₁ ^ 2) / (2 * R)) * Mρ t ≤ ((r₂ ^ 2 - r₁ ^ 2) / (2 * r₁)) * Mρ t :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by nlinarith [hr, hr₁]) (by positivity) (by linarith [hR.1]))
      hMρ_nn
  have hdiv : |Er₁ t R - Er₂ t R| ≤
      (r₁ * (∫ τ in (0 : ℝ)..t, MJr τ) + ((r₂ ^ 2 - r₁ ^ 2) / 2) * Mρ t) / R :=
    (le_div_iff₀ hR_pos).mpr (by linarith)
  calc |Er₁ t R - Er₂ t R|
      ≤ (r₁ * (∫ τ in (0 : ℝ)..t, MJr τ) + ((r₂ ^ 2 - r₁ ^ 2) / 2) * Mρ t) / R := hdiv
    _ = (r₁ / R) * (∫ τ in (0 : ℝ)..t, MJr τ) + ((r₂ ^ 2 - r₁ ^ 2) / (2 * R)) * Mρ t := by
        field_simp [hR_pos.ne']
    _ ≤ (∫ τ in (0 : ℝ)..t, MJr τ) + ((r₂ ^ 2 - r₁ ^ 2) / (2 * r₁)) * Mρ t := add_le_add h1 h2

/-! ### 2. Characteristic difference estimate and short-time Grönwall uniqueness -/

private lemma vlasov_diff_along_characteristic_le {r₁ r₂ T₀ Rp : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ} {Bext' : ℝ → ℝ → ℝ}
    {Er₁ Eθ₁ B₁ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hvlasov₁ : IsVlasovSolutionOn r₁ r₂ T₀ Bext' f₁ Er₁ Eθ₁ B₁)
    (hvlasov₂ : IsVlasovSolutionOn r₁ r₂ T₀ Bext' f₂ Er₂ Eθ₂ B₂)
    (hEr₂ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er₂ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hEθ₂ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ₂ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hB₂ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B₂ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hBext : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bext' q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hEr₁_c : ContinuousOn (fun q : ℝ × ℝ ↦ Er₁ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hEθ₁_c : ContinuousOn (fun q : ℝ × ℝ ↦ Eθ₁ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hB₁_c : ContinuousOn (fun q : ℝ × ℝ ↦ B₁ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hf₀_eq : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f₁ 0 r p = f₂ 0 r p)
    (hbc₁ : ∀ t ∈ Icc 0 T₀, ∀ p : Vec2, (0 ≤ p 0 → f₁ t r₁ p = 0) ∧ (p 0 ≤ 0 → f₁ t r₂ p = 0))
    (hbc₂ : ∀ t ∈ Icc 0 T₀, ∀ p : Vec2, (0 ≤ p 0 → f₂ t r₁ p = 0) ∧ (p 0 ≤ 0 → f₂ t r₂ p = 0))
    {ME₂ Cdf₁ : ℝ} (hME₂ : 0 ≤ ME₂) (hCdf₁ : 0 ≤ Cdf₁)
    (hE₂ : ∀ q ∈ Icc 0 T₀ ×ˢ Icc r₁ r₂, Real.sqrt (Er₂ q.1 q.2 ^ 2 + Eθ₂ q.1 q.2 ^ 2) ≤ ME₂)
    (hCdf₁_bd : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, ‖p‖ ≤ Rp + 2 * ME₂ * T₀ →
      |fderiv ℝ (fun q : Vec2 ↦ f₁ t r q) p (vec2 1 0)| ≤ Cdf₁ ∧
      |fderiv ℝ (fun q : Vec2 ↦ f₁ t r q) p (vec2 0 1)| ≤ Cdf₁)
    {M_F : ℝ → ℝ} (hMF_cont : ContinuousOn M_F (Icc 0 T₀))
    (hMF_bd : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
      |Er₁ τ s - Er₂ τ s| + |Eθ₁ τ s - Eθ₂ τ s| + 2 * |B₁ τ s - B₂ τ s| ≤ M_F τ)
    {t r : ℝ} (ht : t ∈ Icc 0 T₀) (hr_mem : r ∈ Icc r₁ r₂) {p : Vec2} (hp : ‖p‖ ≤ Rp) :
    |f₁ t r p - f₂ t r p| ≤ Cdf₁ * ∫ τ in (0 : ℝ)..t, M_F τ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hf₀_eq r hr_mem p, sub_self, abs_zero, intervalIntegral.integral_same, mul_zero]
  obtain ⟨aStar, R, P, haStar, hchar, hRt, hPt, hbdry_exit, hP_bd⟩ :=
    exists_backward_clamped_characteristic_general hr₁ hr hT₀ hME₂ hEr₂ hEθ₂
      (Bbar := fun τ s ↦ B₂ τ s + Bext' τ s) (hB₂.add hBext) hE₂ ht hr_mem p
  have hsub_a : Icc aStar t ⊆ Icc 0 T₀ := fun τ hτ ↦ ⟨haStar.1.trans hτ.1, hτ.2.trans ht.2⟩
  have hconst₂ := vlasov_const_along_characteristic hr haStar.2 hsub_a hvlasov₂ hchar
  have hdiff_aStar : f₁ aStar (R aStar) (P aStar) - f₂ aStar (R aStar) (P aStar) = 0 := by
    rcases eq_or_lt_of_le haStar.1 with h0eq | haStar_pos
    · have hRa_mem : R 0 ∈ Icc r₁ r₂ := h0eq ▸ (hchar aStar (left_mem_Icc.mpr haStar.2)).1
      rw [← h0eq, hf₀_eq (R 0) hRa_mem (P 0), sub_self]
    · have haStar_T : aStar ∈ Icc 0 T₀ := ⟨haStar.1, haStar.2.trans ht.2⟩
      rcases hbdry_exit haStar_pos with ⟨hR1, hP0⟩ | ⟨hR2, hP0⟩
      · rw [hR1, (hbc₁ aStar haStar_T (P aStar)).1 hP0, (hbc₂ aStar haStar_T (P aStar)).1 hP0,
          sub_self]
      · rw [hR2, (hbc₁ aStar haStar_T (P aStar)).2 hP0, (hbc₂ aStar haStar_T (P aStar)).2 hP0,
          sub_self]
  have hf₁_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f₁ z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ) :=
    (isVlasovSolutionOn_def r₁ r₂ T₀ Bext' f₁ Er₁ Eθ₁ B₁ ▸ hvlasov₁).1
  have hpde₁ := (isVlasovSolutionOn_def r₁ r₂ T₀ Bext' f₁ Er₁ Eθ₁ B₁ ▸ hvlasov₁).2
  let S : Set (ℝ × ℝ × Vec2) := Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ
  let F₁ : ℝ × ℝ × Vec2 → ℝ := fun z ↦ f₁ z.1 z.2.1 z.2.2
  let g : ℝ → ℝ := fun τ ↦ f₁ τ (R τ) (P τ) - f₂ τ (R τ) (P τ)
  let g' : ℝ → ℝ := fun τ ↦
    -((Er₁ τ (R τ) - Er₂ τ (R τ)) + relVelTheta (P τ) * (B₁ τ (R τ) - B₂ τ (R τ))) *
        fderiv ℝ (fun q : Vec2 ↦ f₁ τ (R τ) q) (P τ) (vec2 1 0) -
      ((Eθ₁ τ (R τ) - Eθ₂ τ (R τ)) - relVelR (P τ) * (B₁ τ (R τ) - B₂ τ (R τ))) *
        fderiv ℝ (fun q : Vec2 ↦ f₁ τ (R τ) q) (P τ) (vec2 0 1)
  have hg_hd : ∀ τ ∈ Icc aStar t, HasDerivWithinAt g (g' τ) (Icc aStar t) τ := fun τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T₀ := hsub_a hτ
    obtain ⟨hRτ, hdR, hdP⟩ := hchar τ hτ
    have hzS : (τ, R τ, P τ) ∈ S := ⟨hτT, hRτ, mem_univ _⟩
    let L := fderivWithin ℝ F₁ S (τ, R τ, P τ)
    have hFL : HasFDerivWithinAt F₁ L S (τ, R τ, P τ) :=
      (hf₁_c1.differentiableOn (by simp) _ hzS).hasFDerivWithinAt
    have hcurve : HasDerivWithinAt (fun u : ℝ ↦ (u, R u, P u))
        (1, relVelR (P τ),
          vec2 (radialForce (Er₂ τ (R τ)) (B₂ τ (R τ) + Bext' τ (R τ)) (R τ) (P τ))
            (angularForce (Eθ₂ τ (R τ)) (B₂ τ (R τ) + Bext' τ (R τ)) (R τ) (P τ)))
        (Icc aStar t) τ := (hasDerivWithinAt_id τ (Icc aStar t)).prodMk (hdR.prodMk hdP)
    have hmaps_c : MapsTo (fun u : ℝ ↦ (u, R u, P u)) (Icc aStar t) S :=
      fun u hu ↦ ⟨hsub_a hu, (hchar u hu).1, mem_univ _⟩
    have hcomp₁ := hFL.comp_hasDerivWithinAt τ hcurve hmaps_c
    have hLt : derivWithin (fun u ↦ f₁ u (R τ) (P τ)) (Icc 0 T₀) τ = L (1, 0, 0) := by
      have hin : HasDerivWithinAt (fun u : ℝ ↦ (u, R τ, P τ)) (1, 0, 0) (Icc 0 T₀) τ :=
        (hasDerivWithinAt_id τ (Icc 0 T₀)).prodMk (hasDerivWithinAt_const τ (Icc 0 T₀) (R τ, P τ))
      have hmaps : MapsTo (fun u : ℝ ↦ (u, R τ, P τ)) (Icc 0 T₀) S :=
        fun u hu ↦ ⟨hu, hRτ, mem_univ _⟩
      exact (hFL.comp_hasDerivWithinAt τ hin hmaps).derivWithin (uniqueDiffOn_Icc hT₀ τ hτT)
    have hLr : derivWithin (fun y ↦ f₁ τ y (P τ)) (Icc r₁ r₂) (R τ) = L (0, 1, 0) := by
      have hin : HasDerivWithinAt (fun y : ℝ ↦ (τ, y, P τ)) (0, 1, 0) (Icc r₁ r₂) (R τ) :=
        (hasDerivWithinAt_const (R τ) (Icc r₁ r₂) τ).prodMk
          ((hasDerivWithinAt_id (R τ) (Icc r₁ r₂)).prodMk
            (hasDerivWithinAt_const (R τ) (Icc r₁ r₂) (P τ)))
      have hmaps : MapsTo (fun y : ℝ ↦ (τ, y, P τ)) (Icc r₁ r₂) S :=
        fun y hy ↦ ⟨hτT, hy, mem_univ _⟩
      exact (hFL.comp_hasDerivWithinAt (R τ) hin hmaps).derivWithin (uniqueDiffOn_Icc hr (R τ) hRτ)
    have hLp : ∀ v : Vec2, fderiv ℝ (fun q : Vec2 ↦ f₁ τ (R τ) q) (P τ) v = L (0, 0, v) :=
      fun v ↦ fderiv_slice_eq_fderivWithin hf₁_c1 hτT hRτ (P τ) v
    let Fr₂ := radialForce (Er₂ τ (R τ)) (B₂ τ (R τ) + Bext' τ (R τ)) (R τ) (P τ)
    let Fθ₂ := angularForce (Eθ₂ τ (R τ)) (B₂ τ (R τ) + Bext' τ (R τ)) (R τ) (P τ)
    have hdecomp : (1, relVelR (P τ), vec2 Fr₂ Fθ₂) =
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : Vec2)) +
        relVelR (P τ) • ((0 : ℝ), (1 : ℝ), (0 : Vec2)) +
        Fr₂ • ((0 : ℝ), (0 : ℝ), vec2 1 0) +
        Fθ₂ • ((0 : ℝ), (0 : ℝ), vec2 0 1) := by
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      ext i; fin_cases i <;> simp [vec2_ofLp_zero, vec2_ofLp_one]
    have hL_eval : L (1, relVelR (P τ), vec2 Fr₂ Fθ₂) = g' τ := by
      rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, one_mul, ← hLt, ← hLr, ← hLp (vec2 1 0), ← hLp (vec2 0 1)]
      have hv := hpde₁ τ hτT (R τ) hRτ (P τ)
      have hFr_diff : Fr₂ - radialForce (Er₁ τ (R τ)) (B₁ τ (R τ) + Bext' τ (R τ)) (R τ) (P τ) =
          -((Er₁ τ (R τ) - Er₂ τ (R τ)) + relVelTheta (P τ) * (B₁ τ (R τ) - B₂ τ (R τ))) := by
        dsimp only [Fr₂]; rw [radialForce_apply, radialForce_apply]; ring
      have hFθ_diff : Fθ₂ - angularForce (Eθ₁ τ (R τ)) (B₁ τ (R τ) + Bext' τ (R τ)) (R τ) (P τ) =
          -((Eθ₁ τ (R τ) - Eθ₂ τ (R τ)) - relVelR (P τ) * (B₁ τ (R τ) - B₂ τ (R τ))) := by
        dsimp only [Fθ₂]; rw [angularForce_apply, angularForce_apply]; ring
      dsimp only [g']
      linear_combination hv + hFr_diff * fderiv ℝ (fun q : Vec2 ↦ f₁ τ (R τ) q) (P τ) (vec2 1 0) +
        hFθ_diff * fderiv ℝ (fun q : Vec2 ↦ f₁ τ (R τ) q) (P τ) (vec2 0 1)
    have hcomp₂ : HasDerivWithinAt (fun u ↦ f₂ u (R u) (P u)) 0 (Icc aStar t) τ :=
      (hasDerivWithinAt_const τ (Icc aStar t) (f₂ aStar (R aStar) (P aStar))).congr
        (fun u hu ↦ hconst₂ u hu) (hconst₂ τ hτ)
    have hcomp₁' : HasDerivWithinAt (fun u ↦ f₁ u (R u) (P u)) (g' τ) (Icc aStar t) τ :=
      (hL_eval ▸ hcomp₁).congr (fun _ _ ↦ rfl) rfl
    exact (hcomp₁'.sub hcomp₂).congr_deriv (sub_zero _)
  have hf₁_fderiv_c : ContinuousOn (fderivWithin ℝ F₁ S) S := hf₁_c1.continuousOn_fderivWithin
    ((uniqueDiffOn_Icc hT₀).prod ((uniqueDiffOn_Icc hr).prod uniqueDiffOn_univ)) le_rfl
  have hg'_cont : ContinuousOn g' (Icc aStar t) := by
    have hmaps_curve : ContinuousOn (fun τ ↦ (τ, R τ)) (Icc aStar t) :=
      continuousOn_id.prodMk hchar.continuousOn_R
    have hmaps_sub : MapsTo (fun τ ↦ (τ, R τ)) (Icc aStar t) (Icc 0 T₀ ×ˢ Icc r₁ r₂) :=
      fun τ hτ ↦ ⟨hsub_a hτ, (hchar τ hτ).1⟩
    have hmaps_S : ContinuousOn (fun τ ↦ (τ, R τ, P τ)) (Icc aStar t) :=
      continuousOn_id.prodMk (hchar.continuousOn_R.prodMk hchar.continuousOn_P)
    have hmaps_S_m : MapsTo (fun τ ↦ (τ, R τ, P τ)) (Icc aStar t) S :=
      fun τ hτ ↦ ⟨hsub_a hτ, (hchar τ hτ).1, mem_univ _⟩
    have hdf1_c : ∀ v : Vec2, ContinuousOn
        (fun τ ↦ fderiv ℝ (fun q : Vec2 ↦ f₁ τ (R τ) q) (P τ) v) (Icc aStar t) := fun v ↦
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), v)).continuous.comp_continuousOn
        (hf₁_fderiv_c.comp hmaps_S hmaps_S_m)).congr
        fun τ hτ ↦ fderiv_slice_eq_fderivWithin hf₁_c1 (hsub_a hτ) (hchar τ hτ).1 (P τ) v
    have hEr_d := (hEr₁_c.comp hmaps_curve hmaps_sub).sub
      (hEr₂.continuousOn.comp hmaps_curve hmaps_sub)
    have hEθ_d := (hEθ₁_c.comp hmaps_curve hmaps_sub).sub
      (hEθ₂.continuousOn.comp hmaps_curve hmaps_sub)
    have hB_d := (hB₁_c.comp hmaps_curve hmaps_sub).sub
      (hB₂.continuousOn.comp hmaps_curve hmaps_sub)
    have hvr_c := contDiff_relVelR.continuous.comp_continuousOn hchar.continuousOn_P
    have hvθ_c := contDiff_relVelTheta.continuous.comp_continuousOn hchar.continuousOn_P
    exact (((hEr_d.add (hvθ_c.mul hB_d)).neg).mul (hdf1_c (vec2 1 0))).sub
      (((hEθ_d.sub (hvr_c.mul hB_d))).mul (hdf1_c (vec2 0 1)))
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc_gu
    (left_mem_Icc.mpr haStar.2) (right_mem_Icc.mpr haStar.2) hg_hd hg'_cont
  have hg_eval : g t = f₁ t r p - f₂ t r p := by simp [g, hRt, hPt]
  have hg_aStar : g aStar = 0 := hdiff_aStar
  rw [hg_eval, hg_aStar, sub_zero] at hftc
  have hg'_bd : ∀ τ ∈ Icc aStar t, |g' τ| ≤ Cdf₁ * M_F τ := fun τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T₀ := hsub_a hτ
    have hRτ : R τ ∈ Icc r₁ r₂ := (hchar τ hτ).1
    have hPτ_le : ‖P τ‖ ≤ Rp + 2 * ME₂ * T₀ := by
      have h1 := hP_bd τ hτ
      have h2 : 2 * ME₂ * t ≤ 2 * ME₂ * T₀ := by nlinarith [ht.2]
      linarith
    obtain ⟨hd0, hd1⟩ := hCdf₁_bd τ hτT (R τ) hRτ (P τ) hPτ_le
    have h1 : |(Er₁ τ (R τ) - Er₂ τ (R τ)) + relVelTheta (P τ) * (B₁ τ (R τ) - B₂ τ (R τ))| ≤
        |Er₁ τ (R τ) - Er₂ τ (R τ)| + |B₁ τ (R τ) - B₂ τ (R τ)| := by
      have htri := abs_add_le (Er₁ τ (R τ) - Er₂ τ (R τ))
        (relVelTheta (P τ) * (B₁ τ (R τ) - B₂ τ (R τ)))
      rw [abs_mul] at htri
      linarith [mul_le_mul_of_nonneg_right (abs_relVelTheta_le_one (P τ))
        (abs_nonneg (B₁ τ (R τ) - B₂ τ (R τ)))]
    have h2 : |(Eθ₁ τ (R τ) - Eθ₂ τ (R τ)) - relVelR (P τ) * (B₁ τ (R τ) - B₂ τ (R τ))| ≤
        |Eθ₁ τ (R τ) - Eθ₂ τ (R τ)| + |B₁ τ (R τ) - B₂ τ (R τ)| := by
      have htri := abs_sub (Eθ₁ τ (R τ) - Eθ₂ τ (R τ))
        (relVelR (P τ) * (B₁ τ (R τ) - B₂ τ (R τ)))
      rw [abs_mul] at htri
      linarith [mul_le_mul_of_nonneg_right (abs_relVelR_le_one (P τ))
        (abs_nonneg (B₁ τ (R τ) - B₂ τ (R τ)))]
    have hAB_sum := mul_le_mul_of_nonneg_left (hMF_bd τ hτT (R τ) hRτ) hCdf₁
    dsimp only [g']
    have htri := abs_sub
      (-((Er₁ τ (R τ) - Er₂ τ (R τ)) + relVelTheta (P τ) * (B₁ τ (R τ) - B₂ τ (R τ))) *
        fderiv ℝ (fun q : Vec2 ↦ f₁ τ (R τ) q) (P τ) (vec2 1 0))
      (((Eθ₁ τ (R τ) - Eθ₂ τ (R τ)) - relVelR (P τ) * (B₁ τ (R τ) - B₂ τ (R τ))) *
        fderiv ℝ (fun q : Vec2 ↦ f₁ τ (R τ) q) (P τ) (vec2 0 1))
    rw [abs_mul, abs_neg, abs_mul] at htri
    have hm1 := mul_le_mul h1 hd0 (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul h2 hd1 (abs_nonneg _) (by positivity)
    linarith
  have hint_a : |∫ τ in aStar..t, g' τ| ≤ ∫ τ in aStar..t, Cdf₁ * M_F τ := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm haStar.2).trans
      (intervalIntegral.integral_mono_on haStar.2
        (hg'_cont.norm.intervalIntegrable_of_Icc haStar.2)
        (((continuousOn_const.mul (hMF_cont.mono hsub_a))).intervalIntegrable_of_Icc haStar.2)
        fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hg'_bd τ hτ)
  have hint_0 : ∫ τ in aStar..t, Cdf₁ * M_F τ ≤ ∫ τ in (0 : ℝ)..t, Cdf₁ * M_F τ := by
    have hcont_c : ContinuousOn (fun τ ↦ Cdf₁ * M_F τ) (Icc 0 T₀) :=
      continuousOn_const.mul hMF_cont
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_c.mono (Icc_subset_Icc_right (haStar.2.trans ht.2))).intervalIntegrable_of_Icc
        (μ := volume) haStar.1)
      ((hcont_c.mono (Icc_subset_Icc haStar.1 ht.2)).intervalIntegrable_of_Icc
        (μ := volume) haStar.2)
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..aStar, Cdf₁ * M_F τ :=
      intervalIntegral.integral_nonneg haStar.1 fun τ hτ ↦ mul_nonneg hCdf₁
        ((by positivity : (0 : ℝ) ≤ |Er₁ τ r₁ - Er₂ τ r₁| + |Eθ₁ τ r₁ - Eθ₂ τ r₁| +
          2 * |B₁ τ r₁ - B₂ τ r₁|).trans (hMF_bd τ ⟨hτ.1, hτ.2.trans (haStar.2.trans ht.2)⟩
          r₁ ⟨le_rfl, hr.le⟩))
    linarith
  have hdiff_eq : f₁ t r p - f₂ t r p = ∫ y in aStar..t, g' y := hftc.symm
  rw [intervalIntegral.integral_const_mul (a := aStar) (b := t) Cdf₁ M_F] at hint_a hint_0
  rw [intervalIntegral.integral_const_mul (a := 0) (b := t) Cdf₁ M_F] at hint_0
  rw [hdiff_eq]
  exact hint_a.trans hint_0

private lemma supBox_diff_continuousOn {r₁ r₂ T₀ Rp : ℝ}
    (_hT₀ : 0 ≤ T₀) (hr : r₁ ≤ r₂) (hRp : 0 ≤ Rp)
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ}
    (hf₁ : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ f₁ z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hf₂ : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ f₂ z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ)) :
    let u : ℝ → ℝ := fun s ↦
      sSup ((fun z : ℝ × ℝ × Vec2 ↦ |f₁ z.1 z.2.1 z.2.2 - f₂ z.1 z.2.1 z.2.2|) ''
        (Icc 0 s ×ˢ Icc r₁ r₂ ×ˢ closedBall 0 Rp))
    ContinuousOn u (Icc 0 T₀) ∧
    (∀ s ∈ Icc 0 T₀, 0 ≤ u s) ∧
    MonotoneOn u (Icc 0 T₀) ∧
    (∀ s ∈ Icc 0 T₀, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂, ∀ p ∈ closedBall (0 : Vec2) Rp,
      |f₁ τ r p - f₂ τ r p| ≤ u s) := by
  let _ := hf₁
  let _ := hf₂
  let K : Set (ℝ × ℝ × Vec2) := Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ closedBall (0 : Vec2) Rp
  have hK_cp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 Rp))
  have hdiff_c :
      ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ |f₁ z.1 z.2.1 z.2.2 - f₂ z.1 z.2.1 z.2.2|) K :=
    ((hf₁.sub hf₂).abs).mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl (subset_univ _)))
  have hunif : UniformContinuousOn
      (fun z : ℝ × ℝ × Vec2 ↦ |f₁ z.1 z.2.1 z.2.2 - f₂ z.1 z.2.1 z.2.2|) K :=
    hK_cp.uniformContinuousOn_of_continuous hdiff_c
  have hS_ne : ∀ s : ℝ, 0 ≤ s → (Icc 0 s ×ˢ Icc r₁ r₂ ×ˢ closedBall (0 : Vec2) Rp).Nonempty :=
    fun s hs ↦ ⟨(0, r₁, 0), ⟨le_rfl, hs⟩, ⟨le_rfl, hr⟩, by simp [hRp]⟩
  have hS_bdd : ∀ s ∈ Icc 0 T₀, BddAbove
      ((fun z : ℝ × ℝ × Vec2 ↦ |f₁ z.1 z.2.1 z.2.2 - f₂ z.1 z.2.1 z.2.2|) ''
        (Icc 0 s ×ˢ Icc r₁ r₂ ×ˢ closedBall 0 Rp)) := fun s hs ↦
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 Rp))).bddAbove_image
      (hdiff_c.mono (Set.prod_mono (Icc_subset_Icc_right hs.2) Subset.rfl))
  intro u
  have hle : ∀ s ∈ Icc 0 T₀, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂, ∀ p ∈ closedBall (0 : Vec2) Rp,
      |f₁ τ r p - f₂ τ r p| ≤ u s := fun s hs τ hτ r hr_m p hp ↦
    le_csSup (hS_bdd s hs) ⟨(τ, r, p), ⟨hτ, hr_m, hp⟩, rfl⟩
  have hnn : ∀ s ∈ Icc 0 T₀, 0 ≤ u s := fun s hs ↦
    (abs_nonneg _).trans (hle s hs 0 ⟨le_rfl, hs.1⟩ r₁ ⟨le_rfl, hr⟩ 0 (by simp [hRp]))
  have hmono : MonotoneOn u (Icc 0 T₀) := fun s₁ hs₁ s₂ hs₂ hs12 ↦
    csSup_le_csSup (hS_bdd s₂ hs₂) ((hS_ne s₁ hs₁.1).image _)
      (image_mono (Set.prod_mono (Icc_subset_Icc_right hs12) Subset.rfl))
  refine ⟨?_, hnn, hmono, hle⟩
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hd ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hstep : ∀ a b : ℝ, a ∈ Icc 0 T₀ → b ∈ Icc 0 T₀ → dist a b < δ → u a ≤ u b + ε / 2 :=
    fun a b ha hb hab ↦ by
      refine csSup_le ((hS_ne a ha.1).image _) ?_
      rintro _ ⟨⟨τ, r, p⟩, ⟨hτ, hr_m, hp⟩, rfl⟩
      let τ' : ℝ := min τ b
      have hτ'_m : τ' ∈ Icc 0 b := ⟨le_min hτ.1 hb.1, min_le_right _ _⟩
      have hd_τ : dist τ τ' < δ := by
        rcases le_total τ b with htb | hbt
        · simp [τ', min_eq_left htb, hδ]
        · rw [show τ' = b by simp [τ', min_eq_right hbt], Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hbt)]
          have hba : a - b < δ := (le_abs_self _).trans_lt (Real.dist_eq a b ▸ hab)
          linarith [hτ.2]
      have hdiff : dist |f₁ τ r p - f₂ τ r p| |f₁ τ' r p - f₂ τ' r p| < ε / 2 :=
        hdist (τ, r, p) ⟨⟨hτ.1, hτ.2.trans ha.2⟩, hr_m, hp⟩
          (τ', r, p) ⟨⟨hτ'_m.1, hτ'_m.2.trans hb.2⟩, hr_m, hp⟩
          (by rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self,
                max_eq_left (by simp)]
              exact hd_τ)
      rw [Real.dist_eq] at hdiff
      linarith [hle b hb τ' hτ'_m r hr_m p hp,
        le_abs_self (|f₁ τ r p - f₂ τ r p| - |f₁ τ' r p - f₂ τ' r p|)]
  exact ⟨by linarith [hstep s₀ s hs₀ hs (by rwa [dist_comm])],
    by linarith [hstep s s₀ hs hs₀ hd]⟩

private lemma maxwell_restrict_short {r₁ r₂ T₀ s : ℝ}
    (hs_pos : 0 < s) (hs_le : s ≤ T₀)
    {ρ Jr Jθ Er Eθ B : ℝ → ℝ → ℝ}
    (hsol : IsLinearMaxwellSolutionOn r₁ r₂ T₀ ρ Jr Jθ Er Eθ B) :
    IsLinearMaxwellSolutionOn r₁ r₂ s ρ Jr Jθ Er Eθ B := by
  obtain ⟨hEr, hEθ, hB, hG, hAr, hAθ, hFar⟩ := isLinearMaxwellSolutionOn_iff.mp hsol
  have hsub : Icc 0 s ⊆ Icc 0 T₀ := Icc_subset_Icc_right hs_le
  have hprod : Icc 0 s ×ˢ Icc r₁ r₂ ⊆ Icc 0 T₀ ×ˢ Icc r₁ r₂ := Set.prod_mono hsub Subset.rfl
  have hdt_eq : ∀ {τ r : ℝ}, τ ∈ Icc 0 s → r ∈ Icc r₁ r₂ →
      ∀ {g : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) →
      derivWithin (fun u ↦ g u r) (Icc 0 s) τ = derivWithin (fun u ↦ g u r) (Icc 0 T₀) τ :=
    fun {τ r} hτ hr_m {g} hg ↦ by
      have hslice : ContDiffOn ℝ 1 (fun u ↦ g u r) (Icc 0 T₀) :=
        hg.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, hr_m⟩
      have hdT := (hslice.differentiableOn one_ne_zero τ (hsub hτ)).hasDerivWithinAt
      exact (hdT.mono hsub).derivWithin (uniqueDiffOn_Icc hs_pos τ hτ)
  refine isLinearMaxwellSolutionOn_iff.mpr ⟨hEr.mono hprod, hEθ.mono hprod, hB.mono hprod,
    fun τ hτ r hr_m ↦ hG τ (hsub hτ) r hr_m,
    fun τ hτ r hr_m ↦ by rw [hdt_eq hτ hr_m hEr]; exact hAr τ (hsub hτ) r hr_m,
    fun τ hτ r hr_m ↦ by rw [hdt_eq hτ hr_m hEθ]; exact hAθ τ (hsub hτ) r hr_m,
    fun τ hτ r hr_m ↦ by rw [hdt_eq hτ hr_m hB]; exact hFar τ (hsub hτ) r hr_m⟩

private lemma unique_on_short_step {r₁ r₂ T₀ Rp : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    (hT_le : T₀ ≤ min ((r₂ - r₁) / 2) (r₁ / 2)) (hRp : 0 ≤ Rp)
    {Bext : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ} {Er₁ Eθ₁ B₁ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hvlasov₁ : IsVlasovSolutionOn r₁ r₂ T₀ Bext f₁ Er₁ Eθ₁ B₁)
    (hvlasov₂ : IsVlasovSolutionOn r₁ r₂ T₀ Bext f₂ Er₂ Eθ₂ B₂)
    (hmax₁ : IsMaxwellSolutionOn r₁ r₂ T₀ f₁ Er₁ Eθ₁ B₁)
    (hmax₂ : IsMaxwellSolutionOn r₁ r₂ T₀ f₂ Er₂ Eθ₂ B₂)
    (hBext : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bext q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hsupp₁ : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0)
    (hsupp₂ : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0)
    (hf₀ : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f₁ 0 r p = f₂ 0 r p)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ₁ 0 r = Eθ₂ 0 r)
    (hB₀ : ∀ r ∈ Icc r₁ r₂, B₁ 0 r = B₂ 0 r)
    (hEr₀ : Er₁ 0 r₁ = Er₂ 0 r₁)
    (hEb : ∀ t ∈ Icc 0 T₀, Eθ₁ t r₁ = Eθ₂ t r₁ ∧ Eθ₁ t r₂ = Eθ₂ t r₂)
    (hbc₁ : ∀ t ∈ Icc 0 T₀, ∀ p : Vec2, (0 ≤ p 0 → f₁ t r₁ p = 0) ∧ (p 0 ≤ 0 → f₁ t r₂ p = 0))
    (hbc₂ : ∀ t ∈ Icc 0 T₀, ∀ p : Vec2, (0 ≤ p 0 → f₂ t r₁ p = 0) ∧ (p 0 ≤ 0 → f₂ t r₂ p = 0)) :
    ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      (∀ p : Vec2, f₁ t r p = f₂ t r p) ∧
        Er₁ t r = Er₂ t r ∧ Eθ₁ t r = Eθ₂ t r ∧ B₁ t r = B₂ t r := by
  have hlin₁ := isMaxwellSolutionOn_iff_linear.mp hmax₁
  have hlin₂ := isMaxwellSolutionOn_iff_linear.mp hmax₂
  obtain ⟨hEr₁_c1, hEθ₁_c1, hB₁_c1, _, _, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hlin₁
  obtain ⟨hEr₂_c1, hEθ₂_c1, hB₂_c1, _, _, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hlin₂
  obtain ⟨ME₂, hME₂_nn, hE₂⟩ :=
    max_electric_norm_bound hEr₂_c1.continuousOn hEθ₂_c1.continuousOn
  have hf₁_c1 := (isVlasovSolutionOn_def r₁ r₂ T₀ Bext f₁ Er₁ Eθ₁ B₁ ▸ hvlasov₁).1
  have hf₂_c1 := (isVlasovSolutionOn_def r₁ r₂ T₀ Bext f₂ Er₂ Eθ₂ B₂ ▸ hvlasov₂).1
  let P_box : ℝ := Rp + 2 * ME₂ * T₀
  let S₁ : Set (ℝ × ℝ × Vec2) := Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ
  let F₁ : ℝ × ℝ × Vec2 → ℝ := fun z ↦ f₁ z.1 z.2.1 z.2.2
  have hf₁_fd_c : ContinuousOn (fderivWithin ℝ F₁ S₁) S₁ := hf₁_c1.continuousOn_fderivWithin
    ((uniqueDiffOn_Icc hT₀).prod ((uniqueDiffOn_Icc hr).prod uniqueDiffOn_univ)) le_rfl
  let K_box : Set (ℝ × ℝ × Vec2) := Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ closedBall (0 : Vec2) P_box
  have hK_box_cp : IsCompact K_box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 P_box))
  have hdf1_c : ∀ v : Vec2, ContinuousOn
      (fun z : ℝ × ℝ × Vec2 ↦ fderiv ℝ (fun q : Vec2 ↦ f₁ z.1 z.2.1 q) z.2.2 v) K_box :=
    fun v ↦
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), v)).continuous.comp_continuousOn
        (hf₁_fd_c.mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl (subset_univ _))))).congr
        fun z hz ↦ fderiv_slice_eq_fderivWithin hf₁_c1 hz.1 hz.2.1 z.2.2 v
  obtain ⟨M0, hM0⟩ := hK_box_cp.exists_bound_of_continuousOn (hdf1_c (vec2 1 0))
  obtain ⟨M1, hM1⟩ := hK_box_cp.exists_bound_of_continuousOn (hdf1_c (vec2 0 1))
  let Cdf₁ : ℝ := max (max M0 M1) 0
  have hCdf₁_nn : 0 ≤ Cdf₁ := le_max_right _ _
  have hCdf₁_bd : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, ‖p‖ ≤ P_box →
      |fderiv ℝ (fun q : Vec2 ↦ f₁ t r q) p (vec2 1 0)| ≤ Cdf₁ ∧
      |fderiv ℝ (fun q : Vec2 ↦ f₁ t r q) p (vec2 0 1)| ≤ Cdf₁ := fun t ht r hr_m p hp ↦ by
    have hzK : (t, r, p) ∈ K_box := ⟨ht, hr_m, by simpa [mem_closedBall, dist_zero_right] using hp⟩
    exact ⟨(Real.norm_eq_abs _).symm.le.trans ((hM0 (t, r, p) hzK).trans
        ((le_max_left _ _).trans (le_max_left _ _))),
      (Real.norm_eq_abs _).symm.le.trans ((hM1 (t, r, p) hzK).trans
        ((le_max_right _ _).trans (le_max_left _ _)))⟩
  obtain ⟨hu_cont, hu_nn, hu_mono, hu_le⟩ :=
    supBox_diff_continuousOn hT₀.le hr.le hRp hf₁_c1.continuousOn hf₂_c1.continuousOn
  set u : ℝ → ℝ := fun s ↦
    sSup ((fun z : ℝ × ℝ × Vec2 ↦ |f₁ z.1 z.2.1 z.2.2 - f₂ z.1 z.2.1 z.2.2|) ''
      (Icc 0 s ×ˢ Icc r₁ r₂ ×ˢ closedBall 0 Rp))
  have hslice_c : ∀ {f : ℝ → ℝ → Vec2 → ℝ}
      (hf : ContinuousOn (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2) S₁)
      {τ r : ℝ} (hτ : τ ∈ Icc 0 T₀) (hr_m : r ∈ Icc r₁ r₂), Continuous (fun p : Vec2 ↦ f τ r p) :=
    fun hf τ r hτ hr_m ↦ continuousOn_univ.mp (hf.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun _ _ ↦ ⟨hτ, hr_m, mem_univ _⟩)
  let V : ℝ := Real.pi * Rp ^ 2
  have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
  have hρ_diff : ∀ τ ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      |chargeDensity f₁ τ r - chargeDensity f₂ τ r| ≤ V * u τ := fun τ hτ r hr_m ↦ by
    rw [chargeDensity_apply, chargeDensity_apply]
    simpa [V, mul_one] using abs_integral_diff_ball_le (w := fun _ ↦ (1 : ℝ)) (M := 1) hRp
      zero_le_one continuous_const (fun _ ↦ by norm_num) (hslice_c hf₁_c1.continuousOn hτ hr_m)
      (hslice_c hf₂_c1.continuousOn hτ hr_m) (hsupp₁ τ hτ r hr_m) (hsupp₂ τ hτ r hr_m)
      fun p hp ↦ hu_le τ hτ τ (right_mem_Icc.mpr hτ.1) r hr_m p hp
  have hJr_diff : ∀ τ ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      |radialCurrent f₁ τ r - radialCurrent f₂ τ r| ≤ V * u τ := fun τ hτ r hr_m ↦ by
    rw [radialCurrent_apply, radialCurrent_apply]
    simpa [V, mul_one] using abs_integral_diff_ball_le (w := relVelR) (M := 1) hRp zero_le_one
      contDiff_relVelR.continuous abs_relVelR_le_one (hslice_c hf₁_c1.continuousOn hτ hr_m)
      (hslice_c hf₂_c1.continuousOn hτ hr_m) (hsupp₁ τ hτ r hr_m) (hsupp₂ τ hτ r hr_m)
      fun p hp ↦ hu_le τ hτ τ (right_mem_Icc.mpr hτ.1) r hr_m p hp
  have hJθ_diff : ∀ τ ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      |angularCurrent f₁ τ r - angularCurrent f₂ τ r| ≤ V * u τ := fun τ hτ r hr_m ↦ by
    rw [angularCurrent_apply, angularCurrent_apply]
    simpa [V, mul_one] using abs_integral_diff_ball_le (w := relVelTheta) (M := 1) hRp zero_le_one
      contDiff_relVelTheta.continuous abs_relVelTheta_le_one
      (hslice_c hf₁_c1.continuousOn hτ hr_m) (hslice_c hf₂_c1.continuousOn hτ hr_m)
      (hsupp₁ τ hτ r hr_m) (hsupp₂ τ hτ r hr_m)
      fun p hp ↦ hu_le τ hτ τ (right_mem_Icc.mpr hτ.1) r hr_m p hp
  let C_J : ℝ := V
  let C_Er : ℝ := (r₂ ^ 2 - r₁ ^ 2) / (2 * r₁)
  let C_EB : ℝ := (2 * r₂ / r₁) * T₀
  have hC_EB_nn : 0 ≤ C_EB :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two (hr₁.trans hr).le) hr₁.le) hT₀.le
  have hEr_bd : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
      |Er₁ τ s - Er₂ τ s| ≤ C_J * (∫ σ in (0 : ℝ)..τ, u σ) + C_Er * C_J * u τ :=
    fun τ hτ s hs ↦ by
      have h := abs_sub_radialElectric_of_maxwell_le hr₁ hr hT₀ hlin₁ hlin₂ hEr₀
        (continuousOn_const.mul hu_cont) (continuousOn_const.mul hu_cont) hρ_diff hJr_diff hτ hs
      change |Er₁ τ s - Er₂ τ s| ≤
          (∫ σ in (0 : ℝ)..τ, C_J * u σ) + C_Er * (C_J * u τ) at h
      rw [intervalIntegral.integral_const_mul] at h
      linarith
  have hEB_bd : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
      |Eθ₁ τ s - Eθ₂ τ s| ≤ C_EB * C_J * u τ ∧ |B₁ τ s - B₂ τ s| ≤ C_EB * C_J * u τ :=
    fun τ hτ s hs ↦ by
      rcases eq_or_lt_of_le hτ.1 with h0eq | hτ_pos
      · rw [← h0eq, hEθ₀ s hs, hB₀ s hs, sub_self, sub_self, abs_zero]
        have hnn := mul_nonneg (mul_nonneg hC_EB_nn hV_nn) (hu_nn 0 (left_mem_Icc.mpr hT₀.le))
        exact ⟨hnn, hnn⟩
      · have hsub_τ : Icc 0 τ ⊆ Icc 0 T₀ := Icc_subset_Icc_right hτ.2
        have hJ_τ : ∀ σ ∈ Icc 0 τ, ∀ y ∈ Icc r₁ r₂,
            |angularCurrent f₁ σ y - angularCurrent f₂ σ y| ≤ C_J * u τ :=
          fun σ hσ y hy ↦ (hJθ_diff σ (hsub_τ hσ) y hy).trans
            (mul_le_mul_of_nonneg_left (hu_mono (hsub_τ hσ) hτ hσ.2) hV_nn)
        have h := abs_sub_angular_magnetic_of_linear_maxwell_le hr₁ hr hτ_pos (hτ.2.trans hT_le)
          (maxwell_restrict_short hτ_pos hτ.2 hlin₁) (maxwell_restrict_short hτ_pos hτ.2 hlin₂)
          hEθ₀ (fun _ _ ↦ rfl) hB₀ (fun _ _ ↦ rfl)
          (fun σ hσ ↦ hEb σ (hsub_τ hσ)) (fun _ _ ↦ ⟨rfl, rfl⟩)
          hJ_τ (right_mem_Icc.mpr hτ_pos.le) hs
        have hr₂_pos : 0 < r₂ := hr₁.trans hr
        have h1 : (2 * r₂ / r₁) * τ * (C_J * u τ) ≤ C_EB * C_J * u τ := by
          have hle := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hτ.2 (by positivity : 0 ≤ 2 * r₂ / r₁))
            (mul_nonneg hV_nn (hu_nn τ hτ))
          simpa only [C_EB, mul_assoc] using hle
        exact ⟨h.1.trans h1, h.2.trans h1⟩
  let M_F : ℝ → ℝ := fun τ ↦ C_J * (∫ σ in (0 : ℝ)..τ, u σ) + (C_Er + 3 * C_EB) * C_J * u τ
  let U : ℝ → ℝ := fun s ↦ ∫ σ in (0 : ℝ)..s, u σ
  have hU_cont : ContinuousOn U (Icc 0 T₀) :=
    intervalIntegral.continuousOn_integral_upper_of_continuousOn (F := fun σ _ ↦ u σ)
      (hu_cont.comp continuousOn_fst fun _ hq ↦ hq.1)
      ⟨le_rfl, hT₀.le⟩ continuousOn_id fun _ hτ ↦ hτ
  have hMF_cont : ContinuousOn M_F (Icc 0 T₀) :=
    (continuousOn_const.mul hU_cont).add (continuousOn_const.mul hu_cont)
  have hMF_bd : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
      |Er₁ τ s - Er₂ τ s| + |Eθ₁ τ s - Eθ₂ τ s| + 2 * |B₁ τ s - B₂ τ s| ≤ M_F τ :=
    fun τ hτ s hs ↦ by
      have h1 := hEr_bd τ hτ s hs
      obtain ⟨h2, h3⟩ := hEB_bd τ hτ s hs
      dsimp only [M_F]
      linarith
  have hU_deriv : ∀ s ∈ Ioo 0 T₀, HasDerivAt U (u s) s := fun s hs ↦ by
    have hs_T : s ∈ Icc 0 T₀ := ⟨hs.1.le, hs.2.le⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((hu_cont.mono (Icc_subset_Icc le_rfl hs_T.2)).intervalIntegrable_of_Icc hs_T.1)
      ((hu_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      ((hu_cont s hs_T).continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hU_nn : ∀ s ∈ Icc 0 T₀, 0 ≤ U s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun σ hσ ↦ hu_nn σ ⟨hσ.1, hσ.2.trans hs.2⟩
  have hU_mono : MonotoneOn U (Icc 0 T₀) := fun s₁ hs₁ s₂ hs₂ hs12 ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hu_cont.mono (Icc_subset_Icc_right hs₁.2)).intervalIntegrable_of_Icc (μ := volume) hs₁.1)
      ((hu_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2)).intervalIntegrable_of_Icc (μ := volume) hs12)
    have hnn : 0 ≤ ∫ σ in s₁..s₂, u σ := intervalIntegral.integral_nonneg hs12
      fun σ hσ ↦ hu_nn σ ⟨hs₁.1.trans hσ.1, hσ.2.trans hs₂.2⟩
    dsimp only [U]
    linarith
  have hu_le_int : ∀ s ∈ Icc 0 T₀, u s ≤ Cdf₁ * (T₀ * C_J + (C_Er + 3 * C_EB) * C_J) * U s := by
    intro s hs
    have hs_ne : (Icc 0 s ×ˢ Icc r₁ r₂ ×ˢ closedBall (0 : Vec2) Rp).Nonempty :=
      ⟨(0, r₁, 0), ⟨le_rfl, hs.1⟩, ⟨le_rfl, hr.le⟩, by simp [hRp]⟩
    have hu_sup_le : u s ≤ Cdf₁ * ∫ τ in (0 : ℝ)..s, M_F τ := by
      refine csSup_le (hs_ne.image _) ?_
      rintro _ ⟨⟨τ, r, p⟩, ⟨hτ, hr_m, hp⟩, rfl⟩
      have hτT : τ ∈ Icc 0 T₀ := ⟨hτ.1, hτ.2.trans hs.2⟩
      have hp' : ‖p‖ ≤ Rp := by simpa only [mem_closedBall, dist_zero_right] using hp
      have hpt := vlasov_diff_along_characteristic_le hr₁ hr hT₀ hvlasov₁ hvlasov₂
        hEr₂_c1 hEθ₂_c1 hB₂_c1 hBext hEr₁_c1.continuousOn hEθ₁_c1.continuousOn hB₁_c1.continuousOn
        hf₀ hbc₁ hbc₂ hME₂_nn hCdf₁_nn hE₂ hCdf₁_bd hMF_cont hMF_bd hτT hr_m hp'
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hMF_cont.mono (Icc_subset_Icc_right (hτ.2.trans hs.2))).intervalIntegrable_of_Icc
          (μ := volume) hτ.1)
        ((hMF_cont.mono (Icc_subset_Icc hτ.1 hs.2)).intervalIntegrable_of_Icc (μ := volume) hτ.2)
      have hnn : 0 ≤ ∫ σ in τ..s, M_F σ :=
        intervalIntegral.integral_nonneg hτ.2 fun σ hσ ↦
          (by positivity : (0 : ℝ) ≤ |Er₁ σ r₁ - Er₂ σ r₁| + |Eθ₁ σ r₁ - Eθ₂ σ r₁| +
            2 * |B₁ σ r₁ - B₂ σ r₁|).trans
            (hMF_bd σ ⟨hτ.1.trans hσ.1, hσ.2.trans hs.2⟩ r₁ ⟨le_rfl, hr.le⟩)
      exact hpt.trans (mul_le_mul_of_nonneg_left (by linarith) hCdf₁_nn)
    have hint_MF : ∫ τ in (0 : ℝ)..s, M_F τ ≤ (T₀ * C_J + (C_Er + 3 * C_EB) * C_J) * U s := by
      have hterm1 : ∫ τ in (0 : ℝ)..s, C_J * U τ ≤ ∫ _ in (0 : ℝ)..s, C_J * U s :=
        intervalIntegral.integral_mono_on hs.1
          (((continuousOn_const.mul hU_cont).mono
            (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
          (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hs.1)
          fun τ hτ ↦ mul_le_mul_of_nonneg_left (hU_mono ⟨hτ.1, hτ.2.trans hs.2⟩ hs hτ.2) hV_nn
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hterm1
      have hterm1' : ∫ τ in (0 : ℝ)..s, C_J * U τ ≤ T₀ * C_J * U s :=
        hterm1.trans (by
          have h1 := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hV_nn (hU_nn s hs))
          linarith)
      have hadd := intervalIntegral.integral_add
        (((continuousOn_const (c := C_J)).fun_mul hU_cont).mono
          (Icc_subset_Icc_right hs.2) |>.intervalIntegrable_of_Icc (μ := volume) hs.1)
        (((continuousOn_const (c := (C_Er + 3 * C_EB) * C_J)).fun_mul hu_cont).mono
          (Icc_subset_Icc_right hs.2) |>.intervalIntegrable_of_Icc (μ := volume) hs.1)
      have hMF_eq : (∫ τ in (0 : ℝ)..s, M_F τ) =
          (∫ τ in (0 : ℝ)..s, C_J * U τ) + (C_Er + 3 * C_EB) * C_J * U s := by
        change ∫ τ in (0 : ℝ)..s, (C_J * U τ + (C_Er + 3 * C_EB) * C_J * u τ) = _
        rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hMF_eq]
      linarith
    exact hu_sup_le.trans ((mul_le_mul_of_nonneg_left hint_MF hCdf₁_nn).trans_eq (by ring))
  let K_gron : ℝ := Cdf₁ * (T₀ * C_J + (C_Er + 3 * C_EB) * C_J)
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := 0) (b := T₀) (t₀ := 0)
    (δ := 0) (K := K_gron) (ε := 0) ⟨le_rfl, hT₀.le⟩ hU_cont hU_deriv
    (by simp [U]) (fun s hs ↦ by
      have hs_m : s ∈ Icc 0 T₀ := ⟨hs.1.le, hs.2.le⟩
      rw [Real.norm_of_nonneg (hu_nn s hs_m), Real.norm_of_nonneg (hU_nn s hs_m), add_zero]
      exact hu_le_int s hs_m)
  have hU_zero : ∀ s ∈ Icc 0 T₀, U s = 0 := fun s hs ↦ by
    have hg := hgron s hs
    rw [Real.norm_of_nonneg (hU_nn s hs), gronwallBound_ε0_δ0] at hg
    exact le_antisymm hg (hU_nn s hs)
  have hu_zero : ∀ s ∈ Icc 0 T₀, u s = 0 := fun s hs ↦
    le_antisymm ((hu_le_int s hs).trans (by rw [hU_zero s hs, mul_zero])) (hu_nn s hs)
  intro t ht r hr_m
  have hf_eq : ∀ p : Vec2, f₁ t r p = f₂ t r p := fun p ↦ by
    by_cases hp : ‖p‖ ≤ Rp
    · have hp_m : p ∈ closedBall (0 : Vec2) Rp := by
        simpa only [mem_closedBall, dist_zero_right] using hp
      have h := hu_le t ht t (right_mem_Icc.mpr ht.1) r hr_m p hp_m
      rw [hu_zero t ht] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    · rw [hsupp₁ t ht r hr_m p (not_le.mp hp), hsupp₂ t ht r hr_m p (not_le.mp hp)]
  have hEr_eq : Er₁ t r = Er₂ t r := by
    have h := hEr_bd t ht r hr_m
    have hU_s : ∫ σ in (0 : ℝ)..t, u σ = 0 := hU_zero t ht
    rw [hU_s, hu_zero t ht, mul_zero, mul_zero, add_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  obtain ⟨hEθ_le, hB_le⟩ := hEB_bd t ht r hr_m
  rw [hu_zero t ht, mul_zero] at hEθ_le hB_le
  exact ⟨hf_eq, hEr_eq, sub_eq_zero.mp (abs_nonpos_iff.mp hEθ_le),
    sub_eq_zero.mp (abs_nonpos_iff.mp hB_le)⟩

private lemma isVlasovMaxwellIBVPOn_shift {r₁ r₂ T t₀ s : ℝ} {Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (ht₀ : 0 ≤ t₀) (hs : 0 < s) (hsT : t₀ + s ≤ T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmax : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B) :
    IsVlasovSolutionOn r₁ r₂ s (fun τ r ↦ Bext (t₀ + τ) r)
      (fun τ r p ↦ f (t₀ + τ) r p) (fun τ r ↦ Er (t₀ + τ) r) (fun τ r ↦ Eθ (t₀ + τ) r)
      (fun τ r ↦ B (t₀ + τ) r) ∧
    IsMaxwellSolutionOn r₁ r₂ s (fun τ r p ↦ f (t₀ + τ) r p)
      (fun τ r ↦ Er (t₀ + τ) r) (fun τ r ↦ Eθ (t₀ + τ) r) (fun τ r ↦ B (t₀ + τ) r) := by
  have hT : 0 < T := by linarith
  have _ := hr₁
  have hshift_prod : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (t₀ + q.1, q.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hmaps_prod : MapsTo (fun q : ℝ × ℝ ↦ (t₀ + q.1, q.2))
      (Icc 0 s ×ˢ Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  have hdt_shift : ∀ {g : ℝ → ℝ → ℝ},
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
      ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun u ↦ g (t₀ + u) r) (Icc 0 s) τ =
        derivWithin (fun u ↦ g u r) (Icc 0 T) (t₀ + τ) := fun hg τ hτ r hr_m ↦ by
    have hτT : t₀ + τ ∈ Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd := hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hg hτT hr_m
    have hmap : MapsTo (fun u : ℝ ↦ t₀ + u) (Icc 0 s) (Icc 0 T) :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hin : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Icc 0 s) τ := by
      simpa using (hasDerivWithinAt_id τ (Icc 0 s)).const_add t₀
    exact ((hd.comp τ hin hmap).congr_deriv (mul_one _)).derivWithin (uniqueDiffOn_Icc hs τ hτ)
  obtain ⟨hf_c1, hvlasov_eq⟩ := isVlasovSolutionOn_def r₁ r₂ T Bext f Er Eθ B ▸ hvlasov
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, hG, hAr, hAθ, hFar⟩ :=
    isMaxwellSolutionOn_def r₁ r₂ T f Er Eθ B ▸ hmax
  refine ⟨?_, ?_⟩
  · rw [isVlasovSolutionOn_def]
    refine ⟨?_, fun τ hτ r hr_m p ↦ ?_⟩
    · have hsh : ContDiff ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ (t₀ + z.1, z.2.1, z.2.2)) :=
        (contDiff_const.add contDiff_fst).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)
      exact hf_c1.comp hsh.contDiffOn
        fun z hz ↦ ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    · have hτT : t₀ + τ ∈ Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hslice_f : ContDiffOn ℝ 1 (fun u ↦ f u r p) (Icc 0 T) :=
        hf_c1.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk contDiffOn_const))
          fun u hu ↦ ⟨hu, hr_m, mem_univ _⟩
      have hd_f := (hslice_f.differentiableOn one_ne_zero (t₀ + τ) hτT).hasDerivWithinAt
      have hmap : MapsTo (fun u : ℝ ↦ t₀ + u) (Icc 0 s) (Icc 0 T) :=
        fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hin : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Icc 0 s) τ := by
        simpa using (hasDerivWithinAt_id τ (Icc 0 s)).const_add t₀
      have hcomp := (hd_f.comp τ hin hmap).congr_deriv (mul_one _)
      have hdt_f : derivWithin (fun u ↦ f (t₀ + u) r p) (Icc 0 s) τ =
          derivWithin (fun u ↦ f u r p) (Icc 0 T) (t₀ + τ) := by
        rw [← hd_f.derivWithin (uniqueDiffOn_Icc hT (t₀ + τ) hτT)]
        exact hcomp.derivWithin (uniqueDiffOn_Icc hs τ hτ)
      rw [hdt_f]
      exact hvlasov_eq (t₀ + τ) hτT r hr_m p
  · rw [isMaxwellSolutionOn_def]
    refine ⟨hEr_c1.comp hshift_prod.contDiffOn hmaps_prod,
      hEθ_c1.comp hshift_prod.contDiffOn hmaps_prod,
      hB_c1.comp hshift_prod.contDiffOn hmaps_prod,
      fun τ hτ r hr_m ↦ hG (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ r hr_m,
      fun τ hτ r hr_m ↦ by
        rw [hdt_shift hEr_c1 τ hτ r hr_m]
        exact hAr (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ r hr_m,
      fun τ hτ r hr_m ↦ by
        rw [hdt_shift hEθ_c1 τ hτ r hr_m]
        exact hAθ (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ r hr_m,
      fun τ hτ r hr_m ↦ by
        rw [hdt_shift hB_c1 τ hτ r hr_m]
        exact hFar (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ r hr_m⟩

/-- Section 6 finite-time uniqueness (`\eqref{uniqueness}`–`\eqref{ftilde}`): any two classical
$C^1$ solutions to `IsVlasovMaxwellIBVPOn` on $[0, T] \times [r_1, r_2]$ sharing initial data `f₀`
(with compact support `HasInitialSupport r₁ r₂ δ₀ M₀ f₀`), initial/boundary Maxwell data
`(Eθ₀, B₀, lam, Eb)`, and $C^1$ external magnetic field `Bext` agree identically on
$[0, T] \times [r_1, r_2] \times \mathbb{R}^2$. -/
theorem ibvp_unique_on {r₁ r₂ T lam δ₀ M₀ : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ} {Er₁ Eθ₁ B₁ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hBext : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hibvp₁ : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f₁ Er₁ Eθ₁ B₁)
    (hibvp₂ : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f₂ Er₂ Eθ₂ B₂) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      (∀ p : Vec2, f₁ t r p = f₂ t r p) ∧
        Er₁ t r = Er₂ t r ∧ Eθ₁ t r = Eθ₂ t r ∧ B₁ t r = B₂ t r := by
  obtain ⟨Rp₁, hRp₁_nn, hsupp₁⟩ := compact_momentum_support_of_ibvp hr₁ hr hT hsupp₀ hBext hibvp₁
  obtain ⟨Rp₂, hRp₂_nn, hsupp₂⟩ := compact_momentum_support_of_ibvp hr₁ hr hT hsupp₀ hBext hibvp₂
  let Rp : ℝ := max Rp₁ Rp₂
  have hRp_nn : 0 ≤ Rp := hRp₁_nn.trans (le_max_left _ _)
  have hsupp₁' : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0 :=
    fun t ht r hr_m p hp ↦ hsupp₁ t ht r hr_m p (lt_of_le_of_lt (le_max_left _ _) hp)
  have hsupp₂' : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0 :=
    fun t ht r hr_m p hp ↦ hsupp₂ t ht r hr_m p (lt_of_le_of_lt (le_max_right _ _) hp)
  obtain ⟨hvlasov₁, hmax₁, hf₀₁, hEθ₀₁, hB₀₁, hlam₁, hEb₁, hbc₁⟩ :=
    isVlasovMaxwellIBVPOn_iff.mp hibvp₁
  obtain ⟨hvlasov₂, hmax₂, hf₀₂, hEθ₀₂, hB₀₂, hlam₂, hEb₂, hbc₂⟩ :=
    isVlasovMaxwellIBVPOn_iff.mp hibvp₂
  let h : ℝ := min ((r₂ - r₁) / 2) (r₁ / 2)
  have hh_pos : 0 < h := lt_min (half_pos (sub_pos.mpr hr)) (half_pos hr₁)
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc 0 (min T ((k : ℝ) * h)), ∀ r ∈ Icc r₁ r₂,
      (∀ p : Vec2, f₁ t r p = f₂ t r p) ∧
        Er₁ t r = Er₂ t r ∧ Eθ₁ t r = Eθ₂ t r ∧ B₁ t r = B₂ t r := by
    intro k
    induction k with
    | zero =>
      intro t ht r hr_m
      have ht0 : t = 0 := by
        simp only [CharP.cast_eq_zero, zero_mul, min_eq_right hT.le] at ht
        linarith [ht.1, ht.2]
      subst ht0
      have hEr_0 : Er₁ 0 r = Er₂ 0 r := by
        have hlin₁ := isMaxwellSolutionOn_iff_linear.mp hmax₁
        have hlin₂ := isMaxwellSolutionOn_iff_linear.mp hmax₂
        obtain ⟨hEr₁_c1, _, _, hG₁, _, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hlin₁
        obtain ⟨hEr₂_c1, _, _, hG₂, _, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hlin₂
        have hd0 : ∀ s ∈ Icc r₁ r₂,
            HasDerivWithinAt (fun y ↦ y * (Er₁ 0 y - Er₂ 0 y)) 0 (Icc r₁ r₂) s :=
          fun s hs ↦ by
            have h1 := hasDerivWithinAt_snd_of_contDiffOn_prod
              (u := fun τ y ↦ y * Er₁ τ y) hT hr (contDiffOn_snd.mul hEr₁_c1)
              (left_mem_Icc.mpr hT.le) hs
            have h2 := hasDerivWithinAt_snd_of_contDiffOn_prod
              (u := fun τ y ↦ y * Er₂ τ y) hT hr (contDiffOn_snd.mul hEr₂_c1)
              (left_mem_Icc.mpr hT.le) hs
            refine ((h1.sub h2).congr (fun y _ ↦ by dsimp only [Pi.sub_apply]; ring)
              (by dsimp only [Pi.sub_apply]; ring)).congr_deriv ?_
            have hg1 := congrArg (s * ·) (hG₁ 0 (left_mem_Icc.mpr hT.le) s hs)
            have hg2 := congrArg (s * ·) (hG₂ 0 (left_mem_Icc.mpr hT.le) s hs)
            have hrho : chargeDensity f₁ 0 s = chargeDensity f₂ 0 s := by
              rw [chargeDensity_apply, chargeDensity_apply]
              exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
                rw [hf₀₁ s hs p, hf₀₂ s hs p])
            field_simp [(hr₁.trans_le hs.1).ne'] at hg1 hg2
            rw [hrho] at hg1; linarith [hg1, hg2]
        have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc_gu ⟨le_rfl, hr.le⟩ hr_m hd0
          continuousOn_const
        rw [intervalIntegral.integral_zero, hlam₁, hlam₂, sub_self, mul_zero, sub_zero] at hftc
        have hmul0 : r * (Er₁ 0 r - Er₂ 0 r) = 0 := hftc.symm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (hr₁.trans_le hr_m.1).ne')
      exact ⟨fun p ↦ (hf₀₁ r hr_m p).trans (hf₀₂ r hr_m p).symm, hEr_0,
        (hEθ₀₁ r hr_m).trans (hEθ₀₂ r hr_m).symm, (hB₀₁ r hr_m).trans (hB₀₂ r hr_m).symm⟩
    | succ k ih =>
      intro t ht r hr_m
      let t₀ : ℝ := (k : ℝ) * h
      by_cases hle : t ≤ min T t₀
      · exact ih t ⟨ht.1, hle⟩ r hr_m
      · push Not at hle
        have ht_le_T : t ≤ T := ht.2.trans (min_le_left _ _)
        have ht₀_lt_T : t₀ < T := by
          by_contra h
          rw [min_eq_left (not_lt.mp h)] at hle
          linarith
        have ht₀_lt_t : t₀ < t := by
          rw [min_eq_right ht₀_lt_T.le] at hle
          exact hle
        have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
        let T₀ : ℝ := min h (T - t₀)
        have hT₀_pos : 0 < T₀ := lt_min hh_pos (sub_pos.mpr ht₀_lt_T)
        have hT₀_le : T₀ ≤ h := min_le_left _ _
        have ht₀_T₀ : t₀ + T₀ ≤ T := by linarith [min_le_right h (T - t₀)]
        have ht_sub_mem : t - t₀ ∈ Icc 0 T₀ := by
          refine ⟨sub_nonneg.mpr ht₀_lt_t.le, ?_⟩
          have ht_le_T : t ≤ T := ht.2.trans (min_le_left _ _)
          have ht_le_succ : t ≤ ((k + 1 : ℕ) : ℝ) * h := ht.2.trans (min_le_right _ _)
          have hsucc_eq : ((k + 1 : ℕ) : ℝ) * h = t₀ + h := by dsimp only [t₀]; push_cast; ring
          exact le_min (by linarith) (by linarith)
        have hsh₁ := isVlasovMaxwellIBVPOn_shift hr₁ hr ht₀_nn hT₀_pos ht₀_T₀ hvlasov₁ hmax₁
        have hsh₂ := isVlasovMaxwellIBVPOn_shift hr₁ hr ht₀_nn hT₀_pos ht₀_T₀ hvlasov₂ hmax₂
        have hshift_prod : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (t₀ + q.1, q.2)) :=
          (contDiff_const.add contDiff_fst).prodMk contDiff_snd
        have hmaps_prod : MapsTo (fun q : ℝ × ℝ ↦ (t₀ + q.1, q.2))
            (Icc 0 T₀ ×ˢ Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
          fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
        have hBext_sh : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bext (t₀ + q.1) q.2)
            (Icc 0 T₀ ×ˢ Icc r₁ r₂) := hBext.comp hshift_prod.contDiffOn hmaps_prod
        have ht₀_mem : t₀ ∈ Icc 0 (min T t₀) := ⟨ht₀_nn, le_min ht₀_lt_T.le le_rfl⟩
        have ih₀ : ∀ y ∈ Icc r₁ r₂, (∀ p : Vec2, f₁ t₀ y p = f₂ t₀ y p) ∧
            Er₁ t₀ y = Er₂ t₀ y ∧ Eθ₁ t₀ y = Eθ₂ t₀ y ∧ B₁ t₀ y = B₂ t₀ y :=
          fun y hy ↦ ih t₀ ht₀_mem y hy
        have huniq := unique_on_short_step hr₁ hr hT₀_pos hT₀_le hRp_nn hsh₁.1 hsh₂.1 hsh₁.2 hsh₂.2
          hBext_sh
          (fun τ hτ y hy p hp ↦
            hsupp₁' (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ y hy p hp)
          (fun τ hτ y hy p hp ↦
            hsupp₂' (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ y hy p hp)
          (fun y hy p ↦ by simpa only [add_zero] using (ih₀ y hy).1 p)
          (fun y hy ↦ by simpa only [add_zero] using (ih₀ y hy).2.2.1)
          (fun y hy ↦ by simpa only [add_zero] using (ih₀ y hy).2.2.2)
          (by simpa only [add_zero] using (ih₀ r₁ ⟨le_rfl, hr.le⟩).2.1)
          (fun τ hτ ↦ by
            have hτT : t₀ + τ ∈ Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
            exact ⟨(hEb₁ (t₀ + τ) hτT).1.trans (hEb₂ (t₀ + τ) hτT).1.symm,
              (hEb₁ (t₀ + τ) hτT).2.trans (hEb₂ (t₀ + τ) hτT).2.symm⟩)
          (fun τ hτ p ↦ hbc₁ (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ p)
          (fun τ hτ p ↦ hbc₂ (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ p)
          (t - t₀) ht_sub_mem r hr_m
        simpa only [add_sub_cancel] using huniq
  let k : ℕ := ⌈T / h⌉₊
  have hT_le_kh : T ≤ (k : ℝ) * h := (div_le_iff₀ hh_pos).mp (Nat.le_ceil (T / h))
  intro t ht r hr_m
  exact hstep k t ⟨ht.1, le_min ht.2 (ht.2.trans hT_le_kh)⟩ r hr_m

/-! ### 3. Concrete smooth non-vacuous plasma initial-boundary data -/

/-- Smooth ($C^\infty$) compactly supported radial-momentum bump distribution
$f^0(r, p) = \chi(1 - 16(r - 5/2)^2)\,\chi(1 - \|p - (0, 1)\|^2)$ supported in
$[9/4, 11/4] \times \overline{B}((0, 1), 1) \subset
[1 + 1/4, 4 - 1/4] \times \overline{B}(0, 2)$. -/
def plasmaBumpF0 (r : ℝ) (p : Vec2) : ℝ :=
  Real.smoothTransition (1 - 16 * (r - 5 / 2) ^ 2) *
    Real.smoothTransition (1 - ‖p - vec2 0 1‖ ^ 2)

theorem plasmaBumpF0_def :
    plasmaBumpF0 = fun r p ↦
      Real.smoothTransition (1 - 16 * (r - 5 / 2) ^ 2) *
        Real.smoothTransition (1 - ‖p - vec2 0 1‖ ^ 2) := rfl

@[simp, grind =]
theorem plasmaBumpF0_apply (r : ℝ) (p : Vec2) :
    plasmaBumpF0 r p =
      Real.smoothTransition (1 - 16 * (r - 5 / 2) ^ 2) *
        Real.smoothTransition (1 - ‖p - vec2 0 1‖ ^ 2) := rfl

private lemma contDiff_plasmaBumpF0 : ContDiff ℝ 2 (fun z : ℝ × Vec2 ↦ plasmaBumpF0 z.1 z.2) := by
  have hr_arg : ContDiff ℝ 2 (fun z : ℝ × Vec2 ↦ 1 - 16 * (z.1 - 5 / 2) ^ 2) :=
    contDiff_const.sub (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2))
  have hp_sq : (fun z : ℝ × Vec2 ↦ ‖z.2 - vec2 0 1‖ ^ 2) =
      fun z : ℝ × Vec2 ↦ (z.2 0) ^ 2 + (z.2 1 - 1) ^ 2 := by
    funext z
    rw [norm_sq_eq_coords]
    simp [PiLp.sub_apply, vec2_ofLp_zero, vec2_ofLp_one]
  have hp_arg : ContDiff ℝ 2 (fun z : ℝ × Vec2 ↦ 1 - ‖z.2 - vec2 0 1‖ ^ 2) := by
    rw [show (fun z : ℝ × Vec2 ↦ 1 - ‖z.2 - vec2 0 1‖ ^ 2) =
        fun z : ℝ × Vec2 ↦ 1 - ((z.2 0) ^ 2 + (z.2 1 - 1) ^ 2) from funext fun z ↦ by
          rw [congrFun hp_sq z]]
    have hp0 : ContDiff ℝ 2 (fun z : ℝ × Vec2 ↦ z.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hp1 : ContDiff ℝ 2 (fun z : ℝ × Vec2 ↦ z.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    exact contDiff_const.sub ((hp0.pow 2).add ((hp1.sub contDiff_const).pow 2))
  have hfun : (fun z : ℝ × Vec2 ↦ plasmaBumpF0 z.1 z.2) =
      fun z : ℝ × Vec2 ↦
        Real.smoothTransition (1 - 16 * (z.1 - 5 / 2) ^ 2) *
          Real.smoothTransition (1 - ‖z.2 - vec2 0 1‖ ^ 2) :=
    funext fun z ↦ plasmaBumpF0_apply z.1 z.2
  rw [hfun]
  exact ((Real.smoothTransition.contDiff (n := 2)).comp hr_arg).mul
    ((Real.smoothTransition.contDiff (n := 2)).comp hp_arg)

private lemma plasmaBumpF0_nonneg (r : ℝ) (p : Vec2) : 0 ≤ plasmaBumpF0 r p := by
  rw [plasmaBumpF0_apply]
  exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma plasmaBumpF0_center_eq_one : plasmaBumpF0 (5 / 2) (vec2 0 1) = 1 := by
  rw [plasmaBumpF0_apply, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero,
    sub_self, norm_zero, zero_pow two_ne_zero, sub_zero,
    Real.smoothTransition.one_of_one_le le_rfl, mul_one]

private lemma hasInitialSupport_plasmaBumpF0 :
    HasInitialSupport 1 4 (1 / 4) 2 plasmaBumpF0 := by
  rw [hasInitialSupport_iff]
  intro r p hp_ne
  rw [plasmaBumpF0_apply] at hp_ne
  have h1_pos : Real.smoothTransition (1 - 16 * (r - 5 / 2) ^ 2) ≠ 0 :=
    left_ne_zero_of_mul hp_ne
  have h2_pos : Real.smoothTransition (1 - ‖p - vec2 0 1‖ ^ 2) ≠ 0 :=
    right_ne_zero_of_mul hp_ne
  have harg1 : 0 < 1 - 16 * (r - 5 / 2) ^ 2 := by
    by_contra hle
    exact h1_pos (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have harg2 : 0 < 1 - ‖p - vec2 0 1‖ ^ 2 := by
    by_contra hle
    exact h2_pos (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have hr_abs : |r - 5 / 2| < 1 / 4 := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) (show (r - 5 / 2) ^ 2 < (1 / 4 : ℝ) ^ 2 by linarith)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num)] at h
    exact h
  have hr_mem : r ∈ Icc ((1 : ℝ) + 1 / 4) (4 - 1 / 4) := by
    rw [abs_lt] at hr_abs
    exact ⟨by linarith, by linarith⟩
  have hp_diff : ‖p - vec2 0 1‖ < 1 := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) (show ‖p - vec2 0 1‖ ^ 2 < 1 ^ 2 by linarith)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h
    exact h
  have hp01 : ‖vec2 0 1‖ = 1 := by rw [norm_vec2]; norm_num
  have hp_norm : ‖p‖ ≤ 2 := by
    calc ‖p‖ = ‖(p - vec2 0 1) + vec2 0 1‖ := by abel_nf
      _ ≤ ‖p - vec2 0 1‖ + ‖vec2 0 1‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  exact ⟨hr_mem, hp_norm⟩

private lemma hasCornerCompatibility_zero_setup :
    HasCornerCompatibility 1 4 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  rw [hasCornerCompatibility_iff]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have h0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) 0 = 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    have h1 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc (1 : ℝ) 4) 1 = 0 :=
      (hasDerivWithinAt_const (1 : ℝ) (Icc (1 : ℝ) 4) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) 1 ⟨le_rfl, by norm_num⟩)
    rw [h0, h1, neg_zero]
  · have h0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) 0 = 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    have h2 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc (1 : ℝ) 4) 4 = 0 :=
      (hasDerivWithinAt_const (4 : ℝ) (Icc (1 : ℝ) 4) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) 4 ⟨by norm_num, le_rfl⟩)
    rw [h0, h2, neg_zero]

private lemma angularCurrent_plasmaBumpF0_pos :
    0 < angularCurrent (fun _ ↦ plasmaBumpF0) 0 (5 / 2) := by
  rw [angularCurrent_apply]
  let g : Vec2 → ℝ := fun p ↦ relVelTheta p * plasmaBumpF0 (5 / 2) p
  have hg_cont : Continuous g := by
    have hf_slice : Continuous (fun p : Vec2 ↦ plasmaBumpF0 (5 / 2) p) := by
      simp_rw [plasmaBumpF0_apply]
      exact continuous_const.mul (Real.smoothTransition.continuous.comp
        (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)))
    exact contDiff_relVelTheta.continuous.mul hf_slice
  have hg_nn : ∀ p : Vec2, 0 ≤ g p := fun p ↦ by
    dsimp only [g]
    by_cases hf0 : plasmaBumpF0 (5 / 2) p = 0
    · rw [hf0, mul_zero]
    · have h2_pos : Real.smoothTransition (1 - ‖p - vec2 0 1‖ ^ 2) ≠ 0 := by
        rw [plasmaBumpF0_apply] at hf0
        exact right_ne_zero_of_mul hf0
      have harg2 : 0 < 1 - ‖p - vec2 0 1‖ ^ 2 := by
        by_contra hle
        exact h2_pos (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
      have hp_diff : ‖p - vec2 0 1‖ < 1 := by
        have h := Real.sqrt_lt_sqrt (sq_nonneg _) (show ‖p - vec2 0 1‖ ^ 2 < 1 ^ 2 by linarith)
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h
        exact h
      have hp1_nonneg : 0 ≤ p 1 := by
        have hcoord : |p 1 - 1| ≤ ‖p - vec2 0 1‖ := by
          simpa [PiLp.sub_apply, vec2_ofLp_one] using abs_coord_one_le_norm (p - vec2 0 1)
        linarith [(abs_lt.mp (hcoord.trans_lt hp_diff)).1]
      have hvθ_nn : 0 ≤ relVelTheta p := by
        rw [relVelTheta_apply]
        exact div_nonneg hp1_nonneg (MeasureTheory.lorentzFactor_pos p).le
      exact mul_nonneg hvθ_nn (plasmaBumpF0_nonneg (5 / 2) p)
  have hg_supp : ∀ p : Vec2, (2 : ℝ) < ‖p‖ → g p = 0 := fun p hp ↦ by
    dsimp only [g]
    have hf0 : plasmaBumpF0 (5 / 2) p = 0 := by
      by_contra hne
      linarith [(hasInitialSupport_iff.mp hasInitialSupport_plasmaBumpF0 (5 / 2) p hne).2]
    rw [hf0, mul_zero]
  have hg_int : Integrable g volume :=
    integrable_vec2_of_norm_gt hg_cont (by norm_num) hg_supp
  have hg_at : g (vec2 0 1) ≠ 0 := by
    dsimp only [g]
    rw [plasmaBumpF0_center_eq_one, mul_one, relVelTheta_apply, vec2_one_apply]
    exact div_ne_zero one_ne_zero (MeasureTheory.lorentzFactor_pos _).ne'
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int hg_nn hg_at

/-- Concrete smooth non-vacuous initial-boundary and potential setup on $[r_1, r_2] = [1, 4]$
($\delta = 1/8$, $\delta_0 = 1/4$, $M_0 = 2$, $f^0 = \mathrm{plasmaBumpF0}$,
$E_\theta^0 = 0$, $B^0 = 0$, $E_\theta^b = 0$, $\psi_{\mathrm{base}} =
\mathrm{shiftedCscBasePotential}\ 1\ 4\ (1/8)$), verifying every regularity, support, corner
compatibility, and base-potential hypothesis together with non-negativity, $f^0(5/2, (0, 1)) = 1$,
and strictly positive initial angular current $j_\theta(0, 5/2) > 0$. -/
theorem exists_nonvacuous_plasma_setup :
    ∃ (r₁ r₂ δ δ₀ M₀ : ℝ) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ)
      (ψbase : ℝ → ℝ),
      0 < r₁ ∧ 0 < δ ∧ δ < δ₀ ∧ δ₀ < (r₂ - r₁) / 2 ∧ 0 ≤ M₀ ∧
      ContDiff ℝ 2 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) ∧
      (∀ r p, 0 ≤ f₀ r p) ∧
      f₀ (5 / 2) (vec2 0 1) = 1 ∧
      ContDiff ℝ 2 Eθ₀ ∧ ContDiff ℝ 2 B₀ ∧
      ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Eb q.1 q.2) ∧
      IsBasePotential r₁ r₂ δ ψbase ∧
      HasInitialSupport r₁ r₂ δ₀ M₀ f₀ ∧
      HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb ∧
      0 < angularCurrent (fun _ ↦ f₀) 0 (5 / 2) :=
  ⟨1, 4, 1 / 8, 1 / 4, 2, plasmaBumpF0, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0,
    shiftedCscBasePotential 1 4 (1 / 8),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    contDiff_plasmaBumpF0, plasmaBumpF0_nonneg, plasmaBumpF0_center_eq_one,
    contDiff_const, contDiff_const, contDiff_const,
    isBasePotential_shiftedCscBasePotential (by norm_num),
    hasInitialSupport_plasmaBumpF0, hasCornerCompatibility_zero_setup,
    angularCurrent_plasmaBumpF0_pos⟩

end Papers.arxiv_2111_04583
