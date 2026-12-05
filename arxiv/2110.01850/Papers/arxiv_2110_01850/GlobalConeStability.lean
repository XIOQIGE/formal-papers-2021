module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony R. Humphries, Bernd Krauskopf,
   Stefan Ruschel, Jan Sieber, "Nonlinear effects of instantaneous and delayed state dependence
   in a delayed feedback loop", arXiv:2110.01850 (arXiv:2110.01850v3),
   https://arxiv.org/abs/2110.01850, DOI: https://doi.org/10.3934/dcdsb.2022042. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Halanay
public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2110_01850.LinearStability

import PaperLib.Analysis.ODE.Razumikhin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Compact

/-!
# Degenerate Equilibria on $\mathbf{Z}$ and Nonlinear Global Cone Stability

Nonlinear stability analysis of the scalar delay differential equation with delayed state-dependent
feedback $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ studied by Humphries, Krauskopf,
Ruschel, and Sieber (`arXiv:2110.01850v3`), including the one-parameter family of constant
equilibria along the zero-eigenvalue line $\mathbf{Z}$, the Mallet-Paret–Nussbaum singular
perturbation equivalence at $b = 0$, global exponential and asymptotic stability in the cone
$|\beta| + \alpha < 0$, the periodic-orbit minimum-$-1$ causality threshold characterizing the locus
$\mathbf{M}$, and exclusion of nontrivial causal periodic orbits inside $|\beta| + \alpha < 0$,
formalized under standard Lean axioms.

## Main declarations

* Degenerate equilibria along $\mathbf{Z}$ and Mallet-Paret–Nussbaum singular form:
  `forall_const_isSDDDESol_iff`, `not_tendsto_zero_const_of_mem_zeroEigenvalueLine`,
  `isSDDDESol_malletParetNussbaum_iff`.
* Nonlinear global stability cone $|\beta| + \alpha < 0$:
  `globalStabilityCone`, `globalStabilityCone_def`, `mem_globalStabilityCone_iff`,
  `mem_globalStabilityCone_iff_bounds`,
  `globalStabilityCone_subset_linearStabilityRegion`,
  `isOpen_globalStabilityCone`, `convex_globalStabilityCone`,
  `sdDDE_global_exp_stability_of_mem_cone`,
  `sdDDE_small_amplitude_exp_stability_of_mem_cone`,
  `sdDDE_cone_witness`.
* Uniform causality, periodic-orbit minimum-$-1$ threshold (locus $\mathbf{M}$), and cone
  periodic-orbit exclusion:
  `forall_delay_nonneg_iff_forall_neg_one_le`,
  `IsAtMinimumDelayThreshold`, `isAtMinimumDelayThreshold_def`,
  `isAtMinimumDelayThreshold_iff`,
  `isAtMinimumDelayThreshold_iff_min_eq_neg_one`,
  `eq_zero_of_periodic_isSDDDESol_of_mem_cone`,
  `not_isAtMinimumDelayThreshold_of_periodic_isSDDDESol_of_mem_cone`.

## Source correspondence

- Source file: `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`),
  Sections 2.2, 2.3, and 3.
- Section 2.2 (constant-equilibrium family along $\mathbf{Z}$ and nonlinear global asymptotic
  stability in $|\beta| + \alpha < 0$):
  `forall_const_isSDDDESol_iff`, `not_tendsto_zero_const_of_mem_zeroEigenvalueLine`,
  `globalStabilityCone`, `mem_globalStabilityCone_iff_bounds`,
  `globalStabilityCone_subset_linearStabilityRegion`, `isOpen_globalStabilityCone`,
  `convex_globalStabilityCone`, `sdDDE_global_exp_stability_of_mem_cone`,
  `sdDDE_small_amplitude_exp_stability_of_mem_cone`, `sdDDE_cone_witness`,
  `eq_zero_of_periodic_isSDDDESol_of_mem_cone`,
  `not_isAtMinimumDelayThreshold_of_periodic_isSDDDESol_of_mem_cone`.
- Sections 2.2, 2.3, and 3 (uniform causality $\tau \ge 0 \iff u \ge -1$ and minimum value $-1$
  threshold along periodic orbits on $\mathbf{M}$):
  `forall_delay_nonneg_iff_forall_neg_one_le`, `IsAtMinimumDelayThreshold`,
  `isAtMinimumDelayThreshold_iff_min_eq_neg_one`.
- Section 2.2 (Mallet-Paret–Nussbaum singular rescaling at $b = 0$):
  `isSDDDESol_malletParetNussbaum_iff`.
-/

public section

namespace Papers.arxiv_2110_01850

open Filter Metric ODE Real Set
open scoped Topology

section NonlinearGlobalStability

/-- Every constant function $u \equiv c$ ($c \in \mathbb{R}$) is a global solution of
$u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ if and only if $(\alpha, \beta)$ lies on the
zero-eigenvalue line $\mathbf{Z}$. -/
theorem forall_const_isSDDDESol_iff (α β b : ℝ) :
    (∀ c : ℝ, IsSDDDESol α β b (fun _ ↦ c)) ↔ (α, β) ∈ zeroEigenvalueLine := by
  rw [mem_zeroEigenvalueLine_iff]
  constructor
  · intro hall
    have h1 := ((isSDDDESol_iff α β b (fun _ ↦ 1)).mp (hall 1)) 0
    have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).unique h1
    linarith
  · intro hz c
    exact isSDDDESol_const_of_add_eq_zero (by linarith) b c

/-- Along the zero-eigenvalue line $\mathbf{Z}$, every nonzero constant $c \ne 0$ defines a global
equilibrium solution of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ that does not converge to
$0$ as $t \to +\infty$. -/
theorem not_tendsto_zero_const_of_mem_zeroEigenvalueLine {α β b c : ℝ}
    (hz : (α, β) ∈ zeroEigenvalueLine) (hc : c ≠ 0) :
    IsSDDDESol α β b (fun _ ↦ c) ∧ ¬ Tendsto (fun _ : ℝ ↦ c) atTop (𝓝 0) :=
  ⟨(forall_const_isSDDDESol_iff α β b).mpr hz c, fun ht ↦
    hc (tendsto_nhds_unique tendsto_const_nhds ht)⟩

/-- Mallet-Paret–Nussbaum singular-perturbation form at instantaneous state dependence $b = 0$: for
$\varepsilon > 0$ and $k > 0$ ($\alpha = -1 / \varepsilon < 0$ and $\beta = -k / \varepsilon < 0$),
$u$ solves $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t))$ if and only if
$\varepsilon u'(t) = -u(t) - k u(t - 1 - u(t))$ for all $t \in \mathbb{R}$. -/
theorem isSDDDESol_malletParetNussbaum_iff {ε k : ℝ} (hε : 0 < ε) (u : ℝ → ℝ) :
    IsSDDDESol (-1 / ε) (-k / ε) 0 u ↔
      ∀ t : ℝ, ∃ u' : ℝ, HasDerivAt u u' t ∧ ε * u' = -u t - k * u (t - 1 - u t) := by
  have hε0 : ε ≠ 0 := hε.ne'
  rw [isSDDDESol_iff]
  constructor
  · intro hu t
    refine ⟨(-1 / ε) * u t + (-k / ε) * u (t - 1 - u t), ?_, ?_⟩
    · simpa only [sub_zero] using hu t
    · field_simp [hε0]
      ring
  · intro hu t
    obtain ⟨u', hdu, heq⟩ := hu t
    refine hdu.congr_deriv ?_
    simp only [sub_zero]
    field_simp [hε0]
    linarith

/-- Delay-independent nonlinear global stability cone
$\{(\alpha, \beta) \in \mathbb{R}^2 : |\beta| + \alpha < 0\}$, bounded on the right by $\mathbf{Z}$
($\beta = -\alpha$) and the diagonal $\alpha = \beta$. -/
def globalStabilityCone : Set (ℝ × ℝ) := {p | |p.2| + p.1 < 0}

lemma globalStabilityCone_def : globalStabilityCone = {p | |p.2| + p.1 < 0} := by rfl

@[simp] lemma mem_globalStabilityCone_iff {p : ℝ × ℝ} :
    p ∈ globalStabilityCone ↔ |p.2| + p.1 < 0 := by rfl

/-- Characterization of `globalStabilityCone` by the linear sector inequalities
$\alpha < \beta < -\alpha$. -/
theorem mem_globalStabilityCone_iff_bounds {p : ℝ × ℝ} :
    p ∈ globalStabilityCone ↔ p.1 < p.2 ∧ p.2 < -p.1 := by
  have hlt : |p.2| + p.1 < 0 ↔ |p.2| < -p.1 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [mem_globalStabilityCone_iff, hlt, abs_lt, neg_neg]

/-- The nonlinear global stability cone $|\beta| + \alpha < 0$ is contained in
`linearStabilityRegion`. -/
theorem globalStabilityCone_subset_linearStabilityRegion :
    globalStabilityCone ⊆ linearStabilityRegion := fun p hp ↦ by
  rw [mem_linearStabilityRegion_iff_forall_re_neg]
  intro z hz
  exact re_neg_of_hayesCharFun_eq_zero_of_abs_add_neg (mem_globalStabilityCone_iff.mp hp)
    zero_lt_one (by rwa [hayesCharFun_one])

/-- `globalStabilityCone` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_globalStabilityCone : IsOpen globalStabilityCone :=
  isOpen_lt ((continuous_abs.comp continuous_snd).add continuous_fst) continuous_const

/-- `globalStabilityCone` is a convex subset of $\mathbb{R}^2$. -/
theorem convex_globalStabilityCone : Convex ℝ globalStabilityCone := by
  intro p hp q hq a b ha hb hab
  rw [mem_globalStabilityCone_iff_bounds] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp [hq.1, hq.2]
  · exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩

private lemma exists_crossing_time_Icc {w : ℝ → ℝ} {a b : ℝ}
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hwa : w a < 0) (hwb : 0 < w b) (hab : a ≤ b) :
    ∃ tStar ∈ Set.Ico a b, w tStar = 0 ∧ (∀ t ∈ Set.Ico a tStar, w t ≤ 0) ∧
      (0 : EReal) ≤ Real.upperRightDini w tStar := by
  let S : Set ℝ := {t ∈ Set.Icc a b | 0 < w t}
  have hS_ne : S.Nonempty := ⟨b, right_mem_Icc.mpr hab, hwb⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_ge : a ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have htStar_le : tStar ≤ b := csInf_le hS_bdd ⟨right_mem_Icc.mpr hab, hwb⟩
  have htStar_mem : tStar ∈ Set.Icc a b := ⟨htStar_ge, htStar_le⟩
  have hw_le_left : ∀ t ∈ Set.Ico a tStar, w t ≤ 0 := fun t ⟨hta, htt⟩ ↦ by
    by_contra! hpos
    exact not_le_of_gt htt (csInf_le hS_bdd ⟨⟨hta, htt.le.trans htStar_le⟩, hpos⟩)
  have hw_tStar_le : w tStar ≤ 0 := by
    rcases htStar_ge.eq_or_lt with hzero | hpos
    · rw [← hzero]; exact hwa.le
    · have htend : Tendsto w (𝓝[<] tStar) (𝓝 (w tStar)) :=
        (hw_cont tStar htStar_mem).mono_left <| nhdsWithin_le_iff.mpr <|
          mem_of_superset (Ioo_mem_nhdsLT hpos) fun t ht ↦
            ⟨ht.1.le, ht.2.le.trans htStar_le⟩
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
      exact hw_le_left t ⟨ht.1.le, ht.2⟩
  have hw_tStar_ge : 0 ≤ w tStar := by
    by_contra! hneg
    have hmem : {t | w t < 0} ∈ 𝓝[Set.Icc a b] tStar :=
      (hw_cont tStar htStar_mem).eventually (gt_mem_nhds hneg)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hδ)
    have hy_ge : tStar ≤ y := csInf_le hS_bdd hyS
    have hy_ball : y ∈ Metric.ball tStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]; linarith
    exact not_lt_of_gt hyS.2 (hball ⟨hy_ball, hyS.1⟩)
  have hw_tStar : w tStar = 0 := le_antisymm hw_tStar_le hw_tStar_ge
  have htStar_not_S : tStar ∉ S := fun hS ↦ by linarith [hS.2]
  have htStar_lt : tStar < b := lt_of_le_of_ne htStar_le fun heq ↦ by
    obtain ⟨y, hyS⟩ := hS_ne
    have hy_eq : y = tStar := le_antisymm (by linarith [hyS.1.2]) (csInf_le hS_bdd hyS)
    exact htStar_not_S (hy_eq ▸ hyS)
  have hfreq : ∃ᶠ y in 𝓝[>] tStar, w tStar < w y := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hδ)
    have hy_ge : tStar ≤ y := csInf_le hS_bdd hyS
    have hy_gt : tStar < y := lt_of_le_of_ne hy_ge fun heq ↦ htStar_not_S (heq ▸ hyS)
    have hy_ball : y ∈ Metric.ball tStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]; linarith
    exact ⟨y, hsub ⟨hy_ball, hy_gt⟩, by linarith [hyS.2]⟩
  exact ⟨tStar, ⟨htStar_ge, htStar_lt⟩, hw_tStar, hw_le_left,
    Real.nonneg_upperRightDini_of_frequently_gt hfreq⟩

private lemma upperRightDini_abs_le_of_isForwardSDDDESol {α β b τ₀ : ℝ} {u : ℝ → ℝ}
    (hsol : IsForwardSDDDESol α β b τ₀ u) {t : ℝ} (ht : 0 ≤ t) :
    Real.upperRightDini (fun s ↦ |u s|) t ≤
      ((α * |u t| + |β| * |u (t - 1 - u (t - b))| : ℝ) : EReal) := by
  have hd := ((isForwardSDDDESol_iff α β b τ₀ u).mp hsol).2 t ht
  rw [Real.upperRightDini_abs_eq hd, EReal.coe_le_coe_iff]
  set d := u (t - 1 - u (t - b))
  split_ifs with hpos hneg
  · rw [abs_of_pos hpos]
    have hβd : β * d ≤ |β| * |d| := by rw [← abs_mul]; exact le_abs_self (β * d)
    linarith
  · rw [abs_of_neg hneg]
    have hβd : -(β * d) ≤ |β| * |d| := by rw [← abs_mul]; exact neg_le_abs (β * d)
    linarith
  · have hzero : u t = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    rw [hzero, abs_zero, mul_zero, zero_add, zero_add, abs_mul]

private lemma abs_le_on_Icc_of_delay_mem {α β b M τ₀ t₁ T ε₀ : ℝ} {u : ℝ → ℝ}
    (hcone : (α, β) ∈ globalStabilityCone) (hM : 0 ≤ M) (hτ₀ : 0 ≤ τ₀)
    (ht₁ : 0 ≤ t₁) (hε₀ : 0 < ε₀) (hsol : IsForwardSDDDESol α β b τ₀ u)
    (hbase : ∀ s ∈ Set.Icc (-τ₀) t₁, |u s| ≤ M)
    (hdelay : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Ico t₁ T,
      (∀ s ∈ Set.Icc (-τ₀) t, |u s| ≤ M + ε) →
      t - 1 - u (t - b) ∈ Set.Icc (-τ₀) t) :
    ∀ t ∈ Set.Icc t₁ T, |u t| ≤ M := by
  intro t₀ ht₀
  by_contra! hgt
  let ε : ℝ := min (ε₀ / 2) ((|u t₀| - M) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos (sub_pos.mpr hgt))
  have hε_mem : ε ∈ Set.Ioo 0 ε₀ := ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
  have hMt₀ : M + ε < |u t₀| := by
    have hle := min_le_right (ε₀ / 2) ((|u t₀| - M) / 2)
    linarith
  have hu_cont := ((isForwardSDDDESol_iff α β b τ₀ u).mp hsol).1
  let w : ℝ → ℝ := fun s ↦ |u s| - (M + ε)
  have hw_cont : ContinuousOn w (Set.Icc t₁ t₀) :=
    (continuous_abs.comp_continuousOn
      (hu_cont.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1]))).sub continuousOn_const
  have hwt₁ : w t₁ < 0 := by
    have ht₁_le := hbase t₁ ⟨by linarith, le_rfl⟩
    dsimp only [w]
    linarith
  obtain ⟨tStar, htStar, hw0, hw_left, hdini_nn⟩ :=
    exists_crossing_time_Icc hw_cont hwt₁ (sub_pos.mpr hMt₀) ht₀.1
  have hutStar : |u tStar| = M + ε := sub_eq_zero.mp hw0
  have hist : ∀ s ∈ Set.Icc (-τ₀) tStar, |u s| ≤ M + ε := fun s hs ↦ by
    rcases le_or_gt s t₁ with hle | hlt
    · linarith [hbase s ⟨hs.1, hle⟩]
    · rcases hs.2.eq_or_lt with rfl | hlt'
      · exact hutStar.le
      · have hle := hw_left s ⟨hlt.le, hlt'⟩
        dsimp only [w] at hle
        linarith
  have hq_mem : tStar - 1 - u (tStar - b) ∈ Set.Icc (-τ₀) tStar :=
    hdelay ε hε_mem tStar ⟨htStar.1, htStar.2.trans_le ht₀.2⟩ hist
  have huq : |u (tStar - 1 - u (tStar - b))| ≤ M + ε := hist _ hq_mem
  have hdini_eq : Real.upperRightDini w tStar = Real.upperRightDini (fun s ↦ |u s|) tStar := by
    simpa [w, sub_eq_add_neg] using
      Real.upperRightDini_add_linear (fun s ↦ |u s|) 0 (-(M + ε)) tStar
  have hdini_up := upperRightDini_abs_le_of_isForwardSDDDESol hsol (ht₁.trans htStar.1)
  have hcone' : |β| + α < 0 := mem_globalStabilityCone_iff.mp hcone
  have hrhs_neg : α * |u tStar| + |β| * |u (tStar - 1 - u (tStar - b))| < 0 := by
    have hmul := mul_le_mul_of_nonneg_left huq (abs_nonneg β)
    rw [hutStar]
    nlinarith
  rw [hdini_eq] at hdini_nn
  exact not_lt_of_ge hdini_nn (hdini_up.trans_lt (EReal.coe_neg'.mpr hrhs_neg))

private lemma exists_short_time_abs_le {α β b M τ₀ : ℝ} {u : ℝ → ℝ}
    (hcone : (α, β) ∈ globalStabilityCone) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hτ₀ : max b (1 + M) ≤ τ₀) (hsol : IsForwardSDDDESol α β b τ₀ u)
    (hcausal : ∀ t : ℝ, 0 ≤ t → -1 ≤ u (t - b))
    (hinit : ∀ s ∈ Set.Icc (-τ₀) 0, |u s| ≤ M) :
    ∃ δ > 0, ∀ s ∈ Set.Icc (-τ₀) δ, |u s| ≤ M := by
  have hb_τ₀ : b ≤ τ₀ := (le_max_left b (1 + M)).trans hτ₀
  have h1M_τ₀ : 1 + M ≤ τ₀ := (le_max_right b (1 + M)).trans hτ₀
  have hτ₀_nn : 0 ≤ τ₀ := by linarith
  have hu_cont := ((isForwardSDDDESol_iff α β b τ₀ u).mp hsol).1
  have hu_deriv := ((isForwardSDDDESol_iff α β b τ₀ u).mp hsol).2
  suffices hpos : ∃ δ > 0, ∀ s ∈ Set.Icc 0 δ, |u s| ≤ M by
    obtain ⟨δ, hδ, hbound⟩ := hpos
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    rcases le_or_gt s 0 with hle | hgt
    · exact hinit s ⟨hs.1, hle⟩
    · exact hbound s ⟨hgt.le, hs.2⟩
  rcases hb.eq_or_lt with hb0 | hb_pos
  · subst hb0
    rcases hM.eq_or_lt with hM0 | hM_pos
    · subst hM0
      have hu0 : u 0 = 0 := abs_nonpos_iff.mp (hinit 0 ⟨by linarith, le_rfl⟩)
      have huneg1 : u (-1) = 0 := abs_nonpos_iff.mp (hinit (-1) ⟨by linarith, by norm_num⟩)
      have hd0 : HasDerivWithinAt u 0 (Set.Ici 0) 0 := by
        simpa [hu0, huneg1] using hu_deriv 0 le_rfl
      have hslope : Tendsto (slope u 0) (𝓝[>] 0) (𝓝 0) :=
        (hasDerivWithinAt_iff_tendsto_slope' (fun h : (0 : ℝ) ∈ Set.Ioi 0 ↦ lt_irrefl 0 h)).mp
          (hd0.mono Ioi_subset_Ici_self)
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp
        (hslope.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
      let δ : ℝ := r / 2
      have hδ_pos : 0 < δ := half_pos hr_pos
      have hut_le_t : ∀ t ∈ Set.Icc 0 δ, |u t| ≤ t := fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | ht_pos
        · simp [hu0]
        · have hmem : t ∈ Metric.ball 0 r ∩ Set.Ioi 0 :=
            ⟨by
              rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht_pos]
              dsimp [δ] at ht
              linarith [ht.2],
              ht_pos⟩
          have hsl : |slope u 0 t| < 1 := by simpa using hr_ball hmem
          rw [slope_def_field, hu0, sub_zero, sub_zero, abs_div, abs_of_pos ht_pos,
            div_lt_iff₀ ht_pos, one_mul] at hsl
          exact hsl.le
      refine ⟨δ, hδ_pos, abs_le_on_Icc_of_delay_mem hcone le_rfl hτ₀_nn le_rfl zero_lt_one
        hsol hinit fun _ _ t ht _ ↦ ?_⟩
      have hut : u (t - 0) ≤ t := by
        rw [sub_zero]; exact (le_abs_self (u t)).trans (hut_le_t t ⟨ht.1, ht.2.le⟩)
      exact ⟨by linarith [ht.1], by linarith [hcausal t ht.1]⟩
    · have hu0_le : |u 0| ≤ M := hinit 0 ⟨by linarith, le_rfl⟩
      rcases hu0_le.lt_or_eq with hu0_lt | hu0_eq
      · have hcont0 : ContinuousWithinAt (fun s ↦ |u s|) (Set.Ici 0) 0 :=
          continuous_abs.continuousAt.comp_continuousWithinAt
            ((hu_cont 0 (mem_Ici.mpr (by linarith))).mono (Ici_subset_Ici.mpr (by linarith)))
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp
          (hcont0.eventually (Iio_mem_nhds hu0_lt))
        refine ⟨r / 2, half_pos hr_pos, fun s hs ↦ (hr_ball ⟨?_, hs.1⟩).le⟩
        rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hs.1]
        linarith [hs.2]
      · rcases eq_or_eq_neg_of_abs_eq hu0_eq with hu0_pos | hu0_neg
        · have hdel0 : 0 - 1 - u (0 - 0) = -1 - M := by rw [sub_zero, hu0_pos]; ring
          have hu_del0 : |u (-1 - M)| ≤ M := hinit (-1 - M) ⟨by linarith, by linarith⟩
          let L : ℝ := α * M + β * u (-1 - M)
          have hL_neg : L < 0 := by
            have hcone' : |β| + α < 0 := mem_globalStabilityCone_iff.mp hcone
            have hβu : β * u (-1 - M) ≤ |β| * M := by
              calc β * u (-1 - M) ≤ |β * u (-1 - M)| := le_abs_self _
                _ = |β| * |u (-1 - M)| := abs_mul _ _
                _ ≤ |β| * M := mul_le_mul_of_nonneg_left hu_del0 (abs_nonneg β)
            dsimp only [L]
            nlinarith
          have hd0 : HasDerivWithinAt u L (Set.Ici 0) 0 := by
            have hd := hu_deriv 0 le_rfl
            rwa [hdel0, hu0_pos] at hd
          have hslope : Tendsto (slope u 0) (𝓝[>] 0) (𝓝 L) :=
            (hasDerivWithinAt_iff_tendsto_slope'
              (fun h : (0 : ℝ) ∈ Set.Ioi 0 ↦ lt_irrefl 0 h)).mp (hd0.mono Ioi_subset_Ici_self)
          obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp
            (hslope.eventually (Iio_mem_nhds hL_neg))
          have hcont0 : ContinuousWithinAt u (Set.Ici 0) 0 :=
            (hu_cont 0 (mem_Ici.mpr (by linarith))).mono (Ici_subset_Ici.mpr (by linarith))
          obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.mem_nhdsWithin_iff.mp
            (hcont0.eventually (Ioi_mem_nhds (by linarith : 0 < u 0)))
          let δ : ℝ := min r₁ r₂ / 2
          have hδ_pos : 0 < δ := half_pos (lt_min hr₁_pos hr₂_pos)
          refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
          rcases hs.1.eq_or_lt with rfl | hs_pos
          · exact hu0_le
          · have hlt_r₁ : s < r₁ := by
              have := min_le_left r₁ r₂; dsimp [δ] at hs; linarith [hs.2]
            have hlt_r₂ : s < r₂ := by
              have := min_le_right r₁ r₂; dsimp [δ] at hs; linarith [hs.2]
            have hsl : slope u 0 s < 0 := hr₁_ball
              ⟨by rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hs_pos], hs_pos⟩
            rw [slope_def_field, hu0_pos, sub_zero, div_neg_iff] at hsl
            have hus_lt : u s < M := by
              rcases hsl with ⟨_, h2⟩ | ⟨h1, _⟩
              · linarith
              · linarith
            have hus_pos : 0 < u s := hr₂_ball
              ⟨by rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hs_pos], hs_pos.le⟩
            rw [abs_of_pos hus_pos]
            exact hus_lt.le
        · have hcont0 : ContinuousWithinAt u (Set.Ici 0) 0 :=
            (hu_cont 0 (mem_Ici.mpr (by linarith))).mono (Ici_subset_Ici.mpr (by linarith))
          obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp
            (hcont0.eventually (Iio_mem_nhds (by linarith : u 0 < 0)))
          let δ : ℝ := r / 2
          have hδ_pos : 0 < δ := half_pos hr_pos
          refine ⟨δ, hδ_pos, abs_le_on_Icc_of_delay_mem hcone hM hτ₀_nn le_rfl zero_lt_one
            hsol hinit fun _ _ t ht _ ↦ ?_⟩
          have hut_neg : u (t - 0) < 0 := by
            rw [sub_zero]
            refine hr_ball ⟨?_, ht.1⟩
            rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht.1]
            dsimp [δ] at ht
            linarith [ht.2]
          exact ⟨by linarith [ht.1], by linarith [hcausal t ht.1]⟩
  · refine ⟨b, hb_pos, abs_le_on_Icc_of_delay_mem hcone hM hτ₀_nn le_rfl zero_lt_one
      hsol hinit fun _ _ t ht _ ↦ ?_⟩
    have hutb : u (t - b) ≤ M :=
      (le_abs_self _).trans (hinit (t - b) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨by linarith [ht.1], by linarith [hcausal t ht.1]⟩

/-- **Magpantay–Humphries global exponential and asymptotic stability theorem**: for parameters
$(\alpha, \beta)$ in `globalStabilityCone` ($|\beta| + \alpha < 0$), state-dependence delay
$b \ge 0$, bound $M \ge 0$, and initial-history horizon $\tau_0 \ge \max(b, 1 + M)$, every causal
forward solution $u$ of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ satisfying
$|u(s)| \le M$ on $[-\tau_0, 0]$ remains bounded by $M$ for all $t \ge -\tau_0$, decays
exponentially at the Halanay rate $\lambda(-\alpha, |\beta|, \max(b, 1 + M), 0) > 0$, and converges
to $0$ as $t \to +\infty$. -/
theorem sdDDE_global_exp_stability_of_mem_cone {α β b M τ₀ : ℝ} {u : ℝ → ℝ}
    (hcone : (α, β) ∈ globalStabilityCone) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hτ₀ : max b (1 + M) ≤ τ₀) (hsol : IsForwardSDDDESol α β b τ₀ u)
    (hcausal : ∀ t : ℝ, 0 ≤ t → -1 ≤ u (t - b))
    (hinit : ∀ s ∈ Set.Icc (-τ₀) 0, |u s| ≤ M) :
    (∀ t : ℝ, -τ₀ ≤ t → |u t| ≤ M) ∧
      (∀ t : ℝ, 0 ≤ t → |u t| ≤ M * Real.exp (-halanayRate (-α) |β| (max b (1 + M)) 0 * t)) ∧
      Tendsto u atTop (𝓝 0) := by
  have hb_τ₀ : b ≤ τ₀ := (le_max_left b (1 + M)).trans hτ₀
  have h1M_τ₀ : 1 + M ≤ τ₀ := (le_max_right b (1 + M)).trans hτ₀
  have hτ₀_nn : 0 ≤ τ₀ := by linarith
  obtain ⟨δ, hδ_pos, hshort⟩ := exists_short_time_abs_le hcone hb hM hτ₀ hsol hcausal hinit
  have hbound : ∀ t : ℝ, -τ₀ ≤ t → |u t| ≤ M := fun t ht ↦ by
    rcases le_or_gt t δ with hle | hgt
    · exact hshort t ⟨ht, hle⟩
    · refine abs_le_on_Icc_of_delay_mem hcone hM hτ₀_nn hδ_pos.le hδ_pos hsol hshort
        (fun ε hε s hs hist ↦ ?_) t ⟨hgt.le, le_rfl⟩
      have husb : u (s - b) ≤ M + ε :=
        (le_abs_self _).trans (hist (s - b) ⟨by linarith [hs.1], by linarith⟩)
      exact ⟨by linarith [hs.1, hε.2], by linarith [hcausal s (hδ_pos.le.trans hs.1)]⟩
  let r : ℝ := max b (1 + M)
  have hr_nn : 0 ≤ r := le_trans (by linarith) (le_max_right b (1 + M))
  let v : ℝ → ℝ := fun s ↦ |u s|
  have hu_cont := ((isForwardSDDDESol_iff α β b τ₀ u).mp hsol).1
  have hv_cont : ContinuousOn v (Set.Ici (-r)) :=
    continuous_abs.comp_continuousOn (hu_cont.mono (Ici_subset_Ici.mpr (neg_le_neg hτ₀)))
  have hcone' : |β| + α < 0 := mem_globalStabilityCone_iff.mp hcone
  have hexp : ∀ t : ℝ, 0 ≤ t → v t ≤ M * Real.exp (-halanayRate (-α) |β| r 0 * t) := by
    refine le_mul_exp_of_upperRightDini_le_classical (abs_nonneg β) hr_nn (by linarith) hM
      hv_cont (fun s hs ↦ hinit s ⟨by linarith [hs.1], hs.2⟩) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hdini := upperRightDini_abs_le_of_isForwardSDDDESol hsol ht0
    have hutb : u (t - b) ≤ M := (le_abs_self _).trans (hbound (t - b) (by linarith))
    have hs_mem : -(1 + u (t - b)) ∈ Set.Icc (-r) 0 :=
      ⟨by have : 1 + M ≤ r := le_max_right b (1 + M); linarith,
        by linarith [hcausal t ht0]⟩
    have hv_Icc : ContinuousOn v (Set.Icc (t - r) t) :=
      hv_cont.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1])
    have hdel_le : v (t - 1 - u (t - b)) ≤ delayWindowSup v r t := by
      simpa only [show t + -(1 + u (t - b)) = t - 1 - u (t - b) by ring] using
        le_delayWindowSup hv_Icc hs_mem
    have hmul_le := mul_le_mul_of_nonneg_left hdel_le (abs_nonneg β)
    exact hdini.trans (EReal.coe_le_coe_iff.mpr (by dsimp only [v]; linarith))
  have hrate_pos : 0 < halanayRate (-α) |β| r 0 :=
    halanayRate_pos (abs_nonneg β) hr_nn (by linarith)
  have htend_rhs : Tendsto (fun t : ℝ ↦ M * Real.exp (-halanayRate (-α) |β| r 0 * t))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -halanayRate (-α) |β| r 0 * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate_pos) tendsto_id
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul M
  have htend_u : Tendsto u atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hexp t ht) htend_rhs
  exact ⟨hbound, hexp, htend_u⟩

/-- **Small-amplitude unconditional causality and exponential stability corollary**: when
$(\alpha, \beta)$ lies in `globalStabilityCone`, $b \ge 0$, $M \in [0, 1)$, and
$\tau_0 \ge \max(b, 2)$, any forward solution $u$ of
$u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ with $|u(s)| \le M$ on $[-\tau_0, 0]$
automatically remains strictly retarded ($1 + u(t - b) > 0$ for all $t \ge 0$) without an a priori
causality assumption, stays bounded by $M$, decays exponentially, and converges to $0$ as
$t \to +\infty$. -/
theorem sdDDE_small_amplitude_exp_stability_of_mem_cone {α β b M τ₀ : ℝ} {u : ℝ → ℝ}
    (hcone : (α, β) ∈ globalStabilityCone) (hb : 0 ≤ b) (hM : M ∈ Set.Ico 0 1)
    (hτ₀ : max b 2 ≤ τ₀) (hsol : IsForwardSDDDESol α β b τ₀ u)
    (hinit : ∀ s ∈ Set.Icc (-τ₀) 0, |u s| ≤ M) :
    (∀ t : ℝ, -τ₀ ≤ t → |u t| ≤ M) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < 1 + u (t - b)) ∧
      (∀ t : ℝ, 0 ≤ t → |u t| ≤ M * Real.exp (-halanayRate (-α) |β| (max b (1 + M)) 0 * t)) ∧
      Tendsto u atTop (𝓝 0) := by
  have hb_τ₀ : b ≤ τ₀ := (le_max_left b 2).trans hτ₀
  have h2_τ₀ : 2 ≤ τ₀ := (le_max_right b 2).trans hτ₀
  have hτ₀_nn : 0 ≤ τ₀ := by linarith
  let ε₀ : ℝ := (1 - M) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (sub_pos.mpr hM.2)
  have hbound : ∀ t : ℝ, -τ₀ ≤ t → |u t| ≤ M := fun t ht ↦ by
    rcases le_or_gt t 0 with hle | hgt
    · exact hinit t ⟨ht, hle⟩
    · refine abs_le_on_Icc_of_delay_mem hcone hM.1 hτ₀_nn le_rfl hε₀_pos hsol hinit
        (fun ε hε s hs hist ↦ ?_) t ⟨hgt.le, le_rfl⟩
      have husb : |u (s - b)| ≤ M + ε :=
        hist (s - b) ⟨by linarith [hs.1], by linarith⟩
      have hMε_lt : M + ε < 1 := by dsimp [ε₀] at hε; linarith [hε.2, hM.2]
      have hub_bounds := abs_le.mp husb
      exact ⟨by linarith [hs.1, hub_bounds.2], by linarith [hub_bounds.1]⟩
  have hretarded : ∀ t : ℝ, 0 ≤ t → 0 < 1 + u (t - b) := fun t ht ↦ by
    have hub := abs_le.mp (hbound (t - b) (by linarith))
    linarith [hM.2, hub.1]
  have hmax_le : max b (1 + M) ≤ τ₀ :=
    max_le hb_τ₀ (by linarith [hM.2])
  rcases sdDDE_global_exp_stability_of_mem_cone hcone hb hM.1 hmax_le hsol
    (fun t ht ↦ by linarith [hretarded t ht]) hinit with ⟨_, hexp, htend⟩
  exact ⟨hbound, hretarded, hexp, htend⟩

/-- Concrete non-degenerate witness in `globalStabilityCone` with strictly positive state-dependence
delay $b = 1 > 0$, $\alpha = -3$, $\beta = -1 \ne 0$, amplitude $M = 1 / 2 \in (0, 1)$, and a
nonzero initial history ($u(-3 / 2) = 1 / 2$) satisfying `IsForwardSDDDESol`, strict retardedness,
positive Halanay rate, and exponential decay. -/
theorem sdDDE_cone_witness :
    let u : ℝ → ℝ := fun s ↦ min (1 / 2) (max 0 (-1 - s))
    ((-3 : ℝ), (-1 : ℝ)) ∈ globalStabilityCone ∧
      (0 : ℝ) < 1 ∧
      u (-3 / 2) = 1 / 2 ∧
      IsForwardSDDDESol (-3) (-1) 1 2 u ∧
      0 < halanayRate 3 1 (max 1 (1 + 1 / 2)) 0 ∧
      (∀ t : ℝ, -2 ≤ t → |u t| ≤ 1 / 2) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < 1 + u (t - 1)) ∧
      Tendsto u atTop (𝓝 0) := by
  intro u
  have hcone : ((-3 : ℝ), (-1 : ℝ)) ∈ globalStabilityCone := by
    rw [mem_globalStabilityCone_iff]; norm_num
  have hu_val : u (-3 / 2) = 1 / 2 := by dsimp [u]; norm_num
  have hu_cont : Continuous u :=
    continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))
  have hu_zero_ge : ∀ s : ℝ, -1 ≤ s → u s = 0 := fun s hs ↦ by
    dsimp [u]
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  have hsol : IsForwardSDDDESol (-3) (-1) 1 2 u := by
    rw [isForwardSDDDESol_iff]
    refine ⟨hu_cont.continuousOn, fun t ht ↦ ?_⟩
    have hut : u t = 0 := hu_zero_ge t (by linarith)
    have hut1 : u (t - 1) = 0 := hu_zero_ge (t - 1) (by linarith)
    have hdel : u (t - 1 - u (t - 1)) = 0 := by rw [hut1, sub_zero, hut1]
    have hrhs : (-3 : ℝ) * u t + (-1 : ℝ) * u (t - 1 - u (t - 1)) = 0 := by
      rw [hut, hdel]; norm_num
    rw [hrhs]
    exact (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr
      (fun y hy ↦ hu_zero_ge y (by linarith [mem_Ici.mp hy])) hut
  have hinit : ∀ s ∈ Set.Icc (-2 : ℝ) 0, |u s| ≤ 1 / 2 := fun s _ ↦ by
    have hnn : 0 ≤ u s := le_min (by norm_num) (le_max_left 0 (-1 - s))
    have hle : u s ≤ 1 / 2 := min_le_left (1 / 2) _
    rw [abs_of_nonneg hnn]
    exact hle
  have hrate : 0 < halanayRate 3 1 (max 1 (1 + 1 / 2)) 0 :=
    halanayRate_pos zero_le_one (by norm_num) (by norm_num)
  rcases sdDDE_small_amplitude_exp_stability_of_mem_cone hcone zero_le_one
    ⟨by norm_num, by norm_num⟩ (by norm_num) hsol hinit with ⟨hbound, hret, _, htend⟩
  exact ⟨hcone, zero_lt_one, hu_val, hsol, hrate, hbound, hret, htend⟩

end NonlinearGlobalStability

section PeriodicCausalityAndConeExclusion

/-- Uniform nonnegativity of the combined state-dependent delay $\tau(t) = 1 + u(t - b)$ on all of
$\mathbb{R}$ is equivalent to the uniform lower bound $-1 \le u(t)$ for all $t \in \mathbb{R}$. -/
theorem forall_delay_nonneg_iff_forall_neg_one_le (b : ℝ) (u : ℝ → ℝ) :
    (∀ t : ℝ, 0 ≤ 1 + u (t - b)) ↔ ∀ t : ℝ, -1 ≤ u t := by
  constructor
  · intro hdelay t
    have h := hdelay (t + b)
    rw [add_sub_cancel_right] at h
    linarith
  · intro hu t
    linarith [hu (t - b)]

/-- Threshold condition defining the locus $\mathbf{M}$ along a $T$-periodic profile $u$: the
combined state-dependent delay $1 + u(t - b)$ is nonnegative for all $t \in \mathbb{R}$ and
vanishes at some time $t_0 \in [0, T]$. -/
def IsAtMinimumDelayThreshold (b T : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ 1 + u (t - b)) ∧ ∃ t₀ ∈ Set.Icc 0 T, 1 + u (t₀ - b) = 0

lemma isAtMinimumDelayThreshold_def (b T : ℝ) (u : ℝ → ℝ) :
    IsAtMinimumDelayThreshold b T u =
      ((∀ t : ℝ, 0 ≤ 1 + u (t - b)) ∧ ∃ t₀ ∈ Set.Icc 0 T, 1 + u (t₀ - b) = 0) := by rfl

@[simp] lemma isAtMinimumDelayThreshold_iff (b T : ℝ) (u : ℝ → ℝ) :
    IsAtMinimumDelayThreshold b T u ↔
      (∀ t : ℝ, 0 ≤ 1 + u (t - b)) ∧ ∃ t₀ ∈ Set.Icc 0 T, 1 + u (t₀ - b) = 0 := by rfl

private lemma exists_sub_zsmul_mem_Icc {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∃ k : ℤ, x - k • T ∈ Set.Icc 0 T := by
  refine ⟨⌊x / T⌋, ?_⟩
  have harg : x - ⌊x / T⌋ • T = Int.fract (x / T) * T := by
    rw [Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ hT.ne']
  rw [harg]
  refine ⟨mul_nonneg (Int.fract_nonneg _) hT.le, ?_⟩
  calc Int.fract (x / T) * T ≤ 1 * T :=
        mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le hT.le
    _ = T := one_mul T

/-- For any $T$-periodic profile $u$ with $T > 0$ and any state-dependence delay $b \in \mathbb{R}$,
`IsAtMinimumDelayThreshold b T u` holds if and only if $u(t) \ge -1$ for all $t \in \mathbb{R}$ and
$u$ attains the minimum value $-1$ on $[0, T]$. -/
theorem isAtMinimumDelayThreshold_iff_min_eq_neg_one {b T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hper : Function.Periodic u T) :
    IsAtMinimumDelayThreshold b T u ↔
      (∀ t : ℝ, -1 ≤ u t) ∧ ∃ s₀ ∈ Set.Icc 0 T, u s₀ = -1 := by
  rw [isAtMinimumDelayThreshold_iff, forall_delay_nonneg_iff_forall_neg_one_le]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t₀, -, ht₀⟩
    obtain ⟨k, hk_mem⟩ := exists_sub_zsmul_mem_Icc hT (t₀ - b)
    refine ⟨(t₀ - b) - k • T, hk_mem, ?_⟩
    rw [hper.sub_zsmul_eq k]
    linarith
  · rintro ⟨s₀, -, hs₀⟩
    obtain ⟨k, hk_mem⟩ := exists_sub_zsmul_mem_Icc hT (s₀ + b)
    refine ⟨(s₀ + b) - k • T, hk_mem, ?_⟩
    have harg : (s₀ + b - k • T) - b = s₀ - k • T := by
      rw [zsmul_eq_mul]
      ring
    rw [harg, hper.sub_zsmul_eq k]
    linarith

/-- Inside `globalStabilityCone` ($|\beta| + \alpha < 0$) for $b \ge 0$, every causal $T$-periodic
($T > 0$) global solution of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ is identically zero;
consequently no nontrivial causal periodic orbit coexists with $u \equiv 0$ in the cone. -/
theorem eq_zero_of_periodic_isSDDDESol_of_mem_cone {α β b T : ℝ} {u : ℝ → ℝ}
    (hcone : (α, β) ∈ globalStabilityCone) (hb : 0 ≤ b) (hT : 0 < T)
    (hper : Function.Periodic u T) (hsol : IsSDDDESol α β b u)
    (hcausal : ∀ t : ℝ, -1 ≤ u t) : u = 0 := by
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun t ↦ ((isSDDDESol_iff α β b u).mp hsol t).continuousAt
  obtain ⟨s_max, -, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT.le) (continuous_abs.comp hu_cont).continuousOn
  let M : ℝ := |u s_max|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hbound_all : ∀ t : ℝ, |u t| ≤ M := fun t ↦ by
    obtain ⟨k, hk_mem⟩ := exists_sub_zsmul_mem_Icc hT t
    have heq : u (t - k • T) = u t := hper.sub_zsmul_eq k
    rw [← heq]
    exact hs_max hk_mem
  let τ₀ : ℝ := max b (1 + M)
  rcases sdDDE_global_exp_stability_of_mem_cone hcone hb hM_nn le_rfl
    hsol.isForwardSDDDESol (fun t _ ↦ hcausal (t - b)) (fun s _ ↦ hbound_all s) with
    ⟨_, _, htend⟩
  ext t
  change u t = 0
  have hseq_top : Tendsto (fun n : ℕ ↦ t + (n : ℝ) * T) atTop atTop :=
    tendsto_atTop_add_const_left _ t (Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop)
  have hseq_zero : Tendsto (fun n : ℕ ↦ u (t + (n : ℝ) * T)) atTop (𝓝 0) :=
    htend.comp hseq_top
  have hconst : (fun n : ℕ ↦ u (t + (n : ℝ) * T)) = fun _ : ℕ ↦ u t := by
    ext n
    simpa [nsmul_eq_mul] using hper.nsmul n t
  rw [hconst] at hseq_zero
  exact tendsto_nhds_unique tendsto_const_nhds hseq_zero

/-- Inside `globalStabilityCone` for $b \ge 0$, no $T$-periodic ($T > 0$) solution of
$u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ satisfies `IsAtMinimumDelayThreshold b T u`
(so the locus $\mathbf{M}$ is disjoint from `globalStabilityCone`). -/
theorem not_isAtMinimumDelayThreshold_of_periodic_isSDDDESol_of_mem_cone {α β b T : ℝ} {u : ℝ → ℝ}
    (hcone : (α, β) ∈ globalStabilityCone) (hb : 0 ≤ b) (hT : 0 < T)
    (hper : Function.Periodic u T) (hsol : IsSDDDESol α β b u) :
    ¬ IsAtMinimumDelayThreshold b T u := by
  intro hM
  rcases (isAtMinimumDelayThreshold_iff_min_eq_neg_one hT hper).mp hM with ⟨hcausal, s₀, -, hs₀⟩
  have hu0 : u = 0 := eq_zero_of_periodic_isSDDDESol_of_mem_cone hcone hb hT hper hsol hcausal
  rw [hu0, Pi.zero_apply] at hs₀
  norm_num at hs₀

end PeriodicCausalityAndConeExclusion

end Papers.arxiv_2110_01850
