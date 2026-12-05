module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.CriticalSonicNotFarField
public import Papers.arxiv_2107_12056.OriginAnalyticity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Origin Asymptotics and Regularity of the Critical Left Solution

Formalizes the remainder of Section 4.4 (`Asymptotics at the scaling origin, y = 0`, lines
2465–2609) of `Arxiv_v1.tex` (`arXiv:2107.12056v1`) under
standard Lean axioms:
- `lphLeftOmega_critSonicPoint_lt_two_sub_gamma`, `deriv_lphLeftOmega_critSonicPoint_pos`,
  `strictMonoOn_lphLeftOmega_critSonicPoint`: strict monotonicity $\omega'(y; \bar y_*) > 0$ on
  $(0, \bar y_*)$ (`\label{L:OMEGAMONOTONE}`).
- `tendsto_lphLeftOmega_critSonicPoint_zero`: origin velocity limit
  $\lim_{y \to 0^+} \omega(y; \bar y_*) = \frac{4 - 3\gamma}{3}$ (`\label{P:LIMITATZERO}`).
- `critSonicPoint_not_mem_sonicSetX`, `epH_lphLeft_critSonicPoint_neg`,
  `deriv_lphLeftRho_critSonicPoint_neg`, `strictAntiOn_lphLeftRho_critSonicPoint`,
  `bddAbove_lphLeftRho_critSonicPoint`, `critOriginRho`,
  `tendsto_lphLeftRho_critSonicPoint_zero`, `friedmanRho_lt_critOriginRho`: strict monotonicity,
  boundedness, and origin density limit $\rho(0) > \frac{1}{6\pi}$ (`\label{L:DENSITYMONOTONE}`).
- `critLeftRho`, `critLeftOmega`, `analyticOnNhd_even_ext_critLeft`, `contDiffOn_critLeftRho`,
  `contDiffOn_critLeftOmega`, `isClearedEulerPoissonSolOn_critLeft`, `contDiffOn_two_critLeftRho`,
  `tendsto_deriv_lphLeftOmega_critSonicPoint_zero`, `tendsto_deriv_lphLeftRho_critSonicPoint_zero`,
  `hasDerivWithinAt_critLeftRho_zero`, `hasDerivWithinAt_critLeftOmega_zero`,
  `derivWithin_critLeftRho_zero`, `derivWithin_critLeftOmega_zero`,
  `tendsto_deriv_deriv_lphLeftRho_critSonicPoint_zero`,
  `hasDerivWithinAt_derivWithin_critLeftRho_zero`: origin derivative limits, $C^2$ and $C^\infty$
  regularity up to $y = 0$, and even real-analyticity at $y = 0$ (`\label{L:REGULARITYATZERO}`).
- `witness_originAsymptotics`: concrete non-vacuity witness at $\gamma = 7 / 6$.

Source discrepancies: None.
-/

public section
noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

private lemma critSonicPoint_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < critSonicPoint γ :=
  (farFieldSonicPoint_pos hγ1 hγ2).trans (farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2)

private lemma critSonicPoint_mem_Icc {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
  let h := critSonicPoint_mem_Ico hγ1 hγ2; ⟨h.1, h.2.le⟩

/-! ### 1. Strict Monotonicity of $\omega(\cdot; \bar y_*)$ (`\label{L:OMEGAMONOTONE}`) -/

section OmegaMonotone

/-- Strict upper bound $\omega(y; \bar y_*) < 2 - \gamma$ on $(0, \bar y_*]$. -/
theorem lphLeftOmega_critSonicPoint_lt_two_sub_gamma {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y ∈ Set.Ioc 0 (critSonicPoint γ)) :
    lphLeftOmega γ (critSonicPoint γ) y < 2 - γ := by
  have hy_pos := critSonicPoint_pos hγ1 hγ2
  have hle := monotoneOn_lphLeftOmega_critSonicPoint hγ1 hγ2 hy ⟨hy_pos, le_rfl⟩ hy.2
  rw [lphLeftOmega_self hγ1 hγ2] at hle
  exact hle.trans_lt (sonicOmega0_critSonicPoint_lt_two_sub_gamma hγ1 hγ2).2

/-- Strict positivity $\omega'(y; \bar y_*) > 0$ for all $y \in (0, \bar y_*)$
(`\label{L:OMEGAMONOTONE}`). -/
theorem deriv_lphLeftOmega_critSonicPoint_pos {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y ∈ Set.Ioo 0 (critSonicPoint γ)) :
    0 < deriv (lphLeftOmega γ (critSonicPoint γ)) y := by
  have hge := deriv_lphLeftOmega_critSonicPoint_nonneg hγ1 hγ2 hy
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  have hd1 : deriv (lphLeftOmega γ (critSonicPoint γ)) y = 0 := h0.symm
  have hy_Icc := critSonicPoint_mem_Icc hγ1 hγ2
  have hs0 := sonicTime_critSonicPoint hγ1 hγ2
  have han : AnalyticOnNhd ℝ (lphLeftOmega γ (critSonicPoint γ))
      (Set.Ioo 0 (critSonicPoint γ)) := fun z hz ↦
    analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_Icc z
      ⟨hs0.symm ▸ hz.1, hz.2.trans (by linarith [lphNu_pos hγ1 hγ2])⟩
  have hmin : IsLocalMin (deriv (lphLeftOmega γ (critSonicPoint γ))) y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
      hd1.symm ▸ deriv_lphLeftOmega_critSonicPoint_nonneg hγ1 hγ2 hz
  have hd2 : deriv (deriv (lphLeftOmega γ (critSonicPoint γ))) y = 0 := hmin.deriv_eq_zero
  have hω_Ioo : lphLeftOmega γ (critSonicPoint γ) y ∈ Set.Ioo ((4 - 3 * γ) / 3) (2 - γ) :=
    ⟨lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hy,
      lphLeftOmega_critSonicPoint_lt_two_sub_gamma hγ1 hγ2 ⟨hy.1, hy.2.le⟩⟩
  have hd3 : deriv (deriv (deriv (lphLeftOmega γ (critSonicPoint γ)))) y < 0 :=
    (lphLeft_omega3_neg hγ1 hγ2 hy_Icc ⟨hs0.symm ▸ hy.1, hy.2⟩ hω_Ioo hd1 hd2).1
  have han_d1 : AnalyticOnNhd ℝ (deriv (lphLeftOmega γ (critSonicPoint γ)))
      (Set.Ioo 0 (critSonicPoint γ)) := han.deriv
  have han_d2 : AnalyticOnNhd ℝ (deriv (deriv (lphLeftOmega γ (critSonicPoint γ))))
      (Set.Ioo 0 (critSonicPoint γ)) := han_d1.deriv
  have hd2_has : HasDerivAt (deriv (deriv (lphLeftOmega γ (critSonicPoint γ))))
      (deriv (deriv (deriv (lphLeftOmega γ (critSonicPoint γ)))) y) y :=
    (han_d2 y hy).differentiableAt.hasDerivAt
  have hev_neg : ∀ᶠ z in 𝓝[>] y, deriv (deriv (lphLeftOmega γ (critSonicPoint γ))) z < 0 := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.mp hd2_has).mono_left
      (nhdsWithin_mono y fun _ hz ↦ ne_of_gt hz)).eventually (gt_mem_nhds hd3),
      self_mem_nhdsWithin] with z hq hz
    have hz_gt : y < z := hz
    rw [slope_def_field, hd2, sub_zero] at hq
    exact not_le.mp fun hge' ↦
      not_le_of_gt hq (div_nonneg hge' (sub_pos.mpr hz_gt).le)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg)
  let ε : ℝ := min (r / 2) ((critSonicPoint γ - y) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith [hy.2])
  have hsub : Set.Icc y (y + ε) ⊆ Set.Ioo 0 (critSonicPoint γ) := fun z hz ↦
    ⟨hy.1.trans_le hz.1, hz.2.trans_lt (by
      linarith [min_le_right (r / 2) ((critSonicPoint γ - y) / 2)])⟩
  have hanti : StrictAntiOn (deriv (lphLeftOmega γ (critSonicPoint γ))) (Set.Icc y (y + ε)) :=
    strictAntiOn_of_deriv_neg (convex_Icc y (y + ε)) (han_d1.continuousOn.mono hsub)
      fun z hz ↦ by
        rw [interior_Icc] at hz
        refine hr ?_ hz.1
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
        linarith [hz.2, min_le_left (r / 2) ((critSonicPoint γ - y) / 2)]
  have hlt := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : y < y + ε)
  rw [hd1] at hlt
  exact not_le_of_gt hlt
    (deriv_lphLeftOmega_critSonicPoint_nonneg hγ1 hγ2 (hsub ⟨by linarith, le_rfl⟩))

/-- Strict monotonicity of $\omega(\cdot; \bar y_*)$ on $(0, \bar y_*]$. -/
theorem strictMonoOn_lphLeftOmega_critSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    StrictMonoOn (lphLeftOmega γ (critSonicPoint γ)) (Set.Ioc 0 (critSonicPoint γ)) := by
  have hy_Icc := critSonicPoint_mem_Icc hγ1 hγ2
  have hs0 := sonicTime_critSonicPoint hγ1 hγ2
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (critSonicPoint γ))
    (hs0 ▸ continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc) fun z hz ↦ ?_
  rw [interior_Ioc] at hz
  exact deriv_lphLeftOmega_critSonicPoint_pos hγ1 hγ2 hz

end OmegaMonotone

/-! ### 2. Origin Limit of $\omega(\cdot; \bar y_*)$ (`\label{P:LIMITATZERO}`) -/

section LimitAtZero

private lemma tendsto_nhdsGT_sInf_of_monotoneOn {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hmono : MonotoneOn f (Set.Ioo 0 b)) (hbdd : BddBelow (f '' Set.Ioo 0 b)) :
    Tendsto f (𝓝[>] 0) (𝓝 (sInf (f '' Set.Ioo 0 b))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hne : (f '' Set.Ioo 0 b).Nonempty := ⟨f (b / 2), b / 2, ⟨by positivity, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  refine ⟨y₀, hy₀.1, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hy] at hdist
  have hy_Ioo : y ∈ Set.Ioo 0 b := ⟨hy, hdist.trans hy₀.2⟩
  have hge : sInf (f '' Set.Ioo 0 b) ≤ f y := csInf_le hbdd ⟨y, hy_Ioo, rfl⟩
  have hle : f y ≤ f y₀ := hmono hy_Ioo hy₀ hdist.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

private lemma tendsto_nhdsGT_sSup_of_antitoneOn {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hanti : AntitoneOn f (Set.Ioo 0 b)) (hbdd : BddAbove (f '' Set.Ioo 0 b)) :
    Tendsto f (𝓝[>] 0) (𝓝 (sSup (f '' Set.Ioo 0 b))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hne : (f '' Set.Ioo 0 b).Nonempty := ⟨f (b / 2), b / 2, ⟨by positivity, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
  refine ⟨y₀, hy₀.1, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hy] at hdist
  have hy_Ioo : y ∈ Set.Ioo 0 b := ⟨hy, hdist.trans hy₀.2⟩
  have hle : f y ≤ sSup (f '' Set.Ioo 0 b) := le_csSup hbdd ⟨y, hy_Ioo, rfl⟩
  have hge : f y₀ ≤ f y := hanti hy_Ioo hy₀ hdist.le
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun y : ℝ ↦ y ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) :=
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
  rwa [Real.zero_rpow hp.ne'] at h1

private lemma tendsto_sq_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using h1

private lemma tendsto_rpow_neg_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun y : ℝ ↦ y ^ (-p)) (𝓝[>] 0) atTop := by
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ^ p :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ Real.rpow_pos_of_pos hy p
  have hinv : Tendsto (fun y : ℝ ↦ (y ^ p)⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_nhdsGT_zero hp) hpos)
  refine hinv.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
  exact (Real.rpow_neg (le_of_lt hy) p).symm

private lemma rho_lower_rpow_of_omega_lim_gt {γ ω_lim : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hω_lim_gt : (4 - 3 * γ) / 3 < ω_lim)
    (hω_ge : ∀ y ∈ Set.Ioo 0 (critSonicPoint γ), ω_lim ≤ lphLeftOmega γ (critSonicPoint γ) y) :
    let αbar := (3 * ω_lim - (4 - 3 * γ)) / ω_lim
    ∃ y₀ ∈ Set.Ioo 0 (critSonicPoint γ), ∃ c₁ > 0,
      ∀ y ∈ Set.Ioo 0 y₀, c₁ * y ^ (-αbar) ≤ lphLeftRho γ (critSonicPoint γ) y := by
  intro αbar
  set y_bar := critSonicPoint γ
  set ρ := lphLeftRho γ y_bar
  set ω := lphLeftOmega γ y_bar
  have hy_bar_pos : 0 < y_bar := critSonicPoint_pos hγ1 hγ2
  have hω_lim_pos : 0 < ω_lim := (div_pos (by linarith) (by norm_num)).trans hω_lim_gt
  have hsol := (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).1
  let g : ℝ → ℝ := fun y ↦ y ^ αbar * ρ y
  have hg_deriv : ∀ y ∈ Set.Ioo 0 y_bar, HasDerivAt g
      (αbar * y ^ (αbar - 1) * ρ y + y ^ αbar * deriv ρ y) y := fun y hy ↦ by
    have hdρ := (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hy.1 hy.2)).1
    exact (Real.hasDerivAt_rpow_const (p := αbar) (Or.inl hy.1.ne')).mul (hdρ.deriv ▸ hdρ)
  have hg_nonpos : ∀ y ∈ Set.Ioo 0 y_bar, deriv g y ≤ 0 := fun y hy ↦ by
    rw [(hg_deriv y hy).deriv]
    have hρ_pos : 0 < ρ y := ((isEulerPoissonSolOn_def.mp hsol).2.2 y hy).2.1
    have hω_ge_y : ω_lim ≤ ω y := hω_ge y hy
    have hω_pos : 0 < ω y := hω_lim_pos.trans_le hω_ge_y
    have hd := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hy.1 hy.2)
    have hdω_nn := deriv_lphLeftOmega_critSonicPoint_nonneg hγ1 hγ2 hy
    rw [hd.2.deriv, epOmegaRHS_def] at hdω_nn
    rw [hd.1.deriv, epRhoRHS_def]
    have hA_ge : αbar ≤ (3 * ω y - (4 - 3 * γ)) / ω y := by
      dsimp [αbar]; rw [div_le_div_iff₀ hω_lim_pos hω_pos]
      nlinarith [show 0 < 4 - 3 * γ by linarith]
    have hyhG : y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) ≤ -αbar / y := by
      have h1 : y * ω y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) ≤
          (4 - 3 * γ - 3 * ω y) / y := by linarith
      have h2 : (4 - 3 * γ - 3 * ω y) / y ≤ -(αbar * ω y) / y := by
        rw [div_le_div_iff_of_pos_right hy.1]
        have := (le_div_iff₀ hω_pos).mp hA_ge; linarith
      have h3 : ω y * (y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) ≤ ω y * (-αbar / y) := by
        have hl : ω y * (y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) =
            y * ω y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) := by ring
        have hr : ω y * (-αbar / y) = -(αbar * ω y) / y := by ring
        linarith
      exact le_of_mul_le_mul_left h3 hω_pos
    have hsum : αbar / y + y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) ≤ 0 := by
      have hneg : -αbar / y = -(αbar / y) := neg_div y αbar
      linarith
    have hfac : αbar * y ^ (αbar - 1) * ρ y +
        y ^ αbar * (y * ρ y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) =
        y ^ αbar * ρ y * (αbar / y + y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) := by
      rw [Real.rpow_sub_one hy.1.ne' αbar]; ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_pos_of_pos hy.1 αbar).le hρ_pos.le) hsum
  have hg_anti : AntitoneOn g (Set.Ioo 0 y_bar) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 y_bar)
      (fun y hy ↦ (hg_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioo] at hy
        exact (hg_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [interior_Ioo] at hy; exact hg_nonpos y hy)
  let y₀ := y_bar / 2
  have hy₀ : y₀ ∈ Set.Ioo 0 y_bar := ⟨by positivity, by dsimp [y₀]; linarith⟩
  have hρ_y₀ : 0 < ρ y₀ := ((isEulerPoissonSolOn_def.mp hsol).2.2 y₀ hy₀).2.1
  refine ⟨y₀, hy₀, g y₀, mul_pos (Real.rpow_pos_of_pos hy₀.1 αbar) hρ_y₀, fun y hy ↦ ?_⟩
  have hle := hg_anti ⟨hy.1, hy.2.trans hy₀.2⟩ hy₀ hy.2.le
  rw [Real.rpow_neg hy.1.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hy.1 αbar)]
  simpa [g, mul_comm] using hle

private lemma epH_epG_rpow_bounds_of_rho_lower {γ αbar y₀ c₁ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hα_pos : 0 < αbar) (hy₀ : y₀ ∈ Set.Ioo 0 (critSonicPoint γ)) (hc₁ : 0 < c₁)
    (hρ_low : ∀ y ∈ Set.Ioo 0 y₀, c₁ * y ^ (-αbar) ≤ lphLeftRho γ (critSonicPoint γ) y) :
    ∃ c_h > 0, ∃ c_G > 0, ∀ᶠ y in 𝓝[>] 0,
      epH γ (lphLeftRho γ (critSonicPoint γ) y) (lphLeftOmega γ (critSonicPoint γ) y) ≤
        -c_h * y ^ (-αbar) ∧
      c_G * y ^ (-((γ - 1) * αbar)) ≤
        epG γ y (lphLeftRho γ (critSonicPoint γ) y) (lphLeftOmega γ (critSonicPoint γ) y) := by
  set y_bar := critSonicPoint γ
  set ρ := lphLeftRho γ y_bar
  set ω := lphLeftOmega γ y_bar
  let c_h : ℝ := 2 * π * c₁ / 3
  let c_G : ℝ := (γ / 2) * c₁ ^ (γ - 1)
  have hc_h : 0 < c_h := by positivity
  have hc_G : 0 < c_G := by positivity
  refine ⟨c_h, hc_h, c_G, hc_G, ?_⟩
  let M_poly : ℝ := 2 * (2 - γ) ^ 2 + (γ - 1) * (2 - γ) + (γ - 1) * (2 - γ)
  have h1 : ∀ᶠ y : ℝ in 𝓝[>] 0, M_poly ≤ c_h * y ^ (-αbar) :=
    ((tendsto_rpow_neg_nhdsGT_zero hα_pos).const_mul_atTop hc_h).eventually_ge_atTop M_poly
  have h2 : ∀ᶠ y : ℝ in 𝓝[>] 0, y ^ 2 * (2 - γ) ^ 2 ≤ c_G * y ^ (-((γ - 1) * αbar)) := by
    have hleft : Tendsto (fun y : ℝ ↦ y ^ 2 * (2 - γ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sq_nhdsGT_zero.mul_const ((2 - γ) ^ 2)
    have hright : Tendsto (fun y : ℝ ↦ c_G * y ^ (-((γ - 1) * αbar))) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (mul_pos (by linarith) hα_pos)).const_mul_atTop hc_G
    filter_upwards [hleft.eventually (Iic_mem_nhds one_pos), hright.eventually_ge_atTop 1] with
      y hy1 hy2
    exact hy1.trans hy2
  filter_upwards [Ioo_mem_nhdsGT hy₀.1, h1, h2] with y hy hM hsq
  have hy_bar : y ∈ Set.Ioo 0 y_bar := ⟨hy.1, hy.2.trans hy₀.2⟩
  have hω_gt := lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hy_bar
  have hω_lt := lphLeftOmega_critSonicPoint_lt_two_sub_gamma hγ1 hγ2 ⟨hy_bar.1, hy_bar.2.le⟩
  have hω_pos : 0 < ω y := (div_pos (by linarith) (by norm_num)).trans hω_gt
  have hρ_y := hρ_low y hy
  have hρ_nn : 0 ≤ ρ y := (mul_nonneg hc₁.le (Real.rpow_pos_of_pos hy.1 (-αbar)).le).trans hρ_y
  constructor
  · rw [epH_def]
    have hpoly : 2 * ω y ^ 2 + (γ - 1) * ω y + (γ - 1) * (2 - γ) ≤ M_poly := by
      dsimp [M_poly]; nlinarith [hω_pos, hω_lt]
    have h4pi : 0 < 4 * π / (4 - 3 * γ) := div_pos (by positivity) (by linarith)
    have hprod : 4 * π / (4 - 3 * γ) * ρ y * ω y ≥ 2 * c_h * y ^ (-αbar) := by
      have hm := mul_le_mul hρ_y hω_gt.le (div_nonneg (by linarith) (by norm_num)) hρ_nn
      have hmul := mul_le_mul_of_nonneg_left hm h4pi.le
      have halg : 4 * π / (4 - 3 * γ) * (c₁ * y ^ (-αbar) * ((4 - 3 * γ) / 3)) =
          2 * c_h * y ^ (-αbar) := by
        dsimp [c_h]; field_simp [show (4 : ℝ) - 3 * γ ≠ 0 by linarith]; ring
      linarith [show 4 * π / (4 - 3 * γ) * ρ y * ω y =
        4 * π / (4 - 3 * γ) * (ρ y * ω y) by ring]
    linarith
  · rw [epG_def]
    have hpow : (c₁ * y ^ (-αbar)) ^ (γ - 1) ≤ ρ y ^ (γ - 1) :=
      Real.rpow_le_rpow (mul_nonneg hc₁.le (Real.rpow_pos_of_pos hy.1 (-αbar)).le) hρ_y
        (by linarith)
    rw [Real.mul_rpow hc₁.le (Real.rpow_pos_of_pos hy.1 (-αbar)).le,
      ← Real.rpow_mul hy.1.le, show -αbar * (γ - 1) = -((γ - 1) * αbar) by ring] at hpow
    have hω_sq : y ^ 2 * ω y ^ 2 ≤ y ^ 2 * (2 - γ) ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hω_lt.le) (sq_nonneg y)
    have hγpow : 2 * (c_G * y ^ (-((γ - 1) * αbar))) ≤ γ * ρ y ^ (γ - 1) := by
      dsimp [c_G]; nlinarith [hpow]
    linarith

private lemma neg_epH_upper_rpow_of_bounds {γ ω_lim c_h c_G δ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hω_lim_gt : (4 - 3 * γ) / 3 < ω_lim)
    (hω_tend : Tendsto (lphLeftOmega γ (critSonicPoint γ)) (𝓝[>] 0) (𝓝 ω_lim))
    (hc_h : 0 < c_h) (hc_G : 0 < c_G) (hδ : 0 < δ)
    (hbounds : ∀ᶠ y in 𝓝[>] 0,
      epH γ (lphLeftRho γ (critSonicPoint γ) y) (lphLeftOmega γ (critSonicPoint γ) y) ≤
        -c_h * y ^ (-((3 * ω_lim - (4 - 3 * γ)) / ω_lim)) ∧
      c_G * y ^ (-((γ - 1) * ((3 * ω_lim - (4 - 3 * γ)) / ω_lim))) ≤
        epG γ y (lphLeftRho γ (critSonicPoint γ) y) (lphLeftOmega γ (critSonicPoint γ) y)) :
    let αbar := (3 * ω_lim - (4 - 3 * γ)) / ω_lim
    ∃ C₂ > 0, ∀ᶠ y in 𝓝[>] 0,
      -epH γ (lphLeftRho γ (critSonicPoint γ) y) (lphLeftOmega γ (critSonicPoint γ) y) ≤
        C₂ * y ^ (-(αbar * (1 + δ))) := by
  intro αbar
  set y_bar := critSonicPoint γ
  set ρ := lphLeftRho γ y_bar
  set ω := lphLeftOmega γ y_bar
  have hy_bar_pos : 0 < y_bar := critSonicPoint_pos hγ1 hγ2
  have hω_lim_pos : 0 < ω_lim := (div_pos (by linarith) (by norm_num)).trans hω_lim_gt
  have hα_pos : 0 < αbar := div_pos (by linarith) hω_lim_pos
  have hsol := (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).1
  have hA_tend : Tendsto (fun y ↦ (3 * ω y - (4 - 3 * γ)) / ω y) (𝓝[>] 0) (𝓝 αbar) :=
    ((hω_tend.const_mul 3).sub tendsto_const_nhds).div hω_tend hω_lim_pos.ne'
  have hterm1 : ∀ᶠ y in 𝓝[>] 0, (3 * ω y - (4 - 3 * γ)) / ω y ≤ αbar * (1 + δ / 3) :=
    hA_tend.eventually (Iic_mem_nhds (by nlinarith))
  have hterm2 : ∀ᶠ y in 𝓝[>] 0,
      y ^ 2 * (4 * ω y ^ 2 + (γ - 1) * ω y) / epG γ y (ρ y) (ω y) ≤ αbar * (δ / 3) := by
    let B₂ : ℝ := 4 * (2 - γ) ^ 2 + (γ - 1) * (2 - γ)
    have hB₂_pos : 0 < B₂ := add_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
      (mul_pos (by linarith) (by linarith))
    have hsq_tend : Tendsto (fun y : ℝ ↦ y ^ 2 * B₂ / c_G) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_sq_nhdsGT_zero.mul_const B₂).div_const c_G
    filter_upwards [Ioo_mem_nhdsGT (lt_min hy_bar_pos one_pos), hbounds,
      hsq_tend.eventually (Iic_mem_nhds (show 0 < αbar * (δ / 3) by positivity))] with
      y hy hb hq
    have hy_Ioo : y ∈ Set.Ioo 0 y_bar := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
    have hy_le1 : y ≤ 1 := hy.2.le.trans (min_le_right _ _)
    have hω_lt := lphLeftOmega_critSonicPoint_lt_two_sub_gamma hγ1 hγ2 ⟨hy_Ioo.1, hy_Ioo.2.le⟩
    have hω_pos : 0 < ω y := (div_pos (by linarith) (by norm_num)).trans
      (lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hy_Ioo)
    have hG_ge : c_G ≤ epG γ y (ρ y) (ω y) := by
      have h1 : 1 ≤ y ^ (-((γ - 1) * αbar)) := by
        rw [Real.rpow_neg hy.1.le, one_le_inv₀ (Real.rpow_pos_of_pos hy.1 _)]
        exact Real.rpow_le_one hy.1.le hy_le1 (by nlinarith)
      nlinarith [hb.2]
    have hnum : y ^ 2 * (4 * ω y ^ 2 + (γ - 1) * ω y) ≤ y ^ 2 * B₂ :=
      mul_le_mul_of_nonneg_left (by dsimp [B₂]; nlinarith [hω_pos, hω_lt]) (sq_nonneg y)
    exact (div_le_div₀ (by positivity) hnum hc_G hG_ge).trans hq
  have hterm3 : ∀ᶠ y in 𝓝[>] 0,
      |(2 * ω y ^ 2 - (γ - 1) * (2 - γ)) * ((4 - 3 * γ - 3 * ω y) / ω y)| ≤
        αbar * (δ / 3) * (-epH γ (ρ y) (ω y)) := by
    let B₃ : ℝ := (2 * (2 - γ) ^ 2 + (γ - 1) * (2 - γ)) * (3 * (2 - γ) / ((4 - 3 * γ) / 3))
    have hbig : ∀ᶠ y : ℝ in 𝓝[>] 0, B₃ ≤ αbar * (δ / 3) * (c_h * y ^ (-αbar)) :=
      (((tendsto_rpow_neg_nhdsGT_zero hα_pos).const_mul_atTop hc_h).const_mul_atTop
        (show 0 < αbar * (δ / 3) by positivity)).eventually_ge_atTop B₃
    filter_upwards [Ioo_mem_nhdsGT hy_bar_pos, hbounds, hbig] with y hy hb hB
    have hω_gt := lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hy
    have hω_lt := lphLeftOmega_critSonicPoint_lt_two_sub_gamma hγ1 hγ2 ⟨hy.1, hy.2.le⟩
    have hω_pos : 0 < ω y := (div_pos (by linarith) (by norm_num)).trans hω_gt
    have ha1 : |2 * ω y ^ 2 - (γ - 1) * (2 - γ)| ≤ 2 * (2 - γ) ^ 2 + (γ - 1) * (2 - γ) :=
      abs_le.mpr ⟨by nlinarith [hω_pos, hω_lt], by nlinarith [hω_pos, hω_lt]⟩
    have ha2 : |(4 - 3 * γ - 3 * ω y) / ω y| ≤ 3 * (2 - γ) / ((4 - 3 * γ) / 3) := by
      rw [abs_div, abs_of_pos hω_pos, abs_of_neg (by linarith)]
      exact div_le_div₀ (by linarith) (by linarith) (div_pos (by linarith) (by norm_num)) hω_gt.le
    have hprod : |(2 * ω y ^ 2 - (γ - 1) * (2 - γ)) * ((4 - 3 * γ - 3 * ω y) / ω y)| ≤ B₃ := by
      rw [abs_mul]; exact mul_le_mul ha1 ha2 (abs_nonneg _)
        (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg (by linarith) (by linarith)))
    exact hprod.trans (hB.trans (mul_le_mul_of_nonneg_left (by linarith [hb.1]) (by positivity)))
  have hall : ∀ᶠ y in 𝓝[>] 0, y ∈ Set.Ioo 0 y_bar ∧
      epH γ (ρ y) (ω y) < 0 ∧
      y * deriv (fun z ↦ epH γ (ρ z) (ω z)) y ≤
        αbar * (1 + δ) * (-epH γ (ρ y) (ω y)) := by
    filter_upwards [Ioo_mem_nhdsGT hy_bar_pos, hbounds, hterm1, hterm2, hterm3] with
      y hy hb ht1 ht2 ht3
    have hω_pos : 0 < ω y := (div_pos (by linarith) (by norm_num)).trans
      (lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hy)
    have hH_neg : epH γ (ρ y) (ω y) < 0 := by
      have hneg : -c_h * y ^ (-αbar) < 0 := by
        rw [neg_mul, neg_lt_zero]
        exact mul_pos hc_h (Real.rpow_pos_of_pos hy.1 (-αbar))
      exact hb.1.trans_lt hneg
    refine ⟨hy, hH_neg, ?_⟩
    rw [(hasDerivAt_epH_expanded hsol (Ioo_mem_nhds hy.1 hy.2) hω_pos.ne').deriv]
    have hrew : y * ((2 * ω y ^ 2 - (γ - 1) * (2 - γ) + epH γ (ρ y) (ω y)) *
          ((4 - 3 * γ - 3 * ω y) / (y * ω y)) -
          y * epH γ (ρ y) (ω y) * (4 * ω y ^ 2 + (γ - 1) * ω y) / epG γ y (ρ y) (ω y)) =
        (-epH γ (ρ y) (ω y)) * ((3 * ω y - (4 - 3 * γ)) / ω y +
          y ^ 2 * (4 * ω y ^ 2 + (γ - 1) * ω y) / epG γ y (ρ y) (ω y)) +
        (2 * ω y ^ 2 - (γ - 1) * (2 - γ)) * ((4 - 3 * γ - 3 * ω y) / ω y) := by
      field_simp [hy.1.ne', hω_pos.ne']; ring
    rw [hrew]
    have hnegH_pos : 0 < -epH γ (ρ y) (ω y) := neg_pos.mpr hH_neg
    have hmain := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hnegH_pos.le
    linarith [(abs_le.mp ht3).2]
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hall)
  let y₁ := min (r / 2) (y_bar / 2)
  have hy₁_pos : 0 < y₁ := lt_min (by positivity) (by positivity)
  have hy₁_mem : ∀ y ∈ Set.Ioc 0 y₁, y ∈ Set.Ioo 0 y_bar ∧ epH γ (ρ y) (ω y) < 0 ∧
      y * deriv (fun z ↦ epH γ (ρ z) (ω z)) y ≤ αbar * (1 + δ) * (-epH γ (ρ y) (ω y)) :=
    fun y hy ↦ hr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact hy.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))) hy.1
  let p : ℝ := αbar * (1 + δ)
  let q : ℝ → ℝ := fun y ↦ y ^ p * (-epH γ (ρ y) (ω y))
  have hq_deriv : ∀ y ∈ Set.Ioc 0 y₁, HasDerivAt q
      (p * y ^ (p - 1) * (-epH γ (ρ y) (ω y)) +
        y ^ p * (-deriv (fun z ↦ epH γ (ρ z) (ω z)) y)) y := fun y hy ↦ by
    have hIoo := (hy₁_mem y hy).1
    have hω_pos : 0 < ω y := (div_pos (by linarith) (by norm_num)).trans
      (lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hIoo)
    have hdH := hasDerivAt_epH_expanded hsol (Ioo_mem_nhds hIoo.1 hIoo.2) hω_pos.ne'
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.1.ne')).mul
      (hdH.deriv ▸ hdH).neg
  have hq_mono : MonotoneOn q (Set.Ioc 0 y₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 y₁)
      (fun y hy ↦ (hq_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioc] at hy
        exact (hq_deriv y ⟨hy.1, hy.2.le⟩).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [interior_Ioc] at hy
        have hmem := hy₁_mem y ⟨hy.1, hy.2.le⟩
        rw [(hq_deriv y ⟨hy.1, hy.2.le⟩).deriv]
        have hfac : p * y ^ (p - 1) * (-epH γ (ρ y) (ω y)) +
            y ^ p * (-deriv (fun z ↦ epH γ (ρ z) (ω z)) y) =
            y ^ (p - 1) * (p * (-epH γ (ρ y) (ω y)) -
              y * deriv (fun z ↦ epH γ (ρ z) (ω z)) y) := by
          rw [Real.rpow_sub_one hy.1.ne' p]; field_simp [hy.1.ne']; ring
        rw [hfac]
        exact mul_nonneg (Real.rpow_pos_of_pos hy.1 (p - 1)).le
          (by dsimp [p]; linarith [hmem.2.2])
  have hq_y₁_pos : 0 < q y₁ :=
    mul_pos (Real.rpow_pos_of_pos hy₁_pos p) (neg_pos.mpr (hy₁_mem y₁ ⟨hy₁_pos, le_rfl⟩).2.1)
  refine ⟨q y₁, hq_y₁_pos, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hy₁_pos] with y hy
  have hle := hq_mono ⟨hy.1, hy.2.le⟩ ⟨hy₁_pos, le_rfl⟩ hy.2.le
  rw [Real.rpow_neg hy.1.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy.1 p)]
  simpa [q, mul_comm] using hle

/-- The relative velocity converges to the Friedman value as $y \to 0^+$
(`\label{P:LIMITATZERO}`): $\lim_{y \to 0^+} \omega(y; \bar y_*) = \frac{4 - 3\gamma}{3}$. -/
theorem tendsto_lphLeftOmega_critSonicPoint_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Tendsto (lphLeftOmega γ (critSonicPoint γ)) (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)) := by
  set y_bar := critSonicPoint γ
  set ρ := lphLeftRho γ y_bar
  set ω := lphLeftOmega γ y_bar
  have hy_bar_pos : 0 < y_bar := critSonicPoint_pos hγ1 hγ2
  have hbdd : BddBelow (ω '' Set.Ioo 0 y_bar) :=
    ⟨(4 - 3 * γ) / 3, by
      rintro _ ⟨y, hy, rfl⟩; exact (lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hy).le⟩
  set ω_lim := sInf (ω '' Set.Ioo 0 y_bar)
  have hω_tend : Tendsto ω (𝓝[>] 0) (𝓝 ω_lim) :=
    tendsto_nhdsGT_sInf_of_monotoneOn hy_bar_pos
      ((monotoneOn_lphLeftOmega_critSonicPoint hγ1 hγ2).mono fun _ hy ↦ ⟨hy.1, hy.2.le⟩) hbdd
  suffices hEq : ω_lim = (4 - 3 * γ) / 3 by rwa [← hEq]
  have hω_lim_ge : (4 - 3 * γ) / 3 ≤ ω_lim :=
    le_csInf ⟨ω (y_bar / 2), y_bar / 2, ⟨by positivity, by linarith⟩, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact (lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hy).le)
  have hω_lim_lt : ω_lim < 2 - γ := by
    have hmid : y_bar / 2 ∈ Set.Ioo 0 y_bar := ⟨by positivity, by linarith⟩
    exact (csInf_le hbdd ⟨y_bar / 2, hmid, rfl⟩).trans_lt
      (lphLeftOmega_critSonicPoint_lt_two_sub_gamma hγ1 hγ2 ⟨hmid.1, hmid.2.le⟩)
  refine eq_of_le_of_not_lt ?_ (not_lt.mpr hω_lim_ge)
  by_contra hlt; push Not at hlt
  have hω_lim_pos : 0 < ω_lim := (div_pos (by linarith) (by norm_num)).trans hlt
  let αbar : ℝ := (3 * ω_lim - (4 - 3 * γ)) / ω_lim
  have hα_pos : 0 < αbar := div_pos (by linarith) hω_lim_pos
  have hα_lt : (2 - γ) * αbar < 2 := by
    dsimp [αbar]; rw [mul_div_assoc', div_lt_iff₀ hω_lim_pos]; nlinarith [hω_lim_lt]
  have hω_ge : ∀ y ∈ Set.Ioo 0 y_bar, ω_lim ≤ ω y := fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩
  obtain ⟨y₀, hy₀, c₁, hc₁, hρ_low⟩ := rho_lower_rpow_of_omega_lim_gt hγ1 hγ2 hlt hω_ge
  obtain ⟨c_h, hc_h, c_G, hc_G, hbounds⟩ :=
    epH_epG_rpow_bounds_of_rho_lower hγ1 hγ2 hα_pos hy₀ hc₁ hρ_low
  let δ : ℝ := (2 - (2 - γ) * αbar) / (2 * αbar)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨C₂, hC₂, hH_up⟩ :=
    neg_epH_upper_rpow_of_bounds hγ1 hγ2 hlt hω_tend hc_h hc_G hδ_pos hbounds
  let e : ℝ := (2 - (2 - γ) * αbar) / 2
  have he_pos : 0 < e := by dsimp [e]; linarith
  have he_eq : 1 - αbar * (1 + δ) + (γ - 1) * αbar = e - 1 := by
    dsimp [δ, e]; field_simp [hα_pos.ne']; ring
  let K : ℝ := (2 - γ) * C₂ / c_G
  have hsmall : ∀ᶠ y : ℝ in 𝓝[>] 0, K * y ^ e < αbar * ω_lim :=
    ((tendsto_rpow_nhdsGT_zero he_pos).const_mul K).eventually
      (by rw [mul_zero]; exact gt_mem_nhds (mul_pos hα_pos hω_lim_pos))
  have hsol := (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).1
  have hev_ioo : ∀ᶠ y in 𝓝[>] 0, y ∈ Set.Ioo 0 y_bar := Ioo_mem_nhdsGT hy_bar_pos
  obtain ⟨y, hy_Ioo, hb, hup, hsm⟩ :=
    (hev_ioo.and (hbounds.and (hH_up.and hsmall))).exists
  have hdω_nn := deriv_lphLeftOmega_critSonicPoint_nonneg hγ1 hγ2 hy_Ioo
  rw [(hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hy_Ioo.1 hy_Ioo.2)).2.deriv,
    epOmegaRHS_def] at hdω_nn
  have hω_lt := lphLeftOmega_critSonicPoint_lt_two_sub_gamma hγ1 hγ2 ⟨hy_Ioo.1, hy_Ioo.2.le⟩
  have hω_pos : 0 < ω y := hω_lim_pos.trans_le (hω_ge y hy_Ioo)
  have hG_pos : 0 < c_G * y ^ (-((γ - 1) * αbar)) :=
    mul_pos hc_G (Real.rpow_pos_of_pos hy_Ioo.1 _)
  have hterm1 : (4 - 3 * γ - 3 * ω y) / y ≤ -(αbar * ω_lim) / y := by
    rw [div_le_div_iff_of_pos_right hy_Ioo.1]
    have hαω : αbar * ω_lim = 3 * ω_lim - (4 - 3 * γ) := by
      dsimp [αbar]; field_simp [hω_lim_pos.ne']
    linarith [hω_ge y hy_Ioo]
  have hH_neg : epH γ (ρ y) (ω y) < 0 := by
    have hneg : -c_h * y ^ (-αbar) < 0 := by
      rw [neg_mul, neg_lt_zero]
      exact mul_pos hc_h (Real.rpow_pos_of_pos hy_Ioo.1 (-αbar))
    exact hb.1.trans_lt hneg
  have hterm2 : -(y * ω y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) ≤ (K * y ^ e) / y := by
    have hrew : -(y * ω y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) =
        y * ω y * (-epH γ (ρ y) (ω y)) / epG γ y (ρ y) (ω y) := by ring
    rw [hrew]
    have hnum : y * ω y * (-epH γ (ρ y) (ω y)) ≤
        y * (2 - γ) * (C₂ * y ^ (-(αbar * (1 + δ)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hω_lt.le hy_Ioo.1.le) hup
        (neg_pos.mpr hH_neg).le (mul_nonneg hy_Ioo.1.le (by linarith))
    have hdiv := div_le_div₀
      ((mul_nonneg (mul_nonneg hy_Ioo.1.le hω_pos.le) (neg_pos.mpr hH_neg).le).trans hnum)
      hnum hG_pos hb.2
    refine hdiv.trans_eq ?_
    have hpow_comb : y * y ^ (-(αbar * (1 + δ))) / y ^ (-((γ - 1) * αbar)) = y ^ e / y := by
      calc y * y ^ (-(αbar * (1 + δ))) / y ^ (-((γ - 1) * αbar))
          = y ^ (1 : ℝ) * y ^ (-(αbar * (1 + δ))) / y ^ (-((γ - 1) * αbar)) := by
            rw [Real.rpow_one]
        _ = y ^ (1 + -(αbar * (1 + δ)) - -((γ - 1) * αbar)) := by
            rw [← Real.rpow_add hy_Ioo.1, ← Real.rpow_sub hy_Ioo.1]
        _ = y ^ (e - 1) := by
            rw [show 1 + -(αbar * (1 + δ)) - -((γ - 1) * αbar) =
              1 - αbar * (1 + δ) + (γ - 1) * αbar by ring, he_eq]
        _ = y ^ e / y := Real.rpow_sub_one hy_Ioo.1.ne' e
    dsimp [K]
    calc y * (2 - γ) * (C₂ * y ^ (-(αbar * (1 + δ)))) / (c_G * y ^ (-((γ - 1) * αbar)))
        = ((2 - γ) * C₂ / c_G) * (y * y ^ (-(αbar * (1 + δ))) / y ^ (-((γ - 1) * αbar))) := by
          ring
      _ = ((2 - γ) * C₂ / c_G) * (y ^ e / y) := by rw [hpow_comb]
      _ = ((2 - γ) * C₂ / c_G * y ^ e) / y := by ring
  have hlt_zero : (4 - 3 * γ - 3 * ω y) / y -
      y * ω y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) < 0 := by
    have : (-(αbar * ω_lim) + K * y ^ e) / y < 0 :=
      div_neg_of_neg_of_pos (by linarith) hy_Ioo.1
    linarith [show (-(αbar * ω_lim) + K * y ^ e) / y =
      -(αbar * ω_lim) / y + (K * y ^ e) / y by ring]
  linarith

end LimitAtZero

/-! ### 3. Monotonicity, Boundedness, and Origin Limit of $\rho$ (`\label{L:DENSITYMONOTONE}`) -/

section DensityMonotone

/-- The critical sonic point $\bar y_*$ does not lie in $\mathcal{X}(\gamma)$. -/
theorem critSonicPoint_not_mem_sonicSetX {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critSonicPoint γ ∉ sonicSetX γ := by
  intro hX
  have hs0 := sonicTime_critSonicPoint hγ1 hγ2
  have hgt := hX.2.2; rw [hs0] at hgt
  have hbdd := hX.2.1; rw [hs0] at hbdd
  have htend := tendsto_lphLeftOmega_critSonicPoint_zero hγ1 hγ2
  have hev_ioo : ∀ᶠ y in 𝓝[>] 0, y ∈ Set.Ioo 0 (critSonicPoint γ) :=
    Ioo_mem_nhdsGT (critSonicPoint_pos hγ1 hγ2)
  obtain ⟨y, hy_Ioo, hy_lt⟩ := (hev_ioo.and (htend.eventually (gt_mem_nhds hgt))).exists
  exact not_le_of_gt hy_lt (csInf_le hbdd ⟨y, hy_Ioo, rfl⟩)

/-- Strict negativity $h(\rho(y; \bar y_*), \omega(y; \bar y_*)) < 0$ on $(0, \bar y_*)$. -/
theorem epH_lphLeft_critSonicPoint_neg {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y ∈ Set.Ioo 0 (critSonicPoint γ)) :
    epH γ (lphLeftRho γ (critSonicPoint γ) y) (lphLeftOmega γ (critSonicPoint γ) y) < 0 :=
  epH_lphLeft_neg_on_critTime_of_not_mem_sonicSetX hγ1 hγ2 (critSonicPoint_mem_Ico hγ1 hγ2)
    (critSonicPoint_not_mem_sonicSetX hγ1 hγ2) y (by rwa [critTime_critSonicPoint hγ1 hγ2])

/-- Strict negativity $\rho'(y; \bar y_*) < 0$ for all $y \in (0, \bar y_*]$. -/
theorem deriv_lphLeftRho_critSonicPoint_neg {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y ∈ Set.Ioc 0 (critSonicPoint γ)) :
    deriv (lphLeftRho γ (critSonicPoint γ)) y < 0 :=
  deriv_lphLeftRho_neg_on_critTime_Ioc hγ1 hγ2 (critSonicPoint_mem_Ico hγ1 hγ2)
    (critSonicPoint_not_mem_sonicSetX hγ1 hγ2) y (by rwa [critTime_critSonicPoint hγ1 hγ2])

/-- Strict antitonicity of $\rho(\cdot; \bar y_*)$ on $(0, \bar y_*]$. -/
theorem strictAntiOn_lphLeftRho_critSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    StrictAntiOn (lphLeftRho γ (critSonicPoint γ)) (Set.Ioc 0 (critSonicPoint γ)) := by
  have hy_Icc := critSonicPoint_mem_Icc hγ1 hγ2
  have hs0 := sonicTime_critSonicPoint hγ1 hγ2
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (critSonicPoint γ))
    (hs0 ▸ continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_Icc) fun z hz ↦ ?_
  rw [interior_Ioc] at hz
  exact deriv_lphLeftRho_critSonicPoint_neg hγ1 hγ2 ⟨hz.1, hz.2.le⟩

private lemma tendsto_atTop_of_not_bddAbove_antitoneOn {f : ℝ → ℝ} {b : ℝ}
    (hanti : AntitoneOn f (Set.Ioo 0 b)) (hunb : ¬ BddAbove (f '' Set.Ioo 0 b)) :
    Tendsto f (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hex : ∃ y₀ ∈ Set.Ioo 0 b, M < f y₀ := by
    by_contra h; push Not at h
    exact hunb ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩
  obtain ⟨y₀, hy₀, hM⟩ := hex
  filter_upwards [Ioo_mem_nhdsGT hy₀.1] with y hy
  exact hM.le.trans (hanti ⟨hy.1, hy.2.trans hy₀.2⟩ hy₀ hy.2.le)

/-- Boundedness of $\rho(\cdot; \bar y_*)$ on $(0, \bar y_*)$ (`\label{L:DENSITYMONOTONE}`). -/
theorem bddAbove_lphLeftRho_critSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    BddAbove (lphLeftRho γ (critSonicPoint γ) '' Set.Ioo 0 (critSonicPoint γ)) := by
  by_contra hunb
  set y_bar := critSonicPoint γ
  set ρ := lphLeftRho γ y_bar
  set ω := lphLeftOmega γ y_bar
  have hy_bar_pos : 0 < y_bar := critSonicPoint_pos hγ1 hγ2
  have hsol := (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).1
  have hρ_anti : AntitoneOn ρ (Set.Ioo 0 y_bar) :=
    (strictAntiOn_lphLeftRho_critSonicPoint hγ1 hγ2).antitoneOn.mono fun _ hy ↦ ⟨hy.1, hy.2.le⟩
  have hρ_top : Tendsto ρ (𝓝[>] 0) atTop := tendsto_atTop_of_not_bddAbove_antitoneOn hρ_anti hunb
  have hω_tend := tendsto_lphLeftOmega_critSonicPoint_zero hγ1 hγ2
  have hρ_gm1_top : Tendsto (fun y ↦ ρ y ^ (γ - 1)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < γ - 1)).comp hρ_top
  have hH_ratio : Tendsto (fun y ↦ -epH γ (ρ y) (ω y) / (4 * π / 3 * ρ y)) (𝓝[>] 0) (𝓝 1) := by
    have hpoly_tend : Tendsto
        (fun y ↦ (2 * ω y ^ 2 + (γ - 1) * ω y + (γ - 1) * (2 - γ)) / (4 * π / 3 * ρ y))
        (𝓝[>] 0) (𝓝 0) :=
      Tendsto.div_atTop ((((hω_tend.pow 2).const_mul 2).add (hω_tend.const_mul (γ - 1))).add
        tendsto_const_nhds) (hρ_top.const_mul_atTop (by positivity))
    have hfirst : Tendsto (fun y ↦ 3 / (4 - 3 * γ) * ω y) (𝓝[>] 0) (𝓝 1) := by
      have h1 : 3 / (4 - 3 * γ) * ((4 - 3 * γ) / 3) = 1 := by
        field_simp [show (4 : ℝ) - 3 * γ ≠ 0 by linarith]
      rw [← h1]; exact hω_tend.const_mul _
    have hsub1 : Tendsto
        (fun y ↦ 3 / (4 - 3 * γ) * ω y -
          (2 * ω y ^ 2 + (γ - 1) * ω y + (γ - 1) * (2 - γ)) / (4 * π / 3 * ρ y))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using hfirst.sub hpoly_tend
    refine hsub1.congr' ?_
    filter_upwards [hρ_top.eventually_gt_atTop 0] with y hρ_pos
    rw [epH_def]
    have h43 : (4 : ℝ) - 3 * γ ≠ 0 := by linarith
    field_simp [h43, Real.pi_ne_zero, hρ_pos.ne']; ring
  have hG_ratio : Tendsto (fun y ↦ epG γ y (ρ y) (ω y) / (γ * ρ y ^ (γ - 1))) (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun y ↦ y ^ 2 * ω y ^ 2 / (γ * ρ y ^ (γ - 1))) (𝓝[>] 0) (𝓝 0) :=
      Tendsto.div_atTop (tendsto_sq_nhdsGT_zero.mul (hω_tend.pow 2))
        (hρ_gm1_top.const_mul_atTop (by linarith))
    have hsub2 : Tendsto (fun y ↦ 1 - y ^ 2 * ω y ^ 2 / (γ * ρ y ^ (γ - 1))) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hsub
    refine hsub2.congr' ?_
    filter_upwards [hρ_top.eventually_gt_atTop 0] with y hρ_pos
    rw [epG_def]
    have hpow_ne : ρ y ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    field_simp [show γ ≠ 0 by linarith, hpow_ne]
  have hHG_ratio : Tendsto
      (fun y ↦ (-epH γ (ρ y) (ω y) / (4 * π / 3 * ρ y)) /
        (epG γ y (ρ y) (ω y) / (γ * ρ y ^ (γ - 1)))) (𝓝[>] 0) (𝓝 1) := by
    have hdiv := hH_ratio.div hG_ratio one_ne_zero
    rwa [div_one] at hdiv
  let A₀ : ℝ := 4 * π / (3 * γ)
  have hA₀_pos : 0 < A₀ := by positivity
  have hsmall : ∀ᶠ y in 𝓝[>] 0, y ∈ Set.Ioo 0 y_bar ∧ 0 < ρ y ∧
      (A₀ / 2) * ρ y ^ (2 - γ) ≤ -epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) ∧
      -epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) ≤ (2 * A₀) * ρ y ^ (2 - γ) ∧
      (4 - 3 * γ) / 6 ≤ ω y := by
    filter_upwards [Ioo_mem_nhdsGT hy_bar_pos, hρ_top.eventually_gt_atTop 0,
      hHG_ratio.eventually
        (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hω_tend.eventually (Ici_mem_nhds (by linarith : (4 - 3 * γ) / 6 < (4 - 3 * γ) / 3))] with
      y hy hρ_pos hrat hω_ge
    have hG_pos : 0 < epG γ y (ρ y) (ω y) :=
      (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).2 y hy
    have hrew : -epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) =
        ((-epH γ (ρ y) (ω y) / (4 * π / 3 * ρ y)) /
          (epG γ y (ρ y) (ω y) / (γ * ρ y ^ (γ - 1)))) * (A₀ * ρ y ^ (2 - γ)) := by
      have hpow : ρ y / ρ y ^ (γ - 1) = ρ y ^ (2 - γ) := by
        calc ρ y / ρ y ^ (γ - 1) = ρ y ^ (1 : ℝ) / ρ y ^ (γ - 1) := by rw [Real.rpow_one]
          _ = ρ y ^ ((1 : ℝ) - (γ - 1)) := (Real.rpow_sub hρ_pos _ _).symm
          _ = ρ y ^ (2 - γ) := by ring_nf
      have hpow_ne : ρ y ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
      dsimp [A₀]; rw [← hpow]
      field_simp [hρ_pos.ne', hpow_ne, Real.pi_ne_zero, show γ ≠ 0 by linarith, hG_pos.ne']
    have hfac_pos : 0 < A₀ * ρ y ^ (2 - γ) := mul_pos hA₀_pos (Real.rpow_pos_of_pos hρ_pos _)
    refine ⟨hy, hρ_pos, ?_, ?_, hω_ge⟩ <;> rw [hrew] <;> nlinarith [hrat.1, hrat.2, hfac_pos]
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsmall)
  let y₀ := min (r / 2) (y_bar / 2)
  have hy₀_pos : 0 < y₀ := lt_min (by positivity) (by positivity)
  have hy₀_mem : ∀ y ∈ Set.Ioc 0 y₀, y ∈ Set.Ioo 0 y_bar ∧ 0 < ρ y ∧
      (A₀ / 2) * ρ y ^ (2 - γ) ≤ -epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) ∧
      -epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) ≤ (2 * A₀) * ρ y ^ (2 - γ) ∧
      (4 - 3 * γ) / 6 ≤ ω y := fun y hy ↦ hr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
    exact hy.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))) hy.1
  let B : ℝ := (2 - γ) * A₀
  have hB_pos : 0 < B := mul_pos (by linarith) hA₀_pos
  let u : ℝ → ℝ := fun y ↦ ρ y ^ (γ - 2) - B * y ^ 2
  have hu_deriv : ∀ y ∈ Set.Ioc 0 y₀, HasDerivAt u
      ((γ - 2) * ρ y ^ (γ - 2 - 1) * deriv ρ y - B * (2 * y)) y := fun y hy ↦ by
    have hmem := hy₀_mem y hy
    have hdρ := (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hmem.1.1 hmem.1.2)).1
    have h1 := (Real.hasDerivAt_rpow_const (p := γ - 2) (Or.inl hmem.2.1.ne')).comp y
      (hdρ.deriv ▸ hdρ)
    have h2 : HasDerivAt (fun z : ℝ ↦ B * z ^ 2) (B * (2 * y)) y := by
      simpa [mul_comm, mul_assoc] using (hasDerivAt_pow 2 y).const_mul B
    exact h1.sub h2
  have hu_anti : AntitoneOn u (Set.Ioc 0 y₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 y₀)
      (fun y hy ↦ (hu_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioc] at hy
        exact (hu_deriv y ⟨hy.1, hy.2.le⟩).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [interior_Ioc] at hy
        have hmem := hy₀_mem y ⟨hy.1, hy.2.le⟩
        rw [(hu_deriv y ⟨hy.1, hy.2.le⟩).deriv]
        have hdρ := (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol
          (Ioo_mem_nhds hmem.1.1 hmem.1.2)).1.deriv
        rw [hdρ, epRhoRHS_def]
        have hrew : (γ - 2) * ρ y ^ (γ - 2 - 1) *
            (y * ρ y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) =
            (2 - γ) * y * (ρ y ^ (γ - 2 - 1) * ρ y) *
              (-epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) := by ring
        rw [hrew]
        have hpow_mul : ρ y ^ (γ - 2 - 1) * ρ y = ρ y ^ (γ - 2) := by
          calc ρ y ^ (γ - 2 - 1) * ρ y = ρ y ^ (γ - 2 - 1) * ρ y ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ρ y ^ ((γ - 2 - 1) + 1) := (Real.rpow_add hmem.2.1 _ _).symm
            _ = ρ y ^ (γ - 2) := by ring_nf
        have hpow_cancel : ρ y ^ (γ - 2) * ρ y ^ (2 - γ) = 1 := by
          rw [← Real.rpow_add hmem.2.1, show (γ - 2) + (2 - γ) = 0 by ring, Real.rpow_zero]
        rw [hpow_mul]
        have hfac_nn : 0 ≤ (2 - γ) * y * ρ y ^ (γ - 2) :=
          mul_nonneg (mul_nonneg (by linarith) hy.1.le) (Real.rpow_pos_of_pos hmem.2.1 _).le
        have hle := mul_le_mul_of_nonneg_left hmem.2.2.2.1 hfac_nn
        have hrhs : (2 - γ) * y * ρ y ^ (γ - 2) * (2 * A₀ * ρ y ^ (2 - γ)) = B * (2 * y) := by
          dsimp [B]
          calc (2 - γ) * y * ρ y ^ (γ - 2) * (2 * A₀ * ρ y ^ (2 - γ))
              = (2 - γ) * A₀ * (2 * y) * (ρ y ^ (γ - 2) * ρ y ^ (2 - γ)) := by ring
            _ = (2 - γ) * A₀ * (2 * y) := by rw [hpow_cancel, mul_one]
        linarith
  have hu_tend0 : Tendsto (fun y ↦ ρ y ^ (γ - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h2g : Tendsto (fun y ↦ ρ y ^ (2 - γ)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 2 - γ)).comp hρ_top
    refine (tendsto_inv_atTop_zero.comp h2g).congr' ?_
    filter_upwards [hρ_top.eventually_gt_atTop 0] with y hρ_pos
    simp only [Function.comp_apply, ← Real.rpow_neg hρ_pos.le, neg_sub]
  have hu_lim0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hBy2 : Tendsto (fun y : ℝ ↦ B * y ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sq_nhdsGT_zero.const_mul B
    simpa [u] using hu_tend0.sub hBy2
  have hρ_low_sq : ∀ y ∈ Set.Ioc 0 y₀, 1 / (B * y ^ 2) ≤ ρ y ^ (2 - γ) := fun y hy ↦ by
    have hu_nonpos : u y ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hev_ioo : ∀ᶠ z in 𝓝[>] 0, z ∈ Set.Ioo 0 y := Ioo_mem_nhdsGT hy.1
      have hev_lt : ∀ᶠ z in 𝓝[>] 0, u z < u y := hu_lim0.eventually (Iio_mem_nhds hpos)
      obtain ⟨z, hz_Ioo, hz_lt⟩ := (hev_ioo.and hev_lt).exists
      have hz_mem : z ∈ Set.Ioc 0 y₀ := ⟨hz_Ioo.1, hz_Ioo.2.le.trans hy.2⟩
      exact not_le_of_gt hz_lt (hu_anti hz_mem hy hz_Ioo.2.le)
    have hρ_pos := (hy₀_mem y hy).2.1
    have hle : ρ y ^ (γ - 2) ≤ B * y ^ 2 := by dsimp [u] at hu_nonpos; linarith
    have hinv : (B * y ^ 2)⁻¹ ≤ (ρ y ^ (γ - 2))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hρ_pos _) hle
    rw [one_div]
    refine hinv.trans_eq ?_
    rw [← Real.rpow_neg hρ_pos.le, neg_sub]
  let c₁ : ℝ := ((4 - 3 * γ) / 6) * (A₀ / 2) / B
  have hc₁_pos : 0 < c₁ := by
    have h43 : 0 < 4 - 3 * γ := by linarith
    dsimp [c₁]; positivity
  have hω_rem : ∀ᶠ y in 𝓝[>] 0, -(c₁ / 2) ≤ 4 - 3 * γ - 3 * ω y := by
    have hsub_t : Tendsto (fun y ↦ 4 - 3 * γ - 3 * ω y) (𝓝[>] 0)
        (𝓝 (4 - 3 * γ - 3 * ((4 - 3 * γ) / 3))) :=
      (tendsto_const_nhds (x := 4 - 3 * γ)).sub (hω_tend.const_mul 3)
    have ht : Tendsto (fun y ↦ 4 - 3 * γ - 3 * ω y) (𝓝[>] 0) (𝓝 0) := by
      rwa [show 4 - 3 * γ - 3 * ((4 - 3 * γ) / 3) = 0 by ring] at hsub_t
    exact ht.eventually (Ici_mem_nhds (by linarith))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hω_rem)
  let y₁ : ℝ := min (r₁ / 2) y₀
  have hy₁_pos : 0 < y₁ := lt_min (by positivity) hy₀_pos
  have hdω_low : ∀ y ∈ Set.Ioo 0 y₁, c₁ / (2 * y) ≤ deriv ω y := fun y hy ↦ by
    have hy_Ioc : y ∈ Set.Ioc 0 y₀ := ⟨hy.1, hy.2.le.trans (min_le_right _ _)⟩
    have hmem := hy₀_mem y hy_Ioc
    have hrem : -(c₁ / 2) ≤ 4 - 3 * γ - 3 * ω y := hr₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact hy.2.trans (lt_of_le_of_lt (min_le_left _ _) (by linarith))) hy.1
    rw [(hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hmem.1.1 hmem.1.2)).2.deriv,
      epOmegaRHS_def]
    have hquot_nn : 0 ≤ -epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y) :=
      (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hmem.2.1 _).le).trans hmem.2.2.1
    have hprod : c₁ / y ^ 2 ≤ ω y * (-epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) := by
      have h1 : ((4 - 3 * γ) / 6) * ((A₀ / 2) * (1 / (B * y ^ 2))) ≤
          ω y * (-epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) :=
        mul_le_mul hmem.2.2.2.2
          ((mul_le_mul_of_nonneg_left (hρ_low_sq y hy_Ioc) (by positivity)).trans hmem.2.2.1)
          (by positivity) ((div_nonneg (by linarith) (by norm_num)).trans hmem.2.2.2.2)
      have h2 : ((4 - 3 * γ) / 6) * ((A₀ / 2) * (1 / (B * y ^ 2))) = c₁ / y ^ 2 := by
        dsimp [c₁]; field_simp [hB_pos.ne', hy.1.ne']
      linarith
    have hy_prod : c₁ / y ≤ -(y * ω y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) := by
      have h1 := mul_le_mul_of_nonneg_left hprod hy.1.le
      have hl : y * (c₁ / y ^ 2) = c₁ / y := by field_simp [hy.1.ne']
      have hr : y * (ω y * (-epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y))) =
          -(y * ω y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) := by ring
      linarith
    have ht1 : -(c₁ / 2) / y ≤ (4 - 3 * γ - 3 * ω y) / y :=
      div_le_div_of_nonneg_right hrem hy.1.le
    have halg : -(c₁ / 2) / y + c₁ / y = c₁ / (2 * y) := by field_simp [hy.1.ne']; ring
    linarith
  have hmvt : ∀ x ∈ Set.Ioo 0 (y₁ / 2), c₁ / 4 ≤ ω (2 * x) - ω x := fun x hx ↦ by
    have hx2_lt : 2 * x < y₁ := by linarith [hx.2]
    have hx4_pos : 0 < 4 * x := by linarith [hx.1]
    have hsub_bar : ∀ z ∈ Set.Icc x (2 * x), z ∈ Set.Ioo 0 y_bar := fun z hz ↦
      ⟨hx.1.trans_le hz.1,
        (hz.2.trans_lt hx2_lt).trans_le ((min_le_right _ _).trans
          ((min_le_right _ _).trans (by linarith)))⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ω (fun z ↦ deriv ω z)
      (by linarith [hx.1] : x < 2 * x)
      (fun z hz ↦ (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol
        (Ioo_mem_nhds (hsub_bar z hz).1 (hsub_bar z hz).2)).2.continuousAt.continuousWithinAt)
      (fun z hz ↦ by
        have hd := (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol
          (Ioo_mem_nhds (hsub_bar z ⟨hz.1.le, hz.2.le⟩).1
            (hsub_bar z ⟨hz.1.le, hz.2.le⟩).2)).2
        exact hd.deriv ▸ hd)
    have hξ_Ioo : ξ ∈ Set.Ioo 0 y₁ := ⟨hx.1.trans hξ.1, hξ.2.trans hx2_lt⟩
    have hd_ge : c₁ / (4 * x) ≤ deriv ω ξ :=
      (div_le_div_of_nonneg_left hc₁_pos.le (by linarith [hξ_Ioo.1]) (by linarith [hξ.2])).trans
        (hdω_low ξ hξ_Ioo)
    rw [hslope, show 2 * x - x = x by ring, div_le_div_iff₀ hx4_pos hx.1] at hd_ge
    nlinarith
  let seq : ℕ → ℝ := fun n ↦ (y₁ / 2) / 2 ^ n
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
  have hseq_le : ∀ n : ℕ, seq n ≤ y₁ / 2 := fun n ↦ by
    dsimp [seq]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hseq_step : ∀ n : ℕ, 2 * seq (n + 1) = seq n := fun n ↦ by
    dsimp [seq]; rw [pow_succ]; field_simp
  have hseq_diff : ∀ n : ℕ, (n : ℝ) * (c₁ / 4) ≤ ω (y₁ / 2) - ω (seq n) := by
    intro n; induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hxn1 : seq (n + 1) ∈ Set.Ioo 0 (y₁ / 2) := ⟨hseq_pos (n + 1), by
        have := hseq_step n; have := hseq_le n; linarith [hseq_pos (n + 1)]⟩
      have hstep := hmvt (seq (n + 1)) hxn1
      rw [hseq_step] at hstep
      push_cast; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((ω (y₁ / 2) - (4 - 3 * γ) / 3) / (c₁ / 4))
  have hN_mul : ω (y₁ / 2) - (4 - 3 * γ) / 3 < (N : ℝ) * (c₁ / 4) :=
    (div_lt_iff₀ (by positivity)).mp hN
  have hN_Ioo : seq N ∈ Set.Ioo 0 y_bar := ⟨hseq_pos N, by
    have h1 : y₁ ≤ y₀ := min_le_right _ _
    have h2 : y₀ ≤ y_bar / 2 := min_le_right _ _
    linarith [hseq_le N]⟩
  have hω_gt := lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hN_Ioo
  linarith [hseq_diff N]

/-- Origin density limit $\rho_0(\gamma) = \lim_{y \to 0^+} \rho(y; \bar y_*)$ of the critical
global left solution (`\label{L:DENSITYMONOTONE}`). -/
@[expose] def critOriginRho (γ : ℝ) : ℝ :=
  sSup (lphLeftRho γ (critSonicPoint γ) '' Set.Ioo 0 (critSonicPoint γ))

theorem critOriginRho_def (γ : ℝ) :
    critOriginRho γ = sSup (lphLeftRho γ (critSonicPoint γ) '' Set.Ioo 0 (critSonicPoint γ)) :=
  rfl

/-- The density of the critical left solution converges monotonically to `critOriginRho γ` as
$y \to 0^+$ (`\label{L:DENSITYMONOTONE}`). -/
theorem tendsto_lphLeftRho_critSonicPoint_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Tendsto (lphLeftRho γ (critSonicPoint γ)) (𝓝[>] 0) (𝓝 (critOriginRho γ)) := by
  rw [critOriginRho_def]
  exact tendsto_nhdsGT_sSup_of_antitoneOn (critSonicPoint_pos hγ1 hγ2)
    ((strictAntiOn_lphLeftRho_critSonicPoint hγ1 hγ2).antitoneOn.mono fun _ hy ↦ ⟨hy.1, hy.2.le⟩)
    (bddAbove_lphLeftRho_critSonicPoint hγ1 hγ2)

/-- Strict inequality $\frac{1}{6\pi} < \rho_0(\gamma)$ between the Friedman density and the
origin density of the critical global left solution (`\label{L:DENSITYMONOTONE}`). -/
theorem friedmanRho_lt_critOriginRho {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    friedmanRho < critOriginRho γ := by
  set y_bar := critSonicPoint γ
  set ρ := lphLeftRho γ y_bar
  set ω := lphLeftOmega γ y_bar
  have hy_bar_pos : 0 < y_bar := critSonicPoint_pos hγ1 hγ2
  have hρ_tend := tendsto_lphLeftRho_critSonicPoint_zero hγ1 hγ2
  have hω_tend := tendsto_lphLeftOmega_critSonicPoint_zero hγ1 hγ2
  have hH_tend : Tendsto (fun y ↦ epH γ (ρ y) (ω y)) (𝓝[>] 0)
      (𝓝 (epH γ (critOriginRho γ) ((4 - 3 * γ) / 3))) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ epH γ p.1 p.2) := by
      simp only [epH_def]
      fun_prop
    exact (hcont.tendsto _).comp (hρ_tend.prodMk_nhds hω_tend)
  have hH_le : epH γ (critOriginRho γ) ((4 - 3 * γ) / 3) ≤ 0 :=
    le_of_tendsto hH_tend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hy_bar_pos) fun y hy ↦
      (epH_lphLeft_critSonicPoint_neg hγ1 hγ2 hy).le)
  have hρ_ge : friedmanRho ≤ critOriginRho γ := by
    rw [epH_def] at hH_le
    rw [friedmanRho_def]
    have h43 : (4 : ℝ) - 3 * γ ≠ 0 := by linarith
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have halg : 2 * ((4 - 3 * γ) / 3) ^ 2 + (γ - 1) * ((4 - 3 * γ) / 3) +
        (γ - 1) * (2 - γ) - 4 * π / (4 - 3 * γ) * critOriginRho γ * ((4 - 3 * γ) / 3) =
        2 / 9 - (4 * π / 3) * critOriginRho γ := by
      field_simp [h43, hpi]; ring
    rw [halg] at hH_le
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine lt_of_le_of_ne hρ_ge fun hEq ↦ ?_
  have hsol_F : IsEulerPoissonSolOn γ (Set.Ioo 0 y_bar)
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega γ) := by
    refine ((isClearedEulerPoissonSolOn_friedman (by linarith : γ ≠ 4 / 3)).mono
      (Set.subset_univ _)).to_nonSonic (fun _ hy ↦ hy.1.ne') (fun y hy ↦ ?_)
    have hsonic := isSonicPoint_friedman (by linarith : 0 < γ) hγ2
    rw [isSonicPoint_iff, epG_def] at hsonic
    rw [epG_def]
    have hy_lt_yF : y < friedmanSonicPoint γ := hy.2.trans (critSonicPoint_mem_Ico hγ1 hγ2).2
    have hωF_pos : 0 < friedmanOmega γ := friedmanOmega_pos hγ2
    have hsq : y ^ 2 * friedmanOmega γ ^ 2 < friedmanSonicPoint γ ^ 2 * friedmanOmega γ ^ 2 :=
      mul_lt_mul_of_pos_right (sq_lt_sq' (by linarith [hy.1]) hy_lt_yF) (sq_pos_of_pos hωF_pos)
    linarith
  obtain ⟨_, heq_ω⟩ := eqOn_of_isEulerPoissonSolOn_tendsto_zero hγ1 hγ2 hy_bar_pos friedmanRho_pos
    (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).1 hsol_F (hEq ▸ hρ_tend) hω_tend
    tendsto_const_nhds (by rw [friedmanOmega_def]; exact tendsto_const_nhds)
  have hmid : y_bar / 2 ∈ Set.Ioo 0 y_bar := ⟨by positivity, by linarith⟩
  have h1 := heq_ω hmid
  dsimp only at h1
  rw [friedmanOmega_def] at h1
  exact (lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hmid).ne' h1

end DensityMonotone

/-! ### 4. Origin Regularity and Even Real-Analyticity (`\label{L:REGULARITYATZERO}`) -/

section RegularityAtZero

/-- Global critical left density profile extended continuously to $y = 0$ by
$\rho(0; \bar y_*) = \rho_0(\gamma)$. -/
@[expose] def critLeftRho (γ y : ℝ) : ℝ :=
  if y = 0 then critOriginRho γ else lphLeftRho γ (critSonicPoint γ) y

theorem critLeftRho_def (γ y : ℝ) :
    critLeftRho γ y = if y = 0 then critOriginRho γ else lphLeftRho γ (critSonicPoint γ) y :=
  rfl

@[simp, grind =]
theorem critLeftRho_zero (γ : ℝ) : critLeftRho γ 0 = critOriginRho γ := by
  simp [critLeftRho_def]

@[simp, grind =]
theorem critLeftRho_of_ne_zero {γ y : ℝ} (hy : y ≠ 0) :
    critLeftRho γ y = lphLeftRho γ (critSonicPoint γ) y := by
  simp [critLeftRho_def, hy]

/-- Global critical left relative velocity profile extended continuously to $y = 0$ by
$\omega(0; \bar y_*) = \frac{4 - 3\gamma}{3}$. -/
@[expose] def critLeftOmega (γ y : ℝ) : ℝ :=
  if y = 0 then (4 - 3 * γ) / 3 else lphLeftOmega γ (critSonicPoint γ) y

theorem critLeftOmega_def (γ y : ℝ) :
    critLeftOmega γ y =
      if y = 0 then (4 - 3 * γ) / 3 else lphLeftOmega γ (critSonicPoint γ) y :=
  rfl

@[simp, grind =]
theorem critLeftOmega_zero (γ : ℝ) : critLeftOmega γ 0 = (4 - 3 * γ) / 3 := by
  simp [critLeftOmega_def]

@[simp, grind =]
theorem critLeftOmega_of_ne_zero {γ y : ℝ} (hy : y ≠ 0) :
    critLeftOmega γ y = lphLeftOmega γ (critSonicPoint γ) y := by
  simp [critLeftOmega_def, hy]

private lemma critLeftRho_eqOn_Ioo (γ : ℝ) :
    Set.EqOn (critLeftRho γ) (lphLeftRho γ (critSonicPoint γ))
      (Set.Ioo 0 (critSonicPoint γ)) :=
  fun _ hy ↦ critLeftRho_of_ne_zero hy.1.ne'

private lemma critLeftOmega_eqOn_Ioo (γ : ℝ) :
    Set.EqOn (critLeftOmega γ) (lphLeftOmega γ (critSonicPoint γ))
      (Set.Ioo 0 (critSonicPoint γ)) :=
  fun _ hy ↦ critLeftOmega_of_ne_zero hy.1.ne'

private lemma isEulerPoissonSolOn_critLeft_Ioo {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsEulerPoissonSolOn γ (Set.Ioo 0 (critSonicPoint γ))
      (critLeftRho γ) (critLeftOmega γ) := by
  have hsol := (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).1
  rw [isEulerPoissonSolOn_def] at hsol ⊢
  have heq_ρ := critLeftRho_eqOn_Ioo γ
  have heq_ω := critLeftOmega_eqOn_Ioo γ
  refine ⟨hsol.1.congr heq_ρ, hsol.2.1.congr heq_ω, fun y hy ↦ ?_⟩
  rcases hsol.2.2 y hy with ⟨hy0, hρpos, hG0, hdρ, hdω⟩
  rw [← heq_ρ hy] at hρpos hG0 hdρ hdω
  rw [← heq_ω hy] at hG0 hdρ hdω
  exact ⟨hy0, hρpos, hG0,
    hdρ.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun z hz ↦ heq_ρ hz) (heq_ρ hy),
    hdω.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun z hz ↦ heq_ω hz) (heq_ω hy)⟩

/-- Even real-analyticity at $y = 0$, $C^\infty$ regularity on $[0, \bar y_*)$, and cleared
Euler-Poisson solvability up to $y = 0$ for `(critLeftRho γ, critLeftOmega γ)`
(`\label{L:REGULARITYATZERO}`). -/
theorem analyticOnNhd_even_ext_critLeft {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y
    let ω_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftOmega γ (-y) else critLeftOmega γ y
    AnalyticOnNhd ℝ ρ_ext (Set.Ioo (-critSonicPoint γ) (critSonicPoint γ)) ∧
      AnalyticOnNhd ℝ ω_ext (Set.Ioo (-critSonicPoint γ) (critSonicPoint γ)) ∧
      AnalyticOnNhd ℝ ρ_ext (Set.Ico 0 (critSonicPoint γ)) ∧
      AnalyticOnNhd ℝ ω_ext (Set.Ico 0 (critSonicPoint γ)) ∧
      ContDiffOn ℝ ⊤ (critLeftRho γ) (Set.Ico 0 (critSonicPoint γ)) ∧
      ContDiffOn ℝ ⊤ (critLeftOmega γ) (Set.Ico 0 (critSonicPoint γ)) ∧
      IsClearedEulerPoissonSolOn γ (Set.Ico 0 (critSonicPoint γ))
        (critLeftRho γ) (critLeftOmega γ) := by
  have hy_bar_pos := critSonicPoint_pos hγ1 hγ2
  have hρ₀_pos : 0 < critOriginRho γ :=
    friedmanRho_pos.trans (friedmanRho_lt_critOriginRho hγ1 hγ2)
  have hρ_lim : Tendsto (critLeftRho γ) (𝓝[>] 0) (𝓝 (critOriginRho γ)) :=
    (tendsto_lphLeftRho_critSonicPoint_zero hγ1 hγ2).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hy_bar_pos) fun y hy ↦
        (critLeftRho_of_ne_zero hy.1.ne').symm)
  have hω_lim : Tendsto (critLeftOmega γ) (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)) :=
    (tendsto_lphLeftOmega_critSonicPoint_zero hγ1 hγ2).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hy_bar_pos) fun y hy ↦
        (critLeftOmega_of_ne_zero hy.1.ne').symm)
  exact analyticAt_even_ext_zero_of_isEulerPoissonSolOn hγ1 hγ2 hy_bar_pos hρ₀_pos
    (isEulerPoissonSolOn_critLeft_Ioo hγ1 hγ2) hρ_lim hω_lim
    (critLeftRho_zero γ) (critLeftOmega_zero γ)

/-- Smoothness $C^\infty$ of `critLeftRho γ` on $[0, \bar y_*)$ (`\label{L:REGULARITYATZERO}`). -/
theorem contDiffOn_critLeftRho {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContDiffOn ℝ ⊤ (critLeftRho γ) (Set.Ico 0 (critSonicPoint γ)) :=
  (analyticOnNhd_even_ext_critLeft hγ1 hγ2).2.2.2.2.1

/-- Smoothness $C^\infty$ of `critLeftOmega γ` on $[0, \bar y_*)$ (`\label{L:REGULARITYATZERO}`). -/
theorem contDiffOn_critLeftOmega {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContDiffOn ℝ ⊤ (critLeftOmega γ) (Set.Ico 0 (critSonicPoint γ)) :=
  (analyticOnNhd_even_ext_critLeft hγ1 hγ2).2.2.2.2.2.1

/-- Cleared-denominator Euler-Poisson solvability of `(critLeftRho γ, critLeftOmega γ)` on
$[0, \bar y_*)$. -/
theorem isClearedEulerPoissonSolOn_critLeft {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsClearedEulerPoissonSolOn γ (Set.Ico 0 (critSonicPoint γ))
      (critLeftRho γ) (critLeftOmega γ) :=
  (analyticOnNhd_even_ext_critLeft hγ1 hγ2).2.2.2.2.2.2

/-- $C^2$ regularity of `critLeftRho γ` up to $y = 0$ on $[0, \bar y_*)$
(`\label{L:REGULARITYATZERO}`). -/
theorem contDiffOn_two_critLeftRho {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContDiffOn ℝ 2 (critLeftRho γ) (Set.Ico 0 (critSonicPoint γ)) :=
  (contDiffOn_critLeftRho hγ1 hγ2).of_le le_top

private lemma deriv_even_ext_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (heven : ∀ y, f (-y) = f y) : deriv f 0 = 0 := by
  have hd : HasDerivAt f (deriv f 0) 0 := hf.differentiableAt.hasDerivAt
  have hd0 : HasDerivAt f (deriv f (-0)) (-0) := by simpa using hd
  have hd_neg : HasDerivAt (fun y ↦ f (-y)) (deriv f (-0) * (-1)) 0 :=
    hd0.comp 0 (hasDerivAt_neg 0)
  have hfun : (fun y ↦ f (-y)) = f := funext heven
  rw [hfun, neg_zero] at hd_neg
  linarith [hd.unique hd_neg]

private lemma critLeftRho_ext_even (γ : ℝ) (y : ℝ) :
    (fun z ↦ if z < 0 then critLeftRho γ (-z) else critLeftRho γ z) (-y) =
      (fun z ↦ if z < 0 then critLeftRho γ (-z) else critLeftRho γ z) y := by
  dsimp only
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · simp [hlt, not_lt.mpr (neg_pos.mpr hlt).le]
  · simp
  · simp [not_lt.mpr hgt.le, neg_lt_zero.mpr hgt]

private lemma critLeftOmega_ext_even (γ : ℝ) (y : ℝ) :
    (fun z ↦ if z < 0 then critLeftOmega γ (-z) else critLeftOmega γ z) (-y) =
      (fun z ↦ if z < 0 then critLeftOmega γ (-z) else critLeftOmega γ z) y := by
  dsimp only
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · simp [hlt, not_lt.mpr (neg_pos.mpr hlt).le]
  · simp
  · simp [not_lt.mpr hgt.le, neg_lt_zero.mpr hgt]

/-- Vanishing origin derivative limit $\lim_{y \to 0^+} \omega'(y; \bar y_*) = 0$
(`\label{L:REGULARITYATZERO}`). -/
theorem tendsto_deriv_lphLeftOmega_critSonicPoint_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Tendsto (deriv (lphLeftOmega γ (critSonicPoint γ))) (𝓝[>] 0) (𝓝 0) := by
  set y_bar := critSonicPoint γ
  have hy_bar_pos := critSonicPoint_pos hγ1 hγ2
  let ω_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftOmega γ (-y) else critLeftOmega γ y
  have hω_an : AnalyticAt ℝ ω_ext 0 :=
    (analyticOnNhd_even_ext_critLeft hγ1 hγ2).2.1 0 ⟨by linarith, hy_bar_pos⟩
  have hd0 : deriv ω_ext 0 = 0 := deriv_even_ext_zero hω_an (critLeftOmega_ext_even γ)
  have htend0 : Tendsto (deriv ω_ext) (𝓝[>] 0) (𝓝 (deriv ω_ext 0)) :=
    hω_an.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (deriv ω_ext) (𝓝[>] 0) (𝓝 0) := by rwa [hd0] at htend0
  refine htend.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hy_bar_pos) fun y hy ↦ ?_)
  have heq : Set.EqOn ω_ext (lphLeftOmega γ y_bar) (Set.Ioo 0 y_bar) := fun z hz ↦ by
    simp [ω_ext, y_bar, not_lt.mpr hz.1.le, critLeftOmega_of_ne_zero hz.1.ne']
  exact Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ heq hz)

private lemma analyticAt_even_ext_critLeftRho_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    AnalyticAt ℝ (fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y) 0 :=
  (analyticOnNhd_even_ext_critLeft hγ1 hγ2).1 0 ⟨by linarith [critSonicPoint_pos hγ1 hγ2],
    critSonicPoint_pos hγ1 hγ2⟩

/-- Vanishing origin derivative limit $\lim_{y \to 0^+} \rho'(y; \bar y_*) = 0$
(`\label{L:REGULARITYATZERO}`). -/
theorem tendsto_deriv_lphLeftRho_critSonicPoint_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Tendsto (deriv (lphLeftRho γ (critSonicPoint γ))) (𝓝[>] 0) (𝓝 0) := by
  set y_bar := critSonicPoint γ
  have hy_bar_pos := critSonicPoint_pos hγ1 hγ2
  let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y
  have hρ_an : AnalyticAt ℝ ρ_ext 0 := analyticAt_even_ext_critLeftRho_zero hγ1 hγ2
  have hd0 : deriv ρ_ext 0 = 0 := deriv_even_ext_zero hρ_an (critLeftRho_ext_even γ)
  have htend0 : Tendsto (deriv ρ_ext) (𝓝[>] 0) (𝓝 (deriv ρ_ext 0)) :=
    hρ_an.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (deriv ρ_ext) (𝓝[>] 0) (𝓝 0) := by rwa [hd0] at htend0
  refine htend.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hy_bar_pos) fun y hy ↦ ?_)
  have heq : Set.EqOn ρ_ext (lphLeftRho γ y_bar) (Set.Ioo 0 y_bar) := fun z hz ↦ by
    simp [ρ_ext, y_bar, not_lt.mpr hz.1.le, critLeftRho_of_ne_zero hz.1.ne']
  exact Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ heq hz)

/-- Right derivative `HasDerivWithinAt (critLeftRho γ) 0 (Set.Ico 0 (critSonicPoint γ)) 0`
(`\label{L:REGULARITYATZERO}`). -/
theorem hasDerivWithinAt_critLeftRho_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    HasDerivWithinAt (critLeftRho γ) 0 (Set.Ico 0 (critSonicPoint γ)) 0 := by
  let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y
  have hρ_an : AnalyticAt ℝ ρ_ext 0 := analyticAt_even_ext_critLeftRho_zero hγ1 hγ2
  have hd0' : HasDerivAt ρ_ext (deriv ρ_ext 0) 0 := hρ_an.differentiableAt.hasDerivAt
  have hd0 : HasDerivAt ρ_ext 0 0 := by
    rwa [deriv_even_ext_zero hρ_an (critLeftRho_ext_even γ)] at hd0'
  refine hd0.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) ?_
  · simp [ρ_ext, not_lt.mpr hy.1]
  · simp [ρ_ext]

/-- Right derivative `HasDerivWithinAt (critLeftOmega γ) 0 (Set.Ico 0 (critSonicPoint γ)) 0`
(`\label{L:REGULARITYATZERO}`). -/
theorem hasDerivWithinAt_critLeftOmega_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    HasDerivWithinAt (critLeftOmega γ) 0 (Set.Ico 0 (critSonicPoint γ)) 0 := by
  have hy_bar_pos := critSonicPoint_pos hγ1 hγ2
  let ω_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftOmega γ (-y) else critLeftOmega γ y
  have hω_an : AnalyticAt ℝ ω_ext 0 :=
    (analyticOnNhd_even_ext_critLeft hγ1 hγ2).2.1 0 ⟨by linarith, hy_bar_pos⟩
  have hd0' : HasDerivAt ω_ext (deriv ω_ext 0) 0 := hω_an.differentiableAt.hasDerivAt
  have hd0 : HasDerivAt ω_ext 0 0 := by
    rwa [deriv_even_ext_zero hω_an (critLeftOmega_ext_even γ)] at hd0'
  refine hd0.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) ?_
  · simp [ω_ext, not_lt.mpr hy.1]
  · simp [ω_ext]

/-- Origin derivative value $\rho'(0; \bar y_*) = 0$ (`\label{L:REGULARITYATZERO}`). -/
@[simp, grind =]
theorem derivWithin_critLeftRho_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    derivWithin (critLeftRho γ) (Set.Ico 0 (critSonicPoint γ)) 0 = 0 :=
  (hasDerivWithinAt_critLeftRho_zero hγ1 hγ2).derivWithin
    (uniqueDiffOn_Ico 0 (critSonicPoint γ) 0 ⟨le_rfl, critSonicPoint_pos hγ1 hγ2⟩)

/-- Origin derivative value $\omega'(0; \bar y_*) = 0$ (`\label{L:REGULARITYATZERO}`). -/
@[simp, grind =]
theorem derivWithin_critLeftOmega_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    derivWithin (critLeftOmega γ) (Set.Ico 0 (critSonicPoint γ)) 0 = 0 :=
  (hasDerivWithinAt_critLeftOmega_zero hγ1 hγ2).derivWithin
    (uniqueDiffOn_Ico 0 (critSonicPoint γ) 0 ⟨le_rfl, critSonicPoint_pos hγ1 hγ2⟩)

private lemma deriv_deriv_critLeftRho_ext_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y
    deriv (deriv ρ_ext) 0 =
      critOriginRho γ * epH γ (critOriginRho γ) ((4 - 3 * γ) / 3) /
        (γ * critOriginRho γ ^ (γ - 1)) := by
  intro ρ_ext
  set y_bar := critSonicPoint γ
  set ρ := lphLeftRho γ y_bar
  set ω := lphLeftOmega γ y_bar
  have hy_bar_pos := critSonicPoint_pos hγ1 hγ2
  have hρ₀_pos : 0 < critOriginRho γ :=
    friedmanRho_pos.trans (friedmanRho_lt_critOriginRho hγ1 hγ2)
  have hρ_an : AnalyticAt ℝ ρ_ext 0 := analyticAt_even_ext_critLeftRho_zero hγ1 hγ2
  have hd0 : deriv ρ_ext 0 = 0 := deriv_even_ext_zero hρ_an (critLeftRho_ext_even γ)
  have hd2_has : HasDerivAt (deriv ρ_ext) (deriv (deriv ρ_ext) 0) 0 :=
    hρ_an.deriv.differentiableAt.hasDerivAt
  have hslope_tend : Tendsto (fun y ↦ deriv ρ_ext y / y) (𝓝[>] 0)
      (𝓝 (deriv (deriv ρ_ext) 0)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hd2_has).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hy ↦ ne_of_gt (Set.mem_Ioi.mp hy))
    refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y _ ↦ ?_)
    simp [slope_def_field, hd0]
  have hsol := (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).1
  have hq_tend : Tendsto (fun y ↦ ρ y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) (𝓝[>] 0)
      (𝓝 (critOriginRho γ * epH γ (critOriginRho γ) ((4 - 3 * γ) / 3) /
        (γ * critOriginRho γ ^ (γ - 1)))) := by
    have hρ_tend := tendsto_lphLeftRho_critSonicPoint_zero hγ1 hγ2
    have hω_tend := tendsto_lphLeftOmega_critSonicPoint_zero hγ1 hγ2
    have hH_cont : Continuous (fun p : ℝ × ℝ ↦ epH γ p.1 p.2) := by
      simp only [epH_def]; fun_prop
    have hH_tend := (hH_cont.tendsto _).comp (hρ_tend.prodMk_nhds hω_tend)
    have hG_tend : Tendsto (fun y ↦ epG γ y (ρ y) (ω y)) (𝓝[>] 0)
        (𝓝 (γ * critOriginRho γ ^ (γ - 1))) := by
      have hrpow := (Real.continuousAt_rpow_const (critOriginRho γ) (γ - 1)
        (Or.inl hρ₀_pos.ne')).tendsto.comp hρ_tend
      simpa [epG_def] using
        (tendsto_const_nhds.mul hrpow).sub (tendsto_sq_nhdsGT_zero.mul (hω_tend.pow 2))
    have hden_ne : γ * critOriginRho γ ^ (γ - 1) ≠ 0 :=
      (mul_pos (by linarith) (Real.rpow_pos_of_pos hρ₀_pos _)).ne'
    exact (hρ_tend.mul hH_tend).div hG_tend hden_ne
  have hslope_eq : (fun y ↦ deriv ρ_ext y / y) =ᶠ[𝓝[>] 0]
      (fun y ↦ ρ y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) := by
    filter_upwards [Ioo_mem_nhdsGT hy_bar_pos] with y hy
    have heq : Set.EqOn ρ_ext ρ (Set.Ioo 0 y_bar) := fun z hz ↦ by
      simp [ρ_ext, ρ, y_bar, not_lt.mpr hz.1.le, critLeftRho_of_ne_zero hz.1.ne']
    have hd_eq : deriv ρ_ext y = deriv ρ y :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ heq hz)
    have hd_val : deriv ρ y = epRhoRHS γ y (ρ y) (ω y) :=
      (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hy.1 hy.2)).1.deriv
    rw [hd_eq, hd_val, epRhoRHS_def]
    field_simp [hy.1.ne']
  exact tendsto_nhds_unique hslope_tend (hq_tend.congr' hslope_eq.symm)

/-- Origin second derivative limit
$\lim_{y \to 0^+} \rho''(y; \bar y_*) = \frac{\rho_0(\gamma) h(\rho_0(\gamma), \frac{4 -
3\gamma}{3})}{\gamma \rho_0(\gamma)^{\gamma - 1}}$
(`\label{L:REGULARITYATZERO}`). -/
theorem tendsto_deriv_deriv_lphLeftRho_critSonicPoint_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Tendsto (deriv (deriv (lphLeftRho γ (critSonicPoint γ)))) (𝓝[>] 0)
      (𝓝 (critOriginRho γ * epH γ (critOriginRho γ) ((4 - 3 * γ) / 3) /
        (γ * critOriginRho γ ^ (γ - 1)))) := by
  set y_bar := critSonicPoint γ
  have hy_bar_pos := critSonicPoint_pos hγ1 hγ2
  let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y
  have hρ_an : AnalyticAt ℝ ρ_ext 0 := analyticAt_even_ext_critLeftRho_zero hγ1 hγ2
  have hd2_0 : deriv (deriv ρ_ext) 0 =
      critOriginRho γ * epH γ (critOriginRho γ) ((4 - 3 * γ) / 3) /
        (γ * critOriginRho γ ^ (γ - 1)) :=
    deriv_deriv_critLeftRho_ext_zero hγ1 hγ2
  have htend0 : Tendsto (deriv (deriv ρ_ext)) (𝓝[>] 0) (𝓝 (deriv (deriv ρ_ext) 0)) :=
    hρ_an.deriv.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (deriv (deriv ρ_ext)) (𝓝[>] 0)
      (𝓝 (critOriginRho γ * epH γ (critOriginRho γ) ((4 - 3 * γ) / 3) /
        (γ * critOriginRho γ ^ (γ - 1)))) := by
    rwa [hd2_0] at htend0
  refine htend.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hy_bar_pos) fun y hy ↦ ?_)
  have hnhds := Ioo_mem_nhds hy.1 hy.2
  have heq : Set.EqOn ρ_ext (lphLeftRho γ y_bar) (Set.Ioo 0 y_bar) := fun z hz ↦ by
    simp [ρ_ext, y_bar, not_lt.mpr hz.1.le, critLeftRho_of_ne_zero hz.1.ne']
  have heq1 : Set.EqOn (deriv ρ_ext) (deriv (lphLeftRho γ y_bar)) (Set.Ioo 0 y_bar) :=
    fun z hz ↦ Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2) fun w hw ↦ heq hw)
  exact Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem hnhds fun z hz ↦ heq1 hz)

/-- Second right derivative of `critLeftRho γ` at $y = 0$ on $[0, \bar y_*)$
(`\label{L:REGULARITYATZERO}`). -/
theorem hasDerivWithinAt_derivWithin_critLeftRho_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    HasDerivWithinAt (derivWithin (critLeftRho γ) (Set.Ico 0 (critSonicPoint γ)))
      (critOriginRho γ * epH γ (critOriginRho γ) ((4 - 3 * γ) / 3) /
        (γ * critOriginRho γ ^ (γ - 1)))
      (Set.Ico 0 (critSonicPoint γ)) 0 := by
  set y_bar := critSonicPoint γ
  have hy_bar_pos := critSonicPoint_pos hγ1 hγ2
  let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y
  have hρ_an : AnalyticAt ℝ ρ_ext 0 := analyticAt_even_ext_critLeftRho_zero hγ1 hγ2
  have hd2_has' : HasDerivAt (deriv ρ_ext) (deriv (deriv ρ_ext) 0) 0 :=
    hρ_an.deriv.differentiableAt.hasDerivAt
  have hd2_has : HasDerivAt (deriv ρ_ext)
      (critOriginRho γ * epH γ (critOriginRho γ) ((4 - 3 * γ) / 3) /
        (γ * critOriginRho γ ^ (γ - 1))) 0 := by
    rwa [deriv_deriv_critLeftRho_ext_zero hγ1 hγ2] at hd2_has'
  have hd0_eq : derivWithin (critLeftRho γ) (Set.Ico 0 y_bar) 0 = deriv ρ_ext 0 := by
    rw [derivWithin_critLeftRho_zero hγ1 hγ2,
      deriv_even_ext_zero hρ_an (critLeftRho_ext_even γ)]
  refine hd2_has.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) hd0_eq
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · exact hd0_eq
  · have hnhds := Ico_mem_nhds hy_pos hy.2
    rw [derivWithin_of_mem_nhds hnhds]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem hnhds fun z hz ↦ by simp [ρ_ext, not_lt.mpr hz.1])

end RegularityAtZero

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-vacuity witness at $\gamma = 7 / 6$: verifies $\frac{1}{6\pi} < \rho_0(7/6)$,
the origin limits of $\omega$ and $\rho$, cleared Euler-Poisson solvability on $[0, \bar y_*)$,
and even real-analyticity at $y = 0$. -/
theorem witness_originAsymptotics :
    let γ : ℝ := 7 / 6
    let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y
    let ω_ext : ℝ → ℝ := fun y ↦ if y < 0 then critLeftOmega γ (-y) else critLeftOmega γ y
    friedmanRho < critOriginRho γ ∧
      Tendsto (lphLeftOmega γ (critSonicPoint γ)) (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)) ∧
      Tendsto (lphLeftRho γ (critSonicPoint γ)) (𝓝[>] 0) (𝓝 (critOriginRho γ)) ∧
      IsClearedEulerPoissonSolOn γ (Set.Ico 0 (critSonicPoint γ))
        (critLeftRho γ) (critLeftOmega γ) ∧
      AnalyticAt ℝ ρ_ext 0 ∧
      AnalyticAt ℝ ω_ext 0 := by
  intro γ ρ_ext ω_ext
  have hγ1 : 1 < γ := by norm_num [γ]
  have hγ2 : γ < 4 / 3 := by norm_num [γ]
  have hpos := critSonicPoint_pos hγ1 hγ2
  have han := analyticOnNhd_even_ext_critLeft hγ1 hγ2
  exact ⟨friedmanRho_lt_critOriginRho hγ1 hγ2,
    tendsto_lphLeftOmega_critSonicPoint_zero hγ1 hγ2,
    tendsto_lphLeftRho_critSonicPoint_zero hγ1 hγ2,
    han.2.2.2.2.2.2,
    han.1 0 ⟨by linarith, hpos⟩,
    han.2.1 0 ⟨by linarith, hpos⟩⟩

end Witnesses

end Papers.arxiv_2107_12056
end
