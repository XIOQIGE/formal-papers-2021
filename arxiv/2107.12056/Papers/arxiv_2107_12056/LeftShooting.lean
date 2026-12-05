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

public import Papers.arxiv_2107_12056.LeftInvariants
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Sequences

/-!
# Left Subsonic Shooting, Velocity Monotonicity on $Y$, and Global Left Extension at $\bar y_*$

Completes Section 4.3 (`Properties of the fundamental set Y`, lines 2036–2283) of
`Arxiv_v1.tex` (`arXiv:2107.12056v1`) under standard Lean axioms:
- `monotoneSetS`, `exists_Ioo_subset_monotoneSetS`, `monotoneSetS_nonempty`: monotonicity subset
  $\mathcal{S} \subseteq Y$ and nonemptiness near $y_F(\gamma)$.
- `lphLeft_omega3_neg`, `isothermal_no_deg_critical_omega`: degenerate critical-point third
  derivative $\omega^{(3)}(y_0) < 0$ (`\label{lemma:omega3}`) and isothermal remark ($\gamma = 1$).
- `isOpen_monotoneSetS`, `prop_monotoneSetS_eq_fundamentalSetY`, `cor_epG_lphLeft_lower_bound`:
  $\mathcal{S} = Y$ (`\label{prop:S=Y}`) and uniform subsonic bound $G \ge \eta > 0$
  (`\label{cor:Glowerbound}`).
- `prop_critSonicPoint_global_left`, `sonicTime_critSonicPoint`, `critTime_critSonicPoint`,
  `witness_leftShooting`: global left existence $s(\bar y_*) = y_c(\bar y_*) = 0$ at $\bar y_*$
  (`\label{P:LEFTGLOBAL}`) and concrete witness at $\gamma = 7/6$.

Source discrepancies: None.
-/

public section
noncomputable section
open Real Set Filter Topology
namespace Papers.arxiv_2107_12056

/-! ### 1. Monotonicity Set $\mathcal{S}$ and Degenerate Critical-Point Lemmas -/

/-- Monotonicity subset $\mathcal{S}(\gamma) \subseteq Y(\gamma)$ where $\omega'(y; \tilde y_*) > 0$
for all $\tilde y_* \in [y_*, y_F(\gamma))$ and $y \in [y_c(\tilde y_*), \tilde y_*]$. -/
def monotoneSetS (γ : ℝ) : Set ℝ :=
  {y_star ∈ fundamentalSetY γ |
    ∀ y_tilde ∈ Set.Ico y_star (friedmanSonicPoint γ),
      ∀ y ∈ Set.Icc (critTime γ y_tilde) y_tilde, 0 < deriv (lphLeftOmega γ y_tilde) y}
theorem monotoneSetS_def (γ : ℝ) : monotoneSetS γ =
    {y_star ∈ fundamentalSetY γ |
      ∀ y_tilde ∈ Set.Ico y_star (friedmanSonicPoint γ),
        ∀ y ∈ Set.Icc (critTime γ y_tilde) y_tilde, 0 < deriv (lphLeftOmega γ y_tilde) y} := by rfl
@[simp, grind =] theorem mem_monotoneSetS_iff {γ y_star : ℝ} : y_star ∈ monotoneSetS γ ↔
    y_star ∈ fundamentalSetY γ ∧
      ∀ y_tilde ∈ Set.Ico y_star (friedmanSonicPoint γ),
        ∀ y ∈ Set.Icc (critTime γ y_tilde) y_tilde, 0 < deriv (lphLeftOmega γ y_tilde) y := by rfl
/-- Inclusion $\mathcal{S}(\gamma) \subseteq Y(\gamma)$. -/
theorem monotoneSetS_subset_fundamentalSetY (γ : ℝ) :
    monotoneSetS γ ⊆ fundamentalSetY γ := fun _ hy ↦ (mem_monotoneSetS_iff.mp hy).1
/-- Upward-closedness of $\mathcal{S}(\gamma)$ inside $Y(\gamma)$. -/
theorem monotoneSetS_upward {γ y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ monotoneSetS γ) (hle : y₁ ≤ y₂) (hy₂ : y₂ ∈ fundamentalSetY γ) :
    y₂ ∈ monotoneSetS γ :=
  mem_monotoneSetS_iff.mpr ⟨hy₂, fun y_tilde hyt ↦
    (mem_monotoneSetS_iff.mp hy₁).2 y_tilde ⟨hle.trans hyt.1, hyt.2⟩⟩
/-- For $y_* \in \mathcal{S}(\gamma)$, $\omega'(y; y_*) > 0$ holds throughout $[y_c(y_*), y_*]$. -/
theorem deriv_lphLeftOmega_pos_of_mem_monotoneSetS {γ y_star y : ℝ}
    (hS : y_star ∈ monotoneSetS γ) (hy : y ∈ Set.Icc (critTime γ y_star) y_star) :
    0 < deriv (lphLeftOmega γ y_star) y :=
  let ⟨hY, hmono⟩ := mem_monotoneSetS_iff.mp hS
  hmono y_star ⟨le_rfl, (mem_fundamentalSetY_iff.mp hY).1.2⟩ y hy
/-- Near $y_F(\gamma)$, $(y_F(\gamma) - \delta, y_F(\gamma)) \subseteq \mathcal{S}(\gamma)$. -/
theorem exists_Ioo_subset_monotoneSetS {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ δ > 0, Set.Ioo (friedmanSonicPoint γ - δ) (friedmanSonicPoint γ) ⊆ monotoneSetS γ := by
  obtain ⟨δ, hδ, hsubY, hder⟩ := exists_Ioo_subset_fundamentalSetY_and_deriv_omega_pos hγ1 hγ2
  exact ⟨δ, hδ, fun y_star hys ↦ mem_monotoneSetS_iff.mpr ⟨hsubY hys, fun y_tilde hyt ↦
    hder y_tilde ⟨hys.1.trans_le hyt.1, hyt.2⟩⟩⟩
/-- The monotonicity set $\mathcal{S}(\gamma)$ is nonempty for $\gamma \in (1, 4/3)$. -/
theorem monotoneSetS_nonempty {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    (monotoneSetS γ).Nonempty :=
  let ⟨δ, hδ, hsub⟩ := exists_Ioo_subset_monotoneSetS hγ1 hγ2
  ⟨friedmanSonicPoint γ - δ / 2, hsub ⟨by linarith, by linarith⟩⟩

/-- At any degenerate critical point $y_0 \in (s(y_*), y_*)$ of `lphLeftOmega γ y_star` with
$\omega(y_0; y_*) \in (\frac{4 - 3\gamma}{3}, 2 - \gamma)$ and
$\omega'(y_0; y_*) = \omega''(y_0; y_*) = 0$, $\omega^{(3)}(y_0; y_*) < 0$
(`\label{lemma:omega3}`). -/
theorem lphLeft_omega3_neg {γ y_star y₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy₀ : y₀ ∈ Set.Ioo (sonicTime γ y_star) y_star)
    (hω : lphLeftOmega γ y_star y₀ ∈ Set.Ioo ((4 - 3 * γ) / 3) (2 - γ))
    (hdω0 : deriv (lphLeftOmega γ y_star) y₀ = 0)
    (hd2ω0 : deriv (deriv (lphLeftOmega γ y_star)) y₀ = 0) :
    deriv (deriv (deriv (lphLeftOmega γ y_star))) y₀ < 0 ∧
      iteratedDeriv 3 (lphLeftOmega γ y_star) y₀ < 0 :=
  deriv3_omega_neg_of_critical hγ1 hγ2 isOpen_Ioo
    (fun _ hz ↦ (sonicTime_nonneg hγ1 hγ2 hy_star).trans_lt hz.1)
    (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star) hy₀ hω hdω0 hd2ω0

/-- Isothermal counterpart ($\gamma = 1$): no point $y_0 \in U \subseteq (0, \infty)$ with
$\omega(y_0) \in (\frac{1}{3}, 1)$ satisfies $\omega'(y_0) = \omega''(y_0) = 0$. -/
theorem isothermal_no_deg_critical_omega {y₀ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hU : IsOpen U) (hU_pos : U ⊆ Set.Ioi 0) (hsol : IsEulerPoissonSolOn 1 U ρ ω)
    (hy₀ : y₀ ∈ U) (hω : ω y₀ ∈ Set.Ioo (1 / 3) 1) :
    ¬ (deriv ω y₀ = 0 ∧ deriv (deriv ω) y₀ = 0) := by
  rintro ⟨hd1, hd2⟩; have hy₀_pos : 0 < y₀ := hU_pos hy₀
  have hω_pos : 0 < ω y₀ := (by norm_num : (0 : ℝ) < 1 / 3).trans hω.1
  have hG_ne : epG 1 y₀ (ρ y₀) (ω y₀) ≠ 0 := ((isEulerPoissonSolOn_def.mp hsol).2.2 y₀ hy₀).2.2.1
  have hd2_eq := deriv_deriv_omega_at_critical hU hsol hy₀ hω_pos.ne' hd1; rw [hd2] at hd2_eq
  have hnum0 := (div_eq_zero_iff.mp hd2_eq.symm).resolve_right
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy₀_pos.ne') hω_pos.ne') hG_ne)
  rw [show -(4 - 3 * (1 : ℝ)) * epG 1 y₀ (ρ y₀) (ω y₀) +
      y₀ ^ 2 * ω y₀ * ((1 : ℝ) - 1) * (3 * ω y₀ + 1) = -epG 1 y₀ (ρ y₀) (ω y₀) by ring] at hnum0
  exact (mul_ne_zero (mul_ne_zero (by linarith [hω.1]) (by linarith [hω.2]))
    (neg_ne_zero.mpr hG_ne)) hnum0

/-! ### 2. Semicontinuity of $y_c(y_*)$ and Openness / Relative Closedness of $\mathcal{S}$ -/

private lemma eventually_lt_nhdsLT_of_deriv_pos {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hpos : 0 < d) : ∀ᶠ y in 𝓝[<] x, f y < f x := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono x fun _ hy ↦ ne_of_lt hy)).eventually (lt_mem_nhds hpos),
    self_mem_nhdsWithin] with y hq hy
  have hy_lt : y < x := hy; rw [slope_def_field] at hq; exact not_le.mp fun hge ↦
    not_le_of_gt hq (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_nonpos.mpr hy_lt.le))
private lemma eventually_lt_nhdsGT_of_deriv_neg {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hneg : d < 0) : ∀ᶠ y in 𝓝[>] x, f y < f x := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono x fun _ hy ↦ ne_of_gt hy)).eventually (gt_mem_nhds hneg),
    self_mem_nhdsWithin] with y hq hy
  have hy_gt : x < y := hy; rw [slope_def_field] at hq; exact not_le.mp fun hge ↦
    not_le_of_gt hq (div_nonneg (sub_nonneg.mpr hge) (sub_pos.mpr hy_gt).le)
private lemma sonicOmega0_gt_friedman_of_mem_Ico {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    (4 - 3 * γ) / 3 < sonicOmega0 γ y_star := by
  rw [← friedmanOmega_def, ← sonicOmega0_friedman hγ1 hγ2]
  exact sonicOmega0_strictAntiOn hγ1 hγ2 ⟨hy.1, hy.2.le⟩
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩ hy.2
private lemma sonicOmega0_mem_Ioo_of_mem_Ioo {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioo (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicOmega0 γ y_star ∈ Set.Ioo ((4 - 3 * γ) / 3) (2 - γ) :=
  ⟨sonicOmega0_gt_friedman_of_mem_Ico hγ1 hγ2 ⟨hy.1.le, hy.2⟩, by
    rw [← farFieldOmega_def, ← sonicOmega0_farField hγ1 hγ2]
    exact sonicOmega0_strictAntiOn hγ1 hγ2
      ⟨le_rfl, (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1⟩

private lemma exists_local_collar_lt {γ y_star c : ℝ} {F : ℝ → ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        |p.2 - p.1| ≤ (3 / 2) * lphNu γ})
    (hc : c < F y_star y_star) :
    ∃ θ₀ > 0, θ₀ ≤ lphNu γ / 2 ∧
      ∀ y_tilde ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
        |y_tilde - y_star| < θ₀ → ∀ z ∈ Set.Ioc (y_star - θ₀) y_tilde,
          z ∈ Set.Ioo (y_tilde - 2 * lphNu γ) (y_tilde + 2 * lphNu γ) ∧ c < F y_tilde z := by
  have hν := lphNu_pos hγ1 hγ2
  obtain ⟨r₁, hr₁, hb_loc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hcont (y_star, y_star) ⟨hy_Icc, by simp only [sub_self, abs_zero]; positivity⟩).eventually
      (lt_mem_nhds hc)))
  let θ₀ := min (r₁ / 4) (lphNu γ / 2)
  have hθ_r : θ₀ ≤ r₁ / 4 := min_le_left _ _; have hθ_nu : θ₀ ≤ lphNu γ / 2 := min_le_right _ _
  refine ⟨θ₀, lt_min (by positivity) (by positivity), hθ_nu, fun y_tilde hyt hd z hz ↦ ?_⟩
  refine ⟨⟨by linarith [(abs_lt.mp hd).2, hz.1], by linarith [hz.2]⟩,
    @hb_loc (y_tilde, z) ?_ ⟨hyt, abs_le.mpr
      ⟨by linarith [(abs_lt.mp hd).2, hz.1], by linarith [hz.2]⟩⟩⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨hd.trans_le (by linarith),
    abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2, (abs_lt.mp hd).2]⟩⟩

private lemma critTime_le_of_near {γ y_star y₁ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy₁ : y₁ ∈ Set.Ioo (critTime γ y_star) y_star) :
    ∃ δ > 0, ∀ y_tilde ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      |y_tilde - y_star| < δ →
      sonicTime γ y_tilde < y₁ ∧ y₁ < y_tilde ∧ critTime γ y_tilde ≤ y₁ := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1, hy_star.2.le⟩
  have hν := lphNu_pos hγ1 hγ2
  have hω_ys : (4 - 3 * γ) / 3 < lphLocalOmega γ y_star y_star := by
    rw [← (eqOn_lphLeft_lphLocal γ y_star).2 ⟨by linarith, by linarith⟩, lphLeftOmega_self hγ1 hγ2]
    exact sonicOmega0_gt_friedman_of_mem_Ico hγ1 hγ2 hy_star
  obtain ⟨θ₀, hθ₀_pos, _, hcol⟩ := exists_local_collar_lt hγ1 hγ2 hy_Icc
    (continuousOn_lphLocalOmega_uncurried hγ1 hγ2) hω_ys
  let θ := min θ₀ ((y_star - y₁) / 2); have hθ_pos : 0 < θ := lt_min hθ₀_pos (by linarith [hy₁.2])
  have hy₁_le : y₁ ≤ y_star - θ := by linarith [min_le_right θ₀ ((y_star - y₁) / 2)]
  have hs_lt_y₁ := (sonicTime_le_critTime hγ1 hγ2 hy_star).trans_lt hy₁.1
  obtain ⟨y_m, hy_m, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y₁, le_rfl, hy₁_le⟩
    ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc).mono
      fun _ hz ↦ ⟨hs_lt_y₁.trans_le hz.1, hz.2.trans (by linarith)⟩)
  have hω_m := lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hy_star
    ⟨hy₁.1.trans_le hy_m.1, hy_m.2.trans_lt (by linarith)⟩
  let ε := (lphLeftOmega γ y_star y_m - (4 - 3 * γ) / 3) / 2
  obtain ⟨δ₂, hδ₂, hconv⟩ := exists_lphLeft_uniform_C1_convergence hγ1 hγ2 hy_Icc
    hs_lt_y₁ hy₁_le (by linarith) (show 0 < ε by dsimp [ε]; linarith)
  refine ⟨min θ δ₂, lt_min hθ_pos hδ₂, fun y_tilde hy_tilde hdiff ↦ ?_⟩
  have hyt_Icc : y_tilde ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_tilde.1, hy_tilde.2.le⟩
  obtain ⟨hs_yt, hyt_gt, hc_J⟩ := hconv y_tilde hyt_Icc (hdiff.trans_le (min_le_right _ _))
  refine ⟨hs_yt, hy₁_le.trans_lt hyt_gt, csInf_le (bddBelow_critTimeSet γ y_tilde)
    (mem_critTimeSet_iff.mpr ⟨⟨hs_yt, hy₁_le.trans_lt hyt_gt⟩, fun z hz ↦ ?_⟩)⟩
  by_cases hz_le : z ≤ y_star - θ
  · have hclose := (hc_J z ⟨hz.1.le, hz_le⟩).2.1
    have hm_le : lphLeftOmega γ y_star y_m ≤ lphLeftOmega γ y_star z := hmin ⟨hz.1.le, hz_le⟩
    dsimp [ε] at hclose; linarith [(abs_lt.mp hclose).1]
  · obtain ⟨hloc, hgt⟩ := hcol y_tilde hyt_Icc
      (hdiff.trans_le ((min_le_left _ _).trans (min_le_left _ _))) z
      ⟨by linarith [not_le.mp hz_le, min_le_left θ₀ ((y_star - y₁) / 2)], hz.2.le⟩
    rwa [(eqOn_lphLeft_lphLocal γ y_tilde).2 hloc]

private lemma critTime_gt_sub_of_near {γ y_star τ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hY : y_star ∈ sonicSetY γ) (hτ : 0 < τ) :
    ∃ δ > 0, ∀ y_tilde ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      |y_tilde - y_star| < δ → critTime γ y_star - τ < critTime γ y_tilde := by
  obtain ⟨hy_Ico, hs_lt_yc⟩ := (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hY
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ico.1, hy_Ico.2.le⟩
  let y_c := critTime γ y_star; have hyc_lt := critTime_lt_self hγ1 hγ2 hy_Ico
  have hd_yc := (((analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_Icc) y_c
    ⟨hs_lt_yc, hyc_lt.trans (by linarith [lphNu_pos hγ1 hγ2])⟩).differentiableAt).hasDerivAt
  have : (𝓝[<] y_c).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨a, hω_a, ha⟩ := ((eventually_lt_nhdsLT_of_deriv_pos hd_yc
    (deriv_lphLeftOmega_critTime_pos hγ1 hγ2 hY)).and
      (Ioo_mem_nhdsLT (max_lt hs_lt_yc (by linarith : y_c - τ < y_c)))).exists
  rw [lphLeftOmega_critTime_eq hγ1 hγ2 hy_Ico hs_lt_yc] at hω_a
  obtain ⟨δ, hδ, hconv⟩ := exists_lphLeft_uniform_C1_convergence hγ1 hγ2 hy_Icc
    ((le_max_left _ _).trans_lt ha.1) le_rfl (ha.2.trans hyc_lt) (sub_pos.mpr hω_a)
  refine ⟨δ, hδ, fun y_tilde hy_tilde hdiff ↦ ?_⟩
  obtain ⟨_, ha_lt_yt, hc_a⟩ := hconv y_tilde ⟨hy_tilde.1, hy_tilde.2.le⟩ hdiff
  have hω_yt_a : lphLeftOmega γ y_tilde a < (4 - 3 * γ) / 3 := by
    linarith [(abs_lt.mp (hc_a a ⟨le_rfl, le_rfl⟩).2.1).2]
  refine ((le_max_right _ _).trans_lt ha.1).trans_le
    (le_csInf (critTimeSet_nonempty hγ1 hγ2 hy_tilde) fun b hb ↦ ?_)
  rw [mem_critTimeSet_iff] at hb; exact not_lt.mp fun hlt ↦ by linarith [hb.2 a ⟨hlt, ha_lt_yt⟩]

private lemma deriv_lphLeftOmega_nonneg_of_mem_closure_monotoneSetS {γ y_star y : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_Ico : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hcl : y_star ∈ closure (monotoneSetS γ)) (hy : y ∈ Set.Ioo (critTime γ y_star) y_star) :
    0 ≤ deriv (lphLeftOmega γ y_star) y := by
  by_contra hneg; push Not at hneg
  let y₁ := (critTime γ y_star + y) / 2
  obtain ⟨δ₁, hδ₁, husc⟩ := critTime_le_of_near hγ1 hγ2 hy_Ico (y₁ := y₁)
    ⟨by dsimp [y₁]; linarith [hy.1], by dsimp [y₁]; linarith [hy.1, hy.2]⟩
  obtain ⟨δ₂, hδ₂, hconv⟩ := exists_lphLeft_uniform_C1_convergence hγ1 hγ2 ⟨hy_Ico.1, hy_Ico.2.le⟩
    ((sonicTime_le_critTime hγ1 hγ2 hy_Ico).trans_lt hy.1) le_rfl hy.2 (neg_pos.mpr hneg)
  obtain ⟨z, hz_S, hz_ball⟩ := Metric.mem_closure_iff.mp hcl
    (min (min δ₁ δ₂) (y_star - y)) (lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hy.2))
  rw [Real.dist_eq, abs_sub_comm] at hz_ball
  have hz_Ico := (mem_fundamentalSetY_iff.mp (monotoneSetS_subset_fundamentalSetY γ hz_S)).1
  have hyc_le := (husc z hz_Ico
    (hz_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2.2
  have hclose := ((hconv z ⟨hz_Ico.1, hz_Ico.2.le⟩
    (hz_ball.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).2.2 y ⟨le_rfl, le_rfl⟩).2.2.2
  have hz_gt_y : y < z := by linarith [(abs_lt.mp (hz_ball.trans_le (min_le_right _ _))).1]
  have hd_pos := deriv_lphLeftOmega_pos_of_mem_monotoneSetS hz_S
    ⟨hyc_le.trans (by dsimp [y₁]; linarith [hy.1]), hz_gt_y.le⟩
  linarith [(abs_lt.mp hclose).2]

/-- The monotonicity subset $\mathcal{S}(\gamma)$ is open in $\mathbb{R}$. -/
theorem isOpen_monotoneSetS {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsOpen (monotoneSetS γ) := by
  rw [Metric.isOpen_iff]; intro y₀_star hS
  have hy₀_Y := (mem_monotoneSetS_iff.mp hS).1
  have hy₀_sY := fundamentalSetY_subset_sonicSetY γ hy₀_Y
  have hy₀_Ioo := sonicSetY_subset_Ioo hγ1 hγ2 hy₀_sY
  have hy₀_Icc : y₀_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy₀_Ioo.1.le, hy₀_Ioo.2.le⟩
  obtain ⟨hy₀_Ico, hs_lt_yc⟩ := (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hy₀_sY
  have hν := lphNu_pos hγ1 hγ2; let y_c := critTime γ y₀_star
  have hyc_lt := critTime_lt_self hγ1 hγ2 hy₀_Ico
  have hd_ys : 0 < deriv (lphLocalOmega γ y₀_star) y₀_star := by
    rw [← (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
      (eqOn_lphLeft_lphLocal γ y₀_star).2).deriv_eq]
    exact deriv_lphLeftOmega_pos_of_mem_monotoneSetS hS ⟨hyc_lt.le, le_rfl⟩
  obtain ⟨θ₀, hθ₀_pos, _, hcol⟩ := exists_local_collar_lt
    (F := fun z y ↦ deriv (lphLocalOmega γ z) y) hγ1 hγ2 hy₀_Icc
    (continuousOn_deriv_lphLocalOmega_uncurried hγ1 hγ2) hd_ys
  let θ := min θ₀ ((y₀_star - y_c) / 2); have hθ_pos : 0 < θ := lt_min hθ₀_pos (by linarith)
  have hyc_lt_sub : y_c < y₀_star - θ := by linarith [min_le_right θ₀ ((y₀_star - y_c) / 2)]
  have hcont_dω : ContinuousOn (deriv (lphLeftOmega γ y₀_star))
      (Set.Ioo (sonicTime γ y₀_star) (y₀_star + 2 * lphNu γ)) :=
    fun z hz ↦ (analyticOnNhd_lphLeftOmega hγ1 hγ2 hy₀_Icc z hz).deriv.continuousAt
      |>.continuousWithinAt
  have hd_yc_pos := deriv_lphLeftOmega_pos_of_mem_monotoneSetS hS ⟨le_rfl, hyc_lt.le⟩
  obtain ⟨r_yc, hr_yc, hb_yc⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_dω.continuousAt (Ioo_mem_nhds hs_lt_yc (hyc_lt.trans (by linarith)))).eventually
      (lt_mem_nhds (half_lt_self hd_yc_pos)))
  let τ := min (r_yc / 2) ((y_c - sonicTime γ y₀_star) / 2)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by linarith)
  have hs_lt_sub : sonicTime γ y₀_star < y_c - τ := by
    linarith [min_le_right (r_yc / 2) ((y_c - sonicTime γ y₀_star) / 2)]
  have hpos_ext : ∀ y ∈ Set.Icc (y_c - τ) y₀_star,
      0 < deriv (lphLeftOmega γ y₀_star) y := fun y hy ↦ by
    by_cases hlt : y < y_c
    · refine (half_pos hd_yc_pos).trans (@hb_yc y ?_)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
      linarith [hy.1, min_le_left (r_yc / 2) ((y_c - sonicTime γ y₀_star) / 2)]
    · exact deriv_lphLeftOmega_pos_of_mem_monotoneSetS hS ⟨not_lt.mp hlt, hy.2⟩
  obtain ⟨y_m, hy_m, hmin_dω⟩ := isCompact_Icc.exists_isMinOn
    (s := Set.Icc (y_c - τ) (y₀_star - θ)) ⟨y_c, by linarith, hyc_lt_sub.le⟩
    (hcont_dω.mono fun _ hy ↦ ⟨hs_lt_sub.trans_le hy.1, hy.2.trans_lt (by linarith)⟩)
  let c₁ := deriv (lphLeftOmega γ y₀_star) y_m
  have hc₁_pos : 0 < c₁ := hpos_ext y_m ⟨hy_m.1, hy_m.2.trans (by linarith)⟩
  obtain ⟨d, hd, hconv⟩ := exists_lphLeft_uniform_C1_convergence hγ1 hγ2 hy₀_Icc
    hs_lt_sub (by linarith) (by linarith : y₀_star - θ < y₀_star) (half_pos hc₁_pos)
  obtain ⟨δ_lsc, hδ_lsc, hlsc⟩ := critTime_gt_sub_of_near hγ1 hγ2 hy₀_sY hτ_pos
  obtain ⟨δ_Y, hδ_Y, hball_Y⟩ := Metric.isOpen_iff.mp (isOpen_fundamentalSetY hγ1 hγ2) y₀_star hy₀_Y
  let δ := min (min δ_Y δ_lsc) (min θ d)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ_Y hδ_lsc) (lt_min hθ_pos hd)
  have hpt_pos : ∀ z, dist z y₀_star < δ →
      ∀ y ∈ Set.Icc (critTime γ z) z, 0 < deriv (lphLeftOmega γ z) y := by
    intro z hdz y hy
    have hz_Ico := (mem_fundamentalSetY_iff.mp
      (hball_Y (hdz.trans_le ((min_le_left _ _).trans (min_le_left _ _))))).1
    have hz_Icc : z ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
      ⟨hz_Ico.1, hz_Ico.2.le⟩
    rw [Real.dist_eq] at hdz
    have hy_ge : y_c - τ ≤ y :=
      (hlsc z hz_Ico (hdz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).le.trans hy.1
    by_cases hy_le : y ≤ y₀_star - θ
    · have hm_le : c₁ ≤ deriv (lphLeftOmega γ y₀_star) y := hmin_dω ⟨hy_ge, hy_le⟩
      have hclose := ((hconv z hz_Icc (hdz.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
        |>.2.2 y ⟨hy_ge, hy_le⟩).2.2.2
      linarith [(abs_lt.mp hclose).1]
    · obtain ⟨hloc, hgt⟩ := hcol z hz_Icc
        (hdz.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) y
        ⟨by linarith [not_le.mp hy_le, min_le_left θ₀ ((y₀_star - y_c) / 2)], hy.2⟩
      rwa [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hloc.1 hloc.2)
        (eqOn_lphLeft_lphLocal γ z).2).deriv_eq]
  refine ⟨δ, hδ_pos, fun y_star' hys' ↦ ?_⟩
  have hys'_Y : y_star' ∈ fundamentalSetY γ := hball_Y (Metric.mem_ball.mpr
    (lt_of_lt_of_le (Metric.mem_ball.mp hys') ((min_le_left _ _).trans (min_le_left _ _))))
  refine mem_monotoneSetS_iff.mpr ⟨hys'_Y, fun y_tilde hyt ↦ ?_⟩
  by_cases hlt : y_tilde < y₀_star
  · refine hpt_pos y_tilde ?_
    have hys'_d : |y_star' - y₀_star| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hys'
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hys'_d).1, hyt.1], by linarith⟩
  · exact (mem_monotoneSetS_iff.mp hS).2 y_tilde ⟨not_lt.mp hlt, hyt.2⟩

private lemma mem_monotoneSetS_of_mem_closure {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_Y : y_star ∈ fundamentalSetY γ) (hcl : y_star ∈ closure (monotoneSetS γ)) :
    y_star ∈ monotoneSetS γ := by
  have hy_sY := fundamentalSetY_subset_sonicSetY γ hy_Y
  have hy_Ioo := sonicSetY_subset_Ioo hγ1 hγ2 hy_sY
  have hy_Ico : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ioo.1.le, hy_Ioo.2⟩
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
  have hs_lt_yc := ((mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hy_sY).2
  have hnonneg : ∀ y ∈ Set.Ioo (critTime γ y_star) y_star,
      0 ≤ deriv (lphLeftOmega γ y_star) y :=
    fun _ hy ↦ deriv_lphLeftOmega_nonneg_of_mem_closure_monotoneSetS hγ1 hγ2 hy_Ico hcl hy
  have hpos_self : ∀ y ∈ Set.Icc (critTime γ y_star) y_star,
      0 < deriv (lphLeftOmega γ y_star) y := by
    intro y hy; rcases eq_or_lt_of_le hy.1 with rfl | hgt_yc
    · exact deriv_lphLeftOmega_critTime_pos hγ1 hγ2 hy_sY
    · rcases eq_or_lt_of_le hy.2 with rfl | hlt_ys
      · rw [deriv_lphLeftOmega_self hγ1 hγ2 hy_Icc, lphOmega1_def]
        exact div_pos (lphW1_pos hγ1 hγ2 hy_Ioo.1 hy_Ioo.2.le)
          ((farFieldSonicPoint_pos hγ1 hγ2).trans hy_Ioo.1)
      · have hy_Ioo_c : y ∈ Set.Ioo (critTime γ y_star) y_star := ⟨hgt_yc, hlt_ys⟩
        refine lt_of_le_of_ne (hnonneg y hy_Ioo_c) fun hd0 ↦ ?_
        let ω := lphLeftOmega γ y_star; have hdω0 : deriv ω y = 0 := hd0.symm
        have han := analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_Icc
        have hU_mem : ∀ z ∈ Set.Ioo (sonicTime γ y_star) y_star,
            z ∈ Set.Ioo (sonicTime γ y_star) (y_star + 2 * lphNu γ) :=
          fun _ hz ↦ ⟨hz.1, hz.2.trans (by linarith [lphNu_pos hγ1 hγ2])⟩
        have hy_s : y ∈ Set.Ioo (sonicTime γ y_star) y_star := ⟨hs_lt_yc.trans hgt_yc, hlt_ys⟩
        have hloc_min : IsLocalMin (deriv ω) y := by
          filter_upwards [Ioo_mem_nhds hgt_yc hlt_ys] with z hz; rw [hdω0]; exact hnonneg z hz
        have hd2ω0 : deriv (deriv ω) y = 0 := hloc_min.deriv_eq_zero
        have hω_mono : MonotoneOn ω (Set.Icc y y_star) :=
          monotoneOn_of_deriv_nonneg (convex_Icc y y_star)
            ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc).mono
              fun _ hz ↦ ⟨hy_s.1.trans_le hz.1, hz.2⟩)
            (fun z hz ↦ by
              rw [interior_Icc] at hz
              exact (han z (hU_mem z ⟨hy_s.1.trans hz.1, hz.2⟩)).differentiableAt
                |>.differentiableWithinAt)
            (fun z hz ↦ by rw [interior_Icc] at hz; exact hnonneg z ⟨hgt_yc.trans hz.1, hz.2⟩)
        have hω_le_ys : ω y ≤ sonicOmega0 γ y_star := by
          simpa [ω, lphLeftOmega_self hγ1 hγ2] using
            hω_mono ⟨le_rfl, hlt_ys.le⟩ ⟨hlt_ys.le, le_rfl⟩ hlt_ys.le
        have hω_Ioo : ω y ∈ Set.Ioo ((4 - 3 * γ) / 3) (2 - γ) :=
          ⟨lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hy_Ico hy_Ioo_c,
            hω_le_ys.trans_lt (sonicOmega0_mem_Ioo_of_mem_Ioo hγ1 hγ2 hy_Ioo).2⟩
        have hd3_neg := (lphLeft_omega3_neg hγ1 hγ2 hy_Icc hy_s hω_Ioo hdω0 hd2ω0).1
        have hd2_has := (han y (hU_mem y hy_s)).deriv.deriv.differentiableAt.hasDerivAt
        obtain ⟨u, hu_gt, hsub_u⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
          ((eventually_lt_nhdsGT_of_deriv_neg hd2_has hd3_neg).and (Ioo_mem_nhdsGT hlt_ys))
        have hy_lt_u : y < u := hu_gt; let y₁ := (y + u) / 2
        have hy_lt_y₁ : y < y₁ := by dsimp [y₁]; linarith
        have hy₁_lt_u : y₁ < u := by dsimp [y₁]; linarith
        have hy₁_lt_ys : y₁ < y_star := (hsub_u ⟨hy_lt_y₁, hy₁_lt_u⟩).2.2
        have hdω_anti : StrictAntiOn (deriv ω) (Set.Icc y y₁) :=
          strictAntiOn_of_deriv_neg (convex_Icc y y₁)
            (fun z hz ↦ (han z (hU_mem z ⟨hy_s.1.trans_le hz.1,
              hz.2.trans_lt hy₁_lt_ys⟩)).deriv.continuousAt.continuousWithinAt)
            fun z hz ↦ by
              rw [interior_Icc] at hz
              have hlt : deriv (deriv ω) z < deriv (deriv ω) y :=
                (hsub_u ⟨hz.1, hz.2.trans hy₁_lt_u⟩).1
              rwa [hd2ω0] at hlt
        have hlt := hdω_anti ⟨le_rfl, hy_lt_y₁.le⟩ ⟨hy_lt_y₁.le, le_rfl⟩ hy_lt_y₁
        rw [hdω0] at hlt; linarith [hnonneg y₁ ⟨hgt_yc.trans hy_lt_y₁, hy₁_lt_ys⟩]
  refine mem_monotoneSetS_iff.mpr ⟨hy_Y, fun y_tilde hyt ↦ ?_⟩
  rcases eq_or_lt_of_le hyt.1 with rfl | hgt
  · exact hpos_self
  · obtain ⟨z, hz_S, hz_ball⟩ := Metric.mem_closure_iff.mp hcl (y_tilde - y_star) (sub_pos.mpr hgt)
    rw [Real.dist_eq, abs_sub_comm] at hz_ball
    exact (mem_monotoneSetS_iff.mp hz_S).2 y_tilde ⟨by linarith [(abs_lt.mp hz_ball).2], hyt.2⟩

/-! ### 3. Equality $\mathcal{S} = Y$ and Uniform Subsonic Lower Bound -/

/-- Equality $\mathcal{S}(\gamma) = Y(\gamma)$ and strict monotonicity $\omega'(y; y_*) > 0$ on
$[y_c(y_*), y_*]$ for all $y_* \in Y(\gamma)$ (`\label{prop:S=Y}`). -/
theorem prop_monotoneSetS_eq_fundamentalSetY {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    monotoneSetS γ = fundamentalSetY γ ∧
      ∀ y_star ∈ fundamentalSetY γ,
        ∀ y ∈ Set.Icc (critTime γ y_star) y_star, 0 < deriv (lphLeftOmega γ y_star) y := by
  have heq : monotoneSetS γ = fundamentalSetY γ := by
    refine Set.Subset.antisymm (monotoneSetS_subset_fundamentalSetY γ) fun x hx_Y ↦ ?_
    by_contra hx_not; obtain ⟨s, hs_S⟩ := monotoneSetS_nonempty hγ1 hγ2
    have hx_lt_s : x < s := not_le.mp fun hle ↦ hx_not (monotoneSetS_upward hs_S hle hx_Y)
    let A := monotoneSetS γ ∩ Set.Ici x
    have hA_ne : A.Nonempty := ⟨s, hs_S, hx_lt_s.le⟩
    have hA_bdd : BddBelow A := ⟨x, fun _ hz ↦ hz.2⟩
    let m := sInf A; have hx_le_m : x ≤ m := le_csInf hA_ne fun _ hz ↦ hz.2
    have hm_le_s : m ≤ s := csInf_le hA_bdd ⟨hs_S, hx_lt_s.le⟩
    have hY_eq := fundamentalSetY_eq_Ioo hγ1 hγ2
    have hx_Ioo : x ∈ Set.Ioo (critSonicPoint γ) (friedmanSonicPoint γ) := hY_eq ▸ hx_Y
    have hs_Ioo : s ∈ Set.Ioo (critSonicPoint γ) (friedmanSonicPoint γ) :=
      hY_eq ▸ monotoneSetS_subset_fundamentalSetY γ hs_S
    have hm_Y : m ∈ fundamentalSetY γ :=
      hY_eq.symm ▸ ⟨hx_Ioo.1.trans_le hx_le_m, hm_le_s.trans_lt hs_Ioo.2⟩
    have hm_S := mem_monotoneSetS_of_mem_closure hγ1 hγ2 hm_Y
      (closure_mono Set.inter_subset_left (csInf_mem_closure hA_ne hA_bdd))
    have hx_lt_m : x < m := lt_of_le_of_ne hx_le_m fun h ↦ hx_not (h ▸ hm_S)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_monotoneSetS hγ1 hγ2) m hm_S
    let m' := max ((x + m) / 2) (m - r / 2)
    have hm'_lt_m : m' < m := max_lt (by linarith) (by linarith)
    have hx_le_m' : x ≤ m' := (by linarith : x ≤ (x + m) / 2).trans (le_max_left _ _)
    have hm'_S : m' ∈ monotoneSetS γ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hm'_lt_m)]
      linarith [le_max_right ((x + m) / 2) (m - r / 2)])
    linarith [csInf_le hA_bdd ⟨hm'_S, hx_le_m'⟩]
  exact ⟨heq, fun y_star hY y hy ↦
    deriv_lphLeftOmega_pos_of_mem_monotoneSetS (heq.symm ▸ hY) hy⟩
/-- For every $y_* \in Y(\gamma)$ and $y \in [y_c(y_*), y_*]$, $\omega'(y; y_*) > 0$. -/
theorem deriv_lphLeftOmega_pos_of_mem_fundamentalSetY {γ y_star y : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hY : y_star ∈ fundamentalSetY γ)
    (hy : y ∈ Set.Icc (critTime γ y_star) y_star) :
    0 < deriv (lphLeftOmega γ y_star) y :=
  (prop_monotoneSetS_eq_fundamentalSetY hγ1 hγ2).2 y_star hY y hy
/-- Strict monotonicity of `lphLeftOmega γ y_star` on $[y_c(y_*), y_*]$ for $y_* \in Y(\gamma)$. -/
theorem strictMonoOn_lphLeftOmega_of_mem_fundamentalSetY {γ y_star : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hY : y_star ∈ fundamentalSetY γ) :
    StrictMonoOn (lphLeftOmega γ y_star) (Set.Icc (critTime γ y_star) y_star) := by
  obtain ⟨hy_Ico, hs_lt_yc⟩ :=
    (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp (fundamentalSetY_subset_sonicSetY γ hY)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 ⟨hy_Ico.1, hy_Ico.2.le⟩).mono
      fun _ hz ↦ ⟨hs_lt_yc.trans_le hz.1, hz.2⟩) fun z hz ↦ ?_
  rw [interior_Icc] at hz
  exact deriv_lphLeftOmega_pos_of_mem_fundamentalSetY hγ1 hγ2 hY ⟨hz.1.le, hz.2.le⟩

/-- Uniform strictly subsonic lower bound on $G$ across all $y_* \in Y(\gamma)$ and
$y \in [y_c(y_*), y_* - \nu(\gamma)]$ (`\label{cor:Glowerbound}`). -/
theorem cor_epG_lphLeft_lower_bound {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ η > 0, ∀ y_star ∈ fundamentalSetY γ,
      ∀ y ∈ Set.Icc (critTime γ y_star) (y_star - lphNu γ),
        η ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) := by
  have hν := lphNu_pos hγ1 hγ2
  obtain ⟨η, hη, hloc⟩ := exists_lphLocal_subsonic_lower_bound hγ1 hγ2
  refine ⟨η, hη, fun y_star hY y hy ↦ (hloc y_star ?_).trans ?_⟩
  · have hy_Ico := (mem_fundamentalSetY_iff.mp hY).1; exact ⟨hy_Ico.1, hy_Ico.2.le⟩
  · have hsY := fundamentalSetY_subset_sonicSetY γ hY
    obtain ⟨hy_Ico, hs_lt_yc⟩ := (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hsY
    have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
      ⟨hy_Ico.1, hy_Ico.2.le⟩
    have hc : y_star - lphNu γ ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
      ⟨by linarith, by linarith⟩
    rw [← (eqOn_lphLeft_lphLocal γ y_star).1 hc, ← (eqOn_lphLeft_lphLocal γ y_star).2 hc]
    let J := Set.Icc (critTime γ y_star) (y_star - lphNu γ)
    have hsub : J ⊆ Set.Ioc (sonicTime γ y_star) y_star :=
      fun _ hz ↦ ⟨hs_lt_yc.trans_le hz.1, hz.2.trans (by linarith)⟩
    refine (strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (continuousOn_epG_of (γ := γ) ((continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_Icc).mono hsub)
        ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc).mono hsub)
        fun z hz ↦ lphLeftRho_pos hγ1 hγ2 hy_Icc (hsub hz)) fun z hz ↦ ?_).antitoneOn
        hy ⟨hy.1.trans hy.2, le_rfl⟩ hy.2
    rw [interior_Icc] at hz; have hz_ys : z < y_star := hz.2.trans (by linarith)
    have hz_Ioo : z ∈ Set.Ioo (sonicTime γ y_star) y_star := ⟨hs_lt_yc.trans hz.1, hz_ys⟩
    have hsol := isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_Icc
    have hnhds := Ioo_mem_nhds hz_Ioo.1 hz_Ioo.2
    rw [(hasDerivAt_epG hsol hnhds).deriv,
      ← (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hnhds).2.deriv]
    have hz_pos : 0 < z := (sonicTime_nonneg hγ1 hγ2 hy_Icc).trans_lt hz_Ioo.1
    have hρ_pos := lphLeftRho_pos hγ1 hγ2 hy_Icc ⟨hz_Ioo.1, hz_Ioo.2.le⟩
    have hG_pos := isSubsonicOn_lphLeft hγ1 hγ2 hy_Icc z hz_Ioo
    have hH_neg := epH_lphLeft_neg_on_critTime_Ico_of_mem_sonicSetY hγ1 hγ2 hsY z ⟨hz.1.le, hz_ys⟩
    have hω_pos : 0 < lphLeftOmega γ y_star z := (div_pos (by linarith) (by norm_num)).trans
      (lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hy_Ico ⟨hz.1, hz_ys⟩)
    have hdω_pos := deriv_lphLeftOmega_pos_of_mem_fundamentalSetY hγ1 hγ2 hY ⟨hz.1.le, hz_ys.le⟩
    have ht1 : γ * (γ - 1) * lphLeftRho γ y_star z ^ (γ - 1) *
        (z * epH γ (lphLeftRho γ y_star z) (lphLeftOmega γ y_star z) /
          epG γ z (lphLeftRho γ y_star z) (lphLeftOmega γ y_star z)) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hρ_pos _))
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz_pos hH_neg) hG_pos)
    linarith [show 0 < 2 * z * lphLeftOmega γ y_star z ^ 2 by positivity,
      show 0 < 2 * z ^ 2 * lphLeftOmega γ y_star z * deriv (lphLeftOmega γ y_star) z by positivity]

/-! ### 4. Global Left Existence at $\bar y_*$ (`\label{P:LEFTGLOBAL}`) -/

private lemma exists_lphLeft_uniform_bound_above {γ y₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy₀ : 0 < y₀) :
    ∃ M > 0, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      ∀ y ∈ Set.Ioo (sonicTime γ y_star) y_star, y₀ ≤ y →
        lphLeftRho γ y_star y ≤ M ∧ |lphLeftOmega γ y_star y| ≤ M := by
  let α : ℝ := (4 - 3 * γ) / (γ - 1) + 1
  obtain ⟨C, hC, hap⟩ := exists_lphLeft_apriori_bounds hγ1 hγ2 (α := α) (by dsimp [α]; linarith)
  let M : ℝ := C / y₀ ^ (3 + α) +
    Real.sqrt γ * C ^ ((γ - 1) / 2) / y₀ ^ (1 + (3 + α) * (γ - 1) / 2) + 1
  have h3α : 0 ≤ 3 + α := by
    have : 0 ≤ (4 - 3 * γ) / (γ - 1) := div_nonneg (by linarith) (by linarith); dsimp [α]; linarith
  have hpow_exp : 0 ≤ 1 + (3 + α) * (γ - 1) / 2 :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg h3α (by linarith)) zero_le_two)
  refine ⟨M, by positivity, fun y_star hy_star y hy hy_ge ↦ ?_⟩
  obtain ⟨hρ_lt, hω_le⟩ := hap y_star hy_star y hy
  have hd1 := div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hy₀ _)
    (Real.rpow_le_rpow hy₀.le hy_ge h3α)
  have hd2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt γ * C ^ ((γ - 1) / 2))
    (Real.rpow_pos_of_pos hy₀ _) (Real.rpow_le_rpow hy₀.le hy_ge hpow_exp)
  have hw_nn : 0 ≤ Real.sqrt γ * C ^ ((γ - 1) / 2) / y₀ ^ (1 + (3 + α) * (γ - 1) / 2) := by
    positivity
  have hr_nn : 0 ≤ C / y₀ ^ (3 + α) := by positivity
  exact ⟨hρ_lt.le.trans (hd1.trans (by dsimp [M]; linarith)),
    hω_le.trans (hd2.trans (by dsimp [M]; linarith))⟩
private def critSonicPointSeq (γ : ℝ) (n : ℕ) : ℝ :=
  critSonicPoint γ + (friedmanSonicPoint γ - critSonicPoint γ) / ((n : ℝ) + 2)
private lemma critSonicPointSeq_spec {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    (∀ n, critSonicPoint γ < critSonicPointSeq γ n) ∧
      (∀ n, critSonicPointSeq γ n ∈ fundamentalSetY γ) ∧
      Tendsto (critSonicPointSeq γ) atTop (𝓝 (critSonicPoint γ)) := by
  have hy_Ico := critSonicPoint_mem_Ico hγ1 hγ2
  have hdiff_pos : 0 < friedmanSonicPoint γ - critSonicPoint γ := sub_pos.mpr hy_Ico.2
  have hgt : ∀ n : ℕ, critSonicPoint γ < critSonicPointSeq γ n := fun n ↦ by
    dsimp [critSonicPointSeq]; linarith [div_pos hdiff_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hlt : ∀ n : ℕ, critSonicPointSeq γ n < friedmanSonicPoint γ := fun n ↦ by
    dsimp [critSonicPointSeq]; linarith [div_lt_self hdiff_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)]
  have hmem : ∀ n, critSonicPointSeq γ n ∈ fundamentalSetY γ := fun n ↦ by
    rw [fundamentalSetY_eq_Ioo hγ1 hγ2]; exact ⟨hgt n, hlt n⟩
  have hadd := (tendsto_const_nhds (x := critSonicPoint γ)).add
    ((tendsto_const_nhds (x := friedmanSonicPoint γ - critSonicPoint γ)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  rw [add_zero] at hadd; exact ⟨hgt, hmem, hadd⟩
private lemma deriv_lphLeftOmega_critSonicPoint_nonneg_of_gt_critTime {γ y : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y ∈ Set.Ioo (critTime γ (critSonicPoint γ)) (critSonicPoint γ)) :
    0 ≤ deriv (lphLeftOmega γ (critSonicPoint γ)) y := by
  obtain ⟨_, hseq_Y, htend⟩ := critSonicPointSeq_spec hγ1 hγ2
  have heq := (prop_monotoneSetS_eq_fundamentalSetY hγ1 hγ2).1
  exact deriv_lphLeftOmega_nonneg_of_mem_closure_monotoneSetS hγ1 hγ2
    (critSonicPoint_mem_Ico hγ1 hγ2)
    (mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ heq.symm ▸ hseq_Y n)) hy

private lemma tendsto_critTime_critSonicPointSeq {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hyc_eq : critTime γ (critSonicPoint γ) = sonicTime γ (critSonicPoint γ))
    (hs₀_pos : 0 < sonicTime γ (critSonicPoint γ)) :
    Tendsto (fun n ↦ critTime γ (critSonicPointSeq γ n)) atTop
      (𝓝 (sonicTime γ (critSonicPoint γ))) := by
  let s₀ := sonicTime γ (critSonicPoint γ); have hy_Ico := critSonicPoint_mem_Ico hγ1 hγ2
  have hy_Icc : critSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ico.1, hy_Ico.2.le⟩
  obtain ⟨hseq_gt, hseq_Y, htend⟩ := critSonicPointSeq_spec hγ1 hγ2
  obtain ⟨η, hη, hG_low⟩ := cor_epG_lphLeft_lower_bound hγ1 hγ2
  have hlsc_seq : ∀ θ ∈ Set.Ioo 0 s₀,
      ∀ᶠ n in atTop, s₀ - θ < critTime γ (critSonicPointSeq γ n) := by
    intro θ hθ; by_contra hnot_ev; rw [Filter.not_eventually] at hnot_ev
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hnot_ev
    let y_sub : ℕ → ℝ := fun k ↦ critSonicPointSeq γ (φ k); let y₀ := s₀ - θ / 2
    have hy₀_pos : 0 < y₀ := by dsimp [y₀]; linarith [hθ.1, hθ.2]
    have hs₀_lt_col : s₀ < critSonicPoint γ - lphNu γ := sonicTime_lt_sub_lphNu hγ1 hγ2 hy_Icc
    obtain ⟨M_b, _, hM_spec⟩ := exists_lphLeft_uniform_bound_above hγ1 hγ2 hy₀_pos
    have hsub_Y : ∀ k, y_sub k ∈ fundamentalSetY γ := fun k ↦ hseq_Y (φ k)
    have hsub_Icc : ∀ k, y_sub k ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
      fun k ↦ let h := (mem_fundamentalSetY_iff.mp (hsub_Y k)).1; ⟨h.1, h.2.le⟩
    have hyc_sub_le : ∀ k, critTime γ (y_sub k) ≤ s₀ - θ := fun k ↦ not_lt.mp (hφ k)
    have hs_sub : ∀ k, sonicTime γ (y_sub k) < y₀ := fun k ↦ by
      have hs_lt_yc_k := ((mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp
        (fundamentalSetY_subset_sonicSetY γ (hsub_Y k))).2
      dsimp [y₀]; linarith [hyc_sub_le k, hθ.1]
    have hbdd_sub : ∃ B, ∀ k, ∀ z ∈ Set.Icc y₀ (critSonicPoint γ),
        |lphLeftRho γ (y_sub k) z| ≤ B ∧ |lphLeftOmega γ (y_sub k) z| ≤ B := ⟨M_b, fun k z hz ↦ by
      have hz_Ioo : z ∈ Set.Ioo (sonicTime γ (y_sub k)) (y_sub k) :=
        ⟨(hs_sub k).trans_le hz.1, hz.2.trans_lt (hseq_gt (φ k))⟩
      obtain ⟨hρ_le, hω_le⟩ := hM_spec (y_sub k) (hsub_Icc k) z hz_Ioo hz.1
      exact ⟨(abs_of_pos (lphLeftRho_pos hγ1 hγ2 (hsub_Icc k) ⟨hz_Ioo.1, hz_Ioo.2.le⟩)).trans_le
        hρ_le, hω_le⟩⟩
    have hsub_y₀ : s₀ - θ ≤ y₀ := by dsimp [y₀]; linarith [hθ.1]
    have hG_sub : ∀ k, ∀ z ∈ Set.Icc y₀ (critSonicPoint γ - lphNu γ),
        η ≤ epG γ z (lphLeftRho γ (y_sub k) z) (lphLeftOmega γ (y_sub k) z) :=
      fun k z hz ↦ hG_low (y_sub k) (hsub_Y k) z
        ⟨(hyc_sub_le k).trans (hsub_y₀.trans hz.1), hz.2.trans (by linarith [hseq_gt (φ k)])⟩
    obtain ⟨_, _, _, hs_lt_sub, _⟩ := sonicTime_seq_lt_sub_tau hγ1 hγ2 hy_Icc hsub_Icc
      (htend.comp hφ_mono.tendsto_atTop) ⟨hy₀_pos, by dsimp [y₀]; linarith [hθ.1]⟩
      hη hs_sub hbdd_sub hG_sub
    have hθ_pos : 0 < θ := hθ.1; dsimp [s₀, y₀] at hs_lt_sub; linarith
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let θ := min ((s₀ - a) / 2) (s₀ / 2)
    filter_upwards [hlsc_seq θ ⟨lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩] with n hn
    linarith [min_le_left ((s₀ - a) / 2) (s₀ / 2)]
  · let y₁ := min ((s₀ + b) / 2) ((s₀ + critSonicPoint γ) / 2)
    have hs₀_lt_ybar := sonicTime_lt_self hγ1 hγ2 hy_Icc
    obtain ⟨δ_u, hδ_u, husc⟩ := critTime_le_of_near hγ1 hγ2 hy_Ico (y₁ := y₁)
      ⟨hyc_eq.symm ▸ lt_min (by linarith) (by linarith),
        (min_le_right _ _).trans_lt (by linarith)⟩
    filter_upwards [htend.eventually (Metric.ball_mem_nhds (critSonicPoint γ) hδ_u)] with n hn
    have hdist : |critSonicPointSeq γ n - critSonicPoint γ| < δ_u := by
      simpa [Real.dist_eq] using hn
    linarith [(husc _ (mem_fundamentalSetY_iff.mp (hseq_Y n)).1 hdist).2.2,
      min_le_left ((s₀ + b) / 2) ((s₀ + critSonicPoint γ) / 2)]

private lemma exists_lower_gap_at_sonicTime_critSonicPoint {γ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hyc_eq : critTime γ (critSonicPoint γ) = sonicTime γ (critSonicPoint γ))
    (hs₀_pos : 0 < sonicTime γ (critSonicPoint γ)) :
    ∃ L > (4 - 3 * γ) / 3, ∀ y ∈ Set.Ioo (sonicTime γ (critSonicPoint γ)) (critSonicPoint γ),
      L ≤ lphLeftOmega γ (critSonicPoint γ) y := by
  let s₀ := sonicTime γ (critSonicPoint γ); have hy_Ico := critSonicPoint_mem_Ico hγ1 hγ2
  have hy_Icc : critSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ico.1, hy_Ico.2.le⟩
  have han := analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_Icc
  have hω_mono : MonotoneOn (lphLeftOmega γ (critSonicPoint γ)) (Set.Ioo s₀ (critSonicPoint γ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo s₀ (critSonicPoint γ))
      ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc).mono fun _ hz ↦ ⟨hz.1, hz.2.le⟩)
      (fun z hz ↦ by
        rw [interior_Ioo] at hz
        exact (han z ⟨hz.1, hz.2.trans (by linarith [lphNu_pos hγ1 hγ2])⟩).differentiableAt
          |>.differentiableWithinAt)
      (fun z hz ↦ by
        rw [interior_Ioo] at hz
        exact deriv_lphLeftOmega_critSonicPoint_nonneg_of_gt_critTime hγ1 hγ2
          ⟨hyc_eq.symm ▸ hz.1, hz.2⟩)
  have hlim_gt := friedmanOmega_lt_limsup_lphLeftOmega_at_sonicTime hγ1 hγ2
    ⟨hy_Icc, critSonicPoint_not_mem_sonicSetY hγ1 hγ2⟩ hyc_eq hs₀_pos
  let L := ((4 - 3 * γ) / 3 + Filter.limsup (lphLeftOmega γ (critSonicPoint γ)) (𝓝[>] s₀)) / 2
  refine ⟨L, by dsimp [L]; linarith, fun y hy ↦ ?_⟩
  by_contra hlt_L; push Not at hlt_L; have : (𝓝[>] s₀).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hcobdd := Filter.isCoboundedUnder_le_of_eventually_le (𝓝[>] s₀)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hy.1) fun z hz ↦
      (lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hy_Ico
        ⟨hyc_eq.symm ▸ hz.1, hz.2.trans hy.2⟩).le)
  have hev_le := Filter.eventually_of_mem (Ioo_mem_nhdsGT hy.1) fun z hz ↦
    hω_mono ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2.le
  have hL_lt : L < Filter.limsup (lphLeftOmega γ (critSonicPoint γ)) (𝓝[>] s₀) := by
    dsimp [L]; linarith
  linarith [Filter.limsup_le_of_le hcobdd hev_le]

private lemma sonicTime_and_critTime_critSonicPoint_eq_zero {γ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicTime γ (critSonicPoint γ) = 0 ∧ critTime γ (critSonicPoint γ) = 0 := by
  have hy_Ico := critSonicPoint_mem_Ico hγ1 hγ2
  have hy_Icc : critSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ico.1, hy_Ico.2.le⟩
  have hs_nn := sonicTime_nonneg hγ1 hγ2 hy_Icc
  have hs_le_yc := sonicTime_le_critTime hγ1 hγ2 hy_Ico
  rcases eq_or_lt_of_le (hs_nn.trans hs_le_yc) with hyc0 | hyc_pos
  · exact ⟨le_antisymm (hs_le_yc.trans_eq hyc0.symm) hs_nn, hyc0.symm⟩
  · rcases lt_or_eq_of_le hs_le_yc with hs_lt_yc | hs_eq_yc
    · exact absurd ((mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mpr ⟨hy_Ico, hs_lt_yc⟩)
        (critSonicPoint_not_mem_sonicSetY hγ1 hγ2)
    · exfalso; let s₀ := sonicTime γ (critSonicPoint γ)
      have hs₀_pos : 0 < s₀ := by dsimp [s₀]; linarith
      have hyc_eq : critTime γ (critSonicPoint γ) = s₀ := hs_eq_yc.symm
      obtain ⟨hseq_gt, hseq_Y, htend⟩ := critSonicPointSeq_spec hγ1 hγ2
      obtain ⟨L, hL_gt, hω_ge_L⟩ :=
        exists_lower_gap_at_sonicTime_critSonicPoint hγ1 hγ2 hyc_eq hs₀_pos
      obtain ⟨η, hη, hG_low⟩ := cor_epG_lphLeft_lower_bound hγ1 hγ2
      have htend_yc := tendsto_critTime_critSonicPointSeq hγ1 hγ2 hyc_eq hs₀_pos
      obtain ⟨M, hM, hM_bd⟩ := exists_lphLeft_uniform_bound_above hγ1 hγ2 (half_pos hs₀_pos)
      let K : ℝ := friedmanSonicPoint γ * M * (4 * π / (4 - 3 * γ) * M ^ 2) / η + 1
      have h43 : 0 < 4 - 3 * γ := by linarith
      have hyF_pos := friedmanSonicPoint_pos hγ1 hγ2; have hK_pos : 0 < K := by positivity
      have hs₀_lt_col : s₀ < critSonicPoint γ - lphNu γ := sonicTime_lt_sub_lphNu hγ1 hγ2 hy_Icc
      let gap := L - (4 - 3 * γ) / 3; have hgap_pos : 0 < gap := sub_pos.mpr hL_gt
      let δ_y := min ((critSonicPoint γ - lphNu γ - s₀) / 2) (min (s₀ / 4) (gap / (8 * K)))
      have hδ_y_pos : 0 < δ_y := lt_min (by linarith) (lt_min (by positivity) (by positivity))
      let y_dag := s₀ + δ_y; have hy_dag_gt : s₀ < y_dag := by dsimp [y_dag]; linarith
      have hy_dag_col : y_dag < critSonicPoint γ - lphNu γ := by
        have := min_le_left ((critSonicPoint γ - lphNu γ - s₀) / 2) (min (s₀ / 4) (gap / (8 * K)))
        dsimp [y_dag, δ_y] at *; linarith
      have hy_dag_lt : y_dag < critSonicPoint γ :=
        hy_dag_col.trans (by linarith [lphNu_pos hγ1 hγ2])
      obtain ⟨δ_c, hδ_c, hconv_dag⟩ := exists_lphLeft_uniform_C1_convergence hγ1 hγ2 hy_Icc
        hy_dag_gt le_rfl hy_dag_lt (show 0 < gap / 4 by positivity)
      obtain ⟨n, hn_yc, hn_ball⟩ :=
        ((htend_yc.eventually (Ioo_mem_nhds (by linarith : s₀ - δ_y < s₀) hy_dag_gt)).and
          (htend.eventually (Metric.ball_mem_nhds (critSonicPoint γ) hδ_c))).exists
      have hdist_c : |critSonicPointSeq γ n - critSonicPoint γ| < δ_c := by
        simpa [Real.dist_eq] using hn_ball
      let yn := critSonicPointSeq γ n; have hyn_Y := hseq_Y n
      have hyn_sY := fundamentalSetY_subset_sonicSetY γ hyn_Y
      obtain ⟨hyn_Ico, hs_lt_yc_n⟩ := (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hyn_sY
      have hyn_Icc : yn ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
        ⟨hyn_Ico.1, hyn_Ico.2.le⟩
      have hy_dag_lt_yn : y_dag < yn := hy_dag_lt.trans (hseq_gt n)
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (lphLeftOmega γ yn) hn_yc.2
        ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hyn_Icc).mono
          fun _ hz ↦ ⟨hs_lt_yc_n.trans_le hz.1, hz.2.trans hy_dag_lt_yn.le⟩)
        fun z hz ↦ ((analyticOnNhd_lphLeftOmega hγ1 hγ2 hyn_Icc) z
          ⟨hs_lt_yc_n.trans hz.1, hz.2.trans (hy_dag_lt_yn.trans
            (by linarith [lphNu_pos hγ1 hγ2]))⟩).differentiableAt.differentiableWithinAt
      have hξ_s_half : s₀ / 2 ≤ ξ := by
        linarith [(min_le_right ((critSonicPoint γ - lphNu γ - s₀) / 2)
          (min (s₀ / 4) (gap / (8 * K)))).trans (min_le_left _ _), hn_yc.1, hξ.1]
      have hξ_Ioo : ξ ∈ Set.Ioo (sonicTime γ yn) yn :=
        ⟨hs_lt_yc_n.trans hξ.1, hξ.2.trans hy_dag_lt_yn⟩
      obtain ⟨hρ_ξ, hω_ξ⟩ := hM_bd yn hyn_Icc ξ hξ_Ioo hξ_s_half
      have hd_ξ_le : deriv (lphLeftOmega γ yn) ξ ≤ K := by
        rw [(hasDerivAt_of_isEulerPoissonSolOn_nhds (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hyn_Icc)
          (Ioo_mem_nhds hξ_Ioo.1 hξ_Ioo.2)).2.deriv, epOmegaRHS_def]
        have hξ_pos : 0 < ξ := (half_pos hs₀_pos).trans_le hξ_s_half
        have hω_gt_F := lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hyn_Ico
          ⟨hξ.1, hξ.2.trans hy_dag_lt_yn⟩
        have hω_pos : 0 < lphLeftOmega γ yn ξ := (div_pos (by linarith) (by norm_num)).trans hω_gt_F
        have hω_le_M : lphLeftOmega γ yn ξ ≤ M := (le_abs_self _).trans hω_ξ
        have hH_neg := epH_lphLeft_neg_on_critTime_Ico_of_mem_sonicSetY hγ1 hγ2 hyn_sY ξ
          ⟨hξ.1.le, hξ.2.trans hy_dag_lt_yn⟩
        have hG_ξ := hG_low yn hyn_Y ξ ⟨hξ.1.le, by linarith [hξ.2, hy_dag_col, hseq_gt n]⟩
        have ht1 : (4 - 3 * γ - 3 * lphLeftOmega γ yn ξ) / ξ < 0 :=
          div_neg_of_neg_of_pos (by linarith) hξ_pos
        have hneg_H : -epH γ (lphLeftRho γ yn ξ) (lphLeftOmega γ yn ξ) ≤
            4 * π / (4 - 3 * γ) * M ^ 2 := by
          rw [epH_def]; have h4pi : 0 < 4 * π / (4 - 3 * γ) := by positivity
          have hmul : 4 * π / (4 - 3 * γ) * lphLeftRho γ yn ξ * lphLeftOmega γ yn ξ ≤
              4 * π / (4 - 3 * γ) * M ^ 2 := by
            rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left
              (mul_le_mul hρ_ξ hω_le_M hω_pos.le hM.le) h4pi.le).trans_eq (by ring)
          have : 0 < γ - 1 := by linarith
          have : 0 < 2 - γ := by linarith
          have : 0 < 2 * lphLeftOmega γ yn ξ ^ 2 + (γ - 1) * lphLeftOmega γ yn ξ +
              (γ - 1) * (2 - γ) := by positivity
          linarith
        have ht2 := div_le_div₀ (by positivity) (mul_le_mul
          (mul_le_mul (hξ_Ioo.2.le.trans hyn_Icc.2) hω_le_M hω_pos.le hyF_pos.le)
          hneg_H (neg_pos.mpr hH_neg).le (mul_nonneg hyF_pos.le hM.le)) hη hG_ξ
        have hrew : -(ξ * lphLeftOmega γ yn ξ * epH γ (lphLeftRho γ yn ξ) (lphLeftOmega γ yn ξ) /
            epG γ ξ (lphLeftRho γ yn ξ) (lphLeftOmega γ yn ξ)) =
            ξ * lphLeftOmega γ yn ξ * (-epH γ (lphLeftRho γ yn ξ) (lphLeftOmega γ yn ξ)) /
            epG γ ξ (lphLeftRho γ yn ξ) (lphLeftOmega γ yn ξ) := by ring
        dsimp [K]; linarith
      rw [hslope, lphLeftOmega_critTime_eq hγ1 hγ2 hyn_Ico hs_lt_yc_n,
        div_le_iff₀ (sub_pos.mpr hn_yc.2)] at hd_ξ_le
      have hlen_lt : y_dag - critTime γ yn < 2 * δ_y := by dsimp [y_dag]; linarith [hn_yc.1]
      have hδ_K : δ_y ≤ gap / (8 * K) := (min_le_right _ _).trans (min_le_right _ _)
      have hK_mul : K * (y_dag - critTime γ yn) < gap / 4 := calc
        K * (y_dag - critTime γ yn) < K * (2 * δ_y) := mul_lt_mul_of_pos_left hlen_lt hK_pos
        _ ≤ K * (2 * (gap / (8 * K))) := by gcongr
        _ = gap / 4 := by field_simp [hK_pos.ne']; ring
      have hclose_dag := ((hconv_dag yn hyn_Icc hdist_c).2.2 y_dag ⟨le_rfl, le_rfl⟩).2.1
      have hω_dag_ge := hω_ge_L y_dag ⟨hy_dag_gt, hy_dag_lt⟩
      dsimp [gap] at hclose_dag hK_mul hgap_pos; linarith [(abs_lt.mp hclose_dag).1]

/-- Explicit vanishing $s(\bar y_*) = 0$ of the sonic time at $\bar y_*$. -/
@[simp, grind =] theorem sonicTime_critSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicTime γ (critSonicPoint γ) = 0 :=
  (sonicTime_and_critTime_critSonicPoint_eq_zero hγ1 hγ2).1
/-- Explicit vanishing $y_c(\bar y_*) = 0$ of the critical time at $\bar y_*$. -/
@[simp, grind =] theorem critTime_critSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critTime γ (critSonicPoint γ) = 0 :=
  (sonicTime_and_critTime_critSonicPoint_eq_zero hγ1 hγ2).2
/-- Nonnegativity $\omega'(y; \bar y_*) \ge 0$ of the velocity derivative on $(0, \bar y_*)$. -/
theorem deriv_lphLeftOmega_critSonicPoint_nonneg {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y ∈ Set.Ioo 0 (critSonicPoint γ)) :
    0 ≤ deriv (lphLeftOmega γ (critSonicPoint γ)) y :=
  deriv_lphLeftOmega_critSonicPoint_nonneg_of_gt_critTime hγ1 hγ2
    (by rwa [critTime_critSonicPoint hγ1 hγ2])
/-- Strict lower bound $\omega(y; \bar y_*) > \frac{4 - 3\gamma}{3}$ across $(0, \bar y_*)$. -/
theorem lphLeftOmega_critSonicPoint_gt_friedman {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y ∈ Set.Ioo 0 (critSonicPoint γ)) :
    (4 - 3 * γ) / 3 < lphLeftOmega γ (critSonicPoint γ) y :=
  lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 (critSonicPoint_mem_Ico hγ1 hγ2)
    (by rwa [critTime_critSonicPoint hγ1 hγ2])
/-- Monotonicity of `lphLeftOmega γ (critSonicPoint γ)` on $(0, \bar y_*]$. -/
theorem monotoneOn_lphLeftOmega_critSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    MonotoneOn (lphLeftOmega γ (critSonicPoint γ)) (Set.Ioc 0 (critSonicPoint γ)) := by
  have hy_Ico := critSonicPoint_mem_Ico hγ1 hγ2
  have hy_Icc : critSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ico.1, hy_Ico.2.le⟩
  have hs0 := sonicTime_critSonicPoint hγ1 hγ2
  have han := analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_Icc
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (critSonicPoint γ))
    (hs0 ▸ continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [interior_Ioc] at hz
    exact (han z ⟨by rw [hs0]; exact hz.1, hz.2.trans (by linarith [lphNu_pos hγ1 hγ2])⟩)
      |>.differentiableAt.differentiableWithinAt
  · rw [interior_Ioc] at hz; exact deriv_lphLeftOmega_critSonicPoint_nonneg hγ1 hγ2 hz
/-- `(lphLeftRho γ (critSonicPoint γ), lphLeftOmega γ (critSonicPoint γ))` is a global strictly
subsonic solution of the Euler-Poisson ODE system on $(0, \bar y_*)$. -/
theorem isEulerPoissonSolOn_lphLeft_critSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsEulerPoissonSolOn γ (Set.Ioo 0 (critSonicPoint γ))
      (lphLeftRho γ (critSonicPoint γ)) (lphLeftOmega γ (critSonicPoint γ)) ∧
    IsSubsonicOn γ (Set.Ioo 0 (critSonicPoint γ))
      (lphLeftRho γ (critSonicPoint γ)) (lphLeftOmega γ (critSonicPoint γ)) := by
  have hy_Ico := critSonicPoint_mem_Ico hγ1 hγ2
  have hy_Icc : critSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ico.1, hy_Ico.2.le⟩
  have hs0 := sonicTime_critSonicPoint hγ1 hγ2
  exact ⟨hs0 ▸ isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_Icc,
    hs0 ▸ isSubsonicOn_lphLeft hγ1 hγ2 hy_Icc⟩
/-- Global left existence at $\bar y_*$: $s(\bar y_*) = y_c(\bar y_*) = 0$, with $\omega' \ge 0$
and $\omega > \frac{4 - 3\gamma}{3}$ on $(0, \bar y_*)$ (`\label{P:LEFTGLOBAL}`). -/
theorem prop_critSonicPoint_global_left {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicTime γ (critSonicPoint γ) = 0 ∧
      critTime γ (critSonicPoint γ) = 0 ∧
      (∀ y ∈ Set.Ioo 0 (critSonicPoint γ),
        0 ≤ deriv (lphLeftOmega γ (critSonicPoint γ)) y ∧
          (4 - 3 * γ) / 3 < lphLeftOmega γ (critSonicPoint γ) y) :=
  ⟨sonicTime_critSonicPoint hγ1 hγ2, critTime_critSonicPoint hγ1 hγ2, fun _ hy ↦
    ⟨deriv_lphLeftOmega_critSonicPoint_nonneg hγ1 hγ2 hy,
      lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 hy⟩⟩

/-! ### 5. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness at $\gamma = 7/6$. -/
theorem witness_leftShooting :
    monotoneSetS (7 / 6) = fundamentalSetY (7 / 6) ∧
      sonicTime (7 / 6) (critSonicPoint (7 / 6)) = 0 ∧
      critTime (7 / 6) (critSonicPoint (7 / 6)) = 0 :=
  ⟨(prop_monotoneSetS_eq_fundamentalSetY (by norm_num) (by norm_num)).1,
    sonicTime_critSonicPoint (by norm_num) (by norm_num),
    critTime_critSonicPoint (by norm_num) (by norm_num)⟩

end Papers.arxiv_2107_12056
end
