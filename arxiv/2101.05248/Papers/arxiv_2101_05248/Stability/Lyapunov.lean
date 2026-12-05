module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_05248.Background
public import Papers.arxiv_2101_05248.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 3.1 (Part 1): Operator-Space Lyapunov Function, Compact Trapping, and Sigmoid Stability

Formalizes the integral Lyapunov potential (`\label{eq:lyuapunov-hamiltonian}`), its monotonicity
along induced operator dynamics (`\label{lemma:lyapunov-function}`), compactness and interior
containment of all Lyapunov sublevel sets (`\label{claim:omega:interior}`), global `[0, ∞)`
existence and uniqueness of transformed and parameter-space GDA trajectories from safe
initializations, operator-space Lyapunov stability (`\label{th:conv-conc-transformed}`),
parameter-space stability for sigmoid hidden games (`\label{th:stability_sigmoid_main}`), and the
classical non-hidden Euclidean game reduction (`appendix/convex.tex`).

## Main declarations

* **Lyapunov potential (`\label{eq:lyuapunov-hamiltonian}`)**:
  `hccLyapunovCoord`, `hccLyapunov`, `hccLyapunovFDeriv`, `hasDerivAt_hccLyapunovCoord`,
  `contDiffOn_hccLyapunovCoord`, `hccLyapunovCoord_nonneg`, `hccLyapunovCoord_pos_iff`,
  `hasFDerivAt_hccLyapunov`, `contDiffOn_hccLyapunov`, `hccLyapunov_nonneg`,
  `hccLyapunov_pos_of_ne`, `hccLyapunovFDeriv_transformedVec`,
  `hccLyapunovFDeriv_transformedVec_le`, `hccLyapunovFDeriv_transformedVec_nonpos`.
* **Monotonicity & compact sublevel sets**:
  `lemma_lyapunov_function_on`, `lemma_lyapunov_function` (`\label{lemma:lyapunov-function}`),
  `claim_omega_interior` (`\label{claim:omega:interior}`),
  `isCompactTrapping_hccLyapunov_sublevel`,
  `existsUnique_globalForwardODESol_transformedVec`,
  `existsUnique_globalForwardODESol_gdaVec`.
* **Operator, sigmoid, and non-hidden stability**:
  `th_conv_conc_transformed` (`\label{th:conv-conc-transformed}`),
  `logitParam`, `th_stability_sigmoid_main` (`\label{th:stability_sigmoid_main}`),
  `hccLyapunov_evalHiddenGame`, `lyapunovStable_evalHiddenGame_transformedVec`,
  `lyapunovStable_evalHiddenGame_gdaVec`.

## Source correspondence

Anchored to `arXiv:2101.05248v1` (`contents/convex.tex`, `appendix/convex.tex`).

## Formalization notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2101_05248

/-! ### 1. Coordinate Lyapunov Integral and 1D Sublevel Compactness -/

section CoordLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single-coordinate integral Lyapunov term
`∫ u in p..z, (u - p) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2`
from `\label{eq:lyuapunov-hamiltonian}`. -/
noncomputable def hccLyapunovCoord (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E)
    (p z : ℝ) : ℝ :=
  ∫ u in p..z, (u - p) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2

/-- Defining equality for `hccLyapunovCoord`. -/
theorem hccLyapunovCoord_def (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E)
    (p z : ℝ) :
    hccLyapunovCoord k hflow x₀ p z =
      ∫ u in p..z, (u - p) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 := by
  unfold hccLyapunovCoord
  rfl

/-- Unapplied evaluation equality for `hccLyapunovCoord`. -/
theorem hccLyapunovCoord_apply (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E)
    (p z : ℝ) :
    hccLyapunovCoord k hflow x₀ p z =
      ∫ u in p..z, (u - p) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 := by
  unfold hccLyapunovCoord
  rfl

/-- `hccLyapunovCoord` vanishes at `z = p`. -/
@[simp, grind =]
theorem hccLyapunovCoord_self (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) (p : ℝ) :
    hccLyapunovCoord k hflow x₀ p p = 0 := by
  rw [hccLyapunovCoord_def, intervalIntegral.integral_same]

private lemma continuousOn_lyapunovIntegrand {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0) (p : ℝ) :
    ContinuousOn (fun u : ℝ ↦ (u - p) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2)
      (gradFlowRange k hflow x₀) := by
  have hrep : ContinuousOn (reparamMap k hflow x₀) (gradFlowRange k hflow x₀) :=
    continuousOn_reparamMap hk hflow x₀
  have hden : ContinuousOn (fun u ↦ ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2)
      (gradFlowRange k hflow x₀) :=
    (((hk.continuous_gradient (by decide)).comp_continuousOn hrep).norm).pow 2
  refine (continuousOn_id.sub continuousOn_const).div hden fun u _ ↦ ?_
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne u))

/-- Fundamental theorem of calculus for `z ↦ hccLyapunovCoord k hflow x₀ p z` on
`gradFlowRange k hflow x₀`. -/
theorem hasDerivAt_hccLyapunovCoord {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p z : ℝ} (hp : p ∈ gradFlowRange k hflow x₀) (hz : z ∈ gradFlowRange k hflow x₀) :
    HasDerivAt (hccLyapunovCoord k hflow x₀ p)
      ((z - p) / ‖gradient k (reparamMap k hflow x₀ z)‖ ^ 2) z := by
  let g : ℝ → ℝ := fun u ↦ (u - p) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2
  have hopen := isOpen_gradFlowRange hk hflow hne
  have hord := ordConnected_gradFlowRange hk hflow x₀
  have hg_cont := continuousOn_lyapunovIntegrand hk hflow hne p
  have huIcc : Set.uIcc p z ⊆ gradFlowRange k hflow x₀ := by
    rcases le_total p z with hpz | hzp
    · rw [Set.uIcc_of_le hpz]
      exact hord.out hp hz
    · rw [Set.uIcc_of_ge hzp]
      exact hord.out hz hp
  have hint : IntervalIntegrable g volume p z := (hg_cont.mono huIcc).intervalIntegrable
  have hnhds : gradFlowRange k hflow x₀ ∈ 𝓝 z := hopen.mem_nhds hz
  have hmeas : StronglyMeasurableAtFilter g (𝓝 z) volume := by
    have h1 := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) hopen.measurableSet z
    rwa [nhdsWithin_eq_nhds.mpr hnhds] at h1
  have hcont_at : ContinuousAt g z := (hg_cont.continuousWithinAt hz).continuousAt hnhds
  rw [funext (hccLyapunovCoord_def k hflow x₀ p)]
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at

/-- `hccLyapunovCoord k hflow x₀ p` is `C¹` on `gradFlowRange k hflow x₀`. -/
theorem contDiffOn_hccLyapunovCoord {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p : ℝ} (hp : p ∈ gradFlowRange k hflow x₀) :
    ContDiffOn ℝ 1 (hccLyapunovCoord k hflow x₀ p) (gradFlowRange k hflow x₀) := by
  have hopen := isOpen_gradFlowRange hk hflow hne
  rw [contDiffOn_one_iff_derivWithin hopen.uniqueDiffOn]
  refine ⟨fun z hz ↦
    (hasDerivAt_hccLyapunovCoord hk hflow hne hp hz).differentiableAt.differentiableWithinAt, ?_⟩
  refine (continuousOn_lyapunovIntegrand hk hflow hne p).congr fun z hz ↦ ?_
  rw [derivWithin_of_isOpen hopen hz, (hasDerivAt_hccLyapunovCoord hk hflow hne hp hz).deriv]

/-- `hccLyapunovCoord k hflow x₀ p` is strictly increasing on
`gradFlowRange k hflow x₀ ∩ Set.Ici p`. -/
theorem strictMonoOn_hccLyapunovCoord_Ici {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p : ℝ} (hp : p ∈ gradFlowRange k hflow x₀) :
    StrictMonoOn (hccLyapunovCoord k hflow x₀ p)
      (gradFlowRange k hflow x₀ ∩ Set.Ici p) := by
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ gradFlowRange k hflow x₀ :=
    (ordConnected_gradFlowRange hk hflow x₀).out ha.1 hb.1
  have hmono : StrictMonoOn (hccLyapunovCoord k hflow x₀ p) (Set.Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
      (f' := fun u ↦ (u - p) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2)
      (fun u hu ↦ (hasDerivAt_hccLyapunovCoord hk hflow hne hp
        (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact (hasDerivAt_hccLyapunovCoord hk hflow hne hp
        (hsub (Ioo_subset_Icc_self hu))).hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hup : p < u := lt_of_le_of_lt ha.2 hu.1
      have hden : 0 < ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne u))
      exact div_pos (sub_pos.mpr hup) hden
  exact hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- `hccLyapunovCoord k hflow x₀ p` is strictly decreasing on
`gradFlowRange k hflow x₀ ∩ Set.Iic p`. -/
theorem strictAntiOn_hccLyapunovCoord_Iic {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p : ℝ} (hp : p ∈ gradFlowRange k hflow x₀) :
    StrictAntiOn (hccLyapunovCoord k hflow x₀ p)
      (gradFlowRange k hflow x₀ ∩ Set.Iic p) := by
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ gradFlowRange k hflow x₀ :=
    (ordConnected_gradFlowRange hk hflow x₀).out ha.1 hb.1
  have hanti : StrictAntiOn (hccLyapunovCoord k hflow x₀ p) (Set.Icc a b) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
      (f' := fun u ↦ (u - p) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2)
      (fun u hu ↦ (hasDerivAt_hccLyapunovCoord hk hflow hne hp
        (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact (hasDerivAt_hccLyapunovCoord hk hflow hne hp
        (hsub (Ioo_subset_Icc_self hu))).hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hup : u < p := lt_of_lt_of_le hu.2 hb.2
      have hden : 0 < ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne u))
      exact div_neg_of_neg_of_pos (sub_neg.mpr hup) hden
  exact hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- Strict positivity of `hccLyapunovCoord` away from `p` on `gradFlowRange k hflow x₀`. -/
theorem hccLyapunovCoord_pos_of_ne {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p z : ℝ} (hp : p ∈ gradFlowRange k hflow x₀) (hz : z ∈ gradFlowRange k hflow x₀)
    (hzp : z ≠ p) :
    0 < hccLyapunovCoord k hflow x₀ p z := by
  rcases lt_or_gt_of_ne hzp with hlt | hgt
  · have h := strictAntiOn_hccLyapunovCoord_Iic hk hflow hne hp ⟨hz, hlt.le⟩ ⟨hp, le_rfl⟩ hlt
    simpa only [hccLyapunovCoord_self] using h
  · have h := strictMonoOn_hccLyapunovCoord_Ici hk hflow hne hp ⟨hp, le_rfl⟩ ⟨hz, hgt.le⟩ hgt
    simpa only [hccLyapunovCoord_self] using h

/-- Nonnegativity of `hccLyapunovCoord` across `gradFlowRange k hflow x₀`. -/
theorem hccLyapunovCoord_nonneg {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p z : ℝ} (hp : p ∈ gradFlowRange k hflow x₀) (hz : z ∈ gradFlowRange k hflow x₀) :
    0 ≤ hccLyapunovCoord k hflow x₀ p z := by
  rcases eq_or_ne z p with rfl | hne_zp
  · simp
  · exact (hccLyapunovCoord_pos_of_ne hk hflow hne hp hz hne_zp).le

/-- Characterization of strict positivity of `hccLyapunovCoord` on `gradFlowRange`. -/
theorem hccLyapunovCoord_pos_iff {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p z : ℝ} (hp : p ∈ gradFlowRange k hflow x₀) (hz : z ∈ gradFlowRange k hflow x₀) :
    0 < hccLyapunovCoord k hflow x₀ p z ↔ z ≠ p :=
  ⟨fun h heq ↦ by subst heq; simp at h, hccLyapunovCoord_pos_of_ne hk hflow hne hp hz⟩

private lemma exists_closedInterval_sublevel_hccLyapunovCoord {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p₀ : ℝ} (hp : p₀ ∈ gradFlowRange k hflow x₀) (c : ℝ) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ gradFlowRange k hflow x₀ ∧
      {z ∈ gradFlowRange k hflow x₀ | hccLyapunovCoord k hflow x₀ p₀ z ≤ c} ⊆ Set.Icc a b := by
  have hopen := isOpen_gradFlowRange hk hflow hne
  have hord := ordConnected_gradFlowRange hk hflow x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p₀ hp
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hIcc_δ : Set.Icc (p₀ - δ) (p₀ + δ) ⊆ gradFlowRange k hflow x₀ := fun u hu ↦ by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rcases hu with ⟨hu1, hu2⟩
    dsimp only [δ] at hu1 hu2
    exact ⟨by linarith, by linarith⟩
  have hp_lo : p₀ - δ ∈ gradFlowRange k hflow x₀ := hIcc_δ ⟨le_rfl, by linarith⟩
  have hp_hi : p₀ + δ ∈ gradFlowRange k hflow x₀ := hIcc_δ ⟨by linarith, le_rfl⟩
  let C : ℝ := max c 0
  have hC : 0 ≤ C := le_max_right c 0
  let T_lo : ℝ := gradFlowTime k hflow x₀ (p₀ - δ) - C / δ
  let T_hi : ℝ := gradFlowTime k hflow x₀ (p₀ + δ) + C / δ
  have hT_lt : T_lo < T_hi := by
    have hlt_time := strictMonoOn_gradFlowTime hk hflow hne hp_lo hp_hi (by linarith)
    have hdiv : 0 ≤ C / δ := div_nonneg hC hδ.le
    linarith
  let a : ℝ := k (gradFlow k hflow x₀ T_lo)
  let b : ℝ := k (gradFlow k hflow x₀ T_hi)
  have ha_mem : a ∈ gradFlowRange k hflow x₀ := ⟨T_lo, rfl⟩
  have hb_mem : b ∈ gradFlowRange k hflow x₀ := ⟨T_hi, rfl⟩
  have hab : a ≤ b := (strictMono_eval_gradFlow hk hflow hne hT_lt).le
  refine ⟨a, b, hab, hord.out ha_mem hb_mem, fun z ⟨hz, hzc⟩ ↦ ?_⟩
  have hzC : hccLyapunovCoord k hflow x₀ p₀ z ≤ C := hzc.trans (le_max_left c 0)
  have hdiv_nn : 0 ≤ C / δ := div_nonneg hC hδ.le
  constructor
  · rcases le_or_gt (p₀ - δ) z with hge | hlt
    · have h1 : a ≤ p₀ - δ := by
        have hle_t : T_lo ≤ gradFlowTime k hflow x₀ (p₀ - δ) := by dsimp [T_lo]; linarith
        have hm := (strictMono_eval_gradFlow hk hflow hne).monotone hle_t
        rwa [eval_gradFlowTime k hflow x₀ hp_lo] at hm
      exact h1.trans hge
    · have hsub : Set.Icc z (p₀ - δ) ⊆ gradFlowRange k hflow x₀ := hord.out hz hp_lo
      let Ψ : ℝ → ℝ := fun u ↦ hccLyapunovCoord k hflow x₀ p₀ u -
        δ * (gradFlowTime k hflow x₀ (p₀ - δ) - gradFlowTime k hflow x₀ u)
      have hΨ_deriv : ∀ u ∈ Set.Icc z (p₀ - δ),
          HasDerivAt Ψ
            ((u - (p₀ - δ)) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2) u := fun u hu ↦ by
        have hd1 := hasDerivAt_hccLyapunovCoord hk hflow hne hp (hsub hu)
        have hd2 := hasDerivAt_gradFlowTime hk hflow hne (hsub hu)
        have hd3 := ((hd2.const_sub (gradFlowTime k hflow x₀ (p₀ - δ))).const_mul δ)
        refine (hd1.sub hd3).congr_deriv ?_
        have hden : ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne u))
        field_simp [hden]
        ring
      have hanti : AntitoneOn Ψ (Set.Icc z (p₀ - δ)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z (p₀ - δ))
          (f' := fun u ↦ (u - (p₀ - δ)) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2)
          (fun u hu ↦ (hΨ_deriv u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rw [interior_Icc] at hu
          exact (hΨ_deriv u (Ioo_subset_Icc_self hu)).hasDerivWithinAt
        · rw [interior_Icc] at hu
          have hden : 0 < ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne u))
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2.le) hden.le
      have hle_Ψ : Ψ (p₀ - δ) ≤ Ψ z := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      have hΨ_nn : 0 ≤ Ψ (p₀ - δ) := by
        simpa [Ψ] using hccLyapunovCoord_nonneg hk hflow hne hp hp_lo
      have htime_bd : δ * (gradFlowTime k hflow x₀ (p₀ - δ) - gradFlowTime k hflow x₀ z) ≤ C := by
        dsimp only [Ψ] at hle_Ψ
        linarith
      have htime_ge : T_lo ≤ gradFlowTime k hflow x₀ z := by
        dsimp only [T_lo]
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hδ, mul_comm]
        exact htime_bd
      have hm := (strictMono_eval_gradFlow hk hflow hne).monotone htime_ge
      rwa [eval_gradFlowTime k hflow x₀ hz] at hm
  · rcases le_or_gt z (p₀ + δ) with hle | hgt
    · have h1 : p₀ + δ ≤ b := by
        have hle_t : gradFlowTime k hflow x₀ (p₀ + δ) ≤ T_hi := by dsimp [T_hi]; linarith
        have hm := (strictMono_eval_gradFlow hk hflow hne).monotone hle_t
        rwa [eval_gradFlowTime k hflow x₀ hp_hi] at hm
      exact hle.trans h1
    · have hsub : Set.Icc (p₀ + δ) z ⊆ gradFlowRange k hflow x₀ := hord.out hp_hi hz
      let Φ : ℝ → ℝ := fun u ↦ hccLyapunovCoord k hflow x₀ p₀ u -
        δ * (gradFlowTime k hflow x₀ u - gradFlowTime k hflow x₀ (p₀ + δ))
      have hΦ_deriv : ∀ u ∈ Set.Icc (p₀ + δ) z,
          HasDerivAt Φ
            ((u - (p₀ + δ)) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2) u := fun u hu ↦ by
        have hd1 := hasDerivAt_hccLyapunovCoord hk hflow hne hp (hsub hu)
        have hd2 := hasDerivAt_gradFlowTime hk hflow hne (hsub hu)
        have hd3 := ((hd2.sub_const (gradFlowTime k hflow x₀ (p₀ + δ))).const_mul δ)
        refine (hd1.sub hd3).congr_deriv ?_
        have hden : ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne u))
        field_simp [hden]
        ring
      have hmono : MonotoneOn Φ (Set.Icc (p₀ + δ) z) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (p₀ + δ) z)
          (f' := fun u ↦ (u - (p₀ + δ)) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2)
          (fun u hu ↦ (hΦ_deriv u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ ?_) (fun u hu ↦ ?_)
        · rw [interior_Icc] at hu
          exact (hΦ_deriv u (Ioo_subset_Icc_self hu)).hasDerivWithinAt
        · rw [interior_Icc] at hu
          have hden : 0 < ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne u))
          exact div_nonneg (sub_nonneg.mpr hu.1.le) hden.le
      have hle_Φ : Φ (p₀ + δ) ≤ Φ z := hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
      have hΦ_nn : 0 ≤ Φ (p₀ + δ) := by
        simpa [Φ] using hccLyapunovCoord_nonneg hk hflow hne hp hp_hi
      have htime_bd : δ * (gradFlowTime k hflow x₀ z - gradFlowTime k hflow x₀ (p₀ + δ)) ≤ C := by
        dsimp only [Φ] at hle_Φ
        linarith
      have htime_le : gradFlowTime k hflow x₀ z ≤ T_hi := by
        dsimp only [T_hi]
        rw [← sub_le_iff_le_add', le_div_iff₀ hδ, mul_comm]
        exact htime_bd
      have hm := (strictMono_eval_gradFlow hk hflow hne).monotone htime_le
      rwa [eval_gradFlowTime k hflow x₀ hz] at hm

end CoordLyapunov

/-! ### 2. Full Operator-Space Lyapunov Function and Directional Derivative -/

section FullLyapunov

variable {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}

/-- Full operator-space Lyapunov potential `H(x, y)` (`\label{eq:lyuapunov-hamiltonian}`). -/
noncomputable def hccLyapunov (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∑ i : Fin N, hccLyapunovCoord (G.f i) (hf i) (θ₀ i) (p i) (xy.1 i)) +
    (∑ j : Fin M, hccLyapunovCoord (G.g j) (hg j) (φ₀ j) (q j) (xy.2 j))

/-- Defining equality for `hccLyapunov`. -/
theorem hccLyapunov_def (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    hccLyapunov G hf hg θ₀ φ₀ p q xy =
      (∑ i : Fin N, hccLyapunovCoord (G.f i) (hf i) (θ₀ i) (p i) (xy.1 i)) +
        (∑ j : Fin M, hccLyapunovCoord (G.g j) (hg j) (φ₀ j) (q j) (xy.2 j)) := by
  unfold hccLyapunov
  rfl

/-- Evaluation formula for `hccLyapunov`. -/
theorem hccLyapunov_apply (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    hccLyapunov G hf hg θ₀ φ₀ p q xy =
      (∑ i : Fin N, hccLyapunovCoord (G.f i) (hf i) (θ₀ i) (p i) (xy.1 i)) +
        (∑ j : Fin M, hccLyapunovCoord (G.g j) (hg j) (φ₀ j) (q j) (xy.2 j)) := by
  unfold hccLyapunov
  rfl

/-- `hccLyapunov` vanishes at `(p, q)`. -/
@[simp, grind =]
theorem hccLyapunov_self (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M)) :
    hccLyapunov G hf hg θ₀ φ₀ p q (p, q) = 0 := by
  simp [hccLyapunov_def]

/-- Explicit Fréchet derivative of `hccLyapunov` on `G.transformedDomain`. -/
noncomputable def hccLyapunovFDeriv (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) →L[ℝ] ℝ :=
  (∑ i : Fin N, ((xy.1 i - p i) /
      ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (xy.1 i))‖ ^ 2) •
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))))) +
  (∑ j : Fin M, ((xy.2 j - q j) /
      ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (xy.2 j))‖ ^ 2) •
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M)))))

/-- Defining equality for `hccLyapunovFDeriv`. -/
theorem hccLyapunovFDeriv_def (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    hccLyapunovFDeriv G hf hg θ₀ φ₀ p q xy =
      (∑ i : Fin N, ((xy.1 i - p i) /
          ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (xy.1 i))‖ ^ 2) •
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))))) +
      (∑ j : Fin M, ((xy.2 j - q j) /
          ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (xy.2 j))‖ ^ 2) •
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))))) := by
  unfold hccLyapunovFDeriv
  rfl

/-- Action of `hccLyapunovFDeriv` on a tangent pair `v`. -/
@[simp, grind =]
theorem hccLyapunovFDeriv_apply (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i))
    (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (xy v : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    hccLyapunovFDeriv G hf hg θ₀ φ₀ p q xy v =
      (∑ i : Fin N, ((xy.1 i - p i) /
          ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (xy.1 i))‖ ^ 2) * v.1 i) +
      (∑ j : Fin M, ((xy.2 j - q j) /
          ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (xy.2 j))‖ ^ 2) * v.2 j) := by
  simp [hccLyapunovFDeriv_def]

/-- Fréchet derivative of `hccLyapunov` at every `xy ∈ G.transformedDomain` under `IsSafeInit`. -/
theorem hasFDerivAt_hccLyapunov {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    {xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hxy : xy ∈ G.transformedDomain hf hg θ₀ φ₀) :
    HasFDerivAt (hccLyapunov G hf hg θ₀ φ₀ p q)
      (hccLyapunovFDeriv G hf hg θ₀ φ₀ p q xy) xy := by
  obtain ⟨hne_f, hne_g, hp, hq⟩ := isSafeInit_iff.mp hsafe
  obtain ⟨hx, hy⟩ := (G.mem_transformedDomain_iff hf hg).mp hxy
  rw [funext (hccLyapunov_def G hf hg θ₀ φ₀ p q), hccLyapunovFDeriv_def]
  refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).add (HasFDerivAt.fun_sum fun j _ ↦ ?_)
  · let πi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M)))
    have hd := (hasDerivAt_hccLyapunovCoord (G.fContDiff i) (hf i) (hne_f i) (hp i)
      (hx i)).hasFDerivAt.comp xy πi.hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [πi, mul_comm]
  · let πj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M)))
    have hd := (hasDerivAt_hccLyapunovCoord (G.gContDiff j) (hg j) (hne_g j) (hq j)
      (hy j)).hasFDerivAt.comp xy πj.hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [πj, mul_comm]

/-- `fderiv ℝ (hccLyapunov ...)` agrees with `hccLyapunovFDeriv` on `G.transformedDomain`. -/
theorem fderiv_hccLyapunov {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    {xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hxy : xy ∈ G.transformedDomain hf hg θ₀ φ₀) :
    fderiv ℝ (hccLyapunov G hf hg θ₀ φ₀ p q) xy =
      hccLyapunovFDeriv G hf hg θ₀ φ₀ p q xy :=
  (hasFDerivAt_hccLyapunov hsafe hxy).fderiv

/-- `hccLyapunov` is `C¹` on `G.transformedDomain` under `IsSafeInit`. -/
theorem contDiffOn_hccLyapunov {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q) :
    ContDiffOn ℝ 1 (hccLyapunov G hf hg θ₀ φ₀ p q) (G.transformedDomain hf hg θ₀ φ₀) := by
  obtain ⟨hne_f, hne_g, hp, hq⟩ := isSafeInit_iff.mp hsafe
  rw [funext (hccLyapunov_def G hf hg θ₀ φ₀ p q)]
  refine (ContDiffOn.sum fun i _ ↦ ?_).add (ContDiffOn.sum fun j _ ↦ ?_)
  · have hπ : ContDiffOn ℝ 1
        (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ xy.1 i)
        (G.transformedDomain hf hg θ₀ φ₀) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).contDiff.comp contDiff_fst).contDiffOn
    exact (contDiffOn_hccLyapunovCoord (G.fContDiff i) (hf i) (hne_f i) (hp i)).comp hπ
      fun xy hxy ↦ ((G.mem_transformedDomain_iff hf hg).mp hxy).1 i
  · have hπ : ContDiffOn ℝ 1
        (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ xy.2 j)
        (G.transformedDomain hf hg θ₀ φ₀) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).contDiff.comp contDiff_snd).contDiffOn
    exact (contDiffOn_hccLyapunovCoord (G.gContDiff j) (hg j) (hne_g j) (hq j)).comp hπ
      fun xy hxy ↦ ((G.mem_transformedDomain_iff hf hg).mp hxy).2 j

/-- Nonnegativity of `hccLyapunov` across `G.transformedDomain` under `IsSafeInit`. -/
theorem hccLyapunov_nonneg {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    {xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hxy : xy ∈ G.transformedDomain hf hg θ₀ φ₀) :
    0 ≤ hccLyapunov G hf hg θ₀ φ₀ p q xy := by
  obtain ⟨hne_f, hne_g, hp, hq⟩ := isSafeInit_iff.mp hsafe
  obtain ⟨hx, hy⟩ := (G.mem_transformedDomain_iff hf hg).mp hxy
  rw [hccLyapunov_def]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦
      hccLyapunovCoord_nonneg (G.fContDiff i) (hf i) (hne_f i) (hp i) (hx i))
    (Finset.sum_nonneg fun j _ ↦
      hccLyapunovCoord_nonneg (G.gContDiff j) (hg j) (hne_g j) (hq j) (hy j))

/-- Strict positivity of `hccLyapunov` away from `(p, q)` on `G.transformedDomain`. -/
theorem hccLyapunov_pos_of_ne {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    {xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hxy : xy ∈ G.transformedDomain hf hg θ₀ φ₀) (hne : xy ≠ (p, q)) :
    0 < hccLyapunov G hf hg θ₀ φ₀ p q xy := by
  obtain ⟨hne_f, hne_g, hp, hq⟩ := isSafeInit_iff.mp hsafe
  obtain ⟨hx, hy⟩ := (G.mem_transformedDomain_iff hf hg).mp hxy
  rw [hccLyapunov_def]
  have hsum_f_nn : 0 ≤ ∑ i : Fin N, hccLyapunovCoord (G.f i) (hf i) (θ₀ i) (p i) (xy.1 i) :=
    Finset.sum_nonneg fun i _ ↦
      hccLyapunovCoord_nonneg (G.fContDiff i) (hf i) (hne_f i) (hp i) (hx i)
  have hsum_g_nn : 0 ≤ ∑ j : Fin M, hccLyapunovCoord (G.g j) (hg j) (φ₀ j) (q j) (xy.2 j) :=
    Finset.sum_nonneg fun j _ ↦
      hccLyapunovCoord_nonneg (G.gContDiff j) (hg j) (hne_g j) (hq j) (hy j)
  by_cases h1 : xy.1 ≠ p
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, xy.1 i₀ ≠ p i₀ := by
      by_contra hall
      push Not at hall
      exact h1 (by ext i; exact hall i)
    have hpos := hccLyapunovCoord_pos_of_ne (G.fContDiff i₀) (hf i₀) (hne_f i₀) (hp i₀)
      (hx i₀) hi₀
    have hle := Finset.single_le_sum
      (fun i _ ↦ hccLyapunovCoord_nonneg (G.fContDiff i) (hf i) (hne_f i) (hp i) (hx i))
      (Finset.mem_univ i₀)
    linarith
  · push Not at h1
    have h2 : xy.2 ≠ q := fun h2 ↦ hne (Prod.ext h1 h2)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin M, xy.2 j₀ ≠ q j₀ := by
      by_contra hall
      push Not at hall
      exact h2 (by ext j; exact hall j)
    have hpos := hccLyapunovCoord_pos_of_ne (G.gContDiff j₀) (hg j₀) (hne_g j₀) (hq j₀)
      (hy j₀) hj₀
    have hle := Finset.single_le_sum
      (fun j _ ↦ hccLyapunovCoord_nonneg (G.gContDiff j) (hg j) (hne_g j) (hq j) (hy j))
      (Finset.mem_univ j₀)
    linarith

/-- Exact directional derivative identity of `hccLyapunov` along `G.transformedVec`
(`appendix/convex.tex:30-33`). -/
theorem hccLyapunovFDeriv_transformedVec {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    hccLyapunovFDeriv G hf hg θ₀ φ₀ p q xy (G.transformedVec hf hg θ₀ φ₀ xy) =
      -⟪xy.1 - p, gradient (fun u ↦ G.L u xy.2) xy.1⟫_ℝ +
        ⟪xy.2 - q, gradient (fun v ↦ G.L xy.1 v) xy.2⟫_ℝ := by
  obtain ⟨hne_f, hne_g, -, -⟩ := isSafeInit_iff.mp hsafe
  rw [hccLyapunovFDeriv_apply, G.transformedVec_apply, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [G.transformedMinVec_apply, partialMin_apply, PiLp.sub_apply]
    have hnorm : ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (xy.1 i))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr
        (gradient_reparamMap_ne_zero (G.fContDiff i) (hf i) (hne_f i) (xy.1 i))
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp [hnorm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [G.transformedMaxVec_apply, partialMax_apply, PiLp.sub_apply]
    have hnorm : ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (xy.2 j))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr
        (gradient_reparamMap_ne_zero (G.gContDiff j) (hg j) (hne_g j) (xy.2 j))
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp [hnorm]

/-- First-order convex-concave upper bound on the directional derivative of `hccLyapunov`
(`appendix/convex.tex:36-42`). -/
theorem hccLyapunovFDeriv_transformedVec_le {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    hccLyapunovFDeriv G hf hg θ₀ φ₀ p q xy (G.transformedVec hf hg θ₀ φ₀ xy) ≤
      (G.L p xy.2 - G.L p q) + (G.L p q - G.L xy.1 q) := by
  rw [hccLyapunovFDeriv_transformedVec hsafe xy]
  obtain ⟨hconv, hconc⟩ := isConvexConcave_iff.mp G.LConvexConcave
  have hdiff_u : ∀ u : EuclideanSpace ℝ (Fin N),
      HasGradientAt (fun u' ↦ G.L u' xy.2) (gradient (fun u' ↦ G.L u' xy.2) u) u := fun u ↦
    (((G.LContDiff.differentiable (by decide)).differentiableAt).comp u
      (differentiableAt_id.prodMk (differentiableAt_const xy.2))).hasGradientAt
  have hdiff_v : ∀ v : EuclideanSpace ℝ (Fin M),
      HasGradientAt (fun v' ↦ G.L xy.1 v') (gradient (fun v' ↦ G.L xy.1 v') v) v := fun v ↦
    (((G.LContDiff.differentiable (by decide)).differentiableAt).comp v
      ((differentiableAt_const xy.1).prodMk differentiableAt_id)).hasGradientAt
  have h1 := (convexOn_iff_tangent_le convex_univ fun u _ ↦ hdiff_u u).mp (hconv xy.2)
    xy.1 (mem_univ _) p (mem_univ _)
  have h2 := (concaveOn_iff_tangent_le convex_univ fun v _ ↦ hdiff_v v).mp (hconc xy.1)
    xy.2 (mem_univ _) q (mem_univ _)
  have hin1 : ⟪gradient (fun u ↦ G.L u xy.2) xy.1, p - xy.1⟫_ℝ =
      -⟪xy.1 - p, gradient (fun u ↦ G.L u xy.2) xy.1⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub xy.1 p, inner_neg_left]
  have hin2 : ⟪gradient (fun v ↦ G.L xy.1 v) xy.2, q - xy.2⟫_ℝ =
      -⟪xy.2 - q, gradient (fun v ↦ G.L xy.1 v) xy.2⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub xy.2 q, inner_neg_left]
  linarith

/-- Nonpositivity of the directional derivative of `hccLyapunov` along `G.transformedVec`
when `(p, q) ∈ vonNeumannSolutions G.L` (`appendix/convex.tex:42-45`). -/
theorem hccLyapunovFDeriv_transformedVec_nonpos {G : HiddenGame N M n₁ m₁}
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions G.L)
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    hccLyapunovFDeriv G hf hg θ₀ φ₀ p q xy (G.transformedVec hf hg θ₀ φ₀ xy) ≤ 0 := by
  have hle := hccLyapunovFDeriv_transformedVec_le hsafe xy
  obtain ⟨hs1, hs2⟩ := (mem_vonNeumannSolutions_iff.mp hpq) xy.1 xy.2
  linarith

end FullLyapunov

/-! ### 3. Lyapunov Monotonicity, Sublevel Compactness, and Global Existence -/

section LyapunovMonotonicityAndTrapping

variable {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}

/-- **Lyapunov Monotonicity Lemma (`\label{lemma:lyapunov-function}`, general interval form)**:
along any solution `γ` of `G.transformedVec` in `G.transformedDomain` on an order-connected
interval `J`, `t ↦ hccLyapunov G hf hg θ₀ φ₀ p q (γ t)` has nonpositive derivative within `J`
and is antitone on `J`. -/
theorem lemma_lyapunov_function_on (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions G.L)
    {J : Set ℝ} (hJ : J.OrdConnected)
    {γ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hmem : ∀ t ∈ J, γ t ∈ G.transformedDomain hf hg θ₀ φ₀)
    (hsol : ∀ t ∈ J, HasDerivWithinAt γ (G.transformedVec hf hg θ₀ φ₀ (γ t)) J t) :
    (∀ t ∈ J, HasDerivWithinAt (fun s ↦ hccLyapunov G hf hg θ₀ φ₀ p q (γ s))
      (hccLyapunovFDeriv G hf hg θ₀ φ₀ p q (γ t) (G.transformedVec hf hg θ₀ φ₀ (γ t))) J t) ∧
    (∀ t ∈ J,
      hccLyapunovFDeriv G hf hg θ₀ φ₀ p q (γ t) (G.transformedVec hf hg θ₀ φ₀ (γ t)) ≤ 0) ∧
    AntitoneOn (fun s ↦ hccLyapunov G hf hg θ₀ φ₀ p q (γ s)) J := by
  have hd : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ hccLyapunov G hf hg θ₀ φ₀ p q (γ s))
      (hccLyapunovFDeriv G hf hg θ₀ φ₀ p q (γ t) (G.transformedVec hf hg θ₀ φ₀ (γ t))) J t :=
    fun t ht ↦ (hasFDerivAt_hccLyapunov hsafe (hmem t ht)).comp_hasDerivWithinAt t (hsol t ht)
  have hnp : ∀ t ∈ J,
      hccLyapunovFDeriv G hf hg θ₀ φ₀ p q (γ t) (G.transformedVec hf hg θ₀ φ₀ (γ t)) ≤ 0 :=
    fun t _ ↦ hccLyapunovFDeriv_transformedVec_nonpos hsafe hpq (γ t)
  refine ⟨hd, hnp, fun a ha b hb hab ↦ ?_⟩
  have hsub : Set.Icc a b ⊆ J := hJ.out ha hb
  have hanti : AntitoneOn (fun s ↦ hccLyapunov G hf hg θ₀ φ₀ p q (γ s)) (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun s hs ↦ ((hd s (hsub hs)).mono hsub).continuousWithinAt)
      (fun s hs ↦ (hd s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
      (fun s hs ↦ hnp s (hsub (interior_subset hs)))
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Lyapunov Monotonicity Lemma (`\label{lemma:lyapunov-function}`)**: along any global forward
ODE solution `γ` of `G.transformedVec` in `G.transformedDomain`, `hccLyapunov ∘ γ` has nonpositive
right-derivative on `[0, ∞)` and is `AntitoneOn` on `[0, ∞)`. -/
theorem lemma_lyapunov_function (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions G.L)
    {xy₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    {γ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hγ : ODE.IsGlobalForwardODESol (G.transformedVec hf hg θ₀ φ₀)
      (G.transformedDomain hf hg θ₀ φ₀) xy₀ γ) :
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ hccLyapunov G hf hg θ₀ φ₀ p q (γ s))
      (hccLyapunovFDeriv G hf hg θ₀ φ₀ p q (γ t) (G.transformedVec hf hg θ₀ φ₀ (γ t)))
      (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      hccLyapunovFDeriv G hf hg θ₀ φ₀ p q (γ t) (G.transformedVec hf hg θ₀ φ₀ (γ t)) ≤ 0) ∧
    AntitoneOn (fun s ↦ hccLyapunov G hf hg θ₀ φ₀ p q (γ s)) (Set.Ici 0) :=
  lemma_lyapunov_function_on G hsafe hpq ordConnected_Ici
    (fun _ ht ↦ hγ.mem_domain ht) (fun _ ht ↦ hγ.hasDerivWithinAt ht)

/-- **Sublevel Compactness and Interior Claim (`\label{claim:omega:interior}`)**: under
`IsSafeInit G hf hg θ₀ φ₀ p q`, every sublevel set
`Ω = {xy ∈ G.transformedDomain hf hg θ₀ φ₀ | hccLyapunov G hf hg θ₀ φ₀ p q xy ≤ c}` is compact and
contained in `interior (G.transformedDomain hf hg θ₀ φ₀)`. -/
theorem claim_omega_interior (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q) (c : ℝ) :
    let Ω := {xy ∈ G.transformedDomain hf hg θ₀ φ₀ | hccLyapunov G hf hg θ₀ φ₀ p q xy ≤ c}
    IsCompact Ω ∧ Ω ⊆ interior (G.transformedDomain hf hg θ₀ φ₀) := by
  intro Ω
  obtain ⟨hne_f, hne_g, hp, hq⟩ := isSafeInit_iff.mp hsafe
  let D := G.transformedDomain hf hg θ₀ φ₀
  have hD_open : IsOpen D := G.isOpen_transformedDomain hf hg hne_f hne_g
  have hint_sub : Ω ⊆ interior D := by
    rw [hD_open.interior_eq]
    exact fun _ hxy ↦ hxy.1
  choose aF bF habF hsubF hbdF using fun i ↦
    exists_closedInterval_sublevel_hccLyapunovCoord (G.fContDiff i) (hf i) (hne_f i) (hp i) c
  choose aG bG habG hsubG hbdG using fun j ↦
    exists_closedInterval_sublevel_hccLyapunovCoord (G.gContDiff j) (hg j) (hne_g j) (hq j) c
  let K_raw : Set ((Fin N → ℝ) × (Fin M → ℝ)) :=
    (Set.univ.pi fun i ↦ Set.Icc (aF i) (bF i)) ×ˢ
      (Set.univ.pi fun j ↦ Set.Icc (aG j) (bG j))
  have hK_raw_comp : IsCompact K_raw :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let emb : (Fin N → ℝ) × (Fin M → ℝ) → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) :=
    fun pq ↦ (WithLp.toLp 2 pq.1, WithLp.toLp 2 pq.2)
  have hemb_cont : Continuous emb :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).comp continuous_snd)
  let Box := emb '' K_raw
  have hBox_comp : IsCompact Box := hK_raw_comp.image hemb_cont
  have hBox_sub_D : Box ⊆ D := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact (G.mem_transformedDomain_iff hf hg).mpr
      ⟨fun i ↦ hsubF i (hu i trivial), fun j ↦ hsubG j (hv j trivial)⟩
  have hΩ_sub_Box : Ω ⊆ Box := by
    intro xy ⟨hxyD, hxyc⟩
    obtain ⟨hx, hy⟩ := (G.mem_transformedDomain_iff hf hg).mp hxyD
    rw [hccLyapunov_def] at hxyc
    have hsum_f_nn : 0 ≤ ∑ i : Fin N, hccLyapunovCoord (G.f i) (hf i) (θ₀ i) (p i) (xy.1 i) :=
      Finset.sum_nonneg fun i _ ↦
        hccLyapunovCoord_nonneg (G.fContDiff i) (hf i) (hne_f i) (hp i) (hx i)
    have hsum_g_nn : 0 ≤ ∑ j : Fin M, hccLyapunovCoord (G.g j) (hg j) (φ₀ j) (q j) (xy.2 j) :=
      Finset.sum_nonneg fun j _ ↦
        hccLyapunovCoord_nonneg (G.gContDiff j) (hg j) (hne_g j) (hq j) (hy j)
    refine ⟨(xy.1.ofLp, xy.2.ofLp), ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩, rfl⟩
    · refine hbdF i ⟨hx i, ?_⟩
      have hle := Finset.single_le_sum
        (fun k _ ↦ hccLyapunovCoord_nonneg (G.fContDiff k) (hf k) (hne_f k) (hp k) (hx k))
        (Finset.mem_univ i)
      linarith
    · refine hbdG j ⟨hy j, ?_⟩
      have hle := Finset.single_le_sum
        (fun k _ ↦ hccLyapunovCoord_nonneg (G.gContDiff k) (hg k) (hne_g k) (hq k) (hy k))
        (Finset.mem_univ j)
      linarith
  have hΩ_eq : Ω = {xy ∈ Box | hccLyapunov G hf hg θ₀ φ₀ p q xy ≤ c} :=
    Subset.antisymm (fun xy hxy ↦ ⟨hΩ_sub_Box hxy, hxy.2⟩)
      (fun xy ⟨hxyB, hxyc⟩ ↦ ⟨hBox_sub_D hxyB, hxyc⟩)
  have hcont_Box : ContinuousOn (hccLyapunov G hf hg θ₀ φ₀ p q) Box :=
    (contDiffOn_hccLyapunov hsafe).continuousOn.mono hBox_sub_D
  have hΩ_closed : IsClosed Ω := by
    rw [hΩ_eq]
    exact hcont_Box.preimage_isClosed_of_isClosed hBox_comp.isClosed isClosed_Iic
  exact ⟨hBox_comp.of_isClosed_subset hΩ_closed hΩ_sub_Box, hint_sub⟩

/-- Every Lyapunov sublevel set is a compact trapping set for `G.transformedVec` when
`(p, q) ∈ vonNeumannSolutions G.L`. -/
theorem isCompactTrapping_hccLyapunov_sublevel (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions G.L) (c : ℝ) :
    IsCompactTrapping (G.transformedVec hf hg θ₀ φ₀) (G.transformedDomain hf hg θ₀ φ₀)
      {xy ∈ G.transformedDomain hf hg θ₀ φ₀ | hccLyapunov G hf hg θ₀ φ₀ p q xy ≤ c} :=
  isCompactTrapping_iff.mpr ⟨(claim_omega_interior G hsafe c).1,
    isForwardInvariant_sublevel_of_hasFDerivAt
      (fun _ hxy ↦ hasFDerivAt_hccLyapunov hsafe hxy)
      (fun xy _ ↦ hccLyapunovFDeriv_transformedVec_nonpos hsafe hpq xy) c⟩

/-- **Global Forward `[0, ∞)` Existence and Uniqueness for `G.transformedVec`** from any initial
state `xy₀ ∈ G.transformedDomain` when `(θ₀, φ₀)` is safe for `(p, q) ∈ vonNeumannSolutions G.L`. -/
theorem existsUnique_globalForwardODESol_transformedVec (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions G.L)
    {xy₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hxy₀ : xy₀ ∈ G.transformedDomain hf hg θ₀ φ₀) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M),
      ODE.IsGlobalForwardODESol (G.transformedVec hf hg θ₀ φ₀)
        (G.transformedDomain hf hg θ₀ φ₀) xy₀ γ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        γ t ∈ {xy ∈ G.transformedDomain hf hg θ₀ φ₀ |
          hccLyapunov G hf hg θ₀ φ₀ p q xy ≤ hccLyapunov G hf hg θ₀ φ₀ p q xy₀}) ∧
      ∀ η : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M),
        ODE.IsGlobalForwardODESol (G.transformedVec hf hg θ₀ φ₀)
          (G.transformedDomain hf hg θ₀ φ₀) xy₀ η →
        Set.EqOn η γ (Set.Ici 0) := by
  obtain ⟨hne_f, hne_g, -, -⟩ := isSafeInit_iff.mp hsafe
  have hD_open := G.isOpen_transformedDomain hf hg hne_f hne_g
  have hv_lip := locallyLipschitzOn_of_contDiffOn_isOpen hD_open (G.contDiffOn_transformedVec hf hg)
  have htrap := isCompactTrapping_hccLyapunov_sublevel G hsafe hpq
    (hccLyapunov G hf hg θ₀ φ₀ p q xy₀)
  exact htrap.existsUnique_globalForwardODESol hD_open hv_lip ⟨hxy₀, le_rfl⟩

/-- **Global Forward `[0, ∞)` Existence and Uniqueness for Parameter-Space GDA (`G.gdaVec`)** from
any safe initialization `(θ₀, φ₀)` for `(p, q) ∈ vonNeumannSolutions G.L`. -/
theorem existsUnique_globalForwardODESol_gdaVec (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions G.L) :
    ∃ η : ℝ → MinParam n₁ × MaxParam m₁,
      ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) η ∧
      ∀ ζ : ℝ → MinParam n₁ × MaxParam m₁,
        ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) ζ →
        Set.EqOn ζ η (Set.Ici 0) := by
  obtain ⟨hne_f, hne_g, -, -⟩ := isSafeInit_iff.mp hsafe
  have hxy₀ : (G.evalMin θ₀, G.evalMax φ₀) ∈ G.transformedDomain hf hg θ₀ φ₀ :=
    (G.mem_transformedDomain_iff hf hg).mpr
      ⟨fun i ↦ mem_gradFlowRange_self (G.f i) (hf i) (θ₀ i),
       fun j ↦ mem_gradFlowRange_self (G.g j) (hg j) (φ₀ j)⟩
  obtain ⟨γ, hγ, -, -⟩ := existsUnique_globalForwardODESol_transformedVec G hsafe hpq hxy₀
  let ηMin : ℝ → MinParam n₁ := fun t ↦
    WithLp.toLp 2 (fun i ↦ reparamMap (G.f i) (hf i) (θ₀ i) ((γ t).1 i))
  let ηMax : ℝ → MaxParam m₁ := fun t ↦
    WithLp.toLp 2 (fun j ↦ reparamMap (G.g j) (hg j) (φ₀ j) ((γ t).2 j))
  let η : ℝ → MinParam n₁ × MaxParam m₁ := fun t ↦ (ηMin t, ηMax t)
  have hη0 : η 0 = (θ₀, φ₀) := by
    ext i k
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ z.1 i)
        hγ.apply_zero
      dsimp only [η, ηMin] at h0 ⊢
      rw [PiLp.toLp_apply, h0, G.evalMin_apply]
      have hrep := reparamMap_apply_eval (G.fContDiff i) (hf i) (θ₀ i) 0
      rw [gradFlow_zero] at hrep
      exact congrArg (fun v ↦ v k) hrep
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ z.2 i)
        hγ.apply_zero
      dsimp only [η, ηMax] at h0 ⊢
      rw [PiLp.toLp_apply, h0, G.evalMax_apply]
      have hrep := reparamMap_apply_eval (G.gContDiff i) (hg i) (φ₀ i) 0
      rw [gradFlow_zero] at hrep
      exact congrArg (fun v ↦ v k) hrep
  have hevMin : ∀ t : ℝ, 0 ≤ t → G.evalMin (ηMin t) = (γ t).1 := fun t ht ↦ by
    have hmem := ((G.mem_transformedDomain_iff hf hg).mp (hγ.mem_domain ht)).1
    ext i
    rw [G.evalMin_apply]
    exact eval_reparamMap (G.f i) (hf i) (θ₀ i) (hmem i)
  have hevMax : ∀ t : ℝ, 0 ≤ t → G.evalMax (ηMax t) = (γ t).2 := fun t ht ↦ by
    have hmem := ((G.mem_transformedDomain_iff hf hg).mp (hγ.mem_domain ht)).2
    ext j
    rw [G.evalMax_apply]
    exact eval_reparamMap (G.g j) (hg j) (φ₀ j) (hmem j)
  have hη_sol : ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) η := by
    refine ODE.isGlobalForwardODESol_iff.mpr ⟨hη0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    obtain ⟨hmem_f, hmem_g⟩ := (G.mem_transformedDomain_iff hf hg).mp (hγ.mem_domain ht)
    have hγd := hγ.hasDerivWithinAt ht
    have hγ_fst : ∀ i : Fin N,
        HasDerivWithinAt (fun u ↦ (γ u).1 i)
          (G.transformedMinVec hf θ₀ (γ t).1 (γ t).2 i) (Set.Ici 0) t :=
      hasDerivWithinAt_piLp_iff.mp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivWithinAt t hγd)
    have hγ_snd : ∀ j : Fin M,
        HasDerivWithinAt (fun u ↦ (γ u).2 j)
          (G.transformedMaxVec hg φ₀ (γ t).1 (γ t).2 j) (Set.Ici 0) t :=
      hasDerivWithinAt_piLp_iff.mp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivWithinAt t hγd)
    refine G.hasDerivWithinAt_gdaVec_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hrep_d := hasDerivAt_reparamMap (G.fContDiff i) (hf i) (hne_f i) (hmem_f i)
      have hcomp := hrep_d.scomp_hasDerivWithinAt t (hγ_fst i)
      refine hcomp.congr_deriv ?_
      rw [G.gdaMinVec_apply, hevMin t ht, hevMax t ht, G.transformedMinVec_apply]
      have hnorm : ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) ((γ t).1 i))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr
          (gradient_reparamMap_ne_zero (G.fContDiff i) (hf i) (hne_f i) ((γ t).1 i))
      rw [smul_smul]
      congr 1
      field_simp [hnorm]
    · have hrep_d := hasDerivAt_reparamMap (G.gContDiff j) (hg j) (hne_g j) (hmem_g j)
      have hcomp := hrep_d.scomp_hasDerivWithinAt t (hγ_snd j)
      refine hcomp.congr_deriv ?_
      rw [G.gdaMaxVec_apply, hevMin t ht, hevMax t ht, G.transformedMaxVec_apply]
      have hnorm : ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) ((γ t).2 j))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr
          (gradient_reparamMap_ne_zero (G.gContDiff j) (hg j) (hne_g j) ((γ t).2 j))
      rw [smul_smul]
      congr 1
      field_simp [hnorm]
  exact ⟨η, hη_sol, fun ζ hζ ↦
    ODE.eqOn_Ici_of_locallyLipschitzOn (G.locallyLipschitzOn_gdaVec Set.univ) hζ hη_sol⟩

end LyapunovMonotonicityAndTrapping

/-! ### 4. Stability of Transformed, Sigmoid-Hidden, and Non-Hidden Games -/

section StabilityTheorems

/-- Every von Neumann solution `(p, q)` of `G.L` is a fixed point of `G.transformedVec`. -/
theorem isFixedPoint_transformedVec_of_mem_vonNeumannSolutions
    {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i)) (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (θ₀ : MinParam n₁) (φ₀ : MaxParam m₁)
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions G.L) :
    IsFixedPoint (G.transformedVec hf hg θ₀ φ₀) (p, q) := by
  have hdiff_p : DifferentiableAt ℝ (fun x ↦ G.L x q) p :=
    ((G.LContDiff.differentiable (by decide)).differentiableAt).comp p
      (differentiableAt_id.prodMk (differentiableAt_const q))
  have hdiff_q : DifferentiableAt ℝ (fun y ↦ G.L p y) q :=
    ((G.LContDiff.differentiable (by decide)).differentiableAt).comp q
      ((differentiableAt_const p).prodMk differentiableAt_id)
  obtain ⟨hgrad_p, hgrad_q⟩ :=
    (mem_vonNeumannSolutions_iff_gradient_eq_zero G.LConvexConcave hdiff_p hdiff_q).mp hpq
  rw [isFixedPoint_iff, G.transformedVec_apply]
  ext i
  · simp [partialMin_apply, hgrad_p]
  · simp [partialMax_apply, hgrad_q]

/-- **Transformed Operator-Space Stability Theorem (`\label{th:conv-conc-transformed}`)**: if
`(θ₀, φ₀)` is safe for `(p, q) ∈ vonNeumannSolutions G.L`, then `(p, q)` is Lyapunov stable for
`G.transformedVec` on `G.transformedDomain`. -/
theorem th_conv_conc_transformed {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions G.L) :
    IsLyapunovStable (G.transformedVec hf hg θ₀ φ₀) (G.transformedDomain hf hg θ₀ φ₀) (p, q) := by
  obtain ⟨hne_f, hne_g, -, -⟩ := isSafeInit_iff.mp hsafe
  exact lyapunov_stable_of_contDiffOn
    (G.isOpen_transformedDomain hf hg hne_f hne_g)
    hsafe.mem_transformedDomain
    (G.contDiffOn_transformedVec hf hg)
    (isFixedPoint_transformedVec_of_mem_vonNeumannSolutions G hf hg θ₀ φ₀ hpq)
    (fun _ hxy ↦ hasFDerivAt_hccLyapunov hsafe hxy)
    (hccLyapunov_self G hf hg θ₀ φ₀ p q)
    (fun _ hxy hne ↦ hccLyapunov_pos_of_ne hsafe hxy hne)
    (fun xy _ ↦ hccLyapunovFDeriv_transformedVec_nonpos hsafe hpq xy)

/-- Coordinatewise inverse sigmoid (`logit`) parameter map `F⁻¹(p)` into 1D parameter blocks
`MinParam (fun _ : Fin N ↦ 1)`. -/
noncomputable def logitParam {N : ℕ} (p : EuclideanSpace ℝ (Fin N)) :
    MinParam (fun _ : Fin N ↦ 1) :=
  WithLp.toLp 2 (fun i ↦ EuclideanSpace.single 0 (logit (p i)))

/-- Defining equality for `logitParam`. -/
theorem logitParam_def {N : ℕ} (p : EuclideanSpace ℝ (Fin N)) :
    logitParam p = WithLp.toLp 2 (fun i ↦ EuclideanSpace.single 0 (logit (p i))) := by
  unfold logitParam
  rfl

/-- Blockwise evaluation of `logitParam`. -/
@[simp, grind =]
theorem logitParam_apply {N : ℕ} (p : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    logitParam p i = EuclideanSpace.single 0 (logit (p i)) := by
  unfold logitParam
  rfl

/-- **Sigmoid Parameter-Space Stability Theorem (`\label{th:stability_sigmoid_main}`)**: if `L` is
`C²` and convex-concave, `(p, q) ∈ vonNeumannSolutions L`, and there exists a safe initialization
for `(p, q)` in `sigmoidHiddenGame L hLC hLCC`, then `(logitParam p, logitParam q)` is Lyapunov
stable for `(sigmoidHiddenGame L hLC hLCC).gdaVec` on `Set.univ`. -/
theorem th_stability_sigmoid_main {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L))
    (hLCC : IsConvexConcave L)
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions L)
    (hex_safe : ∃ θ₀ φ₀,
      IsSafeInit (sigmoidHiddenGame L hLC hLCC)
        (fun _ ↦ hasCompleteGradFlow_sigmoidCoord)
        (fun _ ↦ hasCompleteGradFlow_sigmoidCoord) θ₀ φ₀ p q) :
    IsLyapunovStable (sigmoidHiddenGame L hLC hLCC).gdaVec Set.univ
      (logitParam p, logitParam q) := by
  obtain ⟨θ₀, φ₀, hsafe⟩ := hex_safe
  let Gsig := sigmoidHiddenGame L hLC hLCC
  let hf : ∀ i : Fin N, HasCompleteGradFlow (Gsig.f i) :=
    fun _ ↦ hasCompleteGradFlow_sigmoidCoord
  let hg : ∀ j : Fin M, HasCompleteGradFlow (Gsig.g j) :=
    fun _ ↦ hasCompleteGradFlow_sigmoidCoord
  obtain ⟨hne_f, hne_g, hp_mem, hq_mem⟩ := isSafeInit_iff.mp hsafe
  have hp_ioo : ∀ i : Fin N, p i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hi : p i ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord (θ₀ i) := hp_mem i
    rwa [gradFlowRange_sigmoidCoord] at hi
  have hq_ioo : ∀ j : Fin M, q j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    have hj : q j ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord (φ₀ j) := hq_mem j
    rwa [gradFlowRange_sigmoidCoord] at hj
  have hdom_iff : ∀ θ₁ φ₁ (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)),
      xy ∈ Gsig.transformedDomain hf hg θ₁ φ₁ ↔
        (∀ i, xy.1 i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ j, xy.2 j ∈ Set.Ioo (0 : ℝ) 1) := by
    intro θ₁ φ₁ xy
    refine (Gsig.mem_transformedDomain_iff hf hg).trans ?_
    change ((∀ i, xy.1 i ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord (θ₁ i)) ∧
      (∀ j, xy.2 j ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord (φ₁ j))) ↔ _
    simp only [gradFlowRange_sigmoidCoord]
  let D₂ := Gsig.transformedDomain hf hg θ₀ φ₀
  have hD₂_iff : ∀ xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M),
      xy ∈ D₂ ↔ (∀ i, xy.1 i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ j, xy.2 j ∈ Set.Ioo (0 : ℝ) 1) :=
    hdom_iff θ₀ φ₀
  have hΨ_cont : ContinuousOn
      (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        (logitParam xy.1, logitParam xy.2)) D₂ := by
    have hmin_cont : ContinuousOn
        (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ logitParam xy.1) D₂ := by
      have heq : (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
            logitParam xy.1) =
          fun xy ↦ (WithLp.toLp 2 (fun i : Fin N ↦
            (logit (xy.1 i)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
        ext xy i k
        fin_cases k
        simp [logitParam_apply]
      rw [heq]
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
      have hcoord : ContinuousOn
          (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ xy.1 i) D₂ :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).continuous.comp continuous_fst).continuousOn
      exact ((contDiffOn_logit (n := 0)).continuousOn.comp hcoord
        fun xy hxy ↦ ((hD₂_iff xy).mp hxy).1 i).smul continuousOn_const
    have hmax_cont : ContinuousOn
        (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ logitParam xy.2) D₂ := by
      have heq : (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
            logitParam xy.2) =
          fun xy ↦ (WithLp.toLp 2 (fun j : Fin M ↦
            (logit (xy.2 j)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
        ext xy j k
        fin_cases k
        simp [logitParam_apply]
      rw [heq]
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun j ↦ ?_)
      have hcoord : ContinuousOn
          (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ xy.2 j) D₂ :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).continuous.comp continuous_snd).continuousOn
      exact ((contDiffOn_logit (n := 0)).continuousOn.comp hcoord
        fun xy hxy ↦ ((hD₂_iff xy).mp hxy).2 j).smul continuousOn_const
    exact hmin_cont.prodMk hmax_cont
  let e : OpenPartialHomeomorph
      (MinParam (fun _ : Fin N ↦ 1) × MaxParam (fun _ : Fin M ↦ 1))
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) := {
    toFun := fun θφ ↦ (Gsig.evalMin θφ.1, Gsig.evalMax θφ.2)
    invFun := fun xy ↦ (logitParam xy.1, logitParam xy.2)
    source := Set.univ
    target := D₂
    map_source' := fun θφ _ ↦ (hD₂_iff _).mpr
      ⟨fun i ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
       fun j ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩
    map_target' := fun _ _ ↦ mem_univ _
    left_inv' := fun θφ _ ↦ by
      refine Prod.ext ?_ ?_
      · ext i k
        fin_cases k
        simp only [Gsig, HiddenGame.evalMin_apply, sigmoidHiddenGame_f, sigmoidCoord_apply,
          logitParam_apply]
        exact logit_sigmoid _
      · ext j k
        fin_cases k
        simp only [Gsig, HiddenGame.evalMax_apply, sigmoidHiddenGame_g, sigmoidCoord_apply,
          logitParam_apply]
        exact logit_sigmoid _
    right_inv' := fun xy hxy ↦ by
      obtain ⟨hx, hy⟩ := (hD₂_iff xy).mp hxy
      refine Prod.ext ?_ ?_
      · ext i
        simp only [Gsig, HiddenGame.evalMin_apply, sigmoidHiddenGame_f, sigmoidCoord_apply,
          logitParam_apply, PiLp.single_eq_same]
        exact sigmoid_logit (hx i)
      · ext j
        simp only [Gsig, HiddenGame.evalMax_apply, sigmoidHiddenGame_g, sigmoidCoord_apply,
          logitParam_apply, PiLp.single_eq_same]
        exact sigmoid_logit (hy j)
    open_source := isOpen_univ
    open_target := Gsig.isOpen_transformedDomain hf hg hne_f hne_g
    continuousOn_toFun :=
      (Gsig.contDiff_evalMin.continuous.prodMap Gsig.contDiff_evalMax.continuous).continuousOn
    continuousOn_invFun := hΨ_cont
  }
  have he_pq : e (logitParam p, logitParam q) = (p, q) :=
    e.right_inv ((hD₂_iff (p, q)).mpr ⟨hp_ioo, hq_ioo⟩)
  have hvec_indep : ∀ θ₁ φ₁, ∀ xy ∈ D₂,
      Gsig.transformedVec hf hg θ₁ φ₁ xy = Gsig.transformedVec hf hg θ₀ φ₀ xy := by
    intro θ₁ φ₁ xy hxy
    obtain ⟨hx, hy⟩ := (hD₂_iff xy).mp hxy
    rw [HiddenGame.transformedVec_apply, HiddenGame.transformedVec_apply]
    refine Prod.ext ?_ ?_
    · ext i
      rw [HiddenGame.transformedMinVec_apply, HiddenGame.transformedMinVec_apply]
      change -(‖gradient sigmoidCoord
          (reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord (θ₁ i) (xy.1 i))‖ ^ 2) *
          partialMin L xy.1 xy.2 i =
        -(‖gradient sigmoidCoord
          (reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord (θ₀ i) (xy.1 i))‖ ^ 2) *
          partialMin L xy.1 xy.2 i
      rw [reparamMap_sigmoidCoord (θ₁ i) (hx i), reparamMap_sigmoidCoord (θ₀ i) (hx i)]
    · ext j
      rw [HiddenGame.transformedMaxVec_apply, HiddenGame.transformedMaxVec_apply]
      change ‖gradient sigmoidCoord
          (reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord (φ₁ j) (xy.2 j))‖ ^ 2 *
          partialMax L xy.1 xy.2 j =
        ‖gradient sigmoidCoord
          (reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord (φ₀ j) (xy.2 j))‖ ^ 2 *
          partialMax L xy.1 xy.2 j
      rw [reparamMap_sigmoidCoord (φ₁ j) (hy j), reparamMap_sigmoidCoord (φ₀ j) (hy j)]
  have hfwd : ∀ y ∈ e.source, ∀ γ, ODE.IsGlobalForwardODESol Gsig.gdaVec e.source y γ →
      ODE.IsGlobalForwardODESol (Gsig.transformedVec hf hg θ₀ φ₀) e.target (e y) (e ∘ γ) := by
    intro ⟨θ₁, φ₁⟩ _ γ hγ
    have hγ' : ODE.IsGlobalForwardODESol Gsig.gdaVec Set.univ (θ₁, φ₁)
        (fun t ↦ ((γ t).1, (γ t).2)) := hγ
    obtain ⟨-, -, -, hsol⟩ := theorem_reparametrization Gsig hf hg hγ'
    have hdom_eq : Gsig.transformedDomain hf hg θ₁ φ₁ = D₂ := by
      ext xy
      exact (hdom_iff θ₁ φ₁ xy).trans (hD₂_iff xy).symm
    refine ODE.isGlobalForwardODESol_iff.mpr ⟨hsol.apply_zero,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hmem_t : (Gsig.evalMin (γ t).1, Gsig.evalMax (γ t).2) ∈ D₂ :=
        hdom_eq ▸ hsol.mem_domain ht
      exact hmem_t
    · have hmem_t : (Gsig.evalMin (γ t).1, Gsig.evalMax (γ t).2) ∈ D₂ := by
        rw [← hdom_eq]
        exact hsol.mem_domain ht
      have hsol_t := hsol.hasDerivWithinAt ht
      rw [hvec_indep θ₁ φ₁ _ hmem_t] at hsol_t
      exact hsol_t
  have hbwd : ∀ z ∈ e.target, ∀ η,
      ODE.IsGlobalForwardODESol (Gsig.transformedVec hf hg θ₀ φ₀) e.target z η →
      ODE.IsGlobalForwardODESol Gsig.gdaVec e.source (e.symm z) (e.symm ∘ η) := by
    intro z hz η hη
    refine ODE.isGlobalForwardODESol_iff.mpr ⟨congrArg e.symm hη.apply_zero,
      fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hmem_t : η t ∈ D₂ := hη.mem_domain ht
    obtain ⟨hx, hy⟩ := (hD₂_iff (η t)).mp hmem_t
    have hev_min : Gsig.evalMin (logitParam (η t).1) = (η t).1 :=
      congrArg Prod.fst (e.right_inv hmem_t)
    have hev_max : Gsig.evalMax (logitParam (η t).2) = (η t).2 :=
      congrArg Prod.snd (e.right_inv hmem_t)
    have hηd := hη.hasDerivWithinAt ht
    have hη_fst : ∀ i : Fin N,
        HasDerivWithinAt (fun u ↦ (η u).1 i)
          (Gsig.transformedMinVec hf θ₀ (η t).1 (η t).2 i) (Set.Ici 0) t :=
      hasDerivWithinAt_piLp_iff.mp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivWithinAt t hηd)
    have hη_snd : ∀ j : Fin M,
        HasDerivWithinAt (fun u ↦ (η u).2 j)
          (Gsig.transformedMaxVec hg φ₀ (η t).1 (η t).2 j) (Set.Ici 0) t :=
      hasDerivWithinAt_piLp_iff.mp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivWithinAt t hηd)
    refine Gsig.hasDerivWithinAt_gdaVec_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hasDerivWithinAt_piLp_iff]
      intro k
      obtain rfl : k = 0 := Subsingleton.elim k 0
      have hlog := (hasDerivAt_logit (hx i)).comp_hasDerivWithinAt t (hη_fst i)
      refine (hlog.congr (fun u _ ↦ rfl) rfl).congr_deriv ?_
      have hsd : sigmoidDeriv (logit ((η t).1 i)) = (η t).1 i * (1 - (η t).1 i) := by
        rw [sigmoidDeriv_apply, sigmoid_logit (hx i)]
      have hpos : (η t).1 i * (1 - (η t).1 i) ≠ 0 :=
        mul_ne_zero (hx i).1.ne' (sub_pos.mpr (hx i).2).ne'
      rw [HiddenGame.gdaMinVec_apply, hev_min, hev_max, HiddenGame.transformedMinVec_apply]
      have hrep : reparamMap (Gsig.f i) (hf i) (θ₀ i) ((η t).1 i) =
          EuclideanSpace.single 0 (logit ((η t).1 i)) :=
        reparamMap_sigmoidCoord (θ₀ i) (hx i)
      rw [hrep]
      dsimp only [Gsig]
      simp only [logitParam_apply, sigmoidHiddenGame_f, sigmoidHiddenGame_L,
        gradient_sigmoidCoord, PiLp.norm_single, Real.norm_eq_abs, sq_abs,
        PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, hsd]
      field_simp [hpos]
    · rw [hasDerivWithinAt_piLp_iff]
      intro k
      obtain rfl : k = 0 := Subsingleton.elim k 0
      have hlog := (hasDerivAt_logit (hy j)).comp_hasDerivWithinAt t (hη_snd j)
      refine (hlog.congr (fun u _ ↦ rfl) rfl).congr_deriv ?_
      have hsd : sigmoidDeriv (logit ((η t).2 j)) = (η t).2 j * (1 - (η t).2 j) := by
        rw [sigmoidDeriv_apply, sigmoid_logit (hy j)]
      have hpos : (η t).2 j * (1 - (η t).2 j) ≠ 0 :=
        mul_ne_zero (hy j).1.ne' (sub_pos.mpr (hy j).2).ne'
      rw [HiddenGame.gdaMaxVec_apply, hev_min, hev_max, HiddenGame.transformedMaxVec_apply]
      have hrep : reparamMap (Gsig.g j) (hg j) (φ₀ j) ((η t).2 j) =
          EuclideanSpace.single 0 (logit ((η t).2 j)) :=
        reparamMap_sigmoidCoord (φ₀ j) (hy j)
      rw [hrep]
      dsimp only [Gsig]
      simp only [logitParam_apply, sigmoidHiddenGame_g, sigmoidHiddenGame_L,
        gradient_sigmoidCoord, PiLp.norm_single, Real.norm_eq_abs, sq_abs,
        PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, hsd]
      field_simp [hpos]
  refine isLyapunovStable_of_openPartialHomeomorph e (mem_univ _) hfwd hbwd ?_
  rw [he_pq]
  exact th_conv_conc_transformed Gsig hsafe hpq

private lemma hccLyapunovCoord_coordZero (x₀ : EuclideanSpace ℝ (Fin 1)) (p z : ℝ) :
    hccLyapunovCoord coordZero hasCompleteGradFlow_coordZero x₀ p z = (z - p) ^ 2 / 2 := by
  rw [hccLyapunovCoord_def]
  have hcongr : (fun u : ℝ ↦
      (u - p) / ‖gradient coordZero
        (reparamMap coordZero hasCompleteGradFlow_coordZero x₀ u)‖ ^ 2) = fun u ↦ u - p := by
    ext u
    simp [gradient_coordZero, PiLp.norm_single]
  rw [hcongr]
  have hd : ∀ u ∈ Set.uIcc p z, HasDerivAt (fun w : ℝ ↦ (w - p) ^ 2 / 2) (u - p) u := fun u _ ↦ by
    have h1 := ((hasDerivAt_id' u).sub_const p).pow 2 |>.div_const 2
    exact h1.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ ↦ u - p) volume p z :=
    (continuous_id'.sub continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- For the classical non-hidden game `evalHiddenGame`, `hccLyapunov` equals half the squared
Euclidean distance `(1 / 2) * (‖x - p‖ ^ 2 + ‖y - q‖ ^ 2)` (`appendix/convex.tex:12-22`). -/
theorem hccLyapunov_evalHiddenGame {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    (θ₀ : MinParam (fun _ : Fin N ↦ 1)) (φ₀ : MaxParam (fun _ : Fin M ↦ 1))
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    hccLyapunov (evalHiddenGame L hLC hLCC)
      (fun _ ↦ hasCompleteGradFlow_coordZero)
      (fun _ ↦ hasCompleteGradFlow_coordZero) θ₀ φ₀ p q (x, y) =
      (1 / 2) * (‖x - p‖ ^ 2 + ‖y - q‖ ^ 2) := by
  refine (hccLyapunov_def (evalHiddenGame L hLC hLCC)
    (fun _ ↦ hasCompleteGradFlow_coordZero)
    (fun _ ↦ hasCompleteGradFlow_coordZero) θ₀ φ₀ p q (x, y)).trans ?_
  rw [← real_inner_self_eq_norm_sq (x - p), ← real_inner_self_eq_norm_sq (y - q),
    PiLp.inner_apply, PiLp.inner_apply]
  have hx : (∑ i : Fin N, hccLyapunovCoord ((evalHiddenGame L hLC hLCC).f i)
      hasCompleteGradFlow_coordZero (θ₀ i) (p i) (x i)) =
      (1 / 2) * ∑ i : Fin N, ⟪(x - p) i, (x - p) i⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change hccLyapunovCoord coordZero hasCompleteGradFlow_coordZero (θ₀ i) (p i) (x i) = _
    rw [hccLyapunovCoord_coordZero]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hy : (∑ j : Fin M, hccLyapunovCoord ((evalHiddenGame L hLC hLCC).g j)
      hasCompleteGradFlow_coordZero (φ₀ j) (q j) (y j)) =
      (1 / 2) * ∑ j : Fin M, ⟪(y - q) j, (y - q) j⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change hccLyapunovCoord coordZero hasCompleteGradFlow_coordZero (φ₀ j) (q j) (y j) = _
    rw [hccLyapunovCoord_coordZero]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hx, hy, mul_add]

/-- Operator-space Lyapunov stability on `Set.univ` for classical non-hidden convex-concave games
(`evalHiddenGame`). -/
theorem lyapunovStable_evalHiddenGame_transformedVec {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    (θ₀ : MinParam (fun _ : Fin N ↦ 1)) (φ₀ : MaxParam (fun _ : Fin M ↦ 1))
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions L) :
    IsLyapunovStable ((evalHiddenGame L hLC hLCC).transformedVec
      (fun _ ↦ hasCompleteGradFlow_coordZero) (fun _ ↦ hasCompleteGradFlow_coordZero) θ₀ φ₀)
      Set.univ (p, q) := by
  have hstab := th_conv_conc_transformed (evalHiddenGame L hLC hLCC)
    (isSafeInit_evalHiddenGame L hLC hLCC θ₀ φ₀ p q) hpq
  have hdom : (evalHiddenGame L hLC hLCC).transformedDomain
      (fun _ ↦ hasCompleteGradFlow_coordZero) (fun _ ↦ hasCompleteGradFlow_coordZero) θ₀ φ₀ =
      Set.univ := by
    ext xy
    simp only [Set.mem_univ, iff_true]
    exact ((evalHiddenGame L hLC hLCC).mem_transformedDomain_iff
      (fun _ ↦ hasCompleteGradFlow_coordZero)
      (fun _ ↦ hasCompleteGradFlow_coordZero)).mpr
      ⟨fun i ↦ by
        change xy.1 i ∈ gradFlowRange coordZero hasCompleteGradFlow_coordZero (θ₀ i)
        simp,
       fun j ↦ by
        change xy.2 j ∈ gradFlowRange coordZero hasCompleteGradFlow_coordZero (φ₀ j)
        simp⟩
  exact Eq.mp (congrArg (fun D ↦ IsLyapunovStable
    ((evalHiddenGame L hLC hLCC).transformedVec
      (fun _ ↦ hasCompleteGradFlow_coordZero)
      (fun _ ↦ hasCompleteGradFlow_coordZero) θ₀ φ₀) D (p, q)) hdom) hstab

/-- Parameter-space Lyapunov stability on `Set.univ` for classical non-hidden convex-concave games
(`evalHiddenGame`). -/
theorem lyapunovStable_evalHiddenGame_gdaVec {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions L) :
    IsLyapunovStable (evalHiddenGame L hLC hLCC).gdaVec Set.univ
      (WithLp.toLp 2 (fun i ↦ EuclideanSpace.single 0 (p i)),
       WithLp.toLp 2 (fun j ↦ EuclideanSpace.single 0 (q j))) := by
  let Gev := evalHiddenGame L hLC hLCC
  let hf : ∀ i : Fin N, HasCompleteGradFlow (Gev.f i) :=
    fun _ ↦ hasCompleteGradFlow_coordZero
  let hg : ∀ j : Fin M, HasCompleteGradFlow (Gev.g j) :=
    fun _ ↦ hasCompleteGradFlow_coordZero
  let e : (MinParam (fun _ : Fin N ↦ 1) × MaxParam (fun _ : Fin M ↦ 1)) ≃ₜ
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) := {
    toFun := fun θφ ↦ (Gev.evalMin θφ.1, Gev.evalMax θφ.2)
    invFun := fun xy ↦ (WithLp.toLp 2 (fun i ↦ EuclideanSpace.single 0 (xy.1 i)),
      WithLp.toLp 2 (fun j ↦ EuclideanSpace.single 0 (xy.2 j)))
    left_inv := fun θφ ↦ by
      ext i k <;> { fin_cases k; simp [Gev, HiddenGame.evalMin_apply, HiddenGame.evalMax_apply] }
    right_inv := fun xy ↦ by
      ext i <;> simp [Gev, HiddenGame.evalMin_apply, HiddenGame.evalMax_apply]
    continuous_toFun := Gev.contDiff_evalMin.continuous.prodMap Gev.contDiff_evalMax.continuous
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        have heq : (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
              EuclideanSpace.single (0 : Fin 1) (xy.1 i)) =
            fun xy ↦ (xy.1 i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
          ext xy k; fin_cases k; simp
        rw [heq]
        exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).continuous.comp
          continuous_fst).smul continuous_const)
      · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
        have heq : (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
              EuclideanSpace.single (0 : Fin 1) (xy.2 j)) =
            fun xy ↦ (xy.2 j) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
          ext xy k; fin_cases k; simp
        rw [heq]
        exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).continuous.comp
          continuous_snd).smul continuous_const)
  }
  rw [isLyapunovStable_iff_homeomorph e (v₂ := Gev.transformedVec hf hg 0 0)]
  · have he_pq : e (WithLp.toLp 2 (fun i ↦ EuclideanSpace.single 0 (p i)),
        WithLp.toLp 2 (fun j ↦ EuclideanSpace.single 0 (q j))) = (p, q) := e.apply_symm_apply (p, q)
    rw [he_pq]
    exact lyapunovStable_evalHiddenGame_transformedVec L hLC hLCC 0 0 hpq
  · intro ⟨θ₁, φ₁⟩ γ hγ
    have hγ' : ODE.IsGlobalForwardODESol Gev.gdaVec Set.univ (θ₁, φ₁)
        (fun t ↦ ((γ t).1, (γ t).2)) := hγ
    obtain ⟨-, -, -, hsol⟩ := theorem_reparametrization Gev hf hg hγ'
    refine ODE.isGlobalForwardODESol_iff.mpr ⟨hsol.apply_zero, fun _ _ ↦ mem_univ _,
      fun t ht ↦ ?_⟩
    have hvec_eq : Gev.transformedVec hf hg θ₁ φ₁ (e (γ t)) =
        Gev.transformedVec hf hg 0 0 (e (γ t)) := by
      rw [HiddenGame.transformedVec_apply, HiddenGame.transformedVec_apply]
      refine Prod.ext ?_ ?_
      · ext i
        rw [HiddenGame.transformedMinVec_apply, HiddenGame.transformedMinVec_apply]
        dsimp only [Gev]
        simp [reparamMap_coordZero, gradient_coordZero]
      · ext j
        rw [HiddenGame.transformedMaxVec_apply, HiddenGame.transformedMaxVec_apply]
        dsimp only [Gev]
        simp [reparamMap_coordZero, gradient_coordZero]
    have hsol_t := hsol.hasDerivWithinAt ht
    change HasDerivWithinAt (e ∘ γ) (Gev.transformedVec hf hg 0 0 (e (γ t))) (Set.Ici 0) t
    rw [← hvec_eq]
    exact hsol_t
  · intro z η hη
    refine ODE.isGlobalForwardODESol_iff.mpr ⟨congrArg e.symm hη.apply_zero,
      fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hηd := hη.hasDerivWithinAt ht
    have h1 : ∀ i : Fin N, HasDerivWithinAt (fun u ↦ (η u).1 i)
        (Gev.transformedMinVec hf 0 (η t).1 (η t).2 i) (Set.Ici 0) t :=
      hasDerivWithinAt_piLp_iff.mp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivWithinAt t hηd)
    have h2 : ∀ j : Fin M, HasDerivWithinAt (fun u ↦ (η u).2 j)
        (Gev.transformedMaxVec hg 0 (η t).1 (η t).2 j) (Set.Ici 0) t :=
      hasDerivWithinAt_piLp_iff.mp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivWithinAt t hηd)
    have hev1 : Gev.evalMin (e.symm (η t)).1 = (η t).1 :=
      congrArg Prod.fst (e.apply_symm_apply (η t))
    have hev2 : Gev.evalMax (e.symm (η t)).2 = (η t).2 :=
      congrArg Prod.snd (e.apply_symm_apply (η t))
    refine Gev.hasDerivWithinAt_gdaVec_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hasDerivWithinAt_piLp_iff]
      intro k
      fin_cases k
      refine (h1 i).congr_deriv ?_
      rw [HiddenGame.gdaMinVec_apply, HiddenGame.transformedMinVec_apply]
      dsimp only [Gev]
      change -(‖gradient coordZero
          (reparamMap coordZero hasCompleteGradFlow_coordZero 0 ((η t).1 i))‖ ^ 2) *
          partialMin L (η t).1 (η t).2 i =
        (-(partialMin L (Gev.evalMin (e.symm (η t)).1) (Gev.evalMax (e.symm (η t)).2) i) •
          gradient coordZero ((e.symm (η t)).1 i)) 0
      rw [hev1, hev2, reparamMap_coordZero, gradient_coordZero, gradient_coordZero,
        PiLp.norm_single, Real.norm_of_nonneg zero_le_one, PiLp.smul_apply,
        PiLp.single_eq_same, smul_eq_mul]
      ring
    · rw [hasDerivWithinAt_piLp_iff]
      intro k
      fin_cases k
      refine (h2 j).congr_deriv ?_
      rw [HiddenGame.gdaMaxVec_apply, HiddenGame.transformedMaxVec_apply]
      dsimp only [Gev]
      change ‖gradient coordZero
          (reparamMap coordZero hasCompleteGradFlow_coordZero 0 ((η t).2 j))‖ ^ 2 *
          partialMax L (η t).1 (η t).2 j =
        (partialMax L (Gev.evalMin (e.symm (η t)).1) (Gev.evalMax (e.symm (η t)).2) j •
          gradient coordZero ((e.symm (η t)).2 j)) 0
      rw [hev1, hev2, reparamMap_coordZero, gradient_coordZero, gradient_coordZero,
        PiLp.norm_single, Real.norm_of_nonneg zero_le_one, PiLp.smul_apply,
        PiLp.single_eq_same, smul_eq_mul]
      ring

end StabilityTheorems

end Papers.arxiv_2101_05248
