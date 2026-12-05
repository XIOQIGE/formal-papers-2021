module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v2, 2021-11-30), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.IntermediateSystem
public import Papers.arxiv_2110_08099.WassersteinDiscrepancyAppendix

import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Proposition 5.1(i): Wasserstein Stability of the Intermediate Particle System

This module proves Proposition 5.1(i) (``, ``,
`main.tex:1132-1140` & `1156-1178`) of Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`), showing
that the $1$-Wasserstein distance between the mean-field PDE solution $f_t$ and the empirical
measure $\nu^N_t = \frac{1}{N} \sum_{k=1}^N \delta_{(X^f_k(t), V^f_k(t))}$ of the intermediate
frozen-rank system satisfies

$$\mathscr{W}_1(f_t, \nu^N_t) \le C_1(T)\,\mathscr{W}_1(f_0, \mu^N_0), \qquad t \in [0, T],$$

together with the uniform-compact-support equivalence between weak convergence and
$\mathscr{W}_1$-convergence used across Section 5.

## Main declarations

* `tendsto_wassersteinEDist_toReal_zero_iff_tendsto_probabilityMeasure`
* `prop51WassersteinConst`, `prop51WassersteinConst_pos`
* `wasserstein_intermediate_le` (Proposition 5.1(i), ``, ``)

## Source correspondence

* Section 5 (`main.tex:1132-1140`, `1156-1178`, ``, ``):
  `Papers.arxiv_2110_08099.prop51WassersteinConst`,
  `Papers.arxiv_2110_08099.wasserstein_intermediate_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PhaseSpace (d : ℕ) := Space d × Space d

/-! ### 1. Wasserstein Convergence and Subinterval Pushforward Stability -/
section WassersteinTools

/-- For a family of probability measures uniformly supported in a closed ball
`Metric.closedBall 0 R`, convergence of `(TauCeti.wassersteinEDist 1 (μs i) μ).toReal` to `0` is
equivalent to weak convergence in `ProbabilityMeasure`. -/
theorem tendsto_wassersteinEDist_toReal_zero_iff_tendsto_probabilityMeasure
    {X : Type*} [PseudoMetricSpace X] [Zero X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    {ι : Type*} {L : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {R : ℝ}
    (hμs : ∀ i, (μs i : Measure X) (Metric.closedBall (0 : X) R)ᶜ = 0)
    (hμ : (μ : Measure X) (Metric.closedBall (0 : X) R)ᶜ = 0) :
    Tendsto (fun i ↦ (TauCeti.wassersteinEDist 1 (μs i : Measure X) (μ : Measure X)).toReal)
      L (𝓝 0) ↔
    Tendsto μs L (𝓝 μ) := by
  let w : ι → TauCeti.WassersteinSpace 1 X := fun i ↦
    TauCeti.WassersteinSpace.mk (μs i) (hasFiniteMoment_one_of_compl_closedBall_eq_zero (hμs i))
  let w₀ : TauCeti.WassersteinSpace 1 X :=
    TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_one_of_compl_closedBall_eq_zero hμ)
  have hdist_eq : (fun i ↦ dist (w i) w₀) =
      fun i ↦ (TauCeti.wassersteinEDist 1 (μs i : Measure X) (μ : Measure X)).toReal := by
    ext i
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.coe_mk,
      TauCeti.WassersteinSpace.coe_mk]
  rw [← hdist_eq, ← tendsto_iff_dist_tendsto_zero,
    TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
      ENNReal.one_ne_top (0 : X)]
  have hcoe_i : (fun i ↦ (w i : ProbabilityMeasure X)) = μs :=
    funext fun i ↦ TauCeti.WassersteinSpace.coe_mk (μs i) _
  have hcoe_0 : (w₀ : ProbabilityMeasure X) = μ :=
    TauCeti.WassersteinSpace.coe_mk μ _
  rw [hcoe_i, hcoe_0]
  refine ⟨fun h ↦ h.1, fun hweak ↦ ⟨hweak, ?_⟩⟩
  dsimp only [w]
  simp only [ENNReal.toReal_one, TauCeti.WassersteinSpace.coe_mk]
  refine TauCeti.tendsto_lintegral_edist_rpow zero_lt_one hweak (0 : X) fun ε hε ↦ ?_
  let r : ℝ≥0 := ⟨max R 0, le_max_right R 0⟩
  refine ⟨r, .of_forall fun i ↦ ?_⟩
  have hsub : {y : X | r < nndist (0 : X) y} ⊆ (Metric.closedBall (0 : X) R)ᶜ := by
    intro y hy hy_cb
    have h1 : (r : ℝ) < dist (0 : X) y := by
      simpa only [dist_nndist] using NNReal.coe_lt_coe.mpr hy
    have h2 : dist (0 : X) y ≤ (r : ℝ) := by
      rw [dist_comm]
      exact (Metric.mem_closedBall.mp hy_cb).trans (le_max_left R 0)
    exact h1.not_ge h2
  have hzero : ((μs i : Measure X).restrict {y : X | r < nndist (0 : X) y}) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_mono_null hsub (hμs i))
  rw [hzero, lintegral_zero_measure]
  exact hε.le

private lemma continuous_wassersteinEDist_toReal_of_boundedSupport
    {X : Type*} [PseudoMetricSpace X] [Zero X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    {g₁ g₂ : ℝ → ProbabilityMeasure X} {R : ℝ}
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hg₁_supp : ∀ t, (g₁ t : Measure X) (Metric.closedBall (0 : X) R)ᶜ = 0)
    (hg₂_supp : ∀ t, (g₂ t : Measure X) (Metric.closedBall (0 : X) R)ᶜ = 0) :
    Continuous fun t ↦
      (TauCeti.wassersteinEDist 1 (g₁ t : Measure X) (g₂ t : Measure X)).toReal := by
  let w₁ : ℝ → TauCeti.WassersteinSpace 1 X := fun t ↦
    TauCeti.WassersteinSpace.mk (g₁ t)
      (hasFiniteMoment_one_of_compl_closedBall_eq_zero (hg₁_supp t))
  let w₂ : ℝ → TauCeti.WassersteinSpace 1 X := fun t ↦
    TauCeti.WassersteinSpace.mk (g₂ t)
      (hasFiniteMoment_one_of_compl_closedBall_eq_zero (hg₂_supp t))
  have hw₁ : Continuous w₁ := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hd : (fun t ↦ dist (w₁ t) (w₁ t₀)) =
        fun t ↦ (TauCeti.wassersteinEDist 1 (g₁ t : Measure X) (g₁ t₀ : Measure X)).toReal := by
      ext t; simp [w₁, TauCeti.WassersteinSpace.dist_def]
    rw [hd]
    exact (tendsto_wassersteinEDist_toReal_zero_iff_tendsto_probabilityMeasure
      hg₁_supp (hg₁_supp t₀)).mpr (hg₁_cont.tendsto t₀)
  have hw₂ : Continuous w₂ := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hd : (fun t ↦ dist (w₂ t) (w₂ t₀)) =
        fun t ↦ (TauCeti.wassersteinEDist 1 (g₂ t : Measure X) (g₂ t₀ : Measure X)).toReal := by
      ext t; simp [w₂, TauCeti.WassersteinSpace.dist_def]
    rw [hd]
    exact (tendsto_wassersteinEDist_toReal_zero_iff_tendsto_probabilityMeasure
      hg₂_supp (hg₂_supp t₀)).mpr (hg₂_cont.tendsto t₀)
  have heq : (fun t ↦ (TauCeti.wassersteinEDist 1 (g₁ t : Measure X) (g₂ t : Measure X)).toReal) =
      fun t ↦ dist (w₁ t) (w₂ t) := by
    ext t; simp [w₁, w₂, TauCeti.WassersteinSpace.dist_def]
  rw [heq]
  exact hw₁.dist hw₂

private lemma exp_sub_one_le_mul_exp (u : ℝ) :
    Real.exp u - 1 ≤ u * Real.exp u := by
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private lemma gronwallBound_zero_le_mul_exp {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (h : ℝ) :
    gronwallBound 0 L D h ≤ D * h * Real.exp (L * h) := by
  rw [congrFun (gronwallBound_of_K_ne_0 hL.ne') h, zero_mul, zero_add]
  have hexp := exp_sub_one_le_mul_exp (L * h)
  calc D / L * (Real.exp (L * h) - 1)
      ≤ D / L * ((L * h) * Real.exp (L * h)) :=
        mul_le_mul_of_nonneg_left hexp (div_nonneg hD hL.le)
    _ = D * h * Real.exp (L * h) := by field_simp [hL.ne']

private lemma wassersteinEDist_one_ne_top_of_prod_closedBall {d : ℕ} {Rx Rv : ℝ}
    {μ ν : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    (hν : ν (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ∞ := by
  set R : ℝ := max (max Rx 0) (max Rv 0)
  have hsub : Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
      Metric.closedBall (0 : PhaseSpace d) R := fun p hp ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero]
    exact max_le
      ((Metric.mem_closedBall.mp hp.1).trans ((le_max_left Rx 0).trans (le_max_left _ _)))
      ((Metric.mem_closedBall.mp hp.2).trans ((le_max_left Rv 0).trans (le_max_right _ _)))
  have hdirac_lt (η : Measure (PhaseSpace d)) [IsProbabilityMeasure η]
      (hη : η (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
      TauCeti.wassersteinEDist 1 (Measure.dirac (0 : PhaseSpace d)) η < ∞ := by
    have hη_R : η (Metric.closedBall 0 R)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsub) hη
    have haesm : AEStronglyMeasurable (fun y : PhaseSpace d ↦ edist (0 : PhaseSpace d) y) η :=
      (Measurable.edist measurable_const measurable_id).aestronglyMeasurable
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1 0 η,
      eLpNorm_one_eq_lintegral_eNorm haesm]
    have hae : ∀ᵐ y ∂η, ‖edist (0 : PhaseSpace d) y‖ₑ ≤ ENNReal.ofReal R := by
      filter_upwards [ae_iff.mpr hη_R] with y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [eNorm_eq_self, edist_comm 0 y, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_le_ofReal hy
    calc ∫⁻ y, ‖edist (0 : PhaseSpace d) y‖ₑ ∂η
        ≤ ∫⁻ _, ENNReal.ofReal R ∂η := lintegral_mono_ae hae
      _ = ENNReal.ofReal R := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ne_top_of_le_ne_top ?_
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ (Measure.dirac 0) ν)
  rw [TauCeti.wassersteinEDist_comm measurable_edist 1 μ (Measure.dirac 0)]
  exact ENNReal.add_ne_top.mpr ⟨(hdirac_lt μ hμ).ne, (hdirac_lt ν hν).ne⟩

private lemma wasserstein_nonautonomousFlow_subinterval_le {d : ℕ}
    (v₁ v₂ : ℝ → PhaseSpace d → PhaseSpace d) {L : ℝ≥0}
    (hv₁_cont : Continuous (uncurry v₁)) (hv₁_lip : ∀ s, LipschitzWith L (v₁ s))
    (hv₁_bound : ∃ M, ∀ s, ‖v₁ s 0‖ ≤ M)
    (hv₂_cont : Continuous (uncurry v₂)) (hv₂_lip : ∀ s, LipschitzWith L (v₂ s))
    (hv₂_bound : ∃ M, ∀ s, ‖v₂ s 0‖ ≤ M)
    (hL : 0 < (L : ℝ))
    {μ₀ ν₀ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    {a b D : ℝ} (hab : a ≤ b) (hD_nn : 0 ≤ D)
    (hdiff : ∀ u ∈ Icc a b, ∀ z, ‖v₁ u z - v₂ u z‖ ≤ D)
    (hfin_a : TauCeti.wassersteinEDist 1
      (μ₀.map (ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 a))
      (ν₀.map (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 a)) ≠ ∞) :
    ∀ r ∈ Icc a b,
      (TauCeti.wassersteinEDist 1
        (μ₀.map (ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 r))
        (ν₀.map (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 r))).toReal ≤
      Real.exp ((L : ℝ) * (b - a)) *
        (TauCeti.wassersteinEDist 1
          (μ₀.map (ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 a))
          (ν₀.map (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 a))).toReal +
      D * (b - a) * Real.exp ((L : ℝ) * (b - a)) := by
  let clamp_ab (u : ℝ) : ℝ := max a (min u b)
  have hclamp_cont : Continuous clamp_ab :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem (u : ℝ) : clamp_ab u ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hclamp_eq {u : ℝ} (hu : u ∈ Icc a b) : clamp_ab u = u := by
    simp [clamp_ab, min_eq_left hu.2, max_eq_right hu.1]
  let v₁' (u : ℝ) (z : PhaseSpace d) : PhaseSpace d := v₁ (clamp_ab u) z
  let v₂' (u : ℝ) (z : PhaseSpace d) : PhaseSpace d := v₂ (clamp_ab u) z
  have hv₁'_cont : Continuous (uncurry v₁') :=
    hv₁_cont.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
  have hv₂'_cont : Continuous (uncurry v₂') :=
    hv₂_cont.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
  have hv₁'_lip (s : ℝ) : LipschitzWith L (v₁' s) := hv₁_lip (clamp_ab s)
  have hv₂'_lip (s : ℝ) : LipschitzWith L (v₂' s) := hv₂_lip (clamp_ab s)
  have hv₁'_bound : ∃ M, ∀ s, ‖v₁' s 0‖ ≤ M :=
    ⟨hv₁_bound.choose, fun s ↦ hv₁_bound.choose_spec (clamp_ab s)⟩
  have hv₂'_bound : ∃ M, ∀ s, ‖v₂' s 0‖ ≤ M :=
    ⟨hv₂_bound.choose, fun s ↦ hv₂_bound.choose_spec (clamp_ab s)⟩
  have hflow_eq (v : ℝ → PhaseSpace d → PhaseSpace d)
      (hvc : Continuous (uncurry v)) (hvl : ∀ s, LipschitzWith L (v s))
      (hvb : ∃ M, ∀ s, ‖v s 0‖ ≤ M) :
      let v' (u : ℝ) (z : PhaseSpace d) := v (clamp_ab u) z
      have hvc' : Continuous (uncurry v') :=
        hvc.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
      have hvl' : ∀ s, LipschitzWith L (v' s) := fun s ↦ hvl (clamp_ab s)
      have hvb' : ∃ M, ∀ s, ‖v' s 0‖ ≤ M :=
        ⟨hvb.choose, fun s ↦ hvb.choose_spec (clamp_ab s)⟩
      ∀ r ∈ Icc a b,
        ODE.nonautonomousFlow v hvc hvl hvb a r = ODE.nonautonomousFlow v' hvc' hvl' hvb' a r := by
    intro v' hvc' hvl' hvb' r hr
    refine funext fun y ↦ ?_
    have happrox := dist_le_of_approx_trajectories_ODE (v := v') (K := L) (a := a) (b := r)
      (f := fun u ↦ ODE.nonautonomousFlow v hvc hvl hvb a u y)
      (g := fun u ↦ ODE.nonautonomousFlow v' hvc' hvl' hvb' a u y)
      (f' := fun u ↦ v u (ODE.nonautonomousFlow v hvc hvl hvb a u y))
      (g' := fun u ↦ v' u (ODE.nonautonomousFlow v' hvc' hvl' hvb' a u y))
      (εf := 0) (εg := 0) (δ := 0) hvl'
      (ODE.continuous_nonautonomousFlow_right v hvc hvl hvb a y).continuousOn
      (fun u _ ↦ (ODE.hasDerivAt_nonautonomousFlow v hvc hvl hvb a u y).hasDerivWithinAt)
      (fun u hu ↦ by
        dsimp only [v']
        rw [hclamp_eq ⟨hu.1, hu.2.le.trans hr.2⟩, dist_self])
      (ODE.continuous_nonautonomousFlow_right v' hvc' hvl' hvb' a y).continuousOn
      (fun u _ ↦ (ODE.hasDerivAt_nonautonomousFlow v' hvc' hvl' hvb' a u y).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (by simp) r ⟨hr.1, le_rfl⟩
    rw [add_zero, gronwallBound_ε0_δ0] at happrox
    exact dist_le_zero.mp happrox
  intro r hr
  have hsub_nn : 0 ≤ r - a := sub_nonneg.mpr hr.1
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  set μ_a := μ₀.map (ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 a)
  set ν_a := ν₀.map (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 a)
  have hm1_0a : Measurable (ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 a) :=
    (ODE.lipschitzWith_nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 a).continuous.measurable
  have hm2_0a : Measurable (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 a) :=
    (ODE.lipschitzWith_nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 a).continuous.measurable
  have hm1_ar : Measurable (ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound a r) :=
    (ODE.lipschitzWith_nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound a r).continuous.measurable
  have hm2_ar : Measurable (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound a r) :=
    (ODE.lipschitzWith_nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound a r).continuous.measurable
  have hprob_μa : IsProbabilityMeasure μ_a :=
    ⟨by rw [Measure.map_apply hm1_0a MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprob_νa : IsProbabilityMeasure ν_a :=
    ⟨by rw [Measure.map_apply hm2_0a MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmap1 : μ₀.map (ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 r) =
      μ_a.map (ODE.nonautonomousFlow v₁' hv₁'_cont hv₁'_lip hv₁'_bound a r) := by
    rw [← hflow_eq v₁ hv₁_cont hv₁_lip hv₁_bound r hr, Measure.map_map hm1_ar hm1_0a]
    congr 1; funext z
    exact (ODE.nonautonomousFlow_trans v₁ hv₁_cont hv₁_lip hv₁_bound 0 a r z).symm
  have hmap2 : ν₀.map (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 r) =
      ν_a.map (ODE.nonautonomousFlow v₂' hv₂'_cont hv₂'_lip hv₂'_bound a r) := by
    rw [← hflow_eq v₂ hv₂_cont hv₂_lip hv₂_bound r hr, Measure.map_map hm2_ar hm2_0a]
    congr 1; funext z
    exact (ODE.nonautonomousFlow_trans v₂ hv₂_cont hv₂_lip hv₂_bound 0 a r z).symm
  have hpert := TauCeti.wassersteinEDist_map_nonautonomousFlow_perturbation_le v₁' v₂'
    hv₁'_cont hv₁'_lip hv₁'_bound hv₂'_cont hv₂'_lip hv₂'_bound
    (D := D) (fun u z ↦ hdiff (clamp_ab u) (hclamp_mem u) z)
    (p := 1) le_rfl ENNReal.one_ne_top (μ := μ_a) (ν := ν_a) (by simp) a r
  rw [← hmap1, ← hmap2, abs_of_nonneg hsub_nn, measure_univ, ENNReal.one_rpow, mul_one] at hpert
  have hG_nn : 0 ≤ gronwallBound 0 (L : ℝ) D (r - a) := by
    simpa only [gronwallBound_x0] using gronwallBound_mono le_rfl hD_nn L.coe_nonneg hsub_nn
  have hrhs_ne_top : ENNReal.ofReal (Real.exp ((L : ℝ) * (r - a))) *
      TauCeti.wassersteinEDist 1 μ_a ν_a +
      ENNReal.ofReal (gronwallBound 0 (L : ℝ) D (r - a)) ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_a, ENNReal.ofReal_ne_top⟩
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hpert
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_a) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal hG_nn] at htoReal
  have hexp_mono : Real.exp ((L : ℝ) * (r - a)) ≤ Real.exp ((L : ℝ) * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) L.coe_nonneg)
  have hG_bound : gronwallBound 0 (L : ℝ) D (r - a) ≤ D * (b - a) * Real.exp ((L : ℝ) * (b - a)) :=
    (gronwallBound_zero_le_mul_exp hL hD_nn (r - a)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) hD_nn) hexp_mono
        (Real.exp_pos _).le (mul_nonneg hD_nn hba_nn))
  exact htoReal.trans (add_le_add
    (mul_le_mul_of_nonneg_right hexp_mono ENNReal.toReal_nonneg) hG_bound)

end WassersteinTools

/-! ### 2. Proposition 5.1(i) (``, ``) -/
section Proposition51Part1

private def radialProj {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (R : ℝ) (x : E) : E :=
  min 1 (R / ‖x‖) • x

private theorem norm_radialProj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialProj R x‖ ≤ R := by
  rw [radialProj, norm_smul,
    Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hR (norm_nonneg x)))]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · simp [← hx0, hR]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hx_pos.le).trans_eq
      (div_mul_cancel₀ R hx_pos.ne')

private theorem radialProj_eq_self {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialProj R x = x := by
  rw [radialProj]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · simp [norm_eq_zero.mp hx0.symm]
  · rw [min_eq_left ((one_le_div hx_pos).mpr hx), one_smul]

private theorem radialProj_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (x z : E) (hz : ‖z‖ ≤ R) :
    inner ℝ (x - radialProj R x) (z - radialProj R x) ≤ 0 := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · rw [norm_eq_zero.mp hx0.symm]; simp [radialProj]
  · rw [radialProj]; set α := min 1 (R / ‖x‖); have hα1 : α ≤ 1 := min_le_left _ _
    rcases eq_or_lt_of_le hα1 with hα_eq | hα_lt
    · simp [hα_eq]
    · have hα_lt' : R / ‖x‖ < 1 := by simpa [α] using hα_lt
      have hαx : α * ‖x‖ = R := by
        dsimp only [α]; rw [min_eq_right hα_lt'.le, div_mul_cancel₀ R hx_pos.ne']
      rw [show x - α • x = (1 - α) • x by rw [sub_smul, one_smul], inner_smul_left,
        RCLike.conj_to_real]
      refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα1) ?_
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hin : inner ℝ x z ≤ ‖x‖ * R :=
        (real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg x))
      nlinarith

private theorem lipschitzWith_radialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 1 (radialProj (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := radialProj R x; set py := radialProj R y
  have h1 := radialProj_orth x py (norm_radialProj_le hR y)
  have h2 := radialProj_orth y px (norm_radialProj_le hR x)
  have hsum : inner ℝ ((x - y) - (px - py)) (px - py) ≥ 0 := by
    have h_id : inner ℝ ((x - y) - (px - py)) (px - py) =
        -(inner ℝ (x - px) (py - px) + inner ℝ (y - py) (px - py)) := by
      have hsub1 : (x - y) - (px - py) = (x - px) - (y - py) := by abel
      rw [hsub1, inner_sub_left, show py - px = -(px - py) by abel, inner_neg_right]; ring
    linarith
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum
  have hsq : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ :=
    (sub_nonneg.mp hsum).trans (real_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (px - py)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · rw [sq] at hsq; exact le_of_mul_le_mul_right hsq hpos

private theorem volume_real_closedBall_euclidean (d : ℕ) (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space d)).real (Metric.closedBall x r) =
      (volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d := by
  rw [Measure.real_def, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real_def, mul_comm]

private theorem pow_sub_pow_le_of_le {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) (d : ℕ) :
    b ^ d - a ^ d ≤ (d : ℝ) * R ^ (d - 1) * (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  have haR : a ≤ R := hab.trans hbR
  rw [← geom_sum₂_mul b a d]
  have hsum : (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i)) ≤ (d : ℝ) * R ^ (d - 1) := by
    calc (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i))
        ≤ ∑ _ ∈ Finset.range d, R ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          calc b ^ i * a ^ (d - 1 - i)
              ≤ R ^ i * R ^ (d - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ hb hbR i) (pow_le_pow_left₀ ha haR _)
                  (pow_nonneg ha _) (pow_nonneg (ha.trans haR) i)
            _ = R ^ (d - 1) := by rw [← pow_add, Nat.add_sub_of_le hid]
      _ = (d : ℝ) * R ^ (d - 1) := by simp
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hab)

private theorem abs_pow_sub_pow_le {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haR : a ≤ R)
    (hbR : b ≤ R) (d : ℕ) : |a ^ d - b ^ d| ≤ (d : ℝ) * R ^ (d - 1) * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha hab d)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact pow_sub_pow_le_of_le ha hab hbR d
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba d)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact pow_sub_pow_le_of_le hb hba haR d

/-- Explicit constant $C_1(T)$ in Proposition 5.1(i) (``, `main.tex:1138-1140`),
depending only on $(d, K(0), L_K, \gamma, T, R_x, R_v, M_0)$. -/
def prop51WassersteinConst (d : ℕ) (K0 : ℝ) (L_K : ℝ≥0) (γ T Rx Rv M₀ : ℝ) : ℝ :=
  let RxT := max Rx 0 + max T 0 * max Rv 0
  let M_f := max M₀ 0 * Real.exp ((d : ℝ) * max γ 0 * max T 0)
  let c_d := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1)
  let M_ρ := M_f * c_d * max Rv 0 ^ d
  let L_vf := max 1 ((L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1)) *
    (2 * max Rv 0) + max K0 0)
  let L_G := (L_K : ℝ) * ((d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1)) * (2 * max Rv 0) + max K0 0
  let m_steps := ⌈2 * max T 0 * Real.exp (L_vf * max T 0) * (L_G + 1)⌉₊ + 1
  (2 : ℝ) ^ m_steps * Real.exp (L_vf * max T 0)

theorem prop51WassersteinConst_pos (d : ℕ) (K0 : ℝ) (L_K : ℝ≥0) (γ T Rx Rv M₀ : ℝ) :
    0 < prop51WassersteinConst d K0 L_K γ T Rx Rv M₀ := by
  unfold prop51WassersteinConst; positivity

/-- **Proposition 5.1(i) (``, ``, `main.tex:1132-1140`)**:
for any $t \in [0, T]$, the $1$-Wasserstein distance between the PDE solution $f_t$ and the
intermediate empirical measure $\nu^N_t = \frac{1}{N} \sum_{k=1}^N \delta_{(X^f_k(t), V^f_k(t))}$
satisfies $\mathscr{W}_1(f_t, \nu^N_t) \le C_1(T) \mathscr{W}_1(f_0, \mu^N_0)$. -/
theorem wasserstein_intermediate_le {N d : ℕ} [NeZero N] [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {M₀ Rx Rv T : ℝ} (hT : 0 < T)
    (hf₀_dens : HasBoundedDensity
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hf_sol : IsWeakTopCuckerSmaleSol K f₀ f T)
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    {M_g R_g : ℝ}
    (hf_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_g)
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 R_g ×ˢ Metric.closedBall 0 R_g)ᶜ = 0)
    {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ Rx) (hV₀ : ∀ i, ‖V₀ i‖ ≤ Rv)
    {Xf Vf : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hinter : IsIntermediateAgentSol K f T X₀ V₀ Xf Vf) :
    let μN₀ := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (X₀ i, V₀ i)) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    ∀ t ∈ Set.Icc 0 T,
      let νNt := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (Xf t i, Vf t i)) :
        Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (TauCeti.wassersteinEDist 1
        (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) νNt).toReal ≤
        prop51WassersteinConst d (K 0) L_K γ T Rx Rv M₀ *
          (TauCeti.wassersteinEDist 1
            (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) μN₀).toReal := by
  intro μN₀
  have hsharp := support_and_density_of_isWeakTopCuckerSmaleSol hK hT hf₀_dens hf₀_supp
    hf_sol hf_cont hf_dens hf_supp
  have hM₀_nn : 0 ≤ M₀ := hf₀_dens.nonneg
  have hRx_nn : 0 ≤ Rx := (norm_nonneg (X₀ ⟨0, NeZero.pos N⟩)).trans (hX₀ _)
  have hRv_nn : 0 ≤ Rv := (norm_nonneg (V₀ ⟨0, NeZero.pos N⟩)).trans (hV₀ _)
  have hK0_nn : 0 ≤ K 0 := hK.nonneg ⟨le_rfl, zero_le_one⟩
  have hγ_pos : 0 < γ := hK.gamma_pos
  set RxT : ℝ := Rx + T * Rv; have hRxT_nn : 0 ≤ RxT := by positivity
  set M_f : ℝ := M₀ * Real.exp ((d : ℝ) * γ * T); have hMf_nn : 0 ≤ M_f := by positivity
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  set M_ρ : ℝ := M_f * c_d * Rv ^ d; have hM_ρ : 0 ≤ M_ρ := by positivity
  have hf_dens_Mf : ∀ t ∈ Icc 0 T, HasBoundedDensity (f t : Measure (PhaseSpace d)) M_f :=
    fun t ht ↦ hasBoundedDensity_mono
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (Nat.cast_nonneg d) hγ_pos.le)))
        hM₀_nn) (hsharp t ht).1
  have hf_supp_T : ∀ t ∈ Icc 0 T,
      (f t : Measure (PhaseSpace d)) (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
    fun t ht ↦ measure_mono_null (compl_subset_compl.mpr (prod_mono
      (Metric.closedBall_subset_closedBall (by dsimp only [RxT]; nlinarith [ht.2]))
      subset_rfl)) (hsharp t ht).2
  have hρ_bound (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasBoundedDensity (spatialMarginal (f t : Measure (PhaseSpace d))) M_ρ := by
    have hsupp_v : (f t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp_T t ht)
    have h1 := hasBoundedDensity_spatialMarginal hsupp_v (hf_dens_Mf t ht)
    rwa [volume_real_closedBall_euclidean d 0 hRv_nn, ← mul_assoc] at h1
  have hb_inter := norm_intermediateAgentSol_le hK hRv_nn hX₀ hV₀ hinter
  let νN_prob (t : ℝ) : ProbabilityMeasure (PhaseSpace d) :=
    TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (Xf t i, Vf t i))
  have hνN_cont : ContinuousOn νN_prob (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u s₀ hu
    have hlim_s : Tendsto (fun n ↦ (u n).1) atTop (𝓝 s₀.1) :=
      (continuous_subtype_val.tendsto s₀).comp hu
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro α
    have hint_emp (s : ℝ) :
        ∫ p, α p ∂(νN_prob s : Measure (PhaseSpace d)) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, α (Xf s i, Vf s i) := by
      dsimp only [νN_prob]
      rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      simp [smul_eq_mul]
    simp only [Function.comp_apply, Set.domRestrict_apply]
    simp_rw [hint_emp]
    have hsum_lim : Tendsto (fun n ↦ ∑ i : Fin N, α (Xf (u n).1 i, Vf (u n).1 i)) atTop
        (𝓝 (∑ i : Fin N, α (Xf s₀.1 i, Vf s₀.1 i))) := by
      classical
      have hterm_lim (i : Fin N) :
          Tendsto (fun n ↦ α (Xf (u n).1 i, Vf (u n).1 i)) atTop
            (𝓝 (α (Xf s₀.1 i, Vf s₀.1 i))) := by
        have hxi := ((hinter.2.2.1 i).1 s₀.1 s₀.2).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_s
            (.of_forall fun n ↦ (u n).2))
        have hvi := ((hinter.2.2.1 i).2 s₀.1 s₀.2).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_s
            (.of_forall fun n ↦ (u n).2))
        exact (α.continuous.tendsto _).comp (hxi.prodMk_nhds hvi)
      have hgen : ∀ S : Finset (Fin N),
          Tendsto (fun n ↦ ∑ i ∈ S, α (Xf (u n).1 i, Vf (u n).1 i)) atTop
            (𝓝 (∑ i ∈ S, α (Xf s₀.1 i, Vf s₀.1 i))) := by
        intro S; induction S using Finset.cons_induction_on with
        | empty => simp
        | cons a S ha ih =>
            simp_rw [Finset.sum_cons]
            exact (hterm_lim a).add ih
      exact hgen Finset.univ
    exact tendsto_const_nhds.mul hsum_lim
  have hνN_supp_T : ∀ t ∈ Icc 0 T,
      (νN_prob t : Measure (PhaseSpace d))
        (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 := by
    intro t ht; dsimp only [νN_prob]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.compl]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem ?_ _))
    intro hmem; apply hmem
    have hb := hb_inter t ht i
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [RxT]; nlinarith [ht.2],
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hb.2⟩
  -- One-particle frozen-rank field `v_one g`
  let clampT (t : ℝ) : ℝ := max 0 (min t T)
  have hclamp_cont : Continuous clampT :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem (t : ℝ) : clampT t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc 0 T) : clampT t = t := by
    simp [clampT, min_eq_left ht.2, max_eq_right ht.1]
  have hw_cont := continuous_commWeight_clamped hK hT.le hM_ρ hf_cont hρ_bound
  let F_ker (t : ℝ) (z p : PhaseSpace d) : Space d :=
    K (rankMass (spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
      (radialProj RxT z.1) (dist (radialProj RxT z.1) (radialProj RxT p.1))) •
      (radialProj Rv p.2 - radialProj Rv z.2)
  have hF_tup_cont : Continuous fun w : (ℝ × PhaseSpace d) × PhaseSpace d ↦
      F_ker w.1.1 w.1.2 w.2 := by
    have ht_w : Continuous fun w : (ℝ × PhaseSpace d) × PhaseSpace d ↦ w.1.1 :=
      continuous_fst.comp continuous_fst
    have hxz : Continuous fun w : (ℝ × PhaseSpace d) × PhaseSpace d ↦ radialProj RxT w.1.2.1 :=
      (lipschitzWith_radialProj hRxT_nn).continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have hxp : Continuous fun w : (ℝ × PhaseSpace d) × PhaseSpace d ↦ radialProj RxT w.2.1 :=
      (lipschitzWith_radialProj hRxT_nn).continuous.comp (continuous_fst.comp continuous_snd)
    have hvz : Continuous fun w : (ℝ × PhaseSpace d) × PhaseSpace d ↦ radialProj Rv w.1.2.2 :=
      (lipschitzWith_radialProj hRv_nn).continuous.comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hvp : Continuous fun w : (ℝ × PhaseSpace d) × PhaseSpace d ↦ radialProj Rv w.2.2 :=
      (lipschitzWith_radialProj hRv_nn).continuous.comp (continuous_snd.comp continuous_snd)
    exact (hw_cont.comp (ht_w.prodMk (hxz.prodMk hxp))).smul (hvp.sub hvz)
  have hF_ker_norm (t : ℝ) (z p : PhaseSpace d) : ‖F_ker t z p‖ ≤ K 0 * (2 * Rv) := by
    dsimp only [F_ker]
    have hm := rankMass_mem_Icc (spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
      (radialProj RxT z.1) (dist (radialProj RxT z.1) (radialProj RxT p.1))
    rw [norm_smul, Real.norm_of_nonneg (hK.nonneg hm)]
    exact mul_le_mul (hK.le_zero hm)
      ((norm_sub_le _ _).trans
        (by linarith [norm_radialProj_le hRv_nn p.2, norm_radialProj_le hRv_nn z.2]))
      (norm_nonneg _) hK0_nn
  set L_G : ℝ := (L_K : ℝ) * ((d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1)) * (2 * Rv) + K 0
  have hLG_nn : 0 ≤ L_G := by dsimp only [L_G]; positivity
  let L_G_nn : ℝ≥0 := ⟨L_G, hLG_nn⟩
  have hF_ker_lip_p (t : ℝ) (z : PhaseSpace d) :
      LipschitzWith L_G_nn (fun p ↦ F_ker t z p) := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [dist_eq_norm]
    change ‖F_ker t z p₁ - F_ker t z p₂‖ ≤ L_G * dist p₁ p₂
    set ρ := spatialMarginal (f (clampT t) : Measure (PhaseSpace d))
    have hρ_t := hρ_bound (clampT t) (hclamp_mem t)
    set x' := radialProj RxT z.1
    set y₁ := radialProj RxT p₁.1; set y₂ := radialProj RxT p₂.1
    set w₁ := radialProj Rv p₁.2 - radialProj Rv z.2
    set w₂ := radialProj Rv p₂.2 - radialProj Rv z.2
    have hr1 : dist x' y₁ ≤ 2 * RxT := (dist_le_norm_add_norm x' y₁).trans
      (by linarith [norm_radialProj_le hRxT_nn z.1, norm_radialProj_le hRxT_nn p₁.1])
    have hr2 : dist x' y₂ ≤ 2 * RxT := (dist_le_norm_add_norm x' y₂).trans
      (by linarith [norm_radialProj_le hRxT_nn z.1, norm_radialProj_le hRxT_nn p₂.1])
    have hdy : dist y₁ y₂ ≤ dist p₁ p₂ := by
      have h1 := (lipschitzWith_radialProj hRxT_nn).dist_le_mul p₁.1 p₂.1
      rw [NNReal.coe_one, one_mul] at h1
      exact h1.trans (le_max_left _ _)
    have hrm : |rankMass ρ x' (dist x' y₁) - rankMass ρ x' (dist x' y₂)| ≤
        (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist p₁ p₂ := by
      calc |rankMass ρ x' (dist x' y₁) - rankMass ρ x' (dist x' y₂)|
          ≤ c_d * M_ρ * |(dist x' y₁) ^ d - (dist x' y₂) ^ d| :=
            abs_rankMass_radius_sub_le hρ_t hM_ρ x' dist_nonneg dist_nonneg
        _ ≤ c_d * M_ρ * ((d : ℝ) * (2 * RxT) ^ (d - 1) * |dist x' y₁ - dist x' y₂|) := by
            gcongr; exact abs_pow_sub_pow_le dist_nonneg dist_nonneg hr1 hr2 d
        _ ≤ c_d * M_ρ * ((d : ℝ) * (2 * RxT) ^ (d - 1) * dist p₁ p₂) := by
            gcongr
            rw [dist_comm x' y₁, dist_comm x' y₂]
            exact (abs_dist_sub_le y₁ y₂ x').trans hdy
        _ = (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist p₁ p₂ := by ring
    have hm1 := rankMass_mem_Icc ρ x' (dist x' y₁)
    have hm2 := rankMass_mem_Icc ρ x' (dist x' y₂)
    have hKd : |K (rankMass ρ x' (dist x' y₁)) - K (rankMass ρ x' (dist x' y₂))| ≤
        (L_K : ℝ) * ((d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist p₁ p₂) := by
      rw [← Real.dist_eq]
      exact (hK.2.2.1.dist_le_mul _ hm1 _ hm2).trans
        (mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ hrm) L_K.coe_nonneg)
    have hw1_norm : ‖w₁‖ ≤ 2 * Rv := (norm_sub_le _ _).trans
      (by linarith [norm_radialProj_le hRv_nn p₁.2, norm_radialProj_le hRv_nn z.2])
    have hw_diff : ‖w₁ - w₂‖ ≤ dist p₁ p₂ := by
      rw [show w₁ - w₂ = radialProj Rv p₁.2 - radialProj Rv p₂.2 by dsimp only [w₁, w₂]; abel]
      have h1 := (lipschitzWith_radialProj hRv_nn).dist_le_mul p₁.2 p₂.2
      rw [NNReal.coe_one, one_mul, dist_eq_norm] at h1
      exact h1.trans (le_max_right _ _)
    have hsplit_smul (a b : ℝ) (v w : Space d) :
        a • v - b • w = (a - b) • v + b • (v - w) := by rw [sub_smul, smul_sub]; abel
    dsimp only [F_ker]
    rw [hsplit_smul]
    calc ‖(K (rankMass ρ x' (dist x' y₁)) - K (rankMass ρ x' (dist x' y₂))) • w₁ +
            K (rankMass ρ x' (dist x' y₂)) • (w₁ - w₂)‖
        ≤ |K (rankMass ρ x' (dist x' y₁)) - K (rankMass ρ x' (dist x' y₂))| * ‖w₁‖ +
            |K (rankMass ρ x' (dist x' y₂))| * ‖w₁ - w₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ((L_K : ℝ) * ((d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist p₁ p₂)) * (2 * Rv) +
            K 0 * dist p₁ p₂ := by
          refine add_le_add (mul_le_mul hKd hw1_norm (norm_nonneg _) (by positivity)) ?_
          rw [abs_of_nonneg (hK.nonneg hm2)]
          exact mul_le_mul (hK.le_zero hm2) hw_diff (norm_nonneg _) hK0_nn
      _ = L_G * dist p₁ p₂ := by dsimp only [L_G]; ring
  set C_z : ℝ := (L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1)) * (2 * Rv) + K 0
  have hCz_nn : 0 ≤ C_z := by dsimp only [C_z]; positivity
  let C_z_nn : ℝ≥0 := ⟨C_z, hCz_nn⟩
  set L_vf_r : ℝ := max 1 C_z
  have hLvf_pos : 0 < L_vf_r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let L_vf : ℝ≥0 := ⟨L_vf_r, hLvf_pos.le⟩
  have hF_ker_lip_z (t : ℝ) (p : PhaseSpace d) :
      LipschitzWith C_z_nn (fun z ↦ F_ker t z p) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm]
    change ‖F_ker t z₁ p - F_ker t z₂ p‖ ≤ C_z * dist z₁ z₂
    set ρ := spatialMarginal (f (clampT t) : Measure (PhaseSpace d))
    have hρ_t := hρ_bound (clampT t) (hclamp_mem t)
    set x₁ := radialProj RxT z₁.1; set x₂ := radialProj RxT z₂.1
    set y' := radialProj RxT p.1
    set w₁ := radialProj Rv p.2 - radialProj Rv z₁.2
    set w₂ := radialProj Rv p.2 - radialProj Rv z₂.2
    have hx₁ : x₁ ∈ Metric.closedBall 0 RxT := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_nn _
    have hx₂ : x₂ ∈ Metric.closedBall 0 RxT := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_nn _
    have hy' : y' ∈ Metric.closedBall 0 RxT := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_nn _
    have hdx : dist x₁ x₂ ≤ dist z₁ z₂ := by
      have h1 := (lipschitzWith_radialProj hRxT_nn).dist_le_mul z₁.1 z₂.1
      rw [NNReal.coe_one, one_mul] at h1
      exact h1.trans (le_max_left _ _)
    have hrm := abs_rankMass_dist_sub_le hρ_t hM_ρ hRxT_nn hRxT_nn hx₁ hx₂ hy'
    rw [show RxT + RxT = 2 * RxT by ring] at hrm
    have hm1 := rankMass_mem_Icc ρ x₁ (dist x₁ y')
    have hm2 := rankMass_mem_Icc ρ x₂ (dist x₂ y')
    have hKd : |K (rankMass ρ x₁ (dist x₁ y')) - K (rankMass ρ x₂ (dist x₂ y'))| ≤
        (L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist z₁ z₂) := by
      rw [← Real.dist_eq]
      exact (hK.2.2.1.dist_le_mul _ hm1 _ hm2).trans
        (mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ hrm.trans (by gcongr)) L_K.coe_nonneg)
    have hw1_norm : ‖w₁‖ ≤ 2 * Rv := (norm_sub_le _ _).trans
      (by linarith [norm_radialProj_le hRv_nn p.2, norm_radialProj_le hRv_nn z₁.2])
    have hw_diff : ‖w₁ - w₂‖ ≤ dist z₁ z₂ := by
      rw [show w₁ - w₂ = radialProj Rv z₂.2 - radialProj Rv z₁.2 by dsimp only [w₁, w₂]; abel,
        norm_sub_rev]
      have h1 := (lipschitzWith_radialProj hRv_nn).dist_le_mul z₁.2 z₂.2
      rw [NNReal.coe_one, one_mul, dist_eq_norm] at h1
      exact h1.trans (le_max_right _ _)
    have hsplit_smul (a b : ℝ) (v w : Space d) :
        a • v - b • w = (a - b) • v + b • (v - w) := by rw [sub_smul, smul_sub]; abel
    dsimp only [F_ker]
    rw [hsplit_smul]
    calc ‖(K (rankMass ρ x₁ (dist x₁ y')) - K (rankMass ρ x₂ (dist x₂ y'))) • w₁ +
            K (rankMass ρ x₂ (dist x₂ y')) • (w₁ - w₂)‖
        ≤ |K (rankMass ρ x₁ (dist x₁ y')) - K (rankMass ρ x₂ (dist x₂ y'))| * ‖w₁‖ +
            |K (rankMass ρ x₂ (dist x₂ y'))| * ‖w₁ - w₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ((L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist z₁ z₂)) * (2 * Rv) +
            K 0 * dist z₁ z₂ := by
          refine add_le_add (mul_le_mul hKd hw1_norm (norm_nonneg _) (by positivity)) ?_
          rw [abs_of_nonneg (hK.nonneg hm2)]
          exact mul_le_mul (hK.le_zero hm2) hw_diff (norm_nonneg _) hK0_nn
      _ = ((L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1)) * (2 * Rv) + K 0) *
            dist z₁ z₂ := by ring
  let v_one (g : ℝ → ProbabilityMeasure (PhaseSpace d)) (t : ℝ) (z : PhaseSpace d) :
      PhaseSpace d :=
    (z.2, ∫ p, F_ker t z p ∂(g (clampT t) : Measure (PhaseSpace d)))
  have hv_one_props {g : ℝ → ProbabilityMeasure (PhaseSpace d)}
      (hg_cont : ContinuousOn g (Icc 0 T))
      (hg_supp : ∀ t ∈ Icc 0 T,
        (g t : Measure (PhaseSpace d)) (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
      Continuous (uncurry (v_one g)) ∧
      (∀ t, LipschitzWith L_vf (v_one g t)) ∧
      (∃ M, ∀ t, ‖v_one g t 0‖ ≤ M) := by
    have hlip (t : ℝ) : LipschitzWith L_vf (v_one g t) := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · calc dist z₁.2 z₂.2 ≤ 1 * dist z₁ z₂ := by rw [one_mul]; exact le_max_right _ _
          _ ≤ (L_vf : ℝ) * dist z₁ z₂ := by gcongr; exact le_max_left 1 _
      · rw [dist_eq_norm]
        dsimp only [v_one]
        have hi1 : Integrable (fun p ↦ F_ker t z₁ p) (g (clampT t) : Measure (PhaseSpace d)) :=
          Integrable.of_bound (hF_ker_lip_p t z₁).continuous.aestronglyMeasurable
            (K 0 * (2 * Rv)) (.of_forall fun p ↦ hF_ker_norm t z₁ p)
        have hi2 : Integrable (fun p ↦ F_ker t z₂ p) (g (clampT t) : Measure (PhaseSpace d)) :=
          Integrable.of_bound (hF_ker_lip_p t z₂).continuous.aestronglyMeasurable
            (K 0 * (2 * Rv)) (.of_forall fun p ↦ hF_ker_norm t z₂ p)
        rw [← integral_sub hi1 hi2]
        have hle_c :
            ‖∫ p, (F_ker t z₁ p - F_ker t z₂ p) ∂(g (clampT t) : Measure (PhaseSpace d))‖ ≤
              C_z * dist z₁ z₂ := by
          refine (norm_integral_le_of_norm_le_const (C := C_z * dist z₁ z₂)
            (.of_forall fun p ↦ ?_)).trans_eq (by simp)
          have h1 := (hF_ker_lip_z t p).dist_le_mul z₁ z₂
          rwa [dist_eq_norm] at h1
        exact hle_c.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_z) dist_nonneg)
    have hbnd : ∃ M, ∀ t, ‖v_one g t 0‖ ≤ M := ⟨K 0 * (2 * Rv), fun t ↦ by
      dsimp only [v_one]
      rw [Prod.norm_mk, Prod.snd_zero, norm_zero, max_eq_right_iff.mpr (norm_nonneg _)]
      exact (norm_integral_le_of_norm_le_const (C := K 0 * (2 * Rv))
        (.of_forall fun p ↦ hF_ker_norm t 0 p)).trans_eq (by simp)⟩
    have hcont : Continuous (uncurry (v_one g)) := by
      refine (continuous_snd.comp continuous_snd).prodMk ?_
      rw [continuous_iff_seqContinuous]
      intro u q₀ hu
      have ht_lim : Tendsto (fun n ↦ clampT (u n).1) atTop (𝓝 (clampT q₀.1)) :=
        (hclamp_cont.comp continuous_fst).tendsto q₀ |>.comp hu
      have hg_lim : Tendsto (fun n ↦ g (clampT (u n).1)) atTop (𝓝 (g (clampT q₀.1))) :=
        (hg_cont (clampT q₀.1) (hclamp_mem q₀.1)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
            (.of_forall fun n ↦ hclamp_mem (u n).1))
      let K_T : Set (PhaseSpace d) := Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv
      have hKT_comp : IsCompact K_T := (isCompact_closedBall 0 RxT).prod (isCompact_closedBall 0 Rv)
      have hweak_q₀ : Tendsto
          (fun n ↦ ∫ p, F_ker q₀.1 q₀.2 p ∂(g (clampT (u n).1) : Measure (PhaseSpace d)))
          atTop (𝓝 (∫ p, F_ker q₀.1 q₀.2 p ∂(g (clampT q₀.1) : Measure (PhaseSpace d)))) := by
        refine ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).tendsto _).comp
          (tendsto_pi_nhds.mpr fun j ↦ ?_)
        let α_j : PhaseSpace d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
          (fun p ↦ (F_ker q₀.1 q₀.2 p).ofLp j)
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
            (hF_ker_lip_p q₀.1 q₀.2).continuous)
          (K 0 * (2 * Rv)) fun p ↦ (PiLp.norm_apply_le _ j).trans (hF_ker_norm q₀.1 q₀.2 p)
        have hcoord (μ : ProbabilityMeasure (PhaseSpace d)) :
            (∫ p, F_ker q₀.1 q₀.2 p ∂(μ : Measure (PhaseSpace d))).ofLp j =
              ∫ p, α_j p ∂(μ : Measure (PhaseSpace d)) := by
          have hint : Integrable (fun p ↦ F_ker q₀.1 q₀.2 p) (μ : Measure (PhaseSpace d)) :=
            Integrable.of_bound (hF_ker_lip_p q₀.1 q₀.2).continuous.aestronglyMeasurable
              (K 0 * (2 * Rv)) (.of_forall fun p ↦ hF_ker_norm q₀.1 q₀.2 p)
          change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j)
            (∫ p, F_ker q₀.1 q₀.2 p ∂(μ : Measure (PhaseSpace d))) = _
          rw [← (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).integral_comp_comm hint]; rfl
        simp_rw [hcoord]
        exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hg_lim) α_j
      rw [Metric.tendsto_atTop]; intro ε hε
      let K_time : Set (ℝ × PhaseSpace d) :=
        Metric.closedBall q₀.1 1 ×ˢ Metric.closedBall q₀.2 1
      have hK_time_comp : IsCompact K_time :=
        (isCompact_closedBall q₀.1 1).prod (isCompact_closedBall q₀.2 1)
      obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp
        ((hK_time_comp.prod hKT_comp).uniformContinuousOn_of_continuous hF_tup_cont.continuousOn)
        (ε / 2) (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu (min δ_u 1) (lt_min hδ_u_pos zero_lt_one)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hweak_q₀ (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
      have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
      have hi_n : Integrable (fun p ↦ F_ker (u n).1 (u n).2 p)
          (g (clampT (u n).1) : Measure (PhaseSpace d)) :=
        Integrable.of_bound (hF_ker_lip_p (u n).1 (u n).2).continuous.aestronglyMeasurable
          (K 0 * (2 * Rv)) (.of_forall fun p ↦ hF_ker_norm (u n).1 (u n).2 p)
      have hi_0 : Integrable (fun p ↦ F_ker q₀.1 q₀.2 p)
          (g (clampT (u n).1) : Measure (PhaseSpace d)) :=
        Integrable.of_bound (hF_ker_lip_p q₀.1 q₀.2).continuous.aestronglyMeasurable
          (K 0 * (2 * Rv)) (.of_forall fun p ↦ hF_ker_norm q₀.1 q₀.2 p)
      change dist (∫ p, F_ker (u n).1 (u n).2 p ∂(g (clampT (u n).1) : Measure (PhaseSpace d)))
        (∫ p, F_ker q₀.1 q₀.2 p ∂(g (clampT q₀.1) : Measure (PhaseSpace d))) < ε
      rw [dist_eq_norm, show (∫ p, F_ker (u n).1 (u n).2 p ∂(g (clampT (u n).1) : Measure _)) -
          (∫ p, F_ker q₀.1 q₀.2 p ∂(g (clampT q₀.1) : Measure _)) =
          (∫ p, (F_ker (u n).1 (u n).2 p - F_ker q₀.1 q₀.2 p)
            ∂(g (clampT (u n).1) : Measure _)) +
          ((∫ p, F_ker q₀.1 q₀.2 p ∂(g (clampT (u n).1) : Measure _)) -
            (∫ p, F_ker q₀.1 q₀.2 p ∂(g (clampT q₀.1) : Measure _))) by
        rw [integral_sub hi_n hi_0, sub_add_sub_cancel]]
      have hterm1 : ‖∫ p, (F_ker (u n).1 (u n).2 p - F_ker q₀.1 q₀.2 p)
          ∂(g (clampT (u n).1) : Measure (PhaseSpace d))‖ ≤ ε / 2 := by
        refine (norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans_eq (by simp)
        filter_upwards [ae_iff.mpr (hg_supp _ (hclamp_mem (u n).1))] with p hp
        have hd_n := hN₁ n hn1
        have hu_mem : u n ∈ K_time :=
          ⟨Metric.mem_closedBall.mpr ((le_max_left _ _).trans (hd_n.le.trans (min_le_right _ _))),
           Metric.mem_closedBall.mpr ((le_max_right _ _).trans (hd_n.le.trans (min_le_right _ _)))⟩
        have hq0_mem : q₀ ∈ K_time := ⟨by simp, by simp⟩
        have hdist_qp : dist (u n, p) (q₀, p) < δ_u := by
          simpa [Prod.dist_eq] using hd_n.trans_le (min_le_left _ _)
        rw [← dist_eq_norm]
        exact (hδ_u (u n, p) ⟨hu_mem, hp⟩ (q₀, p) ⟨hq0_mem, hp⟩ hdist_qp).le
      have hterm2 := hN₂ n hn2
      rw [dist_eq_norm] at hterm2
      exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hterm1 hterm2).trans_eq (by ring))
    exact ⟨hcont, hlip, hbnd⟩
  have hvf_props := hv_one_props hf_cont hf_supp_T
  have hvν_props := hv_one_props hνN_cont hνN_supp_T
  -- Identify `f t` and `νN_prob t` with pushforwards along `v_one f` and `v_one νN_prob`
  obtain ⟨Ψ_f, hΨf_eq⟩ : ∃ Ψ_f : ℝ → ℝ → PhaseSpace d → PhaseSpace d,
      Ψ_f = ODE.nonautonomousFlow (v_one f) hvf_props.1 hvf_props.2.1 hvf_props.2.2 := ⟨_, rfl⟩
  obtain ⟨Ψ_ν, hΨν_eq⟩ : ∃ Ψ_ν : ℝ → ℝ → PhaseSpace d → PhaseSpace d,
      Ψ_ν = ODE.nonautonomousFlow (v_one νN_prob) hvν_props.1 hvν_props.2.1 hvν_props.2.2 :=
    ⟨_, rfl⟩
  have hf_push : ∀ r ∈ Icc 0 T,
      (f r : Measure (PhaseSpace d)) = (f₀ : Measure (PhaseSpace d)).map (Ψ_f 0 r) := by
    obtain ⟨_, Φ_f, hΦf_ae, hmap_Φf⟩ := (isWeakTopCuckerSmaleSol_iff_map K f₀ f T).mp hf_sol
    have hsupp_vf (s : ℝ) (hs : s ∈ Icc 0 T) :
        (f s : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp_T s hs)
    have hae : ∀ᵐ z ∂(f₀ : Measure (PhaseSpace d)), ∀ r ∈ Icc 0 T, Φ_f r z = Ψ_f 0 r z := by
      filter_upwards [ae_iff.mpr hf₀_supp, hΦf_ae.2] with z hz ⟨h0, hc, hd⟩
      have hz_x : ‖z.1‖ ≤ Rx := by simpa [Metric.mem_closedBall] using hz.1
      have hz_v : ‖z.2‖ ≤ Rv := by simpa [Metric.mem_closedBall] using hz.2
      have hb := apriori_topTrajectory_bound hK hRv_nn hsupp_vf
        (continuous_fst.comp_continuousOn hc) (continuous_snd.comp_continuousOn hc)
        (fun s hs ↦ (hd s hs).1) (fun s hs ↦ (hd s hs).2)
      have hode : ∀ s ∈ Ioo 0 T, HasDerivAt (fun u ↦ Φ_f u z) (v_one f s (Φ_f s z)) s :=
        fun s hs ↦ by
          have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
          refine (hd s hs).1.prodMk ((hd s hs).2.congr_deriv ?_)
          dsimp only [v_one, F_ker]
          rw [hclamp_eq hsIcc, topCuckerSmaleField_def]
          have hnx : ‖(Φ_f s z).1‖ ≤ RxT := by
            have hb2 := (hb s hsIcc).2
            change ‖(Φ_f s z).1‖ ≤ ‖(Φ_f 0 z).1‖ + T * max ‖(Φ_f 0 z).2‖ Rv at hb2
            rw [h0] at hb2
            exact hb2.trans (add_le_add hz_x
              (mul_le_mul_of_nonneg_left (max_le hz_v le_rfl) hT.le))
          have hnv : ‖(Φ_f s z).2‖ ≤ Rv := by
            have hb1 := (hb s hsIcc).1
            change ‖(Φ_f s z).2‖ ≤ max ‖(Φ_f 0 z).2‖ Rv at hb1
            rw [h0] at hb1; exact hb1.trans (max_le hz_v le_rfl)
          refine integral_congr_ae ?_
          filter_upwards [ae_iff.mpr (hf_supp_T s hsIcc)] with p hp
          have hpx : ‖p.1‖ ≤ RxT := by simpa [Metric.mem_closedBall] using hp.1
          have hpv : ‖p.2‖ ≤ Rv := by simpa [Metric.mem_closedBall] using hp.2
          rw [radialProj_eq_self hnx, radialProj_eq_self hpx, radialProj_eq_self hpv,
            radialProj_eq_self hnv]
      have heq := eq_nonautonomousFlow_of_hasDerivAt_Ioo (v_one f)
        hvf_props.1 hvf_props.2.1 hvf_props.2.2 hc hode
      intro r hr
      have hr_eq := heq r hr
      rw [h0] at hr_eq
      rwa [congrFun (congrFun (congrFun hΨf_eq 0) r) z]
    intro r hr; rw [hmap_Φf r hr]
    exact Measure.map_congr (hae.mono fun z hz ↦ hz r hr)
  have hν_push : ∀ r ∈ Icc 0 T,
      (νN_prob r : Measure (PhaseSpace d)) = μN₀.map (Ψ_ν 0 r) := by
    have htraj_eq (i : Fin N) : ∀ r ∈ Icc 0 T,
        (Xf r i, Vf r i) = Ψ_ν 0 r (X₀ i, V₀ i) := by
      let γ_i : ℝ → PhaseSpace d := fun s ↦ (Xf s i, Vf s i)
      have hγ_cont : ContinuousOn γ_i (Icc 0 T) :=
        (hinter.2.2.1 i).1.prodMk (hinter.2.2.1 i).2
      have hγ_ode : ∀ s ∈ Ioo 0 T, HasDerivAt γ_i (v_one νN_prob s (γ_i s)) s := fun s hs ↦ by
        have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
        refine ((hinter.2.2.2 i s hs).1).prodMk (((hinter.2.2.2 i s hs).2).congr_deriv ?_)
        dsimp only [v_one, F_ker, γ_i, νN_prob]
        rw [hclamp_eq hsIcc, topCuckerSmaleField_def]
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (hνN_supp_T s hsIcc)] with p hp
        have hpx : ‖p.1‖ ≤ RxT := by simpa [Metric.mem_closedBall] using hp.1
        have hpv : ‖p.2‖ ≤ Rv := by simpa [Metric.mem_closedBall] using hp.2
        have hb_i := hb_inter s hsIcc i
        have hix : ‖Xf s i‖ ≤ RxT := hb_i.1.trans (by dsimp only [RxT]; nlinarith [hsIcc.2])
        rw [radialProj_eq_self hix, radialProj_eq_self hpx, radialProj_eq_self hpv,
          radialProj_eq_self hb_i.2]
      have heq := eq_nonautonomousFlow_of_hasDerivAt_Ioo (v_one νN_prob)
        hvν_props.1 hvν_props.2.1 hvν_props.2.2 hγ_cont hγ_ode
      have h0 : γ_i 0 = (X₀ i, V₀ i) := Prod.ext (congrFun hinter.1 i) (congrFun hinter.2.1 i)
      intro r hr
      have hr_eq := heq r hr
      rw [h0] at hr_eq
      rwa [congrFun (congrFun (congrFun hΨν_eq 0) r) (X₀ i, V₀ i)]
    intro r hr
    have hmeas_r : Measurable (Ψ_ν 0 r) := by
      rw [hΨν_eq]
      exact (ODE.lipschitzWith_nonautonomousFlow (v_one νN_prob)
        hvν_props.1 hvν_props.2.1 hvν_props.2.2 0 r).continuous.measurable
    have hmap_emp := TauCeti.Probability.map_empiricalMeasureOfFintype hmeas_r
      (fun i : Fin N ↦ (X₀ i, V₀ i))
    have hcomp_eq : (Ψ_ν 0 r ∘ fun i : Fin N ↦ (X₀ i, V₀ i)) = fun i ↦ (Xf r i, Vf r i) :=
      funext fun i ↦ (htraj_eq i r hr).symm
    rw [hcomp_eq] at hmap_emp
    dsimp only [νN_prob, μN₀]
    rw [← hmap_emp, ProbabilityMeasure.toMeasure_map]
  -- Continuity of `W_fn` and Kantorovich-Rubinstein vector-field discrepancy
  let W_fn (u : ℝ) : ℝ :=
    (TauCeti.wassersteinEDist 1 (f (clampT u) : Measure (PhaseSpace d))
      (νN_prob (clampT u) : Measure (PhaseSpace d))).toReal
  have hW_cont : Continuous W_fn := by
    set R_all : ℝ := max RxT Rv
    have hsub_all : Metric.closedBall (0 : Space d) RxT ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
        Metric.closedBall (0 : PhaseSpace d) R_all := fun p hp ↦ by
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero]
      exact max_le ((Metric.mem_closedBall.mp hp.1).trans (le_max_left _ _))
        ((Metric.mem_closedBall.mp hp.2).trans (le_max_right _ _))
    exact continuous_wassersteinEDist_toReal_of_boundedSupport (R := R_all)
      (hf_cont.comp_continuous hclamp_cont hclamp_mem)
      (hνN_cont.comp_continuous hclamp_cont hclamp_mem)
      (fun u ↦ measure_mono_null (compl_subset_compl.mpr hsub_all) (hf_supp_T _ (hclamp_mem u)))
      (fun u ↦ measure_mono_null (compl_subset_compl.mpr hsub_all) (hνN_supp_T _ (hclamp_mem u)))
  have hKR_diff : ∀ u ∈ Icc 0 T, ∀ z : PhaseSpace d,
      ‖v_one f u z - v_one νN_prob u z‖ ≤ (L_G + 1) * W_fn u := by
    intro u hu z
    set Δ : Space d := ∫ p, F_ker u z p ∂(f (clampT u) : Measure (PhaseSpace d)) -
      ∫ p, F_ker u z p ∂(νN_prob (clampT u) : Measure (PhaseSpace d))
    have hnorm_eq : ‖v_one f u z - v_one νN_prob u z‖ = ‖Δ‖ := by
      dsimp only [v_one]
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg Δ)]
    rw [hnorm_eq]
    rcases eq_or_lt_of_le (norm_nonneg Δ) with hΔ0 | hΔ_pos
    · rw [← hΔ0]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
    · have hLG1_pos : 0 < L_G + 1 := by positivity
      let e : Space d := ‖Δ‖⁻¹ • Δ
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔ_pos.le),
          inv_mul_cancel₀ hΔ_pos.ne']
      let φ : PhaseSpace d → ℝ := fun p ↦ (L_G + 1)⁻¹ * inner ℝ e (F_ker u z p)
      have hφ_lip : LipschitzWith 1 φ := by
        refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        dsimp only [φ]
        rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos (inv_pos.mpr hLG1_pos)]
        calc (L_G + 1)⁻¹ * |inner ℝ e (F_ker u z p₁ - F_ker u z p₂)|
            ≤ (L_G + 1)⁻¹ * (‖e‖ * ‖F_ker u z p₁ - F_ker u z p₂‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hLG1_pos.le)
          _ ≤ (L_G + 1)⁻¹ * (L_G * dist p₁ p₂) := by
              rw [he_norm, one_mul]
              have hlp := (hF_ker_lip_p u z).dist_le_mul p₁ p₂
              rw [dist_eq_norm] at hlp
              exact mul_le_mul_of_nonneg_left hlp (inv_nonneg.mpr hLG1_pos.le)
          _ ≤ 1 * dist p₁ p₂ := by
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
              rw [inv_mul_le_iff₀ hLG1_pos]; linarith
          _ = dist p₁ p₂ := one_mul _
      have hint_f : Integrable (fun p ↦ F_ker u z p) (f (clampT u) : Measure (PhaseSpace d)) :=
        Integrable.of_bound (hF_ker_lip_p u z).continuous.aestronglyMeasurable
          (K 0 * (2 * Rv)) (.of_forall fun p ↦ hF_ker_norm u z p)
      have hint_ν : Integrable (fun p ↦ F_ker u z p)
          (νN_prob (clampT u) : Measure (PhaseSpace d)) :=
        Integrable.of_bound (hF_ker_lip_p u z).continuous.aestronglyMeasurable
          (K 0 * (2 * Rv)) (.of_forall fun p ↦ hF_ker_norm u z p)
      have hφ_int_f : Integrable φ (f (clampT u) : Measure (PhaseSpace d)) :=
        ((innerSL ℝ e).integrable_comp hint_f).const_mul (L_G + 1)⁻¹
      have hφ_int_ν : Integrable φ (νN_prob (clampT u) : Measure (PhaseSpace d)) :=
        ((innerSL ℝ e).integrable_comp hint_ν).const_mul (L_G + 1)⁻¹
      have hφ_diff : ∫ p, φ p ∂(f (clampT u) : Measure (PhaseSpace d)) -
          ∫ p, φ p ∂(νN_prob (clampT u) : Measure (PhaseSpace d)) = (L_G + 1)⁻¹ * ‖Δ‖ := by
        dsimp only [φ]
        rw [integral_const_mul, integral_const_mul, ← mul_sub]
        have hi1 : ∫ p, inner ℝ e (F_ker u z p) ∂(f (clampT u) : Measure (PhaseSpace d)) =
            inner ℝ e (∫ p, F_ker u z p ∂(f (clampT u) : Measure (PhaseSpace d))) :=
          (innerSL ℝ e).integral_comp_comm hint_f
        have hi2 : ∫ p, inner ℝ e (F_ker u z p) ∂(νN_prob (clampT u) : Measure (PhaseSpace d)) =
            inner ℝ e (∫ p, F_ker u z p ∂(νN_prob (clampT u) : Measure (PhaseSpace d))) :=
          (innerSL ℝ e).integral_comp_comm hint_ν
        rw [hi1, hi2, ← inner_sub_right]
        change (L_G + 1)⁻¹ * inner ℝ (‖Δ‖⁻¹ • Δ) Δ = (L_G + 1)⁻¹ * ‖Δ‖
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq]
        field_simp [hLG1_pos.ne', hΔ_pos.ne']
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        hφ_lip hφ_int_f hφ_int_ν
      rw [hφ_diff] at hkr
      have hfin := wassersteinEDist_one_ne_top_of_prod_closedBall
        (hf_supp_T _ (hclamp_mem u)) (hνN_supp_T _ (hclamp_mem u))
      have htoReal := (ENNReal.toReal_mono hfin hkr)
      rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hLG1_pos.le) hΔ_pos.le)] at htoReal
      exact (inv_mul_le_iff₀ hLG1_pos).mp htoReal
  -- Subdivide `[0, t]` into `m_steps` short subintervals
  let m_steps : ℕ := ⌈2 * T * Real.exp (L_vf_r * T) * (L_G + 1)⌉₊ + 1
  have hm_pos : 0 < m_steps := Nat.succ_pos _
  have hC1_eq : prop51WassersteinConst d (K 0) L_K γ T Rx Rv M₀ =
      (2 : ℝ) ^ m_steps * Real.exp (L_vf_r * T) := by
    unfold prop51WassersteinConst
    simp only [max_eq_left hRx_nn, max_eq_left hT.le, max_eq_left hRv_nn,
      max_eq_left hM₀_nn, max_eq_left hγ_pos.le, max_eq_left hK0_nn]
    rfl
  have hW0_eq : W_fn 0 = (TauCeti.wassersteinEDist 1
      (f₀ : Measure (PhaseSpace d)) μN₀).toReal := by
    dsimp only [W_fn, νN_prob, μN₀]
    rw [hclamp_eq ⟨le_rfl, hT.le⟩, hf_sol.1, hinter.1, hinter.2.1]
  intro t ht νNt
  dsimp only [νNt]
  rw [hC1_eq]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hC1_ge_one : 1 ≤ (2 : ℝ) ^ m_steps * Real.exp (L_vf_r * T) := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (2 : ℝ) ^ m_steps * Real.exp (L_vf_r * T) :=
          mul_le_mul (one_le_pow₀ (by norm_num))
            (Real.one_le_exp (mul_nonneg hLvf_pos.le hT.le)) zero_le_one (by positivity)
    have h0_id : (TauCeti.wassersteinEDist 1 (f 0 : Measure (PhaseSpace d))
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (Xf 0 i, Vf 0 i)))).toReal =
        (TauCeti.wassersteinEDist 1 (f₀ : Measure (PhaseSpace d)) μN₀).toReal := by
      rw [hf_sol.1, hinter.1, hinter.2.1]
    rw [h0_id]
    exact (one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right hC1_ge_one ENNReal.toReal_nonneg)
  · let h : ℝ := t / (m_steps : ℝ)
    have hm_cast_pos : (0 : ℝ) < (m_steps : ℝ) := Nat.cast_pos.mpr hm_pos
    have hh_pos : 0 < h := div_pos ht_pos hm_cast_pos
    have hh_le_T : h ≤ T := by
      calc t / (m_steps : ℝ) ≤ T / 1 :=
            div_le_div₀ hT.le ht.2 zero_lt_one (by exact_mod_cast hm_pos)
        _ = T := div_one T
    have hm_h : (m_steps : ℝ) * h = t := mul_div_cancel₀ t hm_cast_pos.ne'
    have hsmall : (L_G + 1) * h * Real.exp (L_vf_r * h) ≤ 1 / 2 := by
      have hexp_le : Real.exp (L_vf_r * h) ≤ Real.exp (L_vf_r * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh_le_T hLvf_pos.le)
      have hceil : 2 * T * Real.exp (L_vf_r * T) * (L_G + 1) ≤ (m_steps : ℝ) := by
        dsimp only [m_steps]
        push_cast
        linarith [Nat.le_ceil (2 * T * Real.exp (L_vf_r * T) * (L_G + 1))]
      have hprod :
          (2 * ((L_G + 1) * h * Real.exp (L_vf_r * h))) * (m_steps : ℝ) ≤ 1 * (m_steps : ℝ) := by
        calc (2 * ((L_G + 1) * h * Real.exp (L_vf_r * h))) * (m_steps : ℝ)
            = 2 * ((L_G + 1) * ((m_steps : ℝ) * h) * Real.exp (L_vf_r * h)) := by ring
          _ = 2 * ((L_G + 1) * t * Real.exp (L_vf_r * h)) := by rw [hm_h]
          _ ≤ 2 * ((L_G + 1) * T * Real.exp (L_vf_r * T)) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left ht.2 (by positivity))
                hexp_le (Real.exp_pos _).le (by positivity)
          _ = 2 * T * Real.exp (L_vf_r * T) * (L_G + 1) := by ring
          _ ≤ 1 * (m_steps : ℝ) := by rw [one_mul]; exact hceil
      have h2 := le_of_mul_le_mul_right hprod hm_cast_pos
      linarith
    have hW_flow {r : ℝ} (hr : r ∈ Icc 0 T) :
        (TauCeti.wassersteinEDist 1
          ((f₀ : Measure (PhaseSpace d)).map
            (ODE.nonautonomousFlow (v_one f) hvf_props.1 hvf_props.2.1 hvf_props.2.2 0 r))
          (μN₀.map
            (ODE.nonautonomousFlow (v_one νN_prob)
              hvν_props.1 hvν_props.2.1 hvν_props.2.2 0 r))).toReal = W_fn r := by
      rw [← congrFun (congrFun hΨf_eq 0) r, ← congrFun (congrFun hΨν_eq 0) r,
        ← hf_push r hr, ← hν_push r hr]
      dsimp only [W_fn]; rw [hclamp_eq hr]
    have hstep_one : ∀ k < m_steps,
        W_fn (((k + 1 : ℕ) : ℝ) * h) ≤
          (2 * Real.exp (L_vf_r * h)) * W_fn ((k : ℝ) * h) := by
      intro k hk
      set a : ℝ := (k : ℝ) * h
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith [hh_pos]
      have hb_sub : b - a = h := by dsimp only [a, b]; push_cast; ring
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
      have hbT : b ≤ T := by
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (m_steps : ℝ) := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * h ≤ (m_steps : ℝ) * h :=
              mul_le_mul_of_nonneg_right hk_le hh_pos.le
          _ = t := hm_h
          _ ≤ T := ht.2
      have haIcc : a ∈ Icc 0 T := ⟨ha0, hab.trans hbT⟩
      obtain ⟨r_star, hr_mem, hr_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hW_cont.continuousOn
      set M_k : ℝ := W_fn r_star
      have hMk_nn : 0 ≤ M_k := ENNReal.toReal_nonneg
      have hfin_a : TauCeti.wassersteinEDist 1
          ((f₀ : Measure (PhaseSpace d)).map
            (ODE.nonautonomousFlow (v_one f) hvf_props.1 hvf_props.2.1 hvf_props.2.2 0 a))
          (μN₀.map
            (ODE.nonautonomousFlow (v_one νN_prob)
              hvν_props.1 hvν_props.2.1 hvν_props.2.2 0 a)) ≠ ∞ := by
        rw [← congrFun (congrFun hΨf_eq 0) a, ← congrFun (congrFun hΨν_eq 0) a,
          ← hf_push a haIcc, ← hν_push a haIcc]
        exact wassersteinEDist_one_ne_top_of_prod_closedBall
          (hf_supp_T a haIcc) (hνN_supp_T a haIcc)
      have hsub_r := wasserstein_nonautonomousFlow_subinterval_le (v_one f) (v_one νN_prob)
        hvf_props.1 hvf_props.2.1 hvf_props.2.2 hvν_props.1 hvν_props.2.1 hvν_props.2.2
        hLvf_pos hab (D := (L_G + 1) * M_k) (by positivity)
        (fun u hu z ↦ (hKR_diff u ⟨ha0.trans hu.1, hu.2.trans hbT⟩ z).trans
          (mul_le_mul_of_nonneg_left (hr_max hu) (by positivity)))
        hfin_a r_star hr_mem
      have hrIcc : r_star ∈ Icc 0 T := ⟨ha0.trans hr_mem.1, hr_mem.2.trans hbT⟩
      rw [hW_flow hrIcc, hW_flow haIcc, hb_sub] at hsub_r
      change M_k ≤ Real.exp (L_vf_r * h) * W_fn a +
        ((L_G + 1) * M_k) * h * Real.exp (L_vf_r * h) at hsub_r
      have hinhom : ((L_G + 1) * M_k) * h * Real.exp (L_vf_r * h) ≤ M_k * (1 / 2) := by
        rw [show ((L_G + 1) * M_k) * h * Real.exp (L_vf_r * h) =
          M_k * ((L_G + 1) * h * Real.exp (L_vf_r * h)) by ring]
        exact mul_le_mul_of_nonneg_left hsmall hMk_nn
      have hMk_le : M_k ≤ (2 * Real.exp (L_vf_r * h)) * W_fn a := by linarith
      exact (hr_max ⟨hab, le_rfl⟩).trans hMk_le
    have hind : ∀ k ≤ m_steps,
        W_fn ((k : ℝ) * h) ≤ (2 * Real.exp (L_vf_r * h)) ^ k * W_fn 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk1
          calc W_fn (((k + 1 : ℕ) : ℝ) * h)
              ≤ (2 * Real.exp (L_vf_r * h)) * W_fn ((k : ℝ) * h) := hstep_one k hk1
            _ ≤ (2 * Real.exp (L_vf_r * h)) * ((2 * Real.exp (L_vf_r * h)) ^ k * W_fn 0) :=
                mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk1)) (by positivity)
            _ = (2 * Real.exp (L_vf_r * h)) ^ (k + 1) * W_fn 0 := by rw [pow_succ']; ring
    have hfinal := hind m_steps le_rfl
    rw [hm_h, hW0_eq] at hfinal
    have hWt_eq : W_fn t = (TauCeti.wassersteinEDist 1
        (f t : Measure (PhaseSpace d))
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ (Xf t i, Vf t i)))).toReal := by
      dsimp only [W_fn, νN_prob]; rw [hclamp_eq ht]
    rw [hWt_eq] at hfinal
    refine hfinal.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [show (m_steps : ℝ) * (L_vf_r * h) = L_vf_r * ((m_steps : ℝ) * h) by ring, hm_h]
    exact mul_le_mul_of_nonneg_left ht.2 hLvf_pos.le

end Proposition51Part1

end Papers.arxiv_2110_08099
end
