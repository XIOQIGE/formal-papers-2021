module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.ODE.Gronwall

/-!
# Controlled ODE Flows and Piecewise-Continuous Inputs

Foundational infrastructure for nonlinear controlled ODE trajectories on canonical Euclidean state
and input spaces `EuclideanSpace ℝ (Fin n_x)` and `EuclideanSpace ℝ (Fin n_u)`, tailored to
observability and Moving Horizon Estimation (`arXiv:2104.12328`, Section 2):

1. **Piecewise-continuous input trajectories (`MHE.IsPiecewiseContinuousInput`)**:
   admissible input signals on `[0, ∞)` with finite-partition piecewise continuity and one-sided
   regularity, compact-interval norm bounds, and `AEStronglyMeasurable` / `IntervalIntegrable`
   composition laws.
2. **Controlled ODE trajectories and global solution flow (`MHE.controlFlow`, `MHE.refTraj`)**:
   integral trajectories `MHE.IsControlSol`, Grönwall uniqueness `MHE.IsControlSol.unique`,
   cocycle/semigroup laws `MHE.controlFlow_trans` and `MHE.refTraj_eq_controlFlow`, and joint /
   uniform / Lipschitz continuity with respect to initial states.

## Main declarations

* `MHE.IsPiecewiseContinuousInput`, `MHE.IsPiecewiseContinuousInput.continuousWithinAt_zero`,
  `MHE.IsPiecewiseContinuousInput.of_continuousOn`, `MHE.isPiecewiseContinuousInput_const`,
  `MHE.IsPiecewiseContinuousInput.bddAbove_norm_Icc`,
  `MHE.IsPiecewiseContinuousInput.aestronglyMeasurableOn_Icc`,
  `MHE.IsPiecewiseContinuousInput.bddAbove_norm_comp_Icc`,
  `MHE.IsPiecewiseContinuousInput.aestronglyMeasurableOn_comp_Icc`,
  `MHE.IsPiecewiseContinuousInput.integrableOn_comp_Icc`,
  `MHE.IsPiecewiseContinuousInput.intervalIntegrable_comp`,
  `MHE.intervalIntegral_pos_of_pos_oneSided`.
* `MHE.IsControlSol`, `MHE.IsControlSol.apply_left`, `MHE.IsControlSol.mono_right`,
  `MHE.IsControlSol.unique`, `MHE.HasGlobalControlFlow`, `MHE.HasGlobalSystemFlow`,
  `MHE.controlFlow`, `MHE.refTraj`, `MHE.controlFlow_self`, `MHE.refTraj_zero`,
  `MHE.controlFlow_eq_of_isControlSol`, `MHE.isControlSol_controlFlow`, `MHE.controlFlow_trans`,
  `MHE.refTraj_eq_controlFlow`, `MHE.continuousOn_controlFlow`, `MHE.continuous_controlFlow_xi`,
  `MHE.lipschitzOn_controlFlow_closedBall`, `MHE.uniformContinuousOn_controlFlow_closedBall`.

## Source correspondence

- `ex_article.tex`, Section 2 (`\label{sec:observability}`,
  `\label{eq:general_dyn_continous_time}`, `\label{eq:reference_traj}`).

See `Papers.arxiv_2104_12328.Observability` for Sections 2–4.1 formalization notes.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2104_12328.MHE

/-! ## 1. Piecewise-Continuous Input Trajectories -/

section Inputs

variable {n_u : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}

/-- Piecewise-continuous control input trajectory `u : ℝ → EuclideanSpace ℝ (Fin n_u)` valued in
`U` on `[0, ∞)`, admitting finite open-subinterval continuous extensions on every `[0, T]` (`T > 0`)
and at least one-sided continuity at every `s ≥ 0` (eliminating isolated single-point spikes). -/
def IsPiecewiseContinuousInput (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) : Prop :=
  (∀ s ≥ 0, u s ∈ U) ∧
  (∀ T > 0, ∃ (k : ℕ) (τ : Fin (k + 1) → ℝ)
      (g : Fin k → ℝ → EuclideanSpace ℝ (Fin n_u)),
    StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last k) = T ∧
    ∀ i : Fin k, ContinuousOn (g i) (Icc (τ (Fin.castSucc i)) (τ i.succ)) ∧
      EqOn u (g i) (Ioo (τ (Fin.castSucc i)) (τ i.succ))) ∧
  (∀ s ≥ 0, ContinuousWithinAt u (Ici s) s ∨ (0 < s ∧ ContinuousWithinAt u (Iic s) s))

theorem isPiecewiseContinuousInput_def (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) :
    IsPiecewiseContinuousInput u U =
      ((∀ s ≥ 0, u s ∈ U) ∧
      (∀ T > 0, ∃ (k : ℕ) (τ : Fin (k + 1) → ℝ)
          (g : Fin k → ℝ → EuclideanSpace ℝ (Fin n_u)),
        StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last k) = T ∧
        ∀ i : Fin k, ContinuousOn (g i) (Icc (τ (Fin.castSucc i)) (τ i.succ)) ∧
          EqOn u (g i) (Ioo (τ (Fin.castSucc i)) (τ i.succ))) ∧
      (∀ s ≥ 0, ContinuousWithinAt u (Ici s) s ∨
        (0 < s ∧ ContinuousWithinAt u (Iic s) s))) := rfl

@[simp, grind =] theorem isPiecewiseContinuousInput_iff :
    IsPiecewiseContinuousInput u U ↔
      (∀ s ≥ 0, u s ∈ U) ∧
      (∀ T > 0, ∃ (k : ℕ) (τ : Fin (k + 1) → ℝ)
          (g : Fin k → ℝ → EuclideanSpace ℝ (Fin n_u)),
        StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last k) = T ∧
        ∀ i : Fin k, ContinuousOn (g i) (Icc (τ (Fin.castSucc i)) (τ i.succ)) ∧
          EqOn u (g i) (Ioo (τ (Fin.castSucc i)) (τ i.succ))) ∧
      (∀ s ≥ 0, ContinuousWithinAt u (Ici s) s ∨
        (0 < s ∧ ContinuousWithinAt u (Iic s) s)) := Iff.rfl

/-- Every `IsPiecewiseContinuousInput` is automatically right-continuous at `0`. -/
theorem IsPiecewiseContinuousInput.continuousWithinAt_zero
    (hu : IsPiecewiseContinuousInput u U) :
    ContinuousWithinAt u (Ici 0) 0 := by
  rcases hu.2.2 0 le_rfl with h | ⟨hlt, _⟩
  · exact h
  · exact (lt_irrefl 0 hlt).elim

/-- Any signal `u` continuous on `[0, ∞)` and valued in `U` on `[0, ∞)` is piecewise continuous. -/
theorem IsPiecewiseContinuousInput.of_continuousOn
    (hu_cont : ContinuousOn u (Ici 0)) (hu_mem : ∀ s ≥ 0, u s ∈ U) :
    IsPiecewiseContinuousInput u U := by
  refine ⟨hu_mem, fun T hT ↦ ⟨1, ![0, T], fun _ ↦ u, ?_, rfl, rfl, fun i ↦ ?_⟩,
    fun s hs ↦ Or.inl ((hu_cont s hs).mono fun t (ht : s ≤ t) ↦ hs.trans ht)⟩
  · rw [Fin.strictMono_iff_lt_succ]; intro i; rw [Subsingleton.elim i 0]; exact hT
  · rw [Subsingleton.elim i 0]; exact ⟨hu_cont.mono fun _ ht ↦ ht.1, eqOn_refl u _⟩

/-- Every constant input `fun _ ↦ u₀` with `u₀ ∈ U` is a piecewise-continuous input trajectory. -/
theorem isPiecewiseContinuousInput_const {u₀ : EuclideanSpace ℝ (Fin n_u)} (hu₀ : u₀ ∈ U) :
    IsPiecewiseContinuousInput (fun _ ↦ u₀) U :=
  IsPiecewiseContinuousInput.of_continuousOn continuousOn_const fun _ _ ↦ hu₀

private lemma mem_range_or_exists_mem_Ioo {k : ℕ} {τ : Fin (k + 1) → ℝ} {T s : ℝ}
    (h0 : τ 0 = 0) (hk : τ (Fin.last k) = T) (hs : s ∈ Icc 0 T) :
    s ∈ range τ ∨ ∃ i : Fin k, s ∈ Ioo (τ (Fin.castSucc i)) (τ i.succ) := by
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ τ j ≤ s
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 ▸ hs.1⟩⟩
  let j := S.max' hS_ne
  have hj_le : τ j ≤ s := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  rcases hj_le.eq_or_lt with h_eq | hj_lt
  · exact Or.inl ⟨j, h_eq⟩
  · have hj_ne : j ≠ Fin.last k := fun h ↦ by linarith [h ▸ hj_lt, hk, hs.2]
    obtain ⟨i, hi_eq⟩ := Fin.exists_castSucc_eq.mpr hj_ne
    rw [← hi_eq] at hj_lt
    have hlt' : j < i.succ := hi_eq ▸ i.castSucc_lt_succ
    exact Or.inr ⟨i, hj_lt, lt_of_not_ge fun hle ↦
      not_le_of_gt hlt' (S.le_max' i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))⟩

/-- Every piecewise-continuous input trajectory is bounded in norm on every compact interval
`[a, b] ⊆ [0, ∞)`, without requiring compactness of `U`. -/
theorem IsPiecewiseContinuousInput.bddAbove_norm_Icc
    (hu : IsPiecewiseContinuousInput u U) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ M ≥ 0, ∀ s ∈ Icc a b, ‖u s‖ ≤ M := by
  obtain ⟨k, τ, g, _, h0, hk, hg⟩ := hu.2.1 (b + 1) (by linarith)
  obtain ⟨M₁, hM₁⟩ := (finite_range fun j ↦ ‖u (τ j)‖).bddAbove
  choose C hC using fun i : Fin k ↦ isCompact_Icc.exists_bound_of_continuousOn (hg i).1
  obtain ⟨M₂, hM₂⟩ := (finite_range C).bddAbove
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun s hs ↦ ?_⟩
  have hsT : s ∈ Icc 0 (b + 1) := ⟨ha.trans hs.1, hs.2.trans (by linarith)⟩
  rcases mem_range_or_exists_mem_Ioo h0 hk hsT with ⟨j, rfl⟩ | ⟨i, hi⟩
  · exact (hM₁ ⟨j, rfl⟩).trans ((le_max_left M₁ M₂).trans (le_max_right _ _))
  · rw [(hg i).2 hi]
    exact ((hC i s (Ioo_subset_Icc_self hi)).trans (hM₂ ⟨i, rfl⟩)).trans
      ((le_max_right M₁ M₂).trans (le_max_right _ _))

/-- Every piecewise-continuous input trajectory is `AEStronglyMeasurable` on `[a, b]` (`0 ≤ a ≤ b`)
with respect to Lebesgue measure. -/
theorem IsPiecewiseContinuousInput.aestronglyMeasurableOn_Icc
    (hu : IsPiecewiseContinuousInput u U) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
  obtain ⟨k, τ, g, hτ, h0, hk, hg⟩ := hu.2.1 (b + 1) (by linarith)
  let v : ℝ → EuclideanSpace ℝ (Fin n_u) :=
    fun s ↦ ∑ i : Fin k, (Ioo (τ (Fin.castSucc i)) (τ i.succ)).indicator (g i) s
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc a b)) := by
    rw [show v = ∑ i : Fin k, (Ioo (τ (Fin.castSucc i)) (τ i.succ)).indicator (g i) by
      ext s x; simp [v]]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
    exact (((hg i).1.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).mono_measure (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
  refine hv_meas.congr ?_
  have hae_compl : ∀ᵐ s ∂volume.restrict (Icc a b), s ∉ range τ :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr ((finite_range τ).countable.measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_compl] with s hs hs_not_mem
  have hsT : s ∈ Icc 0 (b + 1) := ⟨ha.trans hs.1, hs.2.trans (by linarith)⟩
  rcases mem_range_or_exists_mem_Ioo h0 hk hsT with hmem | ⟨i₀, hi₀⟩
  · exact (hs_not_mem hmem).elim
  · simp only [v]
    rw [Finset.sum_eq_single i₀]
    · rw [indicator_of_mem hi₀, ((hg i₀).2 hi₀).symm]
    · intro j _ hj
      refine indicator_of_notMem (fun hj_mem ↦ hj ?_) (g j)
      rcases lt_trichotomy j i₀ with hlt | rfl | hgt
      · exact (not_lt_of_ge (hτ.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
          (hi₀.1.trans hj_mem.2)).elim
      · rfl
      · exact (not_lt_of_ge (hτ.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
          (hj_mem.1.trans hi₀.2)).elim
    · exact fun h ↦ (h (Finset.mem_univ i₀)).elim

/-- Norm bound on `[a, b]` for compositions `s ↦ ψ (γ s, u s)` of a continuous map `ψ` with a
continuous curve `γ` and a piecewise-continuous input `u`. -/
theorem IsPiecewiseContinuousInput.bddAbove_norm_comp_Icc {E F : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F] (hu : IsPiecewiseContinuousInput u U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b))
    {ψ : E × EuclideanSpace ℝ (Fin n_u) → F} (hψ : Continuous ψ) :
    ∃ C ≥ 0, ∀ s ∈ Icc a b, ‖ψ (γ s, u s)‖ ≤ C := by
  obtain ⟨M, _, hM⟩ := hu.bddAbove_norm_Icc ha hab
  have hK : IsCompact ((γ '' Icc a b) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n_u)) M) :=
    (isCompact_Icc.image_of_continuousOn hγ).prod (isCompact_closedBall 0 M)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun s hs ↦ (hC (γ s, u s) ⟨⟨s, hs, rfl⟩, ?_⟩).trans
    (le_max_left C 0)⟩
  simpa only [mem_closedBall_zero_iff] using hM s hs

/-- Strong measurability on `[a, b]` for compositions `s ↦ ψ (γ s, u s)`. -/
theorem IsPiecewiseContinuousInput.aestronglyMeasurableOn_comp_Icc {E F : Type*}
    [PseudoMetricSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    (hu : IsPiecewiseContinuousInput u U) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b))
    {ψ : E × EuclideanSpace ℝ (Fin n_u) → F} (hψ : Continuous ψ) :
    AEStronglyMeasurable (fun s ↦ ψ (γ s, u s)) (volume.restrict (Icc a b)) :=
  hψ.comp_aestronglyMeasurable
    ((hγ.aestronglyMeasurable measurableSet_Icc).prodMk (hu.aestronglyMeasurableOn_Icc ha hab))

/-- Bochner integrability on `Icc a b` (`0 ≤ a ≤ b`) for compositions `s ↦ ψ (γ s, u s)`. -/
theorem IsPiecewiseContinuousInput.integrableOn_comp_Icc {E F : Type*}
    [PseudoMetricSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    (hu : IsPiecewiseContinuousInput u U) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b))
    {ψ : E × EuclideanSpace ℝ (Fin n_u) → F} (hψ : Continuous ψ) :
    IntegrableOn (fun s ↦ ψ (γ s, u s)) (Icc a b) volume := by
  obtain ⟨C, _, hC⟩ := hu.bddAbove_norm_comp_Icc ha hab hγ hψ
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := C)).mono'
    (hu.aestronglyMeasurableOn_comp_Icc ha hab hγ hψ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hC s hs

/-- Interval integrability on `a..b` (`0 ≤ a ≤ b`) for compositions `s ↦ ψ (γ s, u s)`. -/
theorem IsPiecewiseContinuousInput.intervalIntegrable_comp {E F : Type*}
    [PseudoMetricSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    (hu : IsPiecewiseContinuousInput u U) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b))
    {ψ : E × EuclideanSpace ℝ (Fin n_u) → F} (hψ : Continuous ψ) :
    IntervalIntegrable (fun s ↦ ψ (γ s, u s)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hu.integrableOn_comp_Icc ha hab hγ hψ)

/-- Positivity of the integral of a nonnegative integrable function `φ` on `[a, b]` whenever
`0 < φ s` at a point `s ∈ [a, b]` of one-sided interior continuity. -/
theorem intervalIntegral_pos_of_pos_oneSided {φ : ℝ → ℝ} {a b s : ℝ}
    (hφ_int : IntegrableOn φ (Icc a b) volume) (hφ_nonneg : ∀ τ ∈ Icc a b, 0 ≤ φ τ)
    (hs : s ∈ Icc a b) (hpos : 0 < φ s)
    (hcont : (s < b ∧ ContinuousWithinAt φ (Ici s) s) ∨
      (a < s ∧ ContinuousWithinAt φ (Iic s) s)) :
    0 < ∫ τ in a..b, φ τ := by
  have hab : a ≤ b := hs.1.trans hs.2
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rcases hcont with ⟨hsb, hR⟩ | ⟨has, hL⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hR (Ioi_mem_nhds (half_lt_self hpos)))
    let r := min (s + δ / 2) b
    have hsr : s < r := lt_min (by linarith) hsb
    have hsub : Icc s r ⊆ Icc a b := Icc_subset_Icc hs.1 (min_le_right _ _)
    have hlow : (r - s) * (φ s / 2) ≤ ∫ τ in Icc s r, φ τ := by
      have hconst := setIntegral_const (μ := volume) (s := Icc s r) (φ s / 2)
      rw [Real.volume_real_Icc_of_le hsr.le, smul_eq_mul] at hconst
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hφ_int.mono_set hsub) measurableSet_Icc fun τ hτ ↦ le_of_lt (hball ⟨?_, hτ.1⟩)
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      linarith [hτ.2, min_le_left (s + δ / 2) b]
    have hmono : ∫ τ in Icc s r, φ τ ≤ ∫ τ in Icc a b, φ τ :=
      setIntegral_mono_set hφ_int
        ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ hφ_nonneg τ hτ) hsub.eventuallySubset
    exact (mul_pos (sub_pos.mpr hsr) (half_pos hpos)).trans_le (hlow.trans hmono)
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hL (Ioi_mem_nhds (half_lt_self hpos)))
    let l := max a (s - δ / 2)
    have hls : l < s := max_lt has (by linarith)
    have hsub : Icc l s ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) hs.2
    have hlow : (s - l) * (φ s / 2) ≤ ∫ τ in Icc l s, φ τ := by
      have hconst := setIntegral_const (μ := volume) (s := Icc l s) (φ s / 2)
      rw [Real.volume_real_Icc_of_le hls.le, smul_eq_mul] at hconst
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hφ_int.mono_set hsub) measurableSet_Icc fun τ hτ ↦ le_of_lt (hball ⟨?_, hτ.2⟩)
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
      linarith [hτ.1, le_max_right a (s - δ / 2)]
    have hmono : ∫ τ in Icc l s, φ τ ≤ ∫ τ in Icc a b, φ τ :=
      setIntegral_mono_set hφ_int
        ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ hφ_nonneg τ hτ) hsub.eventuallySubset
    exact (mul_pos (sub_pos.mpr hls) (half_pos hpos)).trans_le (hlow.trans hmono)

end Inputs

/-! ## 2. Nonlinear Controlled ODE Trajectories and Global Flow -/

section Flow

variable {n_x n_u : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}

/-- Integral solution `γ` of the controlled ODE `x' = f(x, u)` on `[s₁, s₂]` starting from `ξ` at
time `s₁`. -/
def IsControlSol
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x))
    (γ : ℝ → EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ContinuousOn γ (Icc s₁ s₂) ∧ ∀ s ∈ Icc s₁ s₂, γ s = ξ + ∫ τ in s₁..s, f (γ τ, u τ)

theorem isControlSol_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x))
    (γ : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsControlSol f u s₁ s₂ ξ γ =
      (ContinuousOn γ (Icc s₁ s₂) ∧ ∀ s ∈ Icc s₁ s₂, γ s = ξ + ∫ τ in s₁..s, f (γ τ, u τ)) := rfl

@[simp, grind =] theorem isControlSol_iff {s₁ s₂ : ℝ} {ξ : EuclideanSpace ℝ (Fin n_x)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n_x)} :
    IsControlSol f u s₁ s₂ ξ γ ↔
      ContinuousOn γ (Icc s₁ s₂) ∧ ∀ s ∈ Icc s₁ s₂, γ s = ξ + ∫ τ in s₁..s, f (γ τ, u τ) := Iff.rfl

theorem IsControlSol.apply_left {s₁ s₂ : ℝ} {ξ : EuclideanSpace ℝ (Fin n_x)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n_x)} (hγ : IsControlSol f u s₁ s₂ ξ γ) (hs : s₁ ≤ s₂) :
    γ s₁ = ξ := by simpa using hγ.2 s₁ ⟨le_rfl, hs⟩

theorem IsControlSol.mono_right {s₁ s₂ s₃ : ℝ} {ξ : EuclideanSpace ℝ (Fin n_x)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n_x)} (hγ : IsControlSol f u s₁ s₃ ξ γ) (hs₂₃ : s₂ ≤ s₃) :
    IsControlSol f u s₁ s₂ ξ γ :=
  ⟨hγ.1.mono (Icc_subset_Icc_right hs₂₃), fun s hs ↦ hγ.2 s ⟨hs.1, hs.2.trans hs₂₃⟩⟩

private lemma exists_lipschitz_fst_closedBall (hf : ContDiff ℝ 1 f) (Rx Ru : ℝ) :
    ∃ L ≥ 0, ∀ x₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_x)) Rx,
      ∀ x₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_x)) Rx,
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru,
        ‖f (x₁, v) - f (x₂, v)‖ ≤ L * ‖x₁ - x₂‖ := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall 0 Rx).prod (convex_closedBall 0 Ru))
    ((isCompact_closedBall 0 Rx).prod (isCompact_closedBall 0 Ru))
  refine ⟨L, L.coe_nonneg, fun x₁ hx₁ x₂ hx₂ v hv ↦ ?_⟩
  have hle := hL.norm_sub_le (x := (x₁, v)) (y := (x₂, v)) ⟨hx₁, hv⟩ ⟨hx₂, hv⟩
  have hnorm : ‖(x₁, v) - (x₂, v)‖ = ‖x₁ - x₂‖ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  rwa [hnorm] at hle

private lemma norm_sub_le_mul_exp_of_isControlSol_mem {s₁ s₂ Rx Ru L : ℝ}
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hf_cont : Continuous f) (hu : IsPiecewiseContinuousInput u U) (hs₁ : 0 ≤ s₁) (hL : 0 ≤ L)
    (hlip : ∀ x₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_x)) Rx,
      ∀ x₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_x)) Rx,
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru,
        ‖f (x₁, v) - f (x₂, v)‖ ≤ L * ‖x₁ - x₂‖)
    (hu_mem : ∀ s ∈ Icc s₁ s₂, u s ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru)
    (hγ₁ : IsControlSol f u s₁ s₂ ξ₁ γ₁) (hγ₂ : IsControlSol f u s₁ s₂ ξ₂ γ₂)
    (hγ₁_mem : ∀ s ∈ Icc s₁ s₂, γ₁ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_x)) Rx)
    (hγ₂_mem : ∀ s ∈ Icc s₁ s₂, γ₂ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_x)) Rx) :
    ∀ s ∈ Icc s₁ s₂, ‖γ₁ s - γ₂ s‖ ≤ ‖ξ₁ - ξ₂‖ * Real.exp (L * (s - s₁)) := by
  refine TauCeti.le_mul_exp_of_le_add_mul_integral (hγ₁.1.sub hγ₂.1).norm hL fun s hs ↦ ?_
  have hint₁ := hu.intervalIntegrable_comp hs₁ hs.1 (hγ₁.1.mono (Icc_subset_Icc_right hs.2)) hf_cont
  have hint₂ := hu.intervalIntegrable_comp hs₁ hs.1 (hγ₂.1.mono (Icc_subset_Icc_right hs.2)) hf_cont
  have hint₃ : IntervalIntegrable (fun τ ↦ L * ‖γ₁ τ - γ₂ τ‖) volume s₁ s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (((hγ₁.1.sub hγ₂.1).norm.const_mul L).mono (Icc_subset_Icc_right hs.2)).integrableOn_Icc
  rw [hγ₁.2 s hs, hγ₂.2 s hs, add_sub_add_comm, ← intervalIntegral.integral_sub hint₁ hint₂]
  calc
    ‖(ξ₁ - ξ₂) + ∫ τ in s₁..s, (f (γ₁ τ, u τ) - f (γ₂ τ, u τ))‖
      ≤ ‖ξ₁ - ξ₂‖ + ‖∫ τ in s₁..s, (f (γ₁ τ, u τ) - f (γ₂ τ, u τ))‖ := norm_add_le _ _
    _ ≤ ‖ξ₁ - ξ₂‖ + ∫ τ in s₁..s, ‖f (γ₁ τ, u τ) - f (γ₂ τ, u τ)‖ := by
      gcongr; exact intervalIntegral.norm_integral_le_integral_norm hs.1
    _ ≤ ‖ξ₁ - ξ₂‖ + ∫ τ in s₁..s, L * ‖γ₁ τ - γ₂ τ‖ := by
      gcongr
      refine intervalIntegral.integral_mono_on hs.1 (hint₁.sub hint₂).norm hint₃ fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc s₁ s₂ := ⟨hτ.1, hτ.2.trans hs.2⟩
      exact hlip (γ₁ τ) (hγ₁_mem τ hτ') (γ₂ τ) (hγ₂_mem τ hτ') (u τ) (hu_mem τ hτ')
    _ = ‖ξ₁ - ξ₂‖ + L * ∫ τ in s₁..s, ‖γ₁ τ - γ₂ τ‖ := by
      rw [intervalIntegral.integral_const_mul]

/-- **Grönwall uniqueness for controlled ODEs**: for `C¹` dynamics `f` and piecewise-continuous `u`,
any two integral solutions on `[s₁, s₂]` (`0 ≤ s₁ ≤ s₂`) from the same initial state coincide. -/
theorem IsControlSol.unique {s₁ s₂ : ℝ} {ξ : EuclideanSpace ℝ (Fin n_x)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n_x)} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hγ₁ : IsControlSol f u s₁ s₂ ξ γ₁) (hγ₂ : IsControlSol f u s₁ s₂ ξ γ₂) :
    EqOn γ₁ γ₂ (Icc s₁ s₂) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ₁.1
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ₂.1
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc hs₁ hs₁₂
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_fst_closedBall hf (max R₁ R₂) Ru
  have hbound := norm_sub_le_mul_exp_of_isControlSol_mem hf.continuous hu hs₁ hL hlip
    (fun s hs ↦ by simpa only [mem_closedBall_zero_iff] using hRu s hs) hγ₁ hγ₂
    (fun s hs ↦ by simpa only [mem_closedBall_zero_iff] using (hR₁ s hs).trans (le_max_left _ _))
    (fun s hs ↦ by simpa only [mem_closedBall_zero_iff] using (hR₂ s hs).trans (le_max_right _ _))
  intro s hs
  have h0 := hbound s hs
  rwa [sub_self, norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h0

/-- Existence of forward integral solutions on `[s₁, s₂]` for all `0 ≤ s₁ ≤ s₂` and initial states
`ξ` under a fixed input trajectory `u`. -/
def HasGlobalControlFlow
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → ∀ ξ, ∃ γ, IsControlSol f u s₁ s₂ ξ γ

theorem hasGlobalControlFlow_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    HasGlobalControlFlow f u =
      (∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → ∀ ξ, ∃ γ, IsControlSol f u s₁ s₂ ξ γ) := rfl

@[simp, grind =] theorem hasGlobalControlFlow_iff :
    HasGlobalControlFlow f u ↔
      ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → ∀ ξ, ∃ γ, IsControlSol f u s₁ s₂ ξ γ := Iff.rfl

/-- System-wide forward completeness across all piecewise-continuous inputs valued in `U`. -/
def HasGlobalSystemFlow
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) : Prop :=
  ∀ u, IsPiecewiseContinuousInput u U → HasGlobalControlFlow f u

theorem hasGlobalSystemFlow_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) :
    HasGlobalSystemFlow f U = (∀ u, IsPiecewiseContinuousInput u U → HasGlobalControlFlow f u) :=
  rfl

@[simp, grind =] theorem hasGlobalSystemFlow_iff :
    HasGlobalSystemFlow f U ↔ ∀ u, IsPiecewiseContinuousInput u U → HasGlobalControlFlow f u :=
  Iff.rfl

/-- Solution flow `φ_f(s₂; s₁, ξ, u)` of `x' = f(x, u)` at time `s₂` starting from `ξ` at initial
time `s₁`, defaulting to `ξ` outside `0 ≤ s₁ ≤ s₂` or when no solution exists. -/
noncomputable def controlFlow
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₂ s₁ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n_x)) : EuclideanSpace ℝ (Fin n_x) :=
  @dite _ (0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ ∃ γ, IsControlSol f u s₁ s₂ ξ γ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.2.2 s₂) (fun _ ↦ ξ)

theorem controlFlow_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₂ s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    controlFlow f u s₂ s₁ ξ =
      @dite _ (0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ ∃ γ, IsControlSol f u s₁ s₂ ξ γ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.2.2 s₂) (fun _ ↦ ξ) := rfl

/-- Reference state trajectory `x(t) := φ_f(t; 0, x₀, u)` starting from `x₀` at initial time `0`. -/
noncomputable def refTraj
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n_x) :=
  controlFlow f u t 0 x₀

theorem refTraj_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℝ) :
    refTraj f u x₀ t = controlFlow f u t 0 x₀ := rfl

@[simp, grind =] theorem controlFlow_self
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    controlFlow f u s₁ s₁ ξ = ξ := by
  classical
  rw [controlFlow_def]
  split_ifs with h
  · exact (Classical.choose_spec h.2.2).apply_left le_rfl
  · rfl

@[simp, grind =] theorem refTraj_zero
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    refTraj f u x₀ 0 = x₀ :=
  controlFlow_self f u 0 x₀

/-- Under `C¹` regularity of `f` and piecewise continuity of `u`, any integral solution `γ` on
`[s₁, s₂]` (`0 ≤ s₁ ≤ s₂`) agrees with `s ↦ controlFlow f u s s₁ ξ` across all `s ∈ [s₁, s₂]`. -/
theorem controlFlow_eq_of_isControlSol {s₁ s₂ : ℝ} {ξ : EuclideanSpace ℝ (Fin n_x)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n_x)} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hs₁ : 0 ≤ s₁) (hγ : IsControlSol f u s₁ s₂ ξ γ) :
    ∀ s ∈ Icc s₁ s₂, controlFlow f u s s₁ ξ = γ s := by
  intro s hs
  have hγs : IsControlSol f u s₁ s ξ γ := hγ.mono_right hs.2
  have hex : 0 ≤ s₁ ∧ s₁ ≤ s ∧ ∃ γ', IsControlSol f u s₁ s ξ γ' := ⟨hs₁, hs.1, γ, hγs⟩
  rw [controlFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex.2.2).unique hf hu hs₁ hs.1 hγs ⟨hs.1, le_rfl⟩

/-- Under `HasGlobalControlFlow f u`, `s ↦ controlFlow f u s s₁ ξ` is the unique integral solution
of `x' = f(x, u)` on `[s₁, s₂]` (`0 ≤ s₁ ≤ s₂`). -/
theorem isControlSol_controlFlow {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    IsControlSol f u s₁ s₂ ξ (fun s ↦ controlFlow f u s s₁ ξ) := by
  obtain ⟨γ, hγ⟩ := hflow hs₁ hs₁₂ ξ
  have heq : EqOn (fun s ↦ controlFlow f u s s₁ ξ) γ (Icc s₁ s₂) :=
    controlFlow_eq_of_isControlSol hf hu hs₁ hγ
  refine ⟨hγ.1.congr heq, fun s hs ↦ ?_⟩
  rw [heq hs, hγ.2 s hs]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hs.1] at hτ
  rw [heq ⟨hτ.1, hτ.2.trans hs.2⟩]

/-- Cocycle (semigroup) property of `controlFlow`: for `0 ≤ s₁ ≤ s₂ ≤ s₃`, flowing from `s₁` to
`s₂` and then from `s₂` to `s₃` equals flowing directly from `s₁` to `s₃`. -/
theorem controlFlow_trans {s₁ s₂ s₃ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂₃ : s₂ ≤ s₃) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    controlFlow f u s₃ s₂ (controlFlow f u s₂ s₁ ξ) = controlFlow f u s₃ s₁ ξ := by
  have hγ := isControlSol_controlFlow hf hu hflow hs₁ (hs₁₂.trans hs₂₃) ξ
  have hγ_tail : IsControlSol f u s₂ s₃ (controlFlow f u s₂ s₁ ξ)
      (fun s ↦ controlFlow f u s s₁ ξ) := by
    refine ⟨hγ.1.mono (Icc_subset_Icc_left hs₁₂), fun s hs ↦ ?_⟩
    have hint₁ := hu.intervalIntegrable_comp hs₁ hs₁₂
      (hγ.1.mono (Icc_subset_Icc_right hs₂₃)) hf.continuous
    have hint₂ := hu.intervalIntegrable_comp (hs₁.trans hs₁₂) hs.1
      (hγ.1.mono (Icc_subset_Icc hs₁₂ hs.2)) hf.continuous
    have h1 := hγ.2 s ⟨hs₁₂.trans hs.1, hs.2⟩
    have h2 := hγ.2 s₂ ⟨hs₁₂, hs₂₃⟩
    dsimp only at h1 h2 ⊢
    rw [h1, h2, add_assoc, intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  exact controlFlow_eq_of_isControlSol hf hu (hs₁.trans hs₁₂) hγ_tail s₃ ⟨hs₂₃, le_rfl⟩

/-- Rolling-horizon representation of `refTraj`: for `T ≤ t` and `s ∈ [t - T, t]`,
`refTraj f u x₀ s = controlFlow f u s (t - T) (refTraj f u x₀ (t - T))`. -/
theorem refTraj_eq_controlFlow {T t s : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (hTt : T ≤ t)
    (hs : s ∈ Icc (t - T) t) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    refTraj f u x₀ s = controlFlow f u s (t - T) (refTraj f u x₀ (t - T)) :=
  (controlFlow_trans hf hu hflow le_rfl (sub_nonneg.mpr hTt) hs.1 x₀).symm

private lemma exists_local_lipschitz_controlFlow {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ₀ : EuclideanSpace ℝ (Fin n_x)) :
    ∃ δ > 0, ∃ C > 0, ∀ ξ, ‖ξ - ξ₀‖ < δ → ∀ s ∈ Icc s₁ s₂,
      ‖controlFlow f u s s₁ ξ - controlFlow f u s s₁ ξ₀‖ ≤ C * ‖ξ - ξ₀‖ := by
  let γ₀ := fun s ↦ controlFlow f u s s₁ ξ₀
  have hγ₀ := isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ₀
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ₀.1
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc hs₁ hs₁₂
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_fst_closedBall hf (max B₀ 0 + 1) Ru
  let C := Real.exp (L * (s₂ - s₁))
  have hC_pos : 0 < C := Real.exp_pos _
  refine ⟨1 / (2 * C), by positivity, C, hC_pos, fun ξ hξ ↦ ?_⟩
  let γ := fun s ↦ controlFlow f u s s₁ ξ
  have hγ := isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ
  have hstay : ∀ s ∈ Icc s₁ s₂, ‖γ s - γ₀ s‖ ≤ 1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨s_bad, hs_bad, hgt_one⟩ := hnot
    let A : Set ℝ := {s ∈ Icc s₁ s₂ | 1 ≤ ‖γ s - γ₀ s‖}
    have hA_closed : IsClosed A :=
      ((hγ.1.sub hγ₀.1).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf A
    have ht_mem : tstar ∈ A :=
      hA_closed.csInf_mem ⟨s_bad, hs_bad, hgt_one.le⟩ ⟨s₁, fun _ h ↦ h.1.1⟩
    have hinit_lt : ‖ξ - ξ₀‖ < 1 := hξ.trans <| (div_lt_one (by positivity)).mpr <|
      by linarith [Real.one_le_exp (mul_nonneg hL (sub_nonneg.mpr hs₁₂))]
    have hle_before : ∀ s ∈ Icc s₁ tstar, ‖γ s - γ₀ s‖ ≤ 1 := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt
      · by_contra hgt
        have hlt_s₁ : s₁ < tstar := lt_of_le_of_ne ht_mem.1.1 fun heq ↦ by
          have := ht_mem.2; rw [← heq] at this
          simp only [γ, γ₀, controlFlow_self] at this; linarith
        have hnhds : (𝓝[Ico s₁ tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hlt_s₁]; infer_instance
        have hlim : ‖γ tstar - γ₀ tstar‖ ≤ 1 := le_of_tendsto
          (((hγ.1.sub hγ₀.1).norm tstar ht_mem.1).mono
            fun r (hr : r ∈ Ico s₁ tstar) ↦ ⟨hr.1, hr.2.le.trans ht_mem.1.2⟩)
          (eventually_nhdsWithin_of_forall fun r hr ↦ le_of_not_gt fun hcontr ↦
            not_le_of_gt hr.2 (csInf_le ⟨s₁, fun _ h ↦ h.1.1⟩
              ⟨⟨hr.1, hr.2.le.trans ht_mem.1.2⟩, hcontr.le⟩))
        linarith [not_le.mp hgt]
      · exact le_of_not_gt fun hcontr ↦
          not_le_of_gt hlt (csInf_le ⟨s₁, fun _ h ↦ h.1.1⟩
            ⟨⟨hs.1, hlt.le.trans ht_mem.1.2⟩, hcontr.le⟩)
    have hgr := norm_sub_le_mul_exp_of_isControlSol_mem hf.continuous hu hs₁ hL hlip
      (fun s hs ↦ by
        simpa only [mem_closedBall_zero_iff] using hRu s ⟨hs.1, hs.2.trans ht_mem.1.2⟩)
      (hγ.mono_right ht_mem.1.2) (hγ₀.mono_right ht_mem.1.2)
      (fun s hs ↦ by
        rw [mem_closedBall_zero_iff]
        have htri : ‖γ s‖ ≤ ‖γ₀ s‖ + ‖γ s - γ₀ s‖ := by
          simpa using norm_add_le (γ₀ s) (γ s - γ₀ s)
        linarith [hB₀ s ⟨hs.1, hs.2.trans ht_mem.1.2⟩, hle_before s hs, le_max_left B₀ 0])
      (fun s hs ↦ by
        rw [mem_closedBall_zero_iff]
        linarith [hB₀ s ⟨hs.1, hs.2.trans ht_mem.1.2⟩, le_max_left B₀ 0])
      tstar ⟨ht_mem.1.1, le_rfl⟩
    have hexp_le : Real.exp (L * (tstar - s₁)) ≤ C :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht_mem.1.2]) hL)
    have hprod_lt : ‖ξ - ξ₀‖ * C < 1 / 2 := by
      linarith [(lt_div_iff₀ (mul_pos two_pos hC_pos)).mp hξ]
    nlinarith [ht_mem.2, mul_le_mul_of_nonneg_left hexp_le (norm_nonneg (ξ - ξ₀))]
  intro s hs
  have hgr := norm_sub_le_mul_exp_of_isControlSol_mem hf.continuous hu hs₁ hL hlip
    (fun τ hτ ↦ by simpa only [mem_closedBall_zero_iff] using hRu τ hτ) hγ hγ₀
    (fun τ hτ ↦ by
      rw [mem_closedBall_zero_iff]
      have htri : ‖γ τ‖ ≤ ‖γ₀ τ‖ + ‖γ τ - γ₀ τ‖ := by
        simpa using norm_add_le (γ₀ τ) (γ τ - γ₀ τ)
      linarith [hB₀ τ hτ, hstay τ hτ, le_max_left B₀ 0])
    (fun τ hτ ↦ by rw [mem_closedBall_zero_iff]; linarith [hB₀ τ hτ, le_max_left B₀ 0]) s hs
  have hexp_le : Real.exp (L * (s - s₁)) ≤ C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL)
  calc
    ‖γ s - γ₀ s‖ ≤ ‖ξ - ξ₀‖ * Real.exp (L * (s - s₁)) := hgr
    _ ≤ ‖ξ - ξ₀‖ * C := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
    _ = C * ‖ξ - ξ₀‖ := mul_comm _ _

/-- Joint continuity of `(s, ξ) ↦ controlFlow f u s s₁ ξ` on `[s₁, s₂] × ℝ^{n_x}`
(`0 ≤ s₁ ≤ s₂`). -/
theorem continuousOn_controlFlow {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n_x) ↦ controlFlow f u p.1 s₁ p.2)
      (Icc s₁ s₂ ×ˢ univ) := by
  rintro ⟨s₀, ξ₀⟩ ⟨hs₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, C, hC, hlip⟩ := exists_local_lipschitz_controlFlow hf hu hflow hs₁ hs₁₂ ξ₀
  have hγ₀ := (isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ₀).1 s₀ hs₀
  obtain ⟨δ₂, hδ₂, hcont_t⟩ := Metric.continuousWithinAt_iff.mp hγ₀ (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ (ε / (2 * C))) δ₂, lt_min (lt_min hδ₁ (by positivity)) hδ₂, ?_⟩
  rintro ⟨s, ξ⟩ ⟨hs, _⟩ hdist
  have hs_dist : dist s s₀ < δ₂ :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hξ_dist : ‖ξ - ξ₀‖ < min δ₁ (ε / (2 * C)) := by
    simpa only [dist_eq_norm] using
      (le_max_right (dist s s₀) (dist ξ ξ₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have h1 := hlip ξ (hξ_dist.trans_le (min_le_left _ _)) s hs
  have h2 : dist (controlFlow f u s s₁ ξ₀) (controlFlow f u s₀ s₁ ξ₀) < ε / 2 :=
    hcont_t hs hs_dist
  have hCξ : C * ‖ξ - ξ₀‖ < ε / 2 := by
    linarith [(lt_div_iff₀ (mul_pos two_pos hC)).mp (hξ_dist.trans_le (min_le_right _ _))]
  rw [dist_eq_norm] at h2 ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (controlFlow f u s s₁ ξ) (controlFlow f u s s₁ ξ₀) (controlFlow f u s₀ s₁ ξ₀)]

/-- Continuity of `ξ ↦ controlFlow f u s s₁ ξ` for arbitrary `s, s₁ : ℝ`. -/
theorem continuous_controlFlow_xi (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hflow : HasGlobalControlFlow f u) (s s₁ : ℝ) :
    Continuous (fun ξ ↦ controlFlow f u s s₁ ξ) := by
  by_cases h : 0 ≤ s₁ ∧ s₁ ≤ s
  · exact (continuousOn_controlFlow hf hu hflow h.1 h.2).comp_continuous
      (continuous_const.prodMk continuous_id) fun ξ ↦ ⟨⟨h.2, le_rfl⟩, trivial⟩
  · have heq : (fun ξ ↦ controlFlow f u s s₁ ξ) = id := by
      ext ξ; rw [controlFlow_def, dite_eq_right (fun hc ↦ h ⟨hc.1, hc.2.1⟩)]; rfl
    rw [heq]; exact continuous_id

/-- Uniform Lipschitz continuity of `ξ ↦ controlFlow f u s s₁ ξ` on `closedBall ξ₀ R` uniformly
across all `s ∈ [s₁, s₂]`. -/
theorem lipschitzOn_controlFlow_closedBall {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ₀ : EuclideanSpace ℝ (Fin n_x)) (R : ℝ) :
    ∃ C > 0, ∀ ξ₁ ∈ closedBall ξ₀ R, ∀ ξ₂ ∈ closedBall ξ₀ R, ∀ s ∈ Icc s₁ s₂,
      ‖controlFlow f u s s₁ ξ₁ - controlFlow f u s s₁ ξ₂‖ ≤ C * ‖ξ₁ - ξ₂‖ := by
  have hK : IsCompact (Icc s₁ s₂ ×ˢ closedBall ξ₀ R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨Rx, hRx⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_controlFlow hf hu hflow hs₁ hs₁₂).mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc hs₁ hs₁₂
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_fst_closedBall hf Rx Ru
  refine ⟨Real.exp (L * (s₂ - s₁)), Real.exp_pos _, fun ξ₁ hξ₁ ξ₂ hξ₂ s hs ↦ ?_⟩
  have hgr := norm_sub_le_mul_exp_of_isControlSol_mem hf.continuous hu hs₁ hL hlip
    (fun τ hτ ↦ by simpa only [mem_closedBall_zero_iff] using hRu τ hτ)
    (isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ₁)
    (isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ₂)
    (fun τ hτ ↦ by simpa only [mem_closedBall_zero_iff] using hRx (τ, ξ₁) ⟨hτ, hξ₁⟩)
    (fun τ hτ ↦ by simpa only [mem_closedBall_zero_iff] using hRx (τ, ξ₂) ⟨hτ, hξ₂⟩) s hs
  have hexp : Real.exp (L * (s - s₁)) ≤ Real.exp (L * (s₂ - s₁)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL)
  exact hgr.trans ((mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- Uniform continuity of `(s, ξ) ↦ controlFlow f u s s₁ ξ` on `[s₁, s₂] × closedBall ξ₀ R`. -/
theorem uniformContinuousOn_controlFlow_closedBall {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ₀ : EuclideanSpace ℝ (Fin n_x)) (R : ℝ) :
    UniformContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n_x) ↦ controlFlow f u p.1 s₁ p.2)
      (Icc s₁ s₂ ×ˢ closedBall ξ₀ R) :=
  (isCompact_Icc.prod (isCompact_closedBall ξ₀ R)).uniformContinuousOn_of_continuous
    ((continuousOn_controlFlow hf hu hflow hs₁ hs₁₂).mono (prod_mono Subset.rfl (subset_univ _)))

end Flow

end Papers.arxiv_2104_12328.MHE
