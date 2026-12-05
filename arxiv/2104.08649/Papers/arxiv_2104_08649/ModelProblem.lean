module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan H. Vogt and Sarah Strikwerda, "Solving
   Bang-Bang Problems Using The Immersed Interface Method and Integer Programming",
   arXiv:2104.08649 (v1), https://arxiv.org/abs/2104.08649. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.ImmersedInterface
public import PaperLib.Optimization.Control.DirectTranscription
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Bang-Bang Optimal Control Model Problem: State, Adjoint, and Objective

Formalization of the temperature tracking bang-bang optimal control problem, restricted strong
state and adjoint ODEs, continuous piecewise-$C^1$ integral solutions, piecewise-$C^2$
regularity, exact interface jump identities, and reduced tracking objective.

## Main declarations

- **Partition & control**: `uniformNode`, `uniformNode_def`, `uniformNode_zero`,
  `uniformNode_self`, `uniformNode_succ_sub`, `strictMono_uniformNode`, `monotone_uniformNode`,
  `uniformNode_mem_Icc`, `bangControl`, `bangControl_def`,
  `bangControl_eq_sum_indicator`, `bangControl_apply_of_mem_Ioo`, `bangControl_apply_node`,
  `bangControl_add`, `bangControl_smul`, `bangControl_mem_Icc`, `intervalIntegrable_bangControl`,
  `continuousAt_bangControl_of_ne_node`.
- **State & adjoint**: `exactState`, `exactState_def`, `exactState_zero`,
  `continuousOn_exactState`, `hasDerivAt_exactState_of_continuousAt`, `isPiecewiseC1On_exactState`,
  `isPiecewiseC1On_exactState_of_continuousOn`, `eq_exactState_of_isPiecewiseC1On`,
  `exactState_add_smul`, `hasDerivAt_exactState_of_mem_Ioo`, `deriv_exactState_eq`,
  `continuousOn_exactState_deriv_piece`, `hasDerivAt_deriv_exactState_of_mem_Ioo`,
  `contDiffOn_exactState_two_piece`, `abs_exactState_le`, `abs_deriv_deriv_exactState_le`,
  `jumpAt_exactState_eq_zero`, `derivJumpAt_exactState_eq`, `exactAdjoint`,
  `exactAdjoint_def`, `exactAdjoint_right`, `continuousOn_exactAdjoint`,
  `hasDerivAt_exactAdjoint_of_continuousAt`, `isPiecewiseC1On_exactAdjoint`,
  `isPiecewiseC1On_exactAdjoint_of_continuousOn`, `eq_exactAdjoint_of_isPiecewiseC1On`,
  `hasDerivAt_exactAdjoint_of_mem_Ioo`, `deriv_exactAdjoint_eq`,
  `continuousOn_exactAdjoint_deriv_piece`, `hasDerivAt_deriv_exactAdjoint_of_mem_Ioo`,
  `contDiffOn_exactAdjoint_two_piece`, `abs_exactAdjoint_le`, `abs_deriv_deriv_exactAdjoint_le`,
  `backwardJumpAt_exactAdjoint_eq_zero`, `backwardDerivJumpAt_exactAdjoint_eq`,
  `backwardDerivJumpAt_exactAdjoint_eq_of_continuousOn`.
- **Objective**: `trackingObj`, `trackingObj_def`,
  `reducedTrackingObj`, `reducedTrackingObj_def`, `trackingObj_nonneg`,
  `trackingObj_congr`, `reducedTrackingObj_nonneg`.

## Source correspondence

`paper.tex`, Sections 1–2: `\label{eq:genproblem}` (`uniformNode`,
`bangControl`, `trackingObj`, `reducedTrackingObj`), `\label{strongstate}` (`exactState`,
regularity, uniqueness, jump identities), `\label{strongadjoint}` (`exactAdjoint`, regularity,
uniqueness, backward jump identities).

## Formalization Notes

- In `\label{eq:genproblem}` and `\label{strongadjoint}`, `T` is reused for `t_{\mathrm{final}}`
  in `|\Omega_i| = T / N` and `\lambda(T) = 0`; we keep `tFinal` distinct from state `T`.
- Sections 1–2 state `f, g \in C(\Omega_i \setminus \partial\Omega_i)` without explicit
  integrability on `[0, tFinal]` or continuous extensions onto `[\tau_i, \tau_{i+1}]`. Integrability
  on `0..tFinal` is needed for integral solutions and continuity, and continuous extensions onto
  closed pieces are needed for `TauCeti.IsPiecewiseC1On` (ruling out `t^{-1/2}` cusps).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2104_08649

/-! ### 1. Time Partition and Bang-Bang Control -/

section PartitionAndControl

/-- Uniform partition node `\tau_i = i * (tFinal / N)` on `[0, tFinal]`, indexed from `0`. -/
noncomputable def uniformNode (tFinal : ℝ) (N i : ℕ) : ℝ := Dynamics.timeGridNode 0 tFinal N i
/-- Definitional unfolding of `uniformNode`. -/
theorem uniformNode_def (tFinal : ℝ) (N i : ℕ) :
    uniformNode tFinal N i = Dynamics.timeGridNode 0 tFinal N i := rfl
/-- At `i = 0`, `uniformNode tFinal N 0 = 0`. -/
@[simp, grind =] theorem uniformNode_zero (tFinal : ℝ) (N : ℕ) : uniformNode tFinal N 0 = 0 :=
  Dynamics.timeGridNode_zero 0 tFinal N
/-- For `N ≠ 0`, `uniformNode tFinal N N = tFinal`. -/
theorem uniformNode_self {tFinal : ℝ} {N : ℕ} (hN : N ≠ 0) : uniformNode tFinal N N = tFinal :=
  Dynamics.timeGridNode_eq_right 0 tFinal hN
/-- Consecutive uniform partition nodes differ by `tFinal / N`. -/
theorem uniformNode_succ_sub (tFinal : ℝ) (N i : ℕ) :
    uniformNode tFinal N (i + 1) - uniformNode tFinal N i = tFinal / (N : ℝ) := by
  rw [uniformNode_def, uniformNode_def, Dynamics.timeGridNode_succ_sub,
    Dynamics.timeGridStep_apply, sub_zero]
/-- When `0 < tFinal` and `0 < N`, `uniformNode tFinal N` is strictly increasing. -/
theorem strictMono_uniformNode {tFinal : ℝ} {N : ℕ} (ht : 0 < tFinal) (hN : 0 < N) :
    StrictMono (uniformNode tFinal N) := Dynamics.strictMono_timeGridNode ht hN
/-- When `0 ≤ tFinal`, `uniformNode tFinal N` is monotone for every `N : ℕ`. -/
theorem monotone_uniformNode {tFinal : ℝ} (ht : 0 ≤ tFinal) (N : ℕ) :
    Monotone (uniformNode tFinal N) := Dynamics.monotone_timeGridNode ht N
/-- When `0 ≤ tFinal` and `i ≤ N`, `uniformNode tFinal N i ∈ Set.Icc 0 tFinal`. -/
theorem uniformNode_mem_Icc {tFinal : ℝ} (ht : 0 ≤ tFinal) {N i : ℕ} (hi : i ≤ N) :
    uniformNode tFinal N i ∈ Set.Icc 0 tFinal := Dynamics.timeGridNode_mem_Icc ht hi

/-- Piecewise-constant bang-bang control `w(t) = ∑ i, v_i * 1_{(\tau_i, \tau_{i+1})}(t)` on a
partition `τ : ℕ → ℝ`, vanishing at all partition nodes `τ j`. -/
noncomputable def bangControl (τ : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin N, if τ i.1 < t ∧ t < τ (i.1 + 1) then v i else 0
/-- Definitional unfolding of `bangControl`. -/
theorem bangControl_def (τ : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) (t : ℝ) :
    bangControl τ N v t = ∑ i : Fin N, if τ i.1 < t ∧ t < τ (i.1 + 1) then v i else 0 := rfl

/-- Indicator-sum representation of `bangControl` matching `\label{eq:genproblem}`. -/
theorem bangControl_eq_sum_indicator (τ : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) (t : ℝ) :
    bangControl τ N v t =
      ∑ i : Fin N, v i * Set.indicator (Set.Ioo (τ i.1) (τ (i.1 + 1))) (fun _ ↦ (1 : ℝ)) t := by
  rw [bangControl_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : τ i.1 < t ∧ t < τ (i.1 + 1) <;> simp [Set.indicator, Set.mem_Ioo, h]
/-- On `(τ i.1, τ (i.1 + 1))` of a monotone partition on `Iic N`, `bangControl τ N v t = v i`. -/
theorem bangControl_apply_of_mem_Ioo {τ : ℕ → ℝ} {N : ℕ} (hτ : MonotoneOn τ (Set.Iic N))
    (v : Fin N → ℝ) {i : Fin N} {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) :
    bangControl τ N v t = v i := by
  rw [bangControl_def, Finset.sum_eq_single i]
  · simp [ht.1, ht.2]
  · intro j _ hji; refine ite_eq_right fun hm ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hij | hij
    · linarith [hτ (by simp [Nat.succ_le_of_lt j.isLt]) (by simp [i.isLt.le])
        (Nat.succ_le_of_lt hij), ht.1, hm.2]
    · linarith [hτ (by simp [Nat.succ_le_of_lt i.isLt]) (by simp [j.isLt.le])
        (Nat.succ_le_of_lt hij), ht.2, hm.1]
  · intro hm; exact absurd (Finset.mem_univ i) hm
/-- On a monotone partition on `Iic N`, `bangControl` vanishes at every node `τ j` (`j ≤ N`). -/
theorem bangControl_apply_node {τ : ℕ → ℝ} {N : ℕ} (hτ : MonotoneOn τ (Set.Iic N))
    (v : Fin N → ℝ) {j : ℕ} (hj : j ≤ N) : bangControl τ N v (τ j) = 0 := by
  rw [bangControl_def]; refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hm ↦ ?_
  rcases le_or_gt (i.1 + 1) j with hij | hij
  · linarith [hτ (by simp [Nat.succ_le_of_lt i.isLt]) hj hij, hm.2]
  · linarith [hτ hj (by simp [i.isLt.le]) (Nat.le_of_lt_succ hij), hm.1]
/-- Additivity of `bangControl` in `v`. -/
theorem bangControl_add (τ : ℕ → ℝ) (N : ℕ) (v w : Fin N → ℝ) (t : ℝ) :
    bangControl τ N (v + w) t = bangControl τ N v t + bangControl τ N w t := by
  simp only [bangControl_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
/-- Scalar homogeneity of `bangControl` in `v`. -/
theorem bangControl_smul (τ : ℕ → ℝ) (N : ℕ) (c : ℝ) (v : Fin N → ℝ) (t : ℝ) :
    bangControl τ N (c • v) t = c * bangControl τ N v t := by
  simp only [bangControl_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
private lemma bangControl_eq_zero_of_notMem_Ioo {τ : ℕ → ℝ} {N : ℕ} {v : Fin N → ℝ} {t : ℝ}
    (h : ∀ i : Fin N, t ∉ Set.Ioo (τ i.1) (τ (i.1 + 1))) : bangControl τ N v t = 0 := by
  rw [bangControl_def]; exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hm ↦ h i hm
/-- If `v ∈ [0, 1]^N` and `τ` is monotone on `Iic N`, then `bangControl τ N v t ∈ [0, 1]`. -/
theorem bangControl_mem_Icc {τ : ℕ → ℝ} {N : ℕ} (hτ : MonotoneOn τ (Set.Iic N))
    {v : Fin N → ℝ} (hv : Optimization.IsUnitIntervalVec v) (t : ℝ) :
    bangControl τ N v t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ∃ i : Fin N, t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))
  · obtain ⟨i, hi⟩ := h; rw [bangControl_apply_of_mem_Ioo hτ v hi]
    exact Optimization.isUnitIntervalVec_iff.mp hv i
  · push Not at h; rw [bangControl_eq_zero_of_notMem_Ioo h]; exact ⟨le_rfl, zero_le_one⟩
/-- `bangControl τ N v` is interval-integrable on every interval `a..b`. -/
theorem intervalIntegrable_bangControl (τ : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) (a b : ℝ) :
    IntervalIntegrable (bangControl τ N v) volume a b := by
  have heq : bangControl τ N v =
      ∑ i : Fin N, Set.indicator (Set.Ioo (τ i.1) (τ (i.1 + 1))) (fun _ ↦ v i) := by
    ext t; simp only [bangControl_def, Finset.sum_apply, Set.indicator, Set.mem_Ioo]
  rw [heq]; refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  have hc := intervalIntegrable_const (c := v i) (μ := volume) (a := a) (b := b)
  exact ⟨hc.1.indicator measurableSet_Ioo, hc.2.indicator measurableSet_Ioo⟩
/-- Away from `{τ j | j ≤ N}`, `bangControl τ N v` is locally constant and continuous at `t`. -/
theorem continuousAt_bangControl_of_ne_node (τ : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) {t : ℝ}
    (ht : ∀ j ≤ N, τ j ≠ t) : ContinuousAt (bangControl τ N v) t := by
  have hterm : ∀ i : Fin N, (fun s ↦ if τ i.1 < s ∧ s < τ (i.1 + 1) then v i else 0) =ᶠ[𝓝 t]
      fun _ ↦ if τ i.1 < t ∧ t < τ (i.1 + 1) then v i else 0 := fun i ↦ by
    by_cases h : τ i.1 < t ∧ t < τ (i.1 + 1)
    · filter_upwards [isOpen_Ioo.mem_nhds h] with s hs; simp [hs.1, hs.2, h.1, h.2]
    · have hdisj : t < τ i.1 ∨ τ (i.1 + 1) < t := (not_and_or.mp h).elim
        (fun h1 ↦ Or.inl (lt_of_le_of_ne (not_lt.mp h1) (ht i.1 i.isLt.le).symm))
        (fun h2 ↦ Or.inr (lt_of_le_of_ne (not_lt.mp h2) (ht (i.1 + 1) (Nat.succ_le_of_lt i.isLt))))
      filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds hdisj] with s hs
      have hnot : ¬ (τ i.1 < s ∧ s < τ (i.1 + 1)) := fun hm ↦
        hs.elim (fun h1 ↦ absurd hm.1 (not_lt.mpr h1.le)) (fun h2 ↦ absurd hm.2 (not_lt.mpr h2.le))
      simp [h, hnot]
  refine (continuousAt_const (y := bangControl τ N v t)).congr ?_
  filter_upwards [Filter.eventually_all.mpr hterm] with s hs
  simp only [bangControl_def]; exact (Finset.sum_congr rfl fun i _ ↦ hs i).symm
private lemma abs_bangControl_le {τ : ℕ → ℝ} {N : ℕ} (hτ : MonotoneOn τ (Set.Iic N))
    {v : Fin N → ℝ} {Mv : ℝ} (hMv0 : 0 ≤ Mv) (hMv : ∀ i : Fin N, |v i| ≤ Mv) (t : ℝ) :
    |bangControl τ N v t| ≤ Mv := by
  by_cases h : ∃ i : Fin N, t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))
  · obtain ⟨i, hi⟩ := h; rw [bangControl_apply_of_mem_Ioo hτ v hi]; exact hMv i
  · push Not at h; rw [bangControl_eq_zero_of_notMem_Ioo h, abs_zero]; exact hMv0
end PartitionAndControl

/-! ### 2. Shared Piecewise Calculus Helpers -/

section PiecewiseHelpers

private lemma stronglyMeasurableAtFilter_of_intervalIntegrable {h : ℝ → ℝ} {a b t : ℝ}
    (hh : IntervalIntegrable h volume a b) (ht : t ∈ Set.Ioo a b) :
    StronglyMeasurableAtFilter h (𝓝 t) :=
  AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht.1.trans ht.2).le).mp
      hh).aestronglyMeasurable.mono_set Ioo_subset_Ioc_self) (isOpen_Ioo.mem_nhds ht)

private lemma intervalIntegrable_exp_mul {a b : ℝ} (k : ℝ) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun s ↦ Real.exp (k * s) * h s) volume a b :=
  hh.continuousOn_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
private lemma continuousOn_exp (k : ℝ) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (k * t)) s :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
private lemma hasDerivAt_exp_mul (k t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (k * u)) (Real.exp (k * t) * k) t := by
  simpa using ((hasDerivAt_id t).const_mul k).exp
private lemma continuousAt_of_eqOn_Ioo {h hi : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Set.Ioo a b)
    (h_eq : Set.EqOn h hi (Set.Ioo a b)) (hi_cont : ContinuousOn hi (Set.Icc a b)) :
    ContinuousAt h t := (hi_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
  (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ (h_eq hs).symm)
private lemma continuousAt_nhdsNE_of_Icc {u : ℝ → ℝ} {tFinal α : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 tFinal)) (hα : α ∈ Set.Ioo 0 tFinal) :
    ∀ᶠ t in 𝓝[≠] α, ContinuousAt u t := by
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hα)] with _ ht
  exact hu.continuousAt (Icc_mem_nhds ht.1 ht.2)
private lemma intervalIntegrable_of_piecewiseContinuousOn {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ}
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) {h : ℝ → ℝ}
    (hh : ∀ i : Fin N, ∃ hi : ℝ → ℝ, ContinuousOn hi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      Set.EqOn h hi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) : IntervalIntegrable h volume 0 tFinal := by
  have hint : IntervalIntegrable h volume (τ 0) (τ N) := IntervalIntegrable.trans_iterate
    fun i hi ↦ by
      obtain ⟨hi_fun, hi_cont, hi_eq⟩ := hh ⟨i, hi⟩
      have hle : τ i ≤ τ (i + 1) := hτ_mono hi.le (Nat.succ_le_of_lt hi) (Nat.le_succ i)
      refine (hi_cont.intervalIntegrable_of_Icc hle).congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hle] at ht; exact (hi_eq ht).symm
  rwa [hτ0, hτN] at hint
private lemma exists_piece_index_of_disjoint_nodes {τ : ℕ → ℝ} {N : ℕ} {tFinal c d : ℝ}
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hcd : c < d) (hsub : Set.Icc c d ⊆ Set.Icc 0 tFinal)
    (hdisj : Disjoint
      (↑(((Finset.range (N + 1)).image τ).filter (· ∈ Set.Ioo 0 tFinal)) : Set ℝ)
      (Set.Ioo c d)) : ∃ i : Fin N, τ i.1 ≤ c ∧ d ≤ τ (i.1 + 1) := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ τ k ≤ c
  have hc0 : 0 ≤ c := (hsub ⟨le_rfl, hcd.le⟩).1
  have hdt : d ≤ tFinal := (hsub ⟨hcd.le, le_rfl⟩).2
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N),
    hτ0 ▸ hc0⟩⟩
  let i₀ := S.max' hS_ne; have hi₀_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  have hi₀_τ : τ i₀ ≤ c := hi₀_mem.2
  have hi₀_lt : i₀ < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem.1))
    fun heq ↦ by rw [heq, hτN] at hi₀_τ; linarith
  have hc_lt : c < τ (i₀ + 1) := by
    by_contra hle; push Not at hle; exact absurd (Finset.le_max' S (i₀ + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)) (Nat.not_succ_le_self i₀)
  have hd_le : d ≤ τ (i₀ + 1) := by
    by_contra hlt; push Not at hlt; exact Set.disjoint_left.mp hdisj
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i₀ + 1, Finset.mem_range.mpr (by omega), rfl⟩,
        ⟨hc0.trans_lt hc_lt, hlt.trans_le hdt⟩⟩) ⟨hc_lt, hlt⟩
  exact ⟨⟨i₀, hi₀_lt⟩, hi₀_τ, hd_le⟩
private lemma isPiecewiseC1On_of_piecewise_deriv {γ : ℝ → ℝ} {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ}
    (htFinal : 0 ≤ tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hcont : ContinuousOn γ (Set.Icc 0 tFinal))
    (hpiece : ∀ i : Fin N, ∃ dγ : ℝ → ℝ, ContinuousOn dγ (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt γ (dγ t) t) :
    TauCeti.IsPiecewiseC1On γ 0 tFinal := by
  let p : Finset ℝ := ((Finset.range (N + 1)).image τ).filter (· ∈ Set.Ioo 0 tFinal)
  refine TauCeti.IsPiecewiseC1On.of_breakpoints ((uIcc_of_le htFinal).symm ▸ hcont) p
    (fun x hx ↦ by
      rw [min_eq_left htFinal, max_eq_right htFinal]; exact (Finset.mem_filter.mp hx).2)
    fun c d hsub hdisj ↦ ?_
  rw [uIcc_of_le htFinal] at hsub; rcases lt_or_ge c d with hcd | hdc
  · obtain ⟨i, hci, hid⟩ := exists_piece_index_of_disjoint_nodes hτ0 hτN hcd hsub hdisj
    obtain ⟨dγ, hdγ_cont, hdγ⟩ := hpiece i
    refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1)
      (J := fun j ↦ if j = 0 then γ else dγ) (eqOn_refl _ _) ?_ ?_
    · intro j hj; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · exact hcont.mono hsub
      · exact hdγ_cont.mono fun t ht ↦ ⟨hci.trans ht.1, ht.2.trans hid⟩
    · intro j hj x hx; obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      exact hdγ x ⟨hci.trans_lt hx.1, hx.2.trans_le hid⟩
  · intro x hx; rw [(subsingleton_Icc_of_ge hdc).eq_singleton_of_mem hx]
    exact contDiffWithinAt_singleton
private lemma contDiffOn_two_of_piece {γ dγ ddγ : ℝ → ℝ} {a b : ℝ}
    (hγ : ContinuousOn γ (Set.Icc a b)) (hdγ : ContinuousOn dγ (Set.Icc a b))
    (hddγ : ContinuousOn ddγ (Set.Icc a b)) (hd1 : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (dγ t) t)
    (hd2 : ∀ t ∈ Set.Ioo a b, HasDerivAt dγ (ddγ t) t) : ContDiffOn ℝ 2 γ (Set.Icc a b) := by
  let J : ℕ → ℝ → ℝ := fun j ↦ if j = 0 then γ else if j = 1 then dγ else ddγ
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := 2) (J := J) (eqOn_refl _ _) ?_ ?_
  · intro j hj; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> assumption
  · intro j hj t ht; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact hd1 t ht
    · simpa [J] using hd2 t ht
private lemma abs_integral_exp_le {a b M : ℝ} (hab : a ≤ b) {e φ : ℝ → ℝ}
    (h_int : IntervalIntegrable (fun s ↦ Real.exp (e s) * φ s) volume a b)
    (he : ∀ s ∈ Set.Icc a b, e s ≤ 0) (hφ : ∀ s ∈ Set.Icc a b, |φ s| ≤ M) :
    |∫ s in a..b, Real.exp (e s) * φ s| ≤ (b - a) * M := by
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun s ↦ Real.exp (e s) * φ s) hab
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ((intervalIntegral.integral_mono_on hab h_int.norm
    (intervalIntegrable_const (c := M)) fun s hs ↦ ?_).trans ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (he s hs)) (hφ s hs)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [intervalIntegral.integral_const, smul_eq_mul]
private lemma sub_Icc_of_partition {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ}
    (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) (i : Fin N) :
    Set.Icc (τ i.1) (τ (i.1 + 1)) ⊆ Set.Icc 0 tFinal := fun _ hs ↦
  ⟨(hτ0.trans (hτ_mono (Nat.zero_le N) i.isLt.le (Nat.zero_le i.1))).trans hs.1,
    hs.2.trans ((hτ_mono (Nat.succ_le_of_lt i.isLt) (Set.mem_Iic.mpr le_rfl)
      (Nat.succ_le_of_lt i.isLt)).trans hτN)⟩
private lemma mem_Ioo_of_partition {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ}
    (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) {i : Fin N}
    {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) : t ∈ Set.Ioo 0 tFinal :=
  ⟨(hτ0.trans (hτ_mono (Nat.zero_le N) i.isLt.le (Nat.zero_le i.1))).trans_lt ht.1,
    ht.2.trans_le ((hτ_mono (Nat.succ_le_of_lt i.isLt) (Set.mem_Iic.mpr le_rfl)
      (Nat.succ_le_of_lt i.isLt)).trans hτN)⟩
private lemma mem_Ioo_of_adjacent {τ : ℕ → ℝ} {N i : ℕ} {tFinal : ℝ}
    (hi : i + 1 < N) (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hτL : τ i < τ (i + 1)) (hτR : τ (i + 1) < τ (i + 2)) : τ (i + 1) ∈ Set.Ioo 0 tFinal :=
  ⟨(hτ0.trans (hτ_mono (Nat.zero_le N) (show i ∈ Set.Iic N from by simp; omega)
      (Nat.zero_le i))).trans_lt hτL,
    hτR.trans_le ((hτ_mono (show i + 2 ∈ Set.Iic N from by simp; omega)
      (Set.mem_Iic.mpr le_rfl) (by omega)).trans hτN)⟩
private lemma ne_node_of_mem_Ioo {τ : ℕ → ℝ} {N : ℕ} (hτ_mono : MonotoneOn τ (Set.Iic N))
    {i : Fin N} {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) : ∀ j ≤ N, τ j ≠ t := by
  intro j hj hEq; rcases le_or_gt j i.1 with hj_le | hj_gt
  · linarith [hτ_mono hj i.isLt.le hj_le, ht.1]
  · linarith [hτ_mono (Nat.succ_le_of_lt i.isLt) hj (Nat.succ_le_of_lt hj_gt), ht.2]

end PiecewiseHelpers

/-! ### 3. Continuous Piecewise-C¹ Exact State Solution -/

section ExactState

/-- Exact variation-of-constants solution of `dT / dt = -K (T - T_s) + C w + f`, `T(0) = T_0`. -/
noncomputable def exactState (K C Ts T0 : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (v : Fin N → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-K * t) *
    (T0 + ∫ s in (0 : ℝ)..t, Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + f s))
/-- Definitional unfolding of `exactState`. -/
theorem exactState_def (K C Ts T0 : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) (v : Fin N → ℝ) (t : ℝ) :
    exactState K C Ts T0 τ N f v t = Real.exp (-K * t) *
      (T0 + ∫ s in (0 : ℝ)..t, Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + f s)) := rfl
/-- At `t = 0`, `exactState` equals `T0`. -/
@[simp, grind =]
theorem exactState_zero (K C Ts T0 : ℝ) (τ : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) (v : Fin N → ℝ) :
    exactState K C Ts T0 τ N f v 0 = T0 := by simp [exactState]

variable {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}

private lemma intervalIntegrable_stateIntegrand {f : ℝ → ℝ} {v : Fin N → ℝ}
    (hf : IntervalIntegrable f volume 0 tFinal) : IntervalIntegrable
      (fun s ↦ Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + f s)) volume 0 tFinal :=
  intervalIntegrable_exp_mul K (((intervalIntegrable_const (c := K * Ts)).add
    ((intervalIntegrable_bangControl τ N v 0 tFinal).const_mul C)).add hf)

/-- Whenever `f` is interval-integrable on `0..tFinal`, `exactState` is continuous on `[0, tFinal]`.
-/
theorem continuousOn_exactState {f : ℝ → ℝ} {v : Fin N → ℝ}
    (hf : IntervalIntegrable f volume 0 tFinal) :
    ContinuousOn (exactState K C Ts T0 τ N f v) (Set.Icc 0 tFinal) :=
  (continuousOn_exp (-K) _).mul (continuousOn_const.add
    ((intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_stateIntegrand (K := K) (C := C) (Ts := Ts) (τ := τ) (v := v) hf)
      left_mem_uIcc).mono Icc_subset_uIcc))

/-- At `t ∈ (0, tFinal)` off `{τ j | j ≤ N}` where `f` is continuous, `exactState` satisfies the
strong state ODE `dT / dt = -K (T - T_s) + C w + f`. -/
theorem hasDerivAt_exactState_of_continuousAt {f : ℝ → ℝ} {v : Fin N → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 tFinal) (ht : t ∈ Set.Ioo 0 tFinal)
    (ht_off : ∀ j ≤ N, τ j ≠ t) (hf_cont : ContinuousAt f t) :
    HasDerivAt (exactState K C Ts T0 τ N f v)
      (-K * (exactState K C Ts T0 τ N f v t - Ts) + C * bangControl τ N v t + f t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + f s)
  have hg_all := intervalIntegrable_stateIntegrand (K := K) (C := C) (Ts := Ts) (τ := τ) (v := v) hf
  have hI : HasDerivAt (fun u ↦ T0 + ∫ s in (0 : ℝ)..u, g s) (g t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hg_all.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (ht.1.trans ht.2).le]; exact Ioo_subset_Icc_self ht)))
      (stronglyMeasurableAtFilter_of_intervalIntegrable hg_all ht)
      (((continuousOn_exp K univ).continuousAt (by simp)).mul ((continuousAt_const.add
        (continuousAt_const.mul (continuousAt_bangControl_of_ne_node τ N v ht_off))).add
          hf_cont))).const_add T0
  refine ((hasDerivAt_exp_mul (-K) t).mul hI).congr_deriv ?_
  have hexp : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
    rw [← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero]
  dsimp only [g, exactState]; linear_combination (K * Ts + C * bangControl τ N v t + f t) * hexp

/-- When `f` extends continuously onto each closed subinterval `[τ i, τ (i+1)]`, `exactState` is
`TauCeti.IsPiecewiseC1On` on `[0, tFinal]`. -/
theorem isPiecewiseC1On_exactState (htFinal : 0 ≤ tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N)) {f : ℝ → ℝ} (v : Fin N → ℝ)
    (hf_ext : ∀ i : Fin N, ∃ fi : ℝ → ℝ, ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) :
    TauCeti.IsPiecewiseC1On (exactState K C Ts T0 τ N f v) 0 tFinal := by
  have hf_int := intervalIntegrable_of_piecewiseContinuousOn hτ0 hτN hτ_mono hf_ext
  refine isPiecewiseC1On_of_piecewise_deriv htFinal hτ0 hτN (continuousOn_exactState hf_int)
    fun i ↦ ?_
  obtain ⟨fi, hfi_cont, hfi_eq⟩ := hf_ext i
  refine ⟨fun t ↦ -K * (exactState K C Ts T0 τ N f v t - Ts) + C * v i + fi t,
    (((((continuousOn_exactState hf_int).mono
      (sub_Icc_of_partition hτ0.symm.le hτN.le hτ_mono i)).sub continuousOn_const).const_mul
      (-K)).add continuousOn_const).add hfi_cont, fun t ht ↦ ?_⟩
  have hd := hasDerivAt_exactState_of_continuousAt (K := K) (C := C) (Ts := Ts) (T0 := T0)
    (v := v) hf_int (mem_Ioo_of_partition hτ0.symm.le hτN.le hτ_mono ht)
    (ne_node_of_mem_Ioo hτ_mono ht) (continuousAt_of_eqOn_Ioo ht hfi_eq hfi_cont)
  rwa [bangControl_apply_of_mem_Ioo hτ_mono v ht, hfi_eq ht] at hd

/-- Continuous-forcing specialization of `isPiecewiseC1On_exactState`. -/
theorem isPiecewiseC1On_exactState_of_continuousOn (htFinal : 0 ≤ tFinal) (hτ0 : τ 0 = 0)
    (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) {f : ℝ → ℝ} (v : Fin N → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 tFinal)) :
    TauCeti.IsPiecewiseC1On (exactState K C Ts T0 τ N f v) 0 tFinal :=
  isPiecewiseC1On_exactState htFinal hτ0 hτN hτ_mono v fun i ↦
    ⟨f, hf.mono (sub_Icc_of_partition hτ0.symm.le hτN.le hτ_mono i), fun _ _ ↦ rfl⟩

/-- **Uniqueness of the piecewise-$C^1$ state solution**: any `TauCeti.IsPiecewiseC1On` solution
`T` on `[0, tFinal]` with `T 0 = T_0` satisfying the strong state ODE off a finite set `F` equals
`exactState K C Ts T0 τ N f v` on `[0, tFinal]`. -/
theorem eq_exactState_of_isPiecewiseC1On (htFinal : 0 ≤ tFinal) {f : ℝ → ℝ} {v : Fin N → ℝ}
    (hf : IntervalIntegrable f volume 0 tFinal) {T : ℝ → ℝ} {F : Finset ℝ}
    (hT : TauCeti.IsPiecewiseC1On T 0 tFinal) (hT0 : T 0 = T0)
    (hode : ∀ t ∈ Set.Ioo 0 tFinal \ (F : Set ℝ),
      HasDerivAt T (-K * (T t - Ts) + C * bangControl τ N v t + f t) t) :
    Set.EqOn T (exactState K C Ts T0 τ N f v) (Set.Icc 0 tFinal) := fun t ht ↦ by
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (K * s) * T s
  have hΦ_cont : ContinuousOn Φ (Set.uIcc 0 t) := by
    rw [uIcc_of_le ht.1]; exact (continuousOn_exp K _).mul
      (((uIcc_of_le htFinal) ▸ hT.continuousOn).mono (Set.Icc_subset_Icc_right ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hΦ_cont
    (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact ((hasDerivAt_exp_mul K s).mul
        (hode s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩)).congr_deriv (by ring))
    ((intervalIntegrable_stateIntegrand (K := K) (C := C) (Ts := Ts) (τ := τ) (v := v) hf).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le htFinal]; exact ht)))
  have hexp : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
    rw [← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero]
  rw [show Φ 0 = T0 by simp [Φ, hT0]] at hftc
  rw [exactState_def, hftc, add_sub_cancel]; dsimp only [Φ]; rw [← mul_assoc, hexp, one_mul]

/-- Affine control linearity of `exactState` under `v ↦ v + ε • d`. -/
theorem exactState_add_smul {f : ℝ → ℝ} (v d : Fin N → ℝ) (ε t : ℝ)
    (hf : IntervalIntegrable f volume 0 t) :
    exactState K C Ts T0 τ N f (v + ε • d) t = exactState K C Ts T0 τ N f v t +
      ε * (Real.exp (-K * t) *
        ∫ s in (0 : ℝ)..t, Real.exp (K * s) * (C * bangControl τ N d s)) := by
  have hA := intervalIntegrable_stateIntegrand (K := K) (C := C) (Ts := Ts) (τ := τ) (v := v) hf
  have hB := (intervalIntegrable_exp_mul K
    ((intervalIntegrable_bangControl τ N d 0 t).const_mul C)).const_mul ε
  have hsplit : (fun s ↦ Real.exp (K * s) * (K * Ts + C * bangControl τ N (v + ε • d) s + f s)) =
      fun s ↦ Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + f s) +
        ε * (Real.exp (K * s) * (C * bangControl τ N d s)) := by
    ext s; rw [bangControl_add, bangControl_smul]; ring
  rw [exactState_def, exactState_def, hsplit, intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const_mul]; ring

section StatePiecewiseC2

variable (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
include hτ0 hτN hτ_mono

/-- On `(τ i.1, τ (i.1 + 1))`, `exactState` has derivative `-K * (T t - Ts) + C * v i + f t`. -/
theorem hasDerivAt_exactState_of_mem_Ioo {f : ℝ → ℝ} (v : Fin N → ℝ)
    (hf : IntervalIntegrable f volume 0 tFinal) {i : Fin N}
    {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) (hf_cont : ContinuousAt f t) :
    HasDerivAt (exactState K C Ts T0 τ N f v)
      (-K * (exactState K C Ts T0 τ N f v t - Ts) + C * v i + f t) t := by
  have hd := hasDerivAt_exactState_of_continuousAt (K := K) (C := C) (Ts := Ts) (T0 := T0)
    (v := v) hf (mem_Ioo_of_partition hτ0 hτN hτ_mono ht) (ne_node_of_mem_Ioo hτ_mono ht) hf_cont
  rwa [bangControl_apply_of_mem_Ioo hτ_mono v ht] at hd
/-- Pointwise derivative formula for `exactState` on `(τ i.1, τ (i.1 + 1))`. -/
theorem deriv_exactState_eq {f : ℝ → ℝ} (v : Fin N → ℝ) (hf : IntervalIntegrable f volume 0 tFinal)
    {i : Fin N} {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) (hf_cont : ContinuousAt f t) :
    deriv (exactState K C Ts T0 τ N f v) t =
      -K * (exactState K C Ts T0 τ N f v t - Ts) + C * v i + f t :=
  (hasDerivAt_exactState_of_mem_Ioo hτ0 hτN hτ_mono v hf ht hf_cont).deriv
/-- Continuity of the extended piece derivative of `exactState` on `[τ i.1, τ (i.1 + 1)]`. -/
theorem continuousOn_exactState_deriv_piece {f fi : ℝ → ℝ} (v : Fin N → ℝ)
    (hf : IntervalIntegrable f volume 0 tFinal) (i : Fin N)
    (hfi_cont : ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1)))) :
    ContinuousOn (fun t ↦ -K * (exactState K C Ts T0 τ N f v t - Ts) + C * v i + fi t)
      (Set.Icc (τ i.1) (τ (i.1 + 1))) :=
  (((((continuousOn_exactState hf).mono (sub_Icc_of_partition hτ0 hτN hτ_mono i)).sub
    continuousOn_const).const_mul (-K)).add continuousOn_const).add hfi_cont
/-- When `f` is `C¹` on `(τ i.1, τ (i.1 + 1))`, `deriv (exactState ...)` has derivative
`K^2 * (T t - Ts) - K * (C * v i + f t) + f' t` at `t ∈ (τ i.1, τ (i.1 + 1))`. -/
theorem hasDerivAt_deriv_exactState_of_mem_Ioo {f f' : ℝ → ℝ} (v : Fin N → ℝ)
    (hf : IntervalIntegrable f volume 0 tFinal) {i : Fin N}
    (hf_cont : ContinuousOn f (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) (hf' : HasDerivAt f (f' t) t) :
    HasDerivAt (deriv (exactState K C Ts T0 τ N f v))
      (K ^ 2 * (exactState K C Ts T0 τ N f v t - Ts) - K * (C * v i + f t) + f' t) t := by
  have hT_d := hasDerivAt_exactState_of_mem_Ioo (K := K) (C := C) (Ts := Ts) (T0 := T0)
    hτ0 hτN hτ_mono v hf ht (hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (((((hT_d.sub_const Ts).const_mul (-K)).add_const (C * v i)).add hf').congr_deriv
    (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact deriv_exactState_eq hτ0 hτN hτ_mono v hf hs (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hs))
/-- When `f` has a `C¹` extension `(fi, fi')` onto `[τ i.1, τ (i.1 + 1)]`, `exactState` is
`ContDiffOn ℝ 2` on `[τ i.1, τ (i.1 + 1)]`. -/
theorem contDiffOn_exactState_two_piece {f fi fi' : ℝ → ℝ} (v : Fin N → ℝ)
    (hf : IntervalIntegrable f volume 0 tFinal) (i : Fin N)
    (hfi_eq : Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hfi_cont : ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hfi'_cont : ContinuousOn fi' (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hfi_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt fi (fi' t) t) :
    ContDiffOn ℝ 2 (exactState K C Ts T0 τ N f v) (Set.Icc (τ i.1) (τ (i.1 + 1))) := by
  let dT : ℝ → ℝ := fun s ↦ -K * (exactState K C Ts T0 τ N f v s - Ts) + C * v i + fi s
  have hdT_cont := continuousOn_exactState_deriv_piece (K := K) (C := C) (Ts := Ts) (T0 := T0)
    hτ0 hτN hτ_mono v hf i hfi_cont
  have hd : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)),
      HasDerivAt (exactState K C Ts T0 τ N f v) (dT t) t := fun t ht ↦ by
    simpa only [dT, hfi_eq ht] using hasDerivAt_exactState_of_mem_Ioo hτ0 hτN hτ_mono v hf ht
      (continuousAt_of_eqOn_Ioo ht hfi_eq hfi_cont)
  exact contDiffOn_two_of_piece
    ((continuousOn_exactState hf).mono (sub_Icc_of_partition hτ0 hτN hτ_mono i))
    hdT_cont ((hdT_cont.const_mul (-K)).add hfi'_cont) hd fun t ht ↦
      (((hd t ht).sub_const Ts).const_mul (-K)).add_const (C * v i) |>.add (hfi_deriv t ht)
/-- Second-derivative bound for `exactState` on `(τ i.1, τ (i.1 + 1))`. -/
theorem abs_deriv_deriv_exactState_le {f f' : ℝ → ℝ} (v : Fin N → ℝ)
    (hf : IntervalIntegrable f volume 0 tFinal) {i : Fin N}
    (hf_cont : ContinuousOn f (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hf_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt f (f' t) t)
    {Mdiff Mv Mf Mf' : ℝ}
    (hMdiff : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |exactState K C Ts T0 τ N f v t - Ts| ≤ Mdiff)
    (hMv : |v i| ≤ Mv) (hMf : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |f t| ≤ Mf)
    (hMf' : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |f' t| ≤ Mf')
    {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) :
    |deriv (deriv (exactState K C Ts T0 τ N f v)) t| ≤
      K ^ 2 * Mdiff + |K| * (|C| * Mv + Mf) + Mf' := by
  have hd2 := hasDerivAt_deriv_exactState_of_mem_Ioo (K := K) (C := C) (Ts := Ts) (T0 := T0)
    hτ0 hτN hτ_mono v hf hf_cont ht (hf_deriv t ht)
  rw [hd2.deriv]
  have hCv : |C * v i| ≤ |C| * Mv := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hMv (abs_nonneg C)
  have h1 : |K ^ 2 * (exactState K C Ts T0 τ N f v t - Ts) - K * (C * v i + f t)| ≤
      K ^ 2 * Mdiff + |K| * (|C| * Mv + Mf) := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg (sq_nonneg K), abs_mul K]
    exact add_le_add (mul_le_mul_of_nonneg_left (hMdiff t ht) (sq_nonneg K))
      (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hCv (hMf t ht)))
        (abs_nonneg K))
  exact (abs_add_le _ _).trans (add_le_add h1 (hMf' t ht))
end StatePiecewiseC2
/-- Uniform a priori bound for `|exactState ... t|` on `[0, tFinal]` when `0 ≤ K`, `0 ≤ Mv`. -/
theorem abs_exactState_le (htFinal : 0 ≤ tFinal) (hK : 0 ≤ K) (hτ_mono : MonotoneOn τ (Set.Iic N))
    {f : ℝ → ℝ} (v : Fin N → ℝ) (hf : IntervalIntegrable f volume 0 tFinal)
    {Mv Mf : ℝ} (hMv0 : 0 ≤ Mv) (hMv : ∀ i : Fin N, |v i| ≤ Mv)
    (hMf : ∀ s ∈ Set.Icc 0 tFinal, |f s| ≤ Mf) {t : ℝ} (ht : t ∈ Set.Icc 0 tFinal) :
    |exactState K C Ts T0 τ N f v t| ≤ |T0| + tFinal * (|K * Ts| + |C| * Mv + Mf) := by
  have hrew : exactState K C Ts T0 τ N f v t = Real.exp (-K * t) * T0 +
      ∫ s in (0 : ℝ)..t, Real.exp (K * (s - t)) * (K * Ts + C * bangControl τ N v s + f s) := by
    rw [exactState_def, mul_add, ← intervalIntegral.integral_const_mul]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hforced : IntervalIntegrable
      (fun s ↦ Real.exp (K * (s - t)) * (K * Ts + C * bangControl τ N v s + f s)) volume 0 t := by
    have hst := (intervalIntegrable_stateIntegrand (K := K) (C := C) (Ts := Ts) (τ := τ) (v := v)
      hf).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le htFinal]; exact ht))
    simpa only [← mul_assoc, ← Real.exp_add, show ∀ s, -K * t + K * s = K * (s - t) by
      intro s; ring] using hst.const_mul (Real.exp (-K * t))
  have hMf0 : 0 ≤ Mf := (abs_nonneg (f 0)).trans (hMf 0 ⟨le_rfl, htFinal⟩)
  have hbd := abs_integral_exp_le (M := |K * Ts| + |C| * Mv + Mf) ht.1 hforced
    (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr hs.2)) fun s hs ↦ by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        (hMf s ⟨hs.1, hs.2.trans ht.2⟩))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_bangControl_le hτ_mono hMv0 hMv s)
        (abs_nonneg C)
  rw [sub_zero] at hbd; rw [hrew]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (hbd.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg T0) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
/-- Exact zero solution jump `[T]_\alpha = 0` at any interior point `α ∈ (0, tFinal)`. -/
theorem jumpAt_exactState_eq_zero {f : ℝ → ℝ} (v : Fin N → ℝ)
    (hf : IntervalIntegrable f volume 0 tFinal) {α : ℝ} (hα : α ∈ Set.Ioo 0 tFinal) :
    NumericalAnalysis.jumpAt (exactState K C Ts T0 τ N f v) α = 0 :=
  NumericalAnalysis.jumpAt_eq_zero_of_continuousAt
    ((continuousOn_exactState hf).continuousAt (Icc_mem_nhds hα.1 hα.2))

/-- Exact derivative jump `[dT / dt]_{\alpha} = C (v_{i+1} - v_i) + [f]_{\alpha}` across an
interior node `α = τ (i + 1)` (`i + 1 < N`). -/
theorem derivJumpAt_exactState_eq {i : ℕ} (hi : i + 1 < N) (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N)) (hτL : τ i < τ (i + 1)) (hτR : τ (i + 1) < τ (i + 2))
    {f : ℝ → ℝ} (v : Fin N → ℝ) (hf : IntervalIntegrable f volume 0 tFinal)
    (hf_contL : ContinuousOn f (Set.Ioo (τ i) (τ (i + 1))))
    (hf_contR : ContinuousOn f (Set.Ioo (τ (i + 1)) (τ (i + 2))))
    (hfL : ∃ yL, Filter.Tendsto f (𝓝[<] τ (i + 1)) (𝓝 yL))
    (hfR : ∃ yR, Filter.Tendsto f (𝓝[>] τ (i + 1)) (𝓝 yR)) :
    NumericalAnalysis.derivJumpAt (exactState K C Ts T0 τ N f v) (τ (i + 1)) =
      C * (v ⟨i + 1, hi⟩ - v ⟨i, Nat.lt_of_succ_lt hi⟩) +
        NumericalAnalysis.jumpAt f (τ (i + 1)) := by
  let α := τ (i + 1); have hα := mem_Ioo_of_adjacent hi hτ0 hτN hτ_mono hτL hτR
  have hTc := (continuousOn_exactState (K := K) (C := C) (Ts := Ts) (T0 := T0) (τ := τ)
    (v := v) hf).continuousAt (Icc_mem_nhds hα.1 hα.2)
  let rhs : Fin N → ℝ → ℝ := fun j t ↦
    -K * (exactState K C Ts T0 τ N f v t - Ts) + C * v j + f t
  have hdL : ∀ᶠ t in 𝓝[<] α, HasDerivAt (exactState K C Ts T0 τ N f v)
      (rhs ⟨i, Nat.lt_of_succ_lt hi⟩ t) t := by
    filter_upwards [Ioo_mem_nhdsLT hτL] with t ht
    exact hasDerivAt_exactState_of_mem_Ioo hτ0 hτN hτ_mono v hf ht
      (hf_contL.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hdR : ∀ᶠ t in 𝓝[>] α, HasDerivAt (exactState K C Ts T0 τ N f v)
      (rhs ⟨i + 1, hi⟩ t) t := by
    filter_upwards [Ioo_mem_nhdsGT hτR] with t ht
    exact hasDerivAt_exactState_of_mem_Ioo hτ0 hτN hτ_mono v hf ht
      (hf_contR.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hlim : ∀ j limF y, limF ≤ 𝓝 α → Filter.Tendsto f limF (𝓝 y) → Filter.Tendsto (rhs j) limF
      (𝓝 (-K * (exactState K C Ts T0 τ N f v α - Ts) + C * v j + y)) :=
    fun j limF _ hle hf_lim ↦
      ((((hTc.tendsto.mono_left hle).sub (tendsto_const_nhds (x := Ts))).const_mul (-K)).add
        (tendsto_const_nhds (x := C * v j))).add hf_lim
  rw [NumericalAnalysis.derivJumpAt_eq_sub hdL hdR
      (hlim _ _ _ nhdsWithin_le_nhds (NumericalAnalysis.tendsto_leftLimitAt hfL))
      (hlim _ _ _ nhdsWithin_le_nhds (NumericalAnalysis.tendsto_rightLimitAt hfR)),
    NumericalAnalysis.jumpAt_def]; ring

end ExactState

/-! ### 4. Continuous Piecewise-C¹ Exact Adjoint Solution -/

section ExactAdjoint

/-- Exact backward solution of `-d\lambda / dt = -K \lambda - (T - \hat{T}) + g`,
`\lambda(t_{\mathrm{final}}) = 0`. -/
noncomputable def exactAdjoint (K tFinal : ℝ) (T THat g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (K * t) * ∫ s in t..tFinal, Real.exp (-K * s) * (THat s - T s + g s)
/-- Definitional unfolding of `exactAdjoint`. -/
theorem exactAdjoint_def (K tFinal : ℝ) (T THat g : ℝ → ℝ) (t : ℝ) :
    exactAdjoint K tFinal T THat g t =
      Real.exp (K * t) * ∫ s in t..tFinal, Real.exp (-K * s) * (THat s - T s + g s) := rfl
/-- Terminal condition `\lambda(t_{\mathrm{final}}) = 0` for `exactAdjoint`. -/
@[simp, grind =] theorem exactAdjoint_right (K tFinal : ℝ) (T THat g : ℝ → ℝ) :
    exactAdjoint K tFinal T THat g tFinal = 0 := by simp [exactAdjoint]

variable {K tFinal : ℝ} {T THat g : ℝ → ℝ}

private lemma intervalIntegrable_adjointIntegrand
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hg : IntervalIntegrable g volume 0 tFinal) :
    IntervalIntegrable (fun s ↦ Real.exp (-K * s) * (THat s - T s + g s)) volume 0 tFinal :=
  intervalIntegrable_exp_mul (-K) ((hTHat.sub hT).add hg)

/-- Whenever `T`, `THat`, `g` are interval-integrable on `0..tFinal`, `exactAdjoint` is continuous
on `[0, tFinal]`. -/
theorem continuousOn_exactAdjoint (hT : IntervalIntegrable T volume 0 tFinal)
    (hTHat : IntervalIntegrable THat volume 0 tFinal) (hg : IntervalIntegrable g volume 0 tFinal) :
    ContinuousOn (exactAdjoint K tFinal T THat g) (Set.Icc 0 tFinal) := by
  have hprim := (intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_adjointIntegrand (K := K) hT hTHat hg) right_mem_uIcc).mono Icc_subset_uIcc
  exact (continuousOn_exp K _).mul
    (hprim.neg.congr fun t _ ↦ by rw [Pi.neg_apply, intervalIntegral.integral_symm tFinal t])

/-- At `t ∈ (0, tFinal)` where `T`, `THat`, `g` are continuous, `exactAdjoint` satisfies
`d\lambda / dt = K \lambda + (T - \hat{T}) - g`. -/
theorem hasDerivAt_exactAdjoint_of_continuousAt {t : ℝ}
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hg : IntervalIntegrable g volume 0 tFinal) (ht : t ∈ Set.Ioo 0 tFinal)
    (hTc : ContinuousAt T t) (hTHatc : ContinuousAt THat t) (hgc : ContinuousAt g t) :
    HasDerivAt (exactAdjoint K tFinal T THat g)
      (K * exactAdjoint K tFinal T THat g t + (T t - THat t) - g t) t := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * (THat s - T s + g s)
  have hφ_all := intervalIntegrable_adjointIntegrand (K := K) hT hTHat hg
  have hI := intervalIntegral.integral_hasDerivAt_left
    (hφ_all.mono_set (uIcc_subset_uIcc_right
      (by rw [uIcc_of_le (ht.1.trans ht.2).le]; exact Ioo_subset_Icc_self ht)))
    (stronglyMeasurableAtFilter_of_intervalIntegrable hφ_all ht)
    (((continuousOn_exp (-K) univ).continuousAt (by simp)).mul ((hTHatc.sub hTc).add hgc))
  refine ((hasDerivAt_exp_mul K t).mul hI).congr_deriv ?_
  have hexp : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
    rw [← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero]
  dsimp only [φ, exactAdjoint]; linear_combination -(THat t - T t + g t) * hexp

/-- When `T`, `THat` are continuous on `[0, tFinal]` and `g` extends continuously onto each
`[τ i, τ (i+1)]`, `exactAdjoint` is `TauCeti.IsPiecewiseC1On` on `[0, tFinal]`. -/
theorem isPiecewiseC1On_exactAdjoint (htFinal : 0 ≤ tFinal) {τ : ℕ → ℝ} {N : ℕ}
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hT : ContinuousOn T (Set.Icc 0 tFinal)) (hTHat : ContinuousOn THat (Set.Icc 0 tFinal))
    (hg_ext : ∀ i : Fin N, ∃ gi : ℝ → ℝ, ContinuousOn gi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      Set.EqOn g gi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) :
    TauCeti.IsPiecewiseC1On (exactAdjoint K tFinal T THat g) 0 tFinal := by
  have hT_int := hT.intervalIntegrable_of_Icc (μ := volume) htFinal
  have hTHat_int := hTHat.intervalIntegrable_of_Icc (μ := volume) htFinal
  refine isPiecewiseC1On_of_piecewise_deriv htFinal hτ0 hτN (continuousOn_exactAdjoint hT_int
    hTHat_int (intervalIntegrable_of_piecewiseContinuousOn hτ0 hτN hτ_mono hg_ext)) fun i ↦ ?_
  obtain ⟨gi, hgi_cont, hgi_eq⟩ := hg_ext i
  have hsub := sub_Icc_of_partition hτ0.symm.le hτN.le hτ_mono i
  refine ⟨fun t ↦ K * exactAdjoint K tFinal T THat g t + (T t - THat t) - gi t,
    (((((continuousOn_exactAdjoint hT_int hTHat_int
      (intervalIntegrable_of_piecewiseContinuousOn hτ0 hτN hτ_mono hg_ext)).mono hsub).const_mul
      K).add ((hT.mono hsub).sub (hTHat.mono hsub)))).sub hgi_cont, fun t ht ↦ ?_⟩
  have ht_Ioo := mem_Ioo_of_partition hτ0.symm.le hτN.le hτ_mono ht
  simpa only [hgi_eq ht] using hasDerivAt_exactAdjoint_of_continuousAt (K := K) hT_int hTHat_int
    (intervalIntegrable_of_piecewiseContinuousOn hτ0 hτN hτ_mono hg_ext) ht_Ioo
    (hT.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2))
    (hTHat.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2))
    (continuousAt_of_eqOn_Ioo ht hgi_eq hgi_cont)

/-- Continuous-source specialization of `isPiecewiseC1On_exactAdjoint`. -/
theorem isPiecewiseC1On_exactAdjoint_of_continuousOn (htFinal : 0 ≤ tFinal) {τ : ℕ → ℝ} {N : ℕ}
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hT : ContinuousOn T (Set.Icc 0 tFinal)) (hTHat : ContinuousOn THat (Set.Icc 0 tFinal))
    (hg : ContinuousOn g (Set.Icc 0 tFinal)) :
    TauCeti.IsPiecewiseC1On (exactAdjoint K tFinal T THat g) 0 tFinal :=
  isPiecewiseC1On_exactAdjoint htFinal hτ0 hτN hτ_mono hT hTHat fun i ↦
    ⟨g, hg.mono (sub_Icc_of_partition hτ0.symm.le hτN.le hτ_mono i), fun _ _ ↦ rfl⟩

/-- **Uniqueness of the piecewise-$C^1$ adjoint solution**: any `TauCeti.IsPiecewiseC1On` solution
`lam` on `[0, tFinal]` with `lam tFinal = 0` satisfying `d\lambda / dt = K \lambda + (T - \hat{T})
- g` off a finite set `F` equals `exactAdjoint K tFinal T THat g` on `[0, tFinal]`. -/
theorem eq_exactAdjoint_of_isPiecewiseC1On (htFinal : 0 ≤ tFinal) {lam : ℝ → ℝ} {F : Finset ℝ}
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hg : IntervalIntegrable g volume 0 tFinal)
    (hlam : TauCeti.IsPiecewiseC1On lam 0 tFinal) (hlam_end : lam tFinal = 0)
    (hode : ∀ t ∈ Set.Ioo 0 tFinal \ (F : Set ℝ),
      HasDerivAt lam (K * lam t + (T t - THat t) - g t) t) :
    Set.EqOn lam (exactAdjoint K tFinal T THat g) (Set.Icc 0 tFinal) := fun t ht ↦ by
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * lam s
  have hΨ_cont : ContinuousOn Ψ (Set.uIcc t tFinal) := by
    rw [uIcc_of_le ht.2]; exact (continuousOn_exp (-K) _).mul
      (((uIcc_of_le htFinal) ▸ hlam.continuousOn).mono (Set.Icc_subset_Icc_left ht.1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hΨ_cont
    (fun s hs ↦ by
      rw [min_eq_left ht.2, max_eq_right ht.2] at hs
      exact ((hasDerivAt_exp_mul (-K) s).mul
        (hode s ⟨⟨ht.1.trans_lt hs.1.1, hs.1.2⟩, hs.2⟩)).congr_deriv
        (by simp only [Pi.neg_apply]; ring))
    ((intervalIntegrable_adjointIntegrand (K := K) hT hTHat hg).neg.mono_set
      (uIcc_subset_uIcc_right (by rw [uIcc_of_le htFinal]; exact ht)))
  rw [show Ψ tFinal = 0 by simp [Ψ, hlam_end], zero_sub] at hftc
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, neg_inj] at hftc
  have hexp : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
    rw [← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero]
  rw [exactAdjoint_def, hftc]; dsimp only [Ψ]; rw [← mul_assoc, hexp, one_mul]

section AdjointPiecewiseC2

variable {τ : ℕ → ℝ} {N : ℕ}
  (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
  (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
  (hg : IntervalIntegrable g volume 0 tFinal)
include hτ0 hτN hτ_mono hT hTHat hg

/-- On `(τ i.1, τ (i.1 + 1))`, `exactAdjoint` has derivative `K * λ t + (T t - THat t) - g t`. -/
theorem hasDerivAt_exactAdjoint_of_mem_Ioo {i : Fin N} {t : ℝ}
    (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) (hTc : ContinuousAt T t)
    (hTHatc : ContinuousAt THat t) (hgc : ContinuousAt g t) :
    HasDerivAt (exactAdjoint K tFinal T THat g)
      (K * exactAdjoint K tFinal T THat g t + (T t - THat t) - g t) t :=
  hasDerivAt_exactAdjoint_of_continuousAt hT hTHat hg (mem_Ioo_of_partition hτ0 hτN hτ_mono ht)
    hTc hTHatc hgc

/-- Pointwise derivative formula for `exactAdjoint` on `(τ i.1, τ (i.1 + 1))`. -/
theorem deriv_exactAdjoint_eq {i : Fin N} {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)))
    (hTc : ContinuousAt T t) (hTHatc : ContinuousAt THat t) (hgc : ContinuousAt g t) :
    deriv (exactAdjoint K tFinal T THat g) t =
      K * exactAdjoint K tFinal T THat g t + (T t - THat t) - g t :=
  (hasDerivAt_exactAdjoint_of_mem_Ioo hτ0 hτN hτ_mono hT hTHat hg ht hTc hTHatc hgc).deriv

/-- Continuity of the extended piece derivative of `exactAdjoint` on `[τ i.1, τ (i.1 + 1)]`. -/
theorem continuousOn_exactAdjoint_deriv_piece {gi : ℝ → ℝ} (i : Fin N)
    (hT_cont : ContinuousOn T (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hTHat_cont : ContinuousOn THat (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hgi_cont : ContinuousOn gi (Set.Icc (τ i.1) (τ (i.1 + 1)))) :
    ContinuousOn (fun t ↦ K * exactAdjoint K tFinal T THat g t + (T t - THat t) - gi t)
      (Set.Icc (τ i.1) (τ (i.1 + 1))) :=
  ((((continuousOn_exactAdjoint hT hTHat hg).mono
    (sub_Icc_of_partition hτ0 hτN hτ_mono i)).const_mul K).add (hT_cont.sub hTHat_cont)).sub
    hgi_cont

/-- When `T`, `THat`, `g` are `C¹` on `(τ i.1, τ (i.1 + 1))`, `deriv (exactAdjoint ...)` has
derivative `K^2 * λ t + K * (T t - THat t - g t) + T' t - THat' t - g' t`. -/
theorem hasDerivAt_deriv_exactAdjoint_of_mem_Ioo {T' THat' g' : ℝ → ℝ} {i : Fin N}
    (hT_cont : ContinuousOn T (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hTHat_cont : ContinuousOn THat (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hg_cont : ContinuousOn g (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)))
    (hT' : HasDerivAt T (T' t) t) (hTHat' : HasDerivAt THat (THat' t) t)
    (hg' : HasDerivAt g (g' t) t) :
    HasDerivAt (deriv (exactAdjoint K tFinal T THat g))
      (K ^ 2 * exactAdjoint K tFinal T THat g t + K * (T t - THat t - g t) +
        T' t - THat' t - g' t) t := by
  have hlam_d := hasDerivAt_exactAdjoint_of_mem_Ioo (K := K) (tFinal := tFinal)
    hτ0 hτN hτ_mono hT hTHat hg ht (hT_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
    (hTHat_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine ((((hlam_d.const_mul K).add (hT'.sub hTHat')).sub hg').congr_deriv
    (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact deriv_exactAdjoint_eq hτ0 hτN hτ_mono hT hTHat hg hs
    (hT_cont.continuousAt (isOpen_Ioo.mem_nhds hs))
    (hTHat_cont.continuousAt (isOpen_Ioo.mem_nhds hs))
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hs))

/-- When `T`, `THat`, and `g`'s piece extension `gi` are `C¹` on `[τ i.1, τ (i.1 + 1)]`,
`exactAdjoint` is `ContDiffOn ℝ 2` on `[τ i.1, τ (i.1 + 1)]`. -/
theorem contDiffOn_exactAdjoint_two_piece {T' THat' gi gi' : ℝ → ℝ} (i : Fin N)
    (hT_cont : ContinuousOn T (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hT'_cont : ContinuousOn T' (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hT_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt T (T' t) t)
    (hTHat_cont : ContinuousOn THat (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hTHat'_cont : ContinuousOn THat' (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hTHat_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt THat (THat' t) t)
    (hgi_eq : Set.EqOn g gi (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hgi_cont : ContinuousOn gi (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hgi'_cont : ContinuousOn gi' (Set.Icc (τ i.1) (τ (i.1 + 1))))
    (hgi_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt gi (gi' t) t) :
    ContDiffOn ℝ 2 (exactAdjoint K tFinal T THat g) (Set.Icc (τ i.1) (τ (i.1 + 1))) := by
  let dlam : ℝ → ℝ := fun s ↦ K * exactAdjoint K tFinal T THat g s + (T s - THat s) - gi s
  have hdlam_cont := continuousOn_exactAdjoint_deriv_piece (K := K) (tFinal := tFinal)
    hτ0 hτN hτ_mono hT hTHat hg i hT_cont hTHat_cont hgi_cont
  have hd : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)),
      HasDerivAt (exactAdjoint K tFinal T THat g) (dlam t) t := fun t ht ↦ by
    simpa only [dlam, hgi_eq ht] using hasDerivAt_exactAdjoint_of_mem_Ioo hτ0 hτN hτ_mono
      hT hTHat hg ht (hT_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      (hTHat_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      (continuousAt_of_eqOn_Ioo ht hgi_eq hgi_cont)
  exact contDiffOn_two_of_piece
    ((continuousOn_exactAdjoint hT hTHat hg).mono (sub_Icc_of_partition hτ0 hτN hτ_mono i))
    hdlam_cont ((((hdlam_cont.const_mul K).add hT'_cont).sub hTHat'_cont).sub hgi'_cont) hd
    fun t ht ↦ ((((hd t ht).const_mul K).add ((hT_deriv t ht).sub (hTHat_deriv t ht))).sub
      (hgi_deriv t ht)).congr_deriv (by simp only [Pi.add_apply, Pi.sub_apply, dlam]; ring)

/-- Second-derivative bound for `exactAdjoint` on `(τ i.1, τ (i.1 + 1))`. -/
theorem abs_deriv_deriv_exactAdjoint_le {T' THat' g' : ℝ → ℝ} {i : Fin N}
    (hT_cont : ContinuousOn T (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hTHat_cont : ContinuousOn THat (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hg_cont : ContinuousOn g (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hT_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt T (T' t) t)
    (hTHat_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt THat (THat' t) t)
    (hg_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt g (g' t) t)
    {Mlam MT MTHat Mg MT' MTHat' Mg' : ℝ}
    (hMlam : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |exactAdjoint K tFinal T THat g t| ≤ Mlam)
    (hMT : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |T t| ≤ MT)
    (hMTHat : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |THat t| ≤ MTHat)
    (hMg : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |g t| ≤ Mg)
    (hMT' : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |T' t| ≤ MT')
    (hMTHat' : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |THat' t| ≤ MTHat')
    (hMg' : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |g' t| ≤ Mg')
    {t : ℝ} (ht : t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1))) :
    |deriv (deriv (exactAdjoint K tFinal T THat g)) t| ≤
      K ^ 2 * Mlam + |K| * (MT + MTHat + Mg) + MT' + MTHat' + Mg' := by
  have hd2 := hasDerivAt_deriv_exactAdjoint_of_mem_Ioo (K := K) (tFinal := tFinal)
    hτ0 hτN hτ_mono hT hTHat hg hT_cont hTHat_cont hg_cont ht
    (hT_deriv t ht) (hTHat_deriv t ht) (hg_deriv t ht)
  rw [hd2.deriv]
  set A := K ^ 2 * exactAdjoint K tFinal T THat g t + K * (T t - THat t - g t)
  have h1 : |A| ≤ K ^ 2 * Mlam + |K| * (MT + MTHat + Mg) := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (sq_nonneg K), abs_mul K]
    exact add_le_add (mul_le_mul_of_nonneg_left (hMlam t ht) (sq_nonneg K))
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (hMT t ht) (hMTHat t ht))) (hMg t ht))) (abs_nonneg K))
  have h2 := (abs_sub (A + T' t) (THat' t)).trans
    (add_le_add ((abs_add_le A (T' t)).trans (add_le_add h1 (hMT' t ht))) (hMTHat' t ht))
  linarith [(abs_sub (A + T' t - THat' t) (g' t)).trans (add_le_add h2 (hMg' t ht))]
end AdjointPiecewiseC2
/-- Uniform a priori bound for `|exactAdjoint ... t|` on `[0, tFinal]` when `0 ≤ K`. -/
theorem abs_exactAdjoint_le (htFinal : 0 ≤ tFinal) (hK : 0 ≤ K)
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hg : IntervalIntegrable g volume 0 tFinal) {MT MTHat Mg : ℝ}
    (hMT : ∀ s ∈ Set.Icc 0 tFinal, |T s| ≤ MT) (hMTHat : ∀ s ∈ Set.Icc 0 tFinal, |THat s| ≤ MTHat)
    (hMg : ∀ s ∈ Set.Icc 0 tFinal, |g s| ≤ Mg) {t : ℝ} (ht : t ∈ Set.Icc 0 tFinal) :
    |exactAdjoint K tFinal T THat g t| ≤ tFinal * (MTHat + MT + Mg) := by
  have hrew : exactAdjoint K tFinal T THat g t =
      ∫ s in t..tFinal, Real.exp (K * (t - s)) * (THat s - T s + g s) := by
    rw [exactAdjoint_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hforced : IntervalIntegrable
      (fun s ↦ Real.exp (K * (t - s)) * (THat s - T s + g s)) volume t tFinal := by
    have hst := (intervalIntegrable_adjointIntegrand (K := K) hT hTHat hg).mono_set
      (uIcc_subset_uIcc_right (by rw [uIcc_of_le htFinal]; exact ht))
    simpa only [← mul_assoc, ← Real.exp_add, show ∀ s, K * t + -K * s = K * (t - s) by
      intro s; ring] using hst.const_mul (Real.exp (K * t))
  have h1 : 0 ≤ MTHat := (abs_nonneg (THat 0)).trans (hMTHat 0 ⟨le_rfl, htFinal⟩)
  have h2 : 0 ≤ MT := (abs_nonneg (T 0)).trans (hMT 0 ⟨le_rfl, htFinal⟩)
  have h3 : 0 ≤ Mg := (abs_nonneg (g 0)).trans (hMg 0 ⟨le_rfl, htFinal⟩)
  rw [hrew]
  refine (abs_integral_exp_le (M := MTHat + MT + Mg) ht.2 hforced
    (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr hs.1)) fun s hs ↦ ?_).trans
    (mul_le_mul_of_nonneg_right (sub_le_self tFinal ht.1) (by linarith))
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (hMTHat s ⟨ht.1.trans hs.1, hs.2⟩) (hMT s ⟨ht.1.trans hs.1, hs.2⟩)))
    (hMg s ⟨ht.1.trans hs.1, hs.2⟩))

/-- Exact zero backward jump `[\lambda]_{\alpha}^{\leftarrow} = 0` at `α ∈ (0, tFinal)`. -/
theorem backwardJumpAt_exactAdjoint_eq_zero
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hg : IntervalIntegrable g volume 0 tFinal) {α : ℝ} (hα : α ∈ Set.Ioo 0 tFinal) :
    NumericalAnalysis.backwardJumpAt (exactAdjoint K tFinal T THat g) α = 0 :=
  NumericalAnalysis.backwardJumpAt_eq_zero_of_continuousAt
    ((continuousOn_exactAdjoint hT hTHat hg).continuousAt (Icc_mem_nhds hα.1 hα.2))

/-- Exact backward derivative jump `[d\lambda / dt]_{\alpha}^{\leftarrow} =
-[g]_{\alpha}^{\leftarrow}` at `α ∈ (0, tFinal)` when `T, THat` are continuous at `α` and
`T, THat, g` are continuous on punctured neighborhoods of `α` with one-sided limits of `g`. -/
theorem backwardDerivJumpAt_exactAdjoint_eq {α : ℝ}
    (hT : IntervalIntegrable T volume 0 tFinal) (hTHat : IntervalIntegrable THat volume 0 tFinal)
    (hg : IntervalIntegrable g volume 0 tFinal) (hα : α ∈ Set.Ioo 0 tFinal)
    (hTc : ContinuousAt T α) (hTHatc : ContinuousAt THat α)
    (hT_near : ∀ᶠ t in 𝓝[≠] α, ContinuousAt T t) (hTHat_near : ∀ᶠ t in 𝓝[≠] α, ContinuousAt THat t)
    (hg_near : ∀ᶠ t in 𝓝[≠] α, ContinuousAt g t)
    (hgL : ∃ yL, Filter.Tendsto g (𝓝[<] α) (𝓝 yL))
    (hgR : ∃ yR, Filter.Tendsto g (𝓝[>] α) (𝓝 yR)) :
    NumericalAnalysis.backwardDerivJumpAt (exactAdjoint K tFinal T THat g) α =
      -NumericalAnalysis.backwardJumpAt g α := by
  have hlam_c := (continuousOn_exactAdjoint (K := K) hT hTHat hg).continuousAt
    (Icc_mem_nhds hα.1 hα.2)
  have hd_near : ∀ᶠ t in 𝓝[≠] α, HasDerivAt (exactAdjoint K tFinal T THat g)
      (K * exactAdjoint K tFinal T THat g t + (T t - THat t) - g t) t := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hα), hT_near, hTHat_near, hg_near]
      with t ht hTt hTHatt hgt
    exact hasDerivAt_exactAdjoint_of_continuousAt hT hTHat hg ht hTt hTHatt hgt
  have hlim : ∀ limF y, limF ≤ 𝓝 α → Filter.Tendsto g limF (𝓝 y) →
      Filter.Tendsto (fun t ↦ K * exactAdjoint K tFinal T THat g t + (T t - THat t) - g t) limF
        (𝓝 (K * exactAdjoint K tFinal T THat g α + (T α - THat α) - y)) :=
    fun limF _ hle hg_lim ↦ (((hlam_c.tendsto.mono_left hle).const_mul K).add
      ((hTc.tendsto.mono_left hle).sub (hTHatc.tendsto.mono_left hle))).sub hg_lim
  rw [NumericalAnalysis.backwardDerivJumpAt_eq_sub
      (hd_near.filter_mono (nhdsWithin_mono α fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht)))
      (hd_near.filter_mono (nhdsWithin_mono α fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
      (hlim _ _ nhdsWithin_le_nhds (NumericalAnalysis.tendsto_leftLimitAt hgL))
      (hlim _ _ nhdsWithin_le_nhds (NumericalAnalysis.tendsto_rightLimitAt hgR)),
    NumericalAnalysis.backwardJumpAt_def]; ring

/-- Partition-node specialization of `backwardDerivJumpAt_exactAdjoint_eq` at `α = τ (i + 1)`. -/
theorem backwardDerivJumpAt_exactAdjoint_eq_of_continuousOn {τ : ℕ → ℝ} {N i : ℕ}
    (hi : i + 1 < N) (hτ0 : 0 ≤ τ 0) (hτN : τ N ≤ tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hτL : τ i < τ (i + 1)) (hτR : τ (i + 1) < τ (i + 2)) (htFinal : 0 ≤ tFinal)
    (hT : ContinuousOn T (Set.Icc 0 tFinal)) (hTHat : ContinuousOn THat (Set.Icc 0 tFinal))
    (hg : IntervalIntegrable g volume 0 tFinal)
    (hg_contL : ContinuousOn g (Set.Ioo (τ i) (τ (i + 1))))
    (hg_contR : ContinuousOn g (Set.Ioo (τ (i + 1)) (τ (i + 2))))
    (hgL : ∃ yL, Filter.Tendsto g (𝓝[<] τ (i + 1)) (𝓝 yL))
    (hgR : ∃ yR, Filter.Tendsto g (𝓝[>] τ (i + 1)) (𝓝 yR)) :
    NumericalAnalysis.backwardDerivJumpAt (exactAdjoint K tFinal T THat g) (τ (i + 1)) =
      -NumericalAnalysis.backwardJumpAt g (τ (i + 1)) := by
  let α := τ (i + 1); have hα := mem_Ioo_of_adjacent hi hτ0 hτN hτ_mono hτL hτR
  have hg_near : ∀ᶠ t in 𝓝[≠] α, ContinuousAt g t := by
    have hmem : Set.Ioo (τ i) α ∪ Set.Ioo α (τ (i + 2)) ∈ 𝓝[≠] α := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioo (τ i) (τ (i + 2)), isOpen_Ioo.mem_nhds ⟨hτL, hτR⟩, fun t ⟨ht1, ht2⟩ ↦
        (lt_or_gt_of_ne ht2).elim (fun hlt ↦ Or.inl ⟨ht1.1, hlt⟩) (fun hgt ↦ Or.inr ⟨hgt, ht1.2⟩)⟩
    filter_upwards [hmem] with t ht; exact ht.elim
      (fun htL ↦ hg_contL.continuousAt (isOpen_Ioo.mem_nhds htL))
      (fun htR ↦ hg_contR.continuousAt (isOpen_Ioo.mem_nhds htR))
  exact backwardDerivJumpAt_exactAdjoint_eq (hT.intervalIntegrable_of_Icc htFinal)
    (hTHat.intervalIntegrable_of_Icc htFinal) hg hα (hT.continuousAt (Icc_mem_nhds hα.1 hα.2))
    (hTHat.continuousAt (Icc_mem_nhds hα.1 hα.2)) (continuousAt_nhdsNE_of_Icc hT hα)
    (continuousAt_nhdsNE_of_Icc hTHat hα) hg_near hgL hgR

end ExactAdjoint

/-! ### 5. Tracking Objective Functional -/

section ObjectiveFunctional

/-- Quadratic $L^2$ tracking objective `(1 / 2) * ∫_0^{tFinal} (T t - THat t)^2 dt`. -/
noncomputable def trackingObj (tFinal : ℝ) (THat T : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..tFinal, (T t - THat t) ^ 2
/-- Definitional unfolding of `trackingObj`. -/
theorem trackingObj_def (tFinal : ℝ) (THat T : ℝ → ℝ) :
    trackingObj tFinal THat T = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..tFinal, (T t - THat t) ^ 2 := rfl
/-- Reduced-space tracking objective `J(v) = trackingObj tFinal THat (exactState ... v)`. -/
noncomputable def reducedTrackingObj (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (v : Fin N → ℝ) : ℝ :=
  trackingObj tFinal THat (exactState K C Ts T0 τ N f v)
/-- Definitional unfolding of `reducedTrackingObj`. -/
theorem reducedTrackingObj_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (v : Fin N → ℝ) :
    reducedTrackingObj K C Ts T0 tFinal τ N f THat v =
      trackingObj tFinal THat (exactState K C Ts T0 τ N f v) := rfl
/-- Nonnegativity of `trackingObj` when `0 ≤ tFinal`. -/
theorem trackingObj_nonneg {tFinal : ℝ} (htFinal : 0 ≤ tFinal) (THat T : ℝ → ℝ) :
    0 ≤ trackingObj tFinal THat T :=
  mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg htFinal fun _ _ ↦ sq_nonneg _)
/-- Congruence of `trackingObj` for state functions agreeing on `[[0, tFinal]]`. -/
theorem trackingObj_congr {tFinal : ℝ} {THat T₁ T₂ : ℝ → ℝ}
    (hEq : Set.EqOn T₁ T₂ (Set.uIcc 0 tFinal)) :
    trackingObj tFinal THat T₁ = trackingObj tFinal THat T₂ := by
  rw [trackingObj_def, trackingObj_def]; congr 1
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [hEq ht]
/-- Nonnegativity of `reducedTrackingObj` when `0 ≤ tFinal`. -/
theorem reducedTrackingObj_nonneg {K C Ts T0 tFinal : ℝ} (htFinal : 0 ≤ tFinal)
    (τ : ℕ → ℝ) (N : ℕ) (f THat : ℝ → ℝ) (v : Fin N → ℝ) :
    0 ≤ reducedTrackingObj K C Ts T0 tFinal τ N f THat v := trackingObj_nonneg htFinal THat _

end ObjectiveFunctional

end Papers.arxiv_2104_08649
