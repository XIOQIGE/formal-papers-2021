module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Andriushchenko, Milan Ceska,
   Sebastian Junges, Joost-Pieter Katoen, "Inductive Synthesis for Probabilistic Programs
   Reaches New Horizons", arXiv:2101.12683, https://arxiv.org/abs/2101.12683. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12683.Defs

import CslibFrontier.Foundations.Analysis.ENNRealTsum
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Path-Measure and Bellman Characterization of Reachability Probabilities

This module establishes the equivalence between the infinite-path probability measure semantics
of unbounded reachability (`TauCeti.Probability.markovChainLaw`), the finite-horizon supremum,
and the Knaster–Tarski least fixed point of the Bellman operator, together with basic properties
of families of Markov chains (`main.tex:336-359, 415-419`).

## Main results

* `pathMeasure_withinEvent_eq_reachProbWithin`: finite-horizon path measure equals the recursive
  Bellman iteration `reachProbWithin`.
* `reachProb_eq_iSup_within`: `ℙ[D, s ⊨ ♢T] = ⨆ n, reachProbWithin D T n s`.
* `reachProb_bellman`, `reachProb_eq_lfp`: `reachProb D T` is the least fixed point of
  `bellmanOp D T`.
* `reachProb_of_closed_disjoint`: states in a closed set disjoint from `T` have reachability
  probability `0`.
* `reachProb_eq_of_eq_on_reachable`: reachability probability from `s` depends only on transitions
  at states reachable from `s`.
* `MCFamily.induce_trans_eq_sum`: `ℬ_r(s, s') = ∑_{k, r(k) = s'} ℬ(s)(k)` (Definition 3).
* `MCFamily.card_realizations_eq_prod`: `|ℛ^𝒟| = ∏_{k ∈ K} |V_k|` (`main.tex:419`).
* `MCFamily.exists_maximal_and_minimal_of_feasible`: finite families admit maximal and minimal
  optimal realizations whenever feasible (`main.tex:355-359`).

## References

* Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen,
  *Inductive Synthesis for Probabilistic Programs Reaches New Horizons*, `arXiv:2101.12683` (2021).
-/

public section

open scoped ENNReal unitInterval
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2101_12683

section PathMeasureBridge

variable {S : Type*}

private lemma measurableSet_withinEvent (T : Set S) (n : ℕ) :
    @MeasurableSet (ℕ → S) (@MeasurableSpace.pi ℕ (fun _ => S) (fun _ => ⊤)) (withinEvent T n) := by
  let _ : MeasurableSpace S := ⊤
  have hEq : withinEvent T n = ⋃ k ∈ Finset.range (n + 1), (fun ω : ℕ → S => ω k) ⁻¹' T := by
    ext ω
    simp [mem_withinEvent_iff]
  rw [hEq]
  exact Finset.measurableSet_biUnion _ fun k _ => (measurable_pi_apply k) trivial

private lemma withinEvent_mono (T : Set S) : Monotone (withinEvent T) := by
  intro m n hmn ω hω
  rw [mem_withinEvent_iff] at hω ⊢
  obtain ⟨k, hkm, hkT⟩ := hω
  exact ⟨k, le_trans hkm hmn, hkT⟩

private lemma iUnion_withinEvent (T : Set S) :
    (⋃ n : ℕ, withinEvent T n) = eventuallyEvent T := by
  ext ω
  simp only [Set.mem_iUnion, mem_withinEvent_iff, mem_eventuallyEvent_iff]
  constructor
  · rintro ⟨_, k, _, hkT⟩
    exact ⟨k, hkT⟩
  · rintro ⟨n, hnT⟩
    exact ⟨n, n, le_rfl, hnT⟩

variable [Countable S]

/-- Finite-horizon reachability probability under `pathMeasure` equals the recursive definition
`reachProbWithin`. -/
theorem pathMeasure_withinEvent_eq_reachProbWithin (D : MC S) (T : Set S) (n : ℕ) (s : S) :
    pathMeasure D s (withinEvent T n) = reachProbWithin D T n s := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  set κ : Kernel S S := Kernel.ofPMF D.chain.step
  induction n generalizing s with
  | zero =>
    have h0 : withinEvent T 0 = (fun ω : ℕ → S => ω 0) ⁻¹' T := by
      ext ω
      simp [mem_withinEvent_iff]
    rw [h0, pathMeasure_eq_markovChainLaw]
    have hmap := Measure.map_apply (μ := markovChainLaw (Measure.dirac s) κ)
      (measurable_pi_apply 0) (s := T) trivial
    rw [← hmap, markovChainLaw_map_eval_zero, Measure.dirac_apply' s trivial]
    by_cases hs : s ∈ T
    · simp [reachProbWithin_zero_of_mem, hs]
    · simp [reachProbWithin_zero_of_notMem, hs]
  | succ n ih =>
    by_cases hs : s ∈ T
    · rw [reachProbWithin_succ_of_mem D hs, pathMeasure_eq_markovChainLaw]
      have hae : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac s) κ), ω 0 = s :=
        markovChainLaw_dirac_ae_apply_zero (κ := κ) s
      have hmem : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac s) κ), ω ∈ withinEvent T (n + 1) :=
        hae.mono fun ω hω =>
          (mem_withinEvent_iff T (n + 1) ω).mpr ⟨0, Nat.zero_le _, by simpa [hω] using hs⟩
      have huniv : markovChainLaw (Measure.dirac s) κ (withinEvent T (n + 1)) =
          markovChainLaw (Measure.dirac s) κ Set.univ := by
        refine measure_congr ?_
        filter_upwards [hmem] with ω hω
        simp [hω]
      rw [huniv, measure_univ]
    · rw [reachProbWithin_succ_of_notMem D hs, pathMeasure_eq_markovChainLaw]
      have hae : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac s) κ), ω 0 = s :=
        markovChainLaw_dirac_ae_apply_zero (κ := κ) s
      have hset : withinEvent T (n + 1) =ᵐ[markovChainLaw (Measure.dirac s) κ]
          TauCeti.Probability.shift S ⁻¹' withinEvent T n := by
        filter_upwards [hae] with ω hω
        simp only [Set.mem_preimage, mem_withinEvent_iff, TauCeti.Probability.shift_apply]
        constructor
        · rintro ⟨k, hk, hkT⟩
          cases k with
          | zero => exact (hs (by simpa [hω] using hkT)).elim
          | succ m => exact ⟨m, Nat.le_of_succ_le_succ hk, hkT⟩
        · rintro ⟨m, hm, hmT⟩
          exact ⟨m + 1, Nat.succ_le_succ hm, hmT⟩
      rw [measure_congr hset]
      have hmW : MeasurableSet (withinEvent T n) := measurableSet_withinEvent T n
      have hshift : Measurable (TauCeti.Probability.shift S) := by
        simpa using (TauCeti.Probability.measurable_shift_iterate (α := S) 1)
      rw [← Measure.map_apply hshift hmW]
      have hiter :
          (markovChainLaw (Measure.dirac s) κ).map (TauCeti.Probability.shift S) =
            markovChainLaw (((κ ^ 1 : Kernel S S) ∘ₘ Measure.dirac s)) κ := by
        simpa using Measure.markovChainLaw_map_shift_iterate (Measure.dirac s) κ 1
      have hcomp : κ ∘ₘ Measure.dirac s = κ s := Measure.dirac_bind κ.measurable s
      rw [hiter, pow_one, hcomp, Measure.markovChainLaw_eq_comp]
      rw [Measure.bind_apply hmW κ.markovChainKernel.aemeasurable]
      rw [Kernel.ofPMF_apply, lintegral_countable']
      refine tsum_congr fun t => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t),
        Kernel.markovChainKernel_apply, mul_comm]
      have iht := ih t
      rw [pathMeasure_eq_markovChainLaw] at iht
      exact congrArg (D.chain s t * ·) iht

/-- Unbounded reachability probability equals the monotone supremum of finite-horizon
reachability probabilities. -/
theorem reachProb_eq_iSup_within (D : MC S) (T : Set S) (s : S) :
    reachProb D T s = ⨆ n : ℕ, reachProbWithin D T n s := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  rw [reachProb_eq_pathMeasure, ← iUnion_withinEvent, (withinEvent_mono T).measure_iUnion]
  exact iSup_congr fun n => pathMeasure_withinEvent_eq_reachProbWithin D T n s

theorem reachProb_le_one (D : MC S) (T : Set S) (s : S) : reachProb D T s ≤ 1 := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  calc
    reachProb D T s = pathMeasure D s (eventuallyEvent T) := reachProb_eq_pathMeasure D T s
    _ ≤ pathMeasure D s Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := by
      rw [pathMeasure_eq_markovChainLaw]
      exact measure_univ

theorem reachProb_ne_top (D : MC S) (T : Set S) (s : S) : reachProb D T s ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (reachProb_le_one D T s)

theorem reachProbReal_nonneg (D : MC S) (T : Set S) (s : S) : 0 ≤ reachProbReal D T s := by
  rw [reachProbReal_eq_toReal]
  exact ENNReal.toReal_nonneg

theorem reachProbReal_le_one (D : MC S) (T : Set S) (s : S) : reachProbReal D T s ≤ 1 := by
  rw [reachProbReal_eq_toReal, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (reachProb_le_one D T s)

theorem reachProbReal_mem_unitInterval (D : MC S) (T : Set S) (s : S) :
    reachProbReal D T s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨reachProbReal_nonneg D T s, reachProbReal_le_one D T s⟩

theorem ofReal_reachProbReal (D : MC S) (T : Set S) (s : S) :
    ENNReal.ofReal (reachProbReal D T s) = reachProb D T s := by
  rw [reachProbReal_eq_toReal]
  exact ENNReal.ofReal_toReal (reachProb_ne_top D T s)

theorem reachProbReal_le_iff {S₁ S₂ : Type*} [Countable S₁] [Countable S₂]
    (D₁ : MC S₁) (T₁ : Set S₁) (s₁ : S₁) (D₂ : MC S₂) (T₂ : Set S₂) (s₂ : S₂) :
    reachProbReal D₁ T₁ s₁ ≤ reachProbReal D₂ T₂ s₂ ↔ reachProb D₁ T₁ s₁ ≤ reachProb D₂ T₂ s₂ := by
  rw [reachProbReal_eq_toReal, reachProbReal_eq_toReal]
  exact ENNReal.toReal_le_toReal (reachProb_ne_top D₁ T₁ s₁) (reachProb_ne_top D₂ T₂ s₂)

theorem reachProbReal_eq_iff {S₁ S₂ : Type*} [Countable S₁] [Countable S₂]
    (D₁ : MC S₁) (T₁ : Set S₁) (s₁ : S₁) (D₂ : MC S₂) (T₂ : Set S₂) (s₂ : S₂) :
    reachProbReal D₁ T₁ s₁ = reachProbReal D₂ T₂ s₂ ↔ reachProb D₁ T₁ s₁ = reachProb D₂ T₂ s₂ := by
  rw [reachProbReal_eq_toReal, reachProbReal_eq_toReal]
  exact ENNReal.toReal_eq_toReal_iff' (reachProb_ne_top D₁ T₁ s₁) (reachProb_ne_top D₂ T₂ s₂)

end PathMeasureBridge

section BellmanAndLfp

variable {S : Type*}

theorem reachProbWithin_mono (D : MC S) (T : Set S) :
    Monotone (reachProbWithin D T) := by
  refine monotone_nat_of_le_succ fun n s => ?_
  induction n generalizing s with
  | zero =>
    by_cases hs : s ∈ T
    · rw [reachProbWithin_zero_of_mem D hs, reachProbWithin_succ_of_mem D hs]
    · rw [reachProbWithin_zero_of_notMem D hs]
      exact zero_le
  | succ n ih =>
    by_cases hs : s ∈ T
    · rw [reachProbWithin_succ_of_mem D hs, reachProbWithin_succ_of_mem D hs]
    · rw [reachProbWithin_succ_of_notMem D hs, reachProbWithin_succ_of_notMem D hs]
      exact tsum_le_tsum fun t => mul_le_mul_right (ih t) (D.chain s t)

theorem reachProbWithin_le_one (D : MC S) (T : Set S) (n : ℕ) (s : S) :
    reachProbWithin D T n s ≤ 1 := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s ∈ T
    · rw [reachProbWithin_zero_of_mem D hs]
    · rw [reachProbWithin_zero_of_notMem D hs]; exact zero_le
  | succ n ih =>
    by_cases hs : s ∈ T
    · rw [reachProbWithin_succ_of_mem D hs]
    · rw [reachProbWithin_succ_of_notMem D hs]
      calc
        ∑' t, D.chain s t * reachProbWithin D T n t
            ≤ ∑' t, D.chain s t * 1 := tsum_le_tsum fun t => mul_le_mul_right (ih t) _
        _ = 1 := by simp [(D.chain s).tsum_coe]

theorem reachProbWithin_eq_bellmanOp_succ (D : MC S) (T : Set S) (n : ℕ) :
    reachProbWithin D T (n + 1) = bellmanOp D T (reachProbWithin D T n) := by
  funext s
  by_cases hs : s ∈ T
  · rw [reachProbWithin_succ_of_mem D hs, bellmanOp_of_mem D _ hs]
  · rw [reachProbWithin_succ_of_notMem D hs, bellmanOp_of_notMem D _ hs]

theorem reachProbWithin_zero_eq_bellmanOp_zero (D : MC S) (T : Set S) :
    reachProbWithin D T 0 = bellmanOp D T 0 := by
  funext s
  by_cases hs : s ∈ T
  · rw [reachProbWithin_zero_of_mem D hs, bellmanOp_of_mem D _ hs]
  · rw [reachProbWithin_zero_of_notMem D hs, bellmanOp_of_notMem D _ hs]
    simp

theorem reachProbWithin_eq_iterate_bellmanOp (D : MC S) (T : Set S) (n : ℕ) :
    reachProbWithin D T n = (bellmanOp D T)^[n + 1] 0 := by
  induction n with
  | zero => simpa using reachProbWithin_zero_eq_bellmanOp_zero D T
  | succ n ih =>
    rw [reachProbWithin_eq_bellmanOp_succ, ih, ← Function.iterate_succ_apply' (bellmanOp D T)]

/-- `bellmanOp` preserves monotone `ℕ`-suprema (Scott/`ω`-continuity). -/
theorem bellmanOp_iSup (D : MC S) (T : Set S) {f : ℕ → S → ℝ≥0∞} (hf : Monotone f) :
    bellmanOp D T (⨆ n, f n) = ⨆ n, bellmanOp D T (f n) := by
  funext s
  rw [iSup_apply]
  by_cases hs : s ∈ T
  · simp [bellmanOp_of_mem D _ hs]
  · rw [bellmanOp_of_notMem D _ hs]
    simp_rw [bellmanOp_of_notMem D _ hs, iSup_apply]
    have hmul : ∀ t, D.chain s t * (⨆ n, f n t) = ⨆ n, D.chain s t * f n t :=
      fun t => ENNReal.mul_iSup _ _
    simp_rw [hmul]
    exact ENNReal.tsum_iSup_of_monotone fun t _ _ hmn => mul_le_mul_right (hf hmn t) _

variable [Countable S]

/-- Unbounded reachability satisfies the Bellman fixed-point equation. -/
theorem reachProb_bellman (D : MC S) (T : Set S) :
    bellmanOp D T (reachProb D T) = reachProb D T := by
  have hrp : reachProb D T = ⨆ n, reachProbWithin D T n := by
    funext s
    rw [reachProb_eq_iSup_within, iSup_apply]
  rw [hrp, bellmanOp_iSup D T (reachProbWithin_mono D T)]
  funext s
  rw [iSup_apply, iSup_apply]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    rw [← reachProbWithin_eq_bellmanOp_succ]
    exact le_iSup (fun m => reachProbWithin D T m s) (n + 1)
  · refine iSup_le fun n => ?_
    cases n with
    | zero =>
      calc
        reachProbWithin D T 0 s ≤ reachProbWithin D T 1 s :=
          reachProbWithin_mono D T (Nat.zero_le 1) s
        _ = bellmanOp D T (reachProbWithin D T 0) s := by
          rw [reachProbWithin_eq_bellmanOp_succ]
        _ ≤ ⨆ m, bellmanOp D T (reachProbWithin D T m) s :=
          le_iSup (fun m => bellmanOp D T (reachProbWithin D T m) s) 0
    | succ n =>
      rw [reachProbWithin_eq_bellmanOp_succ]
      exact le_iSup (fun m => bellmanOp D T (reachProbWithin D T m) s) n

theorem reachProb_of_mem_target (D : MC S) {T : Set S} {s : S} (hs : s ∈ T) :
    reachProb D T s = 1 := by
  have h := congrFun (reachProb_bellman D T) s
  rw [bellmanOp_of_mem D _ hs] at h
  exact h.symm

theorem reachProb_of_notMem_target (D : MC S) {T : Set S} {s : S} (hs : s ∉ T) :
    reachProb D T s = ∑' t, D.chain s t * reachProb D T t := by
  have h := congrFun (reachProb_bellman D T) s
  rw [bellmanOp_of_notMem D _ hs] at h
  exact h.symm

theorem reachProbReal_of_mem_target (D : MC S) {T : Set S} {s : S} (hs : s ∈ T) :
    reachProbReal D T s = 1 := by
  rw [reachProbReal_eq_toReal, reachProb_of_mem_target D hs, ENNReal.toReal_one]

theorem reachProbReal_of_notMem_target_fintype [Fintype S] (D : MC S) {T : Set S} {s : S}
    (hs : s ∉ T) :
    reachProbReal D T s = ∑ t : S, (D.chain s t).toReal * reachProbReal D T t := by
  rw [reachProbReal_eq_toReal, reachProb_of_notMem_target D hs, tsum_fintype,
    ENNReal.toReal_sum
      (fun t _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (reachProb_ne_top _ _ _))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ENNReal.toReal_mul, reachProbReal_eq_toReal]

/-- Park induction: any post-fixed point (superharmonic function) upper-bounds `reachProb D T`. -/
theorem reachProb_le_of_postfixed (D : MC S) (T : Set S) {v : S → ℝ≥0∞}
    (hv : bellmanOp D T v ≤ v) : reachProb D T ≤ v := by
  intro s
  rw [reachProb_eq_iSup_within]
  refine iSup_le fun n => ?_
  induction n generalizing s with
  | zero =>
    calc
      reachProbWithin D T 0 s = bellmanOp D T 0 s :=
        congrFun (reachProbWithin_zero_eq_bellmanOp_zero D T) s
      _ ≤ bellmanOp D T v s := (bellmanOp D T).monotone zero_le s
      _ ≤ v s := hv s
  | succ n ih =>
    calc
      reachProbWithin D T (n + 1) s = bellmanOp D T (reachProbWithin D T n) s :=
        congrFun (reachProbWithin_eq_bellmanOp_succ D T n) s
      _ ≤ bellmanOp D T v s := (bellmanOp D T).monotone ih s
      _ ≤ v s := hv s

/-- `reachProb D T` is the Knaster–Tarski least fixed point of `bellmanOp D T`. -/
theorem reachProb_eq_lfp (D : MC S) (T : Set S) :
    reachProb D T = OrderHom.lfp (bellmanOp D T) := by
  apply le_antisymm
  · exact reachProb_le_of_postfixed D T (OrderHom.isFixedPt_lfp (bellmanOp D T)).le
  · exact OrderHom.lfp_le (bellmanOp D T) (reachProb_bellman D T).le

theorem reachProb_le_of_superharmonic (D : MC S) (T : Set S) {v : S → ℝ≥0∞}
    (hT : ∀ s ∈ T, 1 ≤ v s)
    (hstep : ∀ s, s ∉ T → ∑' t, D.chain s t * v t ≤ v s) :
    ∀ s, reachProb D T s ≤ v s := by
  refine reachProb_le_of_postfixed D T fun s => ?_
  by_cases hs : s ∈ T
  · rw [bellmanOp_of_mem D _ hs]; exact hT s hs
  · rw [bellmanOp_of_notMem D _ hs]; exact hstep s hs

/-- States in a closed set disjoint from `T` have reachability probability `0`. -/
theorem reachProb_of_closed_disjoint (D : MC S) {T A : Set S}
    (hclosed : ∀ s ∈ A, ∀ t, D.chain s t ≠ 0 → t ∈ A)
    (hdisj : Disjoint A T) {s : S} (hs : s ∈ A) :
    reachProb D T s = 0 := by
  classical
  let v : S → ℝ≥0∞ := fun u => if u ∈ A then 0 else 1
  have hle : reachProb D T s ≤ v s := by
    refine reachProb_le_of_superharmonic D T ?_ ?_ s
    · intro u huT
      have huA : u ∉ A := Set.disjoint_right.mp hdisj huT
      simp [v, huA]
    · intro u _
      by_cases huA : u ∈ A
      · simp only [v, huA, ↓reduceIte]
        have hzero : ∀ t, D.chain u t * (if t ∈ A then (0 : ℝ≥0∞) else 1) = 0 := by
          intro t
          by_cases ht : D.chain u t = 0
          · simp [ht]
          · simp [hclosed u huA t ht]
        simp [hzero]
      · simp only [v, huA, ↓reduceIte]
        calc
          ∑' t, D.chain u t * (if t ∈ A then (0 : ℝ≥0∞) else 1)
              ≤ ∑' t, D.chain u t * 1 :=
            tsum_le_tsum fun t => mul_le_mul_right (by split_ifs <;> simp) _
          _ = 1 := by simp [(D.chain u).tsum_coe]
  simpa [v, hs] using hle

theorem reachProb_of_absorbing_notMem (D : MC S) {T : Set S} {s : S}
    (habs : D.IsAbsorbing s) (hs : s ∉ T) :
    reachProb D T s = 0 := by
  refine reachProb_of_closed_disjoint D (A := {s}) ?_ ?_ rfl
  · intro u hu t ht
    subst hu
    rw [habs.step_eq_pure, PMF.pure_apply] at ht
    by_contra hts
    exact ht (by simp [Set.mem_singleton_iff.not.mp hts])
  · exact Set.disjoint_singleton_left.mpr hs

theorem reachProbReal_of_absorbing_notMem (D : MC S) {T : Set S} {s : S}
    (habs : D.IsAbsorbing s) (hs : s ∉ T) :
    reachProbReal D T s = 0 := by
  rw [reachProbReal_eq_toReal, reachProb_of_absorbing_notMem D habs hs, ENNReal.toReal_zero]

@[gcongr]
theorem reachProb_mono_target (D : MC S) {T₁ T₂ : Set S} (h : T₁ ⊆ T₂) (s : S) :
    reachProb D T₁ s ≤ reachProb D T₂ s := by
  refine reachProb_le_of_superharmonic D T₁ ?_ ?_ s
  · intro u hu; rw [reachProb_of_mem_target D (h hu)]
  · intro u _
    by_cases hu₂ : u ∈ T₂
    · rw [reachProb_of_mem_target D hu₂]
      calc
        ∑' t, D.chain u t * reachProb D T₂ t ≤ ∑' t, D.chain u t * 1 :=
          tsum_le_tsum fun t => mul_le_mul_right (reachProb_le_one D T₂ t) _
        _ = 1 := by simp [(D.chain u).tsum_coe]
    · rw [reachProb_of_notMem_target D hu₂]

@[gcongr]
theorem reachProbReal_mono_target (D : MC S) {T₁ T₂ : Set S} (h : T₁ ⊆ T₂) (s : S) :
    reachProbReal D T₁ s ≤ reachProbReal D T₂ s :=
  (reachProbReal_le_iff D T₁ s D T₂ s).mpr (reachProb_mono_target D h s)

/-- Graph reachability in Markov chain `D`: reflexive-transitive closure of positive-probability
transitions. -/
def MC.Reaches (D : MC S) (s t : S) : Prop :=
  Relation.ReflTransGen (fun u v => D.chain u v ≠ 0) s t

/-- If two Markov chains have identical transitions on all states in a closed set `A`,
they have identical reachability probabilities from every state in `A`. -/
theorem reachProb_eq_of_eq_on_closed {D₁ D₂ : MC S} (T : Set S) {A : Set S}
    (hclosed : ∀ s ∈ A, ∀ t, D₁.chain s t ≠ 0 → t ∈ A)
    (heq : ∀ s ∈ A, D₁.chain s = D₂.chain s) :
    ∀ s ∈ A, reachProb D₁ T s = reachProb D₂ T s := by
  have hwithin : ∀ n s, s ∈ A → reachProbWithin D₁ T n s = reachProbWithin D₂ T n s := by
    intro n
    induction n with
    | zero =>
      intro s _
      by_cases hs : s ∈ T
      · rw [reachProbWithin_zero_of_mem D₁ hs, reachProbWithin_zero_of_mem D₂ hs]
      · rw [reachProbWithin_zero_of_notMem D₁ hs, reachProbWithin_zero_of_notMem D₂ hs]
    | succ n ih =>
      intro s hsA
      by_cases hs : s ∈ T
      · rw [reachProbWithin_succ_of_mem D₁ hs, reachProbWithin_succ_of_mem D₂ hs]
      · rw [reachProbWithin_succ_of_notMem D₁ hs, reachProbWithin_succ_of_notMem D₂ hs]
        refine tsum_congr fun t => ?_
        rw [← heq s hsA]
        by_cases ht : D₁.chain s t = 0
        · simp [ht]
        · rw [ih t (hclosed s hsA t ht)]
  intro s hsA
  rw [reachProb_eq_iSup_within, reachProb_eq_iSup_within]
  exact iSup_congr fun n => hwithin n s hsA

/-- Reachability probability from `s` depends only on transitions at states reachable from `s`. -/
theorem reachProb_eq_of_eq_on_reachable {D₁ D₂ : MC S} (T : Set S) {s : S}
    (heq : ∀ u, D₁.Reaches s u → D₁.chain u = D₂.chain u) :
    reachProb D₁ T s = reachProb D₂ T s :=
  reachProb_eq_of_eq_on_closed T (A := {u | D₁.Reaches s u})
    (fun _ hu _ hstep => Relation.ReflTransGen.tail hu hstep) heq s Relation.ReflTransGen.refl

end BellmanAndLfp

section FamilyProperties

/-- Definition 3 explicit sum formula (`main.tex:417`):
`ℬ_r(s, s') = ∑_{k ∈ K, r(k) = s'} ℬ(s)(k)`. -/
theorem MCFamily.induce_trans_eq_sum {S K : Type*} [Fintype K] [DecidableEq S]
    (F : MCFamily S K) (r : K → S) (s s' : S) :
    (F.induce r).chain s s' = ∑ k ∈ Finset.univ.filter (fun k => r k = s'), F.trans s k := by
  rw [MCFamily.induce_chain_apply, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : r k = s'
  · simp [h]
  · simp [h, Ne.symm h]

/-- Cardinality of the realization space (`main.tex:419`): `|ℛ^𝒟| = ∏_{k ∈ K} |V_k|`. -/
theorem MCFamily.card_realizations_eq_prod {S K : Type*} [Fintype K]
    (F : MCFamily S K) [∀ k, Fintype (F.domain k)] [Fintype F.Realization] :
    Fintype.card F.Realization = ∏ k : K, Fintype.card (F.domain k) := by
  classical
  rw [Fintype.card_congr F.realizationEquiv, Fintype.card_pi]

/-- On a finite family of Markov chains, whenever a specification `Φ` is feasible, both the
maximal and minimal synthesis problems admit exact optimal realizations (`main.tex:355-359`). -/
theorem MCFamily.exists_maximal_and_minimal_of_feasible {S K ι : Type*}
    [Finite S] [Finite K] (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S)
    (hfeas : F.Feasible Φ) :
    (∃ r_max, F.IsMaximalSolution Φ T r_max) ∧ (∃ r_min, F.IsMinimalSolution Φ T r_min) := by
  classical
  have _ := Fintype.ofFinite S
  have _ := Fintype.ofFinite K
  let feasSet : Finset (K → S) :=
    Finset.univ.filter fun r => r ∈ F.realizations ∧ (F.induce r).SatisfiesSpec Φ
  have hne : feasSet.Nonempty := by
    rw [MCFamily.feasible_iff] at hfeas
    obtain ⟨r, hr, hsat⟩ := hfeas
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hsat⟩⟩
  obtain ⟨r_max, hrmax_mem, hrmax⟩ :=
    Finset.exists_max_image feasSet (fun r => reachProbReal (F.induce r) T F.init) hne
  obtain ⟨r_min, hrmin_mem, hrmin⟩ :=
    Finset.exists_min_image feasSet (fun r => reachProbReal (F.induce r) T F.init) hne
  refine ⟨⟨r_max, ?_⟩, ⟨r_min, ?_⟩⟩
  · rw [MCFamily.isMaximalSolution_iff]
    refine ⟨(Finset.mem_filter.mp hrmax_mem).2.1, (Finset.mem_filter.mp hrmax_mem).2.2, ?_⟩
    intro r' hr' hsat'
    exact hrmax r' (Finset.mem_filter.mpr ⟨Finset.mem_univ r', hr', hsat'⟩)
  · rw [MCFamily.isMinimalSolution_iff]
    refine ⟨(Finset.mem_filter.mp hrmin_mem).2.1, (Finset.mem_filter.mp hrmin_mem).2.2, ?_⟩
    intro r' hr' hsat'
    exact hrmin r' (Finset.mem_filter.mpr ⟨Finset.mem_univ r', hr', hsat'⟩)

end FamilyProperties

end Papers.arxiv_2101_12683
