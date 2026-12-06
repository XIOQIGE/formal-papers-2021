module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, "Correct Probabilistic
   Model Checking with Floating-Point Arithmetic", arXiv:2110.08785,
   https://arxiv.org/abs/2110.08785. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08785.MDP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Bellman Equations and Memoryless Optimal Schedulers

Establishes the fixed-scheduler Bellman equation, the Bellman optimality operator `bellmanOp`,
least-fixpoint characterization `P_opt(◇ G) = lfp(bellmanOp)`, and global existence of memoryless
deterministic optimal schedulers for finite rational MDPs (`main.tex:331-351, 384-396`).

## Main definitions

* `MDP.schedStepProbENN`, `MDP.schedStepProb`: bounded-horizon reachability probabilities under
  a fixed scheduler.
* `MDP.transBellmanOp`: transition-only Bellman operator `opt_{μ ∈ T(s)} ∑ μ(s') v(s')`.
* `MDP.bellmanOp`: Bellman optimality operator fixing `1` on goal states `G`.
* `MDP.bellmanIter`, `MDP.bellmanLfp`: value-iteration iterates and least fixpoint.

## Main results

* `MDP.schedReachProb_bellman`: one-step Bellman equation for `ℙ_σ^{M, s}(◇ G)` derived directly
  from `TauCeti.Probability.markovChainLaw`.
* `MDP.exists_optimal_scheduler`: memoryless deterministic schedulers attain `P_max` and `P_min`
  simultaneously across all states (`main.tex:332`).
* `MDP.optReachProb_bellman`, `MDP.optReachProb_le_of_prefixed`: `P_opt(◇ G)` is the least
  nonnegative fixpoint of `bellmanOp` (`main.tex:391`).
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2110_08785

namespace MDP

variable {S : Type*} [Fintype S]

/-! ### Bounded-horizon reachability and fixed-scheduler Bellman equation -/

/-- Extended-real bounded-horizon reachability probability `ℙ_σ^{M, s}(◇^{≤ n} G)`. -/
noncomputable def schedStepProbENN (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) : ℝ≥0∞ :=
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  M.pathMeasure σ s (reachWithin (G : Set S) n)

/-- Real-valued bounded-horizon reachability probability `ℙ_σ^{M, s}(◇^{≤ n} G)`. -/
noncomputable def schedStepProb (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) : ℝ :=
  (M.schedStepProbENN σ G n s).toReal

theorem schedStepProbENN_le_one (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) : M.schedStepProbENN σ G n s ≤ 1 := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  exact MeasureTheory.prob_le_one

theorem schedStepProbENN_ne_top (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) : M.schedStepProbENN σ G n s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (M.schedStepProbENN_le_one σ G n s)

theorem schedStepProb_nonneg (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) : 0 ≤ M.schedStepProb σ G n s :=
  @ENNReal.toReal_nonneg (M.schedStepProbENN σ G n s)

theorem schedStepProb_le_one (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) : M.schedStepProb σ G n s ≤ 1 := by
  unfold schedStepProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using M.schedStepProbENN_le_one σ G n s)

theorem schedStepProbENN_mono (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    Monotone (fun n => M.schedStepProbENN σ G n s) := by
  intro m n hmn
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  exact MeasureTheory.measure_mono (monotone_reachWithin (G : Set S) hmn)

theorem schedStepProb_mono (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    Monotone (fun n => M.schedStepProb σ G n s) := by
  intro m n hmn
  exact ENNReal.toReal_mono (M.schedStepProbENN_ne_top σ G n s)
    (M.schedStepProbENN_mono σ G s hmn)

theorem schedReachProbENN_eq_iSup_step (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.schedReachProbENN σ G s = ⨆ n : ℕ, M.schedStepProbENN σ G n s := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  rw [M.schedReachProbENN_eq_pathMeasure σ G s]
  unfold schedStepProbENN
  rw [reachEvent_eq_iUnion_reachWithin]
  exact (monotone_reachWithin (G : Set S)).directed_le.measure_iUnion

theorem schedStepProb_le_schedReachProb (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) : M.schedStepProb σ G n s ≤ M.schedReachProb σ G s := by
  rw [M.schedReachProb_eq_toReal σ G s]
  unfold schedStepProb
  refine ENNReal.toReal_mono (M.schedReachProbENN_ne_top σ G s) ?_
  rw [M.schedReachProbENN_eq_iSup_step σ G s]
  exact le_iSup (fun k => M.schedStepProbENN σ G k s) n

theorem schedReachProb_eq_iSup_step (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.schedReachProb σ G s = ⨆ n : ℕ, M.schedStepProb σ G n s := by
  apply le_antisymm
  · apply Classical.byContradiction
    intro hlt
    push Not at hlt
    set L : ℝ := ⨆ n : ℕ, M.schedStepProb σ G n s
    have hbdd : BddAbove (Set.range fun n => M.schedStepProb σ G n s) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact M.schedStepProb_le_one σ G n s⟩
    have hL_nonneg : 0 ≤ L :=
      le_trans (M.schedStepProb_nonneg σ G 0 s) (le_ciSup hbdd 0)
    have hle_enn : M.schedReachProbENN σ G s ≤ ENNReal.ofReal L := by
      rw [M.schedReachProbENN_eq_iSup_step σ G s]
      refine iSup_le fun n => ?_
      rw [← ENNReal.ofReal_toReal (M.schedStepProbENN_ne_top σ G n s)]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd n)
    have hle_real : M.schedReachProb σ G s ≤ L := by
      rw [M.schedReachProb_eq_toReal σ G s]
      exact ENNReal.toReal_le_of_le_ofReal hL_nonneg hle_enn
    linarith
  · exact ciSup_le fun n => M.schedStepProb_le_schedReachProb σ G n s

theorem schedStepProbENN_zero [DecidableEq S] (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (s : S) : M.schedStepProbENN σ G 0 s = if s ∈ G then 1 else 0 := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  unfold schedStepProbENN
  have hae : ∀ᵐ π ∂M.pathMeasure σ s, π 0 = s := by
    rw [M.pathMeasure_eq_markovChainLaw σ s]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (M.schedKernel σ) s
  split_ifs with hs
  · have hmem : ∀ᵐ π ∂M.pathMeasure σ s, π ∈ reachWithin (G : Set S) 0 := by
      filter_upwards [hae] with π hπ
      rw [mem_reachWithin_iff]
      exact ⟨0, le_rfl, by simpa [hπ] using hs⟩
    have hcompl : M.pathMeasure σ s (reachWithin (G : Set S) 0)ᶜ = 0 := by
      rwa [ae_iff] at hmem
    have hmeas : MeasurableSet (reachWithin (G : Set S) 0) :=
      measurableSet_reachWithin (G : Set S) 0
    have hadd := MeasureTheory.measure_add_measure_compl (μ := M.pathMeasure σ s) hmeas
    rw [hcompl, add_zero, MeasureTheory.measure_univ] at hadd
    exact hadd
  · have hnot : ∀ᵐ π ∂M.pathMeasure σ s, π ∉ reachWithin (G : Set S) 0 := by
      filter_upwards [hae] with π hπ hmem
      rw [mem_reachWithin_iff] at hmem
      rcases hmem with ⟨i, hi, hiG⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      rw [hπ] at hiG
      exact hs hiG
    rw [ae_iff] at hnot
    have hset : {a | ¬a ∉ reachWithin (G : Set S) 0} = reachWithin (G : Set S) 0 := by
      ext a; simp
    rwa [hset] at hnot

/-- Core one-step Markov expansion for a measurable path event `E` on `M.pathMeasure σ s`. -/
private theorem pathMeasure_shift_preimage [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : MDP S) (σ : M.Scheduler) (s : S) {E : Set (ℕ → S)} (hE : MeasurableSet E) :
    M.pathMeasure σ s ((shift S)^[1] ⁻¹' E) =
      ∑ s', (σ s).toPMF s' * M.pathMeasure σ s' E := by
  have hmap := MeasureTheory.Measure.markovChainLaw_map_shift_iterate
    (MeasureTheory.Measure.dirac s) (M.schedKernel σ) 1
  have h1 : M.pathMeasure σ s ((shift S)^[1] ⁻¹' E) =
      ((M.pathMeasure σ s).map (shift S)^[1]) E :=
    (MeasureTheory.Measure.map_apply (measurable_shift_iterate 1) hE).symm
  rw [h1, M.pathMeasure_eq_markovChainLaw σ s, hmap, pow_one,
    MeasureTheory.Measure.markovChainLaw_eq_comp]
  have hdirac : M.schedKernel σ ∘ₘ MeasureTheory.Measure.dirac s = M.schedKernel σ s := by
    rw [MeasureTheory.Measure.comp_eq_sum_of_countable]
    ext A hA
    rw [MeasureTheory.Measure.sum_apply _ hA, tsum_fintype]
    classical
    simp only [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _
      (MeasurableSet.of_discrete), Set.indicator_singleton, Pi.single_apply]
    simp
  rw [hdirac, MeasureTheory.Measure.comp_eq_sum_of_countable,
    MeasureTheory.Measure.sum_apply _ hE, tsum_fintype]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [smul_apply, smul_eq_mul,
    ProbabilityTheory.Kernel.markovChainKernel_apply, M.schedKernel_apply_singleton σ s s',
    ← M.pathMeasure_eq_markovChainLaw σ s']

theorem schedStepProbENN_succ [DecidableEq S] (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) :
    M.schedStepProbENN σ G (n + 1) s =
      if s ∈ G then 1 else ∑ s', (σ s).toPMF s' * M.schedStepProbENN σ G n s' := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  unfold schedStepProbENN
  have hae : ∀ᵐ π ∂M.pathMeasure σ s, π 0 = s := by
    rw [M.pathMeasure_eq_markovChainLaw σ s]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (M.schedKernel σ) s
  split_ifs with hs
  · have hmem : ∀ᵐ π ∂M.pathMeasure σ s, π ∈ reachWithin (G : Set S) (n + 1) := by
      filter_upwards [hae] with π hπ
      rw [mem_reachWithin_iff]
      exact ⟨0, Nat.zero_le _, by simpa [hπ] using hs⟩
    have hcompl : M.pathMeasure σ s (reachWithin (G : Set S) (n + 1))ᶜ = 0 := by
      rwa [ae_iff] at hmem
    have hmeas : MeasurableSet (reachWithin (G : Set S) (n + 1)) :=
      measurableSet_reachWithin (G : Set S) (n + 1)
    have hadd := MeasureTheory.measure_add_measure_compl (μ := M.pathMeasure σ s) hmeas
    rw [hcompl, add_zero, MeasureTheory.measure_univ] at hadd
    exact hadd
  · have hmeas : MeasurableSet (reachWithin (G : Set S) n) :=
      measurableSet_reachWithin (G : Set S) n
    have hae_iff : ∀ᵐ π ∂M.pathMeasure σ s,
        π ∈ reachWithin (G : Set S) (n + 1) ↔
          π ∈ (shift S)^[1] ⁻¹' reachWithin (G : Set S) n := by
      filter_upwards [hae] with π hπ
      rw [Set.mem_preimage, mem_reachWithin_iff, mem_reachWithin_iff]
      constructor
      · rintro ⟨i, hi, hiG⟩
        cases i with
        | zero => rw [hπ] at hiG; exact (hs hiG).elim
        | succ k =>
          refine ⟨k, Nat.le_of_succ_le_succ hi, ?_⟩
          rwa [shift_iterate_apply]
      · rintro ⟨k, hk, hkG⟩
        rw [shift_iterate_apply] at hkG
        exact ⟨k + 1, Nat.succ_le_succ hk, hkG⟩
    have hcongr : M.pathMeasure σ s (reachWithin (G : Set S) (n + 1)) =
        M.pathMeasure σ s ((shift S)^[1] ⁻¹' reachWithin (G : Set S) n) :=
      MeasureTheory.measure_congr (Filter.eventuallyEqSet_iff.mpr hae_iff)
    rw [hcongr, M.pathMeasure_shift_preimage σ s hmeas]

theorem schedStepProb_zero [DecidableEq S] (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (s : S) : M.schedStepProb σ G 0 s = if s ∈ G then 1 else 0 := by
  unfold schedStepProb
  rw [M.schedStepProbENN_zero σ G s]
  split_ifs <;> simp

theorem schedStepProb_succ [DecidableEq S] (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (n : ℕ) (s : S) :
    M.schedStepProb σ G (n + 1) s =
      if s ∈ G then 1 else (σ s).expect (M.schedStepProb σ G n) := by
  unfold schedStepProb
  rw [M.schedStepProbENN_succ σ G n s]
  split_ifs with hs
  · simp
  · rw [ENNReal.toReal_sum (fun s' _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (M.schedStepProbENN_ne_top σ G n s')), RatDist.expect_eq_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [ENNReal.toReal_mul, RatDist.toPMF_apply_toReal]

theorem schedReachProb_eq_one_of_mem (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    {s : S} (hs : s ∈ G) : M.schedReachProb σ G s = 1 := by
  classical
  apply le_antisymm (M.schedReachProb_le_one σ G s)
  calc
    (1 : ℝ) = M.schedStepProb σ G 0 s := by
      rw [M.schedStepProb_zero σ G s]
      simp only [hs, ↓reduceIte]
    _ ≤ M.schedReachProb σ G s := M.schedStepProb_le_schedReachProb σ G 0 s

private theorem tendsto_finset_sum_real {α : Type*} (t : Finset α)
    (f : α → ℕ → ℝ) (g : α → ℝ)
    (h : ∀ a ∈ t, Filter.Tendsto (f a) Filter.atTop (nhds (g a))) :
    Filter.Tendsto (fun n => ∑ a ∈ t, f a n) Filter.atTop (nhds (∑ a ∈ t, g a)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- One-step Bellman equation for a fixed scheduler `σ`. -/
theorem schedReachProb_bellman [DecidableEq S] (M : MDP S) (σ : M.Scheduler) (G : Finset S)
    (s : S) :
    M.schedReachProb σ G s = if s ∈ G then 1 else (σ s).expect (M.schedReachProb σ G) := by
  have hlim : ∀ u : S, Filter.Tendsto (fun n => M.schedStepProb σ G n u) Filter.atTop
      (nhds (M.schedReachProb σ G u)) := fun u => by
    rw [M.schedReachProb_eq_iSup_step σ G u]
    exact tendsto_atTop_ciSup (M.schedStepProb_mono σ G u)
      ⟨1, by rintro _ ⟨n, rfl⟩; exact M.schedStepProb_le_one σ G n u⟩
  have hshift : Filter.Tendsto (fun n => M.schedStepProb σ G (n + 1) s) Filter.atTop
      (nhds (M.schedReachProb σ G s)) :=
    (hlim s).comp (Filter.tendsto_add_atTop_nat 1)
  split_ifs with hs
  · exact M.schedReachProb_eq_one_of_mem σ G hs
  · have hrhs : Filter.Tendsto (fun n => (σ s).expect (M.schedStepProb σ G n)) Filter.atTop
        (nhds ((σ s).expect (M.schedReachProb σ G))) := by
      simp only [RatDist.expect_eq_sum]
      exact tendsto_finset_sum_real Finset.univ
        (fun u n => ((σ s u : ℚ) : ℝ) * M.schedStepProb σ G n u)
        (fun u => ((σ s u : ℚ) : ℝ) * M.schedReachProb σ G u)
        fun u _ => tendsto_const_nhds.mul (hlim u)
    have heq : (fun n => M.schedStepProb σ G (n + 1) s) =
        fun n => (σ s).expect (M.schedStepProb σ G n) := by
      funext n
      rw [M.schedStepProb_succ σ G n s]
      simp only [hs, ↓reduceIte]
    rw [heq] at hshift
    exact tendsto_nhds_unique hshift hrhs

/-- Any nonnegative super-fixpoint of a scheduler's Bellman operator upper-bounds
`M.schedReachProb σ G`. -/
theorem schedReachProb_le_of_postfixed (M : MDP S) (σ : M.Scheduler)
    (G : Finset S) {v : S → ℝ} (hv₀ : ∀ s, 0 ≤ v s) (hvG : ∀ s ∈ G, 1 ≤ v s)
    (hv_step : ∀ s, s ∉ G → (σ s).expect v ≤ v s) (s : S) :
    M.schedReachProb σ G s ≤ v s := by
  classical
  have hstep : ∀ n u, M.schedStepProb σ G n u ≤ v u := by
    intro n
    induction n with
    | zero =>
      intro u
      rw [M.schedStepProb_zero σ G u]
      split_ifs with hu
      · exact hvG u hu
      · exact hv₀ u
    | succ n ih =>
      intro u
      rw [M.schedStepProb_succ σ G n u]
      split_ifs with hu
      · exact hvG u hu
      · exact le_trans ((σ u).expect_mono ih) (hv_step u hu)
  rw [M.schedReachProb_eq_iSup_step σ G s]
  exact ciSup_le fun n => hstep n s

/-! ### Bellman optimality operator and least-fixpoint characterization -/

/-- Transition-only Bellman update `opt_{μ ∈ T(s)} ∑_{s'} μ(s') * v(s')`
(`alg:II`, `main.tex:374-375`). -/
def transBellmanOp (M : MDP S) (opt : OptDir) (v : S → ℝ) (s : S) : ℝ :=
  match opt with
  | .max => (M.trans s).sup' (M.trans_nonempty s) (fun μ => μ.expect v)
  | .min => (M.trans s).inf' (M.trans_nonempty s) (fun μ => μ.expect v)

/-- Bellman optimality operator fixing `1` on goal states `G`. -/
def bellmanOp [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (v : S → ℝ) (s : S) : ℝ :=
  if s ∈ G then 1 else M.transBellmanOp opt v s

theorem bellmanOp_of_mem [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ℝ) {s : S} (hs : s ∈ G) : M.bellmanOp G opt v s = 1 := by
  change (if s ∈ G then 1 else M.transBellmanOp opt v s) = 1
  simp only [hs, ↓reduceIte]

theorem bellmanOp_of_notMem [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ℝ) {s : S} (hs : s ∉ G) : M.bellmanOp G opt v s = M.transBellmanOp opt v s := by
  change (if s ∈ G then 1 else M.transBellmanOp opt v s) = M.transBellmanOp opt v s
  simp only [hs, ↓reduceIte]

theorem transBellmanOp_max (M : MDP S) (v : S → ℝ) (s : S) :
    M.transBellmanOp .max v s = (M.trans s).sup' (M.trans_nonempty s) (fun μ => μ.expect v) :=
  by rfl

theorem transBellmanOp_min (M : MDP S) (v : S → ℝ) (s : S) :
    M.transBellmanOp .min v s = (M.trans s).inf' (M.trans_nonempty s) (fun μ => μ.expect v) :=
  by rfl

theorem expect_le_transBellmanOp_max (M : MDP S) (v : S → ℝ) {s : S} {μ : RatDist S}
    (hμ : μ ∈ M.trans s) : μ.expect v ≤ M.transBellmanOp .max v s :=
  Finset.le_sup' (s := M.trans s) (f := fun ν : RatDist S => ν.expect v) hμ

theorem transBellmanOp_min_le_expect (M : MDP S) (v : S → ℝ) {s : S} {μ : RatDist S}
    (hμ : μ ∈ M.trans s) : M.transBellmanOp .min v s ≤ μ.expect v :=
  Finset.inf'_le (s := M.trans s) (f := fun ν : RatDist S => ν.expect v) hμ

theorem exists_trans_eq_transBellmanOp (M : MDP S) (opt : OptDir) (v : S → ℝ) (s : S) :
    ∃ μ ∈ M.trans s, μ.expect v = M.transBellmanOp opt v s := by
  cases opt with
  | max =>
    obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image (M.trans s) (fun ν => ν.expect v)
      (M.trans_nonempty s)
    refine ⟨μ, hμ, le_antisymm (M.expect_le_transBellmanOp_max v hμ) ?_⟩
    exact Finset.sup'_le (M.trans_nonempty s) _ fun ν hν => hmax ν hν
  | min =>
    obtain ⟨μ, hμ, hmin⟩ := Finset.exists_min_image (M.trans s) (fun ν => ν.expect v)
      (M.trans_nonempty s)
    refine ⟨μ, hμ, le_antisymm ?_ (M.transBellmanOp_min_le_expect v hμ)⟩
    exact Finset.le_inf' (M.trans_nonempty s) _ fun ν hν => hmin ν hν

theorem transBellmanOp_mono (M : MDP S) (opt : OptDir) {v w : S → ℝ} (h : ∀ s, v s ≤ w s)
    (s : S) : M.transBellmanOp opt v s ≤ M.transBellmanOp opt w s := by
  cases opt with
  | max =>
    refine Finset.sup'_le (M.trans_nonempty s) _ fun μ hμ => ?_
    exact le_trans (μ.expect_mono h) (M.expect_le_transBellmanOp_max w hμ)
  | min =>
    refine Finset.le_inf' (M.trans_nonempty s) _ fun μ hμ => ?_
    exact le_trans (M.transBellmanOp_min_le_expect v hμ) (μ.expect_mono h)

theorem bellmanOp_mono [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    {v w : S → ℝ} (h : ∀ s, v s ≤ w s) (s : S) :
    M.bellmanOp G opt v s ≤ M.bellmanOp G opt w s := by
  unfold bellmanOp
  split_ifs
  · exact le_rfl
  · exact M.transBellmanOp_mono opt h s

theorem transBellmanOp_nonneg (M : MDP S) (opt : OptDir) {v : S → ℝ} (hv : ∀ s, 0 ≤ v s)
    (s : S) : 0 ≤ M.transBellmanOp opt v s := by
  obtain ⟨μ, _, hμ⟩ := M.exists_trans_eq_transBellmanOp opt v s
  rw [← hμ]
  exact μ.expect_nonneg hv

theorem transBellmanOp_le_one (M : MDP S) (opt : OptDir) {v : S → ℝ} (hv : ∀ s, v s ≤ 1)
    (s : S) : M.transBellmanOp opt v s ≤ 1 := by
  obtain ⟨μ, _, hμ⟩ := M.exists_trans_eq_transBellmanOp opt v s
  rw [← hμ]
  exact μ.expect_le_const hv

theorem bellmanOp_nonneg [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    {v : S → ℝ} (hv : ∀ s, 0 ≤ v s) (s : S) : 0 ≤ M.bellmanOp G opt v s := by
  unfold bellmanOp
  split_ifs
  · norm_num
  · exact M.transBellmanOp_nonneg opt hv s

theorem bellmanOp_le_one [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    {v : S → ℝ} (hv : ∀ s, v s ≤ 1) (s : S) : M.bellmanOp G opt v s ≤ 1 := by
  unfold bellmanOp
  split_ifs
  · norm_num
  · exact M.transBellmanOp_le_one opt hv s

/-- When `G` is absorbing (`main.tex:350`) and `v = 1` on `G`, `transBellmanOp` agrees with
`bellmanOp` at every state. -/
theorem transBellmanOp_eq_bellmanOp_of_absorbing [DecidableEq S] (M : MDP S) (G : Finset S)
    (opt : OptDir) (habs : M.AllAbsorbing G) {v : S → ℝ} (hvG : ∀ g ∈ G, v g = 1) (s : S) :
    M.transBellmanOp opt v s = M.bellmanOp G opt v s := by
  unfold bellmanOp
  split_ifs with hs
  · have htr : M.trans s = {RatDist.dirac s} := allAbsorbing_trans habs hs
    cases opt <;> simp [transBellmanOp, htr, hvG s hs]
  · rfl

private theorem tendsto_finset_sup' {α : Type*} (t : Finset α) (ht : t.Nonempty)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (h : ∀ a ∈ t, Filter.Tendsto (fun n => f n a) Filter.atTop (nhds (g a))) :
    Filter.Tendsto (fun n => t.sup' ht (f n)) Filter.atTop (nhds (t.sup' ht g)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (h a (Finset.mem_cons_self a s)).max
      (ih fun b hb => h b (Finset.mem_cons_of_mem hb))

private theorem tendsto_finset_inf' {α : Type*} (t : Finset α) (ht : t.Nonempty)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (h : ∀ a ∈ t, Filter.Tendsto (fun n => f n a) Filter.atTop (nhds (g a))) :
    Filter.Tendsto (fun n => t.inf' ht (f n)) Filter.atTop (nhds (t.inf' ht g)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (h a (Finset.mem_cons_self a s)).min
      (ih fun b hb => h b (Finset.mem_cons_of_mem hb))

/-- Continuity of `transBellmanOp` along pointwise convergent sequences `v_n → v`. -/
theorem tendsto_transBellmanOp (M : MDP S) (opt : OptDir) {v : ℕ → S → ℝ} {w : S → ℝ}
    (hlim : ∀ s, Filter.Tendsto (fun n => v n s) Filter.atTop (nhds (w s))) (s : S) :
    Filter.Tendsto (fun n => M.transBellmanOp opt (v n) s) Filter.atTop
      (nhds (M.transBellmanOp opt w s)) := by
  classical
  have hexp : ∀ μ ∈ M.trans s, Filter.Tendsto (fun n => μ.expect (v n)) Filter.atTop
      (nhds (μ.expect w)) := fun μ _ => by
    simp only [RatDist.expect_eq_sum]
    exact tendsto_finset_sum_real Finset.univ
      (fun u n => ((μ u : ℚ) : ℝ) * v n u)
      (fun u => ((μ u : ℚ) : ℝ) * w u)
      fun u _ => tendsto_const_nhds.mul (hlim u)
  cases opt with
  | max => exact tendsto_finset_sup' (M.trans s) (M.trans_nonempty s) _ _ hexp
  | min => exact tendsto_finset_inf' (M.trans s) (M.trans_nonempty s) _ _ hexp

/-- Value-iteration sequence `v_n = (bellmanOp M G opt)^[n] 0`. -/
def bellmanIter [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (n : ℕ) : S → ℝ :=
  (M.bellmanOp G opt)^[n] (fun _ => 0)

theorem bellmanIter_zero [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.bellmanIter G opt 0 s = 0 := by rfl

theorem bellmanIter_succ [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    (n : ℕ) (s : S) :
    M.bellmanIter G opt (n + 1) s = M.bellmanOp G opt (M.bellmanIter G opt n) s := by
  simpa [bellmanIter] using
    congrFun (Function.iterate_succ_apply' (M.bellmanOp G opt) n (fun _ => 0)) s

theorem bellmanIter_nonneg [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    (n : ℕ) (s : S) : 0 ≤ M.bellmanIter G opt n s := by
  induction n generalizing s with
  | zero => rw [bellmanIter_zero]
  | succ n ih =>
    rw [bellmanIter_succ]
    exact M.bellmanOp_nonneg G opt ih s

theorem bellmanIter_le_one [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    (n : ℕ) (s : S) : M.bellmanIter G opt n s ≤ 1 := by
  induction n generalizing s with
  | zero => rw [bellmanIter_zero]; norm_num
  | succ n ih =>
    rw [bellmanIter_succ]
    exact M.bellmanOp_le_one G opt ih s

theorem bellmanIter_mono [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) :
    ∀ {m n : ℕ}, m ≤ n → ∀ s, M.bellmanIter G opt m s ≤ M.bellmanIter G opt n s := by
  have hsucc : ∀ k s, M.bellmanIter G opt k s ≤ M.bellmanIter G opt (k + 1) s := by
    intro k
    induction k with
    | zero =>
      intro s
      rw [bellmanIter_zero]
      exact M.bellmanIter_nonneg G opt 1 s
    | succ k ih =>
      intro s
      rw [bellmanIter_succ, bellmanIter_succ]
      exact M.bellmanOp_mono G opt ih s
  intro m n hmn s
  exact monotone_nat_of_le_succ (fun k => hsucc k s) hmn

/-- Pointwise limit `lfp(bellmanOp M G opt) = ⨆ n, (bellmanOp M G opt)^[n] 0`. -/
noncomputable def bellmanLfp [DecidableEq S] (M : MDP S) (G : Finset S)
    (opt : OptDir) (s : S) : ℝ :=
  ⨆ n : ℕ, M.bellmanIter G opt n s

theorem bddAbove_bellmanIter [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    BddAbove (Set.range fun n => M.bellmanIter G opt n s) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact M.bellmanIter_le_one G opt n s⟩

theorem tendsto_bellmanIter [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    Filter.Tendsto (fun n => M.bellmanIter G opt n s) Filter.atTop
      (nhds (M.bellmanLfp G opt s)) :=
  tendsto_atTop_ciSup (fun _ _ h => M.bellmanIter_mono G opt h s) (M.bddAbove_bellmanIter G opt s)

theorem bellmanLfp_nonneg [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    0 ≤ M.bellmanLfp G opt s :=
  le_trans (M.bellmanIter_nonneg G opt 0 s) (le_ciSup (M.bddAbove_bellmanIter G opt s) 0)

theorem bellmanLfp_le_one [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.bellmanLfp G opt s ≤ 1 :=
  ciSup_le fun n => M.bellmanIter_le_one G opt n s

theorem bellmanOp_bellmanLfp [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.bellmanOp G opt (M.bellmanLfp G opt) s = M.bellmanLfp G opt s := by
  have h1 : Filter.Tendsto (fun n => M.bellmanIter G opt (n + 1) s) Filter.atTop
      (nhds (M.bellmanLfp G opt s)) :=
    (M.tendsto_bellmanIter G opt s).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n => M.bellmanOp G opt (M.bellmanIter G opt n) s) Filter.atTop
      (nhds (M.bellmanOp G opt (M.bellmanLfp G opt) s)) := by
    unfold bellmanOp
    split_ifs
    · exact tendsto_const_nhds
    · exact M.tendsto_transBellmanOp opt (M.tendsto_bellmanIter G opt) s
  have heq : (fun n => M.bellmanIter G opt (n + 1) s) =
      fun n => M.bellmanOp G opt (M.bellmanIter G opt n) s :=
    funext fun n => M.bellmanIter_succ G opt n s
  rw [heq] at h1
  exact tendsto_nhds_unique h2 h1

theorem bellmanLfp_le_of_prefixed [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    {w : S → ℝ} (hw₀ : ∀ s, 0 ≤ w s) (hw : ∀ s, M.bellmanOp G opt w s ≤ w s) (s : S) :
    M.bellmanLfp G opt s ≤ w s := by
  have hiter : ∀ n u, M.bellmanIter G opt n u ≤ w u := by
    intro n
    induction n with
    | zero => intro u; rw [bellmanIter_zero]; exact hw₀ u
    | succ n ih =>
      intro u
      rw [bellmanIter_succ]
      exact le_trans (M.bellmanOp_mono G opt ih u) (hw u)
  exact ciSup_le fun n => hiter n s

/-- `minReachProb = bellmanLfp .min` and is attained globally by a memoryless deterministic
scheduler. -/
theorem exists_min_optimal_scheduler [DecidableEq S] (M : MDP S) (G : Finset S) :
    ∃ σ : M.Scheduler, ∀ s, M.schedReachProb σ G s = M.bellmanLfp G .min s ∧
      M.minReachProb G s = M.bellmanLfp G .min s := by
  have hchoose : ∀ s, ∃ μ ∈ M.trans s, μ.expect (M.bellmanLfp G .min) =
      M.transBellmanOp .min (M.bellmanLfp G .min) s :=
    fun s => M.exists_trans_eq_transBellmanOp .min (M.bellmanLfp G .min) s
  let σ : M.Scheduler := ⟨fun s => (hchoose s).choose, fun s => (hchoose s).choose_spec.1⟩
  have hle_all : ∀ (τ : M.Scheduler) (s : S), M.bellmanLfp G .min s ≤ M.schedReachProb τ G s := by
    intro τ s
    refine M.bellmanLfp_le_of_prefixed G .min (M.schedReachProb_nonneg τ G) (fun u => ?_) s
    rw [M.schedReachProb_bellman τ G u]
    unfold bellmanOp
    split_ifs
    · exact le_rfl
    · exact M.transBellmanOp_min_le_expect (M.schedReachProb τ G) (τ.choose_mem u)
  have hσ_le : ∀ s, M.schedReachProb σ G s ≤ M.bellmanLfp G .min s := by
    intro s
    refine M.schedReachProb_le_of_postfixed σ G (M.bellmanLfp_nonneg G .min) ?_ ?_ s
    · intro u hu
      have hfix := M.bellmanOp_bellmanLfp G .min u
      rw [M.bellmanOp_of_mem G .min _ hu] at hfix
      linarith
    · intro u hu
      have hfix := M.bellmanOp_bellmanLfp G .min u
      rw [M.bellmanOp_of_notMem G .min _ hu] at hfix
      have hspec : (σ u).expect (M.bellmanLfp G .min) =
          M.transBellmanOp .min (M.bellmanLfp G .min) u := (hchoose u).choose_spec.2
      linarith
  refine ⟨σ, fun s => ?_⟩
  have heq_σ : M.schedReachProb σ G s = M.bellmanLfp G .min s :=
    le_antisymm (hσ_le s) (hle_all σ s)
  have heq_min : M.minReachProb G s = M.bellmanLfp G .min s :=
    le_antisymm (le_trans (M.minReachProb_le_schedReachProb σ G s) (hσ_le s))
      ((M.le_minReachProb_iff G s _).mpr fun τ => hle_all τ s)
  exact ⟨heq_σ, heq_min⟩

/-- `maxReachProb = bellmanLfp .max` and is attained globally by a memoryless deterministic
scheduler (`main.tex:332, 391`). -/
theorem exists_max_optimal_scheduler [DecidableEq S] (M : MDP S) (G : Finset S) :
    ∃ σ : M.Scheduler, ∀ s, M.schedReachProb σ G s = M.bellmanLfp G .max s ∧
      M.maxReachProb G s = M.bellmanLfp G .max s := by
  classical
  set v := M.bellmanLfp G .max
  have hv_fix : ∀ s, M.bellmanOp G .max v s = v s := M.bellmanOp_bellmanLfp G .max
  have hv_nonneg : ∀ s, 0 ≤ v s := M.bellmanLfp_nonneg G .max
  -- Step 1: Every scheduler is bounded above by `v`.
  have hle_v : ∀ (τ : M.Scheduler) (s : S), M.schedReachProb τ G s ≤ v s := by
    intro τ s
    refine M.schedReachProb_le_of_postfixed τ G hv_nonneg ?_ ?_ s
    · intro u hu
      have h := hv_fix u; rw [M.bellmanOp_of_mem G .max _ hu] at h; linarith
    · intro u hu
      have h := hv_fix u; rw [M.bellmanOp_of_notMem G .max _ hu] at h
      rw [← h]
      exact M.expect_le_transBellmanOp_max v (τ.choose_mem u)
  -- Step 2: Optimal actions and distance-ranked attractor `R k` to `G` within `{v > 0}`.
  let optAct : S → Finset (RatDist S) :=
    fun s => (M.trans s).filter (fun μ => μ.expect v = v s)
  let R : ℕ → Finset S := Nat.rec G fun _ prev =>
    prev ∪ Finset.univ.filter (fun s => 0 < v s ∧ ∃ μ ∈ optAct s, (μ.support ∩ prev).Nonempty)
  have hR_mono : Monotone R := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  -- Step 3: `R` stabilizes by step `Fintype.card S`.
  have hR_stab : R (Fintype.card S + 1) = R (Fintype.card S) := by
    apply Classical.byContradiction
    intro hne
    have hstrict : ∀ k ≤ Fintype.card S, R k ⊂ R (k + 1) := by
      intro k hk
      apply Classical.byContradiction
      intro hns
      have heq : R k = R (k + 1) := by
        rw [Finset.ssubset_iff_subset_ne] at hns
        push Not at hns
        exact hns (hR_mono (Nat.le_succ k))
      have hconst : ∀ m, R (k + m) = R k := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          change R (k + m + 1) = R k
          have hstep : R (k + m + 1) = R (k + 1) := by
            change R (k + m) ∪ Finset.univ.filter (fun s =>
              0 < v s ∧ ∃ μ ∈ optAct s, (μ.support ∩ R (k + m)).Nonempty) = _
            rw [ih]
          rw [hstep, ← heq]
      have h1 : R (Fintype.card S) = R k := by
        have hk' : k + (Fintype.card S - k) = Fintype.card S := by omega
        rw [← hk', hconst]
      have h2 : R (Fintype.card S + 1) = R k := by
        have hk' : k + (Fintype.card S + 1 - k) = Fintype.card S + 1 := by omega
        rw [← hk', hconst]
      exact hne (h2.trans h1.symm)
    have hcard : ∀ k ≤ Fintype.card S + 1, k ≤ (R k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt := Finset.card_lt_card (hstrict k (by omega))
        have hprev := ih (by omega)
        omega
    have hbig := hcard (Fintype.card S + 1) le_rfl
    have hmax := Finset.card_le_univ (R (Fintype.card S + 1))
    omega
  -- Step 4: Every state with `v s > 0` lies in `R (card S)` via scaling argument.
  set Rall := R (Fintype.card S)
  have hpos_mem_Rall : ∀ s, 0 < v s → s ∈ Rall := by
    classical
    apply Classical.byContradiction
    intro hnot
    push Not at hnot
    let _ : DecidablePred (fun s : S => 0 < v s ∧ s ∉ Rall) := Classical.decPred _
    let U : Finset S := Finset.univ.filter (fun s => 0 < v s ∧ s ∉ Rall)
    have hU_ne : U.Nonempty := by
      rcases hnot with ⟨s, hspos, hsnot⟩
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hspos, hsnot⟩⟩
    let _ : ∀ s : S, DecidablePred (fun μ : RatDist S => μ.expect v < v s) :=
      fun _ => Classical.decPred _
    let badPairs : Finset (S × RatDist S) :=
      U.biUnion fun s => ((M.trans s).filter (fun μ => μ.expect v < v s)).image (fun μ => (s, μ))
    let α : ℝ :=
      if hbp : badPairs.Nonempty then
        min (1 / 2) ((badPairs.inf' hbp (fun p => (v p.1 - p.2.expect v) / v p.1)) / 2)
      else 1 / 2
    have hα_pos : 0 < α := by
      dsimp only [α]
      split_ifs with hbp
      · apply lt_min (by norm_num)
        apply half_pos
        rw [Finset.lt_inf'_iff]
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨s, hsU, hp_img⟩
        rcases Finset.mem_image.mp hp_img with ⟨μ, hμf, rfl⟩
        exact div_pos (sub_pos.mpr (Finset.mem_filter.mp hμf).2) (Finset.mem_filter.mp hsU).2.1
      · norm_num
    have hα_lt_one : α < 1 := by
      dsimp only [α]
      split_ifs
      · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      · norm_num
    let w : S → ℝ := fun s => if s ∈ U then (1 - α) * v s else v s
    have hw_le_v : ∀ s, w s ≤ v s := fun s => by
      dsimp only [w]
      split_ifs with hs
      · have hspos : 0 < v s := (Finset.mem_filter.mp hs).2.1
        nlinarith
      · exact le_rfl
    have hw_nonneg : ∀ s, 0 ≤ w s := fun s => by
      dsimp only [w]
      split_ifs
      · exact mul_nonneg (by linarith) (hv_nonneg s)
      · exact hv_nonneg s
    have hw_prefixed : ∀ s, M.bellmanOp G .max w s ≤ w s := by
      intro s
      by_cases hsU : s ∈ U
      · have hspos : 0 < v s := (Finset.mem_filter.mp hsU).2.1
        have hsnotR : s ∉ Rall := (Finset.mem_filter.mp hsU).2.2
        have hsnotG : s ∉ G := fun hG => hsnotR (hR_mono (Nat.zero_le _) hG)
        have hvs_eq : M.transBellmanOp .max v s = v s := by
          have h := hv_fix s; rwa [M.bellmanOp_of_notMem G .max _ hsnotG] at h
        rw [M.bellmanOp_of_notMem G .max _ hsnotG]
        dsimp only [w]
        simp only [hsU, ↓reduceIte]
        refine Finset.sup'_le (M.trans_nonempty s) _ fun μ hμ => ?_
        have hμ_le : μ.expect v ≤ v s := by
          rw [← hvs_eq]; exact M.expect_le_transBellmanOp_max v hμ
        by_cases hμ_opt : μ.expect v = v s
        · have hμ_act : μ ∈ optAct s := Finset.mem_filter.mpr ⟨hμ, hμ_opt⟩
          have hdisj : Disjoint μ.support Rall := by
            rw [Finset.disjoint_iff_inter_eq_empty]
            apply Classical.byContradiction
            intro hne_int
            have hmem_succ : s ∈ R (Fintype.card S + 1) := by
              refine Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hspos, ?_⟩)
              exact ⟨μ, hμ_act, Finset.nonempty_iff_ne_empty.mpr hne_int⟩
            rw [hR_stab] at hmem_succ
            exact hsnotR hmem_succ
          have hexp_eq : μ.expect w = (1 - α) * μ.expect v := by
            rw [μ.expect_eq_sum_support, μ.expect_eq_sum_support, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hunotR : u ∉ Rall := Finset.disjoint_left.mp hdisj hu
            dsimp only [w]
            by_cases hupos : 0 < v u
            · have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hupos, hunotR⟩
              simp only [huU, ↓reduceIte]
              ring
            · have hu0 : v u = 0 := le_antisymm (not_lt.mp hupos) (hv_nonneg u)
              have hunotU : u ∉ U := fun h => hupos (Finset.mem_filter.mp h).2.1
              simp only [hunotU, ↓reduceIte, hu0]
              ring
          rw [hexp_eq, hμ_opt]
        · have hμ_lt : μ.expect v < v s := lt_of_le_of_ne hμ_le hμ_opt
          have hpair : (s, μ) ∈ badPairs :=
            Finset.mem_biUnion.mpr ⟨s, hsU, Finset.mem_image.mpr
              ⟨μ, Finset.mem_filter.mpr ⟨hμ, hμ_lt⟩, rfl⟩⟩
          have hbp : badPairs.Nonempty := ⟨(s, μ), hpair⟩
          have hα_le : α ≤ (v s - μ.expect v) / v s := by
            have h1 : α ≤ (badPairs.inf' hbp (fun p => (v p.1 - p.2.expect v) / v p.1)) / 2 := by
              dsimp only [α]
              simp only [hbp, ↓reduceDIte]
              exact min_le_right _ _
            have h2 : badPairs.inf' hbp (fun p => (v p.1 - p.2.expect v) / v p.1) ≤
                (v s - μ.expect v) / v s := Finset.inf'_le _ hpair
            have hpos_div : 0 < (v s - μ.expect v) / v s := div_pos (sub_pos.mpr hμ_lt) hspos
            linarith
          have hbound : μ.expect v ≤ (1 - α) * v s := by
            have hmul := (le_div_iff₀ hspos).mp hα_le
            linarith
          exact le_trans (μ.expect_mono hw_le_v) hbound
      · dsimp only [w]
        simp only [hsU, ↓reduceIte]
        exact le_trans (M.bellmanOp_mono G .max hw_le_v s) (hv_fix s).le
    obtain ⟨s₀, hs₀U⟩ := hU_ne
    have hle := M.bellmanLfp_le_of_prefixed G .max hw_nonneg hw_prefixed s₀
    have hs₀pos : 0 < v s₀ := (Finset.mem_filter.mp hs₀U).2.1
    dsimp only [w] at hle
    simp only [hs₀U, ↓reduceIte] at hle
    nlinarith
  -- Step 5: Construct the memoryless scheduler `σ` following minimal-rank optimal transitions.
  have hbuild : ∀ s : S, ∃ μ ∈ M.trans s,
      (s ∉ G → μ.expect v = v s) ∧
      (∀ k, s ∈ R (k + 1) → s ∉ R k → (μ.support ∩ R k).Nonempty) := by
    intro s
    by_cases hsG : s ∈ G
    · obtain ⟨μ, hμ⟩ := M.trans_nonempty s
      refine ⟨μ, hμ, fun h => (h hsG).elim, fun k _ hnot => ?_⟩
      exact (hnot (hR_mono (Nat.zero_le k) hsG)).elim
    · rcases Classical.em (s ∈ Rall) with hsR | hsR
      · have hexk : ∃ k, s ∈ R (k + 1) ∧ s ∉ R k := by
          have hex : ∃ n, s ∈ R n := ⟨Fintype.card S, hsR⟩
          let n := @Nat.find _ (Classical.decPred _) hex
          have hn : s ∈ R n := @Nat.find_spec _ (Classical.decPred _) hex
          cases hn0 : n with
          | zero => rw [hn0] at hn; exact (hsG hn).elim
          | succ k =>
            exact ⟨k, hn0 ▸ hn, @Nat.find_min _ (Classical.decPred _) hex k (by omega)⟩
        let k₀ := @Nat.find _ (Classical.decPred _) hexk
        have hk₀ : s ∈ R (k₀ + 1) ∧ s ∉ R k₀ := @Nat.find_spec _ (Classical.decPred _) hexk
        have hstep := hk₀.1
        change s ∈ R k₀ ∪ Finset.univ.filter
          (fun u => 0 < v u ∧ ∃ μ ∈ optAct u, (μ.support ∩ R k₀).Nonempty) at hstep
        rcases Finset.mem_union.mp hstep with h1 | h2
        · exact (hk₀.2 h1).elim
        · rcases (Finset.mem_filter.mp h2).2.2 with ⟨μ, hμ_opt, hμ_int⟩
          refine ⟨μ, (Finset.mem_filter.mp hμ_opt).1,
            fun _ => (Finset.mem_filter.mp hμ_opt).2, fun k hk1 hknot => ?_⟩
          have hkk₀ : k = k₀ := by
            apply Classical.byContradiction
            intro hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hk₀.2 (hR_mono (Nat.succ_le_of_lt hlt) hk1)
            · exact hknot (hR_mono (Nat.succ_le_of_lt hgt) hk₀.1)
          rwa [hkk₀]
      · have hv0 : v s = 0 := by
          apply Classical.byContradiction
          intro hne
          have hpos : 0 < v s := lt_of_le_of_ne (hv_nonneg s) (Ne.symm hne)
          exact hsR (hpos_mem_Rall s hpos)
        obtain ⟨μ, hμ⟩ := M.trans_nonempty s
        have hμ0 : μ.expect v = 0 := by
          apply le_antisymm _ (μ.expect_nonneg hv_nonneg)
          have h := hv_fix s; rw [M.bellmanOp_of_notMem G .max _ hsG, hv0] at h
          rw [← h]; exact M.expect_le_transBellmanOp_max v hμ
        refine ⟨μ, hμ, fun _ => by rw [hμ0, hv0], fun k hk1 _ => ?_⟩
        have hmem_pos : ∀ m, s ∈ R m → s ∈ G ∨ 0 < v s := by
          intro m
          induction m with
          | zero => intro hm; exact Or.inl hm
          | succ m ihm =>
            intro hm
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact ihm h1
            · exact Or.inr (Finset.mem_filter.mp h2).2.1
        rcases hmem_pos (k + 1) hk1 with hG | hpos
        · exact (hsG hG).elim
        · linarith
  let σ : M.Scheduler := ⟨fun s => (hbuild s).choose, fun s => (hbuild s).choose_spec.1⟩
  have hσ_fix : ∀ s, s ∉ G → (σ s).expect v = v s :=
    fun s hs => (hbuild s).choose_spec.2.1 hs
  have hσ_rank : ∀ s k, s ∈ R (k + 1) → s ∉ R k → ((σ s).support ∩ R k).Nonempty :=
    fun s => (hbuild s).choose_spec.2.2
  -- Step 6: Maximum principle proves `v = schedReachProb σ G`.
  have hσ_eq : ∀ s, M.schedReachProb σ G s = v s := by
    intro s
    apply le_antisymm (hle_v σ s)
    apply Classical.byContradiction
    intro hlt
    push Not at hlt
    let d : S → ℝ := fun u => v u - M.schedReachProb σ G u
    obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image (Finset.univ : Finset S) d
      ⟨s, Finset.mem_univ s⟩
    set D := d smax
    have hD_pos : 0 < D := lt_of_lt_of_le (sub_pos.mpr hlt) (hsmax s (Finset.mem_univ s))
    have hmax_in_Rall : ∀ u, d u = D → u ∈ Rall := by
      intro u hu
      have hvu : 0 < v u := by
        have hp := M.schedReachProb_nonneg σ G u
        dsimp only [d] at hu
        linarith
      exact hpos_mem_Rall u hvu
    have hex_min_rank : ∃ k, ∃ u ∈ R k, d u = D :=
      ⟨Fintype.card S, smax, hmax_in_Rall smax rfl, rfl⟩
    set kmin := @Nat.find _ (Classical.decPred _) hex_min_rank
    obtain ⟨u₀, hu₀R, hu₀D⟩ := @Nat.find_spec _ (Classical.decPred _) hex_min_rank
    cases hkmin : kmin with
    | zero =>
      change u₀ ∈ R kmin at hu₀R
      rw [hkmin] at hu₀R
      have hG : u₀ ∈ G := hu₀R
      have hv1 : v u₀ = 1 := by
        have h := hv_fix u₀; rw [M.bellmanOp_of_mem G .max _ hG] at h; exact h.symm
      have hp1 : M.schedReachProb σ G u₀ = 1 := M.schedReachProb_eq_one_of_mem σ G hG
      dsimp only [d] at hu₀D
      linarith
    | succ k =>
      have hu₀_not_k : u₀ ∉ R k := fun hk =>
        @Nat.find_min _ (Classical.decPred _) hex_min_rank k (show k < kmin by omega)
          ⟨u₀, hk, hu₀D⟩
      have hu₀_notG : u₀ ∉ G := fun hG => hu₀_not_k (hR_mono (Nat.zero_le k) hG)
      have hu₀R' : u₀ ∈ R (k + 1) := by
        change u₀ ∈ R kmin at hu₀R
        rwa [hkmin] at hu₀R
      obtain ⟨u₁, hu₁_int⟩ := hσ_rank u₀ k hu₀R' hu₀_not_k
      have hu₁_supp : u₁ ∈ (σ u₀).support := (Finset.mem_inter.mp hu₁_int).1
      have hu₁_Rk : u₁ ∈ R k := (Finset.mem_inter.mp hu₁_int).2
      have hdu₁_lt : d u₁ < D := lt_of_le_of_ne (hsmax u₁ (Finset.mem_univ u₁))
        (fun heq => @Nat.find_min _ (Classical.decPred _) hex_min_rank k
          (show k < kmin by omega) ⟨u₁, hu₁_Rk, heq⟩)
      have hexp_d : (σ u₀).expect d = D := by
        have hp_bell := M.schedReachProb_bellman σ G u₀
        simp only [hu₀_notG, ↓reduceIte] at hp_bell
        have hv_bell := hσ_fix u₀ hu₀_notG
        rw [RatDist.expect_sub, hv_bell, ← hp_bell]
        exact hu₀D
      have hexp_lt : (σ u₀).expect d < D :=
        (σ u₀).expect_lt_const_of_lt (fun x _ => hsmax x (Finset.mem_univ x)) hu₁_supp hdu₁_lt
      linarith
  refine ⟨σ, fun s => ?_⟩
  have hmax : M.maxReachProb G s = v s :=
    le_antisymm ((M.maxReachProb_le_iff G s _).mpr fun τ => hle_v τ s)
      (by rw [← hσ_eq s]; exact M.schedReachProb_le_maxReachProb σ G s)
  exact ⟨hσ_eq s, hmax⟩

/-- Memoryless deterministic schedulers attain `P_opt` simultaneously across all states
(`main.tex:332`). -/
theorem exists_optimal_scheduler (M : MDP S) (G : Finset S) (opt : OptDir) :
    ∃ σ : M.Scheduler, ∀ s, M.schedReachProb σ G s = M.optReachProb G opt s := by
  classical
  cases opt with
  | max =>
    obtain ⟨σ, hσ⟩ := M.exists_max_optimal_scheduler G
    exact ⟨σ, fun s => by rw [(hσ s).1, optReachProb_max, (hσ s).2]⟩
  | min =>
    obtain ⟨σ, hσ⟩ := M.exists_min_optimal_scheduler G
    exact ⟨σ, fun s => by rw [(hσ s).1, optReachProb_min, (hσ s).2]⟩

theorem optReachProb_eq_bellmanLfp [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    (s : S) : M.optReachProb G opt s = M.bellmanLfp G opt s := by
  cases opt with
  | max =>
    obtain ⟨_, h⟩ := M.exists_max_optimal_scheduler G
    rw [optReachProb_max]
    exact (h s).2
  | min =>
    obtain ⟨_, h⟩ := M.exists_min_optimal_scheduler G
    rw [optReachProb_min]
    exact (h s).2

/-- `P_opt(◇ G)` satisfies the Bellman optimality equations (`main.tex:390-391`). -/
theorem optReachProb_bellman [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.bellmanOp G opt (M.optReachProb G opt) s = M.optReachProb G opt s := by
  have heq : M.optReachProb G opt = M.bellmanLfp G opt :=
    funext (M.optReachProb_eq_bellmanLfp G opt)
  rw [heq]
  exact M.bellmanOp_bellmanLfp G opt s

theorem optReachProb_eq_one_of_mem (M : MDP S) (G : Finset S) (opt : OptDir)
    {s : S} (hs : s ∈ G) : M.optReachProb G opt s = 1 := by
  classical
  have h := M.optReachProb_bellman G opt s
  rw [M.bellmanOp_of_mem G opt _ hs] at h
  exact h.symm

/-- `P_opt(◇ G)` is the least nonnegative pre-fixpoint of `bellmanOp` (`main.tex:391`). -/
theorem optReachProb_le_of_prefixed [DecidableEq S] (M : MDP S) (G : Finset S) (opt : OptDir)
    {w : S → ℝ} (hw₀ : ∀ s, 0 ≤ w s) (hw : ∀ s, M.bellmanOp G opt w s ≤ w s) (s : S) :
    M.optReachProb G opt s ≤ w s := by
  rw [M.optReachProb_eq_bellmanLfp G opt s]
  exact M.bellmanLfp_le_of_prefixed G opt hw₀ hw s

end MDP

end Papers.arxiv_2110_08785
