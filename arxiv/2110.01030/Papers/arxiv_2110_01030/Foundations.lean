module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Badin de Montjoye, "A Recursive
   Algorithm for Solving Simple Stochastic Games", arXiv:2110.01030,
   https://arxiv.org/abs/2110.01030. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01030.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Foundations of Simple Stochastic Games: Bellman Theory, Best Responses, and Switches

Foundational results for Xavier Badin de Montjoye, *A Recursive Algorithm for Solving Simple
Stochastic Games* (`arXiv:2110.01030`), Sections 2 and 3.1, proved unconditionally under standard
Lean axioms for arbitrary (not necessarily stopping) finite SSGs.

## Main definitions

* `Papers.arxiv_2110_01030.SSG.strategyOp`, `Papers.arxiv_2110_01030.SSG.minOp`:
  fixed-strategy and MIN-Bellman operators on `V → ℝ`.
* `Papers.arxiv_2110_01030.SSG.maxValue`: value vector `v_σ` of a MAX strategy `σ`
  (Definition, `main.tex:218-220`).
* `Papers.arxiv_2110_01030.SSG.switchSet`, `Papers.arxiv_2110_01030.SSG.improvementSet`,
  `Papers.arxiv_2110_01030.SSG.bestImprovementOption`,
  `Papers.arxiv_2110_01030.SSG.IsSwitch`, `Papers.arxiv_2110_01030.SSG.totalSwitch`:
  switch sets, improvement sets, switches, and total switch (Definitions, `main.tex:243-261`).

## Main results

* `Papers.arxiv_2110_01030.SSG.exists_bestResponseMin`: existence of a positional MIN best
  response to any MAX strategy (Proposition, `main.tex:212-214`).
* `Papers.arxiv_2110_01030.SSG.maxValue_lt_of_isSwitch`: strict monotonicity under switches for
  arbitrary (possibly non-stopping) SSGs (Proposition `prop:switch`, `main.tex:263-267`).
* `Papers.arxiv_2110_01030.SSG.isOptimalPair_iff_localOptimality`: local optimality
  characterization (Proposition `prop:local_optimality`, `main.tex:226-232`).
* `Papers.arxiv_2110_01030.SSG.isOptimalMax_iff_switchSet_eq_empty`: a MAX strategy is optimal
  iff its switch set is empty (Corollary `coro:empty_set_optimal`, `main.tex:271-273`).
-/

public section

namespace Papers.arxiv_2110_01030

open Finset Filter Topology
open scoped ENNReal

namespace SSG

private theorem tendsto_sum_real {α : Type*} (s : Finset α) {u : ℕ → α → ℝ} {L : α → ℝ}
    (hL : ∀ y ∈ s, Tendsto (fun t => u t y) atTop (𝓝 (L y))) :
    Tendsto (fun t => ∑ y ∈ s, u t y) atTop (𝓝 (∑ y ∈ s, L y)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((hL a (Finset.mem_insert_self a s)).add
      (ih fun y hy => hL y (Finset.mem_insert_of_mem hy))).congr fun t => ?_
    exact (Finset.sum_insert ha).symm

private theorem tendsto_finset_inf'_real {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {u : ℕ → α → ℝ} {L : α → ℝ}
    (hL : ∀ y ∈ s, Tendsto (fun t => u t y) atTop (𝓝 (L y))) :
    Tendsto (fun t => s.inf' hs (u t)) atTop (𝓝 (s.inf' hs L)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine (hL a (Finset.mem_singleton_self a)).congr fun t => ?_
    exact (Finset.inf'_singleton (f := u t)).symm
  | cons a s ha hs ih =>
    rw [Finset.inf'_cons hs]
    refine ((hL a (Finset.mem_cons_self a s)).min
      (ih fun y hy => hL y (Finset.mem_cons_of_mem hy))).congr fun t => ?_
    exact (Finset.inf'_cons (f := u t) hs).symm

/-! ### Absorbing-state hitting probabilities and value iteration -/

section ValueIteration

variable {V : Type*} [Fintype V] (G : SSG V)

/-- One-step Bellman operator `T_{σ,τ}` associated with a strategy pair `(σ, τ)`. -/
def strategyOp (σ : MaxStrategy G) (τ : MinStrategy G) (u : V → ℝ) (x : V) : ℝ :=
  match h : G.kind x with
  | .max => u (σ.choose x h)
  | .min => u (τ.choose x h)
  | .random => ∑ y : V, (G.prob x y : ℝ) * u y
  | .sink => (G.sinkVal x : ℝ)

theorem strategyOp_max (σ : MaxStrategy G) (τ : MinStrategy G) (u : V → ℝ) {x : V}
    (hx : G.kind x = .max) : G.strategyOp σ τ u x = u (σ.choose x hx) := by
  unfold strategyOp
  split
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem strategyOp_min (σ : MaxStrategy G) (τ : MinStrategy G) (u : V → ℝ) {x : V}
    (hx : G.kind x = .min) : G.strategyOp σ τ u x = u (τ.choose x hx) := by
  unfold strategyOp
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem strategyOp_random (σ : MaxStrategy G) (τ : MinStrategy G) (u : V → ℝ) {x : V}
    (hx : G.kind x = .random) :
    G.strategyOp σ τ u x = ∑ y : V, (G.prob x y : ℝ) * u y := by
  unfold strategyOp
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem strategyOp_sink (σ : MaxStrategy G) (τ : MinStrategy G) (u : V → ℝ) {x : V}
    (hx : G.kind x = .sink) : G.strategyOp σ τ u x = (G.sinkVal x : ℝ) := by
  unfold strategyOp
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl

/-- At every non-sink vertex, `strategyOp` is the expectation over `inducedChain`. -/
theorem strategyOp_eq_sum_inducedChain (σ : MaxStrategy G) (τ : MinStrategy G) (u : V → ℝ)
    {x : V} (hx : G.kind x ≠ .sink) :
    G.strategyOp σ τ u x = ∑ y : V, (G.inducedChain σ τ x y).toReal * u y := by
  classical
  cases hkind : G.kind x with
  | max =>
    rw [G.strategyOp_max σ τ u hkind, G.inducedChain_max σ τ hkind]
    have hsum : ∑ y : V, (PMF.pure (σ.choose x hkind) y).toReal * u y =
        ∑ y : V, if y = σ.choose x hkind then u y else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [PMF.pure_apply]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq']
    simp
  | min =>
    rw [G.strategyOp_min σ τ u hkind, G.inducedChain_min σ τ hkind]
    have hsum : ∑ y : V, (PMF.pure (τ.choose x hkind) y).toReal * u y =
        ∑ y : V, if y = τ.choose x hkind then u y else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [PMF.pure_apply]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq']
    simp
  | random =>
    rw [G.strategyOp_random σ τ u hkind, G.inducedChain_random σ τ hkind]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [G.randomPMF_apply hkind y, G.probENNReal_toReal]
  | sink => exact absurd hkind hx

/-- `strategyOp` is monotone in `u`. -/
theorem strategyOp_mono (σ : MaxStrategy G) (τ : MinStrategy G) :
    Monotone (G.strategyOp σ τ) := by
  intro u w huw x
  cases hkind : G.kind x with
  | max =>
    rw [G.strategyOp_max σ τ u hkind, G.strategyOp_max σ τ w hkind]
    exact huw _
  | min =>
    rw [G.strategyOp_min σ τ u hkind, G.strategyOp_min σ τ w hkind]
    exact huw _
  | random =>
    rw [G.strategyOp_random σ τ u hkind, G.strategyOp_random σ τ w hkind]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (huw y) (Rat.cast_nonneg.mpr (G.prob_nonneg x y))
  | sink =>
    rw [G.strategyOp_sink σ τ u hkind, G.strategyOp_sink σ τ w hkind]

theorem strategyOp_nonneg (σ : MaxStrategy G) (τ : MinStrategy G) {u : V → ℝ}
    (hu : ∀ x, 0 ≤ u x) (x : V) : 0 ≤ G.strategyOp σ τ u x := by
  cases hkind : G.kind x with
  | max => rw [G.strategyOp_max σ τ u hkind]; exact hu _
  | min => rw [G.strategyOp_min σ τ u hkind]; exact hu _
  | random =>
    rw [G.strategyOp_random σ τ u hkind]
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (Rat.cast_nonneg.mpr (G.prob_nonneg x y)) (hu y)
  | sink =>
    rw [G.strategyOp_sink σ τ u hkind]
    exact Rat.cast_nonneg.mpr (G.sinkVal_nonneg x hkind)

theorem strategyOp_le_one (σ : MaxStrategy G) (τ : MinStrategy G) {u : V → ℝ}
    (hu : ∀ x, u x ≤ 1) (x : V) : G.strategyOp σ τ u x ≤ 1 := by
  cases hkind : G.kind x with
  | max => rw [G.strategyOp_max σ τ u hkind]; exact hu _
  | min => rw [G.strategyOp_min σ τ u hkind]; exact hu _
  | random =>
    rw [G.strategyOp_random σ τ u hkind]
    calc ∑ y : V, (G.prob x y : ℝ) * u y
        ≤ ∑ y : V, (G.prob x y : ℝ) * 1 := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hu y) (Rat.cast_nonneg.mpr (G.prob_nonneg x y))
      _ = ∑ y ∈ G.outNbrs x, (G.prob x y : ℝ) := by
          simp only [mul_one]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
          simp [G.prob_eq_zero_of_not_mem x hkind y hy]
      _ = 1 := by exact_mod_cast G.sum_prob_random x hkind
  | sink =>
    rw [G.strategyOp_sink σ τ u hkind]
    exact_mod_cast G.sinkVal_le_one x hkind

/-- Continuity of `strategyOp` along pointwise convergent sequences. -/
theorem tendsto_strategyOp (σ : MaxStrategy G) (τ : MinStrategy G) {u : ℕ → V → ℝ} {L : V → ℝ}
    (hL : ∀ y, Tendsto (fun t => u t y) atTop (𝓝 (L y))) (x : V) :
    Tendsto (fun t => G.strategyOp σ τ (u t) x) atTop (𝓝 (G.strategyOp σ τ L x)) := by
  cases hkind : G.kind x with
  | max =>
    simp only [G.strategyOp_max σ τ _ hkind]
    exact hL _
  | min =>
    simp only [G.strategyOp_min σ τ _ hkind]
    exact hL _
  | random =>
    simp only [G.strategyOp_random σ τ _ hkind]
    exact tendsto_sum_real Finset.univ fun y _ => (hL y).const_mul _
  | sink =>
    simp only [G.strategyOp_sink σ τ _ hkind]
    exact tendsto_const_nhds

/-- `(t + 1)`-step value iteration from `0` equals the `t`-step expected sink payoff. -/
theorem strategyOp_iterate_zero_eq_sum_pow (σ : MaxStrategy G) (τ : MinStrategy G) :
    ∀ (t : ℕ) (x : V),
      (G.strategyOp σ τ)^[t + 1] 0 x =
        ∑ s ∈ G.sinkVertices, (((G.inducedChain σ τ ^ t) x) s).toReal * (G.sinkVal s : ℝ)
  | 0, x => by
    classical
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply, pow_zero,
      Cslib.Probability.MarkovChain.one_apply]
    cases hkind : G.kind x with
    | sink =>
      rw [G.strategyOp_sink σ τ 0 hkind]
      have hxmem : x ∈ G.sinkVertices := G.mem_sinkVertices.mpr hkind
      rw [← Finset.add_sum_erase _ _ hxmem]
      have herase : ∑ s ∈ G.sinkVertices.erase x,
          (PMF.pure x s).toReal * (G.sinkVal s : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : s ≠ x := (Finset.mem_erase.mp hs).1
        simp [PMF.pure_apply, hne]
      rw [herase, add_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    | max =>
      rw [G.strategyOp_max σ τ 0 hkind]
      symm
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne : s ≠ x := fun h => by
        subst h; exact absurd (hkind.symm.trans (G.mem_sinkVertices.mp hs)) (by decide)
      simp [PMF.pure_apply, hne]
    | min =>
      rw [G.strategyOp_min σ τ 0 hkind]
      symm
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne : s ≠ x := fun h => by
        subst h; exact absurd (hkind.symm.trans (G.mem_sinkVertices.mp hs)) (by decide)
      simp [PMF.pure_apply, hne]
    | random =>
      rw [G.strategyOp_random σ τ 0 hkind]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      symm
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne : s ≠ x := fun h => by
        subst h; exact absurd (hkind.symm.trans (G.mem_sinkVertices.mp hs)) (by decide)
      simp [PMF.pure_apply, hne]
  | t + 1, x => by
    classical
    rw [Function.iterate_succ_apply']
    by_cases hsink : G.kind x = .sink
    · rw [G.strategyOp_sink σ τ _ hsink]
      have hpow : ∀ n : ℕ, (G.inducedChain σ τ ^ n) x = PMF.pure x := by
        intro n
        induction n with
        | zero => exact Cslib.Probability.MarkovChain.one_apply x
        | succ n ih =>
          rw [Cslib.Probability.MarkovChain.pow_succ_apply', G.inducedChain_sink σ τ hsink,
            PMF.pure_bind, ih]
      rw [hpow (t + 1)]
      have hxmem : x ∈ G.sinkVertices := G.mem_sinkVertices.mpr hsink
      rw [← Finset.add_sum_erase _ _ hxmem]
      have herase : ∑ s ∈ G.sinkVertices.erase x,
          (PMF.pure x s).toReal * (G.sinkVal s : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : s ≠ x := (Finset.mem_erase.mp hs).1
        simp [PMF.pure_apply, hne]
      rw [herase, add_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    · rw [G.strategyOp_eq_sum_inducedChain σ τ _ hsink]
      simp_rw [strategyOp_iterate_zero_eq_sum_pow σ τ t]
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Cslib.Probability.MarkovChain.pow_succ_apply', PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun y _ => ENNReal.toReal_mul.symm

/-- Iterates `(strategyOp σ τ)^[t] 0` are nonnegative and bounded by `1`. -/
theorem strategyOp_iterate_zero_bounds (σ : MaxStrategy G) (τ : MinStrategy G) :
    ∀ t x, 0 ≤ (G.strategyOp σ τ)^[t] 0 x ∧ (G.strategyOp σ τ)^[t] 0 x ≤ 1
  | 0, x => ⟨le_rfl, zero_le_one⟩
  | t + 1, x => by
    rw [Function.iterate_succ_apply']
    exact ⟨G.strategyOp_nonneg σ τ (fun y => (strategyOp_iterate_zero_bounds σ τ t y).1) x,
      G.strategyOp_le_one σ τ (fun y => (strategyOp_iterate_zero_bounds σ τ t y).2) x⟩

section DecEq

variable [DecidableEq V]

private theorem firstHit_zero_self (P : Cslib.Probability.MarkovChain V) (s : V) :
    Cslib.Probability.MarkovChain.firstHit P s 0 s = 1 := by
  have h := Cslib.Probability.MarkovChain.sum_firstHit_add_survival (P := P) s 0 s
  simpa using h

/-- For an absorbing sink `s`, the `t`-step occupation probability of `s` equals the cumulative
first-hit probability up to time `t`. -/
theorem pow_apply_sink_eq_sum_firstHit (σ : MaxStrategy G) (τ : MinStrategy G)
    {s : V} (hs : G.kind s = .sink) :
    ∀ (t : ℕ) (x : V),
      ((G.inducedChain σ τ ^ t) x) s =
        ∑ j ∈ Finset.range (t + 1),
          Cslib.Probability.MarkovChain.firstHit (G.inducedChain σ τ) s j x
  | 0, x => by
    rw [pow_zero, Cslib.Probability.MarkovChain.one_apply, Finset.range_one, Finset.sum_singleton]
    by_cases hxs : x = s
    · subst hxs
      rw [PMF.pure_apply_self, firstHit_zero_self]
    · rw [PMF.pure_apply_of_ne x s (Ne.symm hxs),
        Cslib.Probability.MarkovChain.firstHit_zero_of_ne hxs]
  | t + 1, x => by
    rw [Cslib.Probability.MarkovChain.pow_succ_apply', PMF.bind_apply, tsum_fintype]
    by_cases hxs : x = s
    · subst hxs
      rw [G.inducedChain_sink σ τ hs]
      have hsum : ∑ b : V, PMF.pure x b * ((G.inducedChain σ τ ^ t) b) x =
          ((G.inducedChain σ τ ^ t) x) x := by
        have hrew : ∀ b : V, PMF.pure x b * ((G.inducedChain σ τ ^ t) b) x =
            if b = x then ((G.inducedChain σ τ ^ t) b) x else 0 := fun b => by
          rw [PMF.pure_apply]
          split_ifs <;> simp
        simp_rw [hrew]
        rw [Finset.sum_ite_eq']
        simp
      rw [hsum, pow_apply_sink_eq_sum_firstHit σ τ hs t x]
      rw [Finset.sum_range_succ (n := t + 1),
        Cslib.Probability.MarkovChain.firstHit_self_succ, add_zero]
    · rw [Finset.sum_range_succ',
        Cslib.Probability.MarkovChain.firstHit_zero_of_ne hxs, add_zero]
      simp_rw [Cslib.Probability.MarkovChain.firstHit_succ_of_ne hxs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, pow_apply_sink_eq_sum_firstHit σ τ hs t y]

/-- Sink absorption probability is bounded by `1` (hence finite). -/
theorem reachSinkProb_le_one (σ : MaxStrategy G) (τ : MinStrategy G) (x s : V) :
    G.reachSinkProb σ τ x s ≤ 1 := by
  rw [G.reachSinkProb_eq_tsum]
  exact Cslib.Probability.MarkovChain.tsum_firstHit_le_one s x

theorem reachSinkProb_ne_top (σ : MaxStrategy G) (τ : MinStrategy G) (x s : V) :
    G.reachSinkProb σ τ x s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (G.reachSinkProb_le_one σ τ x s)

/-- The `t`-step occupation probability of a sink `s` converges to `reachSinkProb σ τ x s`. -/
theorem tendsto_pow_apply_sink_toReal (σ : MaxStrategy G) (τ : MinStrategy G)
    {s : V} (hs : G.kind s = .sink) (x : V) :
    Tendsto (fun t => (((G.inducedChain σ τ ^ t) x) s).toReal) atTop
      (𝓝 (G.reachSinkProb σ τ x s).toReal) := by
  have htend : Tendsto (fun t => ((G.inducedChain σ τ ^ t) x) s) atTop
      (𝓝 (G.reachSinkProb σ τ x s)) := by
    have hsum : HasSum (fun j =>
        Cslib.Probability.MarkovChain.firstHit (G.inducedChain σ τ) s j x)
        (G.reachSinkProb σ τ x s) := by
      rw [G.reachSinkProb_eq_tsum]
      exact CompleteLattice.summable.hasSum
    have h2 : Tendsto (fun t => ∑ j ∈ Finset.range (t + 1),
        Cslib.Probability.MarkovChain.firstHit (G.inducedChain σ τ) s j x)
        atTop (𝓝 (G.reachSinkProb σ τ x s)) :=
      hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [← G.pow_apply_sink_eq_sum_firstHit σ τ hs] using h2
  exact (ENNReal.continuousAt_toReal (G.reachSinkProb_ne_top σ τ x s)).tendsto.comp htend

/-- Value iteration `(strategyOp σ τ)^[t] 0` converges pointwise to `strategyValue σ τ`. -/
theorem tendsto_strategyOp_iterate_zero (σ : MaxStrategy G) (τ : MinStrategy G) (x : V) :
    Tendsto (fun t => (G.strategyOp σ τ)^[t] 0 x) atTop (𝓝 (G.strategyValue σ τ x)) := by
  rw [← tendsto_add_atTop_iff_nat 1, G.strategyValue_eq_sum]
  simp_rw [G.strategyOp_iterate_zero_eq_sum_pow σ τ]
  exact tendsto_sum_real G.sinkVertices fun s hs =>
    (G.tendsto_pow_apply_sink_toReal σ τ (G.mem_sinkVertices.mp hs) x).mul_const _

/-- `0 ≤ v_{σ,τ}(x) ≤ 1` for every vertex `x`. -/
theorem strategyValue_nonneg (σ : MaxStrategy G) (τ : MinStrategy G) (x : V) :
    0 ≤ G.strategyValue σ τ x :=
  ge_of_tendsto' (G.tendsto_strategyOp_iterate_zero σ τ x)
    fun t => (G.strategyOp_iterate_zero_bounds σ τ t x).1

theorem strategyValue_le_one (σ : MaxStrategy G) (τ : MinStrategy G) (x : V) :
    G.strategyValue σ τ x ≤ 1 :=
  le_of_tendsto' (G.tendsto_strategyOp_iterate_zero σ τ x)
    fun t => (G.strategyOp_iterate_zero_bounds σ τ t x).2

/-- `v_{σ,τ}` is a fixed point of `T_{σ,τ}`. -/
theorem strategyValue_fixedPoint (σ : MaxStrategy G) (τ : MinStrategy G) :
    G.strategyOp σ τ (G.strategyValue σ τ) = G.strategyValue σ τ := by
  funext x
  have h1 : Tendsto (fun t => G.strategyOp σ τ ((G.strategyOp σ τ)^[t] 0) x) atTop
      (𝓝 (G.strategyValue σ τ x)) := by
    have h := (G.tendsto_strategyOp_iterate_zero σ τ x).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun t => ?_
    exact congrFun (Function.iterate_succ_apply' (G.strategyOp σ τ) t 0) x
  have h2 : Tendsto (fun t => G.strategyOp σ τ ((G.strategyOp σ τ)^[t] 0) x) atTop
      (𝓝 (G.strategyOp σ τ (G.strategyValue σ τ) x)) :=
    G.tendsto_strategyOp σ τ (fun y => G.tendsto_strategyOp_iterate_zero σ τ y) x
  exact tendsto_nhds_unique h2 h1

/-- `v_{σ,τ}` is the least nonnegative pre-fixed point of `T_{σ,τ}` (holds even for non-stopping
SSGs). -/
theorem strategyValue_le_of_prefixed (σ : MaxStrategy G) (τ : MinStrategy G) {u : V → ℝ}
    (hu0 : 0 ≤ u) (hpre : G.strategyOp σ τ u ≤ u) : G.strategyValue σ τ ≤ u := by
  have hiter : ∀ t, (G.strategyOp σ τ)^[t] 0 ≤ u := by
    intro t
    induction t with
    | zero => exact hu0
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (G.strategyOp_mono σ τ ih).trans hpre
  intro x
  exact le_of_tendsto' (G.tendsto_strategyOp_iterate_zero σ τ x) fun t => hiter t x

/-- If a subset `A` is closed under positive transitions of `(σ, τ)` and contains no sinks,
then `v_{σ,τ}` vanishes identically on `A`. -/
theorem strategyValue_eq_zero_of_closed_no_sink (σ : MaxStrategy G) (τ : MinStrategy G)
    {A : Set V} (hnoSink : ∀ x ∈ A, G.kind x ≠ .sink)
    (hclosed : ∀ x ∈ A, ∀ y, G.inducedChain σ τ x y ≠ 0 → y ∈ A) :
    ∀ x ∈ A, G.strategyValue σ τ x = 0 := by
  have hiter : ∀ t, ∀ x ∈ A, (G.strategyOp σ τ)^[t] 0 x = 0 := by
    intro t
    induction t with
    | zero => intro x _; rfl
    | succ t ih =>
      intro x hx
      rw [Function.iterate_succ_apply', G.strategyOp_eq_sum_inducedChain σ τ _ (hnoSink x hx)]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hpy : G.inducedChain σ τ x y = 0
      · simp [hpy]
      · simp [ih y (hclosed x hx y hpy)]
  intro x hx
  have ht := G.tendsto_strategyOp_iterate_zero σ τ x
  have hzero : (fun t => (G.strategyOp σ τ)^[t] 0 x) = fun _ => 0 := funext fun t => hiter t x hx
  rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end DecEq

end ValueIteration

/-! ### MIN Bellman operator, best responses, and `v_σ` -/

section MinBellman

variable {V : Type*} [Fintype V] (G : SSG V)

/-- The one-step Bellman operator `F_σ` minimizing over MIN out-neighbours. -/
noncomputable def minOp (σ : MaxStrategy G) (u : V → ℝ) (x : V) : ℝ :=
  match h : G.kind x with
  | .max => u (σ.choose x h)
  | .min => (G.outNbrs x).inf' (G.outNbrs_nonempty_of_min h) u
  | .random => ∑ y : V, (G.prob x y : ℝ) * u y
  | .sink => (G.sinkVal x : ℝ)

theorem minOp_max (σ : MaxStrategy G) (u : V → ℝ) {x : V} (hx : G.kind x = .max) :
    G.minOp σ u x = u (σ.choose x hx) := by
  unfold minOp
  split
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem minOp_min (σ : MaxStrategy G) (u : V → ℝ) {x : V} (hx : G.kind x = .min) :
    G.minOp σ u x = (G.outNbrs x).inf' (G.outNbrs_nonempty_of_min hx) u := by
  unfold minOp
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem minOp_random (σ : MaxStrategy G) (u : V → ℝ) {x : V} (hx : G.kind x = .random) :
    G.minOp σ u x = ∑ y : V, (G.prob x y : ℝ) * u y := by
  unfold minOp
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem minOp_sink (σ : MaxStrategy G) (u : V → ℝ) {x : V} (hx : G.kind x = .sink) :
    G.minOp σ u x = (G.sinkVal x : ℝ) := by
  unfold minOp
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl

theorem minOp_mono (σ : MaxStrategy G) : Monotone (G.minOp σ) := by
  intro u w huw x
  cases hkind : G.kind x with
  | max => rw [G.minOp_max σ u hkind, G.minOp_max σ w hkind]; exact huw _
  | min =>
    rw [G.minOp_min σ u hkind, G.minOp_min σ w hkind]
    exact Finset.le_inf' _ _ fun y hy => (Finset.inf'_le u hy).trans (huw y)
  | random =>
    rw [G.minOp_random σ u hkind, G.minOp_random σ w hkind]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (huw y) (Rat.cast_nonneg.mpr (G.prob_nonneg x y))
  | sink => rw [G.minOp_sink σ u hkind, G.minOp_sink σ w hkind]

theorem minOp_le_strategyOp (σ : MaxStrategy G) (τ : MinStrategy G) (u : V → ℝ) :
    G.minOp σ u ≤ G.strategyOp σ τ u := by
  intro x
  cases hkind : G.kind x with
  | max => rw [G.minOp_max σ u hkind, G.strategyOp_max σ τ u hkind]
  | min =>
    rw [G.minOp_min σ u hkind, G.strategyOp_min σ τ u hkind]
    exact Finset.inf'_le u (τ.mem_outNbrs x hkind)
  | random => rw [G.minOp_random σ u hkind, G.strategyOp_random σ τ u hkind]
  | sink => rw [G.minOp_sink σ u hkind, G.strategyOp_sink σ τ u hkind]

theorem minOp_nonneg (σ : MaxStrategy G) {u : V → ℝ} (hu : ∀ x, 0 ≤ u x) (x : V) :
    0 ≤ G.minOp σ u x := by
  cases hkind : G.kind x with
  | max => rw [G.minOp_max σ u hkind]; exact hu _
  | min =>
    rw [G.minOp_min σ u hkind]
    exact Finset.le_inf' _ _ fun y _ => hu y
  | random =>
    rw [G.minOp_random σ u hkind]
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (Rat.cast_nonneg.mpr (G.prob_nonneg x y)) (hu y)
  | sink =>
    rw [G.minOp_sink σ u hkind]
    exact Rat.cast_nonneg.mpr (G.sinkVal_nonneg x hkind)

theorem minOp_le_one (σ : MaxStrategy G) {u : V → ℝ} (hu : ∀ x, u x ≤ 1) (x : V) :
    G.minOp σ u x ≤ 1 := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (MinStrategy G))
  exact (G.minOp_le_strategyOp σ τ u x).trans (G.strategyOp_le_one σ τ hu x)

theorem tendsto_minOp (σ : MaxStrategy G) {u : ℕ → V → ℝ} {L : V → ℝ}
    (hL : ∀ y, Tendsto (fun t => u t y) atTop (𝓝 (L y))) (x : V) :
    Tendsto (fun t => G.minOp σ (u t) x) atTop (𝓝 (G.minOp σ L x)) := by
  cases hkind : G.kind x with
  | max =>
    simp only [G.minOp_max σ _ hkind]
    exact hL _
  | min =>
    simp only [G.minOp_min σ _ hkind]
    exact tendsto_finset_inf'_real (G.outNbrs x) (G.outNbrs_nonempty_of_min hkind)
      fun y _ => hL y
  | random =>
    simp only [G.minOp_random σ _ hkind]
    exact tendsto_sum_real Finset.univ fun y _ => (hL y).const_mul _
  | sink =>
    simp only [G.minOp_sink σ _ hkind]
    exact tendsto_const_nhds

/-- The value vector `v_σ` of a MAX strategy `σ` against a best response of MIN
(`main.tex:218-220`), defined as the least fixed point `⨆ t, F_σ^t(0)`. -/
noncomputable def maxValue (σ : MaxStrategy G) (x : V) : ℝ :=
  ⨆ t : ℕ, (G.minOp σ)^[t] 0 x

theorem minOp_iterate_zero_bounds (σ : MaxStrategy G) :
    ∀ t x, 0 ≤ (G.minOp σ)^[t] 0 x ∧ (G.minOp σ)^[t] 0 x ≤ 1
  | 0, x => ⟨le_rfl, zero_le_one⟩
  | t + 1, x => by
    rw [Function.iterate_succ_apply']
    exact ⟨G.minOp_nonneg σ (fun y => (minOp_iterate_zero_bounds σ t y).1) x,
      G.minOp_le_one σ (fun y => (minOp_iterate_zero_bounds σ t y).2) x⟩

theorem minOp_iterate_zero_mono (σ : MaxStrategy G) :
    Monotone (fun t : ℕ => (G.minOp σ)^[t] 0) := by
  refine monotone_nat_of_le_succ fun t => ?_
  induction t with
  | zero =>
    intro x
    exact (G.minOp_iterate_zero_bounds σ 1 x).1
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact G.minOp_mono σ ih

theorem tendsto_minOp_iterate_zero (σ : MaxStrategy G) (x : V) :
    Tendsto (fun t => (G.minOp σ)^[t] 0 x) atTop (𝓝 (G.maxValue σ x)) := by
  have hmono : Monotone fun t => (G.minOp σ)^[t] 0 x := fun a b hab =>
    G.minOp_iterate_zero_mono σ hab x
  have hbdd : BddAbove (Set.range fun t => (G.minOp σ)^[t] 0 x) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (G.minOp_iterate_zero_bounds σ t x).2⟩
  exact tendsto_atTop_ciSup hmono hbdd

theorem maxValue_nonneg (σ : MaxStrategy G) (x : V) : 0 ≤ G.maxValue σ x :=
  ge_of_tendsto' (G.tendsto_minOp_iterate_zero σ x)
    fun t => (G.minOp_iterate_zero_bounds σ t x).1

theorem maxValue_le_one (σ : MaxStrategy G) (x : V) : G.maxValue σ x ≤ 1 :=
  le_of_tendsto' (G.tendsto_minOp_iterate_zero σ x)
    fun t => (G.minOp_iterate_zero_bounds σ t x).2

/-- `v_σ` is a fixed point of the MIN Bellman operator `F_σ`. -/
theorem maxValue_fixedPoint (σ : MaxStrategy G) : G.minOp σ (G.maxValue σ) = G.maxValue σ := by
  funext x
  have h1 : Tendsto (fun t => G.minOp σ ((G.minOp σ)^[t] 0) x) atTop (𝓝 (G.maxValue σ x)) := by
    have h := (G.tendsto_minOp_iterate_zero σ x).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun t => ?_
    exact congrFun (Function.iterate_succ_apply' (G.minOp σ) t 0) x
  have h2 : Tendsto (fun t => G.minOp σ ((G.minOp σ)^[t] 0) x) atTop
      (𝓝 (G.minOp σ (G.maxValue σ) x)) :=
    G.tendsto_minOp σ (fun y => G.tendsto_minOp_iterate_zero σ y) x
  exact tendsto_nhds_unique h2 h1

theorem maxValue_max (σ : MaxStrategy G) {x : V} (hx : G.kind x = .max) :
    G.maxValue σ x = G.maxValue σ (σ.choose x hx) := by
  have h := congrFun (G.maxValue_fixedPoint σ) x
  rw [G.minOp_max σ _ hx] at h
  exact h.symm

theorem maxValue_min (σ : MaxStrategy G) {x : V} (hx : G.kind x = .min) :
    G.maxValue σ x = (G.outNbrs x).inf' (G.outNbrs_nonempty_of_min hx) (G.maxValue σ) := by
  have h := congrFun (G.maxValue_fixedPoint σ) x
  rw [G.minOp_min σ _ hx] at h
  exact h.symm

theorem maxValue_random (σ : MaxStrategy G) {x : V} (hx : G.kind x = .random) :
    G.maxValue σ x = ∑ y : V, (G.prob x y : ℝ) * G.maxValue σ y := by
  have h := congrFun (G.maxValue_fixedPoint σ) x
  rw [G.minOp_random σ _ hx] at h
  exact h.symm

theorem maxValue_sink (σ : MaxStrategy G) {x : V} (hx : G.kind x = .sink) :
    G.maxValue σ x = (G.sinkVal x : ℝ) := by
  have h := congrFun (G.maxValue_fixedPoint σ) x
  rw [G.minOp_sink σ _ hx] at h
  exact h.symm

section BestResponse

variable [DecidableEq V]

/-- `v_σ ≤ v_{σ,τ}` for every positional MIN strategy `τ`. -/
theorem maxValue_le_strategyValue (σ : MaxStrategy G) (τ : MinStrategy G) :
    G.maxValue σ ≤ G.strategyValue σ τ := by
  have hiter : ∀ t, (G.minOp σ)^[t] 0 ≤ G.strategyValue σ τ := by
    intro t
    induction t with
    | zero => exact G.strategyValue_nonneg σ τ
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      calc G.minOp σ ((G.minOp σ)^[t] 0)
          ≤ G.minOp σ (G.strategyValue σ τ) := G.minOp_mono σ ih
        _ ≤ G.strategyOp σ τ (G.strategyValue σ τ) := G.minOp_le_strategyOp σ τ _
        _ = G.strategyValue σ τ := G.strategyValue_fixedPoint σ τ
  intro x
  exact le_of_tendsto' (G.tendsto_minOp_iterate_zero σ x) fun t => hiter t x

/-- Any MIN strategy choosing a minimizer of `v_σ` at every MIN vertex achieves `v_σ` and is
a best response to `σ`. -/
theorem strategyValue_eq_maxValue_of_minimizes (σ : MaxStrategy G) (τ : MinStrategy G)
    (hmin : ∀ x (hx : G.kind x = .min),
      G.maxValue σ (τ.choose x hx) =
        (G.outNbrs x).inf' (G.outNbrs_nonempty_of_min hx) (G.maxValue σ)) :
    G.strategyValue σ τ = G.maxValue σ := by
  refine le_antisymm ?_ (G.maxValue_le_strategyValue σ τ)
  refine G.strategyValue_le_of_prefixed σ τ (G.maxValue_nonneg σ) ?_
  intro x
  cases hkind : G.kind x with
  | max => rw [G.strategyOp_max σ τ _ hkind, ← G.maxValue_max σ hkind]
  | min => rw [G.strategyOp_min σ τ _ hkind, hmin x hkind, ← G.maxValue_min σ hkind]
  | random => rw [G.strategyOp_random σ τ _ hkind, ← G.maxValue_random σ hkind]
  | sink => rw [G.strategyOp_sink σ τ _ hkind, ← G.maxValue_sink σ hkind]

/-- **Proposition (`main.tex:212-214`, Condon 1990)**: For every positional MAX strategy `σ`,
there exists a positional MIN strategy `τ` that is a best response to `σ`. -/
theorem exists_bestResponseMin (σ : MaxStrategy G) :
    ∃ τ : MinStrategy G, G.IsBestResponseMin σ τ := by
  have hex : ∀ x (hx : G.kind x = .min),
      ∃ y ∈ G.outNbrs x,
        (G.outNbrs x).inf' (G.outNbrs_nonempty_of_min hx) (G.maxValue σ) = G.maxValue σ y :=
    fun x hx => Finset.exists_mem_eq_inf' (G.outNbrs_nonempty_of_min hx) (G.maxValue σ)
  let τ : MinStrategy G :=
    ⟨fun x hx => (hex x hx).choose, fun x hx => (hex x hx).choose_spec.1⟩
  refine ⟨τ, fun τ' => ?_⟩
  rw [G.strategyValue_eq_maxValue_of_minimizes σ τ fun x hx => (hex x hx).choose_spec.2.symm]
  exact G.maxValue_le_strategyValue σ τ'

/-- For any best response `τ` to `σ`, `v_{σ,τ} = v_σ` (`main.tex:218-220`). -/
theorem strategyValue_eq_maxValue_of_bestResponse {σ : MaxStrategy G} {τ : MinStrategy G}
    (hbr : G.IsBestResponseMin σ τ) : G.strategyValue σ τ = G.maxValue σ := by
  have hex : ∀ x (hx : G.kind x = .min),
      ∃ y ∈ G.outNbrs x,
        (G.outNbrs x).inf' (G.outNbrs_nonempty_of_min hx) (G.maxValue σ) = G.maxValue σ y :=
    fun x hx => Finset.exists_mem_eq_inf' (G.outNbrs_nonempty_of_min hx) (G.maxValue σ)
  let τ₁ : MinStrategy G :=
    ⟨fun x hx => (hex x hx).choose, fun x hx => (hex x hx).choose_spec.1⟩
  refine le_antisymm ?_ (G.maxValue_le_strategyValue σ τ)
  calc G.strategyValue σ τ ≤ G.strategyValue σ τ₁ := hbr τ₁
    _ = G.maxValue σ := G.strategyValue_eq_maxValue_of_minimizes σ τ₁ fun x hx =>
        (hex x hx).choose_spec.2.symm

/-- A MIN strategy `τ` is a best response to `σ` iff `v_{σ,τ} = v_σ`. -/
theorem isBestResponseMin_iff_eq_maxValue {σ : MaxStrategy G} {τ : MinStrategy G} :
    G.IsBestResponseMin σ τ ↔ G.strategyValue σ τ = G.maxValue σ := by
  constructor
  · exact G.strategyValue_eq_maxValue_of_bestResponse
  · intro h τ'
    rw [h]
    exact G.maxValue_le_strategyValue σ τ'

end BestResponse

end MinBellman

/-! ### Switch set, improvement set, switches, and local optimality -/

section SwitchAndOptimality

variable {V : Type*} [Fintype V] (G : SSG V)

/-- The switch set `S_σ` of a MAX strategy `σ`: the MAX vertices having an out-neighbour of
strictly larger value under `v_σ` (`main.tex:243-245,251`). -/
noncomputable def switchSet (σ : MaxStrategy G) : Finset V :=
  by
    classical
    exact G.maxVertices.filter fun x => ∃ y ∈ G.outNbrs x, G.maxValue σ x < G.maxValue σ y

theorem mem_switchSet {σ : MaxStrategy G} {x : V} :
    x ∈ G.switchSet σ ↔
      G.kind x = .max ∧ ∃ y ∈ G.outNbrs x, G.maxValue σ x < G.maxValue σ y := by
  classical
  simp [switchSet]

theorem switchSet_subset_maxVertices (σ : MaxStrategy G) : G.switchSet σ ⊆ G.maxVertices := by
  classical
  exact Finset.filter_subset _ _

/-- The improvement set `IS_σ(x)` of neighbours `y` of `x` with `v_σ(y) > v_σ(x)`
(`main.tex:247-249`). -/
noncomputable def improvementSet (σ : MaxStrategy G) (x : V) : Finset V :=
  by
    classical
    exact (G.outNbrs x).filter fun y => G.maxValue σ x < G.maxValue σ y

theorem mem_improvementSet {σ : MaxStrategy G} {x y : V} :
    y ∈ G.improvementSet σ x ↔ y ∈ G.outNbrs x ∧ G.maxValue σ x < G.maxValue σ y := by
  classical
  simp [improvementSet]

theorem improvementSet_nonempty_of_mem_switchSet {σ : MaxStrategy G} {x : V}
    (hx : x ∈ G.switchSet σ) : (G.improvementSet σ x).Nonempty := by
  obtain ⟨_, y, hy, hlt⟩ := G.mem_switchSet.mp hx
  exact ⟨y, G.mem_improvementSet.mpr ⟨hy, hlt⟩⟩

/-- The best improvement option `bio_σ(x) ∈ argmax_{y ∈ IS_σ(x)} v_σ(y)` for `x ∈ S_σ`
(`main.tex:247-249`). -/
noncomputable def bestImprovementOption (σ : MaxStrategy G) {x : V}
    (hx : x ∈ G.switchSet σ) : V :=
  (Finset.exists_mem_eq_sup' (G.improvementSet_nonempty_of_mem_switchSet hx) (G.maxValue σ)).choose

theorem bestImprovementOption_mem (σ : MaxStrategy G) {x : V} (hx : x ∈ G.switchSet σ) :
    G.bestImprovementOption σ hx ∈ G.improvementSet σ x :=
  (Finset.exists_mem_eq_sup' (G.improvementSet_nonempty_of_mem_switchSet hx)
    (G.maxValue σ)).choose_spec.1

theorem maxValue_bestImprovementOption_eq_sup' (σ : MaxStrategy G) {x : V}
    (hx : x ∈ G.switchSet σ) :
    G.maxValue σ (G.bestImprovementOption σ hx) =
      (G.improvementSet σ x).sup' (G.improvementSet_nonempty_of_mem_switchSet hx)
        (G.maxValue σ) :=
  (Finset.exists_mem_eq_sup' (G.improvementSet_nonempty_of_mem_switchSet hx)
    (G.maxValue σ)).choose_spec.2.symm

theorem le_maxValue_bestImprovementOption (σ : MaxStrategy G) {x : V} (hx : x ∈ G.switchSet σ)
    {y : V} (hy : y ∈ G.outNbrs x) :
    G.maxValue σ y ≤ G.maxValue σ (G.bestImprovementOption σ hx) := by
  by_cases hlt : G.maxValue σ x < G.maxValue σ y
  · rw [G.maxValue_bestImprovementOption_eq_sup' σ hx]
    exact Finset.le_sup' (G.maxValue σ) (G.mem_improvementSet.mpr ⟨hy, hlt⟩)
  · have hbio := (G.mem_improvementSet.mp (G.bestImprovementOption_mem σ hx)).2
    linarith

/-- A strategy `σ'` is a `σ`-switch (`main.tex:253-255`) iff `σ' ≠ σ`, `σ'` agrees with `σ`
outside `S_σ`, and at every switched vertex `x ∈ S_σ`, `σ'(x) ∈ IS_σ(x)`. -/
@[expose] def IsSwitch (σ σ' : MaxStrategy G) : Prop :=
  σ' ≠ σ ∧
  (∀ x (hx : G.kind x = .max), x ∉ G.switchSet σ → σ'.choose x hx = σ.choose x hx) ∧
  (∀ x (hx : G.kind x = .max), σ'.choose x hx ≠ σ.choose x hx →
    σ'.choose x hx ∈ G.improvementSet σ x)

/-- Any `σ`-switch implies `S_σ` is nonempty. -/
theorem switchSet_nonempty_of_isSwitch {σ σ' : MaxStrategy G} (h : G.IsSwitch σ σ') :
    (G.switchSet σ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply h.1
  ext x hx
  exact h.2.1 x hx (by simp [hemp])

/-- The total switch `σ̄` switches every vertex `x ∈ S_σ` to `bio_σ(x)` and leaves all other
MAX vertices unchanged (`main.tex:259-261`). -/
noncomputable def totalSwitch (σ : MaxStrategy G) : MaxStrategy G where
  choose x hx := by
    classical
    exact if hS : x ∈ G.switchSet σ then G.bestImprovementOption σ hS else σ.choose x hx
  mem_outNbrs x hx := by
    classical
    by_cases hS : x ∈ G.switchSet σ
    · rw [dite_eq_left hS]
      exact (G.mem_improvementSet.mp (G.bestImprovementOption_mem σ hS)).1
    · rw [dite_eq_right hS]
      exact σ.mem_outNbrs x hx

theorem totalSwitch_choose_of_mem {σ : MaxStrategy G} {x : V} (hx : G.kind x = .max)
    (hS : x ∈ G.switchSet σ) :
    (G.totalSwitch σ).choose x hx = G.bestImprovementOption σ hS := by
  classical
  simp [totalSwitch, hS]

theorem totalSwitch_choose_of_not_mem {σ : MaxStrategy G} {x : V} (hx : G.kind x = .max)
    (hS : x ∉ G.switchSet σ) :
    (G.totalSwitch σ).choose x hx = σ.choose x hx := by
  classical
  simp [totalSwitch, hS]

theorem totalSwitch_choose_ne_of_mem {σ : MaxStrategy G} {x : V} (hx : G.kind x = .max)
    (hS : x ∈ G.switchSet σ) :
    (G.totalSwitch σ).choose x hx ≠ σ.choose x hx := by
  rw [G.totalSwitch_choose_of_mem hx hS]
  intro heq
  have hlt := (G.mem_improvementSet.mp (G.bestImprovementOption_mem σ hS)).2
  rw [heq, ← G.maxValue_max σ hx] at hlt
  exact lt_irrefl _ hlt

theorem totalSwitch_isSwitch {σ : MaxStrategy G} (hne : (G.switchSet σ).Nonempty) :
    G.IsSwitch σ (G.totalSwitch σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    obtain ⟨x, hxS⟩ := hne
    have hx := (G.mem_switchSet.mp hxS).1
    exact G.totalSwitch_choose_ne_of_mem hx hxS (by rw [heq])
  · intro x hx hnot
    exact G.totalSwitch_choose_of_not_mem hx hnot
  · intro x hx hne'
    by_cases hS : x ∈ G.switchSet σ
    · rw [G.totalSwitch_choose_of_mem hx hS]
      exact G.bestImprovementOption_mem σ hS
    · exact absurd (G.totalSwitch_choose_of_not_mem hx hS) hne'

/-- **Proposition `prop:switch` (`main.tex:263-267`)**: For any MAX strategy `σ` and any
`σ`-switch `σ'`, `v_σ < v_{σ'}` (holds for arbitrary, possibly non-stopping SSGs). -/
theorem maxValue_lt_of_isSwitch {σ σ' : MaxStrategy G} (hsw : G.IsSwitch σ σ') :
    G.maxValue σ < G.maxValue σ' := by
  classical
  obtain ⟨τ', hbr'⟩ := G.exists_bestResponseMin σ'
  have hv' : G.strategyValue σ' τ' = G.maxValue σ' :=
    G.strategyValue_eq_maxValue_of_bestResponse hbr'
  -- Step 1: Show v_σ ≤ v_{σ'} by analyzing the maximizers of v_σ - v_{σ'}.
  have hle : G.maxValue σ ≤ G.maxValue σ' := by
    by_contra hnot
    have hex : ∃ x : V, 0 < G.maxValue σ x - G.maxValue σ' x := by
      by_contra hall
      push Not at hall
      exact hnot fun x => sub_nonpos.mp (hall x)
    obtain ⟨x₀, hx₀⟩ := hex
    have huniv : (Finset.univ : Finset V).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
    let d : V → ℝ := fun x => G.maxValue σ x - G.maxValue σ' x
    let M : ℝ := Finset.univ.sup' huniv d
    have hMpos : 0 < M := lt_of_lt_of_le hx₀ (Finset.le_sup' d (Finset.mem_univ x₀))
    let A : Set V := {x | d x = M}
    obtain ⟨xA, _, hxA⟩ := Finset.exists_mem_eq_sup' huniv d
    have hA_ne : xA ∈ A := hxA.symm
    have hA_noSink : ∀ x ∈ A, G.kind x ≠ .sink := by
      intro x hx hks
      have : M = d x := hx.symm
      simp only [d, G.maxValue_sink σ hks, G.maxValue_sink σ' hks, sub_self] at this
      linarith
    have hA_unswitched : ∀ x ∈ A, ∀ (hx : G.kind x = .max),
        σ'.choose x hx = σ.choose x hx := by
      intro x hx hkind
      by_contra hne
      have hlt : G.maxValue σ x < G.maxValue σ (σ'.choose x hkind) :=
        (G.mem_improvementSet.mp (hsw.2.2 x hkind hne)).2
      have h2 : G.maxValue σ' x = G.maxValue σ' (σ'.choose x hkind) := G.maxValue_max σ' hkind
      have h3 : d (σ'.choose x hkind) ≤ M := Finset.le_sup' d (Finset.mem_univ _)
      have h4 : d x = M := hx
      dsimp only [d] at h3 h4
      linarith
    have hA_closed : ∀ x ∈ A, ∀ y, G.inducedChain σ τ' x y ≠ 0 → y ∈ A := by
      intro x hx y hpy
      have hleM : ∀ z, d z ≤ M := fun z => Finset.le_sup' d (Finset.mem_univ z)
      cases hkind : G.kind x with
      | sink => exact absurd hkind (hA_noSink x hx)
      | max =>
        rw [G.inducedChain_max σ τ' hkind, PMF.pure_apply] at hpy
        have hy : y = σ.choose x hkind := by by_contra h; exact hpy (ite_eq_right h)
        subst hy
        have hun := hA_unswitched x hx hkind
        have h1 : G.maxValue σ x = G.maxValue σ (σ.choose x hkind) := G.maxValue_max σ hkind
        have h2 : G.maxValue σ' x = G.maxValue σ' (σ.choose x hkind) := by
          rw [← hun]; exact G.maxValue_max σ' hkind
        change d (σ.choose x hkind) = M
        have h4 : d x = M := hx
        dsimp only [d] at h4 ⊢
        linarith
      | min =>
        rw [G.inducedChain_min σ τ' hkind, PMF.pure_apply] at hpy
        have hy : y = τ'.choose x hkind := by by_contra h; exact hpy (ite_eq_right h)
        subst hy
        have h1 : G.maxValue σ x ≤ G.maxValue σ (τ'.choose x hkind) := by
          rw [G.maxValue_min σ hkind]
          exact Finset.inf'_le _ (τ'.mem_outNbrs x hkind)
        have h2 : G.maxValue σ' x = G.maxValue σ' (τ'.choose x hkind) := by
          have hfp := congrFun (G.strategyValue_fixedPoint σ' τ') x
          rw [hv', G.strategyOp_min σ' τ' _ hkind] at hfp
          exact hfp.symm
        have h3 : d (τ'.choose x hkind) ≤ M := hleM _
        have h4 : d x = M := hx
        dsimp only [d] at h3 h4
        exact le_antisymm h3 (by linarith)
      | random =>
        rw [G.inducedChain_random σ τ' hkind, G.randomPMF_apply hkind y,
          G.probENNReal_ne_zero_iff] at hpy
        have hsum_prob : ∑ z : V, (G.prob x z : ℝ) = 1 := by
          rw [← Finset.sum_subset (Finset.subset_univ (G.outNbrs x))
            (fun z _ hz => by simp [G.prob_eq_zero_of_not_mem x hkind z hz])]
          exact_mod_cast G.sum_prob_random x hkind
        have hsum_zero : ∑ z : V, (G.prob x z : ℝ) * (M - d z) = 0 := by
          have h1 := G.maxValue_random σ hkind
          have h2 := G.maxValue_random σ' hkind
          have h4 : d x = M := hx
          have hrew : ∑ z : V, (G.prob x z : ℝ) * (M - d z) =
              M * (∑ z : V, (G.prob x z : ℝ)) -
                (∑ z : V, (G.prob x z : ℝ) * G.maxValue σ z -
                  ∑ z : V, (G.prob x z : ℝ) * G.maxValue σ' z) := by
            simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            ring
          rw [hrew, hsum_prob, mul_one, ← h1, ← h2]
          dsimp only [d] at h4
          linarith
        have hterm_nonneg : ∀ z ∈ (Finset.univ : Finset V), 0 ≤ (G.prob x z : ℝ) * (M - d z) :=
          fun z _ => mul_nonneg (Rat.cast_nonneg.mpr (G.prob_nonneg x z)) (sub_nonneg.mpr (hleM z))
        have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero y
          (Finset.mem_univ y)
        have hdiff0 : M - d y = 0 := (mul_eq_zero.mp hy_zero).resolve_left (ne_of_gt hpy)
        change d y = M
        linarith
    have hzero : G.strategyValue σ τ' xA = 0 :=
      G.strategyValue_eq_zero_of_closed_no_sink σ τ' hA_noSink hA_closed xA hA_ne
    have hvA : G.maxValue σ xA ≤ 0 := (G.maxValue_le_strategyValue σ τ' xA).trans (le_of_eq hzero)
    have hvA' : 0 ≤ G.maxValue σ' xA := G.maxValue_nonneg σ' xA
    have h4 : d xA = M := hA_ne
    dsimp only [d] at h4
    linarith
  -- Step 2: Strict inequality since σ' differs from σ at some switched vertex.
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hex : ∃ x : V, ∃ (hx : G.kind x = .max), σ'.choose x hx ≠ σ.choose x hx := by
    by_contra hall
    push Not at hall
    exact hsw.1 (MaxStrategy.ext (funext fun x => funext fun hx => hall x hx))
  obtain ⟨x, hx, hne⟩ := hex
  have hlt : G.maxValue σ x < G.maxValue σ (σ'.choose x hx) :=
    (G.mem_improvementSet.mp (hsw.2.2 x hx hne)).2
  have h1 : G.maxValue σ' x = G.maxValue σ' (σ'.choose x hx) := G.maxValue_max σ' hx
  rw [← heq] at h1
  linarith

section Optimality

variable [DecidableEq V]

/-- **Proposition `prop:local_optimality` (`main.tex:226-232`, Condon 1990)**:
For any MAX strategy `σ` and a MIN best response `τ` to `σ`, `(σ, τ)` is optimal iff `v_σ`
satisfies the local optimality equations at all MAX and MIN vertices. -/
theorem isOptimalPair_iff_localOptimality {σ : MaxStrategy G} {τ : MinStrategy G}
    (hbr : G.IsBestResponseMin σ τ) :
    G.IsOptimalPair σ τ ↔
      (∀ x (hx : G.kind x = .max),
        G.maxValue σ x = (G.outNbrs x).sup' (G.outNbrs_nonempty_of_max hx) (G.maxValue σ)) ∧
      (∀ x (hx : G.kind x = .min),
        G.maxValue σ x = (G.outNbrs x).inf' (G.outNbrs_nonempty_of_min hx) (G.maxValue σ)) := by
  have hv : G.strategyValue σ τ = G.maxValue σ := G.strategyValue_eq_maxValue_of_bestResponse hbr
  constructor
  · intro hopt
    refine ⟨?_, fun x hx => G.maxValue_min σ hx⟩
    intro x hx
    refine le_antisymm ?_ ?_
    · rw [G.maxValue_max σ hx]
      exact Finset.le_sup' (G.maxValue σ) (σ.mem_outNbrs x hx)
    · refine Finset.sup'_le _ _ fun y hy => ?_
      by_contra hnot
      have hlt : G.maxValue σ x < G.maxValue σ y := lt_of_not_ge hnot
      let σ' : MaxStrategy G :=
        ⟨fun z hz => if z = x then y else σ.choose z hz,
         fun z hz => by
          by_cases hzx : z = x
          · subst hzx; simpa using hy
          · simp [hzx, σ.mem_outNbrs z hz]⟩
      have hsw : G.IsSwitch σ σ' := by
        refine ⟨?_, ?_, ?_⟩
        · intro heq
          have hcy : y = σ.choose x hx := by
            have := congrArg (fun s : MaxStrategy G => s.choose x hx) heq
            simpa [σ'] using this
          rw [hcy, ← G.maxValue_max σ hx] at hlt
          exact lt_irrefl _ hlt
        · intro z hz hnotS
          by_cases hzx : z = x
          · subst hzx
            exact absurd (G.mem_switchSet.mpr ⟨hz, y, hy, hlt⟩) hnotS
          · simp [σ', hzx]
        · intro z hz hne
          by_cases hzx : z = x
          · subst hzx
            simp only [σ', ↓reduceIte]
            exact G.mem_improvementSet.mpr ⟨hy, hlt⟩
          · simp [σ', hzx] at hne
      have hstrict := G.maxValue_lt_of_isSwitch hsw
      have h1 : G.maxValue σ' ≤ G.strategyValue σ' τ := G.maxValue_le_strategyValue σ' τ
      have h2 : G.strategyValue σ' τ ≤ G.strategyValue σ τ := hopt.2 σ'
      rw [hv] at h2
      exact not_lt_of_ge (h1.trans h2) hstrict
  · intro ⟨hmaxLoc, _⟩
    refine ⟨hbr, fun σ' => ?_⟩
    rw [hv]
    refine G.strategyValue_le_of_prefixed σ' τ (G.maxValue_nonneg σ) ?_
    intro x
    cases hkind : G.kind x with
    | sink => rw [G.strategyOp_sink σ' τ _ hkind, G.maxValue_sink σ hkind]
    | random => rw [G.strategyOp_random σ' τ _ hkind, ← G.maxValue_random σ hkind]
    | min =>
      have hfp := congrFun (G.strategyValue_fixedPoint σ τ) x
      rw [hv, G.strategyOp_min σ τ _ hkind] at hfp
      rw [G.strategyOp_min σ' τ _ hkind, hfp]
    | max =>
      rw [G.strategyOp_max σ' τ _ hkind, hmaxLoc x hkind]
      exact Finset.le_sup' (G.maxValue σ) (σ'.mem_outNbrs x hkind)

/-- **Corollary `coro:empty_set_optimal` (`main.tex:271-273`)**:
A positional MAX strategy `σ` is optimal iff its switch set `S_σ` is empty. -/
theorem isOptimalMax_iff_switchSet_eq_empty (σ : MaxStrategy G) :
    G.IsOptimalMax σ ↔ G.switchSet σ = ∅ := by
  obtain ⟨τ, hbr⟩ := G.exists_bestResponseMin σ
  constructor
  · rintro ⟨τ', hopt⟩
    have hloc := (G.isOptimalPair_iff_localOptimality hopt.1).mp hopt
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hxS
    obtain ⟨hx, y, hy, hlt⟩ := G.mem_switchSet.mp hxS
    have hsup := hloc.1 x hx
    have hle : G.maxValue σ y ≤ G.maxValue σ x := by
      rw [hsup]
      exact Finset.le_sup' (G.maxValue σ) hy
    linarith
  · intro hemp
    refine ⟨τ, (G.isOptimalPair_iff_localOptimality hbr).mpr ⟨?_, fun x hx => G.maxValue_min σ hx⟩⟩
    intro x hx
    refine le_antisymm ?_ ?_
    · rw [G.maxValue_max σ hx]
      exact Finset.le_sup' (G.maxValue σ) (σ.mem_outNbrs x hx)
    · refine Finset.sup'_le _ _ fun y hy => ?_
      by_contra hnot
      have hxS : x ∈ G.switchSet σ := G.mem_switchSet.mpr ⟨hx, y, hy, lt_of_not_ge hnot⟩
      rw [hemp] at hxS
      exact Finset.notMem_empty x hxS

/-- Every optimal MAX strategy maximizes `v_σ` over all MAX strategies. -/
theorem maxValue_le_of_isOptimalMax {σOpt : MaxStrategy G} (hopt : G.IsOptimalMax σOpt)
    (σ : MaxStrategy G) : G.maxValue σ ≤ G.maxValue σOpt := by
  obtain ⟨τOpt, hpair⟩ := hopt
  calc G.maxValue σ ≤ G.strategyValue σ τOpt := G.maxValue_le_strategyValue σ τOpt
    _ ≤ G.strategyValue σOpt τOpt := hpair.2 σ
    _ = G.maxValue σOpt := G.strategyValue_eq_maxValue_of_bestResponse hpair.1

/-- Uniqueness of the optimal value vector (`main.tex:224`). -/
theorem maxValue_eq_of_isOptimalMax {σ₁ σ₂ : MaxStrategy G}
    (h₁ : G.IsOptimalMax σ₁) (h₂ : G.IsOptimalMax σ₂) :
    G.maxValue σ₁ = G.maxValue σ₂ :=
  le_antisymm (G.maxValue_le_of_isOptimalMax h₂ σ₁) (G.maxValue_le_of_isOptimalMax h₁ σ₂)

/-- Existence of an optimal pair of positional strategies (`main.tex:224`). -/
theorem exists_optimalPair : ∃ (σ : MaxStrategy G) (τ : MinStrategy G), G.IsOptimalPair σ τ := by
  have hne : (Finset.univ : Finset (MaxStrategy G)).Nonempty := by
    obtain ⟨σ₀⟩ := (inferInstance : Nonempty (MaxStrategy G))
    exact ⟨σ₀, Finset.mem_univ σ₀⟩
  let score : MaxStrategy G → ℝ := fun σ => ∑ x : V, G.maxValue σ x
  obtain ⟨σOpt, _, hmax⟩ := Finset.exists_mem_eq_sup' hne score
  have hemp : G.switchSet σOpt = ∅ := by
    by_contra hneS
    have hsw := G.totalSwitch_isSwitch (Finset.nonempty_iff_ne_empty.mpr hneS)
    have hlt := G.maxValue_lt_of_isSwitch hsw
    obtain ⟨hle, y, hy⟩ := Pi.lt_def.mp hlt
    have hscore_lt : score σOpt < score (G.totalSwitch σOpt) :=
      Finset.sum_lt_sum (fun x _ => hle x) ⟨y, Finset.mem_univ y, hy⟩
    have hscore_le : score (G.totalSwitch σOpt) ≤ score σOpt := by
      rw [← hmax]
      exact Finset.le_sup' score (Finset.mem_univ _)
    linarith
  obtain ⟨τOpt, hpair⟩ := (G.isOptimalMax_iff_switchSet_eq_empty σOpt).mpr hemp
  exact ⟨σOpt, τOpt, hpair⟩

theorem exists_optimalMax : ∃ σ : MaxStrategy G, G.IsOptimalMax σ := by
  obtain ⟨σ, τ, hpair⟩ := G.exists_optimalPair
  exact ⟨σ, τ, hpair⟩

/-- A MAX strategy `σ` is optimal iff `v_{σ'} ≤ v_σ` for all MAX strategies `σ'`. -/
theorem isOptimalMax_iff_forall_maxValue_le (σ : MaxStrategy G) :
    G.IsOptimalMax σ ↔ ∀ σ' : MaxStrategy G, G.maxValue σ' ≤ G.maxValue σ := by
  constructor
  · exact fun h => G.maxValue_le_of_isOptimalMax h
  · intro hall
    rw [G.isOptimalMax_iff_switchSet_eq_empty]
    by_contra hne
    have hlt := G.maxValue_lt_of_isSwitch (G.totalSwitch_isSwitch
      (Finset.nonempty_iff_ne_empty.mpr hne))
    exact not_lt_of_ge (hall (G.totalSwitch σ)) hlt

end Optimality

end SwitchAndOptimality

/-! ### Subgame value and switch-set preservation -/

section SubgameFoundations

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SSG V)

/-- `v_{σ'}` in `G_{|T[σ]}` equals `v_{σ'}` in `G` whenever `σ'` agrees with `σ` on `T`
(`main.tex:374`). -/
theorem maxValue_fixVertices {T : Finset V} {σ σ' : MaxStrategy G}
    (hagree : G.AgreesOn T σ' σ) :
    (G.fixVertices T σ).maxValue (G.restrictMaxStrategy T σ σ') = G.maxValue σ' := by
  obtain ⟨τ, hbr⟩ := G.exists_bestResponseMin σ'
  have hbrSub : (G.fixVertices T σ).IsBestResponseMin (G.restrictMaxStrategy T σ σ')
      (G.toSubgameMinStrategy T σ τ) := by
    intro τsub
    rw [G.strategyValue_fixVertices hagree τ]
    have hτ' : τsub = G.toSubgameMinStrategy T σ (G.ofSubgameMinStrategy T σ τsub) :=
      (G.toSubgame_ofSubgameMinStrategy T σ τsub).symm
    rw [hτ', G.strategyValue_fixVertices hagree]
    exact hbr _
  rw [← (G.fixVertices T σ).strategyValue_eq_maxValue_of_bestResponse hbrSub,
    G.strategyValue_fixVertices hagree τ, G.strategyValue_eq_maxValue_of_bestResponse hbr]

/-- The switch set of `σ'` in `G_{|T[σ]}` is `S_{σ'} \ T` whenever `σ'` agrees with `σ` on `T`. -/
theorem switchSet_fixVertices {T : Finset V} {σ σ' : MaxStrategy G}
    (hagree : G.AgreesOn T σ' σ) :
    (G.fixVertices T σ).switchSet (G.restrictMaxStrategy T σ σ') = G.switchSet σ' \ T := by
  ext x
  rw [Finset.mem_sdiff, (G.fixVertices T σ).mem_switchSet, G.mem_switchSet,
    G.fixVertices_kind_eq_max_iff, G.maxValue_fixVertices hagree]
  constructor
  · rintro ⟨⟨hxT, hmax⟩, y, hy, hlt⟩
    rw [G.fixVertices_outNbrs_of_max T σ
      ((G.fixVertices_kind_eq_max_iff T σ x).mpr ⟨hxT, hmax⟩)] at hy
    exact ⟨⟨hmax, y, hy, hlt⟩, hxT⟩
  · rintro ⟨⟨hmax, y, hy, hlt⟩, hxT⟩
    have hmax' : (G.fixVertices T σ).kind x = .max :=
      (G.fixVertices_kind_eq_max_iff T σ x).mpr ⟨hxT, hmax⟩
    refine ⟨⟨hxT, hmax⟩, y, ?_, hlt⟩
    rwa [G.fixVertices_outNbrs_of_max T σ hmax']

/-- A strategy `σ'` agreeing with `σ` on `T` is optimal in `G_{|T[σ]}` iff `S_{σ'} ⊆ T`. -/
theorem isOptimalMax_fixVertices_iff {T : Finset V} {σ σ' : MaxStrategy G}
    (hagree : G.AgreesOn T σ' σ) :
    (G.fixVertices T σ).IsOptimalMax (G.restrictMaxStrategy T σ σ') ↔ G.switchSet σ' ⊆ T := by
  rw [(G.fixVertices T σ).isOptimalMax_iff_switchSet_eq_empty,
    G.switchSet_fixVertices hagree, Finset.sdiff_eq_empty_iff_subset]

/-- If `σ'` agrees with `σ` on `T` and is optimal in `G_{|T[σ]}`, then `v_{σ''} ≤ v_{σ'}` for
every `σ''` agreeing with `σ` on `T`. -/
theorem maxValue_le_of_isOptimalMax_fixVertices {T : Finset V} {σ σ' σ'' : MaxStrategy G}
    (hagree' : G.AgreesOn T σ' σ) (hagree'' : G.AgreesOn T σ'' σ)
    (hopt : (G.fixVertices T σ).IsOptimalMax (G.restrictMaxStrategy T σ σ')) :
    G.maxValue σ'' ≤ G.maxValue σ' := by
  rw [← G.maxValue_fixVertices hagree'', ← G.maxValue_fixVertices hagree']
  exact (G.fixVertices T σ).maxValue_le_of_isOptimalMax hopt _

end SubgameFoundations

end SSG

end Papers.arxiv_2110_01030
