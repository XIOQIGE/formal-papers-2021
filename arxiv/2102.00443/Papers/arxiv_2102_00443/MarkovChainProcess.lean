module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00443.MarkovChain
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import TauCeti.Probability.Kernel.Matrix.Basic
public import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Process.MarkovChain

/-!
# Infinite-Horizon Markov Chain Process for Pattern Avoidance

Formalizes the infinite-horizon discrete-time Markov chain `Z(n)` driven by an i.i.d. uniform
sequence `(X(n))_{n ∈ ℕ}` on `Fin k` and the dominating pure birth process `Z̃(n)` from
Section 3 (`\label{kn-sec}`, lines 449--512) of `main.tex`
(`arXiv:2102.00443`) under standard Lean axioms.

## Main declarations

- `automatonTransitionMatrix_isStochasticMatrix`, `automatonTransitionKernel`,
  `automatonTransitionKernel_def`, `isMarkovKernel_automatonTransitionKernel`.
- `uniformSeqMeasure`, `uniformSeqMeasure_def`, `isProbabilityMeasure_uniformSeqMeasure`,
  `automatonChain`, `automatonChain_def`, `automatonChain_zero`, `automatonChain_succ`,
  `measurable_automatonChain`, `stronglyMeasurable_automatonChain`.
- `prefixLaw_automatonChain_singleton`, `hasLaw_automatonChain_markovChainLaw`,
  `isMarkovChain_automatonChain`, `uniformSeqMeasure_automatonChain_eq_pow_transition`,
  `uniformSeqMeasure_avoid_eq_sum_pow_transition`.
- `pureBirthStepPMF`, `pureBirthStepPMF_def`, `pureBirthKernel`, `pureBirthKernel_def`,
  `isMarkovKernel_pureBirthKernel`, `pureBirthKernel_apply_singleton`, `pureBirthChain`,
  `pureBirthChain_def`, `pureBirthChain_zero`, `pureBirthChain_succ`, `measurable_pureBirthChain`,
  `stronglyMeasurable_pureBirthChain`, `pureBirthChain_step_prob`,
  `pureBirthChain_stay_prob`, `prefixLaw_pureBirthChain_singleton`,
  `hasLaw_pureBirthChain_markovChainLaw`, `isMarkovChain_pureBirthChain`,
  `uniformSeqMeasure_pureBirthChain_le_eq_triangularBinomBound`,
  `uniformSeqMeasure_avoid_le_pureBirthChain`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`) Section 3
(`\label{kn-sec}`, lines 449--512).

## Formalization notes

Line 497 (`main.tex:497`) writes `i ∈ ℕ` in the pure birth transition formula
`P(Z̃(n+1) = i | Z̃(n) = i) = 1 - P(Z̃(n+1) = i+1 | Z̃(n) = i) = (d - 1) / k`, where
`i ∈ ℕ₀` (Lean's `ℕ`) is needed since the process starts from `Z̃(0) = 0`.
-/

public section

namespace Papers.arxiv_2102_00443

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

section PatternStateInstances

variable {α : Type*} [LinearOrder α]

/-- Nonemptiness of the finite automaton state space `PatternState v k`, witnessed by
`emptyState v k`. -/
instance instNonemptyPatternState (v : List α) (k : ℕ) : Nonempty (PatternState v k) :=
  ⟨emptyState v k⟩

/-- Discrete measurable space on the finite automaton state space `PatternState v k`. -/
instance instMeasurableSpacePatternState (v : List α) (k : ℕ) :
    MeasurableSpace (PatternState v k) := ⊤

/-- Discrete measurability on `PatternState v k`. -/
instance instDiscreteMeasurableSpacePatternState (v : List α) (k : ℕ) :
    DiscreteMeasurableSpace (PatternState v k) :=
  ⟨fun _ ↦ trivial⟩

/-- Discrete topology on the finite automaton state space `PatternState v k`. -/
instance instTopologicalSpacePatternState (v : List α) (k : ℕ) :
    TopologicalSpace (PatternState v k) := ⊥

/-- Discrete topology witness on `PatternState v k`. -/
instance instDiscreteTopologyPatternState (v : List α) (k : ℕ) :
    DiscreteTopology (PatternState v k) :=
  ⟨rfl⟩

end PatternStateInstances

section TransitionKernel

variable {α : Type*} [LinearOrder α]

/-- For `1 ≤ k`, `automatonTransitionMatrix v k` is a row-stochastic matrix. -/
theorem automatonTransitionMatrix_isStochasticMatrix {v : List α} {k : ℕ} (hk : 1 ≤ k) :
    ProbabilityTheory.IsStochasticMatrix (automatonTransitionMatrix v k) :=
  (ProbabilityTheory.isStochasticMatrix_iff _).mpr
    ⟨automatonTransitionMatrix_nonneg v k, automatonTransitionMatrix_row_sum hk⟩

/-- For `1 ≤ k`, the `ℝ≥0`-valued row-stochastic matrix corresponding to
`automatonTransitionMatrix v k`. -/
@[expose]
noncomputable def automatonTransitionMatrix_rowStochastic (v : List α) (k : ℕ) (hk : 1 ≤ k) :
    Matrix.rowStochastic ℝ≥0 (PatternState v k) :=
  ⟨Matrix.of fun ξ η ↦ (automatonTransitionMatrix v k ξ η).toNNReal,
    Matrix.mem_rowStochastic.mpr ⟨fun _ _ ↦ zero_le, by
      ext ξ
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one,
        NNReal.coe_sum, NNReal.coe_one]
      have hsum :
          ∑ η : PatternState v k, ((automatonTransitionMatrix v k ξ η).toNNReal : ℝ) =
            ∑ η : PatternState v k, automatonTransitionMatrix v k ξ η :=
        Finset.sum_congr rfl fun η _ ↦
          Real.coe_toNNReal _ (automatonTransitionMatrix_nonneg v k ξ η)
      rw [hsum, automatonTransitionMatrix_row_sum hk ξ]⟩⟩

/-- Entrywise evaluation of `automatonTransitionMatrix_rowStochastic`. -/
@[simp, grind =]
theorem automatonTransitionMatrix_rowStochastic_apply (v : List α) (k : ℕ) (hk : 1 ≤ k)
    (ξ η : PatternState v k) :
    (automatonTransitionMatrix_rowStochastic v k hk :
        Matrix (PatternState v k) (PatternState v k) ℝ≥0) ξ η =
      (automatonTransitionMatrix v k ξ η).toNNReal :=
  rfl

/-- Markov transition kernel on `PatternState v k` associated with `automatonTransitionMatrix v k`.
-/
@[expose]
noncomputable def automatonTransitionKernel (v : List α) (k : ℕ) :
    ProbabilityTheory.Kernel (PatternState v k) (PatternState v k) :=
  if hk : 1 ≤ k then
    Matrix.rowStochastic.toKernel (automatonTransitionMatrix_rowStochastic v k hk)
  else 0

/-- Definitional unfolding of `automatonTransitionKernel`. -/
theorem automatonTransitionKernel_def (v : List α) (k : ℕ) :
    automatonTransitionKernel v k =
      if hk : 1 ≤ k then
        Matrix.rowStochastic.toKernel (automatonTransitionMatrix_rowStochastic v k hk)
      else 0 :=
  rfl

/-- Singleton evaluation of `automatonTransitionKernel`. -/
@[simp, grind =]
theorem automatonTransitionKernel_apply_singleton (v : List α) (k : ℕ)
    (ξ η : PatternState v k) :
    automatonTransitionKernel v k ξ {η} = ENNReal.ofReal (automatonTransitionMatrix v k ξ η) := by
  rw [automatonTransitionKernel_def]
  split_ifs with hk
  · rw [Matrix.rowStochastic.toKernel_apply_singleton,
      automatonTransitionMatrix_rowStochastic_apply]
    rfl
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [automatonTransitionMatrix_apply]

/-- For `1 ≤ k`, `automatonTransitionKernel v k` is a Markov kernel. -/
theorem isMarkovKernel_automatonTransitionKernel {v : List α} {k : ℕ} (hk : 1 ≤ k) :
    ProbabilityTheory.IsMarkovKernel (automatonTransitionKernel v k) := by
  simp only [automatonTransitionKernel_def, hk, ↓reduceDIte]
  infer_instance

end TransitionKernel

section InfiniteHorizonChain

/-- Product probability measure of an i.i.d. uniform sequence `(X(n))_{n ∈ ℕ}` on `Fin k`
for `1 ≤ k`. -/
@[expose]
noncomputable def uniformSeqMeasure (k : ℕ) : MeasureTheory.Measure (ℕ → Fin k) :=
  MeasureTheory.Measure.infinitePi
    (fun _ : ℕ ↦ MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k)))

/-- Definitional unfolding of `uniformSeqMeasure`. -/
theorem uniformSeqMeasure_def (k : ℕ) :
    uniformSeqMeasure k =
      MeasureTheory.Measure.infinitePi
        (fun _ : ℕ ↦ MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k))) :=
  rfl

private lemma isProb_uniformFin {k : ℕ} (hk : 1 ≤ k) :
    ∀ _ : ℕ,
      MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k))) := fun _ ↦ by
  refine ⟨?_⟩
  rw [MeasureTheory.Measure.uniformOfFinset_apply]
  have hk0 : ((Finset.univ : Finset (Fin k)).card : ℝ≥0∞) ≠ 0 := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hfilter : ∀ (dec : DecidablePred (fun x : Fin k ↦ x ∈ (Set.univ : Set (Fin k)))),
      @Finset.filter _ _ dec Finset.univ = Finset.univ := fun _ ↦ by
    ext x; simp
  rw [hfilter, ENNReal.div_self hk0 (ENNReal.natCast_ne_top _)]

private lemma infinitePi_range_fin {k n : ℕ} (hk : 1 ≤ k) (t : ℕ → Set (Fin k)) :
    uniformSeqMeasure k (Set.pi (Finset.range n) t) =
      ∏ i : Fin n,
        MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k)) (t i.1) := by
  rw [uniformSeqMeasure_def,
    MeasureTheory.Measure.infinitePi_pi (hμ := isProb_uniformFin hk) _
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  exact Finset.prod_bij (fun j hj ↦ (⟨j, Finset.mem_range.mp hj⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.eta i i.2⟩)
    (fun _ _ ↦ rfl)

/-- For `1 ≤ k`, `uniformSeqMeasure k` is a probability measure on `ℕ → Fin k`. -/
theorem isProbabilityMeasure_uniformSeqMeasure (k : ℕ) (hk : 1 ≤ k) :
    MeasureTheory.IsProbabilityMeasure (uniformSeqMeasure k) := by
  let _ := isProb_uniformFin hk
  rw [uniformSeqMeasure_def]
  infer_instance

variable {α : Type*} [LinearOrder α]

/-- Automaton state process `Z(n)` driven by the sequence `ω : ℕ → Fin k` at time `n : ℕ`. -/
@[expose]
def automatonChain (v : List α) (k : ℕ) (n : ℕ) (ω : ℕ → Fin k) : PatternState v k :=
  runAvoidanceAutomaton v k (List.ofFn fun i : Fin n ↦ ω i)

/-- Definitional unfolding of `automatonChain`. -/
theorem automatonChain_def (v : List α) (k : ℕ) (n : ℕ) (ω : ℕ → Fin k) :
    automatonChain v k n ω = runAvoidanceAutomaton v k (List.ofFn fun i : Fin n ↦ ω i) :=
  rfl

/-- At time `0`, `automatonChain` starts in `emptyState v k`. -/
@[simp, grind =]
theorem automatonChain_zero (v : List α) (k : ℕ) (ω : ℕ → Fin k) :
    automatonChain v k 0 ω = emptyState v k := by
  simp [automatonChain_def]

/-- One-step recursion `Z(n + 1) = patternStep v k (Z(n)) (ω n)`. -/
@[simp, grind =]
theorem automatonChain_succ (v : List α) (k : ℕ) (n : ℕ) (ω : ℕ → Fin k) :
    automatonChain v k (n + 1) ω = patternStep v k (automatonChain v k n ω) (ω n) := by
  rw [automatonChain_def, automatonChain_def, List.ofFn_succ', List.concat_eq_append,
    runAvoidanceAutomaton_snoc]
  rfl

/-- At every time `n`, `automatonChain v k n` is measurable on `ℕ → Fin k`. -/
theorem measurable_automatonChain (v : List α) (k : ℕ) (n : ℕ) :
    Measurable (automatonChain v k n) := by
  have hpref : Measurable (fun ω : ℕ → Fin k ↦ fun i : Fin n ↦ ω i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hfin : Measurable (fun x : Fin n → Fin k ↦ runAvoidanceAutomaton v k (List.ofFn x)) :=
    .of_discrete
  exact hfin.comp hpref

/-- At every time `n`, `automatonChain v k n` is strongly measurable. -/
theorem stronglyMeasurable_automatonChain (v : List α) (k : ℕ) (n : ℕ) :
    MeasureTheory.StronglyMeasurable (automatonChain v k n) :=
  (measurable_automatonChain v k n).stronglyMeasurable

private lemma uniformOfFinset_step_eq_kernel {v : List α} {k : ℕ} (hk : 1 ≤ k)
    (ξ η : PatternState v k) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k))
        {a : Fin k | patternStep v k ξ a = η} =
      automatonTransitionKernel v k ξ {η} := by
  rw [MeasureTheory.Measure.uniformOfFinset_apply, automatonTransitionKernel_apply_singleton,
    automatonTransitionMatrix_apply, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hk),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Finset.card_univ, Fintype.card_fin,
    automatonCountMatrix_apply]
  congr 3
  ext a
  simp

/-- Finite-prefix singleton probability formula for `automatonChain v k` under
`uniformSeqMeasure k`. -/
theorem prefixLaw_automatonChain_singleton {v : List α} {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (w : Fin (n + 1) → PatternState v k) :
    TauCeti.Probability.prefixLaw (uniformSeqMeasure k) (automatonChain v k) (n + 1) {w} =
      MeasureTheory.Measure.dirac (emptyState v k) {w 0} *
        ∏ i : Fin n, automatonTransitionKernel v k (w i.castSucc) {w i.succ} := by
  have := isProbabilityMeasure_uniformSeqMeasure k hk
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
    (fun i ↦ (measurable_automatonChain v k i).aemeasurable)]
  by_cases h0 : w 0 = emptyState v k
  · have hdir : MeasureTheory.Measure.dirac (emptyState v k) {w 0} = 1 := by
      rw [h0, MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _)]
      simp
    rw [hdir, one_mul]
    let t : ℕ → Set (Fin k) := fun j ↦
      if hj : j < n then
        {a : Fin k | patternStep v k (w ⟨j, by omega⟩) a = w ⟨j + 1, by omega⟩}
      else Set.univ
    have hset : {ω : ℕ → Fin k | ∀ i : Fin (n + 1), automatonChain v k i ω = w i} =
        Set.pi (Finset.range n) t := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro h j hj
        simp only [t, hj, ↓reduceDIte, Set.mem_ofPred_eq]
        have h1 := h ⟨j, by omega⟩
        have h2 := h ⟨j + 1, by omega⟩
        dsimp only at h1 h2
        rw [← h1, ← h2, automatonChain_succ]
      · intro h i
        rcases i with ⟨m, hm⟩
        induction m with
        | zero => simp [h0]
        | succ m ih =>
          have hm' : m < n := by omega
          have hstep := h m hm'
          simp only [t, hm', ↓reduceDIte, Set.mem_ofPred_eq] at hstep
          rw [automatonChain_succ, ih (by omega), hstep]
    rw [hset, infinitePi_range_fin hk t]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [t, i.2, ↓reduceDIte]
    exact uniformOfFinset_step_eq_kernel hk (w i.castSucc) (w i.succ)
  · have hemp : {ω : ℕ → Fin k | ∀ i : Fin (n + 1), automatonChain v k i ω = w i} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      intro h
      exact h0 (by simpa using (h 0).symm)
    have hdir : MeasureTheory.Measure.dirac (emptyState v k) {w 0} = 0 := by
      rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [Ne.symm h0])]
    rw [hemp, measure_empty, hdir, zero_mul]

/-- The process `(automatonChain v k n)_{n ∈ ℕ}` under `uniformSeqMeasure k` has law
`markovChainLaw (Measure.dirac (emptyState v k)) (automatonTransitionKernel v k)`. -/
theorem hasLaw_automatonChain_markovChainLaw {v : List α} {k : ℕ} (hk : 1 ≤ k) :
    let _ := isMarkovKernel_automatonTransitionKernel (v := v) hk
    ProbabilityTheory.HasLaw (fun ω n ↦ automatonChain v k n ω)
      (TauCeti.Probability.markovChainLaw
        (MeasureTheory.Measure.dirac (emptyState v k)) (automatonTransitionKernel v k))
      (uniformSeqMeasure k) := by
  let _ := isMarkovKernel_automatonTransitionKernel (v := v) hk
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (MeasureTheory.Measure.dirac (emptyState v k)) (automatonTransitionKernel v k)
    (fun n ↦ (measurable_automatonChain v k n).aemeasurable)]
  exact prefixLaw_automatonChain_singleton hk

/-- For `1 ≤ k`, `automatonChain v k` is a Markov chain with transition kernel
`automatonTransitionKernel v k` relative to its natural filtration under `uniformSeqMeasure k`.
-/
theorem isMarkovChain_automatonChain {v : List α} {k : ℕ} (hk : 1 ≤ k) :
    let _ := isMarkovKernel_automatonTransitionKernel (v := v) hk
    TauCeti.Probability.IsMarkovChain
      (MeasureTheory.Filtration.natural (automatonChain v k)
        (stronglyMeasurable_automatonChain v k))
      (automatonChain v k) (automatonTransitionKernel v k) (uniformSeqMeasure k) := by
  let _ := isMarkovKernel_automatonTransitionKernel (v := v) hk
  have := isProbabilityMeasure_uniformSeqMeasure k hk
  exact ((TauCeti.Probability.hasLaw_markovChainLaw_iff_isMarkovChain_natural
    (MeasureTheory.Measure.dirac (emptyState v k))
    (stronglyMeasurable_automatonChain v k)).mp (hasLaw_automatonChain_markovChainLaw hk)).2

private lemma coe_pow_automatonTransitionMatrix_rowStochastic {v : List α} {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) (ξ η : PatternState v k) :
    (((automatonTransitionMatrix_rowStochastic v k hk ^ n :
        Matrix.rowStochastic ℝ≥0 (PatternState v k)) :
        Matrix (PatternState v k) (PatternState v k) ℝ≥0) ξ η : ℝ) =
      (automatonTransitionMatrix v k ^ n) ξ η := by
  induction n generalizing ξ with
  | zero =>
    simp only [pow_zero, OneMemClass.coe_one, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ', Submonoid.coe_mul, Matrix.mul_apply, pow_succ', Matrix.mul_apply,
      NNReal.coe_sum]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [NNReal.coe_mul, automatonTransitionMatrix_rowStochastic_apply,
      Real.coe_toNNReal _ (automatonTransitionMatrix_nonneg v k ξ ζ), ih ζ]

/-- Under `uniformSeqMeasure k`, the probability that the chain visits `η` at time `n` equals
`(automatonTransitionMatrix v k ^ n) (emptyState v k) η`. -/
theorem uniformSeqMeasure_automatonChain_eq_pow_transition {v : List α} {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (η : PatternState v k) :
    (uniformSeqMeasure k).real {ω | automatonChain v k n ω = η} =
      (automatonTransitionMatrix v k ^ n) (emptyState v k) η := by
  let _ := isMarkovKernel_automatonTransitionKernel (v := v) hk
  have hlaw := ProbabilityTheory.HasLaw.eval_markovChainLaw
    (MeasureTheory.Measure.dirac (emptyState v k)) (automatonTransitionKernel v k)
    (hasLaw_automatonChain_markovChainLaw (v := v) hk) n
  have hker : automatonTransitionKernel v k =
      Matrix.rowStochastic.toKernel (automatonTransitionMatrix_rowStochastic v k hk) := by
    simp only [automatonTransitionKernel_def, hk, ↓reduceDIte]
  rw [MeasureTheory.Measure.real_def, hlaw.measure_eq (p := (· = η)) (measurableSet_singleton η),
    Set.ofPred_eq_eq_singleton,
    MeasureTheory.Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _) (emptyState v k),
    hker, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    coe_pow_automatonTransitionMatrix_rowStochastic hk n]

/-- Under `uniformSeqMeasure k`, the probability that the chain remains in `avoidStates v k`
at time `n` equals the `n`-step row sum of `automatonTransitionMatrix v k` over `avoidStates v k`.
-/
theorem uniformSeqMeasure_avoid_eq_sum_pow_transition {v : List α} {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (uniformSeqMeasure k).real {ω | automatonChain v k n ω ∈ avoidStates v k} =
      ∑ η ∈ avoidStates v k, (automatonTransitionMatrix v k ^ n) (emptyState v k) η := by
  have := isProbabilityMeasure_uniformSeqMeasure k hk
  have hset : {ω : ℕ → Fin k | automatonChain v k n ω ∈ avoidStates v k} =
      ⋃ η ∈ avoidStates v k, {ω : ℕ → Fin k | automatonChain v k n ω = η} := by
    ext ω; simp
  have hdisj : (avoidStates v k : Set (PatternState v k)).PairwiseDisjoint
      (fun η ↦ {ω : ℕ → Fin k | automatonChain v k n ω = η}) := by
    intro ξ _ η _ hne
    change Disjoint _ _
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hset, MeasureTheory.measureReal_biUnion_finset hdisj
    (fun η _ ↦ measurable_automatonChain v k n (measurableSet_singleton η))]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  exact uniformSeqMeasure_automatonChain_eq_pow_transition hk n η

end InfiniteHorizonChain

section PureBirthProcess

/-- Two-point transition probability mass function on `ℕ` from state `i` for the pure birth
process `Z̃(n)` (`main.tex:494-497`): when `1 ≤ d ∧ d ≤ k`, stays at `i` with probability
`(d - 1) / k` and advances to `i + 1` with probability `(k - d + 1) / k`. -/
@[expose]
noncomputable def pureBirthStepPMF (d k i : ℕ) : PMF ℕ :=
  (PMF.ofFintype
    (fun b : Bool ↦
      if b then
        if 1 ≤ d ∧ d ≤ k then
          ENNReal.ofReal (((k - d + 1 : ℕ) : ℝ) / (k : ℝ))
        else 0
      else
        if 1 ≤ d ∧ d ≤ k then
          ENNReal.ofReal (((d - 1 : ℕ) : ℝ) / (k : ℝ))
        else 1)
    (by
      by_cases hdk : 1 ≤ d ∧ d ≤ k
      · simp only [hdk, and_self, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsum : (((k - d + 1 : ℕ) : ℝ) / (k : ℝ)) + (((d - 1 : ℕ) : ℝ) / (k : ℝ)) = 1 := by
          rw [← add_div, ← Nat.cast_add, show k - d + 1 + (d - 1) = k by omega,
            div_self hk_pos.ne']
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), hsum, ENNReal.ofReal_one]
      · simp [hdk])).map fun b ↦ if b then i + 1 else i

/-- Definitional unfolding of `pureBirthStepPMF`. -/
theorem pureBirthStepPMF_def (d k i : ℕ) :
    pureBirthStepPMF d k i =
      (PMF.ofFintype
        (fun b : Bool ↦
          if b then
            if 1 ≤ d ∧ d ≤ k then
              ENNReal.ofReal (((k - d + 1 : ℕ) : ℝ) / (k : ℝ))
            else 0
          else
            if 1 ≤ d ∧ d ≤ k then
              ENNReal.ofReal (((d - 1 : ℕ) : ℝ) / (k : ℝ))
            else 1)
        (by
          by_cases hdk : 1 ≤ d ∧ d ≤ k
          · simp only [hdk, and_self, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsum :
                (((k - d + 1 : ℕ) : ℝ) / (k : ℝ)) + (((d - 1 : ℕ) : ℝ) / (k : ℝ)) = 1 := by
              rw [← add_div, ← Nat.cast_add, show k - d + 1 + (d - 1) = k by omega,
                div_self hk_pos.ne']
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), hsum, ENNReal.ofReal_one]
          · simp [hdk])).map fun b ↦ if b then i + 1 else i :=
  rfl

/-- Markov transition kernel on `ℕ` for the pure birth process `Z̃(n)` (`main.tex:494-497`). -/
@[expose]
noncomputable def pureBirthKernel (d k : ℕ) : ProbabilityTheory.Kernel ℕ ℕ :=
  ProbabilityTheory.Kernel.ofPMF (pureBirthStepPMF d k)

/-- Definitional unfolding of `pureBirthKernel`. -/
theorem pureBirthKernel_def (d k : ℕ) :
    pureBirthKernel d k = ProbabilityTheory.Kernel.ofPMF (pureBirthStepPMF d k) :=
  rfl

/-- `pureBirthKernel d k` is a Markov kernel for all `d, k : ℕ`. -/
theorem isMarkovKernel_pureBirthKernel (d k : ℕ) :
    ProbabilityTheory.IsMarkovKernel (pureBirthKernel d k) := by
  rw [pureBirthKernel_def]
  infer_instance

/-- Singleton evaluation of `pureBirthKernel d k` under `1 ≤ d` and `d ≤ k`. -/
@[simp, grind =]
theorem pureBirthKernel_apply_singleton {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (i j : ℕ) :
    pureBirthKernel d k i {j} =
      if j = i + 1 then ENNReal.ofReal (((k - d + 1 : ℕ) : ℝ) / (k : ℝ))
      else if j = i then ENNReal.ofReal (((d - 1 : ℕ) : ℝ) / (k : ℝ))
      else 0 := by
  rw [pureBirthKernel_def, ProbabilityTheory.Kernel.ofPMF_apply_singleton, pureBirthStepPMF_def,
    PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, hd, hdk, and_self, ↓reduceIte]
  by_cases h1 : j = i + 1
  · simp [h1]
  · by_cases h2 : j = i
    · simp [h2]
    · simp [h1, h2]

/-- Pure birth process `Z̃(n)` on `(ℕ → Fin k, uniformSeqMeasure k)` (`main.tex:493-498`),
realized as the count of indices `m < n` where `d - 1 ≤ (ω m).val`. -/
@[expose]
def pureBirthChain (d k n : ℕ) (ω : ℕ → Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ d - 1 ≤ (ω i).val).card

/-- Definitional unfolding of `pureBirthChain`. -/
theorem pureBirthChain_def (d k n : ℕ) (ω : ℕ → Fin k) :
    pureBirthChain d k n ω = (Finset.univ.filter fun i : Fin n ↦ d - 1 ≤ (ω i).val).card :=
  rfl

/-- At time `0`, `pureBirthChain` starts at `0` (`Z̃(0) = 0`). -/
@[simp, grind =]
theorem pureBirthChain_zero (d k : ℕ) (ω : ℕ → Fin k) :
    pureBirthChain d k 0 ω = 0 := by
  simp [pureBirthChain_def]

/-- One-step recursion `Z̃(n + 1) = Z̃(n) + 1_{d - 1 ≤ ω(n)}`. -/
@[simp, grind =]
theorem pureBirthChain_succ (d k n : ℕ) (ω : ℕ → Fin k) :
    pureBirthChain d k (n + 1) ω =
      pureBirthChain d k n ω + if d - 1 ≤ (ω n).val then 1 else 0 := by
  rw [pureBirthChain_def, pureBirthChain_def]
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin n ↦ d - 1 ≤ (ω i.1).val).image Fin.castSucc)
      (if d - 1 ≤ (ω n).val then {Fin.last n} else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, _, rfl⟩
    split_ifs <;> simp [Fin.ext_iff, Nat.ne_of_lt i.2]
  have hunion : (Finset.univ.filter fun i : Fin (n + 1) ↦ d - 1 ≤ (ω i.1).val) =
      ((Finset.univ.filter fun i : Fin n ↦ d - 1 ≤ (ω i.1).val).image Fin.castSucc) ∪
        (if d - 1 ≤ (ω n).val then {Fin.last n} else ∅) := by
    ext x
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Fin.val_last]
      by_cases h : d - 1 ≤ (ω n).val
      · simp [h]
      · simp [h, Fin.castSucc_ne_last]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Fin.val_castSucc]
      have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      split_ifs with h
      · simp only [Finset.mem_singleton, hne, or_false]
        exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hij⟩ ↦ by
          have := Fin.castSucc_injective n hij; simpa [this] using hj⟩
      · simp only [Finset.notMem_empty, or_false]
        exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hij⟩ ↦ by
          have := Fin.castSucc_injective n hij; simpa [this] using hj⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
  split_ifs <;> simp

/-- At every time `n`, `pureBirthChain d k n` is measurable on `ℕ → Fin k`. -/
theorem measurable_pureBirthChain (d k n : ℕ) :
    Measurable (pureBirthChain d k n) := by
  have hpref : Measurable (fun ω : ℕ → Fin k ↦ fun i : Fin n ↦ ω i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hfin : Measurable
      (fun x : Fin n → Fin k ↦ (Finset.univ.filter fun i : Fin n ↦ d - 1 ≤ (x i).val).card) :=
    .of_discrete
  exact hfin.comp hpref

/-- At every time `n`, `pureBirthChain d k n` is strongly measurable. -/
theorem stronglyMeasurable_pureBirthChain (d k n : ℕ) :
    MeasureTheory.StronglyMeasurable (pureBirthChain d k n) :=
  (measurable_pureBirthChain d k n).stronglyMeasurable

private lemma uniformOfFinset_ge_sub_one {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k))
        {a : Fin k | d - 1 ≤ a.val} =
      ENNReal.ofReal (((k - d + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  rw [MeasureTheory.Measure.uniformOfFinset_apply, Finset.card_univ, Fintype.card_fin]
  have hfilt : ∀ (dec : DecidablePred (fun x : Fin k ↦ x ∈ {a : Fin k | d - 1 ≤ a.val})),
      @Finset.filter _ _ dec Finset.univ = Finset.Ici ⟨d - 1, by omega⟩ := fun _ ↦ by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_Ici,
      Fin.le_def]
  rw [hfilt, Fin.card_Ici, show k - (d - 1) = k - d + 1 by omega,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega)), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

private lemma uniformOfFinset_lt_sub_one {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k))
        {a : Fin k | ¬ d - 1 ≤ a.val} =
      ENNReal.ofReal (((d - 1 : ℕ) : ℝ) / (k : ℝ)) := by
  rw [MeasureTheory.Measure.uniformOfFinset_apply, Finset.card_univ, Fintype.card_fin]
  have hfilt : ∀ (dec : DecidablePred (fun x : Fin k ↦ x ∈ {a : Fin k | ¬ d - 1 ≤ a.val})),
      @Finset.filter _ _ dec Finset.univ = Finset.Iio ⟨d - 1, by omega⟩ := fun _ ↦ by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_Iio,
      Fin.lt_def]
    omega
  rw [hfilt, Fin.card_Iio, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private lemma uniformOfFinset_pureBirth_step_eq_kernel {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    (i j : ℕ) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k))
        {a : Fin k | i + (if d - 1 ≤ a.val then 1 else 0) = j} =
      pureBirthKernel d k i {j} := by
  rw [pureBirthKernel_apply_singleton hd hdk]
  by_cases h1 : j = i + 1
  · have hset : {a : Fin k | i + (if d - 1 ≤ a.val then 1 else 0) = j} =
        {a : Fin k | d - 1 ≤ a.val} := by
      ext a; simp only [Set.mem_ofPred_eq, h1]; split_ifs with ha <;> simp [ha]
    rw [hset, uniformOfFinset_ge_sub_one hd hdk, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · by_cases h2 : j = i
    · have hset : {a : Fin k | i + (if d - 1 ≤ a.val then 1 else 0) = j} =
          {a : Fin k | ¬ d - 1 ≤ a.val} := by
        ext a; simp only [Set.mem_ofPred_eq, h2]; split_ifs with ha <;> simp [ha]
      rw [hset, uniformOfFinset_lt_sub_one hd hdk, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
    · have hset : {a : Fin k | i + (if d - 1 ≤ a.val then 1 else 0) = j} = ∅ := by
        ext a; simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
        split_ifs <;> omega
      rw [hset, measure_empty, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

/-- At every step `n`, `pureBirthChain` increments by `1` with probability `(k - d + 1) / k`. -/
theorem pureBirthChain_step_prob {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (n : ℕ) :
    (uniformSeqMeasure k).real
        {ω | pureBirthChain d k (n + 1) ω = pureBirthChain d k n ω + 1} =
      ((k - d + 1 : ℕ) : ℝ) / (k : ℝ) := by
  have hk : 1 ≤ k := hd.trans hdk
  have hset : {ω : ℕ → Fin k | pureBirthChain d k (n + 1) ω = pureBirthChain d k n ω + 1} =
      Set.pi ({n} : Finset ℕ) (fun _ ↦ {a : Fin k | d - 1 ≤ a.val}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, pureBirthChain_succ, Set.mem_pi, Finset.coe_singleton,
      Set.mem_singleton_iff, forall_eq]
    split_ifs with h <;> simp [h]
  rw [MeasureTheory.Measure.real_def, hset, uniformSeqMeasure_def,
    MeasureTheory.Measure.infinitePi_pi (hμ := isProb_uniformFin hk) _
      (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_singleton, uniformOfFinset_ge_sub_one hd hdk, ENNReal.toReal_ofReal (by positivity)]

/-- At every step `n`, `pureBirthChain` remains constant with probability `(d - 1) / k`. -/
theorem pureBirthChain_stay_prob {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (n : ℕ) :
    (uniformSeqMeasure k).real
        {ω | pureBirthChain d k (n + 1) ω = pureBirthChain d k n ω} =
      ((d - 1 : ℕ) : ℝ) / (k : ℝ) := by
  have hk : 1 ≤ k := hd.trans hdk
  have hset : {ω : ℕ → Fin k | pureBirthChain d k (n + 1) ω = pureBirthChain d k n ω} =
      Set.pi ({n} : Finset ℕ) (fun _ ↦ {a : Fin k | ¬ d - 1 ≤ a.val}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, pureBirthChain_succ, Set.mem_pi, Finset.coe_singleton,
      Set.mem_singleton_iff, forall_eq]
    split_ifs with h <;> simp [h]
  rw [MeasureTheory.Measure.real_def, hset, uniformSeqMeasure_def,
    MeasureTheory.Measure.infinitePi_pi (hμ := isProb_uniformFin hk) _
      (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_singleton, uniformOfFinset_lt_sub_one hd hdk, ENNReal.toReal_ofReal (by positivity)]

/-- Finite-prefix singleton probability formula for `pureBirthChain d k` under
`uniformSeqMeasure k`. -/
theorem prefixLaw_pureBirthChain_singleton {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (n : ℕ)
    (w : Fin (n + 1) → ℕ) :
    TauCeti.Probability.prefixLaw (uniformSeqMeasure k)
        (pureBirthChain d k) (n + 1) {w} =
      MeasureTheory.Measure.dirac 0 {w 0} *
        ∏ i : Fin n, pureBirthKernel d k (w i.castSucc) {w i.succ} := by
  have hk : 1 ≤ k := hd.trans hdk
  have := isProbabilityMeasure_uniformSeqMeasure k hk
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
    (fun i ↦ (measurable_pureBirthChain d k i).aemeasurable)]
  by_cases h0 : w 0 = 0
  · have hdir : MeasureTheory.Measure.dirac (0 : ℕ) {w 0} = 1 := by
      rw [h0, MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _)]
      simp
    rw [hdir, one_mul]
    let t : ℕ → Set (Fin k) := fun j ↦
      if hj : j < n then
        {a : Fin k | w ⟨j, by omega⟩ + (if d - 1 ≤ a.val then 1 else 0) = w ⟨j + 1, by omega⟩}
      else Set.univ
    have hset : {ω : ℕ → Fin k | ∀ i : Fin (n + 1), pureBirthChain d k i ω = w i} =
        Set.pi (Finset.range n) t := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro h j hj
        simp only [t, hj, ↓reduceDIte, Set.mem_ofPred_eq]
        have h1 := h ⟨j, by omega⟩
        have h2 := h ⟨j + 1, by omega⟩
        dsimp only at h1 h2
        rw [← h1, ← h2, pureBirthChain_succ]
      · intro h i
        rcases i with ⟨m, hm⟩
        induction m with
        | zero => simp [h0]
        | succ m ih =>
          have hm' : m < n := by omega
          have hstep := h m hm'
          simp only [t, hm', ↓reduceDIte, Set.mem_ofPred_eq] at hstep
          rw [pureBirthChain_succ, ih (by omega), hstep]
    rw [hset, infinitePi_range_fin hk t]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [t, i.2, ↓reduceDIte]
    exact uniformOfFinset_pureBirth_step_eq_kernel hd hdk (w i.castSucc) (w i.succ)
  · have hemp : {ω : ℕ → Fin k | ∀ i : Fin (n + 1), pureBirthChain d k i ω = w i} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      intro h
      exact h0 (by simpa using (h 0).symm)
    have hdir : MeasureTheory.Measure.dirac (0 : ℕ) {w 0} = 0 := by
      rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [Ne.symm h0])]
    rw [hemp, measure_empty, hdir, zero_mul]

/-- Under `uniformSeqMeasure k`, the pure birth process `pureBirthChain d k` has
law `markovChainLaw (Measure.dirac 0) (pureBirthKernel d k)`. -/
theorem hasLaw_pureBirthChain_markovChainLaw {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    let _ := isMarkovKernel_pureBirthKernel d k
    ProbabilityTheory.HasLaw (fun ω n ↦ pureBirthChain d k n ω)
      (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac 0) (pureBirthKernel d k))
      (uniformSeqMeasure k) := by
  let _ := isMarkovKernel_pureBirthKernel d k
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (MeasureTheory.Measure.dirac 0) (pureBirthKernel d k)
    (fun n ↦ (measurable_pureBirthChain d k n).aemeasurable)]
  exact prefixLaw_pureBirthChain_singleton hd hdk

/-- For `1 ≤ d ≤ k`, `pureBirthChain d k` is a Markov chain on `ℕ` with transition kernel
`pureBirthKernel d k` relative to its natural filtration under `uniformSeqMeasure k`.
-/
theorem isMarkovChain_pureBirthChain {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    let _ := isMarkovKernel_pureBirthKernel d k
    TauCeti.Probability.IsMarkovChain
      (MeasureTheory.Filtration.natural (pureBirthChain d k)
        (stronglyMeasurable_pureBirthChain d k))
      (pureBirthChain d k) (pureBirthKernel d k) (uniformSeqMeasure k) := by
  let _ := isMarkovKernel_pureBirthKernel d k
  have := isProbabilityMeasure_uniformSeqMeasure k (hd.trans hdk)
  exact ((TauCeti.Probability.hasLaw_markovChainLaw_iff_isMarkovChain_natural
    (MeasureTheory.Measure.dirac 0)
    (stronglyMeasurable_pureBirthChain d k)).mp (hasLaw_pureBirthChain_markovChainLaw hd hdk)).2

private lemma uniformSeqMeasure_pureBirthChain_eq_singleton {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    (n m : ℕ) :
    (uniformSeqMeasure k).real {ω | pureBirthChain d k n ω = m} =
      (n.choose m : ℝ) * (((k - d + 1 : ℕ) : ℝ) / (k : ℝ)) ^ m *
        (((d - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (n - m) := by
  have hk : 1 ≤ k := hd.trans hdk
  have := isProbabilityMeasure_uniformSeqMeasure k hk
  let S : Finset (Finset (Fin n)) := Finset.univ.powersetCard m
  have hset : {ω : ℕ → Fin k | pureBirthChain d k n ω = m} =
      ⋃ I ∈ S,
        Set.pi (Finset.range n) fun j ↦
          if hj : j < n then
            if (⟨j, hj⟩ : Fin n) ∈ I then {a : Fin k | d - 1 ≤ a.val}
            else {a : Fin k | ¬ d - 1 ≤ a.val}
          else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, pureBirthChain_def, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Set.mem_pi, Finset.mem_coe, Finset.mem_range, S]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter fun i : Fin n ↦ d - 1 ≤ (ω i).val, hcard, fun j hj ↦ ?_⟩
      simp only [hj, ↓reduceDIte]
      split_ifs with hmem
      · simpa using (Finset.mem_filter.mp hmem).2
      · simpa using fun ha ↦ hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    · rintro ⟨I, hI, hmem⟩
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ d - 1 ≤ (ω i).val) = I := by
        ext i
        have hi := hmem i.1 i.2
        simp only [i.2, ↓reduceDIte, Fin.eta] at hi
        split_ifs at hi with hmemI
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ ↦ hmemI, fun _ ↦ Set.mem_ofPred_eq.mp hi⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ha ↦ absurd ha (Set.mem_ofPred_eq.mp hi), fun h ↦ absurd h hmemI⟩
      rw [hfilt, hI]
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint fun I ↦
      Set.pi (Finset.range n) fun j ↦
        if hj : j < n then
          if (⟨j, hj⟩ : Fin n) ∈ I then {a : Fin k | d - 1 ≤ a.val}
          else {a : Fin k | ¬ d - 1 ≤ a.val}
        else Set.univ := by
    intro I _ J _ hIJ
    change Disjoint _ _
    refine Set.disjoint_left.mpr fun ω hI hJ ↦ hIJ ?_
    ext i
    have hIi := hI i.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
    have hJi := hJ i.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
    simp only [i.2, ↓reduceDIte, Fin.eta] at hIi hJi
    by_cases hiI : i ∈ I <;> by_cases hiJ : i ∈ J <;>
      simp only [hiI, hiJ, ↓reduceIte, Set.mem_ofPred_eq] at hIi hJi
    · exact iff_true_intro hiI |>.trans (iff_true_intro hiJ).symm
    · exact absurd hIi hJi
    · exact absurd hJi hIi
    · exact iff_false_intro hiI |>.trans (iff_false_intro hiJ).symm
  rw [hset, MeasureTheory.measureReal_biUnion_finset hdisj (fun I _ ↦
    MeasurableSet.pi (Finset.countable_toSet _) fun j _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ I ∈ S,
      (uniformSeqMeasure k).real
          (Set.pi (Finset.range n) fun j ↦
            if hj : j < n then
              if (⟨j, hj⟩ : Fin n) ∈ I then {a : Fin k | d - 1 ≤ a.val}
              else {a : Fin k | ¬ d - 1 ≤ a.val}
            else Set.univ) =
        (((k - d + 1 : ℕ) : ℝ) / (k : ℝ)) ^ m * (((d - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (n - m) := by
    intro I hI
    have hIcard : I.card = m := (Finset.mem_powersetCard.mp hI).2
    rw [MeasureTheory.Measure.real_def, infinitePi_range_fin hk, ENNReal.toReal_prod]
    have hprod_fin :
        (∏ i : Fin n,
          (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin k))
            (if hi : i.1 < n then
              if (⟨i.1, hi⟩ : Fin n) ∈ I then {a : Fin k | d - 1 ≤ a.val}
              else {a : Fin k | ¬ d - 1 ≤ a.val}
            else Set.univ)).toReal) =
        ∏ i : Fin n,
          if i ∈ I then (((k - d + 1 : ℕ) : ℝ) / (k : ℝ))
          else (((d - 1 : ℕ) : ℝ) / (k : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [i.2, ↓reduceDIte, Fin.eta]
      split_ifs with hmem
      · rw [uniformOfFinset_ge_sub_one hd hdk, ENNReal.toReal_ofReal (by positivity)]
      · rw [uniformOfFinset_lt_sub_one hd hdk, ENNReal.toReal_ofReal (by positivity)]
    rw [hprod_fin, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun i : Fin n ↦ i ∈ I).card = m := by
      convert hIcard using 2; ext i; simp
    have h2 : (Finset.univ.filter fun i : Fin n ↦ ¬ i ∈ I).card = n - m := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ i ∈ I)
      rw [Finset.card_univ, Fintype.card_fin, h1] at htot
      omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Exact truncated binomial distribution formula for `P(Z̃(n) ≤ h)` (`main.tex:509`). -/
theorem uniformSeqMeasure_pureBirthChain_le_eq_triangularBinomBound {d k : ℕ} (hd : 1 ≤ d)
    (hdk : d ≤ k) (h n : ℕ) :
    (uniformSeqMeasure k).real {ω | pureBirthChain d k n ω ≤ h} =
      Matrix.triangularBinomBound ℝ h n
        (((d - 1 : ℕ) : ℝ) / (k : ℝ)) (((k - d + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  have hk : 1 ≤ k := hd.trans hdk
  have := isProbabilityMeasure_uniformSeqMeasure k hk
  have hset : {ω : ℕ → Fin k | pureBirthChain d k n ω ≤ h} =
      ⋃ m ∈ Finset.range (h + 1), {ω : ℕ → Fin k | pureBirthChain d k n ω = m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun hm ↦ ⟨pureBirthChain d k n ω, hm, rfl⟩, fun ⟨m, hm, hmeq⟩ ↦ hmeq ▸ hm⟩
  have hdisj : ((Finset.range (h + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m ↦ {ω : ℕ → Fin k | pureBirthChain d k n ω = m}) := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hset, MeasureTheory.measureReal_biUnion_finset hdisj
    (fun m _ ↦ measurable_pureBirthChain d k n (measurableSet_singleton m)),
    Matrix.triangularBinomBound_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [uniformSeqMeasure_pureBirthChain_eq_singleton hd hdk n m, mul_assoc]

/-- Section 3 stochastic domination (`main.tex:508`): for nonempty `v`, `v.toFinset.card ≤ k`,
`1 ≤ k`, and every `n : ℕ`, the probability that the automaton chain `Z(n)` stays in
`avoidStates v k` is at most the probability that the pure birth process `Z̃(n)` stays below
`v.length * k.choose v.toFinset.card`. -/
theorem uniformSeqMeasure_avoid_le_pureBirthChain {α : Type*} [LinearOrder α] {v : List α}
    (hv : v ≠ []) {k : ℕ} (hdk : v.toFinset.card ≤ k) (hk : 1 ≤ k) (n : ℕ) :
    (uniformSeqMeasure k).real {ω | automatonChain v k n ω ∈ avoidStates v k} ≤
      (uniformSeqMeasure k).real
        {ω | pureBirthChain v.toFinset.card k n ω ≤ v.length * k.choose v.toFinset.card} := by
  have hd : 1 ≤ v.toFinset.card :=
    Finset.card_pos.mpr ⟨v[0]'(List.length_pos_of_ne_nil hv),
      List.mem_toFinset.mpr (List.getElem_mem _)⟩
  rw [uniformSeqMeasure_avoid_eq_sum_pow_transition hk n,
    ← uniformWordAvoidProb_eq_sum_pow_transition hk n]
  exact (uniformWordAvoidProb_le_triangularBinomBound hv hdk n).trans_eq
    (uniformSeqMeasure_pureBirthChain_le_eq_triangularBinomBound hd hdk _ n).symm

end PureBirthProcess

end Papers.arxiv_2102_00443
