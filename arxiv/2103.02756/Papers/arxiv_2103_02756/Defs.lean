module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Probability of Consensus of
   Hegselmann-Krause Dynamics", arXiv:2103.02756, https://arxiv.org/abs/2103.02756. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.HasLaw
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Synchronous Hegselmann-Krause Dynamics: Definitions and Measurability

Core definitions and API lemmas for the discrete-time synchronous Hegselmann-Krause (HK)
bounded-confidence opinion dynamics model studied in Hsin-Lun Li,
"Probability of Consensus of Hegselmann-Krause Dynamics" (`arXiv:2103.02756`).

## Main declarations

- `Papers.arxiv_2103_02756.hkNeighbors`, `hkStep`, `hkTrajectory`: bounded-confidence
  neighborhood `N_i(t)`, synchronous update `x(t+1) = A(t)x(t)`, and trajectory `x(t)`.
- `Papers.arxiv_2103_02756.hkGraph`, `IsEpsTrivial`, `IsConnectedPreserving`:
  profile graph `G(t)`, `δ`-triviality, and the connected-preserving property.
- `Papers.arxiv_2103_02756.hkDiameter`, `IsConsensus`, `consensusEvent`:
  opinion diameter `max_{i,j} ‖x_i(t) - x_j(t)‖`, consensus condition, and event `C`.
- `Papers.arxiv_2103_02756.SatisfiesStar`, `SatisfiesStarStar`:
  one-dimensional order-statistic conditions `(*)` and `(**)`.
- `Papers.arxiv_2103_02756.unitBox`, `uniformBoxMeasure`:
  unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)` and uniform distribution on it.

## Source correspondence

- `main.tex`, Section 1 (L61-69) and Section 2 (L71, L87-88).

## Formalization notes

None in definitions; see `Papers/arxiv_2103_02756/README.md` (`## Formalization Notes`) for Lemma
`pL12`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2103_02756

section GraphAndMetricDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- The confidence neighborhood `N_i(x) = {j ∈ Fin n | dist (x j) (x i) ≤ ε}` of agent `i` at
opinion profile `x` for confidence threshold `ε`. -/
def hkNeighbors {n : ℕ} (ε : ℝ) (x : Fin n → E) (i : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ dist (x j) (x i) ≤ ε) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `hkNeighbors`. -/
theorem hkNeighbors_def {n : ℕ} (ε : ℝ) (x : Fin n → E) (i : Fin n) :
    hkNeighbors ε x i =
      @Finset.filter (Fin n) (fun j ↦ dist (x j) (x i) ≤ ε) (Classical.decPred _) Finset.univ := by
  unfold hkNeighbors; rfl

/-- Membership characterization for `hkNeighbors`. -/
@[simp]
theorem mem_hkNeighbors_iff {n : ℕ} (ε : ℝ) (x : Fin n → E) (i j : Fin n) :
    j ∈ hkNeighbors ε x i ↔ dist (x j) (x i) ≤ ε := by
  classical
  simp [hkNeighbors]

/-- Symmetry of membership in `hkNeighbors`. -/
theorem mem_hkNeighbors_comm {n : ℕ} (ε : ℝ) (x : Fin n → E) (i j : Fin n) :
    j ∈ hkNeighbors ε x i ↔ i ∈ hkNeighbors ε x j := by
  simp [dist_comm]

/-- Agent `i` belongs to its own confidence neighborhood whenever `0 ≤ ε`. -/
theorem self_mem_hkNeighbors {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x : Fin n → E) (i : Fin n) :
    i ∈ hkNeighbors ε x i := by
  simp [hε]

/-- The confidence neighborhood of agent `i` is nonempty whenever `0 ≤ ε`. -/
theorem hkNeighbors_nonempty {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x : Fin n → E) (i : Fin n) :
    (hkNeighbors ε x i).Nonempty :=
  ⟨i, self_mem_hkNeighbors hε x i⟩

/-- The cardinality of `hkNeighbors ε x i` is positive whenever `0 ≤ ε`. -/
theorem card_hkNeighbors_pos {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x : Fin n → E) (i : Fin n) :
    0 < (hkNeighbors ε x i).card :=
  Finset.card_pos.mpr (hkNeighbors_nonempty hε x i)

/-- The undirected interaction profile graph `G(x)` on `Fin n`: distinct agents `i ≠ j` are
adjacent iff `dist (x i) (x j) ≤ ε`. -/
def hkGraph {n : ℕ} (ε : ℝ) (x : Fin n → E) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ dist (x i) (x j) ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `hkGraph`. -/
theorem hkGraph_def {n : ℕ} (ε : ℝ) (x : Fin n → E) :
    hkGraph ε x =
      { Adj := fun i j ↦ i ≠ j ∧ dist (x i) (x j) ≤ ε
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  unfold hkGraph; rfl

/-- Adjacency characterization in `hkGraph`. -/
@[simp]
theorem hkGraph_adj {n : ℕ} (ε : ℝ) (x : Fin n → E) (i j : Fin n) :
    (hkGraph ε x).Adj i j ↔ i ≠ j ∧ dist (x i) (x j) ≤ ε := by
  unfold hkGraph; rfl

/-- Graph neighborhood cardinality is one less than confidence neighborhood cardinality when
`0 ≤ ε`. -/
theorem card_hkNeighbors_eq_degree_add_one {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin n → E) (i : Fin n) [Fintype ((hkGraph ε x).neighborSet i)] :
    (hkNeighbors ε x i).card = (hkGraph ε x).degree i + 1 := by
  classical
  have hunion :
      hkNeighbors ε x i = insert i ((hkGraph ε x).neighborFinset i) := by
    ext j
    simp only [mem_hkNeighbors_iff, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
      hkGraph_adj]
    constructor
    · intro hj
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr ⟨Ne.symm hji, by rw [dist_comm]; exact hj⟩
    · rintro (rfl | ⟨_, hj⟩)
      · simp [hε]
      · rw [dist_comm]; exact hj
  rw [hunion, Finset.card_insert_of_notMem]
  · simp [SimpleGraph.card_neighborFinset_eq_degree]
  · simp [SimpleGraph.mem_neighborFinset]

/-- A profile `x` is `δ`-trivial if every pair of agents has opinion distance at most `δ`. -/
def IsEpsTrivial {n : ℕ} (δ : ℝ) (x : Fin n → E) : Prop :=
  ∀ i j : Fin n, dist (x i) (x j) ≤ δ

/-- Unfolding lemma for `IsEpsTrivial`. -/
@[simp]
theorem isEpsTrivial_iff {n : ℕ} (δ : ℝ) (x : Fin n → E) :
    IsEpsTrivial δ x ↔ ∀ i j : Fin n, dist (x i) (x j) ≤ δ := by
  unfold IsEpsTrivial; rfl

/-- The maximum pairwise distance `max_{i,j} ‖x_i - x_j‖` among agents (and `0` for `n = 0`). -/
def hkDiameter {n : ℕ} (x : Fin n → E) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0, h⟩, ⟨0, h⟩)⟩)
      (fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2))
  else 0

/-- Definitional unfolding of `hkDiameter` for nonempty profiles. -/
theorem hkDiameter_def {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    hkDiameter x =
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩)
        (fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2)) := by
  unfold hkDiameter
  simp [hn]

/-- Nonnegativity of `hkDiameter`. -/
theorem hkDiameter_nonneg {n : ℕ} (x : Fin n → E) : 0 ≤ hkDiameter x := by
  by_cases hn : 0 < n
  · rw [hkDiameter_def hn]
    refine Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, hn⟩, ⟨0, hn⟩)) ?_
    exact dist_nonneg
  · unfold hkDiameter
    simp [hn]

/-- Pairwise distance is bounded by `hkDiameter`. -/
theorem dist_le_hkDiameter {n : ℕ} (x : Fin n → E) (i j : Fin n) :
    dist (x i) (x j) ≤ hkDiameter x := by
  have hn : 0 < n := i.pos
  rw [hkDiameter_def hn]
  exact Finset.le_sup' (fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2)) (Finset.mem_univ (i, j))

/-- Upper bound for `hkDiameter` from a uniform pairwise distance bound. -/
theorem hkDiameter_le {n : ℕ} {x : Fin n → E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j : Fin n, dist (x i) (x j) ≤ r) : hkDiameter x ≤ r := by
  by_cases hn : 0 < n
  · rw [hkDiameter_def hn]
    exact Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2
  · unfold hkDiameter
    simp [hn, hr]

/-- Equivalence between `hkDiameter x ≤ δ` (for `δ ≥ 0`) and `IsEpsTrivial δ x`. -/
theorem hkDiameter_le_iff_isEpsTrivial {n : ℕ} {x : Fin n → E} {δ : ℝ} (hδ : 0 ≤ δ) :
    hkDiameter x ≤ δ ↔ IsEpsTrivial δ x :=
  ⟨fun h i j ↦ (dist_le_hkDiameter x i j).trans h, hkDiameter_le hδ⟩

end GraphAndMetricDefs

section StepAndTrajectoryDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One synchronous Hegselmann-Krause averaging step: each agent `i` moves to the unweighted
average of the opinions in `hkNeighbors ε x i`. -/
def hkStep {n : ℕ} (ε : ℝ) (x : Fin n → E) (i : Fin n) : E :=
  ((hkNeighbors ε x i).card : ℝ)⁻¹ • ∑ j ∈ hkNeighbors ε x i, x j

/-- Definitional unfolding of `hkStep`. -/
theorem hkStep_def {n : ℕ} (ε : ℝ) (x : Fin n → E) :
    hkStep ε x = fun i ↦ ((hkNeighbors ε x i).card : ℝ)⁻¹ • ∑ j ∈ hkNeighbors ε x i, x j := by
  unfold hkStep; rfl

/-- Evaluation of `hkStep` at agent `i`. -/
@[simp]
theorem hkStep_apply {n : ℕ} (ε : ℝ) (x : Fin n → E) (i : Fin n) :
    hkStep ε x i = ((hkNeighbors ε x i).card : ℝ)⁻¹ • ∑ j ∈ hkNeighbors ε x i, x j := by
  unfold hkStep; rfl

/-- The synchronous Hegselmann-Krause trajectory `t ↦ x(t)` starting from initial profile `x₀`. -/
def hkTrajectory {n : ℕ} (ε : ℝ) (x₀ : Fin n → E) : ℕ → Fin n → E
  | 0 => x₀
  | t + 1 => hkStep ε (hkTrajectory ε x₀ t)

/-- At time `0`, `hkTrajectory` equals the initial profile `x₀`. -/
@[simp]
theorem hkTrajectory_zero {n : ℕ} (ε : ℝ) (x₀ : Fin n → E) :
    hkTrajectory ε x₀ 0 = x₀ := by
  unfold hkTrajectory; rfl

/-- At time `t + 1`, `hkTrajectory` applies `hkStep` to `hkTrajectory ε x₀ t`. -/
@[simp]
theorem hkTrajectory_succ {n : ℕ} (ε : ℝ) (x₀ : Fin n → E) (t : ℕ) :
    hkTrajectory ε x₀ (t + 1) = hkStep ε (hkTrajectory ε x₀ t) := by
  conv_lhs => unfold hkTrajectory

end StepAndTrajectoryDefs

/-- A system of `n` agents in `E` is connected-preserving under threshold `ε` if connectedness of
`hkGraph ε x` is preserved by one synchronous step `hkStep ε x` for every profile `x`. -/
def IsConnectedPreserving (ε : ℝ) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : Fin n → E, (hkGraph ε x).Connected → (hkGraph ε (hkStep ε x)).Connected

/-- Unfolding lemma for `IsConnectedPreserving`. -/
@[simp]
theorem isConnectedPreserving_iff (ε : ℝ) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsConnectedPreserving ε n E ↔
      ∀ x : Fin n → E, (hkGraph ε x).Connected → (hkGraph ε (hkStep ε x)).Connected := by
  unfold IsConnectedPreserving; rfl

section ConsensusDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Consensus condition for initial profile `x₀`: the diameter `hkDiameter (x(t))` converges to
`0` as `t → ∞`. -/
def IsConsensus {n : ℕ} (ε : ℝ) (x₀ : Fin n → E) : Prop :=
  Filter.Tendsto (fun t ↦ hkDiameter (hkTrajectory ε x₀ t)) Filter.atTop (nhds 0)

/-- Unfolding characterization of `IsConsensus`. -/
@[simp]
theorem isConsensus_iff {n : ℕ} (ε : ℝ) (x₀ : Fin n → E) :
    IsConsensus ε x₀ ↔
      Filter.Tendsto (fun t ↦ hkDiameter (hkTrajectory ε x₀ t)) Filter.atTop (nhds 0) := by
  unfold IsConsensus; rfl

/-- Characterization of `IsConsensus` via pairwise distance convergence. -/
theorem isConsensus_iff_forall_tendsto {n : ℕ} (ε : ℝ) (x₀ : Fin n → E) :
    IsConsensus ε x₀ ↔
      ∀ i j : Fin n, Filter.Tendsto (fun t ↦ dist (hkTrajectory ε x₀ t i)
        (hkTrajectory ε x₀ t j)) Filter.atTop (nhds 0) := by
  constructor
  · intro h i j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ dist_nonneg) (fun t ↦ dist_le_hkDiameter _ i j)
  · intro h
    by_cases hn : 0 < n
    · rw [IsConsensus, Metric.tendsto_atTop]
      intro r hr
      choose N hN using fun p : Fin n × Fin n ↦
        (Metric.tendsto_atTop.mp (h p.1 p.2)) r hr
      refine ⟨Finset.univ.sup (fun p : Fin n × Fin n ↦ N p), fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hkDiameter_nonneg _)]
      rw [hkDiameter_def hn, Finset.sup'_lt_iff]
      intro p _
      have htp : N p ≤ t := (Finset.le_sup (Finset.mem_univ p)).trans ht
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN p t htp
    · unfold IsConsensus hkDiameter
      simp [hn]

/-- The consensus event `C = {ω | IsConsensus ε (fun i ↦ X₀ i ω)}`. -/
def consensusEvent {Ω : Type*} {n : ℕ} (ε : ℝ) (X₀ : Fin n → Ω → E) : Set Ω :=
  {ω | IsConsensus ε (fun i ↦ X₀ i ω)}

/-- Membership characterization for `consensusEvent`. -/
@[simp]
theorem mem_consensusEvent_iff {Ω : Type*} {n : ℕ} (ε : ℝ) (X₀ : Fin n → Ω → E) (ω : Ω) :
    ω ∈ consensusEvent ε X₀ ↔ IsConsensus ε (fun i ↦ X₀ i ω) := by
  unfold consensusEvent; rfl

end ConsensusDefs

section OneDimConditions

/-- The left index `(m + 2)` in 0-based indexing: `(n - 4) / 3 + 1`. -/
def starLeftIdx {n : ℕ} (hn : 4 ≤ n) : Fin n :=
  ⟨(n - 4) / 3 + 1, by omega⟩

/-- The right index `(k)` with `k = n - m - 1` in 0-based indexing: `n - (n - 4) / 3 - 2`. -/
def starRightIdx {n : ℕ} (hn : 4 ≤ n) : Fin n :=
  ⟨n - (n - 4) / 3 - 2, by omega⟩

/-- In 0-based indexing, `starLeftIdx hn` is strictly less than `starRightIdx hn`. -/
theorem starLeftIdx_lt_starRightIdx {n : ℕ} (hn : 4 ≤ n) :
    starLeftIdx hn < starRightIdx hn := by
  simp only [starLeftIdx, starRightIdx, Fin.lt_def]
  omega

/-- Explicit `.val` formula for `starLeftIdx`. -/
@[simp]
theorem starLeftIdx_val {n : ℕ} (hn : 4 ≤ n) : (starLeftIdx hn).val = (n - 4) / 3 + 1 := by
  unfold starLeftIdx; rfl

/-- Explicit `.val` formula for `starRightIdx`. -/
@[simp]
theorem starRightIdx_val {n : ℕ} (hn : 4 ≤ n) :
    (starRightIdx hn).val = n - (n - 4) / 3 - 2 := by
  unfold starRightIdx; rfl

/-- Constructor equality for `starLeftIdx`. -/
theorem starLeftIdx_eq {n : ℕ} (hn : 4 ≤ n) :
    starLeftIdx hn = ⟨(n - 4) / 3 + 1, by omega⟩ := by
  unfold starLeftIdx; rfl

/-- Constructor equality for `starRightIdx`. -/
theorem starRightIdx_eq {n : ℕ} (hn : 4 ≤ n) :
    starRightIdx hn = ⟨n - (n - 4) / 3 - 2, by omega⟩ := by
  unfold starRightIdx; rfl

/-- Reversing `starLeftIdx hn` yields `starRightIdx hn`. -/
@[simp]
theorem rev_starLeftIdx {n : ℕ} (hn : 4 ≤ n) :
    (starLeftIdx hn).rev = starRightIdx hn := by
  ext; simp only [Fin.val_rev, starLeftIdx_val, starRightIdx_val]; omega

/-- Reversing `starRightIdx hn` yields `starLeftIdx hn`. -/
@[simp]
theorem rev_starRightIdx {n : ℕ} (hn : 4 ≤ n) :
    (starRightIdx hn).rev = starLeftIdx hn := by
  ext; simp only [Fin.val_rev, starLeftIdx_val, starRightIdx_val]; omega

/-- Condition `(*)` for a one-dimensional opinion profile `x : Fin n → ℝ`:
`n ≥ 4`, `((m+2), (k)) ∈ E(x)`, and `(x_{(n)} - x_{(k)}) + (x_{(m+2)} - x_{(1)}) ≤ ε`. -/
def SatisfiesStar {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ hn : 4 ≤ n,
    (hkGraph ε x).Adj (Tuple.sort x (starLeftIdx hn)) (Tuple.sort x (starRightIdx hn)) ∧
      (TauCeti.orderStatistic ⟨n - 1, by omega⟩ x -
          TauCeti.orderStatistic (starRightIdx hn) x) +
        (TauCeti.orderStatistic (starLeftIdx hn) x -
          TauCeti.orderStatistic ⟨0, by omega⟩ x) ≤ ε

/-- Order-statistic characterization of `SatisfiesStar` eliminating the graph adjacency edge check
into a difference inequality. -/
@[simp]
theorem satisfiesStar_iff {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    SatisfiesStar ε x ↔
      ∃ hn : 4 ≤ n,
        TauCeti.orderStatistic (starRightIdx hn) x -
            TauCeti.orderStatistic (starLeftIdx hn) x ≤ ε ∧
          (TauCeti.orderStatistic ⟨n - 1, by omega⟩ x -
              TauCeti.orderStatistic (starRightIdx hn) x) +
            (TauCeti.orderStatistic (starLeftIdx hn) x -
              TauCeti.orderStatistic ⟨0, by omega⟩ x) ≤ ε := by
  unfold SatisfiesStar
  constructor
  · rintro ⟨hn, hadj, hsum⟩
    refine ⟨hn, ?_, hsum⟩
    rw [hkGraph_adj] at hadj
    have hle : TauCeti.orderStatistic (starLeftIdx hn) x ≤
        TauCeti.orderStatistic (starRightIdx hn) x := by
      simp only [TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort x (starLeftIdx_lt_starRightIdx hn).le
    rw [Real.dist_eq, abs_sub_comm, ← TauCeti.orderStatistic_def (starLeftIdx hn) x,
      ← TauCeti.orderStatistic_def (starRightIdx hn) x, abs_of_nonneg (sub_nonneg.mpr hle)] at hadj
    exact hadj.2
  · rintro ⟨hn, hedge, hsum⟩
    refine ⟨hn, ?_, hsum⟩
    rw [hkGraph_adj]
    refine ⟨fun heq ↦ (starLeftIdx_lt_starRightIdx hn).ne ((Tuple.sort x).injective heq), ?_⟩
    have hle : TauCeti.orderStatistic (starLeftIdx hn) x ≤
        TauCeti.orderStatistic (starRightIdx hn) x := by
      simp only [TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort x (starLeftIdx_lt_starRightIdx hn).le
    rw [Real.dist_eq, abs_sub_comm, ← TauCeti.orderStatistic_def (starLeftIdx hn) x,
      ← TauCeti.orderStatistic_def (starRightIdx hn) x, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hedge

/-- Condition `(**)` for a one-dimensional opinion profile `x : Fin n → ℝ`:
`n ≥ 4` and there exists `0 ≤ i ≤ ⌊(n-4)/3⌋` such that
`max (x_{(n)} - x_{(n-i-1)}, x_{(n-i-1)} - x_{(i+2)}, x_{(i+2)} - x_{(1)}) ≤ ε / 2`. -/
def SatisfiesStarStar {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ (hn : 4 ≤ n) (i : ℕ) (hi : i ≤ (n - 4) / 3),
    max (TauCeti.orderStatistic ⟨n - 1, by omega⟩ x -
          TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ x)
      (max (TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ x -
            TauCeti.orderStatistic ⟨i + 1, by omega⟩ x)
        (TauCeti.orderStatistic ⟨i + 1, by omega⟩ x -
          TauCeti.orderStatistic ⟨0, by omega⟩ x)) ≤ ε / 2

/-- Unfolding characterization of `SatisfiesStarStar`. -/
@[simp]
theorem satisfiesStarStar_iff {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    SatisfiesStarStar ε x ↔
      ∃ (hn : 4 ≤ n) (i : ℕ) (hi : i ≤ (n - 4) / 3),
        max (TauCeti.orderStatistic ⟨n - 1, by omega⟩ x -
              TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ x)
          (max (TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ x -
                TauCeti.orderStatistic ⟨i + 1, by omega⟩ x)
            (TauCeti.orderStatistic ⟨i + 1, by omega⟩ x -
              TauCeti.orderStatistic ⟨0, by omega⟩ x)) ≤ ε / 2 := by
  unfold SatisfiesStarStar; rfl

end OneDimConditions

section UniformBox

/-- The unit hypercube `[0, 1]^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def unitBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `unitBox`. -/
@[simp]
theorem mem_unitBox_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitBox d ↔ ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitBox; rfl

/-- The uniform probability distribution on `[0, 1]^d ⊂ EuclideanSpace ℝ (Fin d)`. -/
def uniformBoxMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map
    (MeasurableEquiv.toLp 2 (Fin d → ℝ))

/-- Definitional unfolding of `uniformBoxMeasure`. -/
theorem uniformBoxMeasure_def (d : ℕ) :
    uniformBoxMeasure d =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)) := by
  unfold uniformBoxMeasure; rfl

/-- `uniformBoxMeasure d` is a probability measure. -/
instance isProbabilityMeasure_uniformBoxMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformBoxMeasure d) := by
  rw [uniformBoxMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable).mpr inferInstance

end UniformBox

section Measurability

private theorem measurable_hkStep_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ} (ε : ℝ) (i : Fin n) :
    Measurable (fun x : Fin n → E ↦ hkStep ε x i) := by
  classical
  have hpiece : ∀ S : Finset (Fin n),
      MeasurableSet {x : Fin n → E | hkNeighbors ε x i = S} := by
    intro S
    have heq : {x : Fin n → E | hkNeighbors ε x i = S} =
        ⋂ j : Fin n, if j ∈ S then {x : Fin n → E | dist (x j) (x i) ≤ ε}
          else {x : Fin n → E | ε < dist (x j) (x i)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_hkNeighbors_iff]
      constructor
      · intro h j
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte, Set.mem_ofPred_eq]; exact (h j).mpr hjS
        · simp only [hjS, ↓reduceIte, Set.mem_ofPred_eq, ← not_le]
          exact fun hle ↦ hjS ((h j).mp hle)
      · intro h j
        have hj := h j
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte, Set.mem_ofPred_eq] at hj
          exact ⟨fun _ ↦ hjS, fun _ ↦ hj⟩
        · simp only [hjS, ↓reduceIte, Set.mem_ofPred_eq] at hj
          exact ⟨fun hle ↦ False.elim (hj.not_ge hle), fun hmem ↦ False.elim (hjS hmem)⟩
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_le
        (measurable_dist.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply i)))
        measurable_const
    · exact measurableSet_lt measurable_const
        (measurable_dist.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply i)))
  have hcont : ∀ S : Finset (Fin n),
      Measurable (fun x : Fin n → E ↦ (S.card : ℝ)⁻¹ • ∑ j ∈ S, x j) := by
    intro S
    refine Measurable.const_smul ?_ _
    exact Finset.measurable_sum S fun j _ ↦ measurable_pi_apply j
  have hdecomp : (fun x : Fin n → E ↦ hkStep ε x i) =
      fun x ↦ Finset.univ.sum (fun S : Finset (Fin n) ↦
        Set.indicator {y | hkNeighbors ε y i = S}
          (fun y ↦ (S.card : ℝ)⁻¹ • ∑ j ∈ S, y j) x) := by
    funext x
    rw [Finset.sum_eq_single (hkNeighbors ε x i)]
    · simp [hkStep_apply]
    · intro S _ hne
      rw [Set.indicator_of_notMem]
      simpa [eq_comm] using hne
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hdecomp]
  refine Finset.measurable_sum Finset.univ fun S _ ↦ ?_
  exact (hcont S).indicator (hpiece S)

/-- `hkStep ε` is Borel measurable on `(Fin n → E)`. -/
theorem measurable_hkStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ} (ε : ℝ) :
    Measurable (hkStep ε : (Fin n → E) → (Fin n → E)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_hkStep_coord ε i

/-- `hkTrajectory ε · t` is Borel measurable for every time step `t : ℕ`. -/
theorem measurable_hkTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ} (ε : ℝ) (t : ℕ) :
    Measurable (fun x₀ : Fin n → E ↦ hkTrajectory ε x₀ t) := by
  induction t with
  | zero => exact measurable_id
  | succ t ih => exact (measurable_hkStep ε).comp ih

/-- `hkDiameter` is Borel measurable on `(Fin n → E)`. -/
theorem measurable_hkDiameter {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ} :
    Measurable (hkDiameter : (Fin n → E) → ℝ) := by
  by_cases hn : 0 < n
  · have heq : (hkDiameter : (Fin n → E) → ℝ) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩)
          fun (p : Fin n × Fin n) (x : Fin n → E) ↦ dist (x p.1) (x p.2) := by
      funext x
      rw [hkDiameter_def hn x, Finset.sup'_apply]
    rw [heq]
    refine Finset.measurable_sup' _ fun p _ ↦ ?_
    exact measurable_dist.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))
  · have hzero : (hkDiameter : (Fin n → E) → ℝ) = fun _ ↦ 0 := by
      funext x; unfold hkDiameter; simp [hn]
    rw [hzero]
    exact measurable_const

/-- `{x : Fin n → E | (hkGraph ε x).Connected}` is Borel measurable. -/
theorem measurableSet_hkGraph_connected {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ} (ε : ℝ) :
    MeasurableSet {x : Fin n → E | (hkGraph ε x).Connected} := by
  classical
  let s : Set (SimpleGraph (Fin n)) := {G | G.Connected}
  have heq : {x : Fin n → E | (hkGraph ε x).Connected} =
      ⋃ G ∈ s, {x : Fin n → E | hkGraph ε x = G} := by
    ext x
    simp [s]
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable s) fun G _ ↦ ?_
  have hG : {x : Fin n → E | hkGraph ε x = G} =
      ⋂ p : Fin n × Fin n, if p.1 = p.2 then Set.univ
        else if G.Adj p.1 p.2 then {x | dist (x p.1) (x p.2) ≤ ε}
        else {x | ε < dist (x p.1) (x p.2)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, SimpleGraph.ext_iff, funext_iff,
      eq_iff_iff, hkGraph_adj]
    constructor
    · intro h p
      by_cases hp : p.1 = p.2
      · simp [hp]
      · by_cases hadj : G.Adj p.1 p.2
        · simp only [hp, ↓reduceIte, hadj, Set.mem_ofPred_eq]
          exact ((h p.1 p.2).mpr hadj).2
        · simp only [hp, ↓reduceIte, hadj, Set.mem_ofPred_eq, ← not_le]
          intro hle
          exact hadj ((h p.1 p.2).mp ⟨hp, hle⟩)
    · intro h i j
      have hij := h (i, j)
      by_cases hp : i = j
      · simp [hp]
      · by_cases hadj : G.Adj i j
        · simp only [hp, ↓reduceIte, hadj, Set.mem_ofPred_eq] at hij
          exact ⟨fun _ ↦ hadj, fun _ ↦ ⟨hp, hij⟩⟩
        · simp only [hp, ↓reduceIte, hadj, Set.mem_ofPred_eq] at hij
          exact ⟨fun ⟨_, hle⟩ ↦ False.elim (hij.not_ge hle), fun hG ↦ False.elim (hadj hG)⟩
  rw [hG]
  refine MeasurableSet.iInter fun p ↦ ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_le
      (measurable_dist.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)))
      measurable_const
  · exact measurableSet_lt measurable_const
      (measurable_dist.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)))

/-- `{x : Fin n → E | IsEpsTrivial δ x}` is Borel measurable. -/
theorem measurableSet_isEpsTrivial {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ} (δ : ℝ) :
    MeasurableSet {x : Fin n → E | IsEpsTrivial δ x} := by
  have heq : {x : Fin n → E | IsEpsTrivial δ x} =
      ⋂ p : Fin n × Fin n, {x : Fin n → E | dist (x p.1) (x p.2) ≤ δ} := by
    ext x; simp [isEpsTrivial_iff]
  rw [heq]
  exact MeasurableSet.iInter fun p ↦ measurableSet_le
    (measurable_dist.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)))
    measurable_const

/-- `{x : Fin n → E | IsConsensus ε x}` is Borel measurable. -/
theorem measurableSet_isConsensus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ} (ε : ℝ) :
    MeasurableSet {x : Fin n → E | IsConsensus ε x} := by
  have heq : {x : Fin n → E | IsConsensus ε x} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ t ≥ N,
        {x : Fin n → E | hkDiameter (hkTrajectory ε x t) < (1 : ℝ) / (k + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, IsConsensus, Metric.tendsto_atTop]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h (1 / (k + 1 : ℝ)) (by positivity)
      refine ⟨N, fun t ht ↦ ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg (hkDiameter_nonneg _)] using hN t ht
    · intro h r hr
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hkDiameter_nonneg _)]
      exact (hN t ht).trans hk
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_lt
    (measurable_hkDiameter.comp (measurable_hkTrajectory ε t)) measurable_const

/-- `consensusEvent ε X₀` is measurable whenever each coordinate `X₀ i` is measurable. -/
theorem measurableSet_consensusEvent {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} (ε : ℝ) {X₀ : Fin n → Ω → E} (hX₀ : ∀ i, Measurable (X₀ i)) :
    MeasurableSet (consensusEvent ε X₀) :=
  (measurableSet_isConsensus ε).preimage (measurable_pi_iff.mpr hX₀)

/-- `{x : Fin n → ℝ | SatisfiesStar ε x}` is Borel measurable. -/
theorem measurableSet_satisfiesStar {n : ℕ} (ε : ℝ) :
    MeasurableSet {x : Fin n → ℝ | SatisfiesStar ε x} := by
  by_cases hn : 4 ≤ n
  · have heq : {x : Fin n → ℝ | SatisfiesStar ε x} =
        {x : Fin n → ℝ | TauCeti.orderStatistic (starRightIdx hn) x -
            TauCeti.orderStatistic (starLeftIdx hn) x ≤ ε} ∩
        {x : Fin n → ℝ | (TauCeti.orderStatistic ⟨n - 1, by omega⟩ x -
              TauCeti.orderStatistic (starRightIdx hn) x) +
            (TauCeti.orderStatistic (starLeftIdx hn) x -
              TauCeti.orderStatistic ⟨0, by omega⟩ x) ≤ ε} := by
      ext x
      simp only [Set.mem_ofPred_eq, satisfiesStar_iff, Set.mem_inter_iff]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hn, h1, h2⟩⟩
    rw [heq]
    refine MeasurableSet.inter (measurableSet_le ?_ measurable_const)
      (measurableSet_le ?_ measurable_const) <;> fun_prop
  · have heq : {x : Fin n → ℝ | SatisfiesStar ε x} = ∅ := by
      ext x; simp [satisfiesStar_iff, hn]
    rw [heq]; exact MeasurableSet.empty

/-- `{x : Fin n → ℝ | SatisfiesStarStar ε x}` is Borel measurable. -/
theorem measurableSet_satisfiesStarStar {n : ℕ} (ε : ℝ) :
    MeasurableSet {x : Fin n → ℝ | SatisfiesStarStar ε x} := by
  by_cases hn : 4 ≤ n
  · have heq : {x : Fin n → ℝ | SatisfiesStarStar ε x} =
        ⋃ (i : ℕ) (hi : i ≤ (n - 4) / 3),
          {x : Fin n → ℝ |
            max (TauCeti.orderStatistic ⟨n - 1, by omega⟩ x -
                  TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ x)
              (max (TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ x -
                    TauCeti.orderStatistic ⟨i + 1, by omega⟩ x)
                (TauCeti.orderStatistic ⟨i + 1, by omega⟩ x -
                  TauCeti.orderStatistic ⟨0, by omega⟩ x)) ≤ ε / 2} := by
      ext x
      simp only [Set.mem_ofPred_eq, satisfiesStarStar_iff, Set.mem_iUnion]
      exact ⟨fun ⟨_, i, hi, h⟩ ↦ ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨hn, i, hi, h⟩⟩
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun hi ↦ ?_
    exact measurableSet_le (by fun_prop) measurable_const
  · have heq : {x : Fin n → ℝ | SatisfiesStarStar ε x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, satisfiesStarStar_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h4, -⟩; exact hn h4
    rw [heq]; exact MeasurableSet.empty

end Measurability

end Papers.arxiv_2103_02756
