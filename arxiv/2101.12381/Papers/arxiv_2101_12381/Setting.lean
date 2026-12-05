module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Abadi, Vitor G. de Amorim, Sandro
   Gallo, "Potential well in Poincar\'e recurrence", arXiv:2101.12381 (v1),
   https://arxiv.org/abs/2101.12381, DOI: https://doi.org/10.3390/e23030379. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.PhiPsiMixing
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Setting, Second-Order Periodicity, and Mixing Error Terms for Potential Wells

Formalization in Lean with standard axioms of the setting, second-order periodicity framework,
and quantitative error definitions from Section 2 and Section 3 of Abadi–de Amorim–Gallo
(`arXiv:2101.12381v1`).

## Main declarations

- **Coordinate process and stationarity**: `coordProcess`,
  `measurePreserving_shift_of_isStationaryProcess`,
  `measurePreserving_shift_iterate_of_isStationaryProcess`, `measureReal_wordCylinder_infinitePi`.
- **Suffix cylinders**: `wordSuffix`, `measurableSet_wordSuffix`,
  `measurableSet_processFutureSigma_wordSuffix`, `wordCylinder_subset_wordSuffix`,
  `measureReal_wordCylinder_le_wordSuffix`, `wordSuffix_eq_suffixCylinder`.
- **Second-order periodicity**: `periodicReturnMultiples`, `escapingReturnSet`,
  `paperSecondOrderReturns`, `paperSecondOrderReturnTime`, `escapingShortReturns`,
  `secondOrderReturnTime`, together with vanishing of escaping mass on `periodicReturnMultiples`,
  the Fine–Wilf overlap bound `n ≤ 2 * j` on `escapingReturnSet` and `secondOrderReturnTime`,
  nonemptiness of `escapingReturnSet` when `0 < potentialWell μ A`, and positivity of
  `potentialWell` for stationary $\phi$-mixing processes.
- **Mixing error terms and real-time hitting sets**: `psiMixingConst`, `psiThreshold`, `psiError`,
  `phiError`, `abs_prod_sub_prod_le`, `abs_prod_sub_prod_le_max_pow`, and `hittingTimeGtReal`
  with its measurability, antitonicity, and shift-difference estimates.

## Source correspondence

- Section 2.1–2.3: `coordProcess`, `measurePreserving_shift_of_isStationaryProcess`,
  `hittingTimeGtReal`, and `ProbabilityTheory.potentialWell`.
- Section 3.1: `periodicReturnMultiples`, `escapingReturnSet`, `paperSecondOrderReturns`,
  `paperSecondOrderReturnTime`, `escapingShortReturns`, `secondOrderReturnTime`,
  `mem_escapingReturnSet_le_two_mul`, and `le_two_mul_secondOrderReturnTime`.
- Section 3.2: `psiMixingConst`, `psiThreshold`, `psiError`, `phiError`, `abs_prod_sub_prod_le`,
  and `abs_prod_sub_prod_le_max_pow`.

## Formalization notes

In Section 3.1 of `arXiv:2101.12381v1`, `paperSecondOrderReturns` restricts short escaping return
indices of an $n$-cylinder $A$ with shortest return $k = \tau(A)$ and $n = qk + r$ ($0 \le r < k$)
to $\{qk + 1, \dots, qk + r - 1\}$, assuming no escaping returns occur at indices $j \le qk$.
When $q \ge 2$, a word of length $n$ can have non-multiple overlaps $k < j \le qk$ with
$k + j - \gcd(k, j) > n$ (for instance $n = 12$, $k = 5$, $j = 9$ on
$(a, a, a, b, a, a, a, a, b, a, a, a)$), yielding escaping returns below $qk + 1$. The definitions
`escapingReturnSet`, `escapingShortReturns`, and `secondOrderReturnTime` include all escaping
return indices.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2101_12381

/-! ### Coordinate process and shift invariance -/

section CoordinateProcess

/-- Canonical coordinate process `k ↦ (y ↦ y k)` on sequence space `ℕ → α`. -/
@[expose] def coordProcess (α : Type*) : ℕ → (ℕ → α) → α := fun k y ↦ y k

/-- Definitional unfolding of `coordProcess`. -/
lemma coordProcess_def (α : Type*) :
    coordProcess α = fun k (y : ℕ → α) ↦ y k := by rfl

/-- Pointwise evaluation of `coordProcess`. -/
@[simp, grind =]
lemma coordProcess_apply {α : Type*} (k : ℕ) (y : ℕ → α) :
    coordProcess α k y = y k := by rfl

/-- For a stationary coordinate process on `ℕ → α`, the one-sided shift preserves `μ`. -/
theorem measurePreserving_shift_of_isStationaryProcess {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)}
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ) :
    MeasurePreserving (TauCeti.Probability.shift α) μ μ := by
  have hpath : TauCeti.Probability.pathLaw μ (coordProcess α) = μ :=
    TauCeti.Probability.pathLaw_coord μ
  simpa [hpath] using hstat.measurePreserving_shift

/-- For a stationary coordinate process on `ℕ → α`, every shift iterate `(shift α)^[m]`
preserves `μ`. -/
theorem measurePreserving_shift_iterate_of_isStationaryProcess {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)}
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ) (m : ℕ) :
    MeasurePreserving ((TauCeti.Probability.shift α)^[m]) μ μ :=
  (measurePreserving_shift_of_isStationaryProcess hstat).iterate m

/-- For an i.i.d. product probability measure `Measure.infinitePi (fun _ : ℕ ↦ ν)`, the measure
of `wordCylinder w` factors as the product of the single-letter probabilities `ν.real {w i}`. -/
theorem measureReal_wordCylinder_infinitePi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν]
    {n : ℕ} (w : Fin n → α) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real (SymbolicDynamics.wordCylinder w) =
      ∏ i : Fin n, ν.real {w i} := by
  let t : ℕ → Set α := fun i ↦ if hi : i < n then {w ⟨i, hi⟩} else Set.univ
  have hcyl : SymbolicDynamics.wordCylinder w = Set.pi (Finset.range n) t := by
    ext y
    simp only [SymbolicDynamics.mem_wordCylinder_iff, Set.mem_pi, t]
    refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · have hi' : i < n := Finset.mem_range.mp hi
      rw [dite_eq_left hi']
      exact h ⟨i, hi'⟩
    · have hi' := h i.val (Finset.mem_range.mpr i.isLt)
      rwa [dite_eq_left i.isLt] at hi'
  have ht : ∀ i ∈ Finset.range n, MeasurableSet (t i) := fun i hi ↦ by
    have hi' : i < n := Finset.mem_range.mp hi
    change MeasurableSet (if hi : i < n then {w ⟨i, hi⟩} else Set.univ)
    rw [dite_eq_left hi']
    exact measurableSet_singleton _
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ ν) ht
  rw [measureReal_def, hcyl, hpi, ENNReal.toReal_prod, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (ν (if hi : i.val < n then {w ⟨i.val, hi⟩} else Set.univ)).toReal = ν.real {w i}
  rw [dite_eq_left i.isLt, measureReal_def]

end CoordinateProcess

/-! ### Suffix word cylinders -/

section WordSuffix

/-- Suffix cylinder of length `min k n` for a finite word `w : Fin n → α`, defaulting to
`wordCylinder w` when `n < k`. -/
def wordSuffix {α : Type*} {n : ℕ} (w : Fin n → α) (k : ℕ) : Set (ℕ → α) :=
  if hk : k ≤ n then
    SymbolicDynamics.wordCylinder fun i : Fin k ↦ w ⟨n - k + i.val, by omega⟩
  else
    SymbolicDynamics.wordCylinder w

/-- Definitional unfolding of `wordSuffix`. -/
lemma wordSuffix_def {α : Type*} {n : ℕ} (w : Fin n → α) (k : ℕ) :
    wordSuffix w k =
      if hk : k ≤ n then
        SymbolicDynamics.wordCylinder fun i : Fin k ↦ w ⟨n - k + i.val, by omega⟩
      else
        SymbolicDynamics.wordCylinder w := by rfl

/-- Unfolding of `wordSuffix w k` when `k ≤ n`. -/
@[simp]
lemma wordSuffix_of_le {α : Type*} {n : ℕ} (w : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    wordSuffix w k =
      SymbolicDynamics.wordCylinder fun i : Fin k ↦ w ⟨n - k + i.val, by omega⟩ :=
  dite_eq_left hk

/-- Unfolding of `wordSuffix w k` when `n < k`. -/
@[simp]
lemma wordSuffix_of_lt {α : Type*} {n : ℕ} (w : Fin n → α) {k : ℕ} (hk : n < k) :
    wordSuffix w k = SymbolicDynamics.wordCylinder w :=
  dite_eq_right (not_le_of_gt hk)

/-- The length-`n` suffix of `w : Fin n → α` coincides with `wordCylinder w`. -/
lemma wordSuffix_self {α : Type*} {n : ℕ} (w : Fin n → α) :
    wordSuffix w n = SymbolicDynamics.wordCylinder w := by
  rw [wordSuffix_of_le w le_rfl]
  ext y
  simp only [SymbolicDynamics.mem_wordCylinder_iff, Nat.sub_self, zero_add]

/-- The length-`0` suffix of `w : Fin n → α` is `Set.univ`. -/
lemma wordSuffix_zero {α : Type*} {n : ℕ} (w : Fin n → α) :
    wordSuffix w 0 = Set.univ := by
  rw [wordSuffix_of_le w (Nat.zero_le n), SymbolicDynamics.wordCylinder_zero]

/-- Every `wordSuffix w k` is measurable in `ℕ → α`. -/
lemma measurableSet_wordSuffix {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : ℕ} (w : Fin n → α) (k : ℕ) : MeasurableSet (wordSuffix w k) := by
  rcases le_or_gt k n with hk | hk
  · rw [wordSuffix_of_le w hk]
    exact SymbolicDynamics.measurableSet_wordCylinder _
  · rw [wordSuffix_of_lt w hk]
    exact SymbolicDynamics.measurableSet_wordCylinder w

/-- For any `m : ℕ`, the `m`-shift preimage `(shift α)^[m] ⁻¹' wordSuffix w k` is measurable with
respect to `processFutureSigma (coordProcess α) m`. -/
lemma measurableSet_processFutureSigma_wordSuffix {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : ℕ) {n : ℕ} (w : Fin n → α) (k : ℕ) :
    MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) m]
      ((TauCeti.Probability.shift α)^[m] ⁻¹' wordSuffix w k) :=
  ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift m
    (measurableSet_wordSuffix w k)

/-- Shifting by `n - min k n` maps `wordCylinder w` into `wordSuffix w k`. -/
lemma wordCylinder_subset_wordSuffix {α : Type*} {n : ℕ} (w : Fin n → α) (k : ℕ) :
    SymbolicDynamics.wordCylinder w ⊆
      (TauCeti.Probability.shift α)^[n - min k n] ⁻¹' wordSuffix w k := by
  rcases le_or_gt k n with hk | hk
  · rw [Nat.min_eq_left hk, wordSuffix_of_le w hk]
    intro y hy
    simp only [Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
      TauCeti.Probability.shift_iterate_apply]
    intro i
    have hlt : i.val + (n - k) < n := by have := i.isLt; omega
    rw [SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨i.val + (n - k), hlt⟩]
    congr 1
    exact Fin.ext (by dsimp only; omega)
  · rw [Nat.min_eq_right hk.le, Nat.sub_self, Function.iterate_zero, Set.preimage_id,
      wordSuffix_of_lt w hk]

/-- When `k ≤ n`, shifting by `n - k` maps `wordCylinder w` into `wordSuffix w k`. -/
lemma wordCylinder_subset_preimage_shift_wordSuffix_of_le {α : Type*} {n : ℕ}
    (w : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    SymbolicDynamics.wordCylinder w ⊆
      (TauCeti.Probability.shift α)^[n - k] ⁻¹' wordSuffix w k := by
  have h := wordCylinder_subset_wordSuffix w k
  rwa [Nat.min_eq_left hk] at h

/-- For a stationary finite measure `μ` on `ℕ → α`,
`μ.real (wordCylinder w) ≤ μ.real (wordSuffix w k)`. -/
theorem measureReal_wordCylinder_le_wordSuffix {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (k : ℕ) :
    μ.real (SymbolicDynamics.wordCylinder w) ≤ μ.real (wordSuffix w k) :=
  (measureReal_mono (wordCylinder_subset_wordSuffix w k)).trans_eq
    ((measurePreserving_shift_iterate_of_isStationaryProcess hstat
      (n - min k n)).measureReal_preimage
      (measurableSet_wordSuffix w k).nullMeasurableSet)

/-- `wordSuffix` of the length-`n` prefix of `x` coincides with
`SymbolicDynamics.suffixCylinder`. -/
lemma wordSuffix_eq_suffixCylinder {α : Type*} (x : ℕ → α) (n k : ℕ) :
    wordSuffix (fun i : Fin n ↦ x i.val) k = SymbolicDynamics.suffixCylinder x n k := by
  ext y
  simp only [SymbolicDynamics.mem_suffixCylinder_iff]
  rcases le_or_gt k n with hk | hk
  · rw [wordSuffix_of_le _ hk, Nat.min_eq_left hk]
    simp only [SymbolicDynamics.mem_wordCylinder_iff]
  · rw [wordSuffix_of_lt _ hk, SymbolicDynamics.mem_wordCylinder_iff]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi : i.val < n := by have := i.isLt; omega
      simpa [Nat.min_eq_right hk.le] using h ⟨i.val, hi⟩
    · have hi : i.val < min k n := by rw [Nat.min_eq_right hk.le]; exact i.isLt
      simpa [Nat.min_eq_right hk.le] using h ⟨i.val, hi⟩

end WordSuffix

/-! ### Second-order periodicity and escaping return times -/

section SecondOrderPeriodicity

/-- Multiples `m * shortestReturn μ A` (`1 ≤ m ≤ n / shortestReturn μ A`) of the shortest return
time within horizon `n`. -/
def periodicReturnMultiples {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) : Set ℕ :=
  {j : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m ≤ n / ProbabilityTheory.shortestReturn μ A ∧
    j = m * ProbabilityTheory.shortestReturn μ A}

/-- Definitional unfolding of `periodicReturnMultiples`. -/
lemma periodicReturnMultiples_def {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) :
    periodicReturnMultiples μ A n =
      {j : ℕ | ∃ m : ℕ, 1 ≤ m ∧ m ≤ n / ProbabilityTheory.shortestReturn μ A ∧
        j = m * ProbabilityTheory.shortestReturn μ A} := by rfl

/-- Membership characterization of `periodicReturnMultiples`. -/
@[simp, grind =]
lemma mem_periodicReturnMultiples_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {n j : ℕ} :
    j ∈ periodicReturnMultiples μ A n ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n / ProbabilityTheory.shortestReturn μ A ∧
        j = m * ProbabilityTheory.shortestReturn μ A := by exact Iff.rfl

/-- Positive return indices `j ≥ 1` at which trajectories in `A` that escape `A` at
`shortestReturn μ A` can return to `A` with positive conditional probability. -/
def escapingReturnSet {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) : Set ℕ :=
  {j : ℕ | 1 ≤ j ∧ 0 < (μ[|A]).real
    (((TauCeti.Probability.shift α)^[ProbabilityTheory.shortestReturn μ A] ⁻¹' A)ᶜ ∩
      ((TauCeti.Probability.shift α)^[j] ⁻¹' A))}

/-- Definitional unfolding of `escapingReturnSet`. -/
lemma escapingReturnSet_def {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) :
    escapingReturnSet μ A =
      {j : ℕ | 1 ≤ j ∧ 0 < (μ[|A]).real
        (((TauCeti.Probability.shift α)^[ProbabilityTheory.shortestReturn μ A] ⁻¹' A)ᶜ ∩
          ((TauCeti.Probability.shift α)^[j] ⁻¹' A))} := by rfl

/-- Membership characterization of `escapingReturnSet`. -/
@[simp, grind =]
lemma mem_escapingReturnSet_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {j : ℕ} :
    j ∈ escapingReturnSet μ A ↔
      1 ≤ j ∧ 0 < (μ[|A]).real
        (((TauCeti.Probability.shift α)^[ProbabilityTheory.shortestReturn μ A] ⁻¹' A)ᶜ ∩
          ((TauCeti.Probability.shift α)^[j] ⁻¹' A)) := by exact Iff.rfl

/-- Short return index set in the remainder interval `{qk + 1, ..., qk + r - 1}` where
`k = shortestReturn μ A`, `q = n / k`, and `r = n % k`. -/
def paperSecondOrderReturns {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) : Set ℕ :=
  {j : ℕ |
    (n / ProbabilityTheory.shortestReturn μ A) * ProbabilityTheory.shortestReturn μ A + 1 ≤ j ∧
      j ≤ (n / ProbabilityTheory.shortestReturn μ A) * ProbabilityTheory.shortestReturn μ A +
        (n % ProbabilityTheory.shortestReturn μ A) - 1 ∧
      0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[j] ⁻¹' A)}

/-- Definitional unfolding of `paperSecondOrderReturns`. -/
lemma paperSecondOrderReturns_def {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) :
    paperSecondOrderReturns μ A n =
      {j : ℕ |
        (n / ProbabilityTheory.shortestReturn μ A) * ProbabilityTheory.shortestReturn μ A + 1 ≤ j ∧
          j ≤ (n / ProbabilityTheory.shortestReturn μ A) * ProbabilityTheory.shortestReturn μ A +
            (n % ProbabilityTheory.shortestReturn μ A) - 1 ∧
          0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[j] ⁻¹' A)} := by rfl

/-- Membership characterization of `paperSecondOrderReturns`. -/
@[simp, grind =]
lemma mem_paperSecondOrderReturns_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {n j : ℕ} :
    j ∈ paperSecondOrderReturns μ A n ↔
      (n / ProbabilityTheory.shortestReturn μ A) * ProbabilityTheory.shortestReturn μ A + 1 ≤ j ∧
        j ≤ (n / ProbabilityTheory.shortestReturn μ A) * ProbabilityTheory.shortestReturn μ A +
          (n % ProbabilityTheory.shortestReturn μ A) - 1 ∧
        0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[j] ⁻¹' A) := by exact Iff.rfl

/-- Second-order return time defined using `paperSecondOrderReturns` when nonempty and falling
back to `sInf (escapingReturnSet μ A)` otherwise. -/
def paperSecondOrderReturnTime {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) : ℕ :=
  @ite ℕ (paperSecondOrderReturns μ A n).Nonempty (Classical.propDecidable _)
    (sInf (paperSecondOrderReturns μ A n)) (sInf (escapingReturnSet μ A))

/-- Definitional unfolding of `paperSecondOrderReturnTime`. -/
lemma paperSecondOrderReturnTime_def {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) :
    paperSecondOrderReturnTime μ A n =
      @ite ℕ (paperSecondOrderReturns μ A n).Nonempty (Classical.propDecidable _)
        (sInf (paperSecondOrderReturns μ A n)) (sInf (escapingReturnSet μ A)) := by rfl

/-- When `paperSecondOrderReturns μ A n` is nonempty, `paperSecondOrderReturnTime` equals its
infimum. -/
@[simp]
lemma paperSecondOrderReturnTime_of_nonempty {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {n : ℕ}
    (hne : (paperSecondOrderReturns μ A n).Nonempty) :
    paperSecondOrderReturnTime μ A n = sInf (paperSecondOrderReturns μ A n) := by
  rw [paperSecondOrderReturnTime_def]
  split_ifs
  rfl

/-- When `paperSecondOrderReturns μ A n` is empty, `paperSecondOrderReturnTime` falls back to
`sInf (escapingReturnSet μ A)`. -/
@[simp]
lemma paperSecondOrderReturnTime_of_not_nonempty {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {n : ℕ}
    (hne : ¬ (paperSecondOrderReturns μ A n).Nonempty) :
    paperSecondOrderReturnTime μ A n = sInf (escapingReturnSet μ A) := by
  rw [paperSecondOrderReturnTime_def]
  split_ifs
  rfl

/-- Escaping short return indices strictly below `n`. -/
def escapingShortReturns {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) : Set ℕ :=
  {j : ℕ | j ∈ escapingReturnSet μ A ∧ j < n}

/-- Definitional unfolding of `escapingShortReturns`. -/
lemma escapingShortReturns_def {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) :
    escapingShortReturns μ A n = {j : ℕ | j ∈ escapingReturnSet μ A ∧ j < n} := by rfl

/-- Membership characterization of `escapingShortReturns`. -/
@[simp, grind =]
lemma mem_escapingShortReturns_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {n j : ℕ} :
    j ∈ escapingShortReturns μ A n ↔ j ∈ escapingReturnSet μ A ∧ j < n := by exact Iff.rfl

/-- Second-order return time `n_A = inf (escapingReturnSet μ A)`, the first return time to `A`
among trajectories escaping `A` at `shortestReturn μ A`. -/
def secondOrderReturnTime {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) : ℕ :=
  sInf (escapingReturnSet μ A)

/-- Definitional unfolding of `secondOrderReturnTime`. -/
lemma secondOrderReturnTime_def {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) :
    secondOrderReturnTime μ A = sInf (escapingReturnSet μ A) := by rfl

private lemma hasPeriod_ofFn_of_nonempty_inter {α : Type*} {n p : ℕ} {w : Fin n → α}
    (hne : (SymbolicDynamics.wordCylinder w ∩
      (TauCeti.Probability.shift α)^[p] ⁻¹' SymbolicDynamics.wordCylinder w).Nonempty) :
    List.HasPeriod (List.ofFn w) p := by
  obtain ⟨y, hyA, hypA⟩ := hne
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  have hin : i < n := by simp only [List.length_ofFn] at hi; omega
  have hipn : i + p < n := by simp only [List.length_ofFn] at hi; omega
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left hin, dite_eq_left hipn]
  have hy2 : y (i + p) = w ⟨i + p, hipn⟩ :=
    SymbolicDynamics.mem_wordCylinder_iff.mp hyA ⟨i + p, hipn⟩
  have hy3 : y (i + p) = w ⟨i, hin⟩ := by
    simpa [TauCeti.Probability.shift_iterate_apply] using
      SymbolicDynamics.mem_wordCylinder_iff.mp hypA ⟨i, hin⟩
  exact congrArg some (hy3.symm.trans hy2)

private lemma word_eq_of_hasPeriod_of_sub_eq_mul {α : Type*} {n d : ℕ} {w : Fin n → α}
    (hper : List.HasPeriod (List.ofFn w) d)
    {i j : ℕ} (s : ℕ) (hi : i < n) (hj : j < n) (hij : j = i + s * d) :
    w ⟨i, hi⟩ = w ⟨j, hj⟩ := by
  induction s generalizing j with
  | zero =>
    simp only [zero_mul, add_zero] at hij
    subst hij
    rfl
  | succ s ih =>
    have hmul : (s + 1) * d = s * d + d := Nat.succ_mul s d
    have hj' : i + s * d < n := by omega
    have hstep : w ⟨i + s * d, hj'⟩ = w ⟨j, hj⟩ := by
      have hlt : i + s * d < (List.ofFn w).length - d := by
        simp only [List.length_ofFn]
        omega
      have hget := (List.hasPeriod_iff_getElem?.mp hper) (i + s * d) hlt
      have heq_idx : i + s * d + d = j := by omega
      have hj_lt : i + s * d + d < n := by omega
      rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left hj', dite_eq_left hj_lt] at hget
      have hfin : (⟨i + s * d + d, hj_lt⟩ : Fin n) = ⟨j, hj⟩ := Fin.ext heq_idx
      rw [hfin] at hget
      exact Option.some.inj hget
    exact (ih hj' rfl).trans hstep

/-- Conditional measure of escaping returns at any `j ∈ periodicReturnMultiples μ A n` is zero
for any word cylinder `A = wordCylinder w`. -/
theorem cond_measureReal_inter_compl_shift_shortestReturn_eq_zero_of_mem_periodicReturnMultiples
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    {j : ℕ} (hj : j ∈ periodicReturnMultiples μ (SymbolicDynamics.wordCylinder w) n) :
    (μ[|SymbolicDynamics.wordCylinder w]).real
      (((TauCeti.Probability.shift α)^[ProbabilityTheory.shortestReturn μ
          (SymbolicDynamics.wordCylinder w)] ⁻¹' SymbolicDynamics.wordCylinder w)ᶜ ∩
        ((TauCeti.Probability.shift α)^[j] ⁻¹' SymbolicDynamics.wordCylinder w)) = 0 := by
  set A := SymbolicDynamics.wordCylinder w
  set k := ProbabilityTheory.shortestReturn μ A
  have hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ :=
    measurePreserving_shift_of_isStationaryProcess hstat
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hk1 : 1 ≤ k := ProbabilityTheory.shortestReturn_pos hmp hAm hA0
  have hk_pos : 0 < μ.real (A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A) :=
    ProbabilityTheory.measureReal_inter_shortestReturn_pos hmp hAm hA0
  have hk_ne : (A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hk_pos
    exact lt_irrefl 0 hk_pos
  have hper_k : List.HasPeriod (List.ofFn w) k := hasPeriod_ofFn_of_nonempty_inter hk_ne
  obtain ⟨m, hm1, hmn, rfl⟩ := mem_periodicReturnMultiples_iff.mp hj
  have hmk_le : m * k ≤ n := (Nat.le_div_iff_mul_le hk1).mp hmn
  have hsub : A ∩ (TauCeti.Probability.shift α)^[m * k] ⁻¹' A ⊆
      (TauCeti.Probability.shift α)^[k] ⁻¹' A := by
    intro y ⟨hyA, hymkA⟩
    simp only [A, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
      TauCeti.Probability.shift_iterate_apply] at hyA hymkA ⊢
    intro i
    rcases lt_or_ge (i.val + k) n with hik | hik
    · rw [hyA ⟨i.val + k, hik⟩]
      exact (word_eq_of_hasPeriod_of_sub_eq_mul hper_k 1 i.isLt hik (by omega)).symm
    · have hk_mk : k ≤ m * k := Nat.le_mul_of_pos_left k hm1
      have hi' : i.val + k - m * k < n := by have := i.isLt; omega
      have hymk := hymkA ⟨i.val + k - m * k, hi'⟩
      have heq_idx : i.val + k - m * k + m * k = i.val + k := by omega
      rw [heq_idx] at hymk
      rw [hymk]
      have hmk_eq : m * k = (m - 1) * k + k := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hk_mk]
      exact word_eq_of_hasPeriod_of_sub_eq_mul hper_k (m - 1) hi' i.isLt (by omega)
  have hempty : A ∩ (((TauCeti.Probability.shift α)^[k] ⁻¹' A)ᶜ ∩
      ((TauCeti.Probability.shift α)^[m * k] ⁻¹' A)) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyA hnot hyj
    exact hnot (hsub ⟨hyA, hyj⟩)
  rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, hempty, measure_empty, mul_zero,
    ENNReal.toReal_zero]

/-- Every element of `escapingReturnSet μ A` is strictly greater than `shortestReturn μ A`. -/
theorem mem_escapingReturnSet_gt_shortestReturn {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {j : ℕ} (hj : j ∈ escapingReturnSet μ A) :
    ProbabilityTheory.shortestReturn μ A < j := by
  obtain ⟨hj1, hjpos⟩ := mem_escapingReturnSet_iff.mp hj
  have hle : ProbabilityTheory.shortestReturn μ A ≤ j := by
    rw [ProbabilityTheory.shortestReturn_def]
    exact Nat.sInf_le ⟨hj1, hjpos.trans_le (measureReal_mono Set.inter_subset_right)⟩
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  simp at hjpos

/-- Fine–Wilf overlap dichotomy: for a word cylinder `A = wordCylinder w` of length `n` with
`μ A ≠ 0` under a stationary finite measure `μ`, every `j ∈ escapingReturnSet μ A` satisfies
`n + 1 ≤ 2 * j`. -/
theorem succ_le_two_mul_of_mem_escapingReturnSet {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    {j : ℕ} (hj : j ∈ escapingReturnSet μ (SymbolicDynamics.wordCylinder w)) :
    n + 1 ≤ 2 * j := by
  by_contra hlt
  have h2jn : 2 * j ≤ n := by omega
  set A := SymbolicDynamics.wordCylinder w
  set k := ProbabilityTheory.shortestReturn μ A
  have hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ :=
    measurePreserving_shift_of_isStationaryProcess hstat
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hk1 : 1 ≤ k := ProbabilityTheory.shortestReturn_pos hmp hAm hA0
  have hkj : k < j := mem_escapingReturnSet_gt_shortestReturn hj
  have hk_pos : 0 < μ.real (A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A) :=
    ProbabilityTheory.measureReal_inter_shortestReturn_pos hmp hAm hA0
  have hk_ne : (A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hk_pos
    exact lt_irrefl 0 hk_pos
  have hj_cond_pos : 0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[j] ⁻¹' A) :=
    (mem_escapingReturnSet_iff.mp hj).2.trans_le (measureReal_mono Set.inter_subset_right)
  have hj_ne : (A ∩ (TauCeti.Probability.shift α)^[j] ⁻¹' A).Nonempty := by
    by_contra hempty
    have h0 : (μ[|A]).real ((TauCeti.Probability.shift α)^[j] ⁻¹' A) = 0 := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ,
        Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty, mul_zero, ENNReal.toReal_zero]
    exact lt_irrefl 0 (h0 ▸ hj_cond_pos)
  have hper_k : List.HasPeriod (List.ofFn w) k := hasPeriod_ofFn_of_nonempty_inter hk_ne
  have hper_j : List.HasPeriod (List.ofFn w) j := hasPeriod_ofFn_of_nonempty_inter hj_ne
  set d := Nat.gcd k j
  have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left j hk1
  have hdk : d ≤ k := Nat.le_of_dvd hk1 (Nat.gcd_dvd_left k j)
  have hlen : k + j - d ≤ (List.ofFn w).length := by
    simp only [List.length_ofFn]
    omega
  have hper_d : List.HasPeriod (List.ofFn w) d := hper_k.gcd hper_j hlen
  have hsub_d : A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A ⊆
      A ∩ (TauCeti.Probability.shift α)^[d] ⁻¹' A := by
    intro y ⟨hyA, hykA⟩
    refine ⟨hyA, ?_⟩
    simp only [A, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
      TauCeti.Probability.shift_iterate_apply] at hyA hykA ⊢
    intro i
    rcases lt_or_ge (i.val + d) n with hid | hid
    · rw [hyA ⟨i.val + d, hid⟩]
      exact (word_eq_of_hasPeriod_of_sub_eq_mul hper_d 1 i.isLt hid (by omega)).symm
    · have hi' : i.val + d - k < n := by have := i.isLt; omega
      have hyk := hykA ⟨i.val + d - k, hi'⟩
      have heq_idx : i.val + d - k + k = i.val + d := by omega
      rw [heq_idx] at hyk
      rw [hyk]
      obtain ⟨qk, hqk⟩ := Nat.gcd_dvd_left k j
      change k = d * qk at hqk
      have hqk1 : 1 ≤ qk := by
        by_contra h0
        have hqk0 : qk = 0 := by omega
        rw [hqk0, mul_zero] at hqk
        omega
      have hk_eq : k = (qk - 1) * d + d := by
        rw [Nat.sub_mul, one_mul, mul_comm qk d, ← hqk, Nat.sub_add_cancel hdk]
      exact word_eq_of_hasPeriod_of_sub_eq_mul hper_d (qk - 1) hi' i.isLt (by omega)
  have hd_pos : 0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[d] ⁻¹' A) := by
    have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    have hle_meas : μ.real (A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A) ≤
        μ.real (A ∩ (TauCeti.Probability.shift α)^[d] ⁻¹' A) := measureReal_mono hsub_d
    rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    exact mul_pos (inv_pos.mpr hApos) (hk_pos.trans_le hle_meas)
  have hkd : k ≤ d := by
    dsimp only [k]; rw [ProbabilityTheory.shortestReturn_def]; exact Nat.sInf_le ⟨hd1, hd_pos⟩
  have hdk_eq : d = k := le_antisymm hdk hkd
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right k j
  change j = d * m at hm
  rw [hdk_eq, mul_comm] at hm
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hm
    omega
  have hmn : m ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
  have hj_mem : j ∈ periodicReturnMultiples μ A n := ⟨m, hm1, hmn, hm⟩
  have hj_zero :=
    cond_measureReal_inter_compl_shift_shortestReturn_eq_zero_of_mem_periodicReturnMultiples
      hstat w hA0 hj_mem
  exact lt_irrefl 0 (hj_zero ▸ (mem_escapingReturnSet_iff.mp hj).2)

/-- Fine–Wilf overlap dichotomy: for a word cylinder `A = wordCylinder w` of length `n` with
`μ A ≠ 0` under a stationary finite measure `μ`, every `j ∈ escapingReturnSet μ A` satisfies
`n ≤ 2 * j`. -/
theorem mem_escapingReturnSet_le_two_mul {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    {j : ℕ} (hj : j ∈ escapingReturnSet μ (SymbolicDynamics.wordCylinder w)) :
    n ≤ 2 * j :=
  Nat.le_of_succ_le (succ_le_two_mul_of_mem_escapingReturnSet hstat w hA0 hj)

/-- Every element of `paperSecondOrderReturns μ A n` belongs to `escapingShortReturns μ A n`
when `A = wordCylinder w` and `μ` is stationary finite with `μ A ≠ 0`. -/
theorem paperSecondOrderReturns_subset_escapingShortReturns {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0) :
    paperSecondOrderReturns μ (SymbolicDynamics.wordCylinder w) n ⊆
      escapingShortReturns μ (SymbolicDynamics.wordCylinder w) n := by
  intro j hj
  obtain ⟨hj_lo, hj_hi, hj_pos⟩ := mem_paperSecondOrderReturns_iff.mp hj
  set A := SymbolicDynamics.wordCylinder w
  set k := ProbabilityTheory.shortestReturn μ A
  change (n / k) * k + 1 ≤ j at hj_lo
  change j ≤ (n / k) * k + (n % k) - 1 at hj_hi
  have hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ :=
    measurePreserving_shift_of_isStationaryProcess hstat
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hk1 : 1 ≤ k := ProbabilityTheory.shortestReturn_pos hmp hAm hA0
  have hdiv_mod : (n / k) * k + n % k = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n k
  have hr_pos : 1 ≤ n % k := by omega
  have hjn : j < n := by omega
  have hkj : k < j := by
    by_contra hle
    have hjk : j ≤ k := not_lt.mp hle
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · have hq0 : n / k = 0 := by
        by_contra hq
        have : 1 ≤ n / k := Nat.one_le_iff_ne_zero.mpr hq
        have : k ≤ (n / k) * k := Nat.le_mul_of_pos_left k this
        omega
      have hmod_lt : n % k < k := Nat.mod_lt n (by omega)
      rw [hq0, zero_mul, zero_add] at hj_hi
      omega
    · have hj1 : 1 ≤ j := by omega
      have : k ≤ j := by
        dsimp only [k]; rw [ProbabilityTheory.shortestReturn_def]; exact Nat.sInf_le ⟨hj1, hj_pos⟩
      omega
  have hj1 : 1 ≤ j := by omega
  refine mem_escapingShortReturns_iff.mpr ⟨mem_escapingReturnSet_iff.mpr ⟨hj1, ?_⟩, hjn⟩
  by_contra hnot_pos
  have hesc0 : (μ[|A]).real
      (((TauCeti.Probability.shift α)^[k] ⁻¹' A)ᶜ ∩ ((TauCeti.Probability.shift α)^[j] ⁻¹' A)) =
      0 := le_antisymm (not_lt.mp hnot_pos) measureReal_nonneg
  have hAm_k : MeasurableSet ((TauCeti.Probability.shift α)^[k] ⁻¹' A) :=
    hAm.preimage (TauCeti.Probability.measurable_shift_iterate k)
  have hAm_j : MeasurableSet ((TauCeti.Probability.shift α)^[j] ⁻¹' A) :=
    hAm.preimage (TauCeti.Probability.measurable_shift_iterate j)
  have hsplit : (μ[|A]).real ((TauCeti.Probability.shift α)^[j] ⁻¹' A) =
      (μ[|A]).real (((TauCeti.Probability.shift α)^[k] ⁻¹' A) ∩
        ((TauCeti.Probability.shift α)^[j] ⁻¹' A)) +
      (μ[|A]).real (((TauCeti.Probability.shift α)^[k] ⁻¹' A)ᶜ ∩
        ((TauCeti.Probability.shift α)^[j] ⁻¹' A)) := by
    have heq : (TauCeti.Probability.shift α)^[j] ⁻¹' A =
        (((TauCeti.Probability.shift α)^[k] ⁻¹' A) ∩ ((TauCeti.Probability.shift α)^[j] ⁻¹' A)) ∪
        (((TauCeti.Probability.shift α)^[k] ⁻¹' A)ᶜ ∩
          ((TauCeti.Probability.shift α)^[j] ⁻¹' A)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    conv_lhs => rw [heq]
    exact measureReal_union
      (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left)
      (hAm_k.compl.inter hAm_j)
  rw [hesc0, add_zero] at hsplit
  have hkj_pos : 0 < (μ[|A]).real (((TauCeti.Probability.shift α)^[k] ⁻¹' A) ∩
      ((TauCeti.Probability.shift α)^[j] ⁻¹' A)) := hsplit ▸ hj_pos
  have hkj_ne : (A ∩ ((TauCeti.Probability.shift α)^[k] ⁻¹' A ∩
      (TauCeti.Probability.shift α)^[j] ⁻¹' A)).Nonempty := by
    by_contra hempty
    have h0 : (μ[|A]).real (((TauCeti.Probability.shift α)^[k] ⁻¹' A) ∩
        ((TauCeti.Probability.shift α)^[j] ⁻¹' A)) = 0 := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ,
        Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty, mul_zero, ENNReal.toReal_zero]
    exact lt_irrefl 0 (h0 ▸ hkj_pos)
  obtain ⟨y, hyA, hykA, hyjA⟩ := hkj_ne
  let u : Fin (k + n) → α := fun i ↦ y i.val
  have hper_k : List.HasPeriod (List.ofFn u) k := by
    rw [List.hasPeriod_iff_getElem?]
    intro i hi
    have hikn : i < k + n := by simp only [List.length_ofFn] at hi; omega
    have hik : i + k < k + n := by simp only [List.length_ofFn] at hi; omega
    have hin : i < n := by simp only [List.length_ofFn] at hi; omega
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left hikn, dite_eq_left hik]
    have hy1 : y i = w ⟨i, hin⟩ := SymbolicDynamics.mem_wordCylinder_iff.mp hyA ⟨i, hin⟩
    have hy2 : y (i + k) = w ⟨i, hin⟩ := by
      simpa [TauCeti.Probability.shift_iterate_apply] using
        SymbolicDynamics.mem_wordCylinder_iff.mp hykA ⟨i, hin⟩
    exact congrArg some (hy1.trans hy2.symm)
  have hper_j : List.HasPeriod (List.ofFn u) j := by
    rw [List.hasPeriod_iff_getElem?]
    intro i hi
    have hikn : i < k + n := by simp only [List.length_ofFn] at hi; omega
    have hij : i + j < k + n := by simp only [List.length_ofFn] at hi; omega
    have hin : i < n := by simp only [List.length_ofFn] at hi; omega
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left hikn, dite_eq_left hij]
    have hy1 : y i = w ⟨i, hin⟩ := SymbolicDynamics.mem_wordCylinder_iff.mp hyA ⟨i, hin⟩
    have hy2 : y (i + j) = w ⟨i, hin⟩ := by
      simpa [TauCeti.Probability.shift_iterate_apply] using
        SymbolicDynamics.mem_wordCylinder_iff.mp hyjA ⟨i, hin⟩
    exact congrArg some (hy1.trans hy2.symm)
  set d := Nat.gcd k j
  have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left j hk1
  have hdk : d ≤ k := Nat.le_of_dvd hk1 (Nat.gcd_dvd_left k j)
  have hlen : k + j - d ≤ (List.ofFn u).length := by
    simp only [List.length_ofFn]
    omega
  have hper_d : List.HasPeriod (List.ofFn u) d := hper_k.gcd hper_j hlen
  have hsub_d : A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A ⊆
      A ∩ (TauCeti.Probability.shift α)^[d] ⁻¹' A := by
    intro z ⟨hzA, hzkA⟩
    refine ⟨hzA, ?_⟩
    simp only [A, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
      TauCeti.Probability.shift_iterate_apply] at hzA hzkA ⊢
    intro i
    have hid_kn : i.val + d < k + n := by have := i.isLt; omega
    have hi_kn : i.val < k + n := by have := i.isLt; omega
    have hud : u ⟨i.val, hi_kn⟩ = u ⟨i.val + d, hid_kn⟩ :=
      word_eq_of_hasPeriod_of_sub_eq_mul hper_d 1 hi_kn hid_kn (by omega)
    have hy_eq : y i.val = w i := SymbolicDynamics.mem_wordCylinder_iff.mp hyA i
    have hz_eq : z (i.val + d) = y (i.val + d) := by
      rcases lt_or_ge (i.val + d) n with hid | hid
      · rw [hzA ⟨i.val + d, hid⟩, SymbolicDynamics.mem_wordCylinder_iff.mp hyA ⟨i.val + d, hid⟩]
      · have hi' : i.val + d - k < n := by have := i.isLt; omega
        have hzk := hzkA ⟨i.val + d - k, hi'⟩
        have hyk := SymbolicDynamics.mem_wordCylinder_iff.mp hykA ⟨i.val + d - k, hi'⟩
        simp only [TauCeti.Probability.shift_iterate_apply] at hyk
        have heq_idx : i.val + d - k + k = i.val + d := by omega
        rw [heq_idx] at hzk hyk
        exact hzk.trans hyk.symm
    dsimp [u] at hud
    rw [hz_eq, ← hud, hy_eq]
  have hd_pos : 0 < (μ[|A]).real ((TauCeti.Probability.shift α)^[d] ⁻¹' A) := by
    have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    have hk_pos_meas := ProbabilityTheory.measureReal_inter_shortestReturn_pos hmp hAm hA0
    rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    exact mul_pos (inv_pos.mpr hApos) (hk_pos_meas.trans_le (measureReal_mono hsub_d))
  have hkd : k ≤ d := by
    dsimp only [k]; rw [ProbabilityTheory.shortestReturn_def]; exact Nat.sInf_le ⟨hd1, hd_pos⟩
  have hdk_eq : d = k := le_antisymm hdk hkd
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right k j
  change j = d * m at hm
  rw [hdk_eq, mul_comm] at hm
  have hlt_m : n / k < m := by
    by_contra hle
    have hm_le : m ≤ n / k := not_lt.mp hle
    have : m * k ≤ (n / k) * k := Nat.mul_le_mul_right k hm_le
    omega
  have : (n / k + 1) * k ≤ m * k := Nat.mul_le_mul_right k hlt_m
  have hmod_lt : n % k < k := Nat.mod_lt n (by omega)
  rw [add_mul, one_mul] at this
  omega

/-- If `0 < potentialWell μ A` for a measurable set `A` under a stationary finite measure `μ`,
then `escapingReturnSet μ A` is nonempty. -/
theorem exists_mem_escapingReturnSet_of_potentialWell_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hρ : 0 < ProbabilityTheory.potentialWell μ A) :
    (escapingReturnSet μ A).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hA0 : μ A ≠ 0 := by
    intro h0
    have hcond0 : μ[|A] = 0 := ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0
    have hρ0 : ProbabilityTheory.potentialWell μ A = 0 := by
      rw [ProbabilityTheory.potentialWell_def, hcond0]
      simp
    exact lt_irrefl 0 (hρ0 ▸ hρ)
  have hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ :=
    measurePreserving_shift_of_isStationaryProcess hstat
  have hk1 : 1 ≤ ProbabilityTheory.shortestReturn μ A :=
    ProbabilityTheory.shortestReturn_pos hmp hA hA0
  set k := ProbabilityTheory.shortestReturn μ A
  have hcons := hmp.conservative
  have hinf0 : μ ({y ∈ A | ∀ m ≥ 1, (TauCeti.Probability.shift α)^[m] y ∉ A}) = 0 :=
    hcons.measure_mem_forall_ge_image_notMem_eq_zero hA.nullMeasurableSet 1
  have hcond_inf0 : (μ[|A]) {y | ProbabilityTheory.hittingTime A y = ⊤} = 0 := by
    rw [ProbabilityTheory.cond_apply hA μ]
    have hsub : A ∩ {y | ProbabilityTheory.hittingTime A y = ⊤} ⊆
        {y ∈ A | ∀ m ≥ 1, (TauCeti.Probability.shift α)^[m] y ∉ A} := by
      intro y ⟨hyA, hytop⟩
      refine ⟨hyA, fun m hm hmA ↦ ?_⟩
      have hle : ProbabilityTheory.hittingTime A y ≤ (m : ℕ∞) := by
        rw [ProbabilityTheory.hittingTime_def]
        exact sInf_le ⟨m, ⟨hm, hmA⟩, rfl⟩
      rw [hytop] at hle
      exact ENat.natCast_ne_top m (top_unique hle)
    rw [measure_mono_null hsub hinf0, mul_zero]
  have hpiece0 : ∀ j : ℕ,
      (μ[|A]) (if 1 ≤ j then
        ((TauCeti.Probability.shift α)^[k] ⁻¹' A)ᶜ ∩ ((TauCeti.Probability.shift α)^[j] ⁻¹' A)
      else ∅) = 0 := by
    intro j
    split_ifs with hj1
    · have hnot : j ∉ escapingReturnSet μ A := by rw [hempty]; exact Set.notMem_empty j
      rw [mem_escapingReturnSet_iff, not_and, not_lt] at hnot
      exact (measureReal_eq_zero_iff (measure_ne_top μ[|A] _)).mp
        (le_antisymm (hnot hj1) measureReal_nonneg)
    · exact measure_empty
  have hsub_union : {y | (k : ℕ∞) < ProbabilityTheory.hittingTime A y} ⊆
      {y | ProbabilityTheory.hittingTime A y = ⊤} ∪
        ⋃ j : ℕ, (if 1 ≤ j then
          ((TauCeti.Probability.shift α)^[k] ⁻¹' A)ᶜ ∩ ((TauCeti.Probability.shift α)^[j] ⁻¹' A)
        else ∅) := by
    intro y hy
    by_cases hytop : ProbabilityTheory.hittingTime A y = ⊤
    · exact Or.inl hytop
    · refine Or.inr ?_
      obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hytop
      obtain ⟨hj1, hjA, _⟩ := ProbabilityTheory.hittingTime_eq_iff.mp hj.symm
      have hk_not : (TauCeti.Probability.shift α)^[k] y ∉ A :=
        (ProbabilityTheory.hittingTime_gt_iff.mp hy) k hk1 le_rfl
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      split_ifs
      exact ⟨hk_not, hjA⟩
  have hnull : (μ[|A]) {y | (k : ℕ∞) < ProbabilityTheory.hittingTime A y} = 0 :=
    measure_mono_null hsub_union (measure_union_null hcond_inf0 (measure_iUnion_null hpiece0))
  have hρ0 : ProbabilityTheory.potentialWell μ A = 0 := by
    rw [ProbabilityTheory.potentialWell_def, measureReal_def, hnull, ENNReal.toReal_zero]
  exact lt_irrefl 0 (hρ0 ▸ hρ)

/-- For a stationary $\phi$-mixing probability measure `μ` and a word cylinder `A = wordCylinder w`
with `0 < μ.real A < 1`, the potential well `potentialWell μ A` is strictly positive. -/
theorem potentialWell_pos_of_isProcessPhiMixing {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α)
    (hA_pos : 0 < μ.real (SymbolicDynamics.wordCylinder w))
    (hA_lt : μ.real (SymbolicDynamics.wordCylinder w) < 1) :
    0 < ProbabilityTheory.potentialWell μ (SymbolicDynamics.wordCylinder w) := by
  set A := SymbolicDynamics.wordCylinder w
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hA0 : μ A ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hA_pos
    exact lt_irrefl 0 hA_pos
  have hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ :=
    measurePreserving_shift_of_isStationaryProcess hstat
  set k := ProbabilityTheory.shortestReturn μ A
  have hk1 : 1 ≤ k := ProbabilityTheory.shortestReturn_pos hmp hAm hA0
  by_contra hnot_pos
  have hρ0 : ProbabilityTheory.potentialWell μ A = 0 :=
    le_antisymm (not_lt.mp hnot_pos) (ProbabilityTheory.potentialWell_nonneg μ A)
  have hone : μ.real (A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A) = μ.real A := by
    have h := ProbabilityTheory.one_sub_potentialWell_eq hmp hAm hA0
    rw [hρ0, sub_zero] at h
    exact (div_eq_one_iff_eq hA_pos.ne').mp h.symm
  have hdiff0 : μ.real (A \ (TauCeti.Probability.shift α)^[k] ⁻¹' A) = 0 := by
    have heq : A \ (TauCeti.Probability.shift α)^[k] ⁻¹' A =
        A \ (A ∩ (TauCeti.Probability.shift α)^[k] ⁻¹' A) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [heq, measureReal_sdiff Set.inter_subset_left
      (hAm.inter (hAm.preimage (TauCeti.Probability.measurable_shift_iterate k))), hone, sub_self]
  have hall : ∀ m : ℕ, μ.real (A ∩ (TauCeti.Probability.shift α)^[m * k] ⁻¹' A) = μ.real A := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      refine le_antisymm (measureReal_mono Set.inter_subset_left) ?_
      have hsub : A ∩ (TauCeti.Probability.shift α)^[m * k] ⁻¹' A ⊆
          (A ∩ (TauCeti.Probability.shift α)^[(m + 1) * k] ⁻¹' A) ∪
          ((TauCeti.Probability.shift α)^[m * k] ⁻¹'
            (A \ (TauCeti.Probability.shift α)^[k] ⁻¹' A)) := by
        intro y ⟨hyA, hymkA⟩
        by_cases hym1A : y ∈ (TauCeti.Probability.shift α)^[(m + 1) * k] ⁻¹' A
        · exact Or.inl ⟨hyA, hym1A⟩
        · refine Or.inr ?_
          simp only [Set.mem_preimage, Set.mem_sdiff] at hymkA hym1A ⊢
          refine ⟨hymkA, fun hyk ↦ hym1A ?_⟩
          have heq_it : (m + 1) * k = k + m * k := by ring
          rw [heq_it, Function.iterate_add_apply]
          exact hyk
      have hpre0 : μ.real ((TauCeti.Probability.shift α)^[m * k] ⁻¹'
          (A \ (TauCeti.Probability.shift α)^[k] ⁻¹' A)) = 0 := by
        have hdm : MeasurableSet (A \ (TauCeti.Probability.shift α)^[k] ⁻¹' A) :=
          hAm.diff (hAm.preimage (TauCeti.Probability.measurable_shift_iterate k))
        rw [(measurePreserving_shift_iterate_of_isStationaryProcess hstat
          (m * k)).measureReal_preimage hdm.nullMeasurableSet, hdiff0]
      calc μ.real A = μ.real (A ∩ (TauCeti.Probability.shift α)^[m * k] ⁻¹' A) := ih.symm
        _ ≤ μ.real ((A ∩ (TauCeti.Probability.shift α)^[(m + 1) * k] ⁻¹' A) ∪
              ((TauCeti.Probability.shift α)^[m * k] ⁻¹'
                (A \ (TauCeti.Probability.shift α)^[k] ⁻¹' A))) := measureReal_mono hsub
        _ ≤ μ.real (A ∩ (TauCeti.Probability.shift α)^[(m + 1) * k] ⁻¹' A) +
              μ.real ((TauCeti.Probability.shift α)^[m * k] ⁻¹'
                (A \ (TauCeti.Probability.shift α)^[k] ⁻¹' A)) := measureReal_union_le _ _
        _ = μ.real (A ∩ (TauCeti.Probability.shift α)^[(m + 1) * k] ⁻¹' A) := by
              rw [hpre0, add_zero]
  obtain ⟨g, hg⟩ := ((tendsto_order.1 (ProbabilityTheory.isProcessPhiMixing_iff.mp hphi)).2
    (1 - μ.real A) (sub_pos.mpr hA_lt)).exists
  set m := n + g + 1
  have hlag : n - 1 + (g + 1) ≤ m * k := by
    have : m * 1 ≤ m * k := Nat.mul_le_mul_left m hk1
    omega
  have hB_meas : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (n - 1 + (g + 1))] ((TauCeti.Probability.shift α)^[m * k] ⁻¹' A) :=
    ProbabilityTheory.processFutureSigma_anti (coordProcess α) hlag _
      (ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift (m * k) hAm)
  have hphi_bd := ProbabilityTheory.abs_cond_sub_le_phiMixingCoeff
    (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder w) hAm hA0 hB_meas
  have hcond1 : (μ[|A]).real ((TauCeti.Probability.shift α)^[m * k] ⁻¹' A) = 1 := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hall m,
      inv_mul_cancel₀ hA_pos.ne']
  have hshiftA : μ.real ((TauCeti.Probability.shift α)^[m * k] ⁻¹' A) = μ.real A :=
    (measurePreserving_shift_iterate_of_isStationaryProcess hstat (m * k)).measureReal_preimage
      hAm.nullMeasurableSet
  rw [hcond1, hshiftA, abs_of_pos (sub_pos.mpr hA_lt)] at hphi_bd
  exact lt_irrefl (1 - μ.real A) (hphi_bd.trans_lt hg)

/-- For a stationary $\phi$-mixing probability measure `μ` and a word cylinder `A = wordCylinder w`
with `0 < μ.real A < 1`, `escapingReturnSet μ A` is nonempty. -/
theorem nonempty_escapingReturnSet_of_isProcessPhiMixing {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α)
    (hA_pos : 0 < μ.real (SymbolicDynamics.wordCylinder w))
    (hA_lt : μ.real (SymbolicDynamics.wordCylinder w) < 1) :
    (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty :=
  exists_mem_escapingReturnSet_of_potentialWell_pos hstat
    (SymbolicDynamics.measurableSet_wordCylinder w)
    (potentialWell_pos_of_isProcessPhiMixing hstat hphi w hA_pos hA_lt)

/-- Whenever `escapingReturnSet μ A` is nonempty,
`secondOrderReturnTime μ A ∈ escapingReturnSet μ A`. -/
lemma secondOrderReturnTime_mem {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} (hne : (escapingReturnSet μ A).Nonempty) :
    secondOrderReturnTime μ A ∈ escapingReturnSet μ A :=
  Nat.sInf_mem hne

/-- For any `j ∈ escapingReturnSet μ A`, `secondOrderReturnTime μ A ≤ j`. -/
lemma secondOrderReturnTime_le {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {j : ℕ} (hj : j ∈ escapingReturnSet μ A) :
    secondOrderReturnTime μ A ≤ j :=
  Nat.sInf_le hj

/-- Whenever `escapingReturnSet μ A` is nonempty, `1 ≤ secondOrderReturnTime μ A`. -/
lemma secondOrderReturnTime_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} (hne : (escapingReturnSet μ A).Nonempty) :
    1 ≤ secondOrderReturnTime μ A :=
  (mem_escapingReturnSet_iff.mp (secondOrderReturnTime_mem hne)).1

/-- When `escapingReturnSet μ A` is nonempty and `escapingShortReturns μ A n = ∅`,
`n ≤ secondOrderReturnTime μ A`. -/
lemma le_secondOrderReturnTime_of_escapingShortReturns_empty {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {n : ℕ}
    (hne : (escapingReturnSet μ A).Nonempty) (hempty : escapingShortReturns μ A n = ∅) :
    n ≤ secondOrderReturnTime μ A := by
  by_contra hlt
  have hmem : secondOrderReturnTime μ A ∈ escapingShortReturns μ A n :=
    ⟨secondOrderReturnTime_mem hne, not_le.mp hlt⟩
  rw [hempty] at hmem
  exact Set.notMem_empty _ hmem

/-- Whenever `escapingReturnSet μ A` is nonempty,
`shortestReturn μ A < secondOrderReturnTime μ A`. -/
theorem shortestReturn_lt_secondOrderReturnTime {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} (hne : (escapingReturnSet μ A).Nonempty) :
    ProbabilityTheory.shortestReturn μ A < secondOrderReturnTime μ A :=
  mem_escapingReturnSet_gt_shortestReturn (Nat.sInf_mem hne)

/-- Whenever `escapingReturnSet μ (wordCylinder w)` is nonempty for a word cylinder of length `n`
with `μ (wordCylinder w) ≠ 0` under a stationary finite measure `μ`,
`n + 1 ≤ 2 * secondOrderReturnTime μ (wordCylinder w)`. -/
theorem succ_le_two_mul_secondOrderReturnTime {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty) :
    n + 1 ≤ 2 * secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) :=
  succ_le_two_mul_of_mem_escapingReturnSet hstat w hA0 (Nat.sInf_mem hne)

/-- Whenever `escapingReturnSet μ (wordCylinder w)` is nonempty for a word cylinder of length `n`
with `μ (wordCylinder w) ≠ 0` under a stationary finite measure `μ`,
`n ≤ 2 * secondOrderReturnTime μ (wordCylinder w)`. -/
theorem le_two_mul_secondOrderReturnTime {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty) :
    n ≤ 2 * secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) :=
  mem_escapingReturnSet_le_two_mul hstat w hA0 (Nat.sInf_mem hne)

end SecondOrderPeriodicity

/-! ### Error terms, product perturbation bound, and real-time hitting sets -/

section ErrorTermsAndHittingTimeReal

/-- Multiplicative mixing constant `M = ψ(g₀ + 1) + 1` for $\psi$-mixing processes. -/
def psiMixingConst {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) : ℝ :=
  (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ
    (ProbabilityTheory.psiMixingDelay (coordProcess α) μ + 1)).toReal + 1

/-- Definitional unfolding of `psiMixingConst`. -/
lemma psiMixingConst_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    psiMixingConst μ = (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ
      (ProbabilityTheory.psiMixingDelay (coordProcess α) μ + 1)).toReal + 1 := by rfl

/-- Lower bound `1 ≤ psiMixingConst μ`. -/
lemma one_le_psiMixingConst {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    1 ≤ psiMixingConst μ := by
  rw [psiMixingConst_def]
  linarith [ENNReal.toReal_nonneg (a := ProbabilityTheory.psiMixingCoeff (coordProcess α) μ
    (ProbabilityTheory.psiMixingDelay (coordProcess α) μ + 1))]

/-- Positivity `0 < psiMixingConst μ`. -/
lemma psiMixingConst_pos {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    0 < psiMixingConst μ :=
  zero_lt_one.trans_le (one_le_psiMixingConst μ)

/-- Threshold index `n' = inf {n > 2 * g₀ | ψ(n) < 1}` for $\psi$-mixing error estimates. -/
def psiThreshold {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) : ℕ :=
  sInf {n : ℕ | 2 * ProbabilityTheory.psiMixingDelay (coordProcess α) μ < n ∧
    ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n < 1}

/-- Definitional unfolding of `psiThreshold`. -/
lemma psiThreshold_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    psiThreshold μ = sInf {n : ℕ | 2 * ProbabilityTheory.psiMixingDelay (coordProcess α) μ < n ∧
      ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n < 1} := by rfl

private lemma psiThreshold_mem_set {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ) :
    2 * ProbabilityTheory.psiMixingDelay (coordProcess α) μ < psiThreshold μ ∧
      ProbabilityTheory.psiMixingCoeff (coordProcess α) μ (psiThreshold μ) < 1 := by
  obtain ⟨N, _, hN⟩ := hψ.exists_cutoff_psiMixingCoeff_lt_one
  set m := max N (2 * ProbabilityTheory.psiMixingDelay (coordProcess α) μ + 1)
  have hm : (m ∈ {n : ℕ | 2 * ProbabilityTheory.psiMixingDelay (coordProcess α) μ < n ∧
      ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n < 1}) :=
    ⟨by omega, hN m (le_max_left N _)⟩
  exact Nat.sInf_mem (s := {n : ℕ | 2 * ProbabilityTheory.psiMixingDelay (coordProcess α) μ < n ∧
    ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n < 1}) ⟨m, hm⟩

/-- For a $\psi$-mixing coordinate process, `2 * psiMixingDelay < psiThreshold μ`. -/
theorem two_mul_psiMixingDelay_lt_psiThreshold {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)}
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ) :
    2 * ProbabilityTheory.psiMixingDelay (coordProcess α) μ < psiThreshold μ :=
  (psiThreshold_mem_set hψ).1

/-- For a $\psi$-mixing coordinate process, `psiMixingCoeff (coordProcess α) μ n < 1` for all
`n ≥ psiThreshold μ`. -/
theorem psiMixingCoeff_lt_one_of_psiThreshold_le {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)}
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) :
    ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n < 1 := by
  obtain ⟨h2g, hlt⟩ := psiThreshold_mem_set hψ
  have h1 : 1 ≤ psiThreshold μ := by omega
  exact (ProbabilityTheory.psiMixingCoeff_antitone_on_pos
    (coordProcess α) μ h1 hn).trans_lt hlt

/-- Error term `ε_ψ(A) = n * μ(A^{(n_A - g₀)}) + ψ(n)` for $\psi$-mixing processes. -/
def psiError {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) {n : ℕ} (w : Fin n → α) : ℝ :=
  (n : ℝ) * μ.real (wordSuffix w
      (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) -
        ProbabilityTheory.psiMixingDelay (coordProcess α) μ)) +
    (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal

/-- Definitional unfolding of `psiError`. -/
lemma psiError_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    {n : ℕ} (w : Fin n → α) :
    psiError μ w = (n : ℝ) * μ.real (wordSuffix w
        (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) -
          ProbabilityTheory.psiMixingDelay (coordProcess α) μ)) +
      (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal := by rfl

/-- Error term `ε_φ(A) = inf_{1 ≤ k ≤ n_A} ((n + τ(A)) * μ(A^{(k)}) + φ(n_A - k))` for
$\phi$-mixing processes. -/
def phiError {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) {n : ℕ} (w : Fin n → α) : ℝ :=
  sInf ((fun k : ℕ ↦
      ((n : ℝ) + (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ)) *
        μ.real (wordSuffix w k) +
      ProbabilityTheory.phiMixingCoeff (coordProcess α) μ
        (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) - k)) ''
    Finset.Icc 1 (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w)))

/-- Definitional unfolding of `phiError`. -/
lemma phiError_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    {n : ℕ} (w : Fin n → α) :
    phiError μ w = sInf ((fun k : ℕ ↦
        ((n : ℝ) + (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ)) *
          μ.real (wordSuffix w k) +
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ
          (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) - k)) ''
      Finset.Icc 1 (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w))) := by rfl

/-- Nonnegativity of `psiError`. -/
lemma psiError_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    {n : ℕ} (w : Fin n → α) : 0 ≤ psiError μ w := by
  rw [psiError_def]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) ENNReal.toReal_nonneg

/-- Nonnegativity of `phiError`. -/
lemma phiError_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    {n : ℕ} (w : Fin n → α) : 0 ≤ phiError μ w := by
  rw [phiError_def]
  set nA := secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w)
  rcases Nat.eq_zero_or_pos nA with hnA | hnA
  · rw [hnA]
    simp
  · refine le_csInf ⟨_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnA⟩, rfl⟩⟩ ?_
    rintro _ ⟨k, _, rfl⟩
    exact add_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
      (ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ _)

/-- For a stationary finite measure `μ` with `escapingReturnSet μ (wordCylinder w)` nonempty,
`μ.real (wordCylinder w) * shortestReturn μ (wordCylinder w) ≤ phiError μ w`. -/
theorem mul_shortestReturn_le_phiError {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty) :
    μ.real (SymbolicDynamics.wordCylinder w) *
        (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤
      phiError μ w := by
  rw [phiError_def]
  set A := SymbolicDynamics.wordCylinder w
  set nA := secondOrderReturnTime μ A
  have hnA1 : 1 ≤ nA := (mem_escapingReturnSet_iff.mp (Nat.sInf_mem hne)).1
  refine le_csInf ⟨_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnA1⟩, rfl⟩⟩ ?_
  rintro _ ⟨k, _, rfl⟩
  have hcyl : μ.real A ≤ μ.real (wordSuffix w k) :=
    measureReal_wordCylinder_le_wordSuffix hstat w k
  have htau : (ProbabilityTheory.shortestReturn μ A : ℝ) ≤
      (n : ℝ) + (ProbabilityTheory.shortestReturn μ A : ℝ) :=
    le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hmul : μ.real A * (ProbabilityTheory.shortestReturn μ A : ℝ) ≤
      ((n : ℝ) + (ProbabilityTheory.shortestReturn μ A : ℝ)) * μ.real (wordSuffix w k) := by
    rw [mul_comm (μ.real A)]
    exact mul_le_mul htau hcyl measureReal_nonneg (by positivity)
  exact hmul.trans (le_add_of_nonneg_right
    (ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ _))

/-- For a finite measure `μ` with `escapingReturnSet μ (wordCylinder w)` nonempty,
`phiMixingCoeff (coordProcess α) μ (secondOrderReturnTime μ (wordCylinder w) - 1) ≤
phiError μ w`. -/
theorem phiMixingCoeff_le_phiError {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    {n : ℕ} (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty) :
    ProbabilityTheory.phiMixingCoeff (coordProcess α) μ
        (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) - 1) ≤
      phiError μ w := by
  rw [phiError_def]
  set A := SymbolicDynamics.wordCylinder w
  set nA := secondOrderReturnTime μ A
  have hnA1 : 1 ≤ nA := (mem_escapingReturnSet_iff.mp (Nat.sInf_mem hne)).1
  refine le_csInf ⟨_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnA1⟩, rfl⟩⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hphi_le : ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - 1) ≤
      ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - k) :=
    ProbabilityTheory.phiMixingCoeff_antitone (coordProcess α) μ (Nat.sub_le_sub_left hk1 nA)
  exact hphi_le.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) measureReal_nonneg))

/-- For a finite measure `μ` with `escapingReturnSet μ (wordCylinder w)` nonempty and
`secondOrderReturnTime μ (wordCylinder w) - 1 ≤ m`,
`phiMixingCoeff (coordProcess α) μ m ≤ phiError μ w`. -/
theorem phiMixingCoeff_le_phiError_of_le {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    {n : ℕ} (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    {m : ℕ} (hm : secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) - 1 ≤ m) :
    ProbabilityTheory.phiMixingCoeff (coordProcess α) μ m ≤ phiError μ w :=
  (ProbabilityTheory.phiMixingCoeff_antitone (coordProcess α) μ hm).trans
    (phiMixingCoeff_le_phiError w hne)

/-- Upper bound on `phiError μ w` by any admissible suffix length
`1 ≤ k ≤ secondOrderReturnTime`. -/
lemma phiError_le {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    {n : ℕ} (w : Fin n → α) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w)) :
    phiError μ w ≤
      ((n : ℝ) + (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ)) *
        μ.real (wordSuffix w k) +
      ProbabilityTheory.phiMixingCoeff (coordProcess α) μ
        (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) - k) := by
  rw [phiError_def]
  refine csInf_le ((Finset.finite_toSet _).image _).bddBelow ?_
  exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, rfl⟩

private lemma abs_finset_prod_sub_prod_le_mul_pow {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (ha0 : ∀ i ∈ s, 0 ≤ a i) (haM : ∀ i ∈ s, a i ≤ M)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbM : ∀ i ∈ s, b i ≤ M) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| * M ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi]
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · have hs_pos : 1 ≤ s.card := Finset.Nonempty.card_pos hs_ne
      have hcard1 : s.card + 1 - 1 = s.card := by omega
      have hcard2 : s.card - 1 + 1 = s.card := by omega
      have ha0' : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
      have haM' : ∀ j ∈ s, a j ≤ M := fun j hj ↦ haM j (Finset.mem_insert_of_mem hj)
      have hb0' : ∀ j ∈ s, 0 ≤ b j := fun j hj ↦ hb0 j (Finset.mem_insert_of_mem hj)
      have hbM' : ∀ j ∈ s, b j ≤ M := fun j hj ↦ hbM j (Finset.mem_insert_of_mem hj)
      have hprod_nonneg : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg ha0'
      have hprod_le_pow : ∏ j ∈ s, a j ≤ M ^ s.card :=
        (Finset.prod_le_prod₀ ha0' haM').trans_eq
          (by rw [Finset.prod_const, Finset.card_eq_sum_ones])
      have hbi0 : 0 ≤ b i := hb0 i (Finset.mem_insert_self i s)
      have hbiM : b i ≤ M := hbM i (Finset.mem_insert_self i s)
      have hsplit : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
          (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
      have hpow_succ : M * M ^ (s.card - 1) = M ^ s.card := by
        rw [mul_comm, ← pow_succ, hcard2]
      rw [hsplit, hcard1]
      calc |(a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)|
          ≤ |(a i - b i) * ∏ j ∈ s, a j| + |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| :=
              abs_add_le _ _
        _ = |a i - b i| * |∏ j ∈ s, a j| + |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
              rw [abs_mul, abs_mul]
        _ ≤ |a i - b i| * M ^ s.card +
              M * ∑ j ∈ s, |a j - b j| * M ^ (s.card - 1) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_left
                  ((abs_of_nonneg hprod_nonneg).symm ▸ hprod_le_pow) (abs_nonneg _)
              · exact mul_le_mul ((abs_of_nonneg hbi0).symm ▸ hbiM)
                  (ih ha0' haM' hb0' hbM') (abs_nonneg _) hM0
        _ = |a i - b i| * M ^ s.card + ∑ j ∈ s, |a j - b j| * M ^ s.card := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [mul_left_comm, hpow_succ]

/-- Telescoping product perturbation bound (`Lemma \ref{produt}`): for `a, b : Fin m → ℝ` taking
values in `[0, 1]`, `|∏ i, a i - ∏ i, b i| ≤ ∑ i, |a i - b i|`. -/
theorem abs_prod_sub_prod_le {m : ℕ} (a b : Fin m → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    |∏ i : Fin m, a i - ∏ i : Fin m, b i| ≤ ∑ i : Fin m, |a i - b i| := by
  simpa using abs_finset_prod_sub_prod_le_mul_pow Finset.univ a b zero_le_one
    (fun i _ ↦ ha0 i) (fun i _ ↦ ha1 i) (fun i _ ↦ hb0 i) (fun i _ ↦ hb1 i)

/-- Full telescoping product perturbation bound (`Lemma \ref{produt}`): for `m ≥ 1` and
`a, b : Fin m → ℝ` taking values in `[0, 1]`,
`|∏ i, a i - ∏ i, b i| ≤ ∑ i, |a i - b i| * M ^ (m - 1) ≤ ∑ i, |a i - b i|`
where `M := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ max (a i) (b i)`. -/
theorem abs_prod_sub_prod_le_max_pow {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ max (a i) (b i)
    |∏ i : Fin m, a i - ∏ i : Fin m, b i| ≤ ∑ i : Fin m, |a i - b i| * M ^ (m - 1) ∧
      ∑ i : Fin m, |a i - b i| * M ^ (m - 1) ≤ ∑ i : Fin m, |a i - b i| := by
  intro M
  have hM0 : 0 ≤ M := le_trans (le_max_of_le_left (ha0 ⟨0, hm⟩))
    (Finset.le_sup' (fun i : Fin m ↦ max (a i) (b i)) (Finset.mem_univ ⟨0, hm⟩))
  have hM1 : M ≤ 1 := Finset.sup'_le _ _ fun i _ ↦ max_le (ha1 i) (hb1 i)
  have hpow1 : M ^ (m - 1) ≤ 1 := pow_le_one₀ hM0 hM1
  have hmain := abs_finset_prod_sub_prod_le_mul_pow Finset.univ a b hM0
    (fun i _ ↦ ha0 i)
    (fun i _ ↦ (le_max_left (a i) (b i)).trans
      (Finset.le_sup' (fun j : Fin m ↦ max (a j) (b j)) (Finset.mem_univ i)))
    (fun i _ ↦ hb0 i)
    (fun i _ ↦ (le_max_right (a i) (b i)).trans
      (Finset.le_sup' (fun j : Fin m ↦ max (a j) (b j)) (Finset.mem_univ i)))
  rw [Finset.card_fin] at hmain
  exact ⟨hmain, Finset.sum_le_sum fun i _ ↦
    mul_le_of_le_one_right (abs_nonneg _) hpow1⟩

/-- Real-time hitting event `{y | ∀ k : ℕ, (k : ℝ) ≤ t → hittingTime A y ≠ (k : ℕ∞)}`. -/
def hittingTimeGtReal {α : Type*} (A : Set (ℕ → α)) (t : ℝ) : Set (ℕ → α) :=
  {y | ∀ k : ℕ, (k : ℝ) ≤ t → ProbabilityTheory.hittingTime A y ≠ (k : ℕ∞)}

/-- Definitional unfolding of `hittingTimeGtReal`. -/
lemma hittingTimeGtReal_def {α : Type*} (A : Set (ℕ → α)) (t : ℝ) :
    hittingTimeGtReal A t =
      {y | ∀ k : ℕ, (k : ℝ) ≤ t → ProbabilityTheory.hittingTime A y ≠ (k : ℕ∞)} := by rfl

/-- Membership characterization of `hittingTimeGtReal`. -/
@[simp, grind =]
lemma mem_hittingTimeGtReal_iff {α : Type*} {A : Set (ℕ → α)} {t : ℝ} {y : ℕ → α} :
    y ∈ hittingTimeGtReal A t ↔
      ∀ k : ℕ, (k : ℝ) ≤ t → ProbabilityTheory.hittingTime A y ≠ (k : ℕ∞) := by exact Iff.rfl

/-- For `0 ≤ t`, `hittingTimeGtReal A t` coincides with
`{y | (Nat.floor t : ℕ∞) < hittingTime A y}`. -/
lemma hittingTimeGtReal_eq_of_nonneg {α : Type*} (A : Set (ℕ → α)) {t : ℝ} (ht : 0 ≤ t) :
    hittingTimeGtReal A t = {y | (Nat.floor t : ℕ∞) < ProbabilityTheory.hittingTime A y} := by
  ext y
  simp only [mem_hittingTimeGtReal_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h k hk heq ↦ ?_⟩
  · by_contra hle
    have hle' : ProbabilityTheory.hittingTime A y ≤ (Nat.floor t : ℕ∞) := not_lt.mp hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle')
    have hm_le : m ≤ Nat.floor t := Nat.cast_le.mp (hm ▸ hle')
    exact h m ((Nat.le_floor_iff ht).mp hm_le) hm.symm
  · have hk_le : k ≤ Nat.floor t := (Nat.le_floor_iff ht).mpr hk
    have hk_lt : (k : ℕ∞) < ProbabilityTheory.hittingTime A y :=
      lt_of_le_of_lt (Nat.cast_le.mpr hk_le) h
    exact hk_lt.ne' heq

/-- For all `t : ℝ`, `hittingTimeGtReal A t = {y | (Nat.floor t : ℕ∞) < hittingTime A y}`. -/
lemma hittingTimeGtReal_eq {α : Type*} (A : Set (ℕ → α)) (t : ℝ) :
    hittingTimeGtReal A t = {y | (Nat.floor t : ℕ∞) < ProbabilityTheory.hittingTime A y} := by
  rcases le_or_gt 0 t with ht | ht
  · exact hittingTimeGtReal_eq_of_nonneg A ht
  · rw [Nat.floor_of_nonpos ht.le, Nat.cast_zero]
    ext y
    simp only [mem_hittingTimeGtReal_iff, Set.mem_ofPred_eq]
    refine ⟨fun _ ↦ lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1)
      (ProbabilityTheory.hittingTime_pos A y), fun _ k hk ↦ ?_⟩
    exact absurd hk (not_le_of_gt (lt_of_lt_of_le ht (Nat.cast_nonneg k)))

/-- For natural `k : ℕ`, `hittingTimeGtReal A k = {y | (k : ℕ∞) < hittingTime A y}`. -/
lemma hittingTimeGtReal_natCast {α : Type*} (A : Set (ℕ → α)) (k : ℕ) :
    hittingTimeGtReal A k = {y | (k : ℕ∞) < ProbabilityTheory.hittingTime A y} := by
  rw [hittingTimeGtReal_eq_of_nonneg A (Nat.cast_nonneg k), Nat.floor_natCast]

/-- For any measurable `A`, `hittingTimeGtReal A t` is measurable. -/
lemma measurableSet_hittingTimeGtReal {α : Type*} [MeasurableSpace α]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (t : ℝ) :
    MeasurableSet (hittingTimeGtReal A t) := by
  rw [hittingTimeGtReal_eq]
  exact ProbabilityTheory.measurableSet_hittingTime_gt hA (Nat.floor t)

/-- `hittingTimeGtReal (wordCylinder w) t` is
`processPastSigma (n - 1 + Nat.floor t)`-measurable. -/
lemma measurableSet_processPastSigma_hittingTimeGtReal_wordCylinder {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} (w : Fin n → α) (t : ℝ) :
    MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (n - 1 + Nat.floor t)]
      (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) t) := by
  rw [hittingTimeGtReal_eq]
  exact ProbabilityTheory.measurableSet_processPastSigma_hittingTime_gt_wordCylinder
    w (Nat.floor t)

/-- `t ↦ μ.real (hittingTimeGtReal A t)` is antitone on `ℝ` for any finite measure `μ`. -/
theorem measureReal_hittingTimeGtReal_antitone {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) [IsFiniteMeasure μ] (A : Set (ℕ → α)) :
    Antitone (fun t : ℝ ↦ μ.real (hittingTimeGtReal A t)) := fun _ _ hst ↦
  measureReal_mono fun _ hy k hk ↦ hy k (hk.trans hst)

/-- For a stationary finite measure `μ` and measurable `A`,
`μ.real (hittingTimeGtReal A s) - μ.real (hittingTimeGtReal A t) ≤
(Nat.floor t - Nat.floor s) * μ.real A`. -/
theorem measureReal_hittingTimeGtReal_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (s t : ℝ) :
    μ.real (hittingTimeGtReal A s) - μ.real (hittingTimeGtReal A t) ≤
      ((Nat.floor t - Nat.floor s : ℕ) : ℝ) * μ.real A := by
  rcases le_or_gt t s with hts | hst
  · have hsub0 : Nat.floor t - Nat.floor s = 0 :=
      Nat.sub_eq_zero_of_le (Nat.floor_mono hts)
    rw [hsub0, Nat.cast_zero, zero_mul]
    exact sub_nonpos.mpr (measureReal_hittingTimeGtReal_antitone μ A hts)
  · have hsub_set : hittingTimeGtReal A t ⊆ hittingTimeGtReal A s :=
      fun _ hy k hk ↦ hy k (hk.trans hst.le)
    rw [← measureReal_sdiff hsub_set (measurableSet_hittingTimeGtReal hA t)]
    have hdiff_sub : hittingTimeGtReal A s \ hittingTimeGtReal A t ⊆
        ⋃ j ∈ Finset.Ioc (Nat.floor s) (Nat.floor t),
          (TauCeti.Probability.shift α)^[j] ⁻¹' A := by
      intro y ⟨hys, hyt⟩
      rw [hittingTimeGtReal_eq] at hys hyt
      simp only [Set.mem_ofPred_eq, not_lt] at hys hyt
      obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hyt)
      have hj_eq : ProbabilityTheory.hittingTime A y = (j : ℕ∞) := hj.symm
      have hj_mem := (ProbabilityTheory.hittingTime_eq_iff).mp hj_eq
      have hjs : Nat.floor s < j := Nat.cast_lt.mp (hj ▸ hys)
      have hjt : j ≤ Nat.floor t := Nat.cast_le.mp (hj ▸ hyt)
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Ioc.mpr ⟨hjs, hjt⟩, hj_mem.2.1⟩
    refine (measureReal_mono hdiff_sub (measure_ne_top μ _)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    have hmp := measurePreserving_shift_of_isStationaryProcess hstat
    rw [Finset.sum_congr rfl fun j _ ↦
      (hmp.iterate j).measureReal_preimage hA.nullMeasurableSet]
    simp [Nat.card_Ioc]

end ErrorTermsAndHittingTimeReal

end Papers.arxiv_2101_12381

end
