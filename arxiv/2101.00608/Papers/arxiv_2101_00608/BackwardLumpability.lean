module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.Lumpability

import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Backward Lumpability and Time-Reversed Stochastic Matrices

This module formalizes backward lumpability for finite-state Markov chains, concrete time-reversed
row-stochastic matrices with respect to strictly positive stationary probability mass functions,
equivalence between backward lumpability and Kemeny–Snell strong lumpability of the time-reversed
chain, stationary weak lumpability of the forward factor process via finite-horizon trajectory
reversal, coincidence of forward strong lumpability and backward lumpability under detailed balance,
and explicit irreducible non-reversible `Fin 3 → Fin 2` separation witnesses.

## Main declarations

- Backward lumpability (`Matrix.rowStochastic.IsBackwardLumpable`,
  `Matrix.rowStochastic.isBackwardLumpable_def`, `Matrix.rowStochastic.isBackwardLumpable_iff`,
  `Matrix.rowStochastic.isBackwardLumpable_of_injective`,
  `Matrix.rowStochastic.isBackwardLumpable_id`): constancy of backward Markov transition flux sums
  `∑ a with π a = b, p_a P_{a, a'} / p_{a'}` along fibres of `π : A → B`.
- Time-reversed stochastic matrix (`Matrix.rowStochastic.timeReversedMatrix`,
  `Matrix.rowStochastic.timeReversedMatrix_def`,
  `Matrix.rowStochastic.timeReversedMatrix_val_apply`,
  `Matrix.rowStochastic.coe_timeReversedMatrix_val_apply`,
  `Matrix.rowStochastic.coe_timeReversedMatrix_val_apply_eq_markovBackwardRatio`,
  `Matrix.rowStochastic.toKernel_timeReversedMatrix_eq_timeReversed`,
  `Matrix.rowStochastic.invariant_timeReversedMatrix`,
  `Matrix.rowStochastic.timeReversedMatrix_timeReversedMatrix`,
  `Matrix.rowStochastic.coe_pow_timeReversedMatrix_val_apply`,
  `Matrix.rowStochastic.IsIrreducible.timeReversedMatrix`): concrete `Matrix.rowStochastic ℝ≥0 A`
  representation of `ProbabilityTheory.Kernel.timeReversed`, preserving stationarity and
  irreducibility and satisfying involutivity.
- Lumpability equivalences, forward stationary Markovianity, and reversibility bridge:
  `Matrix.rowStochastic.isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix`,
  `Matrix.rowStochastic.isBackwardLumpable_const`,
  `Matrix.rowStochastic.markovChainLaw_map_eq_of_isBackwardLumpable`,
  `Matrix.rowStochastic.IsBackwardLumpable.isWeaklyLumpableAt`,
  `Matrix.rowStochastic.IsBackwardLumpable.isWeaklyLumpableAt_stationaryPMF`,
  `Matrix.rowStochastic.isReversible_toKernel_iff_timeReversedMatrix_eq`,
  `Matrix.rowStochastic.isBackwardLumpable_iff_isStronglyLumpable_of_isReversible`,
  `Matrix.rowStochastic.IsIrreducible.isBackwardLumpable_iff_isStronglyLumpable_of_isReversible`.
- Irreducible non-reversible separation and positivity-sharpness witnesses:
  `Matrix.rowStochastic.exists_isStronglyLumpable_not_isBackwardLumpable`,
  `Matrix.rowStochastic.exists_isBackwardLumpable_not_isStronglyLumpable`,
  `Matrix.rowStochastic.exists_isIrreducible_isWeaklyLumpableAt_not_isStronglyLumpable`,
  `Matrix.rowStochastic.exists_isReversible_isBackwardLumpable_not_isStronglyLumpable`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 500–562):
- `\label{pro:sufficientconditions}`, condition `(1)` (`\label{cond1}`, `\label{tildegtwo}`,
  lines 500–528): backward lumpability condition
  $\sum_{a \in \pi^{-1}(b)} p_a P_{a, a'} / p_{a'} =$
  $\sum_{a \in \pi^{-1}(b)} p_a P_{a, a''} / p_{a''}$
  for $a', a'' \in \pi^{-1}(b')$ (`Matrix.rowStochastic.IsBackwardLumpable`).
- First remark following `\label{pro:sufficientconditions}` (lines 536–544) & second remark
  (`\label{continuityfunc}`, lines 545–562): equivalence of backward lumpability with Kemeny–Snell
  strong lumpability of the time-reversed Markov chain $P^*_{a', a} = p_a P_{a, a'} / p_{a'}$,
  stationary weak lumpability of the forward factor chain, coincidence with forward strong
  lumpability under reversibility, and mutual non-implication on irreducible non-reversible chains
  (`Matrix.rowStochastic.timeReversedMatrix`,
  `Matrix.rowStochastic.isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix`,
  `Matrix.rowStochastic.IsBackwardLumpable.isWeaklyLumpableAt_stationaryPMF`,
  `Matrix.rowStochastic.isBackwardLumpable_iff_isStronglyLumpable_of_isReversible`,
  `Matrix.rowStochastic.exists_isStronglyLumpable_not_isBackwardLumpable`,
  `Matrix.rowStochastic.exists_isBackwardLumpable_not_isStronglyLumpable`).

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_00608
open _root_.Matrix _root_.Matrix.rowStochastic

namespace Matrix.rowStochastic

/-! ### 1. Backward Lumpability -/

section BackwardLumpabilityDef

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- **Backward lumpability** of a row-stochastic matrix `P` with respect to a probability mass
function `p : PMF A` and a factor map `π : A → B`: for every `b : B`, the backward transition flux
sum `∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), Dynamics.markovBackwardRatio P p a a'` depends on
`a' : A` only through `π a'`. -/
def IsBackwardLumpable (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B) : Prop :=
  ∀ (b : B) (a₁' a₂' : A), π a₁' = π a₂' →
    (∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), Dynamics.markovBackwardRatio P p a a₁') =
      ∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), Dynamics.markovBackwardRatio P p a a₂'

/-- Definitional unfolding of `Matrix.rowStochastic.IsBackwardLumpable`. -/
theorem isBackwardLumpable_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B) :
    IsBackwardLumpable P p π = ∀ (b : B) (a₁' a₂' : A), π a₁' = π a₂' →
      (∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), Dynamics.markovBackwardRatio P p a a₁') =
        ∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), Dynamics.markovBackwardRatio P p a a₂' :=
  rfl

/-- Equivalence characterization of `Matrix.rowStochastic.IsBackwardLumpable`. -/
@[simp, grind =]
theorem isBackwardLumpable_iff {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B} :
    IsBackwardLumpable P p π ↔ ∀ (b : B) (a₁' a₂' : A), π a₁' = π a₂' →
      (∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), Dynamics.markovBackwardRatio P p a a₁') =
        ∑ a ∈ Finset.univ.filter (fun a ↦ π a = b), Dynamics.markovBackwardRatio P p a a₂' :=
  Iff.rfl

/-- Every row-stochastic matrix is backward lumpable along an injective map `π : A → B`. -/
theorem isBackwardLumpable_of_injective (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {π : A → B} (hπ : Function.Injective π) :
    IsBackwardLumpable P p π := fun _ _ _ h ↦ by
  rw [hπ h]

end BackwardLumpabilityDef

section BackwardLumpabilityId

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Every row-stochastic matrix is backward lumpable along `id : A → A`. -/
theorem isBackwardLumpable_id (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) :
    IsBackwardLumpable P p (id : A → A) :=
  isBackwardLumpable_of_injective P p Function.injective_id

end BackwardLumpabilityId

/-! ### 2. Concrete Time-Reversed Row-Stochastic Matrix -/

section TimeReversedMatrix

variable {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]

private lemma sum_markovBackwardRatio_eq_one_of_invariant {P : Matrix.rowStochastic ℝ≥0 A}
    {p : PMF A} (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a)
    (i : A) :
    ∑ j : A, (p j).toReal * (P.val j i : ℝ) / (p i).toReal = 1 := by
  have hi := congrArg (fun f : A → ℝ≥0 ↦ (f i : ℝ))
    ((invariant_toKernel_toMeasure_iff_vecMul P p).mp hp_inv)
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul] at hi
  have hsum : ∑ j : A, (p j).toReal * (P.val j i : ℝ) = (p i).toReal := by
    simpa only [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (p.apply_ne_top _)] using hi
  have hpi_ne : (p i).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hp_pos i).ne' (p.apply_ne_top i)).ne'
  rw [← Finset.sum_div, hsum, div_self hpi_ne]

/-- The **time-reversed row-stochastic matrix** of `P : Matrix.rowStochastic ℝ≥0 A` with respect to
a `P`-invariant strictly positive probability mass function `p : PMF A`, with `(i, j)`-entry
`((p j).toReal * (P.val j i : ℝ) / (p i).toReal).toNNReal`. -/
noncomputable def timeReversedMatrix (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) :
    Matrix.rowStochastic ℝ≥0 A :=
  ⟨Matrix.of fun i j ↦ ((p j).toReal * (P.val j i : ℝ) / (p i).toReal).toNNReal,
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      apply NNReal.coe_injective
      rw [NNReal.coe_sum, NNReal.coe_one]
      simp only [Matrix.of_apply]
      have hterm : ∀ j : A,
          (((p j).toReal * (P.val j i : ℝ) / (p i).toReal).toNNReal : ℝ) =
            (p j).toReal * (P.val j i : ℝ) / (p i).toReal := fun j ↦
        Real.coe_toNNReal _ (by positivity)
      simp_rw [hterm]
      exact sum_markovBackwardRatio_eq_one_of_invariant hp_inv hp_pos i⟩⟩

/-- Definitional unfolding of `Matrix.rowStochastic.timeReversedMatrix`. -/
theorem timeReversedMatrix_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) :
    (timeReversedMatrix P p hp_inv hp_pos).val =
      Matrix.of fun i j ↦ ((p j).toReal * (P.val j i : ℝ) / (p i).toReal).toNNReal :=
  rfl

/-- `ℝ≥0` entry evaluation of `Matrix.rowStochastic.timeReversedMatrix`. -/
@[simp, grind =]
theorem timeReversedMatrix_val_apply (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) (i j : A) :
    (timeReversedMatrix P p hp_inv hp_pos).val i j =
      ((p j).toReal * (P.val j i : ℝ) / (p i).toReal).toNNReal :=
  rfl

/-- `ℝ` entry evaluation of `Matrix.rowStochastic.timeReversedMatrix`. -/
@[grind =]
theorem coe_timeReversedMatrix_val_apply (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) (i j : A) :
    ((timeReversedMatrix P p hp_inv hp_pos).val i j : ℝ) =
      (p j).toReal * (P.val j i : ℝ) / (p i).toReal := by
  rw [timeReversedMatrix_val_apply]
  exact Real.coe_toNNReal _ (by positivity)

/-- Every real-cast entry `(timeReversedMatrix P p hp_inv hp_pos).val i j` equals the backward
Markov transition ratio `Dynamics.markovBackwardRatio P p j i`. -/
theorem coe_timeReversedMatrix_val_apply_eq_markovBackwardRatio
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) (i j : A) :
    ((timeReversedMatrix P p hp_inv hp_pos).val i j : ℝ) =
      Dynamics.markovBackwardRatio P p j i := by
  rw [coe_timeReversedMatrix_val_apply, Dynamics.markovBackwardRatio_apply]

/-- Bridge identifying the Markov kernel of `timeReversedMatrix P p hp_inv hp_pos` with the
countable time-reversed kernel `ProbabilityTheory.Kernel.timeReversed (toKernel P) p.toMeasure`. -/
@[simp]
theorem toKernel_timeReversedMatrix_eq_timeReversed (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) :
    toKernel (timeReversedMatrix P p hp_inv hp_pos) = (toKernel P).timeReversed p.toMeasure := by
  ext1 i
  refine Measure.ext_of_singleton fun j ↦ ?_
  have hpi_pos : 0 < p.toMeasure {i} := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact hp_pos i
  rw [toKernel_apply_singleton,
    Kernel.timeReversed_apply_singleton_of_pos_of_lt_top _ _ hpi_pos (measure_lt_top _ _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    toKernel_apply_singleton]
  have hlt_lhs : ((timeReversedMatrix P p hp_inv hp_pos).val i j : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hlt_rhs : (p i)⁻¹ * (p j * (P.val j i : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hp_pos i).ne')
      (ENNReal.mul_ne_top (p.apply_ne_top j) ENNReal.coe_ne_top)
  rw [← ENNReal.toReal_eq_toReal_iff' hlt_lhs hlt_rhs, ENNReal.coe_toReal,
    coe_timeReversedMatrix_val_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.coe_toReal, div_eq_inv_mul]

/-- If `p : PMF A` is strictly positive and invariant under `toKernel P`, then `p` remains
invariant under `toKernel (timeReversedMatrix P p hp_inv hp_pos)`. -/
theorem invariant_timeReversedMatrix (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) :
    (toKernel (timeReversedMatrix P p hp_inv hp_pos)).Invariant p.toMeasure := by
  rw [toKernel_timeReversedMatrix_eq_timeReversed]
  exact hp_inv.timeReversed

/-- Taking `timeReversedMatrix` twice with respect to the same strictly positive invariant `p`
recovers the original row-stochastic matrix `P`. -/
@[simp]
theorem timeReversedMatrix_timeReversedMatrix (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a)
    (hp_inv' : (toKernel (timeReversedMatrix P p hp_inv hp_pos)).Invariant p.toMeasure) :
    timeReversedMatrix (timeReversedMatrix P p hp_inv hp_pos) p hp_inv' hp_pos = P := by
  apply Subtype.ext
  rw [← toMatrix_toKernel, toKernel_timeReversedMatrix_eq_timeReversed,
    toKernel_timeReversedMatrix_eq_timeReversed,
    hp_inv.timeReversed_timeReversed_eq (fun a ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact hp_pos a),
    toMatrix_toKernel]

/-- Matrix power duality for `timeReversedMatrix`: for every `m : ℕ` and `i, j : A`,
`(((timeReversedMatrix P p hp_inv hp_pos).val ^ m) i j : ℝ)` equals
`(p j).toReal * ((P.val ^ m) j i : ℝ) / (p i).toReal`. -/
theorem coe_pow_timeReversedMatrix_val_apply (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a)
    (m : ℕ) (i j : A) :
    (((timeReversedMatrix P p hp_inv hp_pos).val ^ m) i j : ℝ) =
      (p j).toReal * ((P.val ^ m) j i : ℝ) / (p i).toReal := by
  induction m generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij
      have hpi : (p i).toReal ≠ 0 := (ENNReal.toReal_pos (hp_pos i).ne' (p.apply_ne_top i)).ne'
      simp [div_self hpi]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ', Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_sum]
    simp_rw [NNReal.coe_mul, ih, coe_timeReversedMatrix_val_apply]
    have hstep : ∀ z : A,
        ((p z).toReal * ((P.val ^ m) z i : ℝ) / (p i).toReal) *
          ((p j).toReal * (P.val j z : ℝ) / (p z).toReal) =
        (p j).toReal * ((P.val j z : ℝ) * ((P.val ^ m) z i : ℝ)) / (p i).toReal := fun z ↦ by
      have hpz : (p z).toReal ≠ 0 := (ENNReal.toReal_pos (hp_pos z).ne' (p.apply_ne_top z)).ne'
      field_simp [hpz]
    simp_rw [hstep, ← Finset.sum_div, ← Finset.mul_sum]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma map_coe_pow_apply_aux (M : Matrix A A ℝ≥0) :
    ∀ (n : ℕ) (i j : A), ((M ^ n) i j : ℝ) = ((M.map (↑· : ℝ≥0 → ℝ)) ^ n) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | n + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [NNReal.coe_mul, map_coe_pow_apply_aux M n i k, Matrix.map_apply]

/-- Irreducibility of a row-stochastic matrix `P` is preserved by `timeReversedMatrix`. -/
theorem IsIrreducible.timeReversedMatrix {P : Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) {p : PMF A}
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) :
    IsIrreducible (Matrix.rowStochastic.timeReversedMatrix P p hp_inv hp_pos) := by
  have hP_nn : ∀ i j : A, 0 ≤ (P.val.map (↑· : ℝ≥0 → ℝ)) i j := fun _ _ ↦ NNReal.coe_nonneg _
  have hR_nn : ∀ i j : A, 0 ≤
      ((Matrix.rowStochastic.timeReversedMatrix P p hp_inv hp_pos).val.map (↑· : ℝ≥0 → ℝ)) i j :=
    fun _ _ ↦ NNReal.coe_nonneg _
  rw [isIrreducible_iff, Matrix.isIrreducible_iff_exists_pow_pos hR_nn]
  intro i j
  obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP_nn).mp hP j i
  refine ⟨k, hk_pos, ?_⟩
  rw [← map_coe_pow_apply_aux, coe_pow_timeReversedMatrix_val_apply]
  rw [← map_coe_pow_apply_aux] at hk
  exact div_pos (mul_pos (ENNReal.toReal_pos (hp_pos j).ne' (p.apply_ne_top j)) hk)
    (ENNReal.toReal_pos (hp_pos i).ne' (p.apply_ne_top i))

/-- For a strictly positive `P`-invariant `p : PMF A`, `toKernel P` is reversible with respect to
`p.toMeasure` if and only if `timeReversedMatrix P p hp_inv hp_pos = P`. -/
theorem isReversible_toKernel_iff_timeReversedMatrix_eq (P : Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) :
    (toKernel P).IsReversible p.toMeasure ↔ timeReversedMatrix P p hp_inv hp_pos = P := by
  have hpos_meas : ∀ a : A, 0 < p.toMeasure {a} := fun a ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact hp_pos a
  rw [hp_inv.isReversible_iff_timeReversed_eq hpos_meas,
    ← toKernel_timeReversedMatrix_eq_timeReversed P p hp_inv hp_pos]
  exact ⟨fun h ↦ Subtype.ext (by rw [← toMatrix_toKernel, h, toMatrix_toKernel]),
    fun h ↦ by rw [h]⟩

end TimeReversedMatrix

/-! ### 3. Equivalences, Forward Stationary Markovianity, and Reversibility Coincidence -/

section LumpabilityEquivalences

variable {A B : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [DecidableEq B]

/-- For a strictly positive `P`-invariant probability mass function `p : PMF A` and any map
`π : A → B`, `P` is backward lumpable with respect to `(p, π)` if and only if
`timeReversedMatrix P p hp_inv hp_pos` is strongly lumpable with respect to `π`. -/
theorem isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) :
    IsBackwardLumpable P p π ↔
      IsStronglyLumpable (timeReversedMatrix P p hp_inv hp_pos) π := by
  simp only [isBackwardLumpable_iff, isStronglyLumpable_iff]
  constructor
  · intro hB a₁' a₂' b hπ_eq
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, coe_timeReversedMatrix_val_apply_eq_markovBackwardRatio]
    exact hB b a₁' a₂' hπ_eq
  · intro hS b a₁' a₂' hπ_eq
    have hcoe := congrArg (↑· : ℝ≥0 → ℝ) (hS a₁' a₂' b hπ_eq)
    simpa only [NNReal.coe_sum, coe_timeReversedMatrix_val_apply_eq_markovBackwardRatio] using hcoe

/-- Every row-stochastic matrix `P` with a strictly positive `P`-invariant `p : PMF A` is backward
lumpable along any constant map `fun _ : A ↦ b₀`. -/
theorem isBackwardLumpable_const (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) (b₀ : B) :
    IsBackwardLumpable P p (fun _ : A ↦ b₀) := by
  rw [isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix P p hp_inv hp_pos]
  intro x₁ x₁' y₂ _
  by_cases hy : b₀ = y₂
  · simp only [hy, Finset.filter_true_of_mem (fun _ _ ↦ trivial)]
    rw [sum_row_of_mem_rowStochastic (timeReversedMatrix P p hp_inv hp_pos).property x₁,
      sum_row_of_mem_rowStochastic (timeReversedMatrix P p hp_inv hp_pos).property x₁']
  · simp [hy]

/-- **Reversibility coincidence**: when `toKernel P` is reversible with respect to `p.toMeasure`
and `p` is strictly positive on `A`, backward lumpability of `(P, p, π)` coincides with forward
strong lumpability `IsStronglyLumpable P π`. -/
theorem isBackwardLumpable_iff_isStronglyLumpable_of_isReversible
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hrev : (toKernel P).IsReversible p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) (π : A → B) :
    IsBackwardLumpable P p π ↔ IsStronglyLumpable P π := by
  have hp_inv : (toKernel P).Invariant p.toMeasure := hrev.invariant
  rw [isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix P p hp_inv hp_pos π,
    (isReversible_toKernel_iff_timeReversedMatrix_eq P p hp_inv hp_pos).mp hrev]

/-- For an irreducible row-stochastic matrix `P` on a nonempty finite state space whose kernel is
reversible with respect to `(stationaryPMF P hP).toMeasure`, backward lumpability at
`stationaryPMF P hP` coincides with forward strong lumpability. -/
theorem IsIrreducible.isBackwardLumpable_iff_isStronglyLumpable_of_isReversible
    [Nonempty A] {P : Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P)
    (hrev : (toKernel P).IsReversible (stationaryPMF P hP).toMeasure) (π : A → B) :
    IsBackwardLumpable P (stationaryPMF P hP) π ↔ IsStronglyLumpable P π :=
  Matrix.rowStochastic.isBackwardLumpable_iff_isStronglyLumpable_of_isReversible hrev
    (stationaryPMF_pos P hP) π

end LumpabilityEquivalences

section WeakLumpabilityFromBackward

variable {A B : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [DecidableEq B] [MeasurableSpace B] [MeasurableSingletonClass B]

private lemma markovChainLaw_congr_kernel {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {κ₁ κ₂ : Kernel S S} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) :
    markovChainLaw ν κ₁ = markovChainLaw ν κ₂ := by
  subst h
  congr!

private noncomputable def extendedLumpedMatrix (M : Matrix.rowStochastic ℝ≥0 A) (π : A → B) :
    Matrix.rowStochastic ℝ≥0 B := by
  classical
  exact ⟨Matrix.of fun y₁ y₂ ↦
      if hy₁ : ∃ x₁ : A, π x₁ = y₁ then
        ∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), M.val hy₁.choose x₂
      else if y₂ = y₁ then 1 else 0,
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun y₁ ↦ by
      simp only [Matrix.of_apply]
      by_cases hy₁ : ∃ x₁ : A, π x₁ = y₁
      · simp only [dite_eq_left hy₁]
        rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
          (fun _ _ ↦ Finset.mem_univ _)]
        exact sum_row_of_mem_rowStochastic M.property hy₁.choose
      · simp [dite_eq_right hy₁]⟩⟩

private lemma toKernel_map_eq_extendedLumpedMatrix (M : Matrix.rowStochastic ℝ≥0 A) {π : A → B}
    (hL : IsStronglyLumpable M π) (x₁ : A) :
    (toKernel M x₁).map π = toKernel (extendedLumpedMatrix M π) (π x₁) := by
  classical
  refine Measure.ext_of_singleton fun y₂ ↦ ?_
  have hpre : π ⁻¹' ({y₂} : Set B) =
      ⋃ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), ({x₂} : Set A) := by ext z; simp
  have hdisj : ((Finset.univ.filter (fun x₂ ↦ π x₂ = y₂) : Finset A) : Set A).PairwiseDisjoint
      (fun x₂ ↦ ({x₂} : Set A)) := fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hex : ∃ x : A, π x = π x₁ := ⟨x₁, rfl⟩
  rw [Measure.map_apply (measurable_of_countable π) (measurableSet_singleton y₂),
    hpre, measure_biUnion_finset hdisj (fun x₂ _ ↦ measurableSet_singleton x₂),
    toKernel_apply_singleton]
  simp only [toKernel_apply_singleton, extendedLumpedMatrix, Matrix.of_apply, dite_eq_left hex]
  rw [hL hex.choose x₁ y₂ hex.choose_spec]
  push_cast
  rfl

private lemma invariant_extendedLumpedMatrix_of_invariant {M : Matrix.rowStochastic ℝ≥0 A}
    {p : PMF A} (hp : (toKernel M).Invariant p.toMeasure) {π : A → B}
    (hL : IsStronglyLumpable M π) :
    (toKernel (extendedLumpedMatrix M π)).Invariant (p.map π).toMeasure := by
  have hmeas : Measurable π := measurable_of_countable π
  rw [Kernel.Invariant, ← PMF.toMeasure_map π p hmeas,
    Measure.bind_map hmeas.aemeasurable (Kernel.aemeasurable _)]
  conv_rhs => rw [← hp]
  rw [Measure.map_comp _ _ hmeas]
  congr 1
  ext1 x₁
  rw [Kernel.map_apply _ hmeas]
  exact (toKernel_map_eq_extendedLumpedMatrix M hL x₁).symm

private lemma markovChainLaw_map_eq_of_rev_intertwine
    {P P_rev : Matrix.rowStochastic ℝ≥0 A} {Q Q_rev : Matrix.rowStochastic ℝ≥0 B}
    {p : PMF A} {π : A → B}
    (hp_inv : (toKernel P).Invariant p.toMeasure)
    (hP_rev : toKernel P_rev = (toKernel P).timeReversed p.toMeasure)
    (hq_inv : (toKernel Q_rev).Invariant (p.map π).toMeasure)
    (hQ : toKernel Q = (toKernel Q_rev).timeReversed (p.map π).toMeasure)
    (hlaw_rev : (markovChainLaw p.toMeasure (toKernel P_rev)).map (fun x n ↦ π (x n)) =
      markovChainLaw (p.map π).toMeasure (toKernel Q_rev)) :
    (markovChainLaw p.toMeasure (toKernel P)).map (fun x n ↦ π (x n)) =
      markovChainLaw (p.map π).toMeasure (toKernel Q) := by
  have hπ_meas : Measurable π := measurable_of_countable π
  have hπ_seq : Measurable fun x : ℕ → A ↦ fun n ↦ π (x n) :=
    measurable_pi_iff.mpr fun n ↦ hπ_meas.comp (measurable_pi_apply n)
  refine measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  let pfxA : (ℕ → A) → (Fin (n + 1) → A) := fun x i ↦ x i.1
  let pfxB : (ℕ → B) → (Fin (n + 1) → B) := fun y i ↦ y i.1
  let mapPfx : (Fin (n + 1) → A) → (Fin (n + 1) → B) := fun u i ↦ π (u i)
  let initB : (Fin (n + 1) → B) → (Fin n → B) := fun w i ↦ w i.castSucc
  have hpfxA : Measurable pfxA := by fun_prop
  have hpfxB : Measurable pfxB := by fun_prop
  have hmapPfx : Measurable mapPfx := measurable_pi_iff.mpr fun i ↦
    hπ_meas.comp (measurable_pi_apply i)
  have hinitB : Measurable initB := by fun_prop
  have hproj : prefixProj B n = initB ∘ pfxB := by funext y i; rfl
  suffices hpfx_eq :
      ((markovChainLaw p.toMeasure (toKernel P)).map (fun x k ↦ π (x k))).map pfxB =
        (markovChainLaw (p.map π).toMeasure (toKernel Q)).map pfxB by
    rw [hproj, ← Measure.map_map hinitB hpfxB, ← Measure.map_map hinitB hpfxB, hpfx_eq]
  suffices hrev_eq :
      (((markovChainLaw p.toMeasure (toKernel P)).map (fun x k ↦ π (x k))).map pfxB).map
          (Kernel.revPrefix n) =
        ((markovChainLaw (p.map π).toMeasure (toKernel Q)).map pfxB).map (Kernel.revPrefix n) by
    have hinj := congrArg (fun ν : Measure (Fin (n + 1) → B) ↦ ν.map (Kernel.revPrefix n)) hrev_eq
    simpa only [Measure.map_map (Kernel.measurable_revPrefix n) (Kernel.measurable_revPrefix n),
      show Kernel.revPrefix n ∘ Kernel.revPrefix n = id from funext (Kernel.revPrefix_revPrefix n),
      Measure.map_id] using hinj
  have hLHS :
      (((markovChainLaw p.toMeasure (toKernel P)).map (fun x k ↦ π (x k))).map pfxB).map
          (Kernel.revPrefix n) =
        (markovChainLaw (p.map π).toMeasure (toKernel Q_rev)).map pfxB := by
    rw [Measure.map_map hpfxB hπ_seq, Measure.map_map (Kernel.measurable_revPrefix n)
        (hpfxB.comp hπ_seq),
      show Kernel.revPrefix n ∘ (pfxB ∘ fun x k ↦ π (x k)) =
        mapPfx ∘ Kernel.revPrefix n ∘ pfxA from rfl,
      ← Measure.map_map hmapPfx ((Kernel.measurable_revPrefix n).comp hpfxA),
      ← Measure.map_map (Kernel.measurable_revPrefix n) hpfxA]
    have := hp_inv.isMarkovKernel_timeReversed
    have hrevP := (hp_inv.markovChainLaw_map_prefix_map_revPrefix_eq n).trans
      (congrArg (Measure.map pfxA) (markovChainLaw_congr_kernel p.toMeasure hP_rev.symm))
    rw [hrevP, Measure.map_map hmapPfx hpfxA,
      show mapPfx ∘ pfxA = pfxB ∘ (fun x k ↦ π (x k)) from rfl,
      ← Measure.map_map hpfxB hπ_seq, hlaw_rev]
  have hRHS :
      ((markovChainLaw (p.map π).toMeasure (toKernel Q)).map pfxB).map (Kernel.revPrefix n) =
        (markovChainLaw (p.map π).toMeasure (toKernel Q_rev)).map pfxB := by
    have := hq_inv.isMarkovKernel_timeReversed
    have hrevQ := (hq_inv.markovChainLaw_map_prefix_map_revPrefix_eq n).trans
      (congrArg (Measure.map pfxB) (markovChainLaw_congr_kernel (p.map π).toMeasure hQ.symm))
    rw [← hrevQ, Measure.map_map (Kernel.measurable_revPrefix n) (Kernel.measurable_revPrefix n),
      show Kernel.revPrefix n ∘ Kernel.revPrefix n = id from funext (Kernel.revPrefix_revPrefix n),
      Measure.map_id]
  exact hLHS.trans hRHS.symm

/-- **Backward lumpability implies weak lumpability at stationarity**: if `p : PMF A` is strictly
positive and invariant under `toKernel P` and `IsBackwardLumpable P p π` holds, then `P` is weakly
lumpable at `p` (`IsWeaklyLumpableAt P π p`), i.e., pushing the stationary forward Markov chain
`markovChainLaw p.toMeasure (toKernel P)` coordinatewise along `π` yields a homogeneous Markov
chain law on `B` with initial distribution `p.map π`. -/
theorem IsBackwardLumpable.isWeaklyLumpableAt {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    {π : A → B} (hBL : IsBackwardLumpable P p π)
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a) :
    IsWeaklyLumpableAt P π p := by
  let P_rev := timeReversedMatrix P p hp_inv hp_pos
  have hS : IsStronglyLumpable P_rev π :=
    (isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix P p hp_inv hp_pos π).mp hBL
  have hp_rev_inv : (toKernel P_rev).Invariant p.toMeasure :=
    invariant_timeReversedMatrix P p hp_inv hp_pos
  let Q_rev := extendedLumpedMatrix P_rev π
  have hq_inv : (toKernel Q_rev).Invariant (p.map π).toMeasure :=
    invariant_extendedLumpedMatrix_of_invariant hp_rev_inv hS
  let κQ : Kernel B B := (toKernel Q_rev).timeReversed (p.map π).toMeasure
  have : IsMarkovKernel κQ := hq_inv.isMarkovKernel_timeReversed
  let Q : Matrix.rowStochastic ℝ≥0 B := ⟨κQ.toMatrix, κQ.toMatrix_mem_rowStochastic⟩
  refine ⟨Q, markovChainLaw_map_eq_of_rev_intertwine hp_inv
    (toKernel_timeReversedMatrix_eq_timeReversed P p hp_inv hp_pos) hq_inv
    (Kernel.toKernel_toMatrix κQ) ?_⟩
  rw [← PMF.toMeasure_map π p (measurable_of_countable π)]
  exact Measure.markovChainLaw_map_comp p.toMeasure (toKernel P_rev) (toKernel Q_rev)
    (measurable_of_countable π) (toKernel_map_eq_extendedLumpedMatrix P_rev hS)

/-- **Stationary weak lumpability of irreducible backward-lumpable chains**: if `P` is irreducible
on a nonempty finite state space `A` and `IsBackwardLumpable P (stationaryPMF P hP) π`, then `P`
is weakly lumpable at `stationaryPMF P hP`. -/
theorem IsBackwardLumpable.isWeaklyLumpableAt_stationaryPMF [Nonempty A]
    {P : Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hBL : IsBackwardLumpable P (stationaryPMF P hP) π) :
    IsWeaklyLumpableAt P π (stationaryPMF P hP) :=
  hBL.isWeaklyLumpableAt (invariant_stationaryPMF P hP) (stationaryPMF_pos P hP)

/-- Explicit transition-matrix identification under backward lumpability and surjectivity of `π`:
pushing `markovChainLaw p.toMeasure (toKernel P)` coordinatewise along a surjective `π : A → B`
yields `markovChainLaw (p.map π).toMeasure` driven by the `timeReversedMatrix` of
`lumpedMatrix (timeReversedMatrix P p hp_inv hp_pos) hπ`. -/
theorem markovChainLaw_map_eq_of_isBackwardLumpable {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (toKernel P).Invariant p.toMeasure) (hp_pos : ∀ a : A, 0 < p a)
    {π : A → B} (hπ : Function.Surjective π) (hBL : IsBackwardLumpable P p π) :
    ∃ (hq_inv : (toKernel (lumpedMatrix (timeReversedMatrix P p hp_inv hp_pos) hπ)).Invariant
          (p.map π).toMeasure)
      (hq_pos : ∀ b : B, 0 < (p.map π) b),
      (markovChainLaw p.toMeasure (toKernel P)).map (fun x n ↦ π (x n)) =
        markovChainLaw (p.map π).toMeasure (toKernel
          (timeReversedMatrix (lumpedMatrix (timeReversedMatrix P p hp_inv hp_pos) hπ)
            (p.map π) hq_inv hq_pos)) := by
  let P_rev := timeReversedMatrix P p hp_inv hp_pos
  have hS : IsStronglyLumpable P_rev π :=
    (isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix P p hp_inv hp_pos π).mp hBL
  have hp_rev_inv : (toKernel P_rev).Invariant p.toMeasure :=
    invariant_timeReversedMatrix P p hp_inv hp_pos
  let Q_rev := lumpedMatrix P_rev hπ
  have hπ_meas : Measurable π := measurable_of_countable π
  have hq_inv : (toKernel Q_rev).Invariant (p.map π).toMeasure := by
    rw [Kernel.Invariant, ← PMF.toMeasure_map π p hπ_meas,
      Measure.bind_map hπ_meas.aemeasurable (Kernel.aemeasurable _)]
    conv_rhs => rw [← hp_rev_inv]
    rw [Measure.map_comp _ _ hπ_meas]
    congr 1; ext1 x₁; rw [Kernel.map_apply _ hπ_meas]
    exact (toKernel_map_eq_lumpedMatrix P_rev hπ hS x₁).symm
  have hq_pos : ∀ b : B, 0 < (p.map π) b := fun b ↦ by
    obtain ⟨a, rfl⟩ := hπ b
    rw [PMF.map_apply]
    exact lt_of_lt_of_le (by simpa using hp_pos a) (le_tsum _ a)
  exact ⟨hq_inv, hq_pos, markovChainLaw_map_eq_of_rev_intertwine hp_inv
    (toKernel_timeReversedMatrix_eq_timeReversed P p hp_inv hp_pos) hq_inv
    (toKernel_timeReversedMatrix_eq_timeReversed Q_rev (p.map π) hq_inv hq_pos)
    (markovChainLaw_map_lumpedMatrix P_rev hπ hS p)⟩

end WeakLumpabilityFromBackward

/-! ### 4. Mutual Non-Implication & Sharpness Witnesses on `Fin 3 → Fin 2` -/

section SeparationWitnesses

private noncomputable def forwardWitnessVal : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  Matrix.of fun (i j : Fin 3) ↦
    match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 3
    | 0, 2 => 1 / 6
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 4
    | 1, 2 => 1 / 4
    | 2, 0 => 1 / 2
    | 2, 1 => 1 / 4
    | 2, 2 => 1 / 4

private noncomputable def forwardWitnessMatrix : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨forwardWitnessVal, mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
    fin_cases i <;> rw [Fin.sum_univ_three] <;> simp only [forwardWitnessVal, Matrix.of_apply] <;>
      norm_num⟩⟩

private def forwardWitnessProj : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 1

private noncomputable def forwardWitnessPMFVal : Fin 3 → ℝ≥0
  | 0 => 1 / 2
  | 1 => 7 / 24
  | 2 => 5 / 24

private noncomputable def forwardWitnessPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ (forwardWitnessPMFVal i : ℝ≥0∞)) (by
    norm_cast
    rw [Fin.sum_univ_three]
    simp only [forwardWitnessPMFVal]
    norm_num)

/-- **Forward strongly lumpable, non-backward-lumpable witness on `Fin 3 → Fin 2`**: there exist an
irreducible row-stochastic matrix `P` on `Fin 3` and a surjective map `π : Fin 3 → Fin 2` such that
`P` satisfies `IsStronglyLumpable P π` yet fails `IsBackwardLumpable P (stationaryPMF P hP) π`. -/
theorem exists_isStronglyLumpable_not_isBackwardLumpable :
    ∃ (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (hP : IsIrreducible P) (π : Fin 3 → Fin 2),
      Function.Surjective π ∧ IsStronglyLumpable P π ∧
        ¬ IsBackwardLumpable P (stationaryPMF P hP) π := by
  have hnn : ∀ i j : Fin 3, 0 ≤ (forwardWitnessMatrix.val.map (↑· : ℝ≥0 → ℝ)) i j :=
    fun _ _ ↦ NNReal.coe_nonneg _
  have hP : IsIrreducible forwardWitnessMatrix := by
    rw [isIrreducible_iff, Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    refine ⟨1, zero_lt_one, ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [pow_one, Matrix.map_apply, forwardWitnessMatrix, forwardWitnessVal,
        Matrix.of_apply] <;> norm_num
  have hπ_surj : Function.Surjective forwardWitnessProj
    | 0 => ⟨0, rfl⟩
    | 1 => ⟨1, rfl⟩
  have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
  have hSL : IsStronglyLumpable forwardWitnessMatrix forwardWitnessProj := by
    intro x₁ x₁' y₂ hπx
    have h0 : Finset.univ.filter (fun z : Fin 3 ↦ forwardWitnessProj z = 0) = {0} := by decide
    have h1 : Finset.univ.filter (fun z : Fin 3 ↦ forwardWitnessProj z = 1) = {1, 2} := by decide
    rcases hfin2 y₂ with rfl | rfl
    · rw [h0, Finset.sum_singleton, Finset.sum_singleton]
      fin_cases x₁ <;> fin_cases x₁' <;>
        simp [forwardWitnessMatrix, forwardWitnessVal]
    · rw [h1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      fin_cases x₁ <;> fin_cases x₁' <;>
        simp only [forwardWitnessProj] at hπx <;>
        try contradiction
      all_goals
        simp only [forwardWitnessMatrix, forwardWitnessVal, Matrix.of_apply]
  have hp_inv : (toKernel forwardWitnessMatrix).Invariant forwardWitnessPMF.toMeasure := by
    rw [invariant_toKernel_toMeasure_iff_vecMul]
    ext j
    fin_cases j <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, forwardWitnessMatrix,
        forwardWitnessVal, Matrix.of_apply, forwardWitnessPMF, PMF.ofFintype_apply,
        ENNReal.toNNReal_coe, forwardWitnessPMFVal, NNReal.coe_add, NNReal.coe_mul] <;>
      norm_num
  have hp_eq : stationaryPMF forwardWitnessMatrix hP = forwardWitnessPMF :=
    (stationaryPMF_unique hP hp_inv).symm
  refine ⟨forwardWitnessMatrix, hP, forwardWitnessProj, hπ_surj, hSL, fun hBL ↦ ?_⟩
  rw [hp_eq] at hBL
  have hneq := hBL 0 1 2 rfl
  have hfilt0 : Finset.univ.filter (fun a : Fin 3 ↦ forwardWitnessProj a = 0) = {0} := by decide
  rw [hfilt0, Finset.sum_singleton, Finset.sum_singleton,
    Dynamics.markovBackwardRatio_apply, Dynamics.markovBackwardRatio_apply] at hneq
  have hv0 : (forwardWitnessPMF 0).toReal = 1 / 2 := by
    simp only [forwardWitnessPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, forwardWitnessPMFVal]
    norm_num
  have hv1 : (forwardWitnessPMF 1).toReal = 7 / 24 := by
    simp only [forwardWitnessPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, forwardWitnessPMFVal]
    norm_num
  have hv2 : (forwardWitnessPMF 2).toReal = 5 / 24 := by
    simp only [forwardWitnessPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, forwardWitnessPMFVal]
    norm_num
  have hP01 : (forwardWitnessMatrix.val 0 1 : ℝ) = 1 / 3 := by
    simp only [forwardWitnessMatrix, forwardWitnessVal, Matrix.of_apply]; norm_num
  have hP02 : (forwardWitnessMatrix.val 0 2 : ℝ) = 1 / 6 := by
    simp only [forwardWitnessMatrix, forwardWitnessVal, Matrix.of_apply]; norm_num
  rw [hv0, hv1, hv2, hP01, hP02] at hneq
  norm_num at hneq

/-- **Backward-lumpable, non-strongly-lumpable witness on `Fin 3 → Fin 2`**: there exist an
irreducible row-stochastic matrix `P` on `Fin 3` and a surjective map `π : Fin 3 → Fin 2` such that
`P` satisfies `IsBackwardLumpable P (stationaryPMF P hP) π` yet fails forward
`IsStronglyLumpable P π`. -/
theorem exists_isBackwardLumpable_not_isStronglyLumpable :
    ∃ (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (hP : IsIrreducible P) (π : Fin 3 → Fin 2),
      Function.Surjective π ∧ IsBackwardLumpable P (stationaryPMF P hP) π ∧
        ¬ IsStronglyLumpable P π := by
  obtain ⟨P₀, hP₀, π, hπ_surj, hSL₀, hnotBL₀⟩ := exists_isStronglyLumpable_not_isBackwardLumpable
  let p := stationaryPMF P₀ hP₀
  have hp_inv : (toKernel P₀).Invariant p.toMeasure := invariant_stationaryPMF P₀ hP₀
  have hp_pos : ∀ a : Fin 3, 0 < p a := stationaryPMF_pos P₀ hP₀
  let P₁ := timeReversedMatrix P₀ p hp_inv hp_pos
  have hP₁ : IsIrreducible P₁ := hP₀.timeReversedMatrix hp_inv hp_pos
  have hp_inv₁ : (toKernel P₁).Invariant p.toMeasure :=
    invariant_timeReversedMatrix P₀ p hp_inv hp_pos
  have hp_eq₁ : stationaryPMF P₁ hP₁ = p := (stationaryPMF_unique hP₁ hp_inv₁).symm
  refine ⟨P₁, hP₁, π, hπ_surj, ?_, ?_⟩
  · rw [hp_eq₁,
      isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix P₁ p hp_inv₁ hp_pos π,
      timeReversedMatrix_timeReversedMatrix P₀ p hp_inv hp_pos hp_inv₁]
    exact hSL₀
  · intro hSL₁
    exact hnotBL₀
      ((isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix P₀ p hp_inv hp_pos π).mpr
        hSL₁)

/-- **Stationary weak lumpability without strong lumpability on an irreducible chain**: there exist
an irreducible row-stochastic matrix `P` on `Fin 3` and a surjective map `π : Fin 3 → Fin 2` such
that `P` is weakly lumpable at `stationaryPMF P hP` yet fails `IsStronglyLumpable P π`. -/
theorem exists_isIrreducible_isWeaklyLumpableAt_not_isStronglyLumpable :
    ∃ (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (hP : IsIrreducible P) (π : Fin 3 → Fin 2),
      Function.Surjective π ∧ IsWeaklyLumpableAt P π (stationaryPMF P hP) ∧
        ¬ IsStronglyLumpable P π := by
  obtain ⟨P, hP, π, hπ_surj, hBL, hnotSL⟩ := exists_isBackwardLumpable_not_isStronglyLumpable
  exact ⟨P, hP, π, hπ_surj, hBL.isWeaklyLumpableAt_stationaryPMF hP, hnotSL⟩

/-- **Sharpness of `∀ a, 0 < p a` in `isBackwardLumpable_iff_isStronglyLumpable_of_isReversible`**:
when `p : PMF (Fin 3)` is allowed to have zero-mass states, `(toKernel P).IsReversible p.toMeasure`
and `IsBackwardLumpable P p π` can both hold while `IsStronglyLumpable P π` fails. -/
theorem exists_isReversible_isBackwardLumpable_not_isStronglyLumpable :
    ∃ (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (p : PMF (Fin 3)) (π : Fin 3 → Fin 2),
      Function.Surjective π ∧ (toKernel P).IsReversible p.toMeasure ∧
        IsBackwardLumpable P p π ∧ ¬ IsStronglyLumpable P π := by
  let P : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
    ⟨Matrix.of fun (i j : Fin 3) ↦
        match i, j with
        | 0, 0 => 1
        | 1, 0 => 1
        | 2, 2 => 1
        | _, _ => 0,
      mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
        fin_cases i <;> rw [Fin.sum_univ_three] <;> simp [Matrix.of_apply]⟩⟩
  let p : PMF (Fin 3) := PMF.pure 0
  have hπ_surj : Function.Surjective forwardWitnessProj
    | 0 => ⟨0, rfl⟩
    | 1 => ⟨1, rfl⟩
  have hrev : (toKernel P).IsReversible p.toMeasure := by
    rw [isReversible_toKernel_toMeasure_iff_isSymm_diagonal_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, p]
  have hBL : IsBackwardLumpable P p forwardWitnessProj := by
    intro b a₁' a₂' hπ
    fin_cases a₁' <;> fin_cases a₂' <;> simp only [forwardWitnessProj] at hπ <;> try contradiction
    · rfl
    · rfl
    · simp [Dynamics.markovBackwardRatio_apply, p]
    · simp [Dynamics.markovBackwardRatio_apply, p]
    · rfl
  have hnotSL : ¬ IsStronglyLumpable P forwardWitnessProj := by
    intro hSL
    have h12 := hSL 1 2 0 rfl
    have hfilt : Finset.univ.filter (fun z : Fin 3 ↦ forwardWitnessProj z = 0) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h12
    simp [P] at h12
  exact ⟨P, p, forwardWitnessProj, hπ_surj, hrev, hBL, hnotSL⟩

end SeparationWitnesses

end Matrix.rowStochastic

end Papers.arxiv_2101_00608
