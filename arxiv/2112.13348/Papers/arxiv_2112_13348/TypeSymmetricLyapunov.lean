/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Mixed Hegselmann-Krause
   Dynamics II", arXiv:2112.13348, https://arxiv.org/abs/2112.13348, DOI:
   https://doi.org/10.3934/dcdsb.2022200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2112_13348.Models

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Lattice

/-!
# Type-Symmetric Weighted-Order-Statistic Lyapunov Functional

This module establishes a self-contained discrete-time Lyapunov dissipation inequality for
type-symmetric row-stochastic updates on finite agent sets `V` and applies it to time-varying
mixed Hegselmann–Krause dynamics (`Papers.arxiv_2112_13348.mixedHKTrajectory`) on
`EuclideanSpace ℝ (Fin d)`, both deterministically (pointwise) and in expectation under a
probability measure `P` on stubbornness weights `α`.

For any `R ≥ 1` and scalar vector `y : V → ℝ`, the exponentially weighted sorted sum
`sortedWeightedSum R y = ∑ r : Fin |V|, R ^ r * y_{(r)}` is sublinear in `y` by the rearrangement
inequality. When `B : Matrix V V ℝ` is row-stochastic with diagonal entries `≥ η > 0` and
type-symmetric off-diagonal lower bound `B i j ≠ 0 → η ≤ B j i`, choosing `R = 1 + 2 / η` yields
for every upper-level indicator `1_{U_k}` crossed by a positive entry a drop of at least `η / 2`.
In the stochastic setting where each agent `j` has `P {ω | θ ≤ 1 - α ω j} ≥ p_min > 0`, taking
`η = p_min * θ / |V|` and `R = 1 + 2 / η` gives the same `η * δ / 2` expected drop across any
`δ`-nontrivial profile component without requiring all agents to be simultaneously active.

## Main declarations

- `Papers.arxiv_2112_13348.sortedWeightedSum`: exponentially weighted sorted order-statistic sum.
- `Papers.arxiv_2112_13348.sortedWeightedSum_eq_sup'`: variational supremum over permutations.
- `Papers.arxiv_2112_13348.continuous_sortedWeightedSum`: continuity of `sortedWeightedSum R`.
- `Papers.arxiv_2112_13348.sortedWeightedSum_sub_mulVec_ge_of_reachable`: scalar one-step drop
  `(η / 2) * |y u - y v| ≤ sortedWeightedSum R y - sortedWeightedSum R (B *ᵥ y)` across reachable
  pairs of a type-symmetric row-stochastic matrix `B`.
- `Papers.arxiv_2112_13348.coordWeightedEnergy`: coordinate sum of `sortedWeightedSum` on
  `EuclideanSpace ℝ (Fin d)`, with `continuous_coordWeightedEnergy`, `le_coordWeightedEnergy_of_le`,
  and `coordWeightedEnergy_le_of_le`.
- `Papers.arxiv_2112_13348.integral_coordWeightedEnergy_sub_mixedHKStep_ge`: expected one-step
  `coordWeightedEnergy` drop for random stubbornness `α : Ω → V → ℝ`.
- `Papers.arxiv_2112_13348.eventually_allComponentsDeltaTrivial_of_eventually_typeSymmetric`:
  asymptotic componentwise `δ`-triviality for any time-varying update graph sequence `G_tilde`
  whose active profile edges eventually have both endpoints bounded away from `1`.

## Source correspondence

Supports the full-generality time-varying group-interaction and asymmetric pair-interaction proofs
of Theorem 5 and Corollary 6 in
`main.tex` (`arXiv:2112.13348`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Matrix

namespace Papers.arxiv_2112_13348

/-! ### 1. Exponentially Weighted Sorted Sum and Rearrangement Sublinearity -/

section SortedWeightedSum

variable {V : Type*} [Fintype V]

/-- Exponentially weighted sum of the nondecreasingly sorted entries of `y : V → ℝ`:
`∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y_{(r)}`. -/
noncomputable def sortedWeightedSum (R : ℝ) (y : V → ℝ) : ℝ :=
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let y' : Fin (Fintype.card V) → ℝ := y ∘ e
  ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y' (Tuple.sort y' r)

theorem sortedWeightedSum_def (R : ℝ) (y : V → ℝ) :
    sortedWeightedSum R y =
      ∑ r : Fin (Fintype.card V),
        R ^ (r : ℕ) * (y ∘ (Fintype.equivFin V).symm)
          (Tuple.sort (y ∘ (Fintype.equivFin V).symm) r) := rfl

private lemma monovary_pow_of_monotone {n : ℕ} {R : ℝ} (hR : 1 ≤ R) {g : Fin n → ℝ}
    (hg : Monotone g) : Monovary (fun r : Fin n ↦ R ^ (r : ℕ)) g := by
  intro i j hij
  by_contra hlt
  have hji : j ≤ i := le_of_not_ge fun h ↦ hlt (pow_le_pow_right₀ hR h)
  exact not_lt_of_ge (hg hji) hij

/-- Rearrangement upper bound: for `1 ≤ R`, every bijection `σ : Fin |V| ≃ V` satisfies
`∑ r, R ^ r * y (σ r) ≤ sortedWeightedSum R y`. -/
theorem sum_pow_mul_comp_le_sortedWeightedSum {R : ℝ} (hR : 1 ≤ R) (y : V → ℝ)
    (σ : Fin (Fintype.card V) ≃ V) :
    ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y (σ r) ≤ sortedWeightedSum R y := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let y' : Fin (Fintype.card V) → ℝ := y ∘ e
  let π : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort y'
  let τ : Equiv.Perm (Fin (Fintype.card V)) := σ.trans (e.symm.trans π.symm)
  have hmono : Monotone (y' ∘ π) := Tuple.monotone_sort y'
  have hmv : Monovary (fun r : Fin (Fintype.card V) ↦ R ^ (r : ℕ)) (y' ∘ π) :=
    monovary_pow_of_monotone hR hmono
  have hrearr := hmv.sum_mul_comp_perm_le_sum_mul (σ := τ)
  have hcomp : ∀ r : Fin (Fintype.card V), (y' ∘ π) (τ r) = y (σ r) := fun r ↦ by
    simp [y', τ]
  rw [sortedWeightedSum_def]
  calc ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y (σ r)
      = ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * (y' ∘ π) (τ r) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hcomp]
    _ ≤ ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * (y' ∘ π) r := hrearr

/-- Any bijection `σ : Fin |V| ≃ V` sorting `y` in nondecreasing order computes
`sortedWeightedSum R y` whenever `1 ≤ R`. -/
theorem sortedWeightedSum_eq_sum_of_monotone {R : ℝ} (hR : 1 ≤ R) {y : V → ℝ}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : Monotone (y ∘ σ)) :
    sortedWeightedSum R y = ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y (σ r) := by
  refine le_antisymm ?_ (sum_pow_mul_comp_le_sortedWeightedSum hR y σ)
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let π : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (y ∘ e)
  let τ : Equiv.Perm (Fin (Fintype.card V)) := π.trans (e.trans σ.symm)
  have hmv : Monovary (fun r : Fin (Fintype.card V) ↦ R ^ (r : ℕ)) (y ∘ σ) :=
    monovary_pow_of_monotone hR hσ
  have hrearr := hmv.sum_mul_comp_perm_le_sum_mul (σ := τ)
  have hcomp : ∀ r : Fin (Fintype.card V), (y ∘ σ) (τ r) = (y ∘ e) (π r) := fun r ↦ by
    simp [τ]
  rw [sortedWeightedSum_def]
  calc ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * (y ∘ e) (π r)
      = ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * (y ∘ σ) (τ r) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hcomp]
    _ ≤ ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * (y ∘ σ) r := hrearr

/-- `sortedWeightedSum R` on a constant vector `fun _ ↦ c`. -/
theorem sortedWeightedSum_const (R c : ℝ) :
    sortedWeightedSum R (fun _ : V ↦ c) = (∑ r : Fin (Fintype.card V), R ^ (r : ℕ)) * c := by
  simp [sortedWeightedSum_def, Finset.sum_mul]

/-- Subadditivity of `sortedWeightedSum R` for `1 ≤ R`. -/
theorem sortedWeightedSum_add_le {R : ℝ} (hR : 1 ≤ R) (y₁ y₂ : V → ℝ) :
    sortedWeightedSum R (y₁ + y₂) ≤ sortedWeightedSum R y₁ + sortedWeightedSum R y₂ := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ : Fin (Fintype.card V) ≃ V := (Tuple.sort ((y₁ + y₂) ∘ e)).trans e
  have hsum :
      sortedWeightedSum R (y₁ + y₂) =
        (∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y₁ (σ r)) +
          ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y₂ (σ r) := by
    rw [sortedWeightedSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [σ, e, Equiv.trans_apply, Function.comp_apply, Pi.add_apply]
    ring
  rw [hsum]
  exact add_le_add (sum_pow_mul_comp_le_sortedWeightedSum hR y₁ σ)
    (sum_pow_mul_comp_le_sortedWeightedSum hR y₂ σ)

/-- Positive homogeneity of `sortedWeightedSum R` for `1 ≤ R` and `0 ≤ c`. -/
theorem sortedWeightedSum_smul_of_nonneg {R c : ℝ} (hR : 1 ≤ R) (hc : 0 ≤ c) (y : V → ℝ) :
    sortedWeightedSum R (c • y) = c * sortedWeightedSum R y := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ : Fin (Fintype.card V) ≃ V := (Tuple.sort (y ∘ e)).trans e
  have hmono : Monotone ((c • y) ∘ σ) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (Tuple.monotone_sort (y ∘ e) hij) hc
  rw [sortedWeightedSum_eq_sum_of_monotone hR hmono, sortedWeightedSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, σ, Equiv.trans_apply, Function.comp_apply]
  ring

/-- Finite-sum subadditivity of `sortedWeightedSum R` for `1 ≤ R`. -/
theorem sortedWeightedSum_sum_le {ι : Type*} (s : Finset ι) {R : ℝ} (hR : 1 ≤ R)
    (f : ι → V → ℝ) :
    sortedWeightedSum R (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sortedWeightedSum R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change sortedWeightedSum R (fun _ : V ↦ (0 : ℝ)) ≤ 0
    rw [sortedWeightedSum_const, mul_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sortedWeightedSum_add_le hR (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

/-- Lower bound on `sortedWeightedSum R y` from a uniform entrywise lower bound `m ≤ y i`. -/
theorem mul_le_sortedWeightedSum_of_forall_le {R : ℝ} (hR : 1 ≤ R) {y : V → ℝ} {m : ℝ}
    (hm : ∀ i : V, m ≤ y i) :
    (∑ r : Fin (Fintype.card V), R ^ (r : ℕ)) * m ≤ sortedWeightedSum R y := by
  rw [sortedWeightedSum_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (hm _) (pow_nonneg (zero_le_one.trans hR) _)

/-- Upper bound on `sortedWeightedSum R y` from a uniform entrywise upper bound `y i ≤ M`. -/
theorem sortedWeightedSum_le_mul_of_forall_le {R : ℝ} (hR : 1 ≤ R) {y : V → ℝ} {M : ℝ}
    (hM : ∀ i : V, y i ≤ M) :
    sortedWeightedSum R y ≤ (∑ r : Fin (Fintype.card V), R ^ (r : ℕ)) * M := by
  rw [sortedWeightedSum_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (hM _) (pow_nonneg (zero_le_one.trans hR) _)

/-- Variational representation of `sortedWeightedSum R y` (`1 ≤ R`) as the maximum over all
bijections `Fin |V| ≃ V`. -/
theorem sortedWeightedSum_eq_sup' [DecidableEq V] {R : ℝ} (hR : 1 ≤ R) (y : V → ℝ) :
    sortedWeightedSum R y =
      Finset.univ.sup' ⟨(Fintype.equivFin V).symm, Finset.mem_univ _⟩
        (fun σ : Fin (Fintype.card V) ≃ V ↦
          ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y (σ r)) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ₀ : Fin (Fintype.card V) ≃ V := (Tuple.sort (y ∘ e)).trans e
  have hσ₀ : Monotone (y ∘ σ₀) := Tuple.monotone_sort (y ∘ e)
  refine le_antisymm ?_ ?_
  · rw [sortedWeightedSum_eq_sum_of_monotone hR hσ₀]
    exact Finset.le_sup'
      (fun σ : Fin (Fintype.card V) ≃ V ↦ ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y (σ r))
      (Finset.mem_univ σ₀)
  · exact Finset.sup'_le _ _ fun σ _ ↦ sum_pow_mul_comp_le_sortedWeightedSum hR y σ

private lemma continuous_finset_sum_fun {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `sortedWeightedSum R : (V → ℝ) → ℝ` whenever `1 ≤ R`. -/
theorem continuous_sortedWeightedSum {R : ℝ} (hR : 1 ≤ R) :
    Continuous (sortedWeightedSum R : (V → ℝ) → ℝ) := by
  classical
  have heq : (sortedWeightedSum R : (V → ℝ) → ℝ) =
      fun y ↦ Finset.univ.sup' ⟨(Fintype.equivFin V).symm, Finset.mem_univ _⟩
        (fun σ : Fin (Fintype.card V) ≃ V ↦
          ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) * y (σ r)) :=
    funext (sortedWeightedSum_eq_sup' hR)
  rw [heq]
  exact Continuous.finset_sup'_apply ⟨(Fintype.equivFin V).symm, Finset.mem_univ _⟩
    fun σ _ ↦ continuous_finset_sum_fun _ fun r _ ↦ continuous_const.mul (continuous_apply (σ r))

end SortedWeightedSum

/-! ### 2. Layer-Cake Cut Drop for Type-Symmetric Row-Stochastic Matrices -/

section TypeSymmetricDrop

variable {V : Type*} [Fintype V]

/-- Upper-level indicator associated with bijection `σ : Fin |V| ≃ V` and threshold `k : ℕ`:
`1` on `{i | k ≤ (σ.symm i).1}` and `0` elsewhere. -/
private def upperInd (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) (i : V) : ℝ :=
  if k ≤ (σ.symm i).1 then 1 else 0

private lemma sortedWeightedSum_upperInd {R : ℝ} (hR : 1 ≤ R)
    (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) :
    sortedWeightedSum R (upperInd σ k) =
      ∑ r : Fin (Fintype.card V), if k ≤ r.1 then R ^ (r : ℕ) else 0 := by
  have hmono : Monotone (upperInd σ k ∘ σ) := by
    intro a b hab
    simp only [Function.comp_apply, upperInd, Equiv.symm_apply_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact False.elim (h2 (le_trans h1 hab))
    · exact zero_le_one
    · exact le_rfl
  rw [sortedWeightedSum_eq_sum_of_monotone hR hmono]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [upperInd, Equiv.symm_apply_apply]
  split_ifs <;> ring

private lemma upperInd_mulVec_le_one {B : Matrix V V ℝ} (hB_nn : ∀ i j : V, 0 ≤ B i j)
    (hB_sum : ∀ i : V, ∑ j : V, B i j = 1) (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) (i : V) :
    (B *ᵥ upperInd σ k) i ≤ 1 := by
  rw [Matrix.mulVec, dotProduct, ← hB_sum i]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [upperInd]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact hB_nn i j

private lemma upperInd_mulVec_le_one_sub {B : Matrix V V ℝ} (hB_nn : ∀ i j : V, 0 ≤ B i j)
    (hB_sum : ∀ i : V, ∑ j : V, B i j = 1) (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) {i j₀ : V}
    (hj₀ : (σ.symm j₀).1 < k) :
    (B *ᵥ upperInd σ k) i ≤ 1 - B i j₀ := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : V, B i j = B i j₀ + ∑ j ∈ Finset.univ.erase j₀, B i j :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ B i j) (Finset.mem_univ j₀)).symm
  have hsum_eq :
      (∑ j : V, B i j * upperInd σ k j) =
        ∑ j ∈ Finset.univ.erase j₀, B i j * upperInd σ k j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ B i j * upperInd σ k j) (Finset.mem_univ j₀)]
    have h0 : upperInd σ k j₀ = 0 := by simp [upperInd, not_le.mpr hj₀]
    rw [h0, mul_zero, zero_add]
  have hle_erase :
      (∑ j ∈ Finset.univ.erase j₀, B i j * upperInd σ k j) ≤
        ∑ j ∈ Finset.univ.erase j₀, B i j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [upperInd]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact hB_nn i j
  rw [hsum_eq]
  linarith [hB_sum i]

private lemma sortedWeightedSum_upperInd_sub_mulVec_ge_neg_sum {B : Matrix V V ℝ}
    (hB_nn : ∀ i j : V, 0 ≤ B i j) (hB_sum : ∀ i : V, ∑ j : V, B i j = 1)
    {R : ℝ} (hR : 1 ≤ R) (σ : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk_lt : k < Fintype.card V) :
    -(∑ r ∈ Finset.range k, R ^ r) ≤
      sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k) := by
  have hv_le : ∀ i : V, (B *ᵥ upperInd σ k) i ≤ 1 := upperInd_mulVec_le_one hB_nn hB_sum σ k
  have hw_le : sortedWeightedSum R (B *ᵥ upperInd σ k) ≤
      ∑ r : Fin (Fintype.card V), R ^ (r : ℕ) := by
    simpa only [mul_one] using sortedWeightedSum_le_mul_of_forall_le hR hv_le
  rw [sortedWeightedSum_upperInd hR σ k]
  have hsplit :
      (∑ r : Fin (Fintype.card V), R ^ (r : ℕ)) -
        (∑ r : Fin (Fintype.card V), if k ≤ r.1 then R ^ (r : ℕ) else 0) =
        ∑ r ∈ Finset.range k, R ^ r := by
    rw [← Finset.sum_sub_distrib]
    have hpoint : ∀ r : Fin (Fintype.card V),
        R ^ (r : ℕ) - (if k ≤ r.1 then R ^ (r : ℕ) else 0) =
          if r.1 < k then R ^ (r : ℕ) else 0 := fun r ↦ by
      by_cases h : k ≤ r.1
      · have hnot : ¬ r.1 < k := not_lt.mpr h
        simp [h, hnot]
      · have hlt : r.1 < k := not_le.mp h
        simp [h, hlt]
    simp_rw [hpoint, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun r ↦ r.1)
      (fun m ↦ if hm : m < k then ⟨m, lt_trans hm hk_lt⟩
        else ⟨0, lt_of_le_of_lt (Nat.zero_le k) hk_lt⟩) ?_ ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro m hm; simp [Finset.mem_range.mp hm]
    · intro r hr; ext; simp [(Finset.mem_filter.mp hr).2]
    · intro m hm; simp [Finset.mem_range.mp hm]
    · intro _ _; rfl
  linarith

private lemma sortedWeightedSum_upperInd_sub_mulVec_ge_of_edge {B : Matrix V V ℝ}
    (hB_nn : ∀ i j : V, 0 ≤ B i j) (hB_sum : ∀ i : V, ∑ j : V, B i j = 1)
    {η₀ R : ℝ} (hR : 1 ≤ R) (hB_diag : ∀ i : V, η₀ ≤ B i i)
    (σ : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk_lt : k < Fintype.card V) {i₀ j₀ : V}
    (hi₀ : (σ.symm i₀).1 < k) (hj₀ : k ≤ (σ.symm j₀).1) (hBji : η₀ ≤ B j₀ i₀) :
    η₀ * R ^ k - (1 - η₀) * ∑ r ∈ Finset.range k, R ^ r ≤
      sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k) := by
  classical
  let v : V → ℝ := B *ᵥ upperInd σ k
  let low : Finset V := Finset.univ.filter fun x ↦ (σ.symm x).1 < k
  have hj₀_not_low : j₀ ∉ low := by simp [low, not_lt.mpr hj₀]
  have hlow_card : low.card = k := by
    have hbij : low = (Finset.univ.filter fun r : Fin (Fintype.card V) ↦ r.1 < k).image σ := by
      ext x
      simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨σ.symm x, h, σ.apply_symm_apply x⟩,
        fun ⟨r, hr, hrx⟩ ↦ by rwa [← hrx, Equiv.symm_apply_apply]⟩
    rw [hbij, Finset.card_image_of_injective _ σ.injective]
    have hinj :
        Finset.image (fun m : Fin k ↦ (⟨m.1, lt_trans m.2 hk_lt⟩ : Fin (Fintype.card V)))
          Finset.univ = Finset.univ.filter fun r : Fin (Fintype.card V) ↦ r.1 < k := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.2, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
    rw [← hinj, Finset.card_image_of_injective _
      (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_fin]
  have hsmall_sub : insert j₀ low ⊆ Finset.univ.filter fun x ↦ v x ≤ 1 - η₀ := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxlow
    · exact (upperInd_mulVec_le_one_sub hB_nn hB_sum σ k hi₀).trans (by linarith)
    · have hxlt : (σ.symm x).1 < k := (Finset.mem_filter.mp hxlow).2
      exact (upperInd_mulVec_le_one_sub hB_nn hB_sum σ k hxlt).trans (by linarith [hB_diag x])
  have hsmall_card : k + 1 ≤ (Finset.univ.filter fun x ↦ v x ≤ 1 - η₀).card := by
    calc k + 1 = (insert j₀ low).card := by
          rw [Finset.card_insert_of_notMem hj₀_not_low, hlow_card]
      _ ≤ (Finset.univ.filter fun x ↦ v x ≤ 1 - η₀).card := Finset.card_le_card hsmall_sub
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let τ : Fin (Fintype.card V) ≃ V := (Tuple.sort (v ∘ e)).trans e
  have hτ_mono : Monotone (v ∘ τ) := Tuple.monotone_sort (v ∘ e)
  have hτ_small : ∀ r : Fin (Fintype.card V), r.1 ≤ k → v (τ r) ≤ 1 - η₀ := by
    intro r hr
    by_contra hgt
    push Not at hgt
    have hsub_compl :
        Finset.univ.filter (fun x : V ↦ v x ≤ 1 - η₀) ⊆
          (Finset.univ.filter fun s : Fin (Fintype.card V) ↦ s.1 < r.1).image τ := by
      intro x hx
      have hxle : v x ≤ 1 - η₀ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨τ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        τ.apply_symm_apply x⟩
      by_contra hge
      push Not at hge
      have hle' : v (τ r) ≤ v (τ (τ.symm x)) := hτ_mono hge
      rw [τ.apply_symm_apply] at hle'
      linarith
    have hcard_lt : (Finset.univ.filter fun s : Fin (Fintype.card V) ↦ s.1 < r.1).card = r.1 := by
      have hinj :
          Finset.image (fun m : Fin r.1 ↦ (⟨m.1, lt_trans m.2 r.2⟩ : Fin (Fintype.card V)))
            Finset.univ = Finset.univ.filter fun s : Fin (Fintype.card V) ↦ s.1 < r.1 := by
        ext s
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.2, fun hs ↦ ⟨⟨s.1, hs⟩, rfl⟩⟩
      rw [← hinj, Finset.card_image_of_injective _
        (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_fin]
    have hle_r : (Finset.univ.filter fun x ↦ v x ≤ 1 - η₀).card ≤ r.1 :=
      (Finset.card_le_card hsub_compl).trans
        ((Finset.card_image_of_injective _ τ.injective).trans hcard_lt).le
    omega
  have hR_pos : 0 < R := by linarith
  have hv_upper :
      sortedWeightedSum R v ≤
        ∑ r : Fin (Fintype.card V),
          if r.1 ≤ k then R ^ (r : ℕ) * (1 - η₀) else R ^ (r : ℕ) := by
    rw [sortedWeightedSum_eq_sum_of_monotone hR hτ_mono]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    split_ifs with hr
    · exact mul_le_mul_of_nonneg_left (hτ_small r hr) (pow_nonneg hR_pos.le _)
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (upperInd_mulVec_le_one hB_nn hB_sum σ k (τ r))
          (pow_nonneg hR_pos.le _)
  have hterm_diff :
      (∑ r : Fin (Fintype.card V), if k ≤ r.1 then R ^ (r : ℕ) else 0) -
        (∑ r : Fin (Fintype.card V),
          if r.1 ≤ k then R ^ (r : ℕ) * (1 - η₀) else R ^ (r : ℕ)) =
        η₀ * R ^ k - (1 - η₀) * ∑ r ∈ Finset.range k, R ^ r := by
    rw [← Finset.sum_sub_distrib]
    have hpoint :
        ∀ r : Fin (Fintype.card V),
          (if k ≤ r.1 then R ^ (r : ℕ) else 0) -
            (if r.1 ≤ k then R ^ (r : ℕ) * (1 - η₀) else R ^ (r : ℕ)) =
            (if r.1 = k then η₀ * R ^ k else 0) -
              if r.1 < k then (1 - η₀) * R ^ (r : ℕ) else 0 := fun r ↦ by
      rcases lt_trichotomy r.1 k with hlt | heq | hgt
      · have hle : r.1 ≤ k := hlt.le
        have hnotge : ¬ k ≤ r.1 := not_le.mpr hlt
        have hne : r.1 ≠ k := hlt.ne
        simp only [hnotge, hle, hne, hlt, ↓reduceIte]; ring
      · subst heq
        simp only [le_refl, lt_self_iff_false, ↓reduceIte]; ring
      · have hle : k ≤ r.1 := hgt.le
        have hnotle : ¬ r.1 ≤ k := not_le.mpr hgt
        have hne : r.1 ≠ k := hgt.ne'
        have hnotlt : ¬ r.1 < k := not_lt.mpr hgt.le
        simp only [hle, hnotle, hne, hnotlt, ↓reduceIte]; ring
    simp_rw [hpoint, Finset.sum_sub_distrib]
    have h1 :
        (∑ r : Fin (Fintype.card V), if r.1 = k then η₀ * R ^ k else 0) = η₀ * R ^ k := by
      rw [Finset.sum_eq_single (⟨k, hk_lt⟩ : Fin (Fintype.card V))]
      · simp
      · intro r _ hr; simp [show r.1 ≠ k from fun h ↦ hr (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 :
        (∑ r : Fin (Fintype.card V), if r.1 < k then (1 - η₀) * R ^ (r : ℕ) else 0) =
          (1 - η₀) * ∑ r ∈ Finset.range k, R ^ r := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun r ↦ r.1)
        (fun m ↦ if hm : m < k then ⟨m, lt_trans hm hk_lt⟩
          else ⟨0, lt_of_le_of_lt (Nat.zero_le k) hk_lt⟩) ?_ ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro m hm; simp [Finset.mem_range.mp hm]
      · intro r hr; ext; simp [(Finset.mem_filter.mp hr).2]
      · intro m hm; simp [Finset.mem_range.mp hm]
      · intro _ _; rfl
    rw [h1, h2]
  rw [sortedWeightedSum_upperInd hR σ k]
  linarith

private lemma mulVec_upperInd_eq_of_no_cross {B : Matrix V V ℝ}
    (hB_sum : ∀ i : V, ∑ j : V, B i j = 1) {H : SimpleGraph V}
    (hB_H : ∀ i j : V, i ≠ j → B i j ≠ 0 → H.Adj i j)
    (σ : Fin (Fintype.card V) ≃ V) (k : ℕ)
    (hno : ¬ ∃ i j : V, (σ.symm i).1 < k ∧ k ≤ (σ.symm j).1 ∧ H.Adj i j) :
    B *ᵥ upperInd σ k = upperInd σ k := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : k ≤ (σ.symm i).1
  · have hzero : ∀ j : V, (σ.symm j).1 < k → B i j = 0 := fun j hj ↦ by
      by_contra hne
      have hij : i ≠ j := fun h ↦ by subst h; exact not_le.mpr hj hi
      exact hno ⟨j, i, hj, hi, (hB_H i j hij hne).symm⟩
    have hsum : ∑ j : V, B i j * upperInd σ k j = ∑ j : V, B i j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [upperInd]
      by_cases hj : k ≤ (σ.symm j).1
      · simp [hj]
      · simp [hj, hzero j (not_le.mp hj)]
    rw [hsum, hB_sum i]; simp [upperInd, hi]
  · have hilt : (σ.symm i).1 < k := not_le.mp hi
    have hzero : ∀ j : V, k ≤ (σ.symm j).1 → B i j = 0 := fun j hj ↦ by
      by_contra hne
      have hij : i ≠ j := fun h ↦ by subst h; exact not_le.mpr hilt hj
      exact hno ⟨i, j, hilt, hj, hB_H i j hij hne⟩
    have hsum : ∑ j : V, B i j * upperInd σ k j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        dsimp only [upperInd]
        by_cases hj : k ≤ (σ.symm j).1
        · simp [hj, hzero j hj]
        · simp [hj]
    rw [hsum]; simp [upperInd, hi]

private lemma sortedWeightedSum_upperInd_sub_mulVec_nonneg {B : Matrix V V ℝ}
    (hB_nn : ∀ i j : V, 0 ≤ B i j) (hB_sum : ∀ i : V, ∑ j : V, B i j = 1)
    {η : ℝ} (hη_pos : 0 < η)
    (hB_diag : ∀ i : V, η ≤ B i i) (hB_sym : ∀ i j : V, B i j ≠ 0 → η ≤ B j i)
    (σ : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk_lt : k < Fintype.card V) :
    let R : ℝ := 1 + 2 / η
    0 ≤ sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k) ∧
      ((∃ i j : V, (σ.symm i).1 < k ∧ k ≤ (σ.symm j).1 ∧ η ≤ B j i) →
        η / 2 ≤ sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k)) := by
  classical
  intro R
  have hR_ge : 1 ≤ R := by dsimp only [R]; linarith [div_pos zero_lt_two hη_pos]
  have hR_pos : 0 < R := by linarith
  have hdrop_of_cross :
      (∃ i j : V, (σ.symm i).1 < k ∧ k ≤ (σ.symm j).1 ∧ η ≤ B j i) →
        η / 2 ≤ sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k) := by
    rintro ⟨i₀, j₀, hi₀, hj₀, hBji⟩
    have hdiff_ge := sortedWeightedSum_upperInd_sub_mulVec_ge_of_edge hB_nn hB_sum hR_ge
      hB_diag σ hk_lt hi₀ hj₀ hBji
    have hgeom : ∑ r ∈ Finset.range k, R ^ r ≤ (η / 2) * R ^ k := by
      have hR_sub : R - 1 = 2 / η := by dsimp only [R]; ring
      have hmul := geom_sum_mul R k
      have hle : (∑ r ∈ Finset.range k, R ^ r) * (R - 1) ≤ R ^ k := by
        rw [hmul]; linarith
      calc ∑ r ∈ Finset.range k, R ^ r
          = ((∑ r ∈ Finset.range k, R ^ r) * (R - 1)) * (η / 2) := by
              rw [mul_assoc, hR_sub]; field_simp [hη_pos.ne']
        _ ≤ R ^ k * (η / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (η / 2) * R ^ k := mul_comm _ _
    have h1sub_le : (1 - η) * ∑ r ∈ Finset.range k, R ^ r ≤ (η / 2) * R ^ k := by
      calc (1 - η) * ∑ r ∈ Finset.range k, R ^ r
          ≤ 1 * ((η / 2) * R ^ k) :=
            mul_le_mul (by linarith) hgeom
              (Finset.sum_nonneg fun r _ ↦ pow_nonneg hR_pos.le r) zero_le_one
        _ = (η / 2) * R ^ k := one_mul _
    have hRk_ge1 : (1 : ℝ) ≤ R ^ k := one_le_pow₀ hR_ge
    have hfinal : η / 2 ≤ η * R ^ k - (1 - η) * ∑ r ∈ Finset.range k, R ^ r := by
      have h1 : (η / 2) * R ^ k ≤ η * R ^ k - (1 - η) * ∑ r ∈ Finset.range k, R ^ r := by linarith
      nlinarith
    exact hfinal.trans hdiff_ge
  refine ⟨?_, hdrop_of_cross⟩
  by_cases hcross : ∃ i j : V, (σ.symm i).1 < k ∧ k ≤ (σ.symm j).1 ∧ η ≤ B j i
  · exact le_trans (by positivity) (hdrop_of_cross hcross)
  · push Not at hcross
    have hfixed : B *ᵥ upperInd σ k = upperInd σ k := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      by_cases hi : k ≤ (σ.symm i).1
      · have hzero : ∀ j : V, (σ.symm j).1 < k → B i j = 0 := fun j hj ↦ by
          by_contra hne
          have h1 : η ≤ B j i := hB_sym i j hne
          have h2 : η ≤ B i j := hB_sym j i (by linarith)
          exact not_le.mpr (hcross j i hj hi) h2
        have hsum : ∑ j : V, B i j * upperInd σ k j = ∑ j : V, B i j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [upperInd]
          by_cases hj : k ≤ (σ.symm j).1
          · simp [hj]
          · simp [hj, hzero j (not_le.mp hj)]
        rw [hsum, hB_sum i]; simp [upperInd, hi]
      · have hilt : (σ.symm i).1 < k := not_le.mp hi
        have hzero : ∀ j : V, k ≤ (σ.symm j).1 → B i j = 0 := fun j hj ↦ by
          by_contra hne
          exact not_le.mpr (hcross i j hilt hj) (hB_sym i j hne)
        have hsum : ∑ j : V, B i j * upperInd σ k j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            dsimp only [upperInd]
            by_cases hj : k ≤ (σ.symm j).1
            · simp [hj, hzero j hj]
            · simp [hj]
        rw [hsum]; simp [upperInd, hi]
    rw [hfixed, sub_self]

omit [Fintype V] in
private lemma walk_crosses_cut {H : SimpleGraph V} {u v : V} (p : H.Walk u v) (P : V → Prop)
    (hu : ¬ P u) (hv : P v) : ∃ a b : V, H.Adj a b ∧ ¬ P a ∧ P b := by
  induction p with
  | nil => exact False.elim (hu hv)
  | @cons x y z hadj q ih =>
    by_cases hy : P y
    · exact ⟨x, y, hadj, hu, hy⟩
    · exact ih hy hv

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (f (m + 1) - f m) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma layerCake_sub_mulVec_ge [Nonempty V] {B : Matrix V V ℝ}
    (hB_sum : ∀ i : V, ∑ j : V, B i j = 1) {R : ℝ} (hR : 1 ≤ R) (y : V → ℝ) :
    let n : ℕ := Fintype.card V
    let e : Fin n ≃ V := (Fintype.equivFin V).symm
    let σ : Fin n ≃ V := (Tuple.sort (y ∘ e)).trans e
    let gap : ℕ → ℝ := fun k ↦
      if hk : 1 ≤ k ∧ k < n then
        y (σ ⟨k, hk.2⟩) - y (σ ⟨k - 1, by omega⟩)
      else 0
    (∀ k : ℕ, 0 ≤ gap k) ∧
      ∑ k ∈ Finset.Ico 1 n,
          gap k * (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k)) ≤
        sortedWeightedSum R y - sortedWeightedSum R (B *ᵥ y) := by
  intro n e σ gap
  have hn_pos : 0 < n := Fintype.card_pos
  have hσ_mono : Monotone (y ∘ σ) := Tuple.monotone_sort (y ∘ e)
  let y0 : ℝ := y (σ ⟨0, hn_pos⟩)
  have hgap_nn : ∀ k : ℕ, 0 ≤ gap k := fun k ↦ by
    dsimp only [gap]
    split_ifs with hk
    · exact sub_nonneg.mpr (hσ_mono (show (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨k, hk.2⟩ by
        simp only [Fin.mk_le_mk]; omega))
    · exact le_rfl
  have hlayer : y = (fun _ : V ↦ y0) + ∑ k ∈ Finset.Ico 1 n, gap k • upperInd σ k := by
    ext i
    let r : Fin n := σ.symm i
    have hr_lt : r.1 < n := r.2
    have hi_eq : y i = y (σ r) := by simp [r]
    rw [hi_eq, Pi.add_apply, Finset.sum_apply]
    let f : ℕ → ℝ := fun m ↦ if hm : m < n then y (σ ⟨m, hm⟩) else 0
    have hsum_val :
        (∑ k ∈ Finset.Ico 1 n, (gap k • upperInd σ k) i) =
          ∑ m ∈ Finset.range r.1, (f (m + 1) - f m) := by
      have hfilter :
          (∑ k ∈ Finset.Ico 1 n, (gap k • upperInd σ k) i) =
            ∑ k ∈ (Finset.Ico 1 n).filter (· ≤ r.1), gap k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, upperInd, r]
        split_ifs <;> ring
      rw [hfilter]
      refine Finset.sum_nbij' (fun k ↦ k - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
        have h2 := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_range]; omega
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
        omega
      · intro m _; omega
      · intro k hk
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
        have hk1' : k - 1 + 1 = k := by omega
        have hklt' : k - 1 < n := by omega
        simp only [gap, h1, h2, and_self, ↓reduceDIte, f, hk1', hklt']
    rw [hsum_val, Finset.sum_range_sub f r.1]
    simp [f, r.2, hn_pos, y0]
  have hW_y :
      sortedWeightedSum R y =
        sortedWeightedSum R (fun _ : V ↦ y0) +
          ∑ k ∈ Finset.Ico 1 n, gap k * sortedWeightedSum R (upperInd σ k) := by
    rw [sortedWeightedSum_eq_sum_of_monotone hR hσ_mono, sortedWeightedSum_const]
    simp_rw [sortedWeightedSum_upperInd hR σ, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlayer_r := congrFun hlayer (σ r)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, upperInd,
      Equiv.symm_apply_apply] at hlayer_r
    rw [hlayer_r, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hBy_eq : B *ᵥ y = (fun _ : V ↦ y0) + ∑ k ∈ Finset.Ico 1 n, gap k • (B *ᵥ upperInd σ k) := by
    have hBconst : B *ᵥ (fun _ : V ↦ y0) = fun _ : V ↦ y0 := by
      ext i; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hB_sum i]
    have hBsum :
        B *ᵥ (∑ k ∈ Finset.Ico 1 n, gap k • upperInd σ k) =
          ∑ k ∈ Finset.Ico 1 n, gap k • (B *ᵥ upperInd σ k) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    conv_lhs => rw [hlayer]
    rw [Matrix.mulVec_add, hBconst, hBsum]
  have hW_By :
      sortedWeightedSum R (B *ᵥ y) ≤
        sortedWeightedSum R (fun _ : V ↦ y0) +
          ∑ k ∈ Finset.Ico 1 n, gap k * sortedWeightedSum R (B *ᵥ upperInd σ k) := by
    rw [hBy_eq]
    refine (sortedWeightedSum_add_le hR _ _).trans (add_le_add le_rfl ?_)
    refine (sortedWeightedSum_sum_le (Finset.Ico 1 n) hR _).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [sortedWeightedSum_smul_of_nonneg hR (hgap_nn k)]
  have hsub :
      (∑ k ∈ Finset.Ico 1 n, gap k * sortedWeightedSum R (upperInd σ k)) -
        (∑ k ∈ Finset.Ico 1 n, gap k * sortedWeightedSum R (B *ᵥ upperInd σ k)) =
        ∑ k ∈ Finset.Ico 1 n,
          gap k * (sortedWeightedSum R (upperInd σ k) -
            sortedWeightedSum R (B *ᵥ upperInd σ k)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm
  exact ⟨hgap_nn, by linarith⟩

/-- **Type-symmetric scalar Lyapunov dissipation inequality**: if `B : Matrix V V ℝ` is
row-stochastic with `η ≤ B i i` (`0 < η ≤ 1`) and `B i j ≠ 0 → η ≤ B j i`, and `H : SimpleGraph V`
satisfies `H.Adj i j → η ≤ B j i`, then with `R = 1 + 2 / η`, for every `y : V → ℝ` we have
`0 ≤ sortedWeightedSum R y - sortedWeightedSum R (B *ᵥ y)`, and for every `H`-reachable pair
`(u, v)`, `(η / 2) * |y u - y v| ≤ sortedWeightedSum R y - sortedWeightedSum R (B *ᵥ y)`. -/
theorem sortedWeightedSum_sub_mulVec_ge_of_reachable {B : Matrix V V ℝ}
    (hB_nn : ∀ i j : V, 0 ≤ B i j) (hB_sum : ∀ i : V, ∑ j : V, B i j = 1)
    {η : ℝ} (hη_pos : 0 < η)
    (hB_diag : ∀ i : V, η ≤ B i i) (hB_sym : ∀ i j : V, B i j ≠ 0 → η ≤ B j i)
    {H : SimpleGraph V} (hH : ∀ ⦃i j : V⦄, H.Adj i j → η ≤ B j i) (y : V → ℝ) :
    let R : ℝ := 1 + 2 / η
    0 ≤ sortedWeightedSum R y - sortedWeightedSum R (B *ᵥ y) ∧
      ∀ ⦃u v : V⦄, H.Reachable u v →
        (η / 2) * |y u - y v| ≤ sortedWeightedSum R y - sortedWeightedSum R (B *ᵥ y) := by
  intro R
  have hR_ge : 1 ≤ R := by dsimp only [R]; linarith [div_pos zero_lt_two hη_pos]
  by_cases hV : Nonempty V
  · let n : ℕ := Fintype.card V
    let e : Fin n ≃ V := (Fintype.equivFin V).symm
    let σ : Fin n ≃ V := (Tuple.sort (y ∘ e)).trans e
    have hσ_mono : Monotone (y ∘ σ) := Tuple.monotone_sort (y ∘ e)
    let gap : ℕ → ℝ := fun k ↦
      if hk : 1 ≤ k ∧ k < n then y (σ ⟨k, hk.2⟩) - y (σ ⟨k - 1, by omega⟩) else 0
    obtain ⟨hgap_nn, hlayer_drop⟩ := layerCake_sub_mulVec_ge hB_sum hR_ge y
    have hcut_nn : ∀ k ∈ Finset.Ico 1 n,
        0 ≤ sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k) :=
      fun k hk ↦ (sortedWeightedSum_upperInd_sub_mulVec_nonneg hB_nn hB_sum hη_pos hB_diag
        hB_sym σ (Finset.mem_Ico.mp hk).2).1
    refine ⟨(Finset.sum_nonneg fun k hk ↦ mul_nonneg (hgap_nn k) (hcut_nn k hk)).trans hlayer_drop,
      ?_⟩
    intro u v huv
    have hdir :
        ∀ {a b : V}, H.Reachable a b → (σ.symm a).1 ≤ (σ.symm b).1 →
          (η / 2) * (y b - y a) ≤ sortedWeightedSum R y - sortedWeightedSum R (B *ᵥ y) := by
      intro a b hab hle
      obtain ⟨p⟩ := hab
      let ra : Fin n := σ.symm a
      let rb : Fin n := σ.symm b
      have hsub_ico : Finset.Ioc ra.1 rb.1 ⊆ Finset.Ico 1 n := by
        intro k hk
        rw [Finset.mem_Ioc] at hk
        rw [Finset.mem_Ico]
        exact ⟨by omega, lt_of_le_of_lt hk.2 rb.2⟩
      have hcross_each : ∀ k ∈ Finset.Ioc ra.1 rb.1,
          η / 2 ≤
            sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k) := by
        intro k hk
        have hk_ico := hsub_ico hk
        have hka : ¬ k ≤ (σ.symm a).1 := not_le.mpr (Finset.mem_Ioc.mp hk).1
        have hkb : k ≤ (σ.symm b).1 := (Finset.mem_Ioc.mp hk).2
        obtain ⟨x, z, hxz, hxk, hzk⟩ :=
          walk_crosses_cut p (fun w ↦ k ≤ (σ.symm w).1) hka hkb
        exact (sortedWeightedSum_upperInd_sub_mulVec_nonneg hB_nn hB_sum hη_pos hB_diag
          hB_sym σ (Finset.mem_Ico.mp hk_ico).2).2
          ⟨x, z, not_le.mp hxk, hzk, hH hxz⟩
      have hsum_gaps :
          ∑ k ∈ Finset.Ioc ra.1 rb.1, gap k = y b - y a := by
        let f : ℕ → ℝ := fun m ↦ if hm : m < n then y (σ ⟨m, hm⟩) else 0
        have heq_f :
            ∑ k ∈ Finset.Ioc ra.1 rb.1, gap k =
              ∑ m ∈ Finset.Ico ra.1 rb.1, (f (m + 1) - f m) := by
          refine Finset.sum_nbij' (fun k ↦ k - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Ico]; omega
          · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Ioc]; omega
          · intro k hk; rw [Finset.mem_Ioc] at hk; omega
          · intro m _; omega
          · intro k hk
            have hk_ico := hsub_ico hk
            have hk1 := (Finset.mem_Ico.mp hk_ico).1
            have hkn := (Finset.mem_Ico.mp hk_ico).2
            have hk1' : k - 1 + 1 = k := by omega
            have hklt' : k - 1 < n := by omega
            simp only [gap, hk1, hkn, and_self, ↓reduceDIte, f, hk1', hklt']
        rw [heq_f, sum_Ico_succ_sub f hle]
        have ha_eq : y a = y (σ ra) := by simp [ra]
        have hb_eq : y b = y (σ rb) := by simp [rb]
        simp [f, ha_eq, hb_eq]
      calc (η / 2) * (y b - y a)
          = ∑ k ∈ Finset.Ioc ra.1 rb.1, gap k * (η / 2) := by
              rw [← Finset.sum_mul, hsum_gaps, mul_comm]
        _ ≤ ∑ k ∈ Finset.Ioc ra.1 rb.1,
              gap k *
                (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k)) :=
              Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hcross_each k hk) (hgap_nn k)
        _ ≤ ∑ k ∈ Finset.Ico 1 n,
              gap k *
                (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B *ᵥ upperInd σ k)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_ico
                fun k hk _ ↦ mul_nonneg (hgap_nn k) (hcut_nn k hk)
        _ ≤ sortedWeightedSum R y - sortedWeightedSum R (B *ᵥ y) := hlayer_drop
    rcases le_total (σ.symm u).1 (σ.symm v).1 with hle | hle
    · have hy_le : y u ≤ y v := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          hσ_mono (show σ.symm u ≤ σ.symm v from hle)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy_le)]
      exact hdir huv hle
    · have hy_le : y v ≤ y u := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          hσ_mono (show σ.symm v ≤ σ.symm u from hle)
      rw [abs_of_nonneg (sub_nonneg.mpr hy_le)]
      exact hdir huv.symm hle
  · have hzero : ∀ z : V → ℝ, sortedWeightedSum R z = 0 := fun z ↦ by
      rw [sortedWeightedSum_def]
      exact Finset.sum_eq_zero fun r _ ↦ False.elim (hV ⟨(Fintype.equivFin V).symm r⟩)
    exact ⟨by simp [hzero], fun u _ _ ↦ False.elim (hV ⟨u⟩)⟩

end TypeSymmetricDrop

/-! ### 3. Coordinate Energy and Time-Varying Trajectory Convergence -/

section TrajectoryConvergence

variable {V : Type*} [Fintype V]

/-- Coordinate sum of `sortedWeightedSum R` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordWeightedEnergy {d : ℕ} (R : ℝ) (x : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, sortedWeightedSum R fun i : V ↦ (x i).ofLp k

theorem coordWeightedEnergy_def {d : ℕ} (R : ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    coordWeightedEnergy R x = ∑ k : Fin d, sortedWeightedSum R fun i : V ↦ (x i).ofLp k := rfl

private lemma euclideanSpace_norm_le_sum_abs {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ≤ ∑ k : Fin d, |z.ofLp k| := by
  have hsq : ‖z‖ ^ 2 ≤ (∑ k : Fin d, |z.ofLp k|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_sq :
        ∑ k : Fin d, ‖z.ofLp k‖ ^ 2 = ∑ k : Fin d, |z.ofLp k| ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs]
    rw [hsum_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
  have hnn : 0 ≤ ∑ k : Fin d, |z.ofLp k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg z]

/-- **One-step drop of `coordWeightedEnergy`** under `mixedHKStep` when every profile edge has
both endpoints bounded above by `γ < 1` (with `η = (1 - γ) / |V|` and `R = 1 + 2 / η`). -/
theorem coordWeightedEnergy_sub_mixedHKStep_ge {d : ℕ} {ε γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    [Nonempty V] (G_tilde : SimpleGraph V) {α : V → ℝ} (hα : ∀ i : V, α i ∈ Set.Icc 0 1)
    (x : V → EuclideanSpace ℝ (Fin d))
    (hact : ∀ ⦃i j : V⦄, (profileGraph ε G_tilde x).Adj i j → α i ≤ γ ∧ α j ≤ γ) :
    let η : ℝ := (1 - γ) / (Fintype.card V : ℝ)
    let R : ℝ := 1 + 2 / η
    0 ≤ coordWeightedEnergy R x - coordWeightedEnergy R (mixedHKStep ε G_tilde α x) ∧
      ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ¬ AllComponentsDeltaTrivial δ (profileGraph ε G_tilde x) x →
        η * δ / 2 <
          coordWeightedEnergy R x - coordWeightedEnergy R (mixedHKStep ε G_tilde α x) := by
  intro η R
  let B : Matrix V V ℝ := mixedHKMatrix ε G_tilde α x
  let H : SimpleGraph V := profileGraph ε G_tilde x
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hγ1) hcard_pos
  have hB_nn : ∀ i j : V, 0 ≤ B i j := fun i j ↦ mixedHKMatrix_nonneg (hα i) j
  have hB_sum : ∀ i : V, ∑ j : V, B i j = 1 := fun i ↦ sum_mixedHKMatrix_eq_one ε G_tilde α x i
  have hB_diag : ∀ i : V, η ≤ B i i := fun i ↦ by
    have h1 : η ≤ (Fintype.card V : ℝ)⁻¹ := by
      dsimp only [η]; rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hcard_pos.le) (by linarith)
    exact h1.trans (diag_mixedHKMatrix_ge_inv_card (hα i))
  have hH_ge : ∀ ⦃i j : V⦄, H.Adj i j → η ≤ B j i := fun i j hadj ↦ by
    have hαj : α j ≤ γ := (hact hadj).2
    have h1 : η ≤ (1 - α j) / (Fintype.card V : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_sub_left hαj 1) hcard_pos.le
    exact h1.trans (offDiag_mixedHKMatrix_ge hadj.symm (hα j))
  have hB_sym : ∀ i j : V, B i j ≠ 0 → η ≤ B j i := fun i j hne ↦ by
    by_cases hij : i = j
    · subst hij; exact hB_diag i
    · have hmem : j ∈ closedProfileNeighbors ε G_tilde x i := by
        by_contra hnot
        exact hne (mixedHKMatrix_eq_zero_of_not_mem_closedProfileNeighbors hnot)
      have hadj : H.Adj i j := (mem_closedProfileNeighbors.mp hmem).resolve_left (Ne.symm hij)
      exact hH_ge hadj
  have hstep_coord : ∀ k : Fin d,
      (fun i : V ↦ (mixedHKStep ε G_tilde α x i).ofLp k) = B *ᵥ fun i : V ↦ (x i).ofLp k :=
    fun k ↦ funext fun i ↦ mixedHKStep_ofLp_apply ε G_tilde α x i k
  have hcoord_all : ∀ k : Fin d,
      0 ≤ sortedWeightedSum R (fun i ↦ (x i).ofLp k) -
          sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde α x i).ofLp k) ∧
        ∀ ⦃u v : V⦄, H.Reachable u v →
          (η / 2) * |(x u).ofLp k - (x v).ofLp k| ≤
            sortedWeightedSum R (fun i ↦ (x i).ofLp k) -
              sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde α x i).ofLp k) := by
    intro k
    rw [hstep_coord k]
    exact sortedWeightedSum_sub_mulVec_ge_of_reachable hB_nn hB_sum hη_pos hB_diag hB_sym
      hH_ge (fun i ↦ (x i).ofLp k)
  refine ⟨?_, ?_⟩
  · rw [coordWeightedEnergy_def, coordWeightedEnergy_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun k _ ↦ (hcoord_all k).1
  · intro δ hδ hnontriv
    rw [allComponentsDeltaTrivial_iff_reachable] at hnontriv
    push Not at hnontriv
    obtain ⟨u, v, huv, hgt⟩ := hnontriv
    rw [coordWeightedEnergy_def, coordWeightedEnergy_def, ← Finset.sum_sub_distrib]
    calc η * δ / 2 = (η / 2) * δ := by ring
      _ < (η / 2) * ‖x u - x v‖ := mul_lt_mul_of_pos_left hgt (half_pos hη_pos)
      _ ≤ (η / 2) * ∑ k : Fin d, |(x u - x v).ofLp k| :=
          mul_le_mul_of_nonneg_left (euclideanSpace_norm_le_sum_abs (x u - x v))
            (half_pos hη_pos).le
      _ = ∑ k : Fin d, (η / 2) * |(x u).ofLp k - (x v).ofLp k| := by
          rw [Finset.mul_sum]; rfl
      _ ≤ ∑ k : Fin d,
            (sortedWeightedSum R (fun i ↦ (x i).ofLp k) -
              sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde α x i).ofLp k)) :=
          Finset.sum_le_sum fun k _ ↦ (hcoord_all k).2 huv

/-- **Deterministic asymptotic componentwise `δ`-triviality for time-varying type-symmetric
updates**: along any update-graph sequence `G_tilde : ℕ → SimpleGraph V` and stubbornness sequence
`α : ℕ → V → ℝ` in `[0, 1]`, if there exists `γ ∈ [0, 1)` such that eventually every active profile
edge `(i, j)` has `α t i ≤ γ` and `α t j ≤ γ`, then for every `δ > 0`, all components of the
profile graph are eventually `δ`-trivial. -/
theorem eventually_allComponentsDeltaTrivial_of_eventually_typeSymmetric {d : ℕ} (ε : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (G_tilde : ℕ → SimpleGraph V) {α : ℕ → V → ℝ}
    (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) (x₀ : V → EuclideanSpace ℝ (Fin d))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hact : ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε G_tilde α x₀
      ∀ ⦃i j : V⦄, (profileGraph ε (G_tilde t) (x t)).Adj i j → α t i ≤ γ ∧ α t j ≤ γ) :
    ∀ᶠ t : ℕ in atTop,
      let x := mixedHKTrajectory ε G_tilde α x₀
      AllComponentsDeltaTrivial δ (profileGraph ε (G_tilde t) (x t)) (x t) := by
  by_cases hV : Nonempty V
  · let x := mixedHKTrajectory ε G_tilde α x₀
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hact
    let η : ℝ := (1 - γ) / (Fintype.card V : ℝ)
    let R : ℝ := 1 + 2 / η
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hγ1) hcard_pos
    have hR_ge : 1 ≤ R := by dsimp only [R]; linarith [div_pos zero_lt_two hη_pos]
    let c₀ : ℝ := η * δ / 2
    have hc₀_pos : 0 < c₀ := by positivity
    -- Uniform lower bound `B₀ ≤ coordWeightedEnergy R (x t)` for all `t : ℕ`.
    let mCoord : Fin d → ℝ := fun k ↦
      Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ (x₀ i).ofLp k
    let B₀ : ℝ := ∑ k : Fin d, (∑ r : Fin (Fintype.card V), R ^ (r : ℕ)) * mCoord k
    have hlower : ∀ t : ℕ, B₀ ≤ coordWeightedEnergy R (x t) := fun t ↦ by
      rw [coordWeightedEnergy_def]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_sortedWeightedSum_of_forall_le hR_ge fun i ↦ ?_
      exact le_mixedHKTrajectory_ofLp hα
        (fun j ↦ Finset.inf'_le (fun u : V ↦ (x₀ u).ofLp k) (Finset.mem_univ j)) t i
    have hstep_nn : ∀ t : ℕ, N₀ ≤ t →
        0 ≤ coordWeightedEnergy R (x t) - coordWeightedEnergy R (x (t + 1)) := fun t ht ↦ by
      have h := (coordWeightedEnergy_sub_mixedHKStep_ge hγ0 hγ1 (G_tilde t) (hα t) (x t)
        (hN₀ t ht)).1
      simpa only [x, mixedHKTrajectory_succ] using h
    have hstep_drop : ∀ t : ℕ, N₀ ≤ t →
        ¬ AllComponentsDeltaTrivial δ (profileGraph ε (G_tilde t) (x t)) (x t) →
        c₀ < coordWeightedEnergy R (x t) - coordWeightedEnergy R (x (t + 1)) := fun t ht hbad ↦ by
      have h := (coordWeightedEnergy_sub_mixedHKStep_ge hγ0 hγ1 (G_tilde t) (hα t) (x t)
        (hN₀ t ht)).2 hδ.le hbad
      simpa only [x, mixedHKTrajectory_succ, c₀] using h
    -- Contradiction if infinitely many steps `t ≥ N₀` are `δ`-nontrivial.
    by_contra hnot_ev
    rw [not_eventually] at hnot_ev
    let bad : ℕ → Prop := fun t ↦
      ¬ AllComponentsDeltaTrivial δ (profileGraph ε (G_tilde t) (x t)) (x t)
    have hfreq_ge : ∃ᶠ t : ℕ in atTop, N₀ ≤ t ∧ bad t :=
      frequently_atTop.mpr fun N ↦ by
        obtain ⟨t, ht_ge, ht_bad⟩ := frequently_atTop.mp hnot_ev (max N N₀)
        exact ⟨t, le_trans (le_max_left _ _) ht_ge, le_trans (le_max_right _ _) ht_ge, ht_bad⟩
    let K : ℕ := Nat.floor ((coordWeightedEnergy R (x N₀) - B₀) / c₀) + 1
    let stepFn : ℕ → ℕ := fun prev ↦ Classical.choose (frequently_atTop.mp hfreq_ge (prev + 1))
    let φ : ℕ → ℕ := fun m ↦ Nat.rec (Classical.choose (frequently_atTop.mp hfreq_ge N₀))
      (fun _ prev ↦ stepFn prev) m
    have hφ0 : N₀ ≤ φ 0 := (Classical.choose_spec (frequently_atTop.mp hfreq_ge N₀)).1
    have hφ_succ : ∀ m : ℕ, φ m + 1 ≤ φ (m + 1) := fun m ↦
      (Classical.choose_spec (frequently_atTop.mp hfreq_ge (φ m + 1))).1
    have hφ_strict : StrictMono φ :=
      strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hφ_succ m)
    have hφ_ge : ∀ m : ℕ, N₀ ≤ φ m := fun m ↦ hφ0.trans (hφ_strict.monotone (Nat.zero_le m))
    have hφ_bad : ∀ m : ℕ, bad (φ m) := fun m ↦ by
      cases m with
      | zero => exact (Classical.choose_spec (frequently_atTop.mp hfreq_ge N₀)).2.2
      | succ m => exact (Classical.choose_spec (frequently_atTop.mp hfreq_ge (φ m + 1))).2.2
    let N_end : ℕ := φ K + 1
    have hsub_ico : (Finset.range K).image φ ⊆ Finset.Ico N₀ N_end := by
      intro t ht
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_Ico]
      exact ⟨hφ_ge m, Nat.lt_succ_of_lt (hφ_strict (Finset.mem_range.mp hm))⟩
    have hsum_K : (K : ℝ) * c₀ ≤ coordWeightedEnergy R (x N₀) - B₀ := by
      calc (K : ℝ) * c₀
          = ∑ _m ∈ Finset.range K, c₀ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range K,
              (coordWeightedEnergy R (x (φ m)) - coordWeightedEnergy R (x (φ m + 1))) :=
            Finset.sum_le_sum fun m _ ↦ (hstep_drop (φ m) (hφ_ge m) (hφ_bad m)).le
        _ = ∑ t ∈ (Finset.range K).image φ,
              (coordWeightedEnergy R (x t) - coordWeightedEnergy R (x (t + 1))) :=
            (Finset.sum_image (f := fun t ↦
              coordWeightedEnergy R (x t) - coordWeightedEnergy R (x (t + 1)))
              (g := φ) (s := Finset.range K) fun a _ b _ h ↦ hφ_strict.injective h).symm
        _ ≤ ∑ t ∈ Finset.Ico N₀ N_end,
              (coordWeightedEnergy R (x t) - coordWeightedEnergy R (x (t + 1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun t ht _ ↦
              hstep_nn t (Finset.mem_Ico.mp ht).1
        _ = coordWeightedEnergy R (x N₀) - coordWeightedEnergy R (x N_end) := by
            have hle : N₀ ≤ N_end := (hφ_ge K).trans (Nat.le_succ _)
            have htel := sum_Ico_succ_sub (fun t ↦ coordWeightedEnergy R (x t)) hle
            have hneg :
                ∑ t ∈ Finset.Ico N₀ N_end,
                  (coordWeightedEnergy R (x t) - coordWeightedEnergy R (x (t + 1))) =
                  -(∑ t ∈ Finset.Ico N₀ N_end,
                    (coordWeightedEnergy R (x (t + 1)) - coordWeightedEnergy R (x t))) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hneg, htel]; ring
        _ ≤ coordWeightedEnergy R (x N₀) - B₀ := sub_le_sub_left (hlower N_end) _
    have hK_gt : coordWeightedEnergy R (x N₀) - B₀ < (K : ℝ) * c₀ := by
      have hlt :
          (coordWeightedEnergy R (x N₀) - B₀) / c₀ <
            (Nat.floor ((coordWeightedEnergy R (x N₀) - B₀) / c₀) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hK_cast :
          (K : ℝ) = (Nat.floor ((coordWeightedEnergy R (x N₀) - B₀) / c₀) : ℝ) + 1 := by
        dsimp only [K]; push_cast; rfl
      rw [hK_cast]
      exact (div_lt_iff₀ hc₀_pos).mp hlt
    linarith
  · exact Eventually.of_forall fun t C ↦ False.elim (hV ⟨C.nonempty_supp.some⟩)

/-- Continuity of `coordWeightedEnergy R` on `V → EuclideanSpace ℝ (Fin d)` whenever `1 ≤ R`. -/
theorem continuous_coordWeightedEnergy {d : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    Continuous (coordWeightedEnergy R : (V → EuclideanSpace ℝ (Fin d)) → ℝ) := by
  refine continuous_finset_sum_fun _ fun k _ ↦ (continuous_sortedWeightedSum hR).comp ?_
  exact continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp
    (continuous_apply i)

/-- Lower bound on `coordWeightedEnergy R x` from coordinatewise entry lower bounds. -/
theorem le_coordWeightedEnergy_of_le {d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {x : V → EuclideanSpace ℝ (Fin d)} {m : Fin d → ℝ}
    (hm : ∀ k : Fin d, ∀ i : V, m k ≤ (x i).ofLp k) :
    (∑ k : Fin d, (∑ r : Fin (Fintype.card V), R ^ (r : ℕ)) * m k) ≤
      coordWeightedEnergy R x := by
  rw [coordWeightedEnergy_def]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_sortedWeightedSum_of_forall_le hR (hm k)

/-- Upper bound on `coordWeightedEnergy R x` from coordinatewise entry upper bounds. -/
theorem coordWeightedEnergy_le_of_le {d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {x : V → EuclideanSpace ℝ (Fin d)} {M : Fin d → ℝ}
    (hM : ∀ k : Fin d, ∀ i : V, (x i).ofLp k ≤ M k) :
    coordWeightedEnergy R x ≤
      ∑ k : Fin d, (∑ r : Fin (Fintype.card V), R ^ (r : ℕ)) * M k := by
  rw [coordWeightedEnergy_def]
  exact Finset.sum_le_sum fun k _ ↦ sortedWeightedSum_le_mul_of_forall_le hR (hM k)

private lemma integrable_upperInd_sub_mulVec {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {B : Ω → Matrix V V ℝ} (hB_meas : ∀ i j : V, Measurable fun ω ↦ B ω i j)
    (hB_nn : ∀ ω : Ω, ∀ i j : V, 0 ≤ B ω i j)
    (hB_sum : ∀ ω : Ω, ∀ i : V, ∑ j : V, B ω i j = 1)
    {R : ℝ} (hR_ge : 1 ≤ R) (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) :
    MeasureTheory.Integrable
      (fun ω ↦ sortedWeightedSum R (upperInd σ k) -
        sortedWeightedSum R (B ω *ᵥ upperInd σ k)) P := by
  have hm_mulVec : Measurable fun ω ↦ B ω *ᵥ upperInd σ k :=
    Measurable.of_eval fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ (hB_meas i j).mul measurable_const
  have hm_f : Measurable fun ω ↦
      sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k) :=
    measurable_const.sub ((continuous_sortedWeightedSum hR_ge).measurable.comp hm_mulVec)
  let C : ℝ := ∑ r : Fin (Fintype.card V), R ^ (r : ℕ)
  refine MeasureTheory.Integrable.of_bound hm_f.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hu0 : 0 ≤ sortedWeightedSum R (upperInd σ k) := by
    have h := mul_le_sortedWeightedSum_of_forall_le hR_ge (y := upperInd σ k) (m := 0) fun i ↦ by
      dsimp only [upperInd]; split_ifs <;> norm_num
    simpa only [mul_zero] using h
  have hu1 : sortedWeightedSum R (upperInd σ k) ≤ C := by
    have h := sortedWeightedSum_le_mul_of_forall_le hR_ge (y := upperInd σ k) (M := 1) fun i ↦ by
      dsimp only [upperInd]; split_ifs <;> norm_num
    simpa only [mul_one] using h
  have hv0 : 0 ≤ sortedWeightedSum R (B ω *ᵥ upperInd σ k) := by
    have h := mul_le_sortedWeightedSum_of_forall_le hR_ge (y := B ω *ᵥ upperInd σ k) (m := 0)
      fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nn ω i j) (by
        dsimp only [upperInd]; split_ifs <;> norm_num)
    simpa only [mul_zero] using h
  have hv1 : sortedWeightedSum R (B ω *ᵥ upperInd σ k) ≤ C := by
    have h := sortedWeightedSum_le_mul_of_forall_le hR_ge (M := 1)
      (upperInd_mulVec_le_one (hB_nn ω) (hB_sum ω) σ k)
    simpa only [mul_one] using h
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma integral_upperInd_sub_mulVec_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {α : Ω → V → ℝ} (hα_meas : Measurable α)
    {B : Ω → Matrix V V ℝ} (hB_meas : ∀ i j : V, Measurable fun ω ↦ B ω i j)
    (hB_nn : ∀ ω : Ω, ∀ i j : V, 0 ≤ B ω i j)
    (hB_sum : ∀ ω : Ω, ∀ i : V, ∑ j : V, B ω i j = 1)
    {θ p_min η R : ℝ} (hθ0 : 0 < θ) (hp_pos : 0 < p_min)
    (hη_eq : η = p_min * θ / (Fintype.card V : ℝ)) (hR_eq : R = 1 + 2 / η)
    (hp_le : ∀ j : V, p_min ≤ (P {ω : Ω | θ ≤ 1 - α ω j}).toReal)
    {H : SimpleGraph V}
    (hB_diag : ∀ ω : Ω, ∀ i : V, θ / (Fintype.card V : ℝ) ≤ B ω i i)
    (hB_H : ∀ ω : Ω, ∀ i j : V, i ≠ j → B ω i j ≠ 0 → H.Adj i j)
    (hB_edge : ∀ j i : V, H.Adj j i → ∀ ω : Ω, θ ≤ 1 - α ω j →
      θ / (Fintype.card V : ℝ) ≤ B ω j i)
    (σ : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk_lt : k < Fintype.card V) :
    0 ≤ ∫ ω : Ω,
      (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k)) ∂P ∧
    ((∃ i j : V, (σ.symm i).1 < k ∧ k ≤ (σ.symm j).1 ∧ H.Adj i j) →
      η / 2 ≤ ∫ ω : Ω,
        (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k)) ∂P) := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk_lt)
  have hη_pos : 0 < η := by rw [hη_eq]; exact div_pos (mul_pos hp_pos hθ0) hcard_pos
  have hη₀_pos : 0 < θ / (Fintype.card V : ℝ) := div_pos hθ0 hcard_pos
  have hR_ge : 1 ≤ R := by rw [hR_eq]; linarith [div_pos zero_lt_two hη_pos]
  have hR_pos : 0 < R := by linarith
  have hcut_int := integrable_upperInd_sub_mulVec (P := P) hB_meas hB_nn hB_sum hR_ge σ k
  let g : Ω → ℝ := fun ω ↦
    sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k)
  have hdrop :
      (∃ i j : V, (σ.symm i).1 < k ∧ k ≤ (σ.symm j).1 ∧ H.Adj i j) →
        η / 2 ≤ ∫ ω : Ω, g ω ∂P := by
    rintro ⟨i₀, j₀, hi₀, hj₀, hadj⟩
    let S_k : ℝ := ∑ r ∈ Finset.range k, R ^ r
    have hS_nn : 0 ≤ S_k := Finset.sum_nonneg fun r _ ↦ pow_nonneg hR_pos.le r
    let E : Set Ω := {ω : Ω | θ ≤ 1 - α ω j₀}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const
        (measurable_const.sub ((measurable_pi_apply j₀).comp hα_meas))
    have hnn : ∀ ω : Ω, 0 ≤ g ω + S_k := fun ω ↦ by
      have h := sortedWeightedSum_upperInd_sub_mulVec_ge_neg_sum (hB_nn ω) (hB_sum ω)
        hR_ge σ hk_lt
      linarith
    have honE : ∀ ω ∈ E, (θ / (Fintype.card V : ℝ)) * R ^ k ≤ g ω + S_k := fun ω hω ↦ by
      have h := sortedWeightedSum_upperInd_sub_mulVec_ge_of_edge (hB_nn ω) (hB_sum ω)
        hR_ge (hB_diag ω) σ hk_lt hi₀ hj₀ (hB_edge j₀ i₀ hadj.symm ω hω)
      have h1 : 0 ≤ (θ / (Fintype.card V : ℝ)) * S_k := mul_nonneg hη₀_pos.le hS_nn
      change (θ / (Fintype.card V : ℝ)) * R ^ k - (1 - θ / (Fintype.card V : ℝ)) * S_k ≤ g ω at h
      have hexpand : (1 - θ / (Fintype.card V : ℝ)) * S_k =
          S_k - (θ / (Fintype.card V : ℝ)) * S_k := by ring
      linarith
    have hadd_int : MeasureTheory.Integrable (fun ω ↦ g ω + S_k) P :=
      hcut_int.add (MeasureTheory.integrable_const S_k)
    have hset_le : ∫ ω in E, (g ω + S_k) ∂P ≤ ∫ ω, (g ω + S_k) ∂P :=
      MeasureTheory.setIntegral_le_integral hadd_int (Filter.Eventually.of_forall hnn)
    have hconst_le :
        ∫ _ω in E, ((θ / (Fintype.card V : ℝ)) * R ^ k) ∂P ≤ ∫ ω in E, (g ω + S_k) ∂P :=
      MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ne_top P E))
        hadd_int.integrableOn hE_meas fun ω hω ↦ honE ω hω
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hconst_le
    have hsum_int : ∫ ω, (g ω + S_k) ∂P = (∫ ω, g ω ∂P) + S_k := by
      rw [MeasureTheory.integral_add hcut_int (MeasureTheory.integrable_const S_k),
        MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        MeasureTheory.measure_univ, ENNReal.toReal_one, one_mul]
    have hPreal : p_min ≤ P.real E := by
      rw [MeasureTheory.measureReal_def]
      exact hp_le j₀
    have hmul_p : η * R ^ k ≤ P.real E * ((θ / (Fintype.card V : ℝ)) * R ^ k) := by
      have hEq : η * R ^ k = p_min * ((θ / (Fintype.card V : ℝ)) * R ^ k) := by
        rw [hη_eq]; ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hPreal (mul_nonneg hη₀_pos.le (pow_nonneg hR_pos.le k))
    have hgeom : S_k ≤ (η / 2) * R ^ k := by
      have hR_sub : R - 1 = 2 / η := by rw [hR_eq]; ring
      have hmul := geom_sum_mul R k
      have hle : S_k * (R - 1) ≤ R ^ k := by dsimp only [S_k]; rw [hmul]; linarith
      calc S_k = (S_k * (R - 1)) * (η / 2) := by
              rw [mul_assoc, hR_sub]; field_simp [hη_pos.ne']
        _ ≤ R ^ k * (η / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (η / 2) * R ^ k := mul_comm _ _
    have hRk_ge1 : (1 : ℝ) ≤ R ^ k := one_le_pow₀ hR_ge
    have hhalf_le : η / 2 ≤ (η / 2) * R ^ k := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRk_ge1 (half_pos hη_pos).le
    linarith
  refine ⟨?_, hdrop⟩
  by_cases hcross : ∃ i j : V, (σ.symm i).1 < k ∧ k ≤ (σ.symm j).1 ∧ H.Adj i j
  · exact le_trans (by positivity) (hdrop hcross)
  · have hzero : ∀ ω : Ω, g ω = 0 := fun ω ↦ by
      dsimp only [g]
      rw [mulVec_upperInd_eq_of_no_cross (hB_sum ω) (hB_H ω) σ k hcross, sub_self]
    simp [g, hzero]

private lemma integrable_coord_sortedWeightedSum_sub_mixedHKStep {Ω : Type*}
    [Nonempty V] [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {d : ℕ} {ε R : ℝ} (hR_ge : 1 ≤ R)
    (G_tilde : SimpleGraph V) {α : Ω → V → ℝ} (hα_meas : Measurable α)
    (hα_mem : ∀ ω : Ω, ∀ i : V, α ω i ∈ Set.Icc 0 1)
    (x : V → EuclideanSpace ℝ (Fin d)) (c : Fin d) :
    MeasureTheory.Integrable
      (fun ω ↦ sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
        sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c)) P := by
  have hm_step : Measurable fun ω ↦ fun i : V ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c := by
    refine Measurable.of_eval fun i ↦ ?_
    have hm_i := measurable_mixedHKStep_apply ε (fun u v ↦ MeasurableSet.const (G_tilde.Adj u v))
      (fun k ↦ (measurable_pi_apply k).comp hα_meas) (x := fun _ : Ω ↦ x)
      (fun _ ↦ measurable_const) i
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c).measurable.comp hm_i
  have hm_f : Measurable fun ω ↦
      sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
        sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c) :=
    measurable_const.sub ((continuous_sortedWeightedSum hR_ge).measurable.comp hm_step)
  let m_c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ (x i).ofLp c
  let M_c : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ (x i).ofLp c
  let sumR : ℝ := ∑ r : Fin (Fintype.card V), R ^ (r : ℕ)
  let K : ℝ := max |m_c| |M_c|
  let C : ℝ := 2 * sumR * K
  refine MeasureTheory.Integrable.of_bound hm_f.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hm_x : ∀ i : V, m_c ≤ (x i).ofLp c := fun i ↦
    Finset.inf'_le (fun u : V ↦ (x u).ofLp c) (Finset.mem_univ i)
  have hM_x : ∀ i : V, (x i).ofLp c ≤ M_c := fun i ↦
    Finset.le_sup' (fun u : V ↦ (x u).ofLp c) (Finset.mem_univ i)
  have hm_s : ∀ i : V, m_c ≤ (mixedHKStep ε G_tilde (α ω) x i).ofLp c :=
    le_mixedHKStep_ofLp (hα_mem ω) hm_x
  have hM_s : ∀ i : V, (mixedHKStep ε G_tilde (α ω) x i).ofLp c ≤ M_c :=
    mixedHKStep_ofLp_le (hα_mem ω) hM_x
  have hwx_lo : sumR * m_c ≤ sortedWeightedSum R (fun i ↦ (x i).ofLp c) :=
    mul_le_sortedWeightedSum_of_forall_le hR_ge hm_x
  have hwx_hi : sortedWeightedSum R (fun i ↦ (x i).ofLp c) ≤ sumR * M_c :=
    sortedWeightedSum_le_mul_of_forall_le hR_ge hM_x
  have hws_lo : sumR * m_c ≤
      sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c) :=
    mul_le_sortedWeightedSum_of_forall_le hR_ge hm_s
  have hws_hi :
      sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c) ≤ sumR * M_c :=
    sortedWeightedSum_le_mul_of_forall_le hR_ge hM_s
  have hsumR_nn : 0 ≤ sumR := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (zero_le_one.trans hR_ge) _
  have hm_le : -K ≤ m_c := neg_le.mp ((neg_le_abs m_c).trans (le_max_left _ _))
  have hM_le : M_c ≤ K := (le_abs_self M_c).trans (le_max_right _ _)
  have hlo_bound : -(sumR * K) ≤ sumR * m_c := by
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left hm_le hsumR_nn
  have hhi_bound : sumR * M_c ≤ sumR * K := mul_le_mul_of_nonneg_left hM_le hsumR_nn
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma integral_coord_sortedWeightedSum_sub_mulVec_ge {Ω : Type*}
    [Nonempty V] [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {α : Ω → V → ℝ} (hα_meas : Measurable α)
    {B : Ω → Matrix V V ℝ} (hB_meas : ∀ i j : V, Measurable fun ω ↦ B ω i j)
    (hB_nn : ∀ ω : Ω, ∀ i j : V, 0 ≤ B ω i j)
    (hB_sum : ∀ ω : Ω, ∀ i : V, ∑ j : V, B ω i j = 1)
    {θ p_min η R : ℝ} (hθ0 : 0 < θ) (hp_pos : 0 < p_min)
    (hη_eq : η = p_min * θ / (Fintype.card V : ℝ)) (hR_eq : R = 1 + 2 / η)
    (hp_le : ∀ j : V, p_min ≤ (P {ω : Ω | θ ≤ 1 - α ω j}).toReal)
    {H : SimpleGraph V}
    (hB_diag : ∀ ω : Ω, ∀ i : V, θ / (Fintype.card V : ℝ) ≤ B ω i i)
    (hB_H : ∀ ω : Ω, ∀ i j : V, i ≠ j → B ω i j ≠ 0 → H.Adj i j)
    (hB_edge : ∀ j i : V, H.Adj j i → ∀ ω : Ω, θ ≤ 1 - α ω j →
      θ / (Fintype.card V : ℝ) ≤ B ω j i)
    (y : V → ℝ)
    (hy_int : MeasureTheory.Integrable
      (fun ω ↦ sortedWeightedSum R y - sortedWeightedSum R (B ω *ᵥ y)) P) :
    0 ≤ ∫ ω : Ω, (sortedWeightedSum R y - sortedWeightedSum R (B ω *ᵥ y)) ∂P ∧
      ∀ ⦃u v : V⦄, H.Reachable u v →
        (η / 2) * |y u - y v| ≤
          ∫ ω : Ω, (sortedWeightedSum R y - sortedWeightedSum R (B ω *ᵥ y)) ∂P := by
  let n : ℕ := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  have hcard_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hη_pos : 0 < η := by rw [hη_eq]; exact div_pos (mul_pos hp_pos hθ0) hcard_pos
  have hR_ge : 1 ≤ R := by rw [hR_eq]; linarith [div_pos zero_lt_two hη_pos]
  let σ : Fin n ≃ V := (Tuple.sort (y ∘ e)).trans e
  have hσ_mono : Monotone (y ∘ σ) := Tuple.monotone_sort (y ∘ e)
  let gap : ℕ → ℝ := fun k ↦
    if hk : 1 ≤ k ∧ k < n then y (σ ⟨k, hk.2⟩) - y (σ ⟨k - 1, by omega⟩) else 0
  have hgap_nn : ∀ k : ℕ, 0 ≤ gap k := fun k ↦ by
    dsimp only [gap]
    split_ifs with hk
    · exact sub_nonneg.mpr (hσ_mono (show (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨k, hk.2⟩ by
        simp only [Fin.mk_le_mk]; omega))
    · exact le_rfl
  have hcut_int : ∀ k : ℕ, MeasureTheory.Integrable
      (fun ω ↦ sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k)) P :=
    fun k ↦ integrable_upperInd_sub_mulVec (P := P) hB_meas hB_nn hB_sum hR_ge σ k
  have hcut_nn : ∀ k ∈ Finset.Ico 1 n,
      0 ≤ ∫ ω : Ω,
        (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k)) ∂P ∧
      ((∃ i j : V, (σ.symm i).1 < k ∧ k ≤ (σ.symm j).1 ∧ H.Adj i j) →
        η / 2 ≤ ∫ ω : Ω,
          (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k)) ∂P) :=
    fun k hk ↦ integral_upperInd_sub_mulVec_ge (P := P) hα_meas hB_meas hB_nn hB_sum hθ0 hp_pos
      hη_eq hR_eq hp_le hB_diag hB_H hB_edge σ (Finset.mem_Ico.mp hk).2
  have hpoint : ∀ ω : Ω,
      ∑ k ∈ Finset.Ico 1 n,
        gap k * (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k)) ≤
        sortedWeightedSum R y - sortedWeightedSum R (B ω *ᵥ y) := fun ω ↦
    (layerCake_sub_mulVec_ge (hB_sum ω) hR_ge y).2
  have hlhs_int : MeasureTheory.Integrable
      (fun ω ↦ ∑ k ∈ Finset.Ico 1 n,
        gap k * (sortedWeightedSum R (upperInd σ k) - sortedWeightedSum R (B ω *ᵥ upperInd σ k)))
      P :=
    MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hcut_int k).const_mul (gap k)
  have hmono_int := MeasureTheory.integral_mono hlhs_int hy_int hpoint
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hcut_int k).const_mul (gap k)] at hmono_int
  simp_rw [MeasureTheory.integral_const_mul] at hmono_int
  refine ⟨(Finset.sum_nonneg fun k hk ↦ mul_nonneg (hgap_nn k) (hcut_nn k hk).1).trans hmono_int,
    ?_⟩
  intro u v huv
  have hdir : ∀ {a b : V}, H.Reachable a b → (σ.symm a).1 ≤ (σ.symm b).1 →
      (η / 2) * (y b - y a) ≤
        ∫ ω : Ω, (sortedWeightedSum R y - sortedWeightedSum R (B ω *ᵥ y)) ∂P := by
    intro a b hab hle
    obtain ⟨p⟩ := hab
    let ra : Fin n := σ.symm a
    let rb : Fin n := σ.symm b
    have hsub_ico : Finset.Ioc ra.1 rb.1 ⊆ Finset.Ico 1 n := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      rw [Finset.mem_Ico]
      exact ⟨by omega, lt_of_le_of_lt hk.2 rb.2⟩
    have hcross_each : ∀ k ∈ Finset.Ioc ra.1 rb.1,
        η / 2 ≤ ∫ ω : Ω,
          (sortedWeightedSum R (upperInd σ k) -
            sortedWeightedSum R (B ω *ᵥ upperInd σ k)) ∂P := by
      intro k hk
      have hk_ico := hsub_ico hk
      have hka : ¬ k ≤ (σ.symm a).1 := not_le.mpr (Finset.mem_Ioc.mp hk).1
      have hkb : k ≤ (σ.symm b).1 := (Finset.mem_Ioc.mp hk).2
      obtain ⟨u', w', huw, huk, hwk⟩ :=
        walk_crosses_cut p (fun z ↦ k ≤ (σ.symm z).1) hka hkb
      exact (hcut_nn k hk_ico).2 ⟨u', w', not_le.mp huk, hwk, huw⟩
    have hsum_gaps : ∑ k ∈ Finset.Ioc ra.1 rb.1, gap k = y b - y a := by
      let f : ℕ → ℝ := fun m ↦ if hm : m < n then y (σ ⟨m, hm⟩) else 0
      have heq_f : ∑ k ∈ Finset.Ioc ra.1 rb.1, gap k =
          ∑ m ∈ Finset.Ico ra.1 rb.1, (f (m + 1) - f m) := by
        refine Finset.sum_nbij' (fun k ↦ k - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Ico]; omega
        · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Ioc]; omega
        · intro k hk; rw [Finset.mem_Ioc] at hk; omega
        · intro m _; omega
        · intro k hk
          have hk_ico := hsub_ico hk
          have hk1 := (Finset.mem_Ico.mp hk_ico).1
          have hkn := (Finset.mem_Ico.mp hk_ico).2
          have hk1' : k - 1 + 1 = k := by omega
          have hklt' : k - 1 < n := by omega
          simp only [gap, hk1, hkn, and_self, ↓reduceDIte, f, hk1', hklt']
      rw [heq_f, sum_Ico_succ_sub f hle]
      have ha_eq : y a = y (σ ra) := by simp [ra]
      have hb_eq : y b = y (σ rb) := by simp [rb]
      simp [f, ha_eq, hb_eq]
    calc (η / 2) * (y b - y a)
        = ∑ k ∈ Finset.Ioc ra.1 rb.1, gap k * (η / 2) := by
            rw [← Finset.sum_mul, hsum_gaps, mul_comm]
      _ ≤ ∑ k ∈ Finset.Ioc ra.1 rb.1,
            gap k * ∫ ω : Ω,
              (sortedWeightedSum R (upperInd σ k) -
                sortedWeightedSum R (B ω *ᵥ upperInd σ k)) ∂P :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hcross_each k hk) (hgap_nn k)
      _ ≤ ∑ k ∈ Finset.Ico 1 n,
            gap k * ∫ ω : Ω,
              (sortedWeightedSum R (upperInd σ k) -
                sortedWeightedSum R (B ω *ᵥ upperInd σ k)) ∂P :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ico
              fun k hk _ ↦ mul_nonneg (hgap_nn k) (hcut_nn k hk).1
      _ ≤ ∫ ω : Ω, (sortedWeightedSum R y - sortedWeightedSum R (B ω *ᵥ y)) ∂P := hmono_int
  rcases le_total (σ.symm u).1 (σ.symm v).1 with hle | hle
  · have hy_le : y u ≤ y v := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        hσ_mono (show σ.symm u ≤ σ.symm v from hle)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy_le)]
    exact hdir huv hle
  · have hy_le : y v ≤ y u := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        hσ_mono (show σ.symm v ≤ σ.symm u from hle)
    rw [abs_of_nonneg (sub_nonneg.mpr hy_le)]
    exact hdir huv.symm hle

/-- **Expected one-step `coordWeightedEnergy` drop for random stubbornness**: if `P` is a
probability measure, `α : Ω → V → ℝ` is measurable with entries in `[0, 1]`, and each agent `j`
satisfies `p_min ≤ (P {ω | θ ≤ 1 - α ω j}).toReal` for some `θ ∈ (0, 1]` and `p_min > 0`, then
with `η = p_min * θ / |V|` and `R = 1 + 2 / η`, the expected energy change
`∫ ω, (coordWeightedEnergy R x - coordWeightedEnergy R (mixedHKStep ε G_tilde (α ω) x)) ∂P` is
nonnegative and strictly exceeds `η * δ / 2` whenever `profileGraph ε G_tilde x` is not
componentwise `δ`-trivial (`0 ≤ δ`). -/
theorem integral_coordWeightedEnergy_sub_mixedHKStep_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {d : ℕ}
    {ε θ p_min : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hp_pos : 0 < p_min) [Nonempty V]
    (G_tilde : SimpleGraph V) {α : Ω → V → ℝ} (hα_meas : Measurable α)
    (hα_mem : ∀ ω : Ω, ∀ i : V, α ω i ∈ Set.Icc 0 1)
    (hp_le : ∀ j : V, p_min ≤ (P {ω : Ω | θ ≤ 1 - α ω j}).toReal)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    let η : ℝ := p_min * θ / (Fintype.card V : ℝ)
    let R : ℝ := 1 + 2 / η
    0 ≤ ∫ ω : Ω,
          (coordWeightedEnergy R x -
            coordWeightedEnergy R (mixedHKStep ε G_tilde (α ω) x)) ∂P ∧
      ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ¬ AllComponentsDeltaTrivial δ (profileGraph ε G_tilde x) x →
        η * δ / 2 <
          ∫ ω : Ω,
            (coordWeightedEnergy R x -
              coordWeightedEnergy R (mixedHKStep ε G_tilde (α ω) x)) ∂P := by
  intro η R
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hη_pos : 0 < η := div_pos (mul_pos hp_pos hθ0) hcard_pos
  have hR_ge : 1 ≤ R := by dsimp only [R]; linarith [div_pos zero_lt_two hη_pos]
  let H : SimpleGraph V := profileGraph ε G_tilde x
  let B : Ω → Matrix V V ℝ := fun ω ↦ mixedHKMatrix ε G_tilde (α ω) x
  have hB_meas : ∀ i j : V, Measurable fun ω ↦ B ω i j := fun i j ↦
    measurable_mixedHKMatrix_apply ε (G_tilde := fun _ ↦ G_tilde)
      (fun u v ↦ MeasurableSet.const (G_tilde.Adj u v)) (α := α)
      (fun k ↦ (measurable_pi_apply k).comp hα_meas) (x := fun _ : Ω ↦ x)
      (fun _ ↦ measurable_const) i j
  have hB_nn : ∀ ω : Ω, ∀ i j : V, 0 ≤ B ω i j := fun ω i j ↦ mixedHKMatrix_nonneg (hα_mem ω i) j
  have hB_sum : ∀ ω : Ω, ∀ i : V, ∑ j : V, B ω i j = 1 := fun ω i ↦
    sum_mixedHKMatrix_eq_one ε G_tilde (α ω) x i
  have hB_diag : ∀ ω : Ω, ∀ i : V, θ / (Fintype.card V : ℝ) ≤ B ω i i := fun ω i ↦
    ((div_le_div_of_nonneg_right hθ1 hcard_pos.le).trans_eq (one_div _)).trans
      (diag_mixedHKMatrix_ge_inv_card (ε := ε) (G_tilde := G_tilde) (x := x) (hα_mem ω i))
  have hB_H : ∀ ω : Ω, ∀ i j : V, i ≠ j → B ω i j ≠ 0 → H.Adj i j := fun ω i j hij hne ↦ by
    have hmem : j ∈ closedProfileNeighbors ε G_tilde x i := by
      by_contra hnot
      exact hne (mixedHKMatrix_eq_zero_of_not_mem_closedProfileNeighbors hnot)
    exact (mem_closedProfileNeighbors.mp hmem).resolve_left hij.symm
  have hB_edge : ∀ j i : V, H.Adj j i → ∀ ω : Ω, θ ≤ 1 - α ω j →
      θ / (Fintype.card V : ℝ) ≤ B ω j i := fun j i hadj ω hθ_le ↦
    (div_le_div_of_nonneg_right hθ_le hcard_pos.le).trans
      (offDiag_mixedHKMatrix_ge hadj (hα_mem ω j))
  have hcoord_int : ∀ c : Fin d, MeasureTheory.Integrable
      (fun ω ↦ sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
        sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c)) P :=
    integrable_coord_sortedWeightedSum_sub_mixedHKStep hR_ge G_tilde hα_meas hα_mem x
  have hcoord_all : ∀ c : Fin d,
      0 ≤ ∫ ω : Ω,
            (sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
              sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c)) ∂P ∧
        ∀ ⦃u v : V⦄, H.Reachable u v →
          (η / 2) * |(x u).ofLp c - (x v).ofLp c| ≤
            ∫ ω : Ω,
              (sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
                sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c)) ∂P := by
    intro c
    have hstep_c : ∀ ω : Ω,
        (fun i : V ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c) =
          B ω *ᵥ fun i ↦ (x i).ofLp c :=
      fun ω ↦ funext fun i ↦ mixedHKStep_ofLp_apply ε G_tilde (α ω) x i c
    have heq_fn :
        (fun ω : Ω ↦ sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
          sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c)) =
          fun ω : Ω ↦ sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
            sortedWeightedSum R (B ω *ᵥ fun i ↦ (x i).ofLp c) :=
      funext fun ω ↦ by rw [hstep_c ω]
    have hres := integral_coord_sortedWeightedSum_sub_mulVec_ge (P := P) hα_meas hB_meas hB_nn
      hB_sum hθ0 hp_pos rfl rfl hp_le hB_diag hB_H hB_edge (fun i ↦ (x i).ofLp c)
      (heq_fn ▸ hcoord_int c)
    rw [← heq_fn] at hres
    exact hres
  have hsum_eq :
      (∫ ω : Ω, (coordWeightedEnergy R x -
          coordWeightedEnergy R (mixedHKStep ε G_tilde (α ω) x)) ∂P) =
        ∑ c : Fin d, ∫ ω : Ω,
          (sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
            sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c)) ∂P := by
    have hfun : (fun ω : Ω ↦ coordWeightedEnergy R x -
          coordWeightedEnergy R (mixedHKStep ε G_tilde (α ω) x)) =
        fun ω ↦ ∑ c : Fin d,
          (sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
            sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c)) :=
      funext fun ω ↦ by
        rw [coordWeightedEnergy_def, coordWeightedEnergy_def, ← Finset.sum_sub_distrib]
    rw [hfun, MeasureTheory.integral_finsetSum _ fun c _ ↦ hcoord_int c]
  rw [hsum_eq]
  refine ⟨Finset.sum_nonneg fun c _ ↦ (hcoord_all c).1, ?_⟩
  intro δ _ hnontriv
  rw [allComponentsDeltaTrivial_iff_reachable] at hnontriv
  push Not at hnontriv
  obtain ⟨u, v, huv, hgt⟩ := hnontriv
  calc η * δ / 2 = (η / 2) * δ := by ring
    _ < (η / 2) * ‖x u - x v‖ := mul_lt_mul_of_pos_left hgt (half_pos hη_pos)
    _ ≤ (η / 2) * ∑ c : Fin d, |(x u - x v).ofLp c| :=
        mul_le_mul_of_nonneg_left (euclideanSpace_norm_le_sum_abs (x u - x v)) (half_pos hη_pos).le
    _ = ∑ c : Fin d, (η / 2) * |(x u).ofLp c - (x v).ofLp c| := by
        rw [Finset.mul_sum]; simp_rw [PiLp.sub_apply]
    _ ≤ ∑ c : Fin d, ∫ ω : Ω,
          (sortedWeightedSum R (fun i ↦ (x i).ofLp c) -
            sortedWeightedSum R (fun i ↦ (mixedHKStep ε G_tilde (α ω) x i).ofLp c)) ∂P :=
        Finset.sum_le_sum fun c _ ↦ (hcoord_all c).2 huv

end TrajectoryConvergence

end Papers.arxiv_2112_13348
