module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashiyat Zaman, Kotaro Tanahashi, Shu
   Tanaka, "PyQUBO: Python Library for Mapping Combinatorial Optimization Problems to QUBO
   Form", arXiv:2103.01708, https://arxiv.org/abs/2103.01708. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2103_01708.QuboIsing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Number Partitioning, Constraints, Integer Encodings, and Knapsack QUBO Formulations

This module formalizes Sections 6.3, 7.1, 7.3, 7.4, and 9 (Eqs. 12–16 and Codeblocks 6, 7, 10)
of M. Zaman, K. Tanahashi, and S. Tanaka, *"PyQUBO: Python Library for Mapping Combinatorial
Optimization Problems to QUBO Form"* (`arXiv:2103.01708`).

## Main definitions

* `Papers.arxiv_2103_01708.nppHamiltonian`: Ising Hamiltonian `H = (∑ n_i s_i)^2` for the
  number partitioning problem (`main.tex:498`).
* `Papers.arxiv_2103_01708.oneHotConstraint`: one-hot constraint penalty `(a + b - 1)^2`
  (Codeblock 6, `main.tex:537-550`).
* `Papers.arxiv_2103_01708.oneHotEncValue`, `oneHotEncPenalty`, `unaryEncValue`,
  `orderEncValue`, `orderEncPenalty`, `logEncBits`, `logEncWeight`, `logEncValue`:
  the four PyQUBO integer encodings (`OneHotEncInteger`, `UnaryEncInteger`,
  `OrderEncInteger`, `LogEncInteger`, `main.tex:573-577, 893`).
* `Papers.arxiv_2103_01708.knapsackHA`, `knapsackHB`, `knapsackHamiltonian`,
  `knapsackHAZeroIndexed`, `knapsackHamiltonianZeroIndexed`, `knapsackLogHamiltonian`:
  one-hot (Eqs. `eq:knapsack_HA`–`eq:knapsack_HB`), 0-indexed repaired, and log-encoded
  knapsack QUBO Hamiltonians (`main.tex:590-599, 914-919`).

## Main results

* `nppHamiltonian_eq_zero_iff`, `nppHamiltonian_eq_ising`, `nppHamiltonian_ge_one_of_odd_sum`,
  `npp_paper_example`: exact zero-energy characterization, complete-graph Ising expansion,
  odd-sum impossibility, and verification of `S = {4, 2, 7, 1}`.
* `oneHotEnc_unique`, `unaryEnc_mem_range`, `unaryEnc_surjective`, `orderEnc_unique`,
  `logEnc_mem_range`, `logEnc_surjective`: exact range, surjectivity, and uniqueness
  theorems for all four PyQUBO integer encodings (using `Cslib.BitString.equivFin`).
* `knapsackHamiltonian_minimizer_iff`, `knapsackHA_no_zero_energy_when_all_too_heavy`,
  `knapsackHamiltonianZeroIndexed_minimizer_iff`, `knapsackLogHamiltonian_minimizer_iff`:
  exact penalty optimality theorems, Formalization Note 3 on the 1-indexed empty-knapsack
  edge case, and single-parameter log-encoded optimality.
* `mem_knapsack_iff_zero_indexed_qubo`: exact bridge to upstream
  `Cslib.Complexity.Knapsack` (`CslibFrontier.Computability.Complexity.Problems.Knapsack`).
* `knapsack_paper_example_optimal`: verification that `[1, 0, 0, 1]` achieves optimal
  value `16` for `weights = [1, 3, 7, 9]`, `values = [10, 2, 3, 6]`, `W = 10`.
-/

public section

namespace Papers.arxiv_2103_01708

open Cslib
open Cslib.BitString

/-! ### Section 6.3: The Number Partitioning Problem -/

/-- Ising Hamiltonian `H(s) = (∑ i, n_i s_i)^2` for the Number Partitioning Problem
(`main.tex:498`). -/
def nppHamiltonian {N : ℕ} (n : Fin N → ℤ) (s : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, (n i : ℝ) * spinVal (s i)) ^ 2

/-- The Number Partitioning Hamiltonian is always nonnegative. -/
theorem nppHamiltonian_nonneg {N : ℕ} (n : Fin N → ℤ) (s : Fin N → Bool) :
    0 ≤ nppHamiltonian n s :=
  sq_nonneg _

/-- Exact zero-energy characterization of the Number Partitioning Hamiltonian
(`main.tex:496-500`): `H(s) = 0` iff the positive-spin and negative-spin subsets have
equal integer sums. -/
theorem nppHamiltonian_eq_zero_iff {N : ℕ} (n : Fin N → ℤ) (s : Fin N → Bool) :
    nppHamiltonian n s = 0 ↔
      ∑ i ∈ Finset.univ.filter (fun i ↦ s i = true), n i =
        ∑ i ∈ Finset.univ.filter (fun i ↦ s i = false), n i := by
  have hsplit : ∑ i : Fin N, (n i : ℝ) * spinVal (s i) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ s i = true), (n i : ℝ)) -
      (∑ i ∈ Finset.univ.filter (fun i ↦ s i = false), (n i : ℝ)) := by
    have hunion : (Finset.univ : Finset (Fin N)) =
        Finset.univ.filter (fun i ↦ s i = true) ∪
        Finset.univ.filter (fun i ↦ s i = false) := by
      ext i
      cases h : s i <;> simp [h]
    have hdisj : Disjoint (Finset.univ.filter (fun i ↦ s i = true))
        (Finset.univ.filter (fun i ↦ s i = false)) := by
      refine Finset.disjoint_left.2 fun i h1 h2 ↦ ?_
      have ht : s i = true := (Finset.mem_filter.1 h1).2
      have hf : s i = false := (Finset.mem_filter.1 h2).2
      rw [ht] at hf
      cases hf
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have ht : s i = true := (Finset.mem_filter.1 hi).2
      simp [ht]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hf : s i = false := (Finset.mem_filter.1 hi).2
      simp [hf]
  unfold nppHamiltonian
  rw [sq_eq_zero_iff, hsplit, sub_eq_zero]
  norm_cast

/-- Expanding the Number Partitioning Hamiltonian into an Ising model on the complete graph
`⊤ : SimpleGraph (Fin N)` with zero linear fields, couplings `J_{ij} = 2 n_i n_j`, and
constant offset `∑ i, n_i^2`. -/
theorem nppHamiltonian_eq_ising {N : ℕ} (n : Fin N → ℤ) (s : Fin N → Bool) :
    nppHamiltonian n s =
      isingHamiltonian (⊤ : SimpleGraph (Fin N)) (fun _ ↦ 0)
        (fun i j ↦ 2 * (n i : ℝ) * (n j : ℝ)) (fun i j ↦ by ring) s +
      ∑ i : Fin N, (n i : ℝ) ^ 2 := by
  rw [isingHamiltonian_eq_sum_edges]
  have hzero : ∑ i : Fin N, (0 : ℝ) * spinVal (s i) = 0 := by simp
  rw [hzero, zero_add]
  have hsq : nppHamiltonian n s =
      ∑ i : Fin N, ∑ j : Fin N,
        ((n i : ℝ) * spinVal (s i)) * ((n j : ℝ) * spinVal (s j)) := by
    unfold nppHamiltonian
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hdiag_split : ∑ i : Fin N, ∑ j : Fin N,
        ((n i : ℝ) * spinVal (s i)) * ((n j : ℝ) * spinVal (s j)) =
      (∑ i : Fin N, (n i : ℝ) ^ 2) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        (n i : ℝ) * (n j : ℝ) * spinVal (s i) * spinVal (s j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have huniv : (Finset.univ : Finset (Fin N)) =
        insert i (Finset.univ.filter (fun j : Fin N ↦ j ≠ i)) := by
      ext j
      by_cases h : j = i <;> simp [h]
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert (by simp)]
    congr 1
    · calc ((n i : ℝ) * spinVal (s i)) * ((n i : ℝ) * spinVal (s i))
          = (n i : ℝ) ^ 2 * spinVal (s i) ^ 2 := by ring
        _ = (n i : ℝ) ^ 2 := by rw [spinVal_sq, mul_one]
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hedge : ∑ e ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset,
        Sym2.lift ⟨fun i j ↦ 2 * (n i : ℝ) * (n j : ℝ) * spinVal (s i) * spinVal (s j),
          fun i j ↦ by dsimp only; ring⟩ e =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        (n i : ℝ) * (n j : ℝ) * spinVal (s i) * spinVal (s j) := by
    let f : Fin N → Fin N → ℝ :=
      fun i j ↦ (n i : ℝ) * (n j : ℝ) * spinVal (s i) * spinVal (s j)
    have hbij :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), f i j =
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j := by
      have hsplit : ∀ i : Fin N,
          Finset.univ.filter (fun j : Fin N ↦ j ≠ i) =
            Finset.univ.filter (fun j : Fin N ↦ i < j) ∪
            Finset.univ.filter (fun j : Fin N ↦ j < i) := fun i ↦ by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ne_iff_gt_or_lt
      have hdisj : ∀ i : Fin N,
          Disjoint (Finset.univ.filter (fun j : Fin N ↦ i < j))
            (Finset.univ.filter (fun j : Fin N ↦ j < i)) := fun i ↦ by
        refine Finset.disjoint_left.2 fun j h1 h2 ↦ ?_
        exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      have h1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), f i j =
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) +
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i, Finset.sum_union (hdisj i)]
      have hswap : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i < j
        · simp only [h, ↓reduceIte, f]; ring
        · simp [h]
      linarith
    have hlt_eq :
        ∑ e ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset,
          Sym2.lift ⟨fun i j ↦ 2 * (n i : ℝ) * (n j : ℝ) * spinVal (s i) * spinVal (s j),
            fun i j ↦ by dsimp only; ring⟩ e =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), 2 * f i j := by
      let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.1 < p.2)
      have hsigma : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), 2 * f i j =
          ∑ p ∈ S, 2 * f p.1 p.2 := by
        rw [Finset.sum_filter]
        have hprod : ∑ p : Fin N × Fin N, (if p.1 < p.2 then 2 * f p.1 p.2 else 0) =
            ∑ i : Fin N, ∑ j : Fin N, (if i < j then 2 * f i j else 0) :=
          Fintype.sum_prod_type _
        rw [hprod]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
      rw [hsigma]
      symm
      refine Finset.sum_nbij (fun p : Fin N × Fin N ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        exact SimpleGraph.mem_edgeFinset.2 (ne_of_lt (Finset.mem_filter.1 hp).2)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h₁ : p₁.1 < p₁.2 := (Finset.mem_filter.1 hp₁).2
        have h₂ : p₂.1 < p₂.2 := (Finset.mem_filter.1 hp₂).2
        rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext ha hb
        · exact absurd (lt_trans h₁ (hb ▸ ha ▸ h₂)) (lt_irrefl _)
      · intro e he
        rcases e with ⟨u, v⟩
        have hne : u ≠ v := SimpleGraph.mem_edgeFinset.1 he
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, Sym2.eq_swap⟩
      · intro p _
        simp only [Sym2.lift_mk, f]
        ring
    rw [hlt_eq, hbij]
    simp_rw [← Finset.mul_sum]
  rw [hsq, hdiag_split, hedge]
  ring

/-- Odd-sum obstruction for Number Partitioning (`main.tex:524`): if `∑ i, n_i` is odd, then
no spin configuration has zero energy, and in fact `nppHamiltonian n s ≥ 1` for all `s`. -/
theorem nppHamiltonian_ge_one_of_odd_sum {N : ℕ} (n : Fin N → ℤ)
    (hodd : Odd (∑ i : Fin N, n i)) (s : Fin N → Bool) :
    1 ≤ nppHamiltonian n s := by
  let S : ℤ := ∑ i : Fin N, n i * (if s i then 1 else -1)
  have hcast : (S : ℝ) = ∑ i : Fin N, (n i : ℝ) * spinVal (s i) := by
    simp only [S, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases s i <;> simp
  have hmod : S % 2 = (∑ i : Fin N, n i) % 2 := by
    have hdiff : (∑ i : Fin N, n i) - S =
        2 * ∑ i : Fin N, (if s i then 0 else n i) := by
      simp only [S, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases s i
      · simp; ring
      · simp
    omega
  have hS_ne : S ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have h1 : (1 : ℤ) ≤ |S| := Int.one_le_abs hS_ne
  have h1r : (1 : ℝ) ≤ |(S : ℝ)| := by exact_mod_cast h1
  have hsq : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by
    have : (1 : ℝ) ^ 2 ≤ |(S : ℝ)| ^ 2 := by nlinarith
    simpa [sq_abs] using this
  unfold nppHamiltonian
  rw [← hcast]
  exact hsq

/-- Verification of the paper's Number Partitioning instance `S = {4, 2, 7, 1}` with spin
solution `s = (-1, -1, 1, -1)` (Codeblock 5 / Section 6.3, `main.tex:502-516`). -/
theorem npp_paper_example :
    let n : Fin 4 → ℤ := fun i ↦ match i with | 0 => 4 | 1 => 2 | 2 => 7 | 3 => 1
    let s : Fin 4 → Bool := fun i ↦ decide (i = 2)
    nppHamiltonian n s = 0 := by
  intro n s
  unfold nppHamiltonian
  simp only [Fin.sum_univ_four, n, s]
  norm_num

/-! ### Section 7.1: Constraint Validation Example -/

/-- One-hot penalty constraint `C(a, b) = (a + b - 1)^2` from Codeblock 6
(`main.tex:537-550`). -/
def oneHotConstraint (a b : Bool) : ℝ :=
  (bitVal ℝ a + bitVal ℝ b - 1) ^ 2

/-- The one-hot constraint vanishes iff exactly one of `a` and `b` is `1`. -/
theorem oneHotConstraint_eq_zero_iff (a b : Bool) :
    oneHotConstraint a b = 0 ↔ a ≠ b := by
  cases a <;> cases b <;> norm_num [oneHotConstraint, bitVal_false, bitVal_true]

/-- Concrete check of Codeblock 6 (`main.tex:544-550`): `(1, 1)` violates `one_hot` with
energy `1.0`, while `(1, 0)` satisfies `one_hot` with energy `0.0`. -/
theorem codeblock6_constraint_example :
    oneHotConstraint true true = 1 ∧ oneHotConstraint true false = 0 := by
  norm_num [oneHotConstraint, bitVal_false, bitVal_true]

/-! ### Section 7.3: The Four PyQUBO Integer Encodings -/

/-- `OneHotEncInteger` decoded integer value `lo + ∑ k, k * y_k` over `[lo, lo + M]`
(`main.tex:576, 593`). -/
def oneHotEncValue (lo : ℤ) {M : ℕ} (y : Fin (M + 1) → Bool) : ℤ :=
  lo + ∑ k : Fin (M + 1), (k : ℤ) * bitVal ℤ (y k)

/-- `OneHotEncInteger` quadratic one-hot penalty `(1 - ∑ k, y_k)^2` (`main.tex:592`). -/
def oneHotEncPenalty {M : ℕ} (y : Fin (M + 1) → Bool) : ℝ :=
  (1 - ∑ k : Fin (M + 1), bitVal ℝ (y k)) ^ 2

/-- Exact feasibility characterization of `OneHotEncInteger`: `oneHotEncPenalty y = 0` iff
there is a unique index `k` with `y k = true`. -/
theorem oneHotEncPenalty_eq_zero_iff {M : ℕ} (y : Fin (M + 1) → Bool) :
    oneHotEncPenalty y = 0 ↔ ∃! k : Fin (M + 1), y k = true := by
  have hsum_card : ∑ k : Fin (M + 1), bitVal ℝ (y k) =
      ((Finset.univ.filter (fun k : Fin (M + 1) ↦ y k = true)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases y k <;> simp [bitVal_false, bitVal_true]
  unfold oneHotEncPenalty
  rw [sq_eq_zero_iff, sub_eq_zero, hsum_card, eq_comm]
  norm_cast
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, fun j hj ↦ ?_⟩
    · have : k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ y k = true) := by rw [hk]; simp
      exact (Finset.mem_filter.1 this).2
    · have : j ∈ ({k} : Finset (Fin (M + 1))) := by
        rw [← hk]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
      exact Finset.mem_singleton.1 this
  · rintro ⟨k, hk, huniq⟩
    refine ⟨k, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hk⟩

/-- Every feasible `OneHotEncInteger` assignment encodes a value in `[lo, lo + M]`, and every
integer `v ∈ [lo, lo + M]` has a unique feasible one-hot encoding (`main.tex:576`). -/
theorem oneHotEnc_unique (lo : ℤ) (M : ℕ) {v : ℤ} (hlo : lo ≤ v) (hhi : v ≤ lo + M) :
    ∃! y : Fin (M + 1) → Bool, oneHotEncPenalty y = 0 ∧ oneHotEncValue lo y = v := by
  let idx : ℕ := (v - lo).toNat
  have hidx_lt : idx < M + 1 := by omega
  let k₀ : Fin (M + 1) := ⟨idx, hidx_lt⟩
  let y₀ : Fin (M + 1) → Bool := fun k ↦ decide (k = k₀)
  have hval_of : ∀ (y : Fin (M + 1) → Bool) (k : Fin (M + 1)),
      (∀ j, y j = true ↔ j = k) → oneHotEncValue lo y = lo + k := by
    intro y k hk
    unfold oneHotEncValue
    congr 1
    rw [Finset.sum_eq_single k]
    · have hyt : y k = true := (hk k).2 rfl
      simp [hyt, bitVal_true]
    · intro j _ hjk
      have hyf : y j = false := Bool.eq_false_iff.2 fun h ↦ hjk ((hk j).1 h)
      simp [hyf, bitVal_false]
    · intro h; exact absurd (Finset.mem_univ k) h
  refine ⟨y₀, ⟨?_, ?_⟩, ?_⟩
  · rw [oneHotEncPenalty_eq_zero_iff]
    exact ⟨k₀, by simp [y₀], fun j hj ↦ by simpa [y₀] using hj⟩
  · rw [hval_of y₀ k₀ (fun j ↦ by simp [y₀])]
    simp only [k₀, idx]
    omega
  · rintro y ⟨hpen, hval⟩
    obtain ⟨k, hk, huniq⟩ := (oneHotEncPenalty_eq_zero_iff y).1 hpen
    have hiff : ∀ j, y j = true ↔ j = k := fun j ↦ ⟨huniq j, fun hj ↦ hj ▸ hk⟩
    rw [hval_of y k hiff] at hval
    have hk_eq : k = k₀ := by
      apply Fin.ext
      simp only [k₀, idx]
      omega
    subst hk_eq
    ext j
    cases h : y j
    · symm
      simp only [y₀, decide_eq_false_iff_not]
      intro heq
      have := (hiff j).2 heq
      rw [h] at this
      cases this
    · simp [y₀, (hiff j).1 h]

/-- `UnaryEncInteger` decoded integer value `lo + ∑ k, y_k` over `[lo, lo + M]`
(`main.tex:576`). -/
def unaryEncValue (lo : ℤ) {M : ℕ} (y : Fin M → Bool) : ℤ :=
  lo + ∑ k : Fin M, bitVal ℤ (y k)

/-- `UnaryEncInteger` requires no penalty constraint: every assignment lands in `[lo, lo + M]`. -/
theorem unaryEnc_mem_range (lo : ℤ) {M : ℕ} (y : Fin M → Bool) :
    lo ≤ unaryEncValue lo y ∧ unaryEncValue lo y ≤ lo + M := by
  unfold unaryEncValue
  have hge : 0 ≤ ∑ k : Fin M, bitVal ℤ (y k) :=
    Finset.sum_nonneg fun k _ ↦ by cases y k <;> simp [bitVal_false, bitVal_true]
  have hle : ∑ k : Fin M, bitVal ℤ (y k) ≤ M := by
    calc ∑ k : Fin M, bitVal ℤ (y k)
        ≤ ∑ _k : Fin M, (1 : ℤ) :=
          Finset.sum_le_sum fun k _ ↦ by cases y k <;> simp [bitVal_false, bitVal_true]
      _ = M := by simp
  constructor <;> linarith

/-- `UnaryEncInteger` represents every integer in `[lo, lo + M]`. -/
theorem unaryEnc_surjective (lo : ℤ) (M : ℕ) {v : ℤ} (hlo : lo ≤ v) (hhi : v ≤ lo + M) :
    ∃ y : Fin M → Bool, unaryEncValue lo y = v := by
  let d : ℕ := (v - lo).toNat
  have hd : d ≤ M := by omega
  refine ⟨fun k ↦ decide (k.1 < d), ?_⟩
  unfold unaryEncValue
  have hsum : ∑ k : Fin M, bitVal ℤ (decide (k.1 < d)) = d := by
    have hcard : (Finset.univ.filter (fun k : Fin M ↦ k.1 < d)).card = d := by
      have hbij : Finset.univ.filter (fun k : Fin M ↦ k.1 < d) =
          (Finset.range d).attach.image
            (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.1 x.2) hd⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k.1, hk, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ha
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    calc ∑ k : Fin M, bitVal ℤ (decide (k.1 < d))
        = ∑ k : Fin M, if k.1 < d then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k.1 < d <;> simp [hk, bitVal_true, bitVal_false]
      _ = ((Finset.univ.filter (fun k : Fin M ↦ k.1 < d)).card : ℤ) := by
          rw [Finset.card_filter]; push_cast; rfl
      _ = d := by rw [hcard]
  rw [hsum]
  omega

/-- `OrderEncInteger` (thermometer/domain-wall) decoded value `lo + ∑ k, y_k`
(`main.tex:576`). -/
def orderEncValue (lo : ℤ) {M : ℕ} (y : Fin M → Bool) : ℤ :=
  unaryEncValue lo y

/-- `OrderEncInteger` monotonicity penalty `∑ k, y_{k+1} * (1 - y_k)`, which vanishes iff
`y_0 ≥ y_1 ≥ ... ≥ y_{M-1}` (`main.tex:576`). -/
def orderEncPenalty {M : ℕ} (y : Fin M → Bool) : ℝ :=
  ∑ k : Fin M,
    if h : k.1 + 1 < M then bitVal ℝ (y ⟨k.1 + 1, h⟩) * (1 - bitVal ℝ (y k)) else 0

/-- The `OrderEncInteger` penalty is always nonnegative. -/
theorem orderEncPenalty_nonneg {M : ℕ} (y : Fin M → Bool) : 0 ≤ orderEncPenalty y := by
  unfold orderEncPenalty
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · cases y ⟨k.1 + 1, _⟩ <;> cases y k <;> norm_num [bitVal_false, bitVal_true]
  · exact le_rfl

/-- Exact feasibility characterization of `OrderEncInteger`: `orderEncPenalty y = 0` iff `y`
is antitone (all `true` bits precede all `false` bits). -/
theorem orderEncPenalty_eq_zero_iff {M : ℕ} (y : Fin M → Bool) :
    orderEncPenalty y = 0 ↔ ∀ i j : Fin M, i ≤ j → y j = true → y i = true := by
  unfold orderEncPenalty
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by
    split_ifs
    · cases y ⟨k.1 + 1, _⟩ <;> cases y k <;> norm_num [bitVal_false, bitVal_true]
    · exact le_rfl)]
  constructor
  · intro h i j hij hyj
    have hstep : ∀ (d : ℕ) (k : Fin M) (hk : k.1 + d < M),
        y ⟨k.1 + d, hk⟩ = true → y k = true := by
      intro d
      induction d with
      | zero => intro k _ hk; exact hk
      | succ d ih =>
        intro k hk hy
        have hk' : k.1 + d < M := by omega
        have h1 := h ⟨k.1 + d, hk'⟩ (Finset.mem_univ _)
        have hlt : (⟨k.1 + d, hk'⟩ : Fin M).1 + 1 < M := by dsimp; omega
        simp only [hlt, ↓reduceDIte] at h1
        have hy_next : y ⟨k.1 + d + 1, hlt⟩ = true := by
          have heq : (⟨k.1 + d + 1, hlt⟩ : Fin M) = ⟨k.1 + (d + 1), hk⟩ := by
            apply Fin.ext; dsimp; omega
          exact heq.symm ▸ hy
        have hy_prev : y ⟨k.1 + d, hk'⟩ = true := by
          cases hc : y ⟨k.1 + d, hk'⟩
          · simp [hy_next, hc, bitVal_true, bitVal_false] at h1
          · rfl
        exact ih k hk' hy_prev
    have hdj : i.1 + (j.1 - i.1) < M := by omega
    have hj_eq : (⟨i.1 + (j.1 - i.1), hdj⟩ : Fin M) = j := by
      apply Fin.ext; dsimp; omega
    exact hstep (j.1 - i.1) i hdj (hj_eq.symm ▸ hyj)
  · intro h k _
    split_ifs with hk
    · have hle : k ≤ ⟨k.1 + 1, hk⟩ := Nat.le_succ k.1
      cases h1 : y ⟨k.1 + 1, hk⟩
      · simp [bitVal_false]
      · have h0 : y k = true := h k ⟨k.1 + 1, hk⟩ hle h1
        simp [h0, bitVal_true]
    · rfl

/-- Every integer `v ∈ [lo, lo + M]` has a unique feasible `OrderEncInteger` encoding. -/
theorem orderEnc_unique (lo : ℤ) (M : ℕ) {v : ℤ} (hlo : lo ≤ v) (hhi : v ≤ lo + M) :
    ∃! y : Fin M → Bool, orderEncPenalty y = 0 ∧ orderEncValue lo y = v := by
  let d : ℕ := (v - lo).toNat
  have hd : d ≤ M := by omega
  let y₀ : Fin M → Bool := fun k ↦ decide (k.1 < d)
  have hy₀_val : orderEncValue lo y₀ = v := by
    unfold orderEncValue unaryEncValue
    have hcard : (Finset.univ.filter (fun k : Fin M ↦ k.1 < d)).card = d := by
      have hbij : Finset.univ.filter (fun k : Fin M ↦ k.1 < d) =
          (Finset.range d).attach.image
            (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.1 x.2) hd⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hk ↦ ⟨k.1, hk, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hsum : ∑ k : Fin M, bitVal ℤ (y₀ k) = d := by
      calc ∑ k : Fin M, bitVal ℤ (y₀ k)
          = ∑ k : Fin M, if k.1 < d then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : k.1 < d <;> simp [y₀, hk, bitVal_true, bitVal_false]
        _ = ((Finset.univ.filter (fun k : Fin M ↦ k.1 < d)).card : ℤ) := by
            rw [Finset.card_filter]; push_cast; rfl
        _ = d := by rw [hcard]
    rw [hsum]
    omega
  refine ⟨y₀, ⟨?_, hy₀_val⟩, ?_⟩
  · rw [orderEncPenalty_eq_zero_iff]
    intro i j hij hj
    simp only [y₀, decide_eq_true_eq] at hj ⊢
    exact lt_of_le_of_lt hij hj
  · rintro y ⟨hpen, hval⟩
    have hant := (orderEncPenalty_eq_zero_iff y).1 hpen
    have hcard_eq : (Finset.univ.filter (fun k : Fin M ↦ y k = true)).card = d := by
      have hsum : ∑ k : Fin M, bitVal ℤ (y k) =
          ((Finset.univ.filter (fun k : Fin M ↦ y k = true)).card : ℤ) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        cases y k <;> simp [bitVal_false, bitVal_true]
      unfold orderEncValue unaryEncValue at hval
      rw [hsum] at hval
      omega
    ext k
    simp only [y₀]
    by_cases hk : k.1 < d
    · simp only [hk, decide_true]
      by_contra hyk
      have hyf : y k = false := Bool.eq_false_iff.2 hyk
      have hsub : Finset.univ.filter (fun j : Fin M ↦ y j = true) ⊆
          Finset.univ.filter (fun j : Fin M ↦ j.1 < k.1) := by
        intro j hj
        have hj_true : y j = true := (Finset.mem_filter.1 hj).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hle : k ≤ j := Nat.le_of_not_lt hge
        have := hant k j hle hj_true
        rw [hyf] at this
        cases this
      have hlt_card : (Finset.univ.filter (fun j : Fin M ↦ j.1 < k.1)).card = k.1 := by
        have hk_le : k.1 ≤ M := le_of_lt k.2
        have hbij : Finset.univ.filter (fun j : Fin M ↦ j.1 < k.1) =
            (Finset.range k.1).attach.image
              (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.1 x.2) hk_le⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hle_card := Finset.card_le_card hsub
      omega
    · simp only [hk, decide_false]
      by_contra hyk
      have hyt : y k = true := Bool.eq_true_of_not_eq_false hyk
      have hsub : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ k.1) ⊆
          Finset.univ.filter (fun j : Fin M ↦ y j = true) := by
        intro j hj
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        exact hant j k (Finset.mem_filter.1 hj).2 hyt
      have hle_card : (Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ k.1)).card = k.1 + 1 := by
        have hk1_le : k.1 + 1 ≤ M := k.2
        have hbij : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ k.1) =
            (Finset.range (k.1 + 1)).attach.image
              (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.1 x.2) hk1_le⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Nat.lt_succ_iff]
          exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hle_card2 := Finset.card_le_card hsub
      omega

/-- Number of binary variables used by `LogEncInteger` for span `M = hi - lo`
(`main.tex:576, 893`): `K` if `M + 1 = 2^K`, else `K + 1` where `K = ⌊log₂(M + 1)⌋`. -/
def logEncBits (M : ℕ) : ℕ :=
  let K := Nat.log 2 (M + 1)
  if M + 1 = 2 ^ K then K else K + 1

/-- Bit weights of `LogEncInteger` for span `M`: powers of two `2^0, ..., 2^{K-1}` plus
the remainder weight `M + 1 - 2^K` when `M + 1` is not a power of two (`main.tex:576, 893`). -/
def logEncWeight (M : ℕ) (i : Fin (logEncBits M)) : ℕ :=
  let K := Nat.log 2 (M + 1)
  if i.1 < K then 2 ^ i.1 else M + 1 - 2 ^ K

/-- `LogEncInteger` decoded integer value over `[lo, lo + M]`. -/
def logEncValue (lo : ℤ) (M : ℕ) (y : BitString (logEncBits M)) : ℤ :=
  lo + ∑ i : Fin (logEncBits M), (logEncWeight M i : ℤ) * bitVal ℤ (y i)

private lemma sum_two_pow_fin (K : ℕ) :
    ∑ i : Fin K, 2 ^ i.1 = 2 ^ K - 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    rw [ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

/-- The sum of all `LogEncInteger` bit weights equals the span `M` exactly. -/
theorem sum_logEncWeight (M : ℕ) : ∑ i : Fin (logEncBits M), logEncWeight M i = M := by
  set K := Nat.log 2 (M + 1) with hK
  have hle : 2 ^ K ≤ M + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero M)
  have hpos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
  by_cases hpow : M + 1 = 2 ^ K
  · have hbits : logEncBits M = K := by
      unfold logEncBits
      rw [← hK]
      simp only [hpow, ↓reduceIte]
    have hsum : ∑ i : Fin (logEncBits M), logEncWeight M i = ∑ i : Fin K, 2 ^ i.1 := by
      refine Finset.sum_equiv (finCongr hbits) (fun _ ↦ by simp) fun i _ ↦ ?_
      have hi : i.1 < K := hbits ▸ i.2
      unfold logEncWeight
      rw [← hK]
      simp only [hi, ↓reduceIte, finCongr_apply, Fin.val_cast]
    rw [hsum, sum_two_pow_fin]
    omega
  · have hbits : logEncBits M = K + 1 := by
      unfold logEncBits
      rw [← hK]
      simp only [hpow, ↓reduceIte]
    have hsum : ∑ i : Fin (logEncBits M), logEncWeight M i =
        ∑ i : Fin (K + 1), if i.1 < K then 2 ^ i.1 else M + 1 - 2 ^ K := by
      refine Finset.sum_equiv (finCongr hbits) (fun _ ↦ by simp) fun i _ ↦ ?_
      unfold logEncWeight
      rw [← hK]
      rfl
    rw [hsum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceIte]
    have hinit : ∑ i : Fin K, (if i.1 < K then 2 ^ i.1 else M + 1 - 2 ^ K) =
        ∑ i : Fin K, 2 ^ i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hinit, sum_two_pow_fin]
    omega

/-- `LogEncInteger` requires zero penalty constraints (`main.tex:893`): every unconstrained
bitstring `y : BitString (logEncBits M)` decodes to an integer in `[lo, lo + M]`. -/
theorem logEnc_mem_range (lo : ℤ) (M : ℕ) (y : BitString (logEncBits M)) :
    lo ≤ logEncValue lo M y ∧ logEncValue lo M y ≤ lo + M := by
  unfold logEncValue
  have hge : 0 ≤ ∑ i : Fin (logEncBits M), (logEncWeight M i : ℤ) * bitVal ℤ (y i) :=
    Finset.sum_nonneg fun i _ ↦ by
      cases y i <;> simp [bitVal_false, bitVal_true]
  have hle : ∑ i : Fin (logEncBits M), (logEncWeight M i : ℤ) * bitVal ℤ (y i) ≤ M := by
    calc ∑ i : Fin (logEncBits M), (logEncWeight M i : ℤ) * bitVal ℤ (y i)
        ≤ ∑ i : Fin (logEncBits M), (logEncWeight M i : ℤ) :=
          Finset.sum_le_sum fun i _ ↦ by
            cases y i <;> simp [bitVal_false, bitVal_true]
      _ = M := by exact_mod_cast sum_logEncWeight M
  constructor <;> linarith

/-- `LogEncInteger` represents every integer in `[lo, lo + M]` with zero constraints,
using the upstream binary bijection `Cslib.BitString.equivFin`. -/
theorem logEnc_surjective (lo : ℤ) (M : ℕ) {v : ℤ} (hlo : lo ≤ v) (hhi : v ≤ lo + M) :
    ∃ y : BitString (logEncBits M), logEncValue lo M y = v := by
  set K := Nat.log 2 (M + 1) with hK
  let d : ℕ := (v - lo).toNat
  have hd_le : d ≤ M := by omega
  have hpow_le : 2 ^ K ≤ M + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero M)
  have hlt_pow : M + 1 < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) (M + 1)
  have hbit_nat : ∀ (b : Bool), bitVal ℤ b = (b.toNat : ℤ) := fun b ↦ by
    cases b <;> simp [bitVal_false, bitVal_true]
  by_cases hpow : M + 1 = 2 ^ K
  · have hbits : logEncBits M = K := by
      unfold logEncBits; rw [← hK]; simp only [hpow, ↓reduceIte]
    have hd_lt : d < 2 ^ K := by omega
    let x : BitString K := (BitString.equivFin K).symm ⟨d, hd_lt⟩
    let y : BitString (logEncBits M) := fun i ↦ x (finCongr hbits i)
    refine ⟨y, ?_⟩
    unfold logEncValue
    have hsum_nat : ∑ i : Fin (logEncBits M), logEncWeight M i * (y i).toNat = d := by
      have h1 : ∑ i : Fin (logEncBits M), logEncWeight M i * (y i).toNat =
          ∑ i : Fin K, (x i).toNat * 2 ^ i.1 := by
        refine Finset.sum_equiv (finCongr hbits) (fun _ ↦ by simp) fun i _ ↦ ?_
        have hi : i.1 < K := hbits ▸ i.2
        have hw : logEncWeight M i = 2 ^ i.1 := by
          unfold logEncWeight; rw [← hK]; simp only [hi, ↓reduceIte]
        rw [hw]
        simp only [y, finCongr_apply, Fin.val_cast]
        ring
      rw [h1, ← BitString.val_equivFin_eq_sum]
      simp [x]
    have hsum_int : ∑ i : Fin (logEncBits M), (logEncWeight M i : ℤ) * bitVal ℤ (y i) = d := by
      simp_rw [hbit_nat]
      exact_mod_cast hsum_nat
    rw [hsum_int]
    omega
  · have hbits : logEncBits M = K + 1 := by
      unfold logEncBits; rw [← hK]; simp only [hpow, ↓reduceIte]
    let r : ℕ := M + 1 - 2 ^ K
    have hr_le : r ≤ 2 ^ K := by rw [pow_succ] at hlt_pow; omega
    by_cases hsmall : d < 2 ^ K
    · let x : BitString K := (BitString.equivFin K).symm ⟨d, hsmall⟩
      let y : BitString (logEncBits M) := fun i ↦
        if hi : i.1 < K then x ⟨i.1, hi⟩ else false
      refine ⟨y, ?_⟩
      unfold logEncValue
      have hsum_nat : ∑ i : Fin (logEncBits M), logEncWeight M i * (y i).toNat = d := by
        have h1 : ∑ i : Fin (logEncBits M), logEncWeight M i * (y i).toNat =
            ∑ i : Fin (K + 1),
              (if i.1 < K then 2 ^ i.1 else r) *
                (if hi : i.1 < K then (x ⟨i.1, hi⟩).toNat else 0) := by
          refine Finset.sum_equiv (finCongr hbits) (fun _ ↦ by simp) fun i _ ↦ ?_
          have hw : logEncWeight M i = if i.1 < K then 2 ^ i.1 else r := by
            unfold logEncWeight; rw [← hK]
          rw [hw]
          by_cases hi : i.1 < K <;> simp [y, hi]
        rw [h1, Fin.sum_univ_castSucc]
        have hinit : ∑ i : Fin K,
              (if (i.castSucc : Fin (K + 1)).1 < K then 2 ^ (i.castSucc : Fin (K + 1)).1 else r) *
                (if hi : (i.castSucc : Fin (K + 1)).1 < K then
                  (x ⟨(i.castSucc : Fin (K + 1)).1, hi⟩).toNat else 0) =
            ∑ i : Fin K, (x i).toNat * 2 ^ i.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_castSucc, i.2, ↓reduceIte, ↓reduceDIte]
          ring
        rw [hinit, ← BitString.val_equivFin_eq_sum]
        simp [x]
      have hsum_int : ∑ i : Fin (logEncBits M), (logEncWeight M i : ℤ) * bitVal ℤ (y i) = d := by
        simp_rw [hbit_nat]
        exact_mod_cast hsum_nat
      rw [hsum_int]
      omega
    · have hd_sub_lt : d - r < 2 ^ K := by omega
      have hr_le_d : r ≤ d := by omega
      let x : BitString K := (BitString.equivFin K).symm ⟨d - r, hd_sub_lt⟩
      let y : BitString (logEncBits M) := fun i ↦
        if hi : i.1 < K then x ⟨i.1, hi⟩ else true
      refine ⟨y, ?_⟩
      unfold logEncValue
      have hsum_nat : ∑ i : Fin (logEncBits M), logEncWeight M i * (y i).toNat = d := by
        have h1 : ∑ i : Fin (logEncBits M), logEncWeight M i * (y i).toNat =
            ∑ i : Fin (K + 1),
              (if i.1 < K then 2 ^ i.1 else r) *
                (if hi : i.1 < K then (x ⟨i.1, hi⟩).toNat else 1) := by
          refine Finset.sum_equiv (finCongr hbits) (fun _ ↦ by simp) fun i _ ↦ ?_
          have hw : logEncWeight M i = if i.1 < K then 2 ^ i.1 else r := by
            unfold logEncWeight; rw [← hK]
          rw [hw]
          by_cases hi : i.1 < K <;> simp [y, hi]
        rw [h1, Fin.sum_univ_castSucc]
        have hinit : ∑ i : Fin K,
              (if (i.castSucc : Fin (K + 1)).1 < K then 2 ^ (i.castSucc : Fin (K + 1)).1 else r) *
                (if hi : (i.castSucc : Fin (K + 1)).1 < K then
                  (x ⟨(i.castSucc : Fin (K + 1)).1, hi⟩).toNat else 1) =
            ∑ i : Fin K, (x i).toNat * 2 ^ i.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_castSucc, i.2, ↓reduceIte, ↓reduceDIte]
          ring
        rw [hinit, ← BitString.val_equivFin_eq_sum]
        simp only [x, Equiv.apply_symm_apply, Fin.val_last, lt_irrefl, ↓reduceIte, ↓reduceDIte,
          mul_one]
        omega
      have hsum_int : ∑ i : Fin (logEncBits M), (logEncWeight M i : ℤ) * bitVal ℤ (y i) = d := by
        simp_rw [hbit_nat]
        exact_mod_cast hsum_nat
      rw [hsum_int]
      omega

/-! ### Section 7.4 & Section 9: The Knapsack Problem QUBO Formulations -/

/-- Total weight of a binary item selection `x : Fin N → Bool`. -/
def knapsackWeight {N : ℕ} (w : Fin N → ℕ) (x : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, w i * (x i).toNat

/-- Total value of a binary item selection `x : Fin N → Bool`. -/
def knapsackValue {N : ℕ} (v : Fin N → ℕ) (x : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, v i * (x i).toNat

/-- Knapsack penalty term `H_A` from Eq. `eq:knapsack_HA` (`main.tex:592-593`), using
1-indexed one-hot auxiliary variables `y_n` for `n = 1, ..., W`. -/
def knapsackHA {N : ℕ} (W : ℕ) (w : Fin N → ℕ) (lam1 lam2 : ℝ)
    (x : Fin N → Bool) (y : Fin W → Bool) : ℝ :=
  lam1 * (1 - ∑ k : Fin W, bitVal ℝ (y k)) ^ 2 +
    lam2 * ((∑ k : Fin W, ((k.1 + 1 : ℕ) : ℝ) * bitVal ℝ (y k)) -
      (∑ i : Fin N, (w i : ℝ) * bitVal ℝ (x i))) ^ 2

/-- Knapsack value term `H_B = ∑ v_α x_α` from Eq. `eq:knapsack_HB` (`main.tex:597`). -/
def knapsackHB {N : ℕ} (v : Fin N → ℕ) (x : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, (v i : ℝ) * bitVal ℝ (x i)

/-- Knapsack Hamiltonian `H = H_A - H_B` (`main.tex:589-598`). -/
def knapsackHamiltonian {N : ℕ} (W : ℕ) (w v : Fin N → ℕ) (lam1 lam2 : ℝ)
    (x : Fin N → Bool) (y : Fin W → Bool) : ℝ :=
  knapsackHA W w lam1 lam2 x y - knapsackHB v x

private lemma knapsackWeight_cast {N : ℕ} (w : Fin N → ℕ) (x : Fin N → Bool) :
    (knapsackWeight w x : ℝ) = ∑ i : Fin N, (w i : ℝ) * bitVal ℝ (x i) := by
  unfold knapsackWeight
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [bitVal_false, bitVal_true]

private lemma knapsackValue_cast {N : ℕ} (v : Fin N → ℕ) (x : Fin N → Bool) :
    (knapsackValue v x : ℝ) = knapsackHB v x := by
  unfold knapsackValue knapsackHB
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [bitVal_false, bitVal_true]

private lemma one_le_knapsackHA_gap {N : ℕ} {W : ℕ} {w : Fin N → ℕ} {lam1 lam2 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) {x : Fin N → Bool} {y : Fin W → Bool}
    (hne : knapsackHA W w lam1 lam2 x y ≠ 0) :
    min lam1 lam2 ≤ knapsackHA W w lam1 lam2 x y := by
  let a : ℤ := 1 - ∑ k : Fin W, (y k).toNat
  let b : ℤ := (∑ k : Fin W, (k.1 + 1 : ℤ) * (y k).toNat) - (knapsackWeight w x : ℤ)
  have ha : (a : ℝ) = 1 - ∑ k : Fin W, bitVal ℝ (y k) := by
    simp only [a]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by cases y k <;> simp [bitVal_false, bitVal_true]
  have hb : (b : ℝ) = (∑ k : Fin W, ((k.1 + 1 : ℕ) : ℝ) * bitVal ℝ (y k)) -
      (∑ i : Fin N, (w i : ℝ) * bitVal ℝ (x i)) := by
    rw [← knapsackWeight_cast w x]
    simp only [b]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by
      cases y k <;> simp [bitVal_false, bitVal_true]
  have hrew : knapsackHA W w lam1 lam2 x y = lam1 * (a : ℝ) ^ 2 + lam2 * (b : ℝ) ^ 2 := by
    unfold knapsackHA
    rw [ha, hb]
  rw [hrew] at hne ⊢
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := fun hb0 ↦ hne (by simp [ha0, hb0])
    have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb0
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
      have : (1 : ℝ) ^ 2 ≤ |(b : ℝ)| ^ 2 := by nlinarith
      simpa [sq_abs] using this
    have hnn : 0 ≤ lam1 * (a : ℝ) ^ 2 := mul_nonneg (le_of_lt h1) (sq_nonneg _)
    have hmul : lam2 ≤ lam2 * (b : ℝ) ^ 2 := by nlinarith
    have hmin : min lam1 lam2 ≤ lam2 := min_le_right _ _
    linarith
  · have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha0
      have : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast this
      have : (1 : ℝ) ^ 2 ≤ |(a : ℝ)| ^ 2 := by nlinarith
      simpa [sq_abs] using this
    have hnn : 0 ≤ lam2 * (b : ℝ) ^ 2 := mul_nonneg (le_of_lt h2) (sq_nonneg _)
    have hmul : lam1 ≤ lam1 * (a : ℝ) ^ 2 := by nlinarith
    have hmin : min lam1 lam2 ≤ lam1 := min_le_left _ _
    linarith

/-- Characterization of zero penalty for the 1-indexed knapsack penalty `H_A`
(Eq. `eq:knapsack_HA`, `main.tex:592-593`): `∃ y, knapsackHA = 0` iff `1 ≤ weight(x) ≤ W`. -/
theorem exists_knapsackHA_eq_zero_iff {N : ℕ} {W : ℕ} {w : Fin N → ℕ} {lam1 lam2 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (x : Fin N → Bool) :
    (∃ y : Fin W → Bool, knapsackHA W w lam1 lam2 x y = 0) ↔
      1 ≤ knapsackWeight w x ∧ knapsackWeight w x ≤ W := by
  have hzero : ∀ y : Fin W → Bool, knapsackHA W w lam1 lam2 x y = 0 ↔
      (∑ k : Fin W, bitVal ℝ (y k) = 1) ∧
      (∑ k : Fin W, ((k.1 + 1 : ℕ) : ℝ) * bitVal ℝ (y k) = (knapsackWeight w x : ℝ)) := by
    intro y
    unfold knapsackHA
    rw [← knapsackWeight_cast w x]
    have hnn1 : 0 ≤ lam1 * (1 - ∑ k : Fin W, bitVal ℝ (y k)) ^ 2 :=
      mul_nonneg (le_of_lt h1) (sq_nonneg _)
    have hnn2 : 0 ≤ lam2 * ((∑ k : Fin W, ((k.1 + 1 : ℕ) : ℝ) * bitVal ℝ (y k)) -
        (knapsackWeight w x : ℝ)) ^ 2 :=
      mul_nonneg (le_of_lt h2) (sq_nonneg _)
    constructor
    · intro h
      have hz1 : lam1 * (1 - ∑ k : Fin W, bitVal ℝ (y k)) ^ 2 = 0 := by linarith
      have hz2 : lam2 * ((∑ k : Fin W, ((k.1 + 1 : ℕ) : ℝ) * bitVal ℝ (y k)) -
          (knapsackWeight w x : ℝ)) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 hz1 with h10 | hsq1
      · linarith
      · rcases mul_eq_zero.1 hz2 with h20 | hsq2
        · linarith
        · rw [sq_eq_zero_iff, sub_eq_zero] at hsq1 hsq2
          exact ⟨hsq1.symm, hsq2⟩
    · rintro ⟨h1eq, h2eq⟩
      rw [h1eq, h2eq]
      norm_num
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hsum1, hwt⟩ := (hzero y).1 hy
    have hcard : (Finset.univ.filter (fun k : Fin W ↦ y k = true)).card = 1 := by
      have hcast : ((Finset.univ.filter (fun k : Fin W ↦ y k = true)).card : ℝ) = 1 := by
        calc ((Finset.univ.filter (fun k : Fin W ↦ y k = true)).card : ℝ)
            = ∑ k : Fin W, bitVal ℝ (y k) := by
              rw [Finset.card_filter]; push_cast
              refine Finset.sum_congr rfl fun k _ ↦ by
                cases y k <;> simp [bitVal_false, bitVal_true]
          _ = 1 := hsum1
      exact_mod_cast hcast
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.1 hcard
    have hyk : ∀ k : Fin W, y k = true ↔ k = k₀ := fun k ↦ by
      have := Finset.ext_iff.1 hk₀ k
      simpa using this
    have heval : ∑ k : Fin W, ((k.1 + 1 : ℕ) : ℝ) * bitVal ℝ (y k) = ((k₀.1 + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single k₀]
      · simp [(hyk k₀).2 rfl, bitVal_true]
      · intro k _ hkk
        have hkf : y k = false := Bool.eq_false_iff.2 fun h ↦ hkk ((hyk k).1 h)
        simp [hkf, bitVal_false]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [heval] at hwt
    have hnat : k₀.1 + 1 = knapsackWeight w x := by exact_mod_cast hwt
    omega
  · rintro ⟨hge1, hleW⟩
    let k₀ : Fin W := ⟨knapsackWeight w x - 1, by omega⟩
    refine ⟨fun k ↦ decide (k = k₀), (hzero _).2 ⟨?_, ?_⟩⟩
    · rw [Finset.sum_eq_single k₀]
      · simp [bitVal_true]
      · intro k _ hkk; simp [hkk, bitVal_false]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · rw [Finset.sum_eq_single k₀]
      · simp only [decide_true, bitVal_true, mul_one, k₀]
        have : knapsackWeight w x - 1 + 1 = knapsackWeight w x := by omega
        exact_mod_cast this
      · intro k _ hkk; simp [hkk, bitVal_false]
      · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Exact optimality of the 1-indexed Knapsack QUBO Hamiltonian (Eqs. `eq:knapsack_HA`,
`eq:knapsack_HB`, `main.tex:589-599`): assuming positive item weights, at least one item
fits in the knapsack (`∃ i, w i ≤ W`), and `lam1, lam2 > ∑ i, v i`, global minimizers
`(x, y)` of `H = H_A - H_B` are precisely the feasible one-hot pairs maximizing `knapsackValue`
over all selections of weight `≤ W`. -/
theorem knapsackHamiltonian_minimizer_iff {N : ℕ} {W : ℕ} {w v : Fin N → ℕ} {lam1 lam2 : ℝ}
    (hw_pos : ∀ i : Fin N, 1 ≤ w i)
    (hfit : ∃ i : Fin N, w i ≤ W)
    (hlam1 : (∑ i : Fin N, (v i : ℝ)) < lam1)
    (hlam2 : (∑ i : Fin N, (v i : ℝ)) < lam2)
    (x : Fin N → Bool) (y : Fin W → Bool) :
    (∀ x' y', knapsackHamiltonian W w v lam1 lam2 x y ≤
        knapsackHamiltonian W w v lam1 lam2 x' y') ↔
      knapsackHA W w lam1 lam2 x y = 0 ∧
      knapsackWeight w x ≤ W ∧
      ∀ x', knapsackWeight w x' ≤ W → knapsackValue v x' ≤ knapsackValue v x := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, (v i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have h1 : 0 < lam1 := lt_of_le_of_lt hsum_nonneg hlam1
  have h2 : 0 < lam2 := lt_of_le_of_lt hsum_nonneg hlam2
  have hval_le_sum : ∀ x' : Fin N → Bool, knapsackHB v x' ≤ ∑ i : Fin N, (v i : ℝ) := fun x' ↦ by
    unfold knapsackHB
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases x' i <;> simp [bitVal_false, bitVal_true]
  have hval_nonneg : ∀ x' : Fin N → Bool, 0 ≤ knapsackHB v x' := fun x' ↦ by
    unfold knapsackHB
    exact Finset.sum_nonneg fun i _ ↦ by cases x' i <;> simp [bitVal_false, bitVal_true]
  obtain ⟨i₀, hi₀⟩ := hfit
  let x₀ : Fin N → Bool := fun i ↦ decide (i = i₀)
  have hx₀_wt : knapsackWeight w x₀ = w i₀ := by
    unfold knapsackWeight
    rw [Finset.sum_eq_single i₀]
    · simp [x₀]
    · intro j _ hji; simp [x₀, hji]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  obtain ⟨y₀, hy₀⟩ := (exists_knapsackHA_eq_zero_iff h1 h2 x₀).2 ⟨hx₀_wt ▸ hw_pos i₀, hx₀_wt ▸ hi₀⟩
  constructor
  · intro hmin
    have hha0 : knapsackHA W w lam1 lam2 x y = 0 := by
      by_contra hne
      have hgap := one_le_knapsackHA_gap h1 h2 hne
      have hle := hmin x₀ y₀
      unfold knapsackHamiltonian at hle
      rw [hy₀, zero_sub] at hle
      have hlt_min : ∑ i : Fin N, (v i : ℝ) < min lam1 lam2 := lt_min hlam1 hlam2
      have hb_le := hval_le_sum x
      have hb0_nn := hval_nonneg x₀
      linarith
    have hwt_le : knapsackWeight w x ≤ W :=
      ((exists_knapsackHA_eq_zero_iff h1 h2 x).1 ⟨y, hha0⟩).2
    refine ⟨hha0, hwt_le, fun x' hx' ↦ ?_⟩
    by_cases hw0 : knapsackWeight w x' = 0
    · have hx'_false : ∀ i, x' i = false := fun i ↦ by
        by_contra h
        have htrue : x' i = true := Bool.eq_true_of_not_eq_false h
        have hge : w i ≤ knapsackWeight w x' := by
          unfold knapsackWeight
          have hmem : i ∈ Finset.univ := Finset.mem_univ i
          calc w i = w i * (x' i).toNat := by simp [htrue]
            _ ≤ ∑ j : Fin N, w j * (x' j).toNat :=
              Finset.single_le_sum (f := fun j ↦ w j * (x' j).toNat)
                (fun j _ ↦ Nat.zero_le _) hmem
        have := hw_pos i
        omega
      have hv0 : knapsackValue v x' = 0 := by
        unfold knapsackValue
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hx'_false i]
      omega
    · have hge1 : 1 ≤ knapsackWeight w x' := by omega
      obtain ⟨y', hy'⟩ := (exists_knapsackHA_eq_zero_iff h1 h2 x').2 ⟨hge1, hx'⟩
      have hle := hmin x' y'
      unfold knapsackHamiltonian at hle
      rw [hha0, hy', zero_sub, zero_sub, ← knapsackValue_cast, ← knapsackValue_cast] at hle
      have hreal : (knapsackValue v x' : ℝ) ≤ (knapsackValue v x : ℝ) := by linarith
      exact_mod_cast hreal
  · rintro ⟨hha0, hwt_le, hmax⟩ x' y'
    unfold knapsackHamiltonian
    rw [hha0, zero_sub]
    by_cases hha' : knapsackHA W w lam1 lam2 x' y' = 0
    · rw [hha', zero_sub, ← knapsackValue_cast, ← knapsackValue_cast]
      have hx'_le : knapsackWeight w x' ≤ W :=
        ((exists_knapsackHA_eq_zero_iff h1 h2 x').1 ⟨y', hha'⟩).2
      have hv_le : (knapsackValue v x' : ℝ) ≤ (knapsackValue v x : ℝ) := by
        exact_mod_cast hmax x' hx'_le
      linarith
    · have hgap := one_le_knapsackHA_gap h1 h2 hha'
      have hlt_min : ∑ i : Fin N, (v i : ℝ) < min lam1 lam2 := lt_min hlam1 hlam2
      have hb_le := hval_le_sum x'
      have hb_nn := hval_nonneg x
      linarith

/-- Formalization Note 3 (`main.tex:582` vs `main.tex:592-593`): when no item fits in the
knapsack (`W = 1`, one item of weight `2`), the empty knapsack is feasible (`weight = 0 ≤ 1`),
yet the 1-indexed Eq. `eq:knapsack_HA` penalty has no zero-energy state `(x, y)` for any
`lam1, lam2 > 0`. -/
theorem knapsackHA_no_zero_energy_when_all_too_heavy {lam1 lam2 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    ¬ ∃ (x : Fin 1 → Bool) (y : Fin 1 → Bool),
      knapsackHA 1 (fun _ ↦ 2) lam1 lam2 x y = 0 := by
  rintro ⟨x, y, hy⟩
  have hbounds := (exists_knapsackHA_eq_zero_iff h1 h2 x).1 ⟨y, hy⟩
  have hwt : knapsackWeight (fun _ : Fin 1 ↦ 2) x = 2 * (x 0).toNat := by
    simp [knapsackWeight]
  cases hx : x 0 <;> simp [hx] at hwt <;> omega

/-- Repaired 0-indexed Knapsack penalty `H_A^{(0)}` allowing total weight `0` via
`y : Fin (W + 1) → Bool` representing weights `0, 1, ..., W`. -/
def knapsackHAZeroIndexed {N : ℕ} (W : ℕ) (w : Fin N → ℕ) (lam1 lam2 : ℝ)
    (x : Fin N → Bool) (y : Fin (W + 1) → Bool) : ℝ :=
  lam1 * oneHotEncPenalty y +
    lam2 * ((oneHotEncValue 0 y : ℝ) - (knapsackWeight w x : ℝ)) ^ 2

/-- Repaired 0-indexed Knapsack Hamiltonian `H^{(0)} = H_A^{(0)} - H_B`. -/
def knapsackHamiltonianZeroIndexed {N : ℕ} (W : ℕ) (w v : Fin N → ℕ) (lam1 lam2 : ℝ)
    (x : Fin N → Bool) (y : Fin (W + 1) → Bool) : ℝ :=
  knapsackHAZeroIndexed W w lam1 lam2 x y - knapsackHB v x

/-- Zero-penalty characterization for the 0-indexed Knapsack penalty: `∃ y, H_A^{(0)} = 0`
iff `knapsackWeight w x ≤ W` (holding for all instances, including empty knapsack). -/
theorem exists_knapsackHAZeroIndexed_eq_zero_iff {N : ℕ} {W : ℕ} {w : Fin N → ℕ}
    {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (x : Fin N → Bool) :
    (∃ y : Fin (W + 1) → Bool, knapsackHAZeroIndexed W w lam1 lam2 x y = 0) ↔
      knapsackWeight w x ≤ W := by
  have hzero : ∀ y : Fin (W + 1) → Bool, knapsackHAZeroIndexed W w lam1 lam2 x y = 0 ↔
      oneHotEncPenalty y = 0 ∧ oneHotEncValue 0 y = (knapsackWeight w x : ℤ) := by
    intro y
    unfold knapsackHAZeroIndexed
    have hnn1 : 0 ≤ lam1 * oneHotEncPenalty y :=
      mul_nonneg (le_of_lt h1) (sq_nonneg _)
    have hnn2 : 0 ≤ lam2 * ((oneHotEncValue 0 y : ℝ) - (knapsackWeight w x : ℝ)) ^ 2 :=
      mul_nonneg (le_of_lt h2) (sq_nonneg _)
    constructor
    · intro h
      have hz1 : lam1 * oneHotEncPenalty y = 0 := by linarith
      have hz2 : lam2 * ((oneHotEncValue 0 y : ℝ) - (knapsackWeight w x : ℝ)) ^ 2 = 0 := by
        linarith
      have hp : oneHotEncPenalty y = 0 := (mul_eq_zero.1 hz1).resolve_left (ne_of_gt h1)
      have hv : (oneHotEncValue 0 y : ℝ) = (knapsackWeight w x : ℝ) := by
        have hsq := (mul_eq_zero.1 hz2).resolve_left (ne_of_gt h2)
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      exact ⟨hp, by exact_mod_cast hv⟩
    · rintro ⟨hp, hv⟩
      have hvr : (oneHotEncValue 0 y : ℝ) = (knapsackWeight w x : ℝ) := by exact_mod_cast hv
      rw [hp, hvr]
      norm_num
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hp, hv⟩ := (hzero y).1 hy
    obtain ⟨k, hk, huniq⟩ := (oneHotEncPenalty_eq_zero_iff y).1 hp
    have hval : oneHotEncValue 0 y = (k : ℤ) := by
      unfold oneHotEncValue
      rw [zero_add, Finset.sum_eq_single k]
      · simp [hk, bitVal_true]
      · intro j _ hjk
        have hjf : y j = false := Bool.eq_false_iff.2 fun h ↦ hjk (huniq j h)
        simp [hjf, bitVal_false]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hk_eq : (k : ℕ) = knapsackWeight w x := by omega
    have hk_lt : k.1 < W + 1 := k.2
    omega
  · intro hle
    obtain ⟨y, ⟨hp, hv⟩, _⟩ := oneHotEnc_unique 0 W (v := (knapsackWeight w x : ℤ))
      (Int.natCast_nonneg _) (by omega)
    exact ⟨y, (hzero y).2 ⟨hp, hv⟩⟩

/-- Exact bridge to upstream `Cslib.Complexity.Knapsack`
(`CslibFrontier.Computability.Complexity.Problems.Knapsack`): a `KnapsackInstance` lies in
`Cslib.Complexity.Knapsack` iff there exists a zero-penalty state `(x, y)` of the 0-indexed
knapsack QUBO whose value term `H_B` meets or exceeds `inst.goal`. -/
theorem mem_knapsack_iff_zero_indexed_qubo (inst : Cslib.Complexity.KnapsackInstance)
    {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) :
    inst ∈ Cslib.Complexity.Knapsack ↔
      ∃ (x : Fin inst.items.length → Bool) (y : Fin (inst.capacity + 1) → Bool),
        knapsackHAZeroIndexed inst.capacity (fun i ↦ (inst.items[i]).weight) lam1 lam2 x y = 0 ∧
        (inst.goal : ℝ) ≤ knapsackHB (fun i ↦ (inst.items[i]).value) x := by
  rw [Cslib.Complexity.mem_Knapsack_iff_sublist]
  have hsub_to_vec : ∀ (m t : List Cslib.Complexity.Knapsack.Item), List.Sublist t m →
      ∃ x : Fin m.length → Bool,
        knapsackWeight (fun i ↦ (m[i]).weight) x =
          (t.map Cslib.Complexity.Knapsack.Item.weight).sum ∧
        knapsackValue (fun i ↦ (m[i]).value) x =
          (t.map Cslib.Complexity.Knapsack.Item.value).sum := by
    intro m
    induction m with
    | nil =>
      intro t ht
      rw [List.sublist_nil] at ht; subst ht
      exact ⟨Fin.elim0, by simp [knapsackWeight], by simp [knapsackValue]⟩
    | cons b bs ihb =>
      intro t ht
      cases ht with
      | cons _ ht' =>
        obtain ⟨x, h1, h2⟩ := ihb _ ht'
        refine ⟨Fin.cons (α := fun _ ↦ Bool) false x, ?_, ?_⟩
        · change ∑ i : Fin (bs.length + 1),
              (b :: bs)[i].weight * (Fin.cons (α := fun _ ↦ Bool) false x i).toNat = _
          rw [Fin.sum_univ_succ]
          simpa [knapsackWeight] using h1
        · change ∑ i : Fin (bs.length + 1),
              (b :: bs)[i].value * (Fin.cons (α := fun _ ↦ Bool) false x i).toNat = _
          rw [Fin.sum_univ_succ]
          simpa [knapsackValue] using h2
      | cons_cons _ ht' =>
        obtain ⟨x, h1, h2⟩ := ihb _ ht'
        refine ⟨Fin.cons (α := fun _ ↦ Bool) true x, ?_, ?_⟩
        · change ∑ i : Fin (bs.length + 1),
              (b :: bs)[i].weight * (Fin.cons (α := fun _ ↦ Bool) true x i).toNat = _
          rw [Fin.sum_univ_succ]
          simpa [knapsackWeight] using congrArg (b.weight + ·) h1
        · change ∑ i : Fin (bs.length + 1),
              (b :: bs)[i].value * (Fin.cons (α := fun _ ↦ Bool) true x i).toNat = _
          rw [Fin.sum_univ_succ]
          simpa [knapsackValue] using congrArg (b.value + ·) h2
  have hvec_to_sub : ∀ (m : List Cslib.Complexity.Knapsack.Item) (y : Fin m.length → Bool),
      ∃ s, List.Sublist s m ∧
        (s.map Cslib.Complexity.Knapsack.Item.weight).sum =
          knapsackWeight (fun i ↦ (m[i]).weight) y ∧
        (s.map Cslib.Complexity.Knapsack.Item.value).sum =
          knapsackValue (fun i ↦ (m[i]).value) y := by
    intro m
    induction m with
    | nil =>
      intro y
      exact ⟨[], List.Sublist.slnil, by simp [knapsackWeight], by simp [knapsackValue]⟩
    | cons b bs ihb =>
      intro y
      obtain ⟨s, hs, hws, hvs⟩ := ihb (fun i ↦ y i.succ)
      cases hy0 : y 0
      · refine ⟨s, List.Sublist.cons b hs, ?_, ?_⟩
        · change _ = ∑ i : Fin (bs.length + 1), (b :: bs)[i].weight * (y i).toNat
          rw [Fin.sum_univ_succ]
          simpa [knapsackWeight, hy0] using hws
        · change _ = ∑ i : Fin (bs.length + 1), (b :: bs)[i].value * (y i).toNat
          rw [Fin.sum_univ_succ]
          simpa [knapsackValue, hy0] using hvs
      · refine ⟨b :: s, List.Sublist.cons_cons b hs, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons]
          change _ = ∑ i : Fin (bs.length + 1), (b :: bs)[i].weight * (y i).toNat
          rw [Fin.sum_univ_succ]
          simpa [knapsackWeight, hy0] using congrArg (b.weight + ·) hws
        · simp only [List.map_cons, List.sum_cons]
          change _ = ∑ i : Fin (bs.length + 1), (b :: bs)[i].value * (y i).toNat
          rw [Fin.sum_univ_succ]
          simpa [knapsackValue, hy0] using congrArg (b.value + ·) hvs
  constructor
  · rintro ⟨s, hs, hw, hv⟩
    obtain ⟨x, hwx, hvx⟩ := hsub_to_vec inst.items s hs
    obtain ⟨y, hy⟩ := (exists_knapsackHAZeroIndexed_eq_zero_iff h1 h2 x).2 (hwx.trans_le hw)
    refine ⟨x, y, hy, ?_⟩
    rw [← knapsackValue_cast]
    exact_mod_cast hvx ▸ hv
  · rintro ⟨x, y, hy, hv⟩
    have hw := (exists_knapsackHAZeroIndexed_eq_zero_iff h1 h2 x).1 ⟨y, hy⟩
    rw [← knapsackValue_cast] at hv
    obtain ⟨s, hs, hws, hvs⟩ := hvec_to_sub inst.items x
    exact ⟨s, hs, hws ▸ hw, hvs ▸ (by exact_mod_cast hv)⟩

/-- Single-parameter `LogEncInteger` Knapsack Hamiltonian (Section 9, Codeblock 10,
`main.tex:914-919`) using a single penalty multiplier `λ` (since `LogEncInteger` requires no
extra one-hot constraint). -/
def knapsackLogHamiltonian {N : ℕ} (W : ℕ) (w v : Fin N → ℕ) (lam : ℝ)
    (x : Fin N → Bool) (y : BitString (logEncBits W)) : ℝ :=
  lam * ((logEncValue 0 W y : ℝ) - (knapsackWeight w x : ℝ)) ^ 2 - knapsackHB v x

/-- Exact optimality of the single-parameter `LogEncInteger` Knapsack Hamiltonian
(`main.tex:893, 914-919`): for any single penalty weight `λ > ∑ i, v_i`, global minimizers
`(x, y)` of `knapsackLogHamiltonian` satisfy `logEncValue 0 W y = knapsackWeight w x ≤ W`
and maximize `knapsackValue v x` over all selections of weight `≤ W`. -/
theorem knapsackLogHamiltonian_minimizer_iff {N : ℕ} {W : ℕ} {w v : Fin N → ℕ} {lam : ℝ}
    (hlam : (∑ i : Fin N, (v i : ℝ)) < lam)
    (x : Fin N → Bool) (y : BitString (logEncBits W)) :
    (∀ x' y', knapsackLogHamiltonian W w v lam x y ≤
        knapsackLogHamiltonian W w v lam x' y') ↔
      logEncValue 0 W y = (knapsackWeight w x : ℤ) ∧
      knapsackWeight w x ≤ W ∧
      ∀ x', knapsackWeight w x' ≤ W → knapsackValue v x' ≤ knapsackValue v x := by
  have hsum_nn : 0 ≤ ∑ i : Fin N, (v i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hlam_pos : 0 < lam := lt_of_le_of_lt hsum_nn hlam
  have hval_le_sum : ∀ x' : Fin N → Bool, knapsackHB v x' ≤ ∑ i : Fin N, (v i : ℝ) := fun x' ↦ by
    unfold knapsackHB
    exact Finset.sum_le_sum fun i _ ↦ by cases x' i <;> simp [bitVal_false, bitVal_true]
  have hval_nn : ∀ x' : Fin N → Bool, 0 ≤ knapsackHB v x' := fun x' ↦ by
    unfold knapsackHB
    exact Finset.sum_nonneg fun i _ ↦ by cases x' i <;> simp [bitVal_false, bitVal_true]
  obtain ⟨y₀, hy₀⟩ := logEnc_surjective 0 W (v := 0) le_rfl (by omega)
  have hx₀_wt : knapsackWeight w (fun _ ↦ false) = 0 := by simp [knapsackWeight]
  constructor
  · intro hmin
    have hpen0 : logEncValue 0 W y = (knapsackWeight w x : ℤ) := by
      by_contra hne
      let diff : ℤ := logEncValue 0 W y - (knapsackWeight w x : ℤ)
      have hdiff_ne : diff ≠ 0 := sub_ne_zero.2 hne
      have hdiff_sq : (1 : ℝ) ≤ (diff : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ |diff| := Int.one_le_abs hdiff_ne
        have : (1 : ℝ) ≤ |(diff : ℝ)| := by exact_mod_cast this
        have : (1 : ℝ) ^ 2 ≤ |(diff : ℝ)| ^ 2 := by nlinarith
        simpa [sq_abs] using this
      have hle := hmin (fun _ ↦ false) y₀
      unfold knapsackLogHamiltonian at hle
      have hcast_diff : (diff : ℝ) = (logEncValue 0 W y : ℝ) - (knapsackWeight w x : ℝ) := by
        simp [diff]
      rw [← hcast_diff, hy₀, hx₀_wt] at hle
      have h0rhs : lam * ((0 : ℤ) - (0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
      rw [h0rhs] at hle
      have hb_le := hval_le_sum x
      have hb0_nn := hval_nn (fun _ ↦ false)
      nlinarith
    have hrange := logEnc_mem_range 0 W y
    have hwt_le : knapsackWeight w x ≤ W := by omega
    refine ⟨hpen0, hwt_le, fun x' hx' ↦ ?_⟩
    obtain ⟨y', hy'⟩ := logEnc_surjective 0 W (v := (knapsackWeight w x' : ℤ))
      (Int.natCast_nonneg _) (by omega)
    have hle := hmin x' y'
    unfold knapsackLogHamiltonian at hle
    have hp1 : (logEncValue 0 W y : ℝ) = (knapsackWeight w x : ℝ) := by exact_mod_cast hpen0
    have hp2 : (logEncValue 0 W y' : ℝ) = (knapsackWeight w x' : ℝ) := by exact_mod_cast hy'
    rw [hp1, hp2, sub_self, sub_self, ← knapsackValue_cast, ← knapsackValue_cast] at hle
    have hreal : (knapsackValue v x' : ℝ) ≤ (knapsackValue v x : ℝ) := by linarith
    exact_mod_cast hreal
  · rintro ⟨hpen0, _, hmax⟩ x' y'
    unfold knapsackLogHamiltonian
    have hp1 : (logEncValue 0 W y : ℝ) = (knapsackWeight w x : ℝ) := by exact_mod_cast hpen0
    rw [hp1, sub_self]
    by_cases hpen' : logEncValue 0 W y' = (knapsackWeight w x' : ℤ)
    · have hp2 : (logEncValue 0 W y' : ℝ) = (knapsackWeight w x' : ℝ) := by exact_mod_cast hpen'
      have hrange' := logEnc_mem_range 0 W y'
      have hx'_le : knapsackWeight w x' ≤ W := by omega
      rw [hp2, sub_self, ← knapsackValue_cast, ← knapsackValue_cast]
      have hv : (knapsackValue v x' : ℝ) ≤ (knapsackValue v x : ℝ) := by
        exact_mod_cast hmax x' hx'_le
      linarith
    · let diff : ℤ := logEncValue 0 W y' - (knapsackWeight w x' : ℤ)
      have hdiff_ne : diff ≠ 0 := sub_ne_zero.2 hpen'
      have hdiff_sq : (1 : ℝ) ≤ (diff : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ |diff| := Int.one_le_abs hdiff_ne
        have : (1 : ℝ) ≤ |(diff : ℝ)| := by exact_mod_cast this
        have : (1 : ℝ) ^ 2 ≤ |(diff : ℝ)| ^ 2 := by nlinarith
        simpa [sq_abs] using this
      have hcast_diff : (diff : ℝ) = (logEncValue 0 W y' : ℝ) - (knapsackWeight w x' : ℝ) := by
        simp [diff]
      rw [← hcast_diff]
      have hb_le := hval_le_sum x'
      have hb_nn := hval_nn x
      nlinarith

/-- Verification of the paper's Knapsack benchmark (`main.tex:606-660, 904-967`):
for `weights = [1, 3, 7, 9]`, `values = [10, 2, 3, 6]`, and capacity `W = 10`, selecting
items 1 and 4 (`[1, 0, 0, 1]`) has weight `10`, value `16`, and achieves the global optimum
over all feasible selections. -/
theorem knapsack_paper_example_optimal :
    let w : Fin 4 → ℕ := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 7 | 3 => 9
    let v : Fin 4 → ℕ := fun i ↦ match i with | 0 => 10 | 1 => 2 | 2 => 3 | 3 => 6
    let xStar : Fin 4 → Bool := fun i ↦ decide (i = 0 ∨ i = 3)
    knapsackWeight w xStar = 10 ∧
      knapsackValue v xStar = 16 ∧
      ∀ x : Fin 4 → Bool, knapsackWeight w x ≤ 10 → knapsackValue v x ≤ 16 := by
  intro w v xStar
  refine ⟨?_, ?_, ?_⟩
  · simp [knapsackWeight, Fin.sum_univ_four, w, xStar]
  · simp [knapsackValue, Fin.sum_univ_four, v, xStar]
  · intro x hx
    simp only [knapsackWeight, knapsackValue, Fin.sum_univ_four, w, v] at hx ⊢
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp [h0, h1, h2, h3] at hx ⊢

end Papers.arxiv_2103_01708
