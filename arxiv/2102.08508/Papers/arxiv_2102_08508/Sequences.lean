module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Data.Nat.DoubleFactorial
public import Papers.arxiv_2102_08508.Defs

/-!
# Integer-Indexed Enumerating Sequences and Refined Eulerian Polynomials

This module formalizes the integer-indexed enumerating sequences and univariate descent polynomials
introduced in Section 1 of Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian numbers and
ballot permutations* (`arXiv:2102.08508v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08508».eulerianSeq`, `Papers.«arxiv-2102.08508».descentGenPoly`:
  integer-indexed Eulerian numbers $A(n, d)$ with $A(0, 0) = 1$ and Eulerian polynomials $A_n(t)$
  bridged to `Polynomial.hirzebruchEulerianPoly`.
* `Papers.«arxiv-2102.08508».ballotEulerian`: ballot Eulerian numbers $b(n, d)$ and row sum
  `sum_ballotEulerian`.
* `Papers.«arxiv-2102.08508».refinedEulerian`, `Papers.«arxiv-2102.08508».refinedEulerianPoly`:
  first-letter refined Eulerian numbers $A(n, d, j)$, boundary specialization
  $A(n, d, 1) = A(n - 1, d)$, and polynomials $A_n^{\langle j \rangle}(t)$.
* `Papers.«arxiv-2102.08508».symmRefinedEulerian`,
  `Papers.«arxiv-2102.08508».proseSymmRefinedCount`:
  symmetrized refined Eulerian numbers $U(n, d, j)$ (`\label{undj}`, `\label{undj1}`) and
  counterexample witnesses comparing Section 1's prose union count against Eq. (1.3).
* `Papers.«arxiv-2102.08508».factorEulerian`, `Papers.«arxiv-2102.08508».ballotFactorCount`,
  `Papers.«arxiv-2102.08508».symmBallotFactor`, `Papers.«arxiv-2102.08508».oddCycleFactorCount`,
  `Papers.«arxiv-2102.08508».oddCyclicSpiroCount`: factor Eulerian numbers $E(n, d, j)$, ballot
  factor counts $b_{n,d}(i, j)$ and $b(n, d, j)$, odd-order cyclic factor counts $p_{n,d}(i, j)$,
  and single-cycle Spiro counts $l(n, d)$.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 1, lines 170–277, and
  Section 3.3, lines 692–706): $A(n, d)$, $A_n(t)$, $b(n, d)$, $A(n, d, j)$,
  $A_n^{\langle j \rangle}(t)$, $U(n, d, j)$ (`\label{undj}`, `\label{undj1}`), $E(n, d, j)$,
  $b_{n,d}(i, j)$, $b(n, d, j)$, $p_{n,d}(i, j)$, and $l(n, d)$.

## Formalization notes

* In Section 1 (`main.tex`, lines 246–252), the prose description of $U(n, d, j)$ (restricted to
  $n \ge 2$ and counting permutations with $d - 1$ descents or $n - d - 1$ ascents) disagrees with
  Eq. (1.3) (`\label{undj}`), $U(n, d, j) = A(n, n - d - 1, j) + A(n, d - 1, j)$: having
  $n - d - 1$ ascents is equivalent to having $d$ descents rather than $n - d - 1$ descents, a set
  union counts overlaps with multiplicity $1$ rather than $2$
  (`proseSymmRefinedCount_two_zero_one_ne`, `proseSymmRefinedCount_two_one_one_ne`), and subsequent
  results include the $n = 1$ boundary values $U(1, 0, 1) = U(1, 1, 1) = 1$. Equation (1.3) is
  formalized as `symmRefinedEulerian`.
-/

public section

namespace Papers.arxiv_2102_08508

open Equiv Equiv.Perm
open scoped Polynomial

/-! ### 1. Eulerian numbers $A(n, d)$ and ballot Eulerian numbers $b(n, d)$ -/

/-- Integer-indexed Eulerian sequence $A(n, d)$, equal to `Nat.eulerianNumber n.toNat d.toNat` for
$n, d \ge 0$ (so $A(0, 0) = 1$) and $0$ whenever $n < 0$ or $d < 0$. -/
def eulerianSeq (n d : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ d then Nat.eulerianNumber n.toNat d.toNat else 0

theorem eulerianSeq_def (n d : ℤ) :
    eulerianSeq n d = if 0 ≤ n ∧ 0 ≤ d then Nat.eulerianNumber n.toNat d.toNat else 0 := by rfl

@[simp, grind =]
theorem eulerianSeq_natCast (n d : ℕ) : eulerianSeq n d = Nat.eulerianNumber n d := by
  simp [eulerianSeq_def]

@[simp, grind =]
theorem eulerianSeq_zero_zero : eulerianSeq 0 0 = 1 := by rfl

theorem eulerianSeq_eq_zero_of_lt_zero_left {n : ℤ} (hn : n < 0) (d : ℤ) : eulerianSeq n d = 0 :=
  by rw [eulerianSeq_def, ite_eq_right_iff.mpr fun _ ↦ by omega]

theorem eulerianSeq_eq_zero_of_lt_zero_right (n : ℤ) {d : ℤ} (hd : d < 0) : eulerianSeq n d = 0 :=
  by rw [eulerianSeq_def, ite_eq_right_iff.mpr fun _ ↦ by omega]

theorem eulerianSeq_zero_of_ne_zero {d : ℤ} (hd : d ≠ 0) : eulerianSeq 0 d = 0 := by
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact eulerianSeq_eq_zero_of_lt_zero_right 0 hlt
  · lift d to ℕ using hgt.le
    rcases d with _ | m
    · omega
    · change eulerianSeq ((0 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ) = 0
      rw [eulerianSeq_natCast, Nat.eulerianNumber_zero_succ]

theorem eulerianSeq_eq_zero_of_le {n d : ℤ} (hn : 1 ≤ n) (hd : n ≤ d) : eulerianSeq n d = 0 := by
  lift n to ℕ using (by omega)
  lift d to ℕ using (by omega)
  exact Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega)

/-- Palindromic symmetry $A(n, n - 1 - d) = A(n, d)$ across all $d \in \mathbb{Z}$ for $n \ge 1$. -/
theorem eulerianSeq_sub {n : ℤ} (hn : 1 ≤ n) (d : ℤ) :
    eulerianSeq n (n - 1 - d) = eulerianSeq n d := by
  by_cases hd0 : d < 0
  · rw [eulerianSeq_eq_zero_of_lt_zero_right n hd0, eulerianSeq_eq_zero_of_le hn (by omega)]
  · by_cases hdn : n ≤ d
    · rw [eulerianSeq_eq_zero_of_lt_zero_right n (by omega), eulerianSeq_eq_zero_of_le hn hdn]
    · lift n to ℕ using (by omega)
      lift d to ℕ using (by omega)
      rw [show ((n : ℤ) - 1 - (d : ℤ)) = ((n - 1 - d : ℕ) : ℤ) by omega,
        eulerianSeq_natCast, eulerianSeq_natCast]
      exact Nat.eulerianNumber_sub (by omega) (by omega)

/-- Ballot Eulerian number $b(n, d)$: ballot permutations in $\mathscr{B}_n$ with $d$ descents. -/
def ballotEulerian (n d : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ d then ((ballotPermFinset n.toNat).filter fun σ ↦ σ.descentCount = d.toNat).card
  else 0

theorem ballotEulerian_def (n d : ℤ) :
    ballotEulerian n d = if 0 ≤ n ∧ 0 ≤ d then
      ((ballotPermFinset n.toNat).filter fun σ ↦ σ.descentCount = d.toNat).card else 0 := by rfl

@[simp, grind =]
theorem ballotEulerian_natCast (n d : ℕ) :
    ballotEulerian n d = ((ballotPermFinset n).filter fun σ ↦ σ.descentCount = d).card := by
  simp [ballotEulerian_def]

@[simp, grind =]
theorem ballotEulerian_zero_zero : ballotEulerian 0 0 = 1 := by
  change ballotEulerian (0 : ℕ) (0 : ℕ) = 1
  rw [ballotEulerian_natCast, Finset.filter_true_of_mem (fun σ _ ↦ σ.descentCount_zero),
    ← ballotNumber_def, ballotNumber_zero]

@[simp, grind =]
theorem ballotEulerian_one_zero : ballotEulerian 1 0 = 1 := by
  change ballotEulerian (1 : ℕ) (0 : ℕ) = 1
  rw [ballotEulerian_natCast, Finset.filter_true_of_mem (fun σ _ ↦ σ.descentCount_one),
    ← ballotNumber_def, ballotNumber_one]

theorem ballotEulerian_eq_zero_of_lt_zero_left {n : ℤ} (hn : n < 0) (d : ℤ) :
    ballotEulerian n d = 0 := by rw [ballotEulerian_def, ite_eq_right_iff.mpr fun _ ↦ by omega]

theorem ballotEulerian_eq_zero_of_lt_zero_right (n : ℤ) {d : ℤ} (hd : d < 0) :
    ballotEulerian n d = 0 := by rw [ballotEulerian_def, ite_eq_right_iff.mpr fun _ ↦ by omega]

theorem ballotEulerian_zero_of_ne_zero {d : ℤ} (hd : d ≠ 0) : ballotEulerian 0 d = 0 := by
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact ballotEulerian_eq_zero_of_lt_zero_right 0 hlt
  · lift d to ℕ using hgt.le
    change ballotEulerian (0 : ℕ) (d : ℕ) = 0
    rw [ballotEulerian_natCast, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _
    simp
    omega

theorem ballotEulerian_eq_zero_of_two_mul_ge {n d : ℤ} (hn : 1 ≤ n) (hd : n ≤ 2 * d) :
    ballotEulerian n d = 0 := by
  lift n to ℕ using (by omega)
  lift d to ℕ using (by omega)
  rw [ballotEulerian_natCast, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ hσ
  have hlt := two_mul_descentCount_lt_of_isBallot (by omega) ((mem_ballotPermFinset_iff σ).mp hσ)
  omega

/-- Summing $b(n, d)$ over $0 \le d \le n$ recovers the ballot number $b_n$. -/
theorem sum_ballotEulerian (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), ballotEulerian n d = ballotNumber n := by
  simp only [ballotEulerian_natCast, ballotNumber_def]
  have hmaps : ∀ σ ∈ ballotPermFinset n, σ.descentCount ∈ Finset.range (n + 1) := fun σ _ ↦ by
    have h := σ.descentCount_le_pred
    exact Finset.mem_range.mpr (by omega)
  exact (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-! ### 2. Refined Eulerian numbers $A(n, d, j)$ and symmetrized sequence $U(n, d, j)$ -/

/-- Refined Eulerian number $A(n, d, j)$: permutations in $\mathfrak{S}_n$ with $d$ descents and
1-indexed first letter $j$. -/
def refinedEulerian (n d j : ℤ) : ℕ :=
  if h : 1 ≤ n ∧ 0 ≤ d ∧ 1 ≤ j ∧ j ≤ n then
    (Finset.univ.filter fun σ : Perm (Fin n.toNat) ↦
      σ.descentCount = d.toNat ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 = j.toNat).card else 0

theorem refinedEulerian_def (n d j : ℤ) :
    refinedEulerian n d j = if h : 1 ≤ n ∧ 0 ≤ d ∧ 1 ≤ j ∧ j ≤ n then
      (Finset.univ.filter fun σ : Perm (Fin n.toNat) ↦
        σ.descentCount = d.toNat ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 = j.toNat).card else 0 := by rfl

theorem refinedEulerian_natCast {n : ℕ} (hn : 1 ≤ n) (d : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    refinedEulerian n d j = (Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ.descentCount = d ∧ (σ ⟨0, hn⟩ : ℕ) + 1 = j).card := by
  have hb : 1 ≤ (n : ℤ) ∧ 0 ≤ (d : ℤ) ∧ 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (n : ℤ) := by omega
  simp [refinedEulerian_def, hb]

theorem refinedEulerian_eq_zero_of_not_bounds {n d j : ℤ}
    (h : ¬(1 ≤ n ∧ 0 ≤ d ∧ d ≤ n - 1 ∧ 1 ≤ j ∧ j ≤ n)) : refinedEulerian n d j = 0 := by
  rw [refinedEulerian_def]
  split_ifs with hb
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ ⟨hdes, _⟩
    have hle := σ.descentCount_le_pred
    omega
  · rfl

/-- Boundary specialization $A(n, d, 1) = A(n - 1, d)$ for $n \ge 1$. -/
theorem refinedEulerian_one_right {n : ℤ} (hn : 1 ≤ n) (d : ℤ) :
    refinedEulerian n d 1 = eulerianSeq (n - 1) d := by
  by_cases hd : d < 0
  · rw [refinedEulerian_eq_zero_of_not_bounds (by omega), eulerianSeq_eq_zero_of_lt_zero_right _ hd]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    lift d to ℕ using (by omega)
    change refinedEulerian (m + 1 : ℕ) (d : ℕ) (1 : ℕ) = eulerianSeq ((m + 1 : ℕ) - 1) (d : ℕ)
    rw [refinedEulerian_natCast (Nat.succ_pos m) d le_rfl (Nat.succ_pos m),
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, eulerianSeq_natCast,
      ← card_filter_descentCount_eq_eulerianNumber]
    symm
    refine Finset.card_bij (fun (e : Perm (Fin m)) _ ↦ decomposeFin.symm (0, e)) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_univ _, by rw [descentCount_decomposeFin_symm_zero, he.2],
        by simp [decomposeFin_symm_apply_zero]⟩
    · intro e₁ _ e₂ _ heq
      exact (Prod.mk.inj (decomposeFin.symm.injective heq)).2
    · intro σ hσ
      obtain ⟨hdes, h0⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective σ
      have hp : p = 0 := Fin.ext (by simpa [decomposeFin_symm_apply_zero] using h0)
      subst hp
      rw [descentCount_decomposeFin_symm_zero] at hdes
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdes⟩, rfl⟩

@[simp, grind =]
theorem refinedEulerian_one_zero_one : refinedEulerian 1 0 1 = 1 := by
  rw [refinedEulerian_one_right le_rfl 0, sub_self, eulerianSeq_zero_zero]

/-- Symmetrized refined Eulerian number $U(n, d, j) = A(n, n - d - 1, j) + A(n, d - 1, j)$. -/
def symmRefinedEulerian (n d j : ℤ) : ℕ :=
  refinedEulerian n (n - d - 1) j + refinedEulerian n (d - 1) j

theorem symmRefinedEulerian_def (n d j : ℤ) :
    symmRefinedEulerian n d j =
      refinedEulerian n (n - d - 1) j + refinedEulerian n (d - 1) j := by rfl

/-- Reflection symmetry $U(n, n - d, j) = U(n, d, j)$ for all $n, d, j \in \mathbb{Z}$. -/
theorem symmRefinedEulerian_sub (n d j : ℤ) :
    symmRefinedEulerian n (n - d) j = symmRefinedEulerian n d j := by
  rw [symmRefinedEulerian_def, symmRefinedEulerian_def,
    show n - (n - d) - 1 = d - 1 by omega, add_comm]

theorem symmRefinedEulerian_eq_zero_of_not_bounds {n d j : ℤ}
    (h : ¬(1 ≤ n ∧ 0 ≤ d ∧ d ≤ n ∧ 1 ≤ j ∧ j ≤ n)) : symmRefinedEulerian n d j = 0 := by
  rw [symmRefinedEulerian_def, refinedEulerian_eq_zero_of_not_bounds (by omega),
    refinedEulerian_eq_zero_of_not_bounds (by omega)]

@[simp, grind =]
theorem symmRefinedEulerian_one_zero_one : symmRefinedEulerian 1 0 1 = 1 := by
  rw [symmRefinedEulerian_def, show (1 : ℤ) - 0 - 1 = 0 by ring, refinedEulerian_one_zero_one,
    refinedEulerian_eq_zero_of_not_bounds (by omega), add_zero]

@[simp, grind =]
theorem symmRefinedEulerian_one_one_one : symmRefinedEulerian 1 1 1 = 1 := by
  have h := symmRefinedEulerian_sub 1 0 1
  simpa using h

/-- Set-union count of permutations in $\mathfrak{S}_n$ ($n \ge 2$, $1 \le j \le n$,
$0 \le d \le n$) with first letter $j$ having $d - 1$ descents or $n - d - 1$ ascents. -/
def proseSymmRefinedCount (n d j : ℕ) : ℕ :=
  if h : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ d ≤ n then
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ (σ ⟨0, by omega⟩ : ℕ) + 1 = j ∧
      ((σ.descentCount : ℤ) = (d : ℤ) - 1 ∨ (σ.ascentCount : ℤ) = (n : ℤ) - (d : ℤ) - 1)).card
  else 0

theorem proseSymmRefinedCount_def (n d j : ℕ) :
    proseSymmRefinedCount n d j = if h : 2 ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ d ≤ n then
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ (σ ⟨0, by omega⟩ : ℕ) + 1 = j ∧
        ((σ.descentCount : ℤ) = (d : ℤ) - 1 ∨
          (σ.ascentCount : ℤ) = (n : ℤ) - (d : ℤ) - 1)).card else 0 := by rfl

/-- Counterexample at $(n, d, j) = (2, 0, 1)$: the set-union count `proseSymmRefinedCount 2 0 1`
is $1$ (containing the identity permutation $12$), while
$U(2, 0, 1) = A(2, 1, 1) + A(2, -1, 1) = 0$. -/
theorem proseSymmRefinedCount_two_zero_one_ne :
    proseSymmRefinedCount 2 0 1 ≠ symmRefinedEulerian 2 0 1 := by
  have hprose : 0 < proseSymmRefinedCount 2 0 1 := by
    rw [proseSymmRefinedCount_def]
    split_ifs with hb
    · rw [Finset.card_pos]
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inr ?_⟩⟩
      rw [ascentCount_perm_one]
      decide
    · omega
  have hsymm : symmRefinedEulerian 2 0 1 = 0 := by
    rw [symmRefinedEulerian_def, show (2 : ℤ) - 0 - 1 = 1 by ring,
      refinedEulerian_one_right (by omega) 1,
      refinedEulerian_eq_zero_of_not_bounds (by omega), add_zero]
    change eulerianSeq (1 : ℕ) (1 : ℕ) = 0
    exact eulerianSeq_eq_zero_of_le le_rfl le_rfl
  omega

/-- Counterexample at $(n, d, j) = (2, 1, 1)$: the set-union count `proseSymmRefinedCount 2 1 1`
counts $12$ once, whereas $U(2, 1, 1) = A(2, 0, 1) + A(2, 0, 1) = 2$. -/
theorem proseSymmRefinedCount_two_one_one_ne :
    proseSymmRefinedCount 2 1 1 ≠ symmRefinedEulerian 2 1 1 := by
  have hprose : proseSymmRefinedCount 2 1 1 ≤ 1 := by
    rw [proseSymmRefinedCount_def]
    split_ifs with hb
    · refine Finset.card_le_one.mpr fun σ₁ h₁ σ₂ h₂ ↦ ?_
      have h₁v : (σ₁ 0 : ℕ) + 1 = 1 := (Finset.mem_filter.mp h₁).2.1
      have h₂v : (σ₂ 0 : ℕ) + 1 = 1 := (Finset.mem_filter.mp h₂).2.1
      have h₁0 : σ₁ 0 = 0 := Fin.ext (by omega)
      have h₂0 : σ₂ 0 = 0 := Fin.ext (by omega)
      have h₁1 : σ₁ 1 = 1 := by
        have hne : σ₁ 1 ≠ 0 := fun h ↦ absurd (σ₁.injective (h.trans h₁0.symm)) (by decide)
        have hlt := (σ₁ 1).isLt
        exact Fin.ext (by have := Fin.val_ne_of_ne hne; simpa using this |> fun _ ↦ by omega)
      have h₂1 : σ₂ 1 = 1 := by
        have hne : σ₂ 1 ≠ 0 := fun h ↦ absurd (σ₂.injective (h.trans h₂0.symm)) (by decide)
        have hlt := (σ₂ 1).isLt
        exact Fin.ext (by have := Fin.val_ne_of_ne hne; simpa using this |> fun _ ↦ by omega)
      ext i
      fin_cases i
      · exact congrArg Fin.val (h₁0.trans h₂0.symm)
      · exact congrArg Fin.val (h₁1.trans h₂1.symm)
    · omega
  have hsymm : symmRefinedEulerian 2 1 1 = 2 := by
    have h10 : eulerianSeq ((2 : ℤ) - 1) 0 = 1 := by
      change eulerianSeq ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 1
      rw [eulerianSeq_natCast, Nat.eulerianNumber_zero_right]
    rw [symmRefinedEulerian_def, show (2 : ℤ) - 1 - 1 = 0 by ring, show (1 : ℤ) - 1 = 0 by ring,
      refinedEulerian_one_right (by omega) 0, h10]
  omega

/-! ### 3. Factor and cyclic-factor enumerating sequences -/

/-- Factor Eulerian number $E(n, d, j)$: permutations in $\mathfrak{S}_n$ ($n \ge 3$,
$2 \le j \le n - 1$, $0 \le d \le n - 1$) with $d$ descents having $1nj$ or $jn1$ as a word
factor. -/
def factorEulerian (n d j : ℤ) : ℕ :=
  if h : 3 ≤ n ∧ 2 ≤ j ∧ j ≤ n - 1 ∧ 0 ≤ d ∧ d ≤ n - 1 then
    (Finset.univ.filter fun σ : Perm (Fin n.toNat) ↦ σ.descentCount = d.toNat ∧
      (HasWordFactor σ [⟨0, by omega⟩, ⟨n.toNat - 1, by omega⟩, ⟨j.toNat - 1, by omega⟩] ∨
        HasWordFactor σ [⟨j.toNat - 1, by omega⟩, ⟨n.toNat - 1, by omega⟩, ⟨0, by omega⟩])).card
  else 0

theorem factorEulerian_def (n d j : ℤ) :
    factorEulerian n d j = if h : 3 ≤ n ∧ 2 ≤ j ∧ j ≤ n - 1 ∧ 0 ≤ d ∧ d ≤ n - 1 then
      (Finset.univ.filter fun σ : Perm (Fin n.toNat) ↦ σ.descentCount = d.toNat ∧
        (HasWordFactor σ [⟨0, by omega⟩, ⟨n.toNat - 1, by omega⟩, ⟨j.toNat - 1, by omega⟩] ∨
          HasWordFactor σ [⟨j.toNat - 1, by omega⟩, ⟨n.toNat - 1, by omega⟩,
            ⟨0, by omega⟩])).card else 0 := by rfl

theorem factorEulerian_natCast {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hd : d + 1 ≤ n) :
    factorEulerian n d j = (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = d ∧
      (HasWordFactor σ [⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩] ∨
        HasWordFactor σ [⟨j - 1, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩])).card := by
  have hb : 3 ≤ (n : ℤ) ∧ 2 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (n : ℤ) - 1 ∧
      0 ≤ (d : ℤ) ∧ (d : ℤ) ≤ (n : ℤ) - 1 := by omega
  simp [factorEulerian_def, hb]

theorem factorEulerian_eq_zero_of_not_bounds {n d j : ℤ}
    (h : ¬(3 ≤ n ∧ 2 ≤ j ∧ j ≤ n - 1 ∧ 0 ≤ d ∧ d ≤ n - 2)) : factorEulerian n d j = 0 := by
  rw [factorEulerian_def]
  split_ifs with hb
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ ⟨hdes, hfac⟩
    have hn3 : 3 ≤ n.toNat := by omega
    have hj2 : 2 ≤ j.toNat := by omega
    have hjn : j.toNat ≤ n.toNat - 1 := by omega
    have hasc : 1 ≤ σ.ascentCount := by
      rcases hfac with h1 | h2
      · obtain ⟨p, hp, ha, hb', _⟩ := (hasWordFactor_triple_iff σ _ _ _).mp h1
        have hlt : σ ⟨p, by omega⟩ < σ ⟨p + 1, by omega⟩ := by
          rw [ha, hb', Fin.lt_def]; simp; omega
        have hp1 : ((⟨p, by omega⟩ : Fin n.toNat) : ℕ) + 1 < n.toNat := by simp; omega
        have hmem : (⟨p, by omega⟩ : Fin n.toNat) ∈ σ.ascentSet := by
          rw [mem_ascentSet_iff, isAscentAt_iff_not_isDescentAt σ hp1, isDescentAt_iff]
          rintro ⟨_, hgt⟩
          exact lt_asymm hlt hgt
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      · obtain ⟨p, hp, ha, hb', _⟩ := (hasWordFactor_triple_iff σ _ _ _).mp h2
        have hlt : σ ⟨p, by omega⟩ < σ ⟨p + 1, by omega⟩ := by
          rw [ha, hb', Fin.lt_def]; simp; omega
        have hp1 : ((⟨p, by omega⟩ : Fin n.toNat) : ℕ) + 1 < n.toNat := by simp; omega
        have hmem : (⟨p, by omega⟩ : Fin n.toNat) ∈ σ.ascentSet := by
          rw [mem_ascentSet_iff, isAscentAt_iff_not_isDescentAt σ hp1, isDescentAt_iff]
          rintro ⟨_, hgt⟩
          exact lt_asymm hlt hgt
        exact Finset.card_pos.mpr ⟨_, hmem⟩
    have hsum := σ.descentCount_add_ascentCount
    omega
  · rfl

/-- Ballot factor count $b_{n,d}(i, j)$: ballot permutations in $\mathscr{B}_n$ with $d$ descents
having $inj$ as a word factor. -/
def ballotFactorCount (n d i j : ℤ) : ℕ :=
  if h : 1 ≤ n ∧ 0 ≤ d ∧ 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then
    ((ballotPermFinset n.toNat).filter fun σ ↦ σ.descentCount = d.toNat ∧
      HasWordFactor σ [⟨i.toNat - 1, by omega⟩, ⟨n.toNat - 1, by omega⟩,
        ⟨j.toNat - 1, by omega⟩]).card else 0

theorem ballotFactorCount_def (n d i j : ℤ) :
    ballotFactorCount n d i j = if h : 1 ≤ n ∧ 0 ≤ d ∧ 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then
      ((ballotPermFinset n.toNat).filter fun σ ↦ σ.descentCount = d.toNat ∧
        HasWordFactor σ [⟨i.toNat - 1, by omega⟩, ⟨n.toNat - 1, by omega⟩,
          ⟨j.toNat - 1, by omega⟩]).card else 0 := by rfl

theorem ballotFactorCount_natCast {n : ℕ} (hn : 1 ≤ n) (d : ℕ) {i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ballotFactorCount n d i j = ((ballotPermFinset n).filter fun σ ↦ σ.descentCount = d ∧
      HasWordFactor σ [⟨i - 1, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩]).card := by
  have hb : 1 ≤ (n : ℤ) ∧ 0 ≤ (d : ℤ) ∧ 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (n : ℤ) ∧
      1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (n : ℤ) := by omega
  simp [ballotFactorCount_def, hb]

theorem ballotFactorCount_eq_zero_of_not_bounds {n d i j : ℤ}
    (h : ¬(3 ≤ n ∧ 0 ≤ d ∧ 2 * d < n ∧ 1 ≤ i ∧ i < n ∧ 1 ≤ j ∧ j < n ∧ i ≠ j)) :
    ballotFactorCount n d i j = 0 := by
  rw [ballotFactorCount_def]
  split_ifs with hb
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ hσ ⟨hdes, hwf⟩
    have hlen : 3 ≤ n.toNat := hwf.length_le
    have hnod := hwf.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, Fin.ext_iff] at hnod
    have hlt := two_mul_descentCount_lt_of_isBallot (by omega) ((mem_ballotPermFinset_iff σ).mp hσ)
    omega
  · rfl

/-- Symmetrized ballot factor count $b(n, d, j) = b_{n,d}(1, j) + b_{n,d}(j, 1)$. -/
def symmBallotFactor (n d j : ℤ) : ℕ := ballotFactorCount n d 1 j + ballotFactorCount n d j 1

theorem symmBallotFactor_def (n d j : ℤ) :
    symmBallotFactor n d j = ballotFactorCount n d 1 j + ballotFactorCount n d j 1 := by rfl

theorem symmBallotFactor_eq_zero_of_not_bounds {n d j : ℤ}
    (h : ¬(3 ≤ n ∧ 0 ≤ d ∧ 2 * d < n ∧ 2 ≤ j ∧ j ≤ n - 1)) : symmBallotFactor n d j = 0 := by
  rw [symmBallotFactor_def, ballotFactorCount_eq_zero_of_not_bounds (by omega),
    ballotFactorCount_eq_zero_of_not_bounds (by omega)]

/-- Odd-order cyclic factor count $p_{n,d}(i, j)$: odd-order permutations $\sigma \in \mathscr{O}_n$
with $M(\sigma) = d$ having $inj$ as a cyclic factor. -/
def oddCycleFactorCount (n d i j : ℤ) : ℕ :=
  if h : 1 ≤ n ∧ 0 ≤ d ∧ 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then
    ((oddOrderPermFinset n.toNat).filter fun σ ↦ spiroStat σ = d.toNat ∧
      HasCyclicFactor σ [⟨i.toNat - 1, by omega⟩, ⟨n.toNat - 1, by omega⟩,
        ⟨j.toNat - 1, by omega⟩]).card else 0

theorem oddCycleFactorCount_def (n d i j : ℤ) :
    oddCycleFactorCount n d i j = if h : 1 ≤ n ∧ 0 ≤ d ∧ 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n then
      ((oddOrderPermFinset n.toNat).filter fun σ ↦ spiroStat σ = d.toNat ∧
        HasCyclicFactor σ [⟨i.toNat - 1, by omega⟩, ⟨n.toNat - 1, by omega⟩,
          ⟨j.toNat - 1, by omega⟩]).card else 0 := by rfl

theorem oddCycleFactorCount_natCast {n : ℕ} (hn : 1 ≤ n) (d : ℕ) {i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    oddCycleFactorCount n d i j = ((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d ∧
      HasCyclicFactor σ [⟨i - 1, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩]).card := by
  have hb : 1 ≤ (n : ℤ) ∧ 0 ≤ (d : ℤ) ∧ 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (n : ℤ) ∧
      1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (n : ℤ) := by omega
  simp [oddCycleFactorCount_def, hb]

theorem oddCycleFactorCount_eq_zero_of_not_bounds {n d i j : ℤ}
    (h : ¬(3 ≤ n ∧ 0 ≤ d ∧ 2 * d < n ∧ 1 ≤ i ∧ i < n ∧ 1 ≤ j ∧ j < n ∧ i ≠ j)) :
    oddCycleFactorCount n d i j = 0 := by
  rw [oddCycleFactorCount_def]
  split_ifs with hb
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ hσ ⟨hsp, hcf⟩
    obtain ⟨hab, hbc, hac, -, -⟩ := (hasCyclicFactor_triple_iff σ _ _ _).mp hcf
    simp only [ne_eq, Fin.ext_iff] at hab hbc hac
    have hlt := two_mul_spiroStat_lt_of_isOddOrder (by omega) ((mem_oddOrderPermFinset_iff σ).mp hσ)
    omega
  · rfl

/-- Single-cycle Spiro count $l(n, d)$: full-length cycles $\sigma \in \mathfrak{S}_n$ (for odd
$n \ge 1$ and $0 \le 2d \le n - 1$) satisfying $M(\sigma) = d$. -/
def oddCyclicSpiroCount (n d : ℤ) : ℕ :=
  if h : 1 ≤ n ∧ Odd n ∧ 0 ≤ d ∧ 2 * d ≤ n - 1 then
    (Finset.univ.filter fun σ : Perm (Fin n.toNat) ↦
      (orbitFinset σ ⟨0, by omega⟩).card = n.toNat ∧ spiroStat σ = d.toNat).card else 0

theorem oddCyclicSpiroCount_def (n d : ℤ) :
    oddCyclicSpiroCount n d = if h : 1 ≤ n ∧ Odd n ∧ 0 ≤ d ∧ 2 * d ≤ n - 1 then
      (Finset.univ.filter fun σ : Perm (Fin n.toNat) ↦
        (orbitFinset σ ⟨0, by omega⟩).card = n.toNat ∧ spiroStat σ = d.toNat).card else 0 := by rfl

theorem oddCyclicSpiroCount_natCast {n d : ℕ} (hodd : Odd n) (hd : 2 * d + 1 ≤ n) :
    oddCyclicSpiroCount n d = (Finset.univ.filter fun σ : Perm (Fin n) ↦
      (orbitFinset σ ⟨0, by omega⟩).card = n ∧ spiroStat σ = d).card := by
  have hoddZ : Odd (n : ℤ) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by push_cast; ring⟩
  have hb : 1 ≤ (n : ℤ) ∧ Odd (n : ℤ) ∧ 0 ≤ (d : ℤ) ∧ 2 * (d : ℤ) ≤ (n : ℤ) - 1 :=
    ⟨by omega, hoddZ, by omega, by omega⟩
  simp [oddCyclicSpiroCount_def, hb]

@[simp, grind =]
theorem oddCyclicSpiroCount_one_zero : oddCyclicSpiroCount 1 0 = 1 := by
  change oddCyclicSpiroCount (1 : ℕ) (0 : ℕ) = 1
  rw [oddCyclicSpiroCount_natCast odd_one le_rfl]
  have hfilt : (Finset.univ.filter fun σ : Perm (Fin 1) ↦
      (orbitFinset σ ⟨0, zero_lt_one⟩).card = 1 ∧ spiroStat σ = 0) = Finset.univ := by
    refine Finset.filter_true_of_mem fun σ _ ↦ ⟨?_, spiroStat_one σ⟩
    rw [(orbitFinset_eq_singleton_iff σ _).mpr (Subsingleton.elim _ _), Finset.card_singleton]
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]

theorem oddCyclicSpiroCount_eq_zero_of_not_bounds {n d : ℤ}
    (h : ¬(1 ≤ n ∧ Odd n ∧ 0 ≤ d ∧ 2 * d ≤ n - 1)) : oddCyclicSpiroCount n d = 0 := by
  rw [oddCyclicSpiroCount_def, dite_eq_right_iff.mpr fun hb ↦ absurd hb h]

/-! ### 4. Eulerian and first-letter refined Eulerian polynomials -/

/-- Eulerian descent polynomial $A_n(t) = \sum_{\sigma \in \mathfrak{S}_n} t^{\mathrm{des}(\sigma)}$
with $A_0(t) = 1$. -/
noncomputable def descentGenPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ σ : Perm (Fin n), Polynomial.X ^ σ.descentCount

theorem descentGenPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    descentGenPoly R n = ∑ σ : Perm (Fin n), Polynomial.X ^ σ.descentCount := by rfl

@[simp, grind =]
theorem descentGenPoly_zero (R : Type*) [Semiring R] : descentGenPoly R 0 = 1 := by
  simp [descentGenPoly_def, Finset.univ_unique]

@[simp, grind =]
theorem descentGenPoly_one (R : Type*) [Semiring R] : descentGenPoly R 1 = 1 := by
  simp [descentGenPoly_def, Finset.univ_unique]

@[simp, grind =]
theorem coeff_descentGenPoly (R : Type*) [Semiring R] (n d : ℕ) :
    (descentGenPoly R n).coeff d = (eulerianSeq n d : R) := by
  rw [descentGenPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  have hboole : (∑ x : Perm (Fin n), (if d = x.descentCount then (1 : R) else 0)) =
      ((Finset.univ.filter fun x : Perm (Fin n) ↦ x.descentCount = d).card : R) := by
    simp [eq_comm]
  rw [hboole, card_filter_descentCount_eq_eulerianNumber, eulerianSeq_natCast]

theorem descentGenPoly_eq_hirzebruchEulerianPoly (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    descentGenPoly R n = Polynomial.hirzebruchEulerianPoly R n := by
  ext d
  rw [coeff_descentGenPoly, Polynomial.coeff_hirzebruchEulerianPoly_of_pos R hn d,
    eulerianSeq_natCast]

/-- First-letter refined Eulerian polynomial
$A_n^{\langle j \rangle}(t) = \sum_{d=0}^{n-1} A(n, d, j) t^d$. -/
noncomputable def refinedEulerianPoly (R : Type*) [Semiring R] (n j : ℕ) : R[X] :=
  ∑ d ∈ Finset.range n, Polynomial.C (refinedEulerian n d j : R) * Polynomial.X ^ d

theorem refinedEulerianPoly_def (R : Type*) [Semiring R] (n j : ℕ) :
    refinedEulerianPoly R n j =
      ∑ d ∈ Finset.range n, Polynomial.C (refinedEulerian n d j : R) * Polynomial.X ^ d := by rfl

@[simp, grind =]
theorem refinedEulerianPoly_zero_left (R : Type*) [Semiring R] (j : ℕ) :
    refinedEulerianPoly R 0 j = 0 := by simp [refinedEulerianPoly_def]

@[simp, grind =]
theorem coeff_refinedEulerianPoly (R : Type*) [Semiring R] (n j d : ℕ) :
    (refinedEulerianPoly R n j).coeff d = (refinedEulerian n d j : R) := by
  rw [refinedEulerianPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hlt
  · rfl
  · rw [refinedEulerian_eq_zero_of_not_bounds (by omega), Nat.cast_zero]

end Papers.arxiv_2102_08508

end
