module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero-Bas, Daniel Nieves-Roldán,
   "The maximum of the complementary of a semigroup with restricted conditions",
   arXiv:2108.02004 (v1), https://arxiv.org/abs/2108.02004. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Restricted Semigroup Complement $\mathcal{A}$ and Residue Class Partition

Core definitions, decidable membership, basic lower bounds, the classical $\{10, 11\}$
Frobenius threshold $89$, and the partition of natural numbers not divisible by $11$ into
the ten arithmetic progressions $\mathcal{C}_m = \{10m + 11k \mid k \ge 0\}$ ($1 \le m \le 10$)
for Antonio Linero-Bas and Daniel Nieves-Roldán, *The maximum of the complementary of a semigroup
with restricted conditions* (`arXiv:2108.02004v1`).

## Main declarations

- `A`, `NA`: the restricted semigroup subset
  $\mathcal{A} = \{10a + 11b \mid \gcd(a,b) = 1,\, a \ge 1,\, b \ge 2a + 1\} \subseteq \mathbb{N}$
  and its complement $\mathcal{NA} = \mathbb{N} \setminus \mathcal{A}$.
- `residueClass`, `multiplesOfEleven`, `posMultiplesOfEleven`: the ten residue classes
  $\mathcal{C}_m = \{10m + 11k \mid k \ge 0\}$ ($1 \le m \le 10$) and multiples of $11$.
- `restrictedA`: the further-restricted subset with $1 \le a \le a_{\max}$ studied in the
  conclusion remarks.
- `isInA`, `isInA_iff`, `instDecidableMemA`, `instDecidableMemNA`: verified Boolean decision
  procedure for membership in $\mathcal{A}$ and $\mathcal{NA}$.
- `fortyThree_le_of_mem_A`, `eleven_not_mem_A`, `fortyThree_mem_A`: lower bound
  $\min \mathcal{A} = 43$ and explicit verification that $11 \notin \mathcal{A}$.
- `frobenius_ten_eleven_ge_ninety`, `frobenius_ten_eleven_eightyNine`: the unrestricted
  $\{10, 11\}$ Frobenius bound $89$.
- `exists_unique_mod_eleven_residue`, `exists_unique_residueClass_of_ge_hundred`,
  `mem_posMultiplesOfEleven_or_residueClass`: decomposition of numbers not divisible by $11$
  into $\mathcal{C}_1, \dots, \mathcal{C}_{10}$.

## Source correspondence

- Source file `Linero_Bas_Nieves_Roldan_Maximum_of_a_semigroup_complementary.tex`
  (in `arXiv:2108.02004`):
  - Abstract & §1 (lines 64, 73, 195): `A`, `NA`, `mem_A_iff`, `mem_NA_iff`.
  - §1 Frobenius remark (line 82): `frobenius_ten_eleven_ge_ninety`,
    `frobenius_ten_eleven_eightyNine`.
  - §1 & §2 residue classes $\mathcal{C}_m$ (lines 84, 198): `residueClass`, `multiplesOfEleven`,
    `posMultiplesOfEleven`.
  - §2 Fact (lines 199–201): `exists_unique_mod_eleven_residue`,
    `exists_unique_residueClass_of_ge_hundred`, `mem_posMultiplesOfEleven_or_residueClass`.
  - §3 bounded-$a$ restriction (line 547): `restrictedA`.

## Formalization Notes

- Under the paper's definition $\mathcal{A} = \{10a + 11b \mid \gcd(a,b)=1, a \ge 1, b \ge 2a+1\}$,
  every element of $\mathcal{A}$ is at least $43$ (`fortyThree_le_of_mem_A`), so
  $11 \notin \mathcal{A}$ (`eleven_not_mem_A`). The paper's prime list (§2, line 90), line 137,
  Proposition 3(c) (lines 144–145), and Table 1 (line 494) occasionally treat $11$ (and $1, 8$ in
  Table 1, belonging to $\mathrm{Per}(F_4) = \mathcal{A} \cup \{1, 8, 11\}$) as if included.
- In Section 3 (line 547), the paper prints $1 \ge a \ge 10$ (an empty range) instead of the
  intended $1 \le a \le 10$ (`restrictedA 10`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_02004

/-! ### Core sets and residue classes -/

/-- The restricted numerical-semigroup subset
$\mathcal{A} = \{10a + 11b \mid \gcd(a,b) = 1,\, a \ge 1,\, b \ge 2a + 1\} \subseteq \mathbb{N}$. -/
@[expose] def A : Set ℕ :=
  {n | ∃ a b : ℕ, Nat.Coprime a b ∧ 1 ≤ a ∧ 2 * a + 1 ≤ b ∧ n = 10 * a + 11 * b}

/-- The complement $\mathcal{NA} = \mathbb{N} \setminus \mathcal{A}$. -/
@[expose] def NA : Set ℕ :=
  Set.univ \ A

/-- The arithmetic progression $\mathcal{C}_m = \{10m + 11k \mid k \ge 0\}$
for $m \in \mathbb{N}$. -/
@[expose] def residueClass (m : ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, n = 10 * m + 11 * k}

/-- The set of natural-number multiples of $11$. -/
@[expose] def multiplesOfEleven : Set ℕ :=
  {n | ∃ k : ℕ, n = 11 * k}

/-- The set of positive multiples of $11$, $\{11k \mid k \ge 1\}$. -/
@[expose] def posMultiplesOfEleven : Set ℕ :=
  {n | ∃ k : ℕ, 1 ≤ k ∧ n = 11 * k}

/-- The further-restricted subset of $\mathcal{A}$ where $1 \le a \le a_{\max}$. -/
@[expose] def restrictedA (aMax : ℕ) : Set ℕ :=
  {n | ∃ a b : ℕ,
    Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ aMax ∧ 2 * a + 1 ≤ b ∧ n = 10 * a + 11 * b}

/-- Membership characterization for `A`. -/
theorem mem_A_iff (n : ℕ) :
    n ∈ A ↔ ∃ a b : ℕ, Nat.Coprime a b ∧ 1 ≤ a ∧ 2 * a + 1 ≤ b ∧ n = 10 * a + 11 * b :=
  Iff.rfl

/-- Membership characterization for `NA`. -/
@[simp]
theorem mem_NA_iff (n : ℕ) : n ∈ NA ↔ n ∉ A := by
  simp [NA]

/-- Membership characterization for `residueClass`. -/
@[simp]
theorem mem_residueClass_iff (m n : ℕ) : n ∈ residueClass m ↔ ∃ k : ℕ, n = 10 * m + 11 * k :=
  Iff.rfl

/-- Membership characterization for `multiplesOfEleven`. -/
@[simp]
theorem mem_multiplesOfEleven_iff (n : ℕ) : n ∈ multiplesOfEleven ↔ ∃ k : ℕ, n = 11 * k :=
  Iff.rfl

/-- Membership characterization for `posMultiplesOfEleven`. -/
@[simp]
theorem mem_posMultiplesOfEleven_iff (n : ℕ) :
    n ∈ posMultiplesOfEleven ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 11 * k :=
  Iff.rfl

/-- Membership characterization for `restrictedA`. -/
theorem mem_restrictedA_iff (aMax n : ℕ) :
    n ∈ restrictedA aMax ↔
      ∃ a b : ℕ, Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ aMax ∧ 2 * a + 1 ≤ b ∧ n = 10 * a + 11 * b :=
  Iff.rfl

/-- Constructive membership in `A` from an admissible witness pair $(a, b)$. -/
theorem mem_A_of_witness {n a b : ℕ} (hcop : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 2 * a + 1 ≤ b)
    (hn : n = 10 * a + 11 * b) : n ∈ A :=
  ⟨a, b, hcop, ha, hb, hn⟩

/-- Every element of `A` is at least $43 = 10 \cdot 1 + 11 \cdot 3$. -/
theorem fortyThree_le_of_mem_A {n : ℕ} (hn : n ∈ A) : 43 ≤ n := by
  rcases hn with ⟨a, b, _, ha, hb, rfl⟩
  omega

/-- No natural number strictly less than $43$ belongs to `A`. -/
theorem not_mem_A_of_lt_fortyThree {n : ℕ} (hn : n < 43) : n ∉ A := by
  intro hmem
  have hge := fortyThree_le_of_mem_A hmem
  omega

/-- $11$ does not belong to `A`, because any representation $11 = 10a + 11b$ forces $a = 0$. -/
theorem eleven_not_mem_A : 11 ∉ A :=
  not_mem_A_of_lt_fortyThree (by omega)

/-- $43 = 10 \cdot 1 + 11 \cdot 3$ is the smallest element of `A`. -/
theorem fortyThree_mem_A : 43 ∈ A :=
  mem_A_of_witness (a := 1) (b := 3) (by decide) (by omega) (by omega) rfl

/-! ### Verified decision procedure for `A` and `NA` -/

/-- Boolean decision procedure checking whether $n \in \mathcal{A}$ by searching
$1 \le a \le n / 10$ with $11 \mid (n - 10a)$ and $b = (n - 10a) / 11 \ge 2a + 1$ coprime to $a$. -/
@[expose] def isInA (n : ℕ) : Bool :=
  (List.range (n / 10 + 1)).any fun a =>
    let rem := n - 10 * a
    let b := rem / 11
    decide (1 ≤ a ∧ rem % 11 = 0 ∧ 2 * a + 1 ≤ b ∧ Nat.Coprime a b)

/-- Equivalence between the Boolean checker `isInA` and set membership in `A`. -/
theorem isInA_iff (n : ℕ) : isInA n = true ↔ n ∈ A := by
  unfold isInA
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, haRng, hcond⟩
    rw [List.mem_range] at haRng
    simp only [decide_eq_true_eq] at hcond
    rcases hcond with ⟨ha1, hmod, hb, hcop⟩
    refine ⟨a, (n - 10 * a) / 11, hcop, ha1, hb, ?_⟩
    have hle : 10 * a ≤ n := by
      have h1 : a ≤ n / 10 := Nat.lt_succ_iff.mp haRng
      have := Nat.mul_le_mul_left 10 h1
      exact le_trans this (Nat.mul_div_le n 10)
    omega
  · rintro ⟨a, b, hcop, ha1, hb, rfl⟩
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    simp only [decide_eq_true_eq]
    have hrem : 10 * a + 11 * b - 10 * a = 11 * b := by omega
    rw [hrem]
    refine ⟨ha1, by omega, ?_, ?_⟩
    · have hdiv : 11 * b / 11 = b := by omega
      rw [hdiv]
      exact hb
    · have hdiv : 11 * b / 11 = b := by omega
      rw [hdiv]
      exact hcop

/-- Decidable membership in `A`. -/
instance instDecidableMemA : DecidablePred (· ∈ A) := fun n =>
  decidable_of_iff (isInA n = true) (isInA_iff n)

/-- Decidable membership in `NA`. -/
instance instDecidableMemNA : DecidablePred (· ∈ NA) := fun n =>
  decidable_of_iff (n ∉ A) (mem_NA_iff n).symm

/-! ### Classical Frobenius bound for $\{10, 11\}$ -/

/-- Every integer $n \ge 90$ is representable as $10a + 11b$ with $a, b \in \mathbb{N}$
(the unrestricted Frobenius threshold $10 \cdot 11 - 10 - 11 = 89$). -/
theorem frobenius_ten_eleven_ge_ninety {n : ℕ} (hn : 90 ≤ n) :
    ∃ a b : ℕ, n = 10 * a + 11 * b := by
  refine ⟨(10 * n) % 11, (n - 10 * ((10 * n) % 11)) / 11, ?_⟩
  omega

/-- $89$ cannot be represented as $10a + 11b$ with $a, b \in \mathbb{N}$. -/
theorem frobenius_ten_eleven_eightyNine :
    ¬ ∃ a b : ℕ, 89 = 10 * a + 11 * b := by
  rintro ⟨a, b, h⟩
  omega

/-! ### Residue-class partition modulo $11$ -/

/-- Every natural number $N$ not divisible by $11$ satisfies $11 \mid (N + m)$ (equivalently
$N \equiv 10m \pmod{11}$) for a unique $m \in \{1, \dots, 10\}$. -/
theorem exists_unique_mod_eleven_residue {N : ℕ} (hN : ¬ 11 ∣ N) :
    ∃! m : ℕ, m ∈ Finset.Icc 1 10 ∧ 11 ∣ (N + m) := by
  have hmod : N % 11 ≠ 0 := fun h => hN (Nat.dvd_of_mod_eq_zero h)
  refine ⟨11 - N % 11, ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩
  rintro m ⟨hm, hdvd⟩
  rw [Finset.mem_Icc] at hm
  omega

/-- Every natural number $N \ge 100$ not divisible by $11$ belongs to the residue class
$\mathcal{C}_m = \{10m + 11k \mid k \ge 0\}$ for a unique $m \in \{1, \dots, 10\}$. -/
theorem exists_unique_residueClass_of_ge_hundred {N : ℕ} (hN100 : 100 ≤ N) (hN11 : ¬ 11 ∣ N) :
    ∃! m : ℕ, m ∈ Finset.Icc 1 10 ∧ N ∈ residueClass m := by
  rcases exists_unique_mod_eleven_residue hN11 with ⟨m, ⟨hm, hdvd⟩, huniq⟩
  rw [Finset.mem_Icc] at hm
  refine ⟨m, ⟨Finset.mem_Icc.mpr hm, ⟨(N - 10 * m) / 11, by omega⟩⟩, ?_⟩
  rintro m' ⟨hm', k', hk'⟩
  apply huniq
  refine ⟨hm', ?_⟩
  omega

/-- Every natural number $N \ge 100$ belongs either to `posMultiplesOfEleven` or to `residueClass m`
for some $m \in \{1, \dots, 10\}$. -/
theorem mem_posMultiplesOfEleven_or_residueClass {N : ℕ} (hN100 : 100 ≤ N) :
    N ∈ posMultiplesOfEleven ∨ ∃ m ∈ Finset.Icc 1 10, N ∈ residueClass m := by
  by_cases h11 : 11 ∣ N
  · left
    rcases h11 with ⟨k, rfl⟩
    exact ⟨k, by omega, rfl⟩
  · right
    rcases exists_unique_residueClass_of_ge_hundred hN100 h11 with ⟨m, hm, _⟩
    exact ⟨m, hm⟩

end Papers.arxiv_2108_02004
