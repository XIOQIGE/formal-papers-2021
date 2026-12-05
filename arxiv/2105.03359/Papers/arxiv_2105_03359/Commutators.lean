module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.NonUnital
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.CharP.Lemmas

/-!
# Left-Normed Commutators, Siderov's Identity, and `NonUnitalFreeAlgebra`–`FreeAlgebra` Bridge

This module establishes the foundational commutator identities, finite-field Siderov identity,
and `NonUnitalFreeAlgebra`–`FreeAlgebra` embedding bridge for polynomial superidentities of
upper-triangular matrix algebras over finite fields, under standard Lean axioms:

1. **Left-normed commutators and iterated commutators**: `lieBracket`, `commutatorList`,
   `iterCommutator`, `iterCommutatorSeq`, `nuPow`, the Leibniz product expansion
   `iterCommutator_mul`, the unital power-commutator expansion `mul_pow_eq_sum_iterCommutator`, and
   Siderov's finite-field identity `iterCommutator_card` (together with its non-unital counterpart
   `iterCommutator_card_nonUnital`).
2. **Bridge between `NonUnitalFreeAlgebra` and `FreeAlgebra`**: the injective non-unital algebra
   embedding `toFreeAlgebra`, its linear retraction `fromFreeAlgebra`, characterization of its
   range via vanishing empty-word coefficient `wordCoeff _ 1 = 0`, evaluation compatibility, and
   monomial constructors `mulOpt`, `yPrefixPoly`, and `optFactor` with constant-term vanishing
   `wordCoeff_one_eq_zero_of_sum_pos`.

## Main declarations

- `Papers.arxiv_2105_03359.lieBracket`, `Papers.arxiv_2105_03359.commutatorList`,
  `Papers.arxiv_2105_03359.iterCommutator`, `Papers.arxiv_2105_03359.iterCommutatorSeq`,
  `Papers.arxiv_2105_03359.nuPow`, `Papers.arxiv_2105_03359.iterCommutator_mul`,
  `Papers.arxiv_2105_03359.mul_pow_eq_sum_iterCommutator`,
  `Papers.arxiv_2105_03359.iterCommutator_card`,
  `Papers.arxiv_2105_03359.iterCommutator_card_nonUnital`
- `Papers.arxiv_2105_03359.mulOpt`, `Papers.arxiv_2105_03359.toFreeAlgebra`,
  `Papers.arxiv_2105_03359.fromFreeAlgebra`, `Papers.arxiv_2105_03359.range_toFreeAlgebra`,
  `Papers.arxiv_2105_03359.yPrefixPoly`, `Papers.arxiv_2105_03359.optFactor`,
  `Papers.arxiv_2105_03359.wordCoeff_one_eq_zero_of_sum_pos`,
  `Papers.arxiv_2105_03359.wordCoeff_one_eq_zero_of_factors_sum_pos`

## Source correspondence

- Lemmas 1.1 and 1.5 of `artigoversaofinalarkiv.tex`:
  `iterCommutator_mul`, `iterCommutator_card`, `iterCommutator_card_nonUnital`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. Commutators, iterated commutators, and nonempty powers -/

section Commutators

variable {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]

/-- Left-normed Lie bracket $[a, b] = a b - b a$ in any non-unital ring `A`. -/
def lieBracket (a b : A) : A := a * b - b * a

/-- Definitional formula for `lieBracket`. -/
theorem lieBracket_def (a b : A) : lieBracket a b = a * b - b * a := rfl

@[simp, grind =]
theorem lieBracket_self (a : A) : lieBracket a a = 0 := sub_self (a * a)

@[simp, grind =]
theorem lieBracket_zero_left (b : A) : lieBracket (0 : A) b = 0 := by
  simp [lieBracket_def]

@[simp, grind =]
theorem lieBracket_zero_right (a : A) : lieBracket a (0 : A) = 0 := by
  simp [lieBracket_def]

/-- Left additivity of `lieBracket`. -/
theorem lieBracket_add_left (a₁ a₂ b : A) :
    lieBracket (a₁ + a₂) b = lieBracket a₁ b + lieBracket a₂ b := by
  simp only [lieBracket_def, add_mul, mul_add]
  abel

/-- Right additivity of `lieBracket`. -/
theorem lieBracket_add_right (a b₁ b₂ : A) :
    lieBracket a (b₁ + b₂) = lieBracket a b₁ + lieBracket a b₂ := by
  simp only [lieBracket_def, add_mul, mul_add]
  abel

/-- Left negation of `lieBracket`. -/
@[simp]
theorem lieBracket_neg_left (a b : A) : lieBracket (-a) b = -lieBracket a b := by
  simp only [lieBracket_def, neg_mul, mul_neg]
  abel

/-- Right negation of `lieBracket`. -/
@[simp]
theorem lieBracket_neg_right (a b : A) : lieBracket a (-b) = -lieBracket a b := by
  simp only [lieBracket_def, neg_mul, mul_neg]
  abel

/-- Left subtraction of `lieBracket`. -/
theorem lieBracket_sub_left (a₁ a₂ b : A) :
    lieBracket (a₁ - a₂) b = lieBracket a₁ b - lieBracket a₂ b := by
  simp only [lieBracket_def, sub_mul, mul_sub]
  abel

/-- Right subtraction of `lieBracket`. -/
theorem lieBracket_sub_right (a b₁ b₂ : A) :
    lieBracket a (b₁ - b₂) = lieBracket a b₁ - lieBracket a b₂ := by
  simp only [lieBracket_def, sub_mul, mul_sub]
  abel

/-- Antisymmetry of `lieBracket`. -/
theorem lieBracket_anticomm (a b : A) : lieBracket a b = -lieBracket b a := by
  simp only [lieBracket_def]
  abel

/-- Left scalar linearity of `lieBracket`. -/
theorem lieBracket_smul_left {R : Type*} [CommRing R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (r : R) (a b : A) :
    lieBracket (r • a) b = r • lieBracket a b := by
  simp only [lieBracket_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Right scalar linearity of `lieBracket`. -/
theorem lieBracket_smul_right {R : Type*} [CommRing R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (r : R) (a b : A) :
    lieBracket a (r • b) = r • lieBracket a b := by
  simp only [lieBracket_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Derivation (Leibniz) rule on the left factor: $[u v, w] = u [v, w] + [u, w] v$. -/
theorem lieBracket_mul_left (u v w : A) :
    lieBracket (u * v) w = u * lieBracket v w + lieBracket u w * v := by
  simp only [lieBracket_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Jacobi identity in left-normed form: $[[a, b], c] = [[a, c], b] + [a, [b, c]]$. -/
theorem lieBracket_jacobi (a b c : A) :
    lieBracket (lieBracket a b) c =
      lieBracket (lieBracket a c) b + lieBracket a (lieBracket b c) := by
  simp only [lieBracket_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Homomorphism compatibility for `lieBracket`. -/
@[simp, grind =]
theorem map_lieBracket {R : Type*} [CommSemiring R] [Module R A] [Module R B]
    (φ : A →ₙₐ[R] B) (a b : A) :
    φ (lieBracket a b) = lieBracket (φ a) (φ b) := by
  simp [lieBracket_def]

/-- Unital `AlgHom` compatibility for `lieBracket`. -/
@[simp]
theorem map_lieBracket_algHom {R C D : Type*} [CommSemiring R] [Ring C] [Ring D]
    [Algebra R C] [Algebra R D] (φ : C →ₐ[R] D) (a b : C) :
    φ (lieBracket a b) = lieBracket (φ a) (φ b) :=
  map_lieBracket φ.toNonUnitalAlgHom a b

/-- Left-normed commutator $[a_1, a_2, \ldots, a_n]$ of a list of elements in `A`
(`0` on `[]`, `u` on `[u]`, and `l.foldl lieBracket u` on `u :: l`). -/
def commutatorList : List A → A
  | [] => 0
  | u :: l => l.foldl lieBracket u

/-- Definitional formula for `commutatorList` on a nonempty list. -/
theorem commutatorList_cons_def (u : A) (l : List A) :
    commutatorList (u :: l) = l.foldl lieBracket u := rfl

@[simp, grind =]
theorem commutatorList_nil : commutatorList ([] : List A) = 0 := rfl

@[simp, grind =]
theorem commutatorList_singleton (u : A) : commutatorList [u] = u := rfl

@[simp, grind =]
theorem commutatorList_pair (u v : A) : commutatorList [u, v] = lieBracket u v := rfl

/-- Appending a single element to a nonempty list brackets on the right. -/
theorem commutatorList_append_singleton (u : A) (l : List A) (w : A) :
    commutatorList (u :: l ++ [w]) = lieBracket (commutatorList (u :: l)) w := by
  simp [commutatorList, List.foldl_append]

@[simp, grind =]
theorem map_commutatorList {R : Type*} [CommSemiring R] [Module R A] [Module R B]
    (φ : A →ₙₐ[R] B) (l : List A) :
    φ (commutatorList l) = commutatorList (l.map φ) := by
  cases l with
  | nil => simp
  | cons u l =>
    simp only [commutatorList, List.map_cons]
    induction l generalizing u with
    | nil => rfl
    | cons v tl ih => simp [ih]

/-- Iterated left-normed commutator $[u, v^{(r)}] = [u, \underbrace{v, \ldots, v}_{r}]$
with $[u, v^{(0)}] = u$ and $[u, v^{(r+1)}] = [[u, v^{(r)}], v]$. -/
def iterCommutator (u v : A) : ℕ → A
  | 0 => u
  | r + 1 => lieBracket (iterCommutator u v r) v

@[simp, grind =]
theorem iterCommutator_zero (u v : A) : iterCommutator u v 0 = u := rfl

@[simp, grind =]
theorem iterCommutator_succ (u v : A) (r : ℕ) :
    iterCommutator u v (r + 1) = lieBracket (iterCommutator u v r) v := rfl

@[simp, grind =]
theorem iterCommutator_one (u v : A) : iterCommutator u v 1 = lieBracket u v := rfl

@[simp]
theorem iterCommutator_zero_left (v : A) (r : ℕ) : iterCommutator (0 : A) v r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [ih]

/-- Left additivity of `iterCommutator`. -/
theorem iterCommutator_add_left (u₁ u₂ v : A) (r : ℕ) :
    iterCommutator (u₁ + u₂) v r = iterCommutator u₁ v r + iterCommutator u₂ v r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterCommutator_succ, ih, lieBracket_add_left, ← iterCommutator_succ,
      ← iterCommutator_succ]

/-- Left negation linearity of `iterCommutator`. -/
theorem iterCommutator_neg_left (u v : A) (r : ℕ) :
    iterCommutator (-u) v r = -iterCommutator u v r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterCommutator_succ, ih, lieBracket_neg_left, ← iterCommutator_succ]

/-- Left subtraction linearity of `iterCommutator`. -/
theorem iterCommutator_sub_left (u₁ u₂ v : A) (r : ℕ) :
    iterCommutator (u₁ - u₂) v r = iterCommutator u₁ v r - iterCommutator u₂ v r := by
  rw [sub_eq_add_neg, iterCommutator_add_left, iterCommutator_neg_left, ← sub_eq_add_neg]

/-- Left scalar linearity of `iterCommutator`. -/
theorem iterCommutator_smul_left {R : Type*} [CommRing R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (c : R) (u v : A) (r : ℕ) :
    iterCommutator (c • u) v r = c • iterCommutator u v r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterCommutator_succ, ih, lieBracket_smul_left, ← iterCommutator_succ]

/-- Composition law $[u, v^{(r+s)}] = [[u, v^{(r)}], v^{(s)}]$ for `iterCommutator`. -/
theorem iterCommutator_add (u v : A) (r s : ℕ) :
    iterCommutator u v (r + s) = iterCommutator (iterCommutator u v r) v s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Nat.add_succ, iterCommutator_succ, ih, iterCommutator_succ]

@[simp, grind =]
theorem map_iterCommutator {R : Type*} [CommSemiring R] [Module R A] [Module R B]
    (φ : A →ₙₐ[R] B) (u v : A) (r : ℕ) :
    φ (iterCommutator u v r) = iterCommutator (φ u) (φ v) r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [ih]

/-- Unital `AlgHom` compatibility for `iterCommutator`. -/
@[simp]
theorem map_iterCommutator_algHom {R C D : Type*} [CommSemiring R] [Ring C] [Ring D]
    [Algebra R C] [Algebra R D] (φ : C →ₐ[R] D) (u v : C) (r : ℕ) :
    φ (iterCommutator u v r) = iterCommutator (φ u) (φ v) r :=
  map_iterCommutator φ.toNonUnitalAlgHom u v r

/-- Sequential iterated commutator $[u, v_1^{(s_1)}, \ldots, v_n^{(s_n)}]$ obtained by folding
`iterCommutator` along a list of `(element, multiplicity)` pairs. -/
def iterCommutatorSeq (u : A) (l : List (A × ℕ)) : A :=
  l.foldl (fun acc p ↦ iterCommutator acc p.1 p.2) u

/-- Definitional formula for `iterCommutatorSeq`. -/
theorem iterCommutatorSeq_def (u : A) (l : List (A × ℕ)) :
    iterCommutatorSeq u l = l.foldl (fun acc p ↦ iterCommutator acc p.1 p.2) u := rfl

@[simp, grind =]
theorem iterCommutatorSeq_nil (u : A) : iterCommutatorSeq u [] = u := rfl

@[simp, grind =]
theorem iterCommutatorSeq_cons (u : A) (p : A × ℕ) (l : List (A × ℕ)) :
    iterCommutatorSeq u (p :: l) = iterCommutatorSeq (iterCommutator u p.1 p.2) l := rfl

@[simp]
theorem iterCommutatorSeq_append (u : A) (l₁ l₂ : List (A × ℕ)) :
    iterCommutatorSeq u (l₁ ++ l₂) = iterCommutatorSeq (iterCommutatorSeq u l₁) l₂ := by
  simp [iterCommutatorSeq, List.foldl_append]

@[simp]
theorem iterCommutatorSeq_zero_left (l : List (A × ℕ)) : iterCommutatorSeq (0 : A) l = 0 := by
  induction l with
  | nil => rfl
  | cons p tl ih => simp [ih]

/-- Left additivity of `iterCommutatorSeq`. -/
theorem iterCommutatorSeq_add_left (u₁ u₂ : A) (l : List (A × ℕ)) :
    iterCommutatorSeq (u₁ + u₂) l = iterCommutatorSeq u₁ l + iterCommutatorSeq u₂ l := by
  induction l generalizing u₁ u₂ with
  | nil => rfl
  | cons p tl ih => simp [iterCommutator_add_left, ih]

/-- Left scalar linearity of `iterCommutatorSeq`. -/
theorem iterCommutatorSeq_smul_left {R : Type*} [CommRing R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (c : R) (u : A) (l : List (A × ℕ)) :
    iterCommutatorSeq (c • u) l = c • iterCommutatorSeq u l := by
  induction l generalizing u with
  | nil => rfl
  | cons p tl ih => simp [iterCommutator_smul_left, ih]

@[simp, grind =]
theorem map_iterCommutatorSeq {R : Type*} [CommSemiring R] [Module R A] [Module R B]
    (φ : A →ₙₐ[R] B) (u : A) (l : List (A × ℕ)) :
    φ (iterCommutatorSeq u l) = iterCommutatorSeq (φ u) (l.map fun p ↦ (φ p.1, p.2)) := by
  induction l generalizing u with
  | nil => rfl
  | cons p tl ih => simp [ih]

/-- Unital `AlgHom` compatibility for `iterCommutatorSeq`. -/
@[simp]
theorem map_iterCommutatorSeq_algHom {R C D : Type*} [CommSemiring R] [Ring C] [Ring D]
    [Algebra R C] [Algebra R D] (φ : C →ₐ[R] D) (u : C) (l : List (C × ℕ)) :
    φ (iterCommutatorSeq u l) = iterCommutatorSeq (φ u) (l.map fun p ↦ (φ p.1, p.2)) :=
  map_iterCommutatorSeq φ.toNonUnitalAlgHom u l

private theorem pascal_sum_helper {M : Type*} [AddCommGroup M] (r : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range (r + 1), r.choose i • f i) +
        (∑ i ∈ Finset.range (r + 1), r.choose i • f (i + 1)) =
      ∑ i ∈ Finset.range (r + 2), (r + 1).choose i • f i := by
  rw [Finset.sum_range_succ' (fun i ↦ r.choose i • f i) r,
    Finset.sum_range_succ (fun i ↦ r.choose i • f (i + 1)) r,
    Finset.sum_range_succ (fun i ↦ (r + 1).choose i • f i) (r + 1),
    Finset.sum_range_succ' (fun i ↦ (r + 1).choose i • f i) r]
  simp only [Nat.choose_zero_right, Nat.choose_self, one_smul]
  have hcomb : (∑ x ∈ Finset.range r, r.choose (x + 1) • f (x + 1)) +
        ∑ x ∈ Finset.range r, r.choose x • f (x + 1) =
      ∑ x ∈ Finset.range r, (r + 1).choose (x + 1) • f (x + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← add_nsmul, add_comm (r.choose (x + 1)), ← Nat.choose_succ_succ]
  calc (∑ k ∈ Finset.range r, r.choose (k + 1) • f (k + 1)) + f 0 +
          ((∑ x ∈ Finset.range r, r.choose x • f (x + 1)) + f (r + 1))
      = ((∑ x ∈ Finset.range r, r.choose (x + 1) • f (x + 1)) +
          ∑ x ∈ Finset.range r, r.choose x • f (x + 1)) + f 0 + f (r + 1) := by abel
    _ = (∑ x ∈ Finset.range r, (r + 1).choose (x + 1) • f (x + 1)) + f 0 + f (r + 1) := by
        rw [hcomb]

/-- Leibniz binomial formula for the iterated commutator of a product:
$[u v, w^{(r)}] = \sum_{i=0}^r \binom{r}{i} [u, w^{(i)}] [v, w^{(r-i)}]$. -/
theorem iterCommutator_mul (u v w : A) (r : ℕ) :
    iterCommutator (u * v) w r =
      ∑ i ∈ Finset.range (r + 1),
        r.choose i • (iterCommutator u w i * iterCommutator v w (r - i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterCommutator_succ, ih]
    have hsum_brk : ∀ (s : Finset ℕ) (g : ℕ → A),
        lieBracket (∑ i ∈ s, g i) w = ∑ i ∈ s, lieBracket (g i) w := fun s g ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, lieBracket_add_left, ihs, Finset.sum_insert ha]
    have hnsmul_brk : ∀ (n : ℕ) (x : A), lieBracket (n • x) w = n • lieBracket x w := fun n x ↦ by
      induction n with
      | zero => simp
      | succ n ihn => rw [succ_nsmul, lieBracket_add_left, ihn, succ_nsmul]
    rw [hsum_brk]
    let f : ℕ → A := fun i ↦ iterCommutator u w i * iterCommutator v w (r + 1 - i)
    have hstep : ∑ i ∈ Finset.range (r + 1),
          lieBracket (r.choose i • (iterCommutator u w i * iterCommutator v w (r - i))) w =
        (∑ i ∈ Finset.range (r + 1), r.choose i • f i) +
        (∑ i ∈ Finset.range (r + 1), r.choose i • f (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : r + 1 - i = r - i + 1 := by omega
      have hsub2 : r + 1 - (i + 1) = r - i := Nat.succ_sub_succ_eq_sub r i
      rw [hnsmul_brk, lieBracket_mul_left, ← iterCommutator_succ, ← iterCommutator_succ, nsmul_add]
      simp [f, hsub, hsub2]
    rw [hstep, pascal_sum_helper]

end Commutators

section NonemptyPowAndSiderov

/-- Nonempty-product power `nuPow a k` in any non-unital semiring: `0` for `k = 0`, and $a^k$ for
`k ≥ 1`. -/
def nuPow {S : Type*} [NonUnitalSemiring S] (a : S) : ℕ → S
  | 0 => 0
  | 1 => a
  | n + 2 => nuPow a (n + 1) * a

@[simp, grind =]
theorem nuPow_zero {S : Type*} [NonUnitalSemiring S] (a : S) : nuPow a 0 = 0 := rfl

@[simp, grind =]
theorem nuPow_one {S : Type*} [NonUnitalSemiring S] (a : S) : nuPow a 1 = a := rfl

@[simp, grind =]
theorem nuPow_succ_succ {S : Type*} [NonUnitalSemiring S] (a : S) (n : ℕ) :
    nuPow a (n + 2) = nuPow a (n + 1) * a := rfl

/-- Right multiplication rule `nuPow a k * a = nuPow a (k + 1)` for `1 ≤ k`. -/
theorem nuPow_mul_right {S : Type*} [NonUnitalSemiring S] (a : S) {k : ℕ} (hk : 1 ≤ k) :
    nuPow a k * a = nuPow a (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Addition law `nuPow a (m + n) = nuPow a m * nuPow a n` for `1 ≤ m` and `1 ≤ n`. -/
theorem nuPow_add {S : Type*} [NonUnitalSemiring S] (a : S) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nuPow a (m + n) = nuPow a m * nuPow a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp [nuPow_mul_right a hm]
  | succ k ih =>
    have h1 : 1 ≤ k + 1 := by omega
    have hmk : 1 ≤ m + (k + 1) := by omega
    rw [show m + (k + 1 + 1) = (m + (k + 1)) + 1 by omega, ← nuPow_mul_right a hmk,
      ih h1, mul_assoc, nuPow_mul_right a h1]

@[simp, grind =]
theorem nuPow_eq_pow {R : Type*} [Semiring R] (a : R) {k : ℕ} (hk : 1 ≤ k) :
    nuPow a k = a ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nuPow_succ_succ, ih (by omega), ← pow_succ]

@[simp, grind =]
theorem map_nuPow {R A B : Type*} [CommSemiring R] [NonUnitalSemiring A] [NonUnitalSemiring B]
    [Module R A] [Module R B] (φ : A →ₙₐ[R] B) (a : A) (k : ℕ) :
    φ (nuPow a k) = nuPow (φ a) k := by
  rcases k with _ | k
  · simp
  · induction k with
    | zero => simp
    | succ k ih => rw [nuPow_succ_succ, map_mul, ih, nuPow_succ_succ]

private theorem nsmul_mul_left_assoc {M : Type*} [NonUnitalSemiring M] (n : ℕ) (a b : M) :
    (n • a) * b = n • (a * b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_mul, ih, succ_nsmul]

/-- Unital power-commutator identity:
$u v^r = \sum_{i=0}^r \binom{r}{i} v^i [u, v^{(r-i)}]$ for all $u, v$ in a ring `A`. -/
theorem mul_pow_eq_sum_iterCommutator {A : Type*} [Ring A] (u v : A) (r : ℕ) :
    u * v ^ r =
      ∑ i ∈ Finset.range (r + 1), r.choose i • (v ^ i * iterCommutator u v (r - i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
    let f : ℕ → A := fun i ↦ v ^ i * iterCommutator u v (r + 1 - i)
    have hstep : ∑ i ∈ Finset.range (r + 1),
          r.choose i • (v ^ i * iterCommutator u v (r - i)) * v =
        (∑ i ∈ Finset.range (r + 1), r.choose i • f i) +
        (∑ i ∈ Finset.range (r + 1), r.choose i • f (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : r + 1 - i = r - i + 1 := by omega
      have hsub2 : r + 1 - (i + 1) = r - i := Nat.succ_sub_succ_eq_sub r i
      have huv : iterCommutator u v (r - i) * v =
          iterCommutator u v (r - i + 1) + v * iterCommutator u v (r - i) := by
        simp [iterCommutator_succ, lieBracket_def]
      rw [nsmul_mul_left_assoc, mul_assoc, huv, mul_add, ← mul_assoc, ← pow_succ, nsmul_add]
      simp [f, hsub, hsub2]
    rw [hstep, pascal_sum_helper]

private theorem choose_card_nsmul_eq_zero (F : Type*) [Field F] [Fintype F]
    {M : Type*} [AddCommGroup M] [Module F M] {i : ℕ}
    (hi0 : 0 < i) (hiq : i < Fintype.card F) (m : M) :
    (Fintype.card F).choose i • m = 0 := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
  have hdvd : p ∣ (Fintype.card F).choose i := by
    rw [hcard]
    exact hp.dvd_choose_pow hi0.ne' (hcard ▸ hiq).ne
  have hcast : (((Fintype.card F).choose i : ℕ) : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).mpr hdvd
  rw [← Nat.cast_smul_eq_nsmul F, hcast, zero_smul]

/-- Siderov's identity over a finite field `F` of cardinality $q$:
$[u, v^{(q)}] = [u, v^q]$ in any unital associative `F`-algebra `A`. -/
theorem iterCommutator_card {F A : Type*} [Field F] [Fintype F] [Ring A] [Algebra F A]
    (u v : A) :
    iterCommutator u v (Fintype.card F) = lieBracket u (v ^ Fintype.card F) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hexp := mul_pow_eq_sum_iterCommutator u v q
  have hq_eq : q = q - 1 + 1 := (Nat.sub_add_cancel hq.le).symm
  rw [Finset.sum_range_succ, hq_eq, Finset.sum_range_succ' _ (q - 1), ← hq_eq] at hexp
  have hmid : ∑ k ∈ Finset.range (q - 1),
      q.choose (k + 1) • (v ^ (k + 1) * iterCommutator u v (q - (k + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k + 1 < q := by
      have := Finset.mem_range.mp hk
      omega
    exact choose_card_nsmul_eq_zero F (Nat.succ_pos k) hklt _
  rw [hmid, zero_add] at hexp
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero,
    one_mul, one_smul, iterCommutator_zero] at hexp
  rw [lieBracket_def, hexp, add_sub_cancel_right]

private theorem mul_nuPow_eq_sum_iterCommutator_aux {A : Type*} [NonUnitalRing A] (u v : A) :
    ∀ {r : ℕ}, 1 ≤ r →
      u * nuPow v r = iterCommutator u v r + nuPow v r * u +
        ∑ i ∈ Finset.Ioo 0 r, r.choose i • (nuPow v i * iterCommutator u v (r - i)) := by
  intro r hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
    simp [nuPow_one, lieBracket_def]
    rfl
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [nuPow_succ_succ, ← mul_assoc, ih hm1, add_mul, add_mul, Finset.sum_mul]
    have h1 : iterCommutator u v (m + 1) * v =
        iterCommutator u v (m + 2) + v * iterCommutator u v (m + 1) := by
      simp [iterCommutator_succ, lieBracket_def]
    have h2 : nuPow v (m + 1) * u * v =
        nuPow v (m + 1) * iterCommutator u v 1 + nuPow v (m + 2) * u := by
      rw [iterCommutator_one, lieBracket_def, mul_sub, ← mul_assoc, ← mul_assoc, nuPow_succ_succ,
        sub_add_cancel]
    let g : ℕ → A := fun i ↦ nuPow v i * iterCommutator u v (m + 2 - i)
    have hsum : ∑ i ∈ Finset.Ioo 0 (m + 1),
          (m + 1).choose i • (nuPow v i * iterCommutator u v (m + 1 - i)) * v =
        (∑ i ∈ Finset.Ioo 0 (m + 1), (m + 1).choose i • g i) +
        (∑ i ∈ Finset.Ioo 0 (m + 1), (m + 1).choose i • g (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi0, _⟩ := Finset.mem_Ioo.mp hi
      have hsub : m + 2 - i = m + 1 - i + 1 := by omega
      have hsub2 : m + 2 - (i + 1) = m + 1 - i := Nat.succ_sub_succ_eq_sub (m + 1) i
      have huv : iterCommutator u v (m + 1 - i) * v =
          iterCommutator u v (m + 1 - i + 1) + v * iterCommutator u v (m + 1 - i) := by
        simp [iterCommutator_succ, lieBracket_def]
      rw [nsmul_mul_left_assoc, mul_assoc, huv, mul_add, ← mul_assoc, nuPow_mul_right v hi0,
        nsmul_add]
      simp [g, hsub, hsub2]
    have hIOO1 : Finset.Ioo 0 (m + 2) = Finset.Ico 1 (m + 2) := rfl
    have hIOO0 : Finset.Ioo 0 (m + 1) = Finset.Ico 1 (m + 1) := rfl
    rw [h1, h2, hsum, hIOO1, hIOO0]
    have hA : (∑ i ∈ Finset.Ico 1 (m + 1), (m + 1).choose i • g i) + g (m + 1) =
        ∑ i ∈ Finset.Ico 1 (m + 2), (m + 1).choose i • g i := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      simp [Nat.choose_self]
    have hB : g 1 + (∑ i ∈ Finset.Ico 1 (m + 1), (m + 1).choose i • g (i + 1)) =
        ∑ i ∈ Finset.Ico 1 (m + 2), (m + 1).choose (i - 1) • g i := by
      have hbij : ∑ i ∈ Finset.Ico 1 (m + 1), (m + 1).choose i • g (i + 1) =
          ∑ j ∈ Finset.Ico 2 (m + 2), (m + 1).choose (j - 1) • g j := by
        refine Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ by simp only [Finset.mem_Ico] at hi ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_Ico] at hj ⊢; omega,
            by simp only [Finset.mem_Ico] at hj; omega⟩)
          (fun i _ ↦ by simp)
      rw [hbij, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2)
        (fun i ↦ (m + 1).choose (i - 1) • g i)]
      simp
    have hcomb : (∑ i ∈ Finset.Ico 1 (m + 2), (m + 1).choose i • g i) +
          (∑ i ∈ Finset.Ico 1 (m + 2), (m + 1).choose (i - 1) • g i) =
        ∑ i ∈ Finset.Ico 1 (m + 2), (m + 2).choose i • g i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      rw [Nat.add_sub_cancel, ← add_nsmul, add_comm ((m + 1).choose (k + 1)),
        ← Nat.choose_succ_succ]
    have hg1 : g 1 = v * iterCommutator u v (m + 1) := by
      simp [g, nuPow_one, show m + 2 - 1 = m + 1 by omega]
    have hgm : g (m + 1) = nuPow v (m + 1) * iterCommutator u v 1 := by
      simp [g, show m + 2 - (m + 1) = 1 by omega]
    calc (iterCommutator u v (m + 2) + v * iterCommutator u v (m + 1)) +
          (nuPow v (m + 1) * iterCommutator u v 1 + nuPow v (m + 2) * u) +
          ((∑ i ∈ Finset.Ico 1 (m + 1), (m + 1).choose i • g i) +
            ∑ i ∈ Finset.Ico 1 (m + 1), (m + 1).choose i • g (i + 1))
        = iterCommutator u v (m + 2) + nuPow v (m + 2) * u +
            (((∑ i ∈ Finset.Ico 1 (m + 1), (m + 1).choose i • g i) + g (m + 1)) +
              (g 1 + ∑ i ∈ Finset.Ico 1 (m + 1), (m + 1).choose i • g (i + 1))) := by
            rw [hg1, hgm]; abel
      _ = iterCommutator u v (m + 1 + 1) + nuPow v (m + 1 + 1) * u +
            ∑ i ∈ Finset.Ico 1 (m + 2), (m + 1 + 1).choose i • g i := by
            rw [hA, hB, hcomb]

/-- Non-unital Siderov identity over a finite field `F` of cardinality $q$:
$[u, v^{(q)}] = [u, v^q]$ in any non-unital `F`-algebra `A`, where $v^q$ is `nuPow v q`. -/
theorem iterCommutator_card_nonUnital {F A : Type*} [Field F] [Fintype F]
    [NonUnitalRing A] [Module F A] (u v : A) :
    iterCommutator u v (Fintype.card F) = lieBracket u (nuPow v (Fintype.card F)) := by
  let q := Fintype.card F
  have hq : 1 ≤ q := Nat.one_le_of_lt Fintype.one_lt_card
  have hexp := mul_nuPow_eq_sum_iterCommutator_aux u v hq
  have hmid : ∑ i ∈ Finset.Ioo 0 q, q.choose i • (nuPow v i * iterCommutator u v (q - i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hi0, hiq⟩ := Finset.mem_Ioo.mp hi
    exact choose_card_nsmul_eq_zero F hi0 hiq _
  rw [hmid, add_zero] at hexp
  rw [lieBracket_def, hexp, add_sub_cancel_right]

end NonemptyPowAndSiderov

/-! ### 2. Bridge between `NonUnitalFreeAlgebra` and `FreeAlgebra` + monomial products -/

section FreeAlgebraBridge

/-- Formal optional multiplication in a non-unital semiring `A`, where `none` represents the
empty product $1$ and `some x` represents $x \in A$. -/
def mulOpt {A : Type*} [NonUnitalSemiring A] : Option A → Option A → Option A
  | none, b => b
  | a, none => a
  | some x, some y => some (x * y)

@[simp, grind =]
theorem mulOpt_none_left {A : Type*} [NonUnitalSemiring A] (b : Option A) :
    mulOpt none b = b := rfl

@[simp, grind =]
theorem mulOpt_none_right {A : Type*} [NonUnitalSemiring A] (a : Option A) :
    mulOpt a none = a := by cases a <;> rfl

@[simp, grind =]
theorem mulOpt_some_some {A : Type*} [NonUnitalSemiring A] (x y : A) :
    mulOpt (some x) (some y) = some (x * y) := rfl

/-- Associativity of `mulOpt`. -/
theorem mulOpt_assoc {A : Type*} [NonUnitalSemiring A] (a b c : Option A) :
    mulOpt (mulOpt a b) c = mulOpt a (mulOpt b c) := by
  cases a <;> cases b <;> cases c <;> simp [mul_assoc]

/-- Canonical non-unital `R`-algebra embedding of `NonUnitalFreeAlgebra R X` into the unital
`FreeAlgebra R X` as the augmentation ideal of polynomials with zero constant term. -/
noncomputable def toFreeAlgebra {R X : Type*} [CommSemiring R] :
    NonUnitalFreeAlgebra R X →ₙₐ[R] FreeAlgebra R X :=
  NonUnitalFreeAlgebra.eval (FreeAlgebra.ι R)

/-- Definitional formula for `toFreeAlgebra`. -/
theorem toFreeAlgebra_def {R X : Type*} [CommSemiring R] :
    toFreeAlgebra (R := R) (X := X) = NonUnitalFreeAlgebra.eval (FreeAlgebra.ι R) := rfl

@[simp, grind =]
theorem toFreeAlgebra_of {R X : Type*} [CommSemiring R] (x : X) :
    toFreeAlgebra (NonUnitalFreeAlgebra.of (R := R) x) = FreeAlgebra.ι R x := by
  simp [toFreeAlgebra_def]

private theorem equivMonoidAlgebra_toFreeAlgebra_single {R X : Type*} [CommSemiring R]
    (w : FreeSemigroup X) (r : R) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (toFreeAlgebra (MonoidAlgebra.single w r)) =
      MonoidAlgebra.single w.toFreeMonoid r := by
  rw [toFreeAlgebra_def, NonUnitalFreeAlgebra.eval_single, map_smul]
  have hlift : ∀ u : FreeSemigroup X,
      FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeSemigroup.lift (FreeAlgebra.ι R) u) =
        MonoidAlgebra.single u.toFreeMonoid (1 : R) := fun u ↦ by
    induction u using FreeSemigroup.recOnMul with
    | ih1 x =>
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
    | ih2 x v _ ih =>
      rw [map_mul, FreeSemigroup.lift_of, map_mul, ih]
      have hx : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R x) =
          MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
      rw [hx, MonoidAlgebra.single_mul_single, one_mul, map_mul, FreeSemigroup.toFreeMonoid_of]
  rw [hlift, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp, grind =]
theorem wordCoeff_toFreeAlgebra_toFreeMonoid {R X : Type*} [CommSemiring R]
    (f : NonUnitalFreeAlgebra R X) (w : FreeSemigroup X) :
    FreeAlgebra.wordCoeff (toFreeAlgebra f) w.toFreeMonoid = f.coeff w := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => simp [hg, hh]
  | single u r =>
    classical
    rw [FreeAlgebra.wordCoeff_def, equivMonoidAlgebra_toFreeAlgebra_single,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, FreeSemigroup.toFreeMonoid_injective.eq_iff]
    congr

@[simp, grind =]
theorem wordCoeff_toFreeAlgebra_one {R X : Type*} [CommSemiring R]
    (f : NonUnitalFreeAlgebra R X) :
    FreeAlgebra.wordCoeff (toFreeAlgebra f) 1 = 0 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => simp [hg, hh]
  | single u r =>
    classical
    rw [FreeAlgebra.wordCoeff_def, equivMonoidAlgebra_toFreeAlgebra_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : u.toFreeMonoid ≠ 1 := by
      cases u with | mk x xs =>
        intro h1
        have := congrArg FreeMonoid.toList h1
        simp [FreeSemigroup.toFreeMonoid_mk_eq_cons] at this
    simp [hne]

/-- `toFreeAlgebra` is injective for every commutative semiring `R` and alphabet `X`. -/
theorem toFreeAlgebra_injective {R X : Type*} [CommSemiring R] :
    Function.Injective (toFreeAlgebra (R := R) (X := X)) := fun f g hfg ↦ by
  ext w
  rw [← wordCoeff_toFreeAlgebra_toFreeMonoid f w, ← wordCoeff_toFreeAlgebra_toFreeMonoid g w, hfg]

/-- Evaluation compatibility: lifting a valuation `v : X → A` into a unital `R`-algebra `A` along
`toFreeAlgebra f` agrees with `NonUnitalFreeAlgebra.eval v f`. -/
@[simp, grind =]
theorem lift_toFreeAlgebra {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (v : X → A) (f : NonUnitalFreeAlgebra R X) :
    FreeAlgebra.lift R v (toFreeAlgebra f) = NonUnitalFreeAlgebra.eval v f := by
  have hcomp : (FreeAlgebra.lift R v).toNonUnitalAlgHom.comp toFreeAlgebra =
      NonUnitalFreeAlgebra.eval v := by
    ext x
    rw [NonUnitalAlgHom.comp_apply, AlgHom.toNonUnitalAlgHom_eq_coe]
    change FreeAlgebra.lift R v (toFreeAlgebra (NonUnitalFreeAlgebra.of x)) =
      NonUnitalFreeAlgebra.eval v (NonUnitalFreeAlgebra.of x)
    rw [toFreeAlgebra_of, FreeAlgebra.lift_ι_apply, NonUnitalFreeAlgebra.eval_of]
  exact DFunLike.congr_fun hcomp f

/-- Auxiliary `R`-linear projection `MonoidAlgebra R (FreeMonoid X) →ₗ[R] NonUnitalFreeAlgebra R X`
dropping the empty-word component `1`. -/
noncomputable def dropEmptyLinearMap (R X : Type*) [CommSemiring R] :
    MonoidAlgebra R (FreeMonoid X) →ₗ[R] NonUnitalFreeAlgebra R X :=
  (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap.comp
    ((Finsupp.llift (FreeSemigroup X →₀ R) R R (FreeMonoid X) fun u : FreeMonoid X ↦
      match u.toList with
      | [] => 0
      | x :: xs => Finsupp.single (⟨x, xs⟩ : FreeSemigroup X) (1 : R)).comp
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)

private theorem dropEmptyLinearMap_single_one {R X : Type*} [CommSemiring R] (r : R) :
    dropEmptyLinearMap R X (MonoidAlgebra.single (1 : FreeMonoid X) r) = 0 := by
  have hsingle : (MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.single (1 : FreeMonoid X) r) =
      Finsupp.single (1 : FreeMonoid X) r := by
    ext u; simp [MonoidAlgebra.coeff_single]
  rw [dropEmptyLinearMap, LinearMap.comp_apply]
  rw [LinearMap.comp_apply (g := (MonoidAlgebra.coeffLinearEquiv R).toLinearMap),
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_coe, hsingle, Finsupp.llift_apply,
    Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
  simp

private theorem dropEmptyLinearMap_single_toFreeMonoid {R X : Type*} [CommSemiring R]
    (w : FreeSemigroup X) (r : R) :
    dropEmptyLinearMap R X (MonoidAlgebra.single w.toFreeMonoid r) = MonoidAlgebra.single w r := by
  cases w with | mk x xs =>
    have hsingle : (MonoidAlgebra.coeffLinearEquiv R)
        (MonoidAlgebra.single (FreeSemigroup.toFreeMonoid ⟨x, xs⟩) r) =
        Finsupp.single (FreeSemigroup.toFreeMonoid ⟨x, xs⟩) r := by
      ext u; simp [MonoidAlgebra.coeff_single]
    rw [dropEmptyLinearMap, LinearMap.comp_apply]
    rw [LinearMap.comp_apply (g := (MonoidAlgebra.coeffLinearEquiv R).toLinearMap),
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_coe, hsingle, Finsupp.llift_apply,
      Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
    simp [FreeSemigroup.toFreeMonoid_mk_eq_cons, Finsupp.smul_single]

/-- Canonical `R`-linear projection `FreeAlgebra R X →ₗ[R] NonUnitalFreeAlgebra R X` discarding
the empty-word constant term and preserving all nonempty words. -/
noncomputable def fromFreeAlgebra {R X : Type*} [CommSemiring R] :
    FreeAlgebra R X →ₗ[R] NonUnitalFreeAlgebra R X :=
  LinearMap.comp (dropEmptyLinearMap R X) FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap

/-- Definitional formula for `fromFreeAlgebra`. -/
theorem fromFreeAlgebra_def {R X : Type*} [CommSemiring R] :
    fromFreeAlgebra (R := R) (X := X) =
      LinearMap.comp (dropEmptyLinearMap R X)
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap := rfl

@[simp, grind =]
theorem fromFreeAlgebra_toFreeAlgebra {R X : Type*} [CommSemiring R]
    (f : NonUnitalFreeAlgebra R X) :
    fromFreeAlgebra (toFreeAlgebra f) = f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => rw [map_add, map_add, hg, hh]
  | single w r =>
    rw [fromFreeAlgebra_def, LinearMap.comp_apply]
    change dropEmptyLinearMap R X
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (toFreeAlgebra (MonoidAlgebra.single w r))) = _
    rw [equivMonoidAlgebra_toFreeAlgebra_single, dropEmptyLinearMap_single_toFreeMonoid]

@[simp, grind =]
theorem fromFreeAlgebra_ι {R X : Type*} [CommSemiring R] (x : X) :
    fromFreeAlgebra (FreeAlgebra.ι R x) = NonUnitalFreeAlgebra.of x := by
  rw [← toFreeAlgebra_of, fromFreeAlgebra_toFreeAlgebra]

@[simp]
theorem fromFreeAlgebra_algebraMap {R X : Type*} [CommSemiring R] (r : R) :
    fromFreeAlgebra (algebraMap R (FreeAlgebra R X) r) = (0 : NonUnitalFreeAlgebra R X) := by
  rw [fromFreeAlgebra_def, LinearMap.comp_apply]
  change dropEmptyLinearMap R X (FreeAlgebra.equivMonoidAlgebraFreeMonoid (algebraMap R _ r)) = 0
  rw [AlgEquiv.commutes]
  have hsingle : algebraMap R (MonoidAlgebra R (FreeMonoid X)) r = MonoidAlgebra.single 1 r := by
    rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply]
    rfl
  rw [hsingle]
  exact dropEmptyLinearMap_single_one r

@[simp]
theorem fromFreeAlgebra_one {R X : Type*} [CommSemiring R] :
    fromFreeAlgebra (1 : FreeAlgebra R X) = (0 : NonUnitalFreeAlgebra R X) := by
  simpa using fromFreeAlgebra_algebraMap (X := X) (1 : R)

/-- Decomposition `g = toFreeAlgebra (fromFreeAlgebra g) + algebraMap R _ (wordCoeff g 1)` for
every `g : FreeAlgebra R X`. -/
theorem toFreeAlgebra_fromFreeAlgebra_add_const {R X : Type*} [CommSemiring R]
    (g : FreeAlgebra R X) :
    toFreeAlgebra (fromFreeAlgebra g) +
      algebraMap R (FreeAlgebra R X) (FreeAlgebra.wordCoeff g 1) = g := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  rw [map_add, AlgEquiv.commutes]
  have hconst : (algebraMap R (MonoidAlgebra R (FreeMonoid X))) (FreeAlgebra.wordCoeff g 1) =
      MonoidAlgebra.single (1 : FreeMonoid X)
        ((FreeAlgebra.equivMonoidAlgebraFreeMonoid g).coeff 1) := by
    rw [FreeAlgebra.wordCoeff_def, MonoidAlgebra.coe_algebraMap, Function.comp_apply]
    rfl
  rw [hconst, fromFreeAlgebra_def, LinearMap.comp_apply]
  change FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (toFreeAlgebra (dropEmptyLinearMap R X (FreeAlgebra.equivMonoidAlgebraFreeMonoid g))) +
      MonoidAlgebra.single 1 ((FreeAlgebra.equivMonoidAlgebraFreeMonoid g).coeff 1) =
    FreeAlgebra.equivMonoidAlgebraFreeMonoid g
  generalize FreeAlgebra.equivMonoidAlgebraFreeMonoid g = m
  induction m using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.single_add]
    calc _ = (FreeAlgebra.equivMonoidAlgebraFreeMonoid (toFreeAlgebra (dropEmptyLinearMap R X a)) +
          MonoidAlgebra.single 1 (a.coeff 1)) +
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (toFreeAlgebra (dropEmptyLinearMap R X b)) +
          MonoidAlgebra.single 1 (b.coeff 1)) := by abel
      _ = a + b := by rw [ha, hb]
  | single u r =>
    classical
    cases hu : u.toList with
    | nil =>
      obtain rfl : u = 1 := FreeMonoid.ext hu
      simp [dropEmptyLinearMap_single_one]
    | cons x xs =>
      let w : FreeSemigroup X := ⟨x, xs⟩
      have huw : u = w.toFreeMonoid := FreeMonoid.ext (by simp [w, hu,
        FreeSemigroup.toFreeMonoid_mk_eq_cons])
      have hne : w.toFreeMonoid ≠ 1 := by
        intro h1
        have := congrArg FreeMonoid.toList h1
        simp [w, FreeSemigroup.toFreeMonoid_mk_eq_cons] at this
      rw [huw, dropEmptyLinearMap_single_toFreeMonoid, equivMonoidAlgebra_toFreeAlgebra_single,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne,
        MonoidAlgebra.single_zero, add_zero]

/-- On any element `g : FreeAlgebra R X` with `wordCoeff g 1 = 0`, `toFreeAlgebra` is right-inverse
to `fromFreeAlgebra`. -/
theorem toFreeAlgebra_fromFreeAlgebra {R X : Type*} [CommSemiring R] {g : FreeAlgebra R X}
    (hg : FreeAlgebra.wordCoeff g 1 = 0) :
    toFreeAlgebra (fromFreeAlgebra g) = g := by
  have h := toFreeAlgebra_fromFreeAlgebra_add_const g
  rwa [hg, map_zero, add_zero] at h

/-- The image of `toFreeAlgebra` is precisely the augmentation ideal of polynomials in
`FreeAlgebra R X` whose empty-word coefficient is `0`. -/
theorem range_toFreeAlgebra {R X : Type*} [CommSemiring R] :
    Set.range (toFreeAlgebra (R := R) (X := X)) =
      {g : FreeAlgebra R X | FreeAlgebra.wordCoeff g 1 = 0} := by
  ext g
  refine ⟨?_, fun hg ↦ ⟨fromFreeAlgebra g, toFreeAlgebra_fromFreeAlgebra hg⟩⟩
  rintro ⟨f, rfl⟩
  exact wordCoeff_toFreeAlgebra_one f

/-- Multiplicativity of the empty-word coefficient `wordCoeff _ 1` on `FreeAlgebra R X`. -/
theorem wordCoeff_mul_one {R X : Type*} [CommSemiring R] (f g : FreeAlgebra R X) :
    FreeAlgebra.wordCoeff (f * g) 1 =
      FreeAlgebra.wordCoeff f 1 * FreeAlgebra.wordCoeff g 1 := by
  let aug : FreeAlgebra R X →ₐ[R] R := FreeAlgebra.lift R (fun _ ↦ 0)
  have haug : ∀ h : FreeAlgebra R X, aug h = FreeAlgebra.wordCoeff h 1 := fun h ↦ by
    have heq : h = toFreeAlgebra (fromFreeAlgebra h) +
        algebraMap R (FreeAlgebra R X) (FreeAlgebra.wordCoeff h 1) :=
      (toFreeAlgebra_fromFreeAlgebra_add_const h).symm
    conv_lhs => rw [heq]
    rw [map_add, AlgHom.commutes]
    change aug (toFreeAlgebra (fromFreeAlgebra h)) + FreeAlgebra.wordCoeff h 1 = _
    have hzero : aug (toFreeAlgebra (fromFreeAlgebra h)) = 0 := by
      change FreeAlgebra.lift R (fun _ ↦ 0) (toFreeAlgebra (fromFreeAlgebra h)) = 0
      rw [lift_toFreeAlgebra]
      induction fromFreeAlgebra h using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single w r =>
        rw [NonUnitalFreeAlgebra.eval_single]
        have hw : FreeSemigroup.lift (fun _ : X ↦ (0 : R)) w = 0 := by
          induction w using FreeSemigroup.recOnMul with
          | ih1 _ => simp
          | ih2 _ _ _ _ => simp
        rw [hw, smul_zero]
    rw [hzero, zero_add]
  rw [← haug (f * g), map_mul, haug f, haug g]

/-- Empty-word coefficient of a power in `FreeAlgebra R X`. -/
theorem wordCoeff_pow_one {R X : Type*} [CommSemiring R] (f : FreeAlgebra R X) (n : ℕ) :
    FreeAlgebra.wordCoeff (f ^ n) 1 = (FreeAlgebra.wordCoeff f 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, wordCoeff_mul_one, ih, pow_succ]

/-- Prefix monomial $y_0^{r_0} \cdots y_{m-1}^{r_{m-1}}$ in `FreeAlgebra R X` along an indexed
variable family `inj : ℕ → X` and exponent list `r : List ℕ`. -/
noncomputable def yPrefixPoly (R : Type*) [CommRing R] {X : Type*} (inj : ℕ → X)
    (r : List ℕ) : FreeAlgebra R X :=
  ((r.zipIdx).map fun ⟨e, i⟩ ↦ FreeAlgebra.ι R (inj i) ^ e).prod

/-- Definitional formula for `yPrefixPoly`. -/
theorem yPrefixPoly_def (R : Type*) [CommRing R] {X : Type*} (inj : ℕ → X) (r : List ℕ) :
    yPrefixPoly R inj r =
      ((r.zipIdx).map fun ⟨e, i⟩ ↦ FreeAlgebra.ι R (inj i) ^ e).prod := rfl

@[simp, grind =]
theorem yPrefixPoly_nil (R : Type*) [CommRing R] {X : Type*} (inj : ℕ → X) :
    yPrefixPoly R inj [] = 1 := rfl

/-- Optional polynomial factor $p^\theta \in R\langle X\rangle$ in `FreeAlgebra R X` built from a
non-unital polynomial `p : NonUnitalFreeAlgebra R X` and exponent `θ : ℕ`. -/
noncomputable def optFactor {R X : Type*} [CommRing R] (p : NonUnitalFreeAlgebra R X)
    (θ : ℕ) : FreeAlgebra R X :=
  toFreeAlgebra p ^ θ

/-- Definitional formula for `optFactor`. -/
theorem optFactor_def {R X : Type*} [CommRing R] (p : NonUnitalFreeAlgebra R X) (θ : ℕ) :
    optFactor p θ = toFreeAlgebra p ^ θ := rfl

@[simp, grind =]
theorem optFactor_zero {R X : Type*} [CommRing R] (p : NonUnitalFreeAlgebra R X) :
    optFactor p 0 = 1 := pow_zero _

@[simp, grind =]
theorem optFactor_one {R X : Type*} [CommRing R] (p : NonUnitalFreeAlgebra R X) :
    optFactor p 1 = toFreeAlgebra p := pow_one _

private theorem wordCoeff_yPrefixPoly_one_of_sum_pos {R X : Type*} [CommRing R] (inj : ℕ → X) :
    ∀ {r : List ℕ} (k : ℕ), 0 < r.sum →
      FreeAlgebra.wordCoeff (((r.zipIdx k).map fun ⟨e, i⟩ ↦ FreeAlgebra.ι R (inj i) ^ e).prod) 1 =
        0 := by
  intro r
  induction r with
  | nil => intro _ h; simp at h
  | cons e tl ih =>
    intro k hsum
    simp only [List.zipIdx_cons, List.map_cons, List.prod_cons, wordCoeff_mul_one]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp only [List.sum_cons, zero_add] at hsum
      rw [ih (k + 1) hsum, mul_zero]
    · classical
      rw [wordCoeff_pow_one, FreeAlgebra.wordCoeff_ι, FreeMonoid.toList_one,
        ite_eq_right (by simp : ¬ ([] : List X) = [inj k]), zero_pow he.ne', zero_mul]

/-- Whenever `r.sum + θ ≥ 1`, the product `yPrefixPoly R inj r * optFactor p θ` has zero
empty-word coefficient and therefore lies in `Set.range toFreeAlgebra`. -/
theorem wordCoeff_one_eq_zero_of_sum_pos {R X : Type*} [CommRing R] (inj : ℕ → X)
    (r : List ℕ) (p : NonUnitalFreeAlgebra R X) (θ : ℕ) (hpos : 1 ≤ r.sum + θ) :
    FreeAlgebra.wordCoeff (yPrefixPoly R inj r * optFactor p θ) 1 = 0 := by
  rw [wordCoeff_mul_one]
  rcases Nat.eq_zero_or_pos r.sum with hr | hr
  · have hθ : 0 < θ := by omega
    rw [optFactor_def, wordCoeff_pow_one, wordCoeff_toFreeAlgebra_one, zero_pow hθ.ne', mul_zero]
  · rw [yPrefixPoly_def, wordCoeff_yPrefixPoly_one_of_sum_pos inj 0 hr, zero_mul]

private theorem wordCoeff_optFactors_one_of_sum_pos {R X : Type*} [CommRing R]
    (factors : List (NonUnitalFreeAlgebra R X × ℕ)) (hfpos : 0 < (factors.map Prod.snd).sum) :
    FreeAlgebra.wordCoeff ((factors.map fun q ↦ optFactor q.1 q.2).prod) 1 = 0 := by
  induction factors with
  | nil => simp at hfpos
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, wordCoeff_mul_one]
    rcases Nat.eq_zero_or_pos hd.2 with h0 | h1
    · simp only [List.map_cons, List.sum_cons, h0, zero_add] at hfpos
      rw [ih hfpos, mul_zero]
    · rw [optFactor_def, wordCoeff_pow_one, wordCoeff_toFreeAlgebra_one, zero_pow h1.ne', zero_mul]

/-- Multi-factor generalization: `yPrefixPoly R inj r * ∏ᵢ optFactor pᵢ θᵢ` has zero empty-word
coefficient whenever `r.sum + (factors.map Prod.snd).sum ≥ 1`. -/
theorem wordCoeff_one_eq_zero_of_factors_sum_pos {R X : Type*} [CommRing R] (inj : ℕ → X)
    (r : List ℕ) (factors : List (NonUnitalFreeAlgebra R X × ℕ))
    (hpos : 1 ≤ r.sum + (factors.map Prod.snd).sum) :
    FreeAlgebra.wordCoeff
      (yPrefixPoly R inj r * (factors.map fun q ↦ optFactor q.1 q.2).prod) 1 = 0 := by
  rw [wordCoeff_mul_one]
  rcases Nat.eq_zero_or_pos r.sum with hr | hr
  · rw [wordCoeff_optFactors_one_of_sum_pos factors (by omega), mul_zero]
  · rw [yPrefixPoly_def, wordCoeff_yPrefixPoly_one_of_sum_pos inj 0 hr, zero_mul]

end FreeAlgebraBridge

end Papers.arxiv_2105_03359
