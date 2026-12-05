module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shichun Yang, Qunying Liao, Shan Du,
   Huili Wang, "The Explicit Formula and Parity for Some Generalized Euler Functions",
   arXiv:2112.11725v1, https://arxiv.org/abs/2112.11725v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.GeneralizedEuler

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Final Remark and Jacobi-Floor Conjecture (`arXiv:2112.11725`, Section 6)

Formalization of Section 6 of Yang–Liao–Du–Wang (`arXiv:2112.11725`), analyzing the conjecture on
representing $\lfloor d / e \rfloor$ in terms of Jacobi symbols for integers $e > 1$ and $d > 2$
coprime to $e$.

Both quantifier readings of the informal statement are formalized:
- `Papers.«arxiv-2112.11725».PointwiseJacobiFloorConjectureAt`: the literal quantifier order
  where the coefficients and primes `(u, a₁, a₂, a₃, r, b, q, ε)` may depend on `d`, which
  holds trivially for every `e` (in particular every `e > 1`, `pointwiseJacobiFloorConjectureAt`).
- `Papers.«arxiv-2112.11725».UniformJacobiFloorConjectureAt`: the intended uniform statement
  where the rational scale, integer coefficients, and auxiliary primes are chosen once for odd `d`
  and once for even `d`, independent of `d`. We verify this uniform property at
  `e ∈ {2, 3, 4, 6, 8, 12}` and disprove it at `e = 5`
  (`Papers.«arxiv-2112.11725».not_uniformJacobiFloorConjectureAt_five`,
  `Papers.«arxiv-2112.11725».not_uniformJacobiFloorConjecture`).

## Main declarations

- `Papers.«arxiv-2112.11725».JacobiFloorOddEq`, `Papers.«arxiv-2112.11725».jacobiFloorOddEq_def`:
  odd-`d` Jacobi-symbol floor identity
  $\lfloor d / e \rfloor = u (a_1 d + a_2 + a_3 J(-1 \mid d) +
  \sum_j b_j J(\varepsilon_j q_j \mid d))$.
- `Papers.«arxiv-2112.11725».JacobiFloorEvenEq`,
  `Papers.«arxiv-2112.11725».jacobiFloorEvenEq_def`:
  even-`d` Jacobi-symbol floor identity
  $\lfloor d / e \rfloor = u (a_1 d + a_2 + \sum_j b_j J(\varepsilon_j d \mid q_j))$.
- `Papers.«arxiv-2112.11725».PointwiseJacobiFloorConjectureAt`,
  `Papers.«arxiv-2112.11725».pointwiseJacobiFloorConjectureAt_def`,
  `Papers.«arxiv-2112.11725».pointwiseJacobiFloorConjectureAt`:
  literal quantifier reading and proof for every `e` (generalizing `e > 1`).
- `Papers.«arxiv-2112.11725».UniformJacobiFloorConjectureAt`,
  `Papers.«arxiv-2112.11725».uniformJacobiFloorConjectureAt_def`:
  uniform-in-`d` Jacobi-symbol floor conjecture at `e`.
- `Papers.«arxiv-2112.11725».uniformJacobiFloorConjectureAt_two`,
  `Papers.«arxiv-2112.11725».uniformJacobiFloorConjectureAt_three`,
  `Papers.«arxiv-2112.11725».uniformJacobiFloorConjectureAt_four`,
  `Papers.«arxiv-2112.11725».uniformJacobiFloorConjectureAt_six`,
  `Papers.«arxiv-2112.11725».uniformJacobiFloorConjectureAt_eight`,
  `Papers.«arxiv-2112.11725».uniformJacobiFloorConjectureAt_twelve`:
  unconditional verification of the uniform conjecture for `e ∈ {2, 3, 4, 6, 8, 12}`.
- `Papers.«arxiv-2112.11725».not_uniformJacobiFloorConjectureAt_five`,
  `Papers.«arxiv-2112.11725».not_uniformJacobiFloorConjecture`:
  unconditional counterexample refuting the uniform conjecture at `e = 5`.

## Source correspondence

- `main.tex` (Section 6, `\label{sec:6}`, lines 991–1012):
  - `\label{conj6.1}` (`\label{eq:d/e1}`, `\label{eq:d/e2}`):
    `JacobiFloorOddEq`, `JacobiFloorEvenEq`, `PointwiseJacobiFloorConjectureAt`,
    `pointwiseJacobiFloorConjectureAt`, `UniformJacobiFloorConjectureAt`,
    `not_uniformJacobiFloorConjectureAt_five`, `not_uniformJacobiFloorConjecture`.
  - Claim on line 1010 (`e = 2, 3, 4, 6, 8, 12`):
    `uniformJacobiFloorConjectureAt_two`, `uniformJacobiFloorConjectureAt_three`,
    `uniformJacobiFloorConjectureAt_four`, `uniformJacobiFloorConjectureAt_six`,
    `uniformJacobiFloorConjectureAt_eight`, `uniformJacobiFloorConjectureAt_twelve`.
-/

public section

namespace Papers.arxiv_2112_11725

open scoped NumberTheorySymbols

section Definitions

/-- Odd-`d` Jacobi-symbol floor equation:
$\lfloor d / e \rfloor = u \left(a_1 d + a_2 + a_3 J(-1 \mid d) +
\sum_{j=0}^{r-1} b_j J(\varepsilon_j q_j \mid d)\right)$. -/
def JacobiFloorOddEq (e d : ℕ) (u : ℚ) (a₁ a₂ a₃ : ℤ) (r : ℕ)
    (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ) : Prop :=
  ((d / e : ℕ) : ℚ) =
    u * ((a₁ * d + a₂ + a₃ * J(-1 | d) + ∑ j : Fin r, b j * J(ε j * q j | d) : ℤ) : ℚ)

/-- Unfolding lemma for `JacobiFloorOddEq`. -/
theorem jacobiFloorOddEq_def (e d : ℕ) (u : ℚ) (a₁ a₂ a₃ : ℤ) (r : ℕ)
    (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ) :
    JacobiFloorOddEq e d u a₁ a₂ a₃ r b q ε ↔
      ((d / e : ℕ) : ℚ) =
        u * ((a₁ * d + a₂ + a₃ * J(-1 | d) + ∑ j : Fin r, b j * J(ε j * q j | d) : ℤ) : ℚ) :=
  Iff.rfl

/-- Even-`d` Jacobi-symbol floor equation:
$\lfloor d / e \rfloor = u \left(a_1 d + a_2 +
\sum_{j=0}^{r-1} b_j J(\varepsilon_j d \mid q_j)\right)$. -/
def JacobiFloorEvenEq (e d : ℕ) (u : ℚ) (a₁ a₂ : ℤ) (r : ℕ)
    (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ) : Prop :=
  ((d / e : ℕ) : ℚ) =
    u * ((a₁ * d + a₂ + ∑ j : Fin r, b j * J(ε j * d | q j) : ℤ) : ℚ)

/-- Unfolding lemma for `JacobiFloorEvenEq`. -/
theorem jacobiFloorEvenEq_def (e d : ℕ) (u : ℚ) (a₁ a₂ : ℤ) (r : ℕ)
    (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ) :
    JacobiFloorEvenEq e d u a₁ a₂ r b q ε ↔
      ((d / e : ℕ) : ℚ) =
        u * ((a₁ * d + a₂ + ∑ j : Fin r, b j * J(ε j * d | q j) : ℤ) : ℚ) :=
  Iff.rfl

/-- Literal quantifier reading of the Jacobi-symbol floor conjecture at `e`: for every `d > 2`
coprime to `e`, there exist `u`, integer coefficients, primes `q_j`, and signs `ε_j ∈ {1, -1}`
satisfying the odd-`d` or even-`d` Jacobi-symbol floor equation. -/
def PointwiseJacobiFloorConjectureAt (e : ℕ) : Prop :=
  ∀ d, 2 < d → d.Coprime e →
    ∃ (u : ℚ) (a₁ a₂ a₃ : ℤ) (r : ℕ) (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ),
      1 ≤ r ∧ (∀ j, (q j).Prime) ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ((Odd d ∧ JacobiFloorOddEq e d u a₁ a₂ a₃ r b q ε) ∨
          (Even d ∧ JacobiFloorEvenEq e d u a₁ a₂ r b q ε))

/-- Unfolding lemma for `PointwiseJacobiFloorConjectureAt`. -/
theorem pointwiseJacobiFloorConjectureAt_def (e : ℕ) :
    PointwiseJacobiFloorConjectureAt e ↔
      ∀ d, 2 < d → d.Coprime e →
        ∃ (u : ℚ) (a₁ a₂ a₃ : ℤ) (r : ℕ) (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ),
          1 ≤ r ∧ (∀ j, (q j).Prime) ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
            ((Odd d ∧ JacobiFloorOddEq e d u a₁ a₂ a₃ r b q ε) ∨
              (Even d ∧ JacobiFloorEvenEq e d u a₁ a₂ r b q ε)) :=
  Iff.rfl

/-- Uniform-in-`d` Jacobi-symbol floor conjecture at `e`: there exist fixed parameters
`(u, a₁, a₂, a₃, r, b, q, ε)` valid for all odd `d > 2` coprime to `e`, and fixed parameters
`(u', a₁', a₂', r', b', q', ε')` valid for all even `d > 2` coprime to `e`. -/
def UniformJacobiFloorConjectureAt (e : ℕ) : Prop :=
  (∃ (u : ℚ) (a₁ a₂ a₃ : ℤ) (r : ℕ) (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ),
    1 ≤ r ∧ (∀ j, (q j).Prime) ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ d, 2 < d → d.Coprime e → Odd d → JacobiFloorOddEq e d u a₁ a₂ a₃ r b q ε) ∧
  (∃ (u : ℚ) (a₁ a₂ : ℤ) (r : ℕ) (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ),
    1 ≤ r ∧ (∀ j, (q j).Prime) ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ d, 2 < d → d.Coprime e → Even d → JacobiFloorEvenEq e d u a₁ a₂ r b q ε)

/-- Unfolding lemma for `UniformJacobiFloorConjectureAt`. -/
theorem uniformJacobiFloorConjectureAt_def (e : ℕ) :
    UniformJacobiFloorConjectureAt e ↔
      (∃ (u : ℚ) (a₁ a₂ a₃ : ℤ) (r : ℕ) (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ),
        1 ≤ r ∧ (∀ j, (q j).Prime) ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
          ∀ d, 2 < d → d.Coprime e → Odd d → JacobiFloorOddEq e d u a₁ a₂ a₃ r b q ε) ∧
      (∃ (u : ℚ) (a₁ a₂ : ℤ) (r : ℕ) (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ),
        1 ≤ r ∧ (∀ j, (q j).Prime) ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
          ∀ d, 2 < d → d.Coprime e → Even d → JacobiFloorEvenEq e d u a₁ a₂ r b q ε) :=
  Iff.rfl

end Definitions

section PointwiseTruth

/-- Under the literal quantifier order (allowing the coefficients to depend on `d`),
`PointwiseJacobiFloorConjectureAt e` holds for every `e` (generalizing `e > 1`). -/
theorem pointwiseJacobiFloorConjectureAt (e : ℕ) :
    PointwiseJacobiFloorConjectureAt e := by
  intro d _ _
  refine ⟨1, 0, ((d / e : ℕ) : ℤ), 0, 1, (fun _ ↦ 0), (fun _ ↦ 3), (fun _ ↦ 1),
    le_rfl, (fun _ ↦ Nat.prime_three), (fun _ ↦ Or.inl rfl), ?_⟩
  rcases Nat.even_or_odd d with hd | hd
  · right
    refine ⟨hd, ?_⟩
    rw [jacobiFloorEvenEq_def]
    simp only [Fin.sum_univ_one, zero_mul, add_zero, Int.cast_natCast, one_mul, zero_add]
  · left
    refine ⟨hd, ?_⟩
    rw [jacobiFloorOddEq_def]
    simp only [Fin.sum_univ_one, zero_mul, add_zero, Int.cast_natCast, one_mul, zero_add]

end PointwiseTruth

section SmallCases

private theorem odd_of_coprime_even {d e : ℕ} (hcop : d.Coprime e) (he : 2 ∣ e) : Odd d := by
  have hd2 : d.Coprime 2 := hcop.coprime_dvd_right he
  have hndvd : ¬ 2 ∣ d := Nat.prime_two.coprime_iff_not_dvd.1 hd2.symm
  exact Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hndvd)

private theorem even_part_vacuous_of_two_dvd {e : ℕ} (he : 2 ∣ e) :
    ∃ (u : ℚ) (a₁ a₂ : ℤ) (r : ℕ) (b : Fin r → ℤ) (q : Fin r → ℕ) (ε : Fin r → ℤ),
      1 ≤ r ∧ (∀ j, (q j).Prime) ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ d, 2 < d → d.Coprime e → Even d → JacobiFloorEvenEq e d u a₁ a₂ r b q ε := by
  refine ⟨1, 0, 0, 1, (fun _ ↦ 0), (fun _ ↦ 3), (fun _ ↦ 1),
    le_rfl, (fun _ ↦ Nat.prime_three), (fun _ ↦ Or.inl rfl), ?_⟩
  intro d _ hcop hd_even
  have hd_odd : Odd d := odd_of_coprime_even hcop he
  exact False.elim ((Nat.not_odd_iff_even.2 hd_even) hd_odd)

private theorem jacobiSym_three_of_coprime_three {d : ℕ} (hcop : d.Coprime 3) :
    J((d : ℤ) | 3) = if d % 3 = 1 then 1 else -1 := by
  have hd3 : ¬ 3 ∣ d := Nat.prime_three.coprime_iff_not_dvd.1 hcop.symm
  rw [jacobiSym.mod_left (d : ℤ) 3, ← Int.natCast_mod]
  have h3 : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases h3 with h | h
  · simp [h]
  · simp only [h, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_ofNat]
    rw [jacobiSym.at_two (by decide : Odd (3 : ℕ))]
    decide

private theorem six_mul_div_three_of_coprime_three {d : ℕ} (hcop : d.Coprime 3) :
    (6 * (d / 3 : ℕ) : ℤ) = 2 * (d : ℤ) - 3 + J((d : ℤ) | 3) := by
  rw [jacobiSym_three_of_coprime_three hcop]
  have hd3 : ¬ 3 ∣ d := Nat.prime_three.coprime_iff_not_dvd.1 hcop.symm
  have hdiv : 3 * (d / 3) + d % 3 = d := Nat.div_add_mod d 3
  have h3 : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases h3 with h | h <;> simp [h] <;> omega

private theorem six_mul_div_three_of_coprime_six {d : ℕ} (hcop : d.Coprime 6) :
    (6 * (d / 3 : ℕ) : ℤ) = 2 * (d : ℤ) - 3 + J(-3 | d) := by
  rw [Nat.jacobiSym_neg_three_eq_ite hcop]
  have hd3 : ¬ 3 ∣ d :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hcop.coprime_dvd_right (by decide)).symm
  have hdiv : 3 * (d / 3) + d % 3 = d := Nat.div_add_mod d 3
  have h3 : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases h3 with h | h <;> simp [h] <;> omega

/-- The uniform Jacobi-symbol floor conjecture holds for `e = 2`. -/
theorem uniformJacobiFloorConjectureAt_two : UniformJacobiFloorConjectureAt 2 := by
  refine ⟨?_, even_part_vacuous_of_two_dvd (by decide)⟩
  refine ⟨1 / 2, 1, -1, 0, 1, (fun _ ↦ 0), (fun _ ↦ 3), (fun _ ↦ 1),
    le_rfl, (fun _ ↦ Nat.prime_three), (fun _ ↦ Or.inl rfl), ?_⟩
  intro d _ _ hd_odd
  rw [jacobiFloorOddEq_def]
  have hd2 : 2 * (d / 2) + 1 = d := by
    have hmod : d % 2 = 1 := Nat.odd_iff.1 hd_odd
    have hdiv := Nat.div_add_mod d 2
    omega
  have hq : ((2 * (d / 2) + 1 : ℕ) : ℚ) = (d : ℚ) := by exact_mod_cast hd2
  push_cast at hq ⊢
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, zero_mul, Finset.sum_const_zero,
    add_zero, one_mul]
  linarith

/-- The uniform Jacobi-symbol floor conjecture holds for `e = 3`. -/
theorem uniformJacobiFloorConjectureAt_three : UniformJacobiFloorConjectureAt 3 := by
  constructor
  · refine ⟨1 / 6, 2, -3, 0, 1, (fun _ ↦ 1), (fun _ ↦ 3), (fun _ ↦ -1),
      le_rfl, (fun _ ↦ Nat.prime_three), (fun _ ↦ Or.inr rfl), ?_⟩
    intro d _ hcop3 hd_odd
    rw [jacobiFloorOddEq_def]
    have hd_ndvd : ¬ 2 ∣ d := by
      have hmod : d % 2 = 1 := Nat.odd_iff.1 hd_odd
      omega
    have hd2 : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.2 hd_ndvd).symm
    have hcop6 : d.Coprime 6 := hd2.mul_right hcop3
    have hz := congrArg (fun z : ℤ ↦ (z : ℚ)) (six_mul_div_three_of_coprime_six hcop6)
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub, Int.cast_add] at hz
    simp only [Fin.sum_univ_one, one_mul, zero_mul, add_zero, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_neg]
    rw [show ((-1 : ℤ) * ((3 : ℕ) : ℤ)) = -3 by norm_num]
    linarith
  · refine ⟨1 / 6, 2, -3, 1, (fun _ ↦ 1), (fun _ ↦ 3), (fun _ ↦ 1),
      le_rfl, (fun _ ↦ Nat.prime_three), (fun _ ↦ Or.inl rfl), ?_⟩
    intro d _ hcop3 _
    rw [jacobiFloorEvenEq_def]
    have hz := congrArg (fun z : ℤ ↦ (z : ℚ)) (six_mul_div_three_of_coprime_three hcop3)
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub, Int.cast_add] at hz
    simp only [Fin.sum_univ_one, one_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_neg]
    linarith

/-- The uniform Jacobi-symbol floor conjecture holds for `e = 4`. -/
theorem uniformJacobiFloorConjectureAt_four : UniformJacobiFloorConjectureAt 4 := by
  refine ⟨?_, even_part_vacuous_of_two_dvd (by decide)⟩
  refine ⟨1 / 4, 1, -2, 1, 1, (fun _ ↦ 0), (fun _ ↦ 3), (fun _ ↦ 1),
    le_rfl, (fun _ ↦ Nat.prime_three), (fun _ ↦ Or.inl rfl), ?_⟩
  intro d _ _ hd_odd
  rw [jacobiFloorOddEq_def]
  have hz := congrArg (fun z : ℤ ↦ (z : ℚ)) (Nat.four_mul_div_four_of_odd hd_odd)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_sub] at hz
  simp only [Fin.sum_univ_one, zero_mul, add_zero, one_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_neg, Int.cast_ofNat]
  linarith

/-- The uniform Jacobi-symbol floor conjecture holds for `e = 6`. -/
theorem uniformJacobiFloorConjectureAt_six : UniformJacobiFloorConjectureAt 6 := by
  refine ⟨?_, even_part_vacuous_of_two_dvd (by decide)⟩
  refine ⟨1 / 6, 1, -3, 0, 1, (fun _ ↦ 2), (fun _ ↦ 3), (fun _ ↦ -1),
    le_rfl, (fun _ ↦ Nat.prime_three), (fun _ ↦ Or.inr rfl), ?_⟩
  intro d _ hcop6 _
  rw [jacobiFloorOddEq_def]
  have hz := congrArg (fun z : ℤ ↦ (z : ℚ)) (Nat.six_mul_div_six_of_coprime_six hcop6)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_sub] at hz
  simp only [Fin.sum_univ_one, one_mul, zero_mul, add_zero, Int.cast_add, Int.cast_natCast,
    Int.cast_neg, Int.cast_ofNat, Int.cast_mul]
  rw [show ((-1 : ℤ) * ((3 : ℕ) : ℤ)) = -3 by norm_num]
  linarith

/-- The uniform Jacobi-symbol floor conjecture holds for `e = 8`. -/
theorem uniformJacobiFloorConjectureAt_eight : UniformJacobiFloorConjectureAt 8 := by
  refine ⟨?_, even_part_vacuous_of_two_dvd (by decide)⟩
  refine ⟨1 / 8, 1, -4, 1, 1, (fun _ ↦ 2), (fun _ ↦ 2), (fun _ ↦ -1),
    le_rfl, (fun _ ↦ Nat.prime_two), (fun _ ↦ Or.inr rfl), ?_⟩
  intro d _ _ hd_odd
  rw [jacobiFloorOddEq_def]
  have hz := congrArg (fun z : ℤ ↦ (z : ℚ)) (Nat.eight_mul_div_eight_of_odd hd_odd)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_sub] at hz
  simp only [Fin.sum_univ_one, one_mul, Int.cast_add, Int.cast_natCast, Int.cast_neg,
    Int.cast_ofNat, Int.cast_mul]
  rw [show ((-1 : ℤ) * ((2 : ℕ) : ℤ)) = -2 by norm_num]
  linarith

/-- The uniform Jacobi-symbol floor conjecture holds for `e = 12`. -/
theorem uniformJacobiFloorConjectureAt_twelve : UniformJacobiFloorConjectureAt 12 := by
  refine ⟨?_, even_part_vacuous_of_two_dvd (by decide)⟩
  refine ⟨1 / 12, 1, -6, 3, 1, (fun _ ↦ 2), (fun _ ↦ 3), (fun _ ↦ -1),
    le_rfl, (fun _ ↦ Nat.prime_three), (fun _ ↦ Or.inr rfl), ?_⟩
  intro d _ hcop12 _
  rw [jacobiFloorOddEq_def]
  have hcop6 : d.Coprime 6 := hcop12.coprime_dvd_right (by decide)
  have hz := congrArg (fun z : ℤ ↦ (z : ℚ)) (Nat.twelve_mul_div_twelve_of_coprime_six hcop6)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_sub] at hz
  simp only [Fin.sum_univ_one, one_mul, Int.cast_add, Int.cast_natCast, Int.cast_neg,
    Int.cast_ofNat, Int.cast_mul]
  rw [show ((-1 : ℤ) * ((3 : ℕ) : ℤ)) = -3 by norm_num]
  linarith

end SmallCases

section CounterexampleAtFive

private theorem jacobiSym_five_of_mod_five {d : ℕ} (hmod4 : d % 4 = 1)
    (h5 : d % 5 = 1 ∨ d % 5 = 4) : J((5 : ℤ) | d) = 1 := by
  have hd_odd : Odd d := Nat.odd_iff.2 (by omega)
  have hqr := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := d) (by decide) hd_odd
  rw [show ((5 : ℕ) : ℤ) = (5 : ℤ) by rfl] at hqr
  rw [hqr, jacobiSym.mod_left (d : ℤ) 5, ← Int.natCast_mod]
  rcases h5 with h | h
  · simp [h]
  · simp only [h, Nat.cast_ofNat]
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, jacobiSym.sq_one']
    decide

private theorem jacobiSym_sign_mul_prime_eq_one {d p : ℕ} {ε : ℤ} (hp : p.Prime)
    (hε : ε = 1 ∨ ε = -1) (hd8 : d % 8 = 1) (hd5 : d % 5 = 1 ∨ d % 5 = 4)
    (hdp : p ≠ 2 → p ≠ 5 → d % p = 1) : J(ε * p | d) = 1 := by
  have hd4 : d % 4 = 1 := by omega
  have hd_odd : Odd d := Nat.odd_iff.2 (by omega)
  have hneg : J(-1 | d) = 1 := by
    rw [Nat.jacobiSym_neg_one_eq_ite hd_odd]
    simp [hd4]
  have hε_val : J(ε | d) = 1 := by
    rcases hε with rfl | rfl
    · simp
    · exact hneg
  rw [jacobiSym.mul_left, hε_val, one_mul]
  by_cases hp2 : p = 2
  · subst hp2
    rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by rfl, jacobiSym.at_two hd_odd,
      ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hd8, show d % 2 = 1 by omega]
  · by_cases hp5 : p = 5
    · subst hp5
      exact jacobiSym_five_of_mod_five hd4 hd5
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hqr := jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hd4
      rw [hqr, jacobiSym.mod_left (d : ℤ) p, ← Int.natCast_mod, hdp hp2 hp5]
      simp

private theorem exists_mem_dvd_of_prime_dvd_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.dvd_one] at h
    exact False.elim (hp.ne_one h)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.1 h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, his, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

/-- The uniform Jacobi-symbol floor conjecture fails at `e = 5`. -/
theorem not_uniformJacobiFloorConjectureAt_five : ¬ UniformJacobiFloorConjectureAt 5 := by
  rintro ⟨⟨u, a₁, a₂, a₃, r, b, q, ε, _, hq, hε, hodd⟩, _⟩
  let S : Finset (Fin r) := Finset.univ.filter (fun j ↦ q j ≠ 2 ∧ q j ≠ 5)
  let M : ℕ := 8 * ∏ j ∈ S, q j
  have hM_pos : 0 < M := by
    refine Nat.mul_pos (by decide) (Finset.prod_pos fun j _ ↦ (hq j).pos)
  have hM_not_dvd_5 : ¬ 5 ∣ M := by
    intro h5
    have h5_prod : 5 ∣ ∏ j ∈ S, q j :=
      (Nat.prime_five.dvd_mul.1 h5).resolve_left (by decide)
    obtain ⟨j, hjS, h5q⟩ := exists_mem_dvd_of_prime_dvd_prod Nat.prime_five h5_prod
    have hq_eq : 5 = q j := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hq j)).1 h5q
    exact (Finset.mem_filter.1 hjS).2.2 hq_eq.symm
  have hM_mod5 : M % 5 = 1 ∨ M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4 := by
    have : M % 5 ≠ 0 := fun h0 ↦ hM_not_dvd_5 (Nat.dvd_of_mod_eq_zero h0)
    omega
  let k : ℕ := if M % 5 = 1 then 3 else if M % 5 = 2 then 4 else if M % 5 = 3 then 1 else 2
  have hk_pos : 0 < k := by
    dsimp [k]
    split_ifs <;> decide
  have hkM_mod5 : (k * M) % 5 = 3 := by
    dsimp [k]
    rcases hM_mod5 with h | h | h | h <;> simp [h, Nat.mul_mod]
  let d₁ : ℕ := 5 * M + 1
  let d₂ : ℕ := d₁ + k * M
  let d₃ : ℕ := d₁ + 5 * M
  have h8M : 8 ∣ M := ⟨∏ j ∈ S, q j, rfl⟩
  have eval_at : ∀ d : ℕ, 2 < d → d % 8 = 1 → (d % 5 = 1 ∨ d % 5 = 4) →
      (∀ j ∈ S, d % q j = 1) →
      ((d / 5 : ℕ) : ℚ) =
        u * (a₁ : ℚ) * (d : ℚ) + u * ((a₂ + a₃ + ∑ j : Fin r, b j : ℤ) : ℚ) := by
    intro d hd2 hd8 hd5 hdS
    have hd_odd : Odd d := Nat.odd_iff.2 (by omega)
    have hd_cop : d.Coprime 5 := by
      rw [Nat.Coprime, Nat.gcd_comm]
      exact Nat.prime_five.coprime_iff_not_dvd.2 (by omega)
    have heq := hodd d hd2 hd_cop hd_odd
    rw [jacobiFloorOddEq_def] at heq
    have hneg : J(-1 | d) = 1 := by
      rw [Nat.jacobiSym_neg_one_eq_ite hd_odd]
      simp [show d % 4 = 1 by omega]
    have hj_all : ∀ j : Fin r, J(ε j * q j | d) = 1 := by
      intro j
      refine jacobiSym_sign_mul_prime_eq_one (hq j) (hε j) hd8 hd5 fun hp2 hp5 ↦ ?_
      exact hdS j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hp2, hp5⟩)
    rw [hneg] at heq
    have hsum : ∑ j : Fin r, b j * J(ε j * q j | d) = ∑ j : Fin r, b j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hj_all j, mul_one]
    rw [hsum] at heq
    rw [heq]
    push_cast
    ring
  have hd1_gt2 : 2 < d₁ := by dsimp [d₁]; omega
  have hd2_gt2 : 2 < d₂ := by dsimp [d₂, d₁]; omega
  have hd3_gt2 : 2 < d₃ := by dsimp [d₃, d₁]; omega
  have hd1_mod8 : d₁ % 8 = 1 := by
    dsimp [d₁]
    rcases h8M with ⟨t, ht⟩
    rw [ht, show 5 * (8 * t) + 1 = 8 * (5 * t) + 1 by ring, Nat.mul_add_mod]
  have hd2_mod8 : d₂ % 8 = 1 := by
    dsimp [d₂, d₁]
    rcases h8M with ⟨t, ht⟩
    rw [ht, show 5 * (8 * t) + 1 + k * (8 * t) = 8 * ((5 + k) * t) + 1 by ring, Nat.mul_add_mod]
  have hd3_mod8 : d₃ % 8 = 1 := by
    dsimp [d₃, d₁]
    rcases h8M with ⟨t, ht⟩
    rw [ht, show 5 * (8 * t) + 1 + 5 * (8 * t) = 8 * (10 * t) + 1 by ring, Nat.mul_add_mod]
  have hd1_mod5 : d₁ % 5 = 1 := by dsimp [d₁]; omega
  have hd2_mod5 : d₂ % 5 = 4 := by
    dsimp [d₂, d₁]
    rw [Nat.add_mod, show (5 * M + 1) % 5 = 1 by omega, hkM_mod5]
  have hd3_mod5 : d₃ % 5 = 1 := by dsimp [d₃, d₁]; omega
  have hq_dvd_M : ∀ j ∈ S, q j ∣ M := by
    intro j hjS
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hjS) 8
  have hd1_S : ∀ j ∈ S, d₁ % q j = 1 := by
    intro j hjS
    have h1lt : 1 < q j := (hq j).one_lt
    rcases hq_dvd_M j hjS with ⟨t, ht⟩
    dsimp [d₁]
    rw [ht, show 5 * (q j * t) + 1 = q j * (5 * t) + 1 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
  have hd2_S : ∀ j ∈ S, d₂ % q j = 1 := by
    intro j hjS
    have h1lt : 1 < q j := (hq j).one_lt
    rcases hq_dvd_M j hjS with ⟨t, ht⟩
    dsimp [d₂, d₁]
    rw [ht, show 5 * (q j * t) + 1 + k * (q j * t) = q j * ((5 + k) * t) + 1 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
  have hd3_S : ∀ j ∈ S, d₃ % q j = 1 := by
    intro j hjS
    have h1lt : 1 < q j := (hq j).one_lt
    rcases hq_dvd_M j hjS with ⟨t, ht⟩
    dsimp [d₃, d₁]
    rw [ht, show 5 * (q j * t) + 1 + 5 * (q j * t) = q j * (10 * t) + 1 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
  have heq1 := eval_at d₁ hd1_gt2 hd1_mod8 (Or.inl hd1_mod5) hd1_S
  have heq2 := eval_at d₂ hd2_gt2 hd2_mod8 (Or.inr hd2_mod5) hd2_S
  have heq3 := eval_at d₃ hd3_gt2 hd3_mod8 (Or.inl hd3_mod5) hd3_S
  have hd1_div : d₁ / 5 = M := by dsimp [d₁]; omega
  have hd3_div : d₃ / 5 = 2 * M := by dsimp [d₃, d₁]; omega
  have hd13_diff : (d₃ : ℚ) - (d₁ : ℚ) = 5 * (M : ℚ) := by
    have : d₃ = d₁ + 5 * M := rfl
    have hq' := congrArg (fun n : ℕ ↦ (n : ℚ)) this
    push_cast at hq'
    linarith
  have hd12_diff : (d₂ : ℚ) - (d₁ : ℚ) = (k : ℚ) * (M : ℚ) := by
    have : d₂ = d₁ + k * M := rfl
    have hq' := congrArg (fun n : ℕ ↦ (n : ℚ)) this
    push_cast at hq'
    linarith
  have hslope : u * (a₁ : ℚ) = 1 / 5 := by
    have hsub :
        ((d₃ / 5 : ℕ) : ℚ) - ((d₁ / 5 : ℕ) : ℚ) = u * (a₁ : ℚ) * ((d₃ : ℚ) - (d₁ : ℚ)) := by
      linarith
    rw [hd1_div, hd3_div, hd13_diff] at hsub
    have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    push_cast at hsub
    have h5M : (5 * (M : ℚ)) * (u * (a₁ : ℚ)) = (5 * (M : ℚ)) * (1 / 5) := by linarith
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hM_ne) h5M
  have hdiff2 :
      ((d₂ / 5 : ℕ) : ℚ) - ((d₁ / 5 : ℕ) : ℚ) = u * (a₁ : ℚ) * ((d₂ : ℚ) - (d₁ : ℚ)) := by
    linarith
  rw [hslope, hd12_diff, hd1_div] at hdiff2
  have hq_nat : 5 * (d₂ / 5) = 5 * M + k * M := by
    have h5q : ((5 * (d₂ / 5) : ℕ) : ℚ) = ((5 * M + k * M : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h5q
  have hmod_nat : d₂ = 5 * (d₂ / 5) + d₂ % 5 := (Nat.div_add_mod d₂ 5).symm
  have hd2_eq : d₂ = 5 * M + 1 + k * M := rfl
  omega

/-- The uniform Jacobi-symbol floor conjecture fails in general (`¬ ∀ e > 1, ...`). -/
theorem not_uniformJacobiFloorConjecture :
    ¬ (∀ e, 1 < e → UniformJacobiFloorConjectureAt e) :=
  fun h ↦ not_uniformJacobiFloorConjectureAt_five (h 5 (by decide))

end CounterexampleAtFive

end Papers.arxiv_2112_11725
