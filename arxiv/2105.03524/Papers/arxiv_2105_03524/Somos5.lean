module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Enste, "Simple proof of the
   integrality of the Somos-5 sequence", arXiv:2105.03524, https://arxiv.org/abs/2105.03524.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2105_03524.ArithmeticLemmas

/-!
# Integrality and Predecessor Coprimality of the Somos-5 Sequence

Formalization of Anton Enste's proof (`arXiv:2105.03524`) that every term of the Somos-5
sequence is a natural number and is coprime to each of its four predecessors.

## Main declarations

- `somos5`: the rational Somos-5 sequence `ℕ → ℚ` defined by `a₀ = a₁ = a₂ = a₃ = a₄ = 1` and
  `aₙ = (aₙ₋₁ aₙ₋₄ + aₙ₋₂ aₙ₋₃) / aₙ₋₅` for `n ≥ 5`.
- `somos5Nat`: the natural-number projection `(somos5 n).num.toNat`.
- `somos5_first_twelve`: verification of the first twelve terms
  `1, 1, 1, 1, 1, 2, 3, 5, 11, 37, 83, 274`.
- `somos5_coprime_step`: inductive coprimality step deriving coprimality of a new Somos-5 term
  with its four predecessors from the shifted Somos-5 product identity.
- `somos5_malouf_identity`, `somos5_malouf_modEq_zero`, `somos5_congruence_step`: five-shift
  algebraic expansion and congruence reduction modulo `aₙ₋₅`.
- `somos5_coprime_two`, `somos5_rat_coprime_two`: every term `aₙ` (`n ≥ 2`) is coprime to `aₙ₋₁`
  and `aₙ₋₂`.
- `somos5_coprime_four`, `somos5_rat_coprime_four`: every term `aₙ` (`n ≥ 4`) is coprime to
  `aₙ₋₁`, `aₙ₋₂`, `aₙ₋₃`, and `aₙ₋₄`.
- `somos5_modEq_zero`, `somos5_dvd_num`: for every `n ≥ 5`,
  `aₙ₋₁ aₙ₋₄ + aₙ₋₂ aₙ₋₃ ≡ 0 [MOD aₙ₋₅]`.
- `somos5_isNat`, `somos5Nat_cast`: every term `somos5 n` of the rational Somos-5 sequence is a
  natural number (`∃ m : ℕ, somos5 n = m`).

## Source correspondence

- `main.tex` (`arXiv:2105.03524`, 2021-05-07):
  - Definition (``, lines 50--57): `somos5`, `somos5_rec`, and `somos5_first_twelve`.
  - Theorem (parts a and b, lines 172--268): `somos5_coprime_step`, `somos5_coprime_two`,
    `somos5_rat_coprime_two`, `somos5_coprime_four`, and `somos5_rat_coprime_four`.
  - Theorem (lines 292--344): `somos5_malouf_identity`, `somos5_malouf_modEq_zero`,
    `somos5_congruence_step`, `somos5_modEq_zero`, `somos5_dvd_num`, `somos5_isNat`, and
    `somos5Nat_cast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03524

/-- The rational Somos-5 sequence `a : ℕ → ℚ`, initialized by `a₀ = a₁ = a₂ = a₃ = a₄ = 1`
and defined recursively for `n ≥ 5` by `aₙ = (aₙ₋₁ aₙ₋₄ + aₙ₋₂ aₙ₋₃) / aₙ₋₅`. -/
@[expose] def somos5 : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | n + 5 =>
    (somos5 (n + 4) * somos5 (n + 1) + somos5 (n + 3) * somos5 (n + 2)) / somos5 n

/-- Definitional unfolding of `somos5`. -/
theorem somos5_def (n : ℕ) :
    somos5 n = match n with
      | 0 => 1
      | 1 => 1
      | 2 => 1
      | 3 => 1
      | 4 => 1
      | k + 5 =>
        (somos5 (k + 4) * somos5 (k + 1) + somos5 (k + 3) * somos5 (k + 2)) / somos5 k := by
  cases n with
  | zero => rfl
  | succ n1 =>
    cases n1 with
    | zero => rfl
    | succ n2 =>
      cases n2 with
      | zero => rfl
      | succ n3 =>
        cases n3 with
        | zero => rfl
        | succ n4 =>
          cases n4 with
          | zero => rfl
          | succ k => rfl

@[simp] theorem somos5_zero : somos5 0 = 1 := rfl
@[simp] theorem somos5_one : somos5 1 = 1 := rfl
@[simp] theorem somos5_two : somos5 2 = 1 := rfl
@[simp] theorem somos5_three : somos5 3 = 1 := rfl
@[simp] theorem somos5_four : somos5 4 = 1 := rfl

@[simp] theorem somos5_succ_five (n : ℕ) :
    somos5 (n + 5) =
      (somos5 (n + 4) * somos5 (n + 1) + somos5 (n + 3) * somos5 (n + 2)) / somos5 n :=
  rfl

/-- Rational recurrence relation `aₙ = (aₙ₋₁ aₙ₋₄ + aₙ₋₂ aₙ₋₃) / aₙ₋₅` for all `n ≥ 5`. -/
theorem somos5_rec {n : ℕ} (hn : 5 ≤ n) :
    somos5 n =
      (somos5 (n - 1) * somos5 (n - 4) + somos5 (n - 2) * somos5 (n - 3)) / somos5 (n - 5) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Evaluation of `somos5 5 = 2`. -/
theorem somos5_five : somos5 5 = 2 := by
  rw [somos5_succ_five 0]
  norm_num

/-- Evaluation of `somos5 6 = 3`. -/
theorem somos5_six : somos5 6 = 3 := by
  rw [somos5_succ_five 1, somos5_five]
  norm_num

/-- Evaluation of `somos5 7 = 5`. -/
theorem somos5_seven : somos5 7 = 5 := by
  rw [somos5_succ_five 2, somos5_six, somos5_five]
  norm_num

/-- Evaluation of `somos5 8 = 11`. -/
theorem somos5_eight : somos5 8 = 11 := by
  rw [somos5_succ_five 3, somos5_seven, somos5_six, somos5_five]
  norm_num

/-- Evaluation of `somos5 9 = 37`. -/
theorem somos5_nine : somos5 9 = 37 := by
  rw [somos5_succ_five 4, somos5_eight, somos5_seven, somos5_six, somos5_five]
  norm_num

/-- Evaluation of `somos5 10 = 83`. -/
theorem somos5_ten : somos5 10 = 83 := by
  rw [somos5_succ_five 5, somos5_nine, somos5_eight, somos5_seven, somos5_six, somos5_five]
  norm_num

/-- Evaluation of `somos5 11 = 274`. -/
theorem somos5_eleven : somos5 11 = 274 := by
  rw [somos5_succ_five 6, somos5_ten, somos5_nine, somos5_eight, somos5_seven, somos5_six]
  norm_num

/-- The first twelve terms `a₀, …, a₁₁` of the Somos-5 sequence are
`1, 1, 1, 1, 1, 2, 3, 5, 11, 37, 83, 274`. -/
theorem somos5_first_twelve :
    [somos5 0, somos5 1, somos5 2, somos5 3, somos5 4, somos5 5,
     somos5 6, somos5 7, somos5 8, somos5 9, somos5 10, somos5 11] =
      [1, 1, 1, 1, 1, 2, 3, 5, 11, 37, 83, 274] := by
  rw [somos5_zero, somos5_one, somos5_two, somos5_three, somos5_four, somos5_five,
      somos5_six, somos5_seven, somos5_eight, somos5_nine, somos5_ten, somos5_eleven]

/-- Natural-number extraction `(somos5 n).num.toNat` of the `n`-th Somos-5 term. -/
@[expose] def somos5Nat (n : ℕ) : ℕ :=
  (somos5 n).num.toNat

/-- Definitional unfolding of `somos5Nat`. -/
theorem somos5Nat_def (n : ℕ) : somos5Nat n = (somos5 n).num.toNat :=
  rfl

/-- Whenever `somos5 n` equals the cast of a natural number `m`, `somos5Nat n = m`. -/
theorem somos5Nat_of_cast_eq {n m : ℕ} (h : somos5 n = (m : ℚ)) : somos5Nat n = m := by
  simp [somos5Nat_def, h]

private theorem somos5Nat_zero : somos5Nat 0 = 1 :=
  somos5Nat_of_cast_eq somos5_zero

private theorem somos5Nat_one : somos5Nat 1 = 1 :=
  somos5Nat_of_cast_eq somos5_one

private theorem somos5Nat_two : somos5Nat 2 = 1 :=
  somos5Nat_of_cast_eq somos5_two

private theorem somos5Nat_three : somos5Nat 3 = 1 :=
  somos5Nat_of_cast_eq somos5_three

private theorem somos5Nat_four : somos5Nat 4 = 1 :=
  somos5Nat_of_cast_eq somos5_four

private theorem somos5Nat_five : somos5Nat 5 = 2 :=
  somos5Nat_of_cast_eq (by simpa using somos5_five)

private theorem somos5Nat_six : somos5Nat 6 = 3 :=
  somos5Nat_of_cast_eq (by simpa using somos5_six)

private theorem somos5Nat_seven : somos5Nat 7 = 5 :=
  somos5Nat_of_cast_eq (by simpa using somos5_seven)

private theorem somos5Nat_eight : somos5Nat 8 = 11 :=
  somos5Nat_of_cast_eq (by simpa using somos5_eight)

private theorem somos5Nat_nine : somos5Nat 9 = 37 :=
  somos5Nat_of_cast_eq (by simpa using somos5_nine)

/-- Inductive coprimality step: if `x₅ * x₀ = x₄ * x₁ + x₃ * x₂` in `ℕ` and consecutive pairs
among `(x₄, x₃, x₂, x₁)` satisfy `gcd(x₄, x₃) = gcd(x₄, x₂) = gcd(x₃, x₁) = gcd(x₂, x₁) = 1`,
then `x₅` is coprime to `x₄`, `x₃`, `x₂`, and `x₁`. -/
theorem somos5_coprime_step {x₀ x₁ x₂ x₃ x₄ x₅ : ℕ}
    (hrec : x₅ * x₀ = x₄ * x₁ + x₃ * x₂)
    (h43 : Nat.gcd x₄ x₃ = 1) (h42 : Nat.gcd x₄ x₂ = 1)
    (h31 : Nat.gcd x₃ x₁ = 1) (h21 : Nat.gcd x₂ x₁ = 1) :
    Nat.gcd x₅ x₄ = 1 ∧ Nat.gcd x₅ x₃ = 1 ∧ Nat.gcd x₅ x₂ = 1 ∧ Nat.gcd x₅ x₁ = 1 := by
  have h13 : Nat.gcd x₁ x₃ = 1 := by rw [Nat.gcd_comm]; exact h31
  have h12 : Nat.gcd x₁ x₂ = 1 := by rw [Nat.gcd_comm]; exact h21
  have hprod : Nat.gcd (x₄ * x₁) (x₃ * x₂) = 1 :=
    (gcd_mul_eq_one_iff x₄ x₁ x₃ x₂).mp ⟨h43, h42, h13, h12⟩
  have hsum1 : Nat.gcd (x₄ * x₁ + x₃ * x₂) (x₃ * x₂) = 1 :=
    (gcd_add_self_left_eq_one_iff (x₄ * x₁) (x₃ * x₂)).mp hprod
  have hrec1 : Nat.gcd (x₅ * x₀) (x₃ * x₂) = 1 := by rwa [hrec]
  obtain ⟨h53, h52, _, _⟩ := (gcd_mul_eq_one_iff x₅ x₀ x₃ x₂).mpr hrec1
  have hsum2 : Nat.gcd (x₄ * x₁) (x₄ * x₁ + x₃ * x₂) = 1 :=
    (gcd_add_self_right_eq_one_iff (x₄ * x₁) (x₃ * x₂)).mp hprod
  have hrec2 : Nat.gcd (x₅ * x₀) (x₄ * x₁) = 1 := by
    rw [Nat.gcd_comm]
    rwa [hrec]
  obtain ⟨h54, h51, _, _⟩ := (gcd_mul_eq_one_iff x₅ x₀ x₄ x₁).mpr hrec2
  exact ⟨h54, h53, h52, h51⟩

/-- Five-shift algebraic identity for Somos-5 windows `(c₀, …, c₉)` corresponding to
`(aₙ₋₁₀, …, aₙ₋₁)`: the product `c₂ * c₁ * (c₉ * c₆ + c₈ * c₇)` is an explicit multiple of `c₅`. -/
theorem somos5_malouf_identity {c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℕ}
    (h0 : c₅ * c₀ = c₄ * c₁ + c₃ * c₂)
    (h1 : c₆ * c₁ = c₅ * c₂ + c₄ * c₃)
    (h2 : c₇ * c₂ = c₆ * c₃ + c₅ * c₄)
    (h3 : c₈ * c₃ = c₇ * c₄ + c₆ * c₅)
    (h4 : c₉ * c₄ = c₈ * c₅ + c₇ * c₆) :
    c₂ * c₁ * (c₉ * c₆ + c₈ * c₇) =
      c₅ * (c₉ * c₂ * c₂ + c₈ * c₄ * c₁ + c₈ * c₃ * c₂ + c₆ * c₆ * c₁ + c₇ * c₆ * c₀) := by
  calc
    c₂ * c₁ * (c₉ * c₆ + c₈ * c₇)
        = c₂ * c₉ * (c₆ * c₁) + c₁ * c₈ * (c₇ * c₂) := by ring
    _ = c₂ * c₉ * (c₅ * c₂ + c₄ * c₃) + c₁ * c₈ * (c₆ * c₃ + c₅ * c₄) := by rw [h1, h2]
    _ = c₅ * (c₉ * c₂ * c₂ + c₈ * c₄ * c₁) + c₂ * c₃ * (c₉ * c₄) + c₁ * c₆ * (c₈ * c₃) := by
        ring
    _ = c₅ * (c₉ * c₂ * c₂ + c₈ * c₄ * c₁) + c₂ * c₃ * (c₈ * c₅ + c₇ * c₆) +
          c₁ * c₆ * (c₇ * c₄ + c₆ * c₅) := by rw [h4, h3]
    _ = c₅ * (c₉ * c₂ * c₂ + c₈ * c₄ * c₁ + c₈ * c₃ * c₂ + c₆ * c₆ * c₁) +
          c₇ * c₆ * (c₄ * c₁ + c₃ * c₂) := by ring
    _ = c₅ * (c₉ * c₂ * c₂ + c₈ * c₄ * c₁ + c₈ * c₃ * c₂ + c₆ * c₆ * c₁) +
          c₇ * c₆ * (c₅ * c₀) := by rw [← h0]
    _ = c₅ * (c₉ * c₂ * c₂ + c₈ * c₄ * c₁ + c₈ * c₃ * c₂ + c₆ * c₆ * c₁ + c₇ * c₆ * c₀) := by
        ring

/-- Congruence consequence of `somos5_malouf_identity`: under the five shifted Somos-5 relations,
`c₂ * c₁ * (c₉ * c₆ + c₈ * c₇) ≡ 0 [MOD c₅]`. -/
theorem somos5_malouf_modEq_zero {c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℕ}
    (h0 : c₅ * c₀ = c₄ * c₁ + c₃ * c₂)
    (h1 : c₆ * c₁ = c₅ * c₂ + c₄ * c₃)
    (h2 : c₇ * c₂ = c₆ * c₃ + c₅ * c₄)
    (h3 : c₈ * c₃ = c₇ * c₄ + c₆ * c₅)
    (h4 : c₉ * c₄ = c₈ * c₅ + c₇ * c₆) :
    c₂ * c₁ * (c₉ * c₆ + c₈ * c₇) ≡ 0 [MOD c₅] := by
  rw [Nat.modEq_zero_iff_dvd]
  exact ⟨_, somos5_malouf_identity h0 h1 h2 h3 h4⟩

/-- Inductive congruence step for Somos-5 integrality: if `(c₀, …, c₉)` satisfy the five shifted
Somos-5 relations and `Nat.gcd c₅ c₂ = 1`, `Nat.gcd c₅ c₁ = 1`, then
`c₉ * c₆ + c₈ * c₇ ≡ 0 [MOD c₅]` and `c₅ ∣ c₉ * c₆ + c₈ * c₇`. -/
theorem somos5_congruence_step {c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℕ}
    (h0 : c₅ * c₀ = c₄ * c₁ + c₃ * c₂)
    (h1 : c₆ * c₁ = c₅ * c₂ + c₄ * c₃)
    (h2 : c₇ * c₂ = c₆ * c₃ + c₅ * c₄)
    (h3 : c₈ * c₃ = c₇ * c₄ + c₆ * c₅)
    (h4 : c₉ * c₄ = c₈ * c₅ + c₇ * c₆)
    (hg52 : Nat.gcd c₅ c₂ = 1) (hg51 : Nat.gcd c₅ c₁ = 1) :
    c₉ * c₆ + c₈ * c₇ ≡ 0 [MOD c₅] ∧ c₅ ∣ c₉ * c₆ + c₈ * c₇ := by
  have hg5_prod : Nat.gcd c₅ (c₂ * c₁) = 1 :=
    (gcd_mul_right_eq_one_iff c₅ c₂ c₁).mp ⟨hg52, hg51⟩
  have hg_prod5 : Nat.gcd (c₂ * c₁) c₅ = 1 := by
    rw [Nat.gcd_comm]
    exact hg5_prod
  have hprod_mod : (c₉ * c₆ + c₈ * c₇) * (c₂ * c₁) ≡ 0 [MOD c₅] := by
    rw [mul_comm]
    exact somos5_malouf_modEq_zero h0 h1 h2 h3 h4
  have hmod : c₉ * c₆ + c₈ * c₇ ≡ 0 [MOD c₅] :=
    (mul_modEq_zero_iff_of_gcd_eq_one hg_prod5).1.mpr hprod_mod
  exact ⟨hmod, Nat.modEq_zero_iff_dvd.mp hmod⟩

private theorem somos5Nat_mul_of_cast {m : ℕ}
    (hpos : 0 < somos5Nat m)
    (hc0 : (somos5Nat m : ℚ) = somos5 m)
    (hc1 : (somos5Nat (m + 1) : ℚ) = somos5 (m + 1))
    (hc2 : (somos5Nat (m + 2) : ℚ) = somos5 (m + 2))
    (hc3 : (somos5Nat (m + 3) : ℚ) = somos5 (m + 3))
    (hc4 : (somos5Nat (m + 4) : ℚ) = somos5 (m + 4))
    (hc5 : (somos5Nat (m + 5) : ℚ) = somos5 (m + 5)) :
    somos5Nat (m + 5) * somos5Nat m =
      somos5Nat (m + 4) * somos5Nat (m + 1) + somos5Nat (m + 3) * somos5Nat (m + 2) := by
  have hq : somos5 (m + 5) * somos5 m =
      somos5 (m + 4) * somos5 (m + 1) + somos5 (m + 3) * somos5 (m + 2) := by
    rw [somos5_succ_five m]
    have hne : somos5 m ≠ 0 := by
      rw [← hc0]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    exact div_mul_cancel₀ _ hne
  exact Nat.cast_injective (R := ℚ) (by
    push_cast
    rw [hc5, hc0, hc4, hc1, hc3, hc2]
    exact hq)

private theorem somos5_nat_and_coprime_aux (n : ℕ) :
    0 < somos5Nat n ∧
      (somos5Nat n : ℚ) = somos5 n ∧
      (2 ≤ n → Nat.gcd (somos5Nat n) (somos5Nat (n - 1)) = 1 ∧
        Nat.gcd (somos5Nat n) (somos5Nat (n - 2)) = 1) ∧
      (4 ≤ n → Nat.gcd (somos5Nat n) (somos5Nat (n - 1)) = 1 ∧
        Nat.gcd (somos5Nat n) (somos5Nat (n - 2)) = 1 ∧
        Nat.gcd (somos5Nat n) (somos5Nat (n - 3)) = 1 ∧
        Nat.gcd (somos5Nat n) (somos5Nat (n - 4)) = 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · refine ⟨by simp [somos5Nat_zero], by simp [somos5Nat_zero], by omega, by omega⟩
    · refine ⟨by simp [somos5Nat_one], by simp [somos5Nat_one], by omega, by omega⟩
    · refine ⟨by simp [somos5Nat_two], by simp [somos5Nat_two], ?_, by omega⟩
      intro _
      simp [somos5Nat_two, somos5Nat_one, somos5Nat_zero]
    · refine ⟨by simp [somos5Nat_three], by simp [somos5Nat_three], ?_, by omega⟩
      intro _
      simp [somos5Nat_three, somos5Nat_two, somos5Nat_one]
    · refine ⟨by simp [somos5Nat_four], by simp [somos5Nat_four], ?_, ?_⟩
      · intro _; simp [somos5Nat_four, somos5Nat_three, somos5Nat_two]
      · intro _
        simp [somos5Nat_four, somos5Nat_three, somos5Nat_two, somos5Nat_one, somos5Nat_zero]
    · refine ⟨by simp [somos5Nat_five], ?_, ?_, ?_⟩
      · rw [somos5Nat_five, somos5_five]; norm_num
      · intro _; simp [somos5Nat_five, somos5Nat_four, somos5Nat_three]
      · intro _
        simp [somos5Nat_five, somos5Nat_four, somos5Nat_three, somos5Nat_two, somos5Nat_one]
    · refine ⟨by simp [somos5Nat_six], ?_, ?_, ?_⟩
      · rw [somos5Nat_six, somos5_six]; norm_num
      · intro _; simp [somos5Nat_six, somos5Nat_five, somos5Nat_four]
      · intro _
        simp [somos5Nat_six, somos5Nat_five, somos5Nat_four, somos5Nat_three, somos5Nat_two]
    · refine ⟨by simp [somos5Nat_seven], ?_, ?_, ?_⟩
      · rw [somos5Nat_seven, somos5_seven]; norm_num
      · intro _; simp [somos5Nat_seven, somos5Nat_six, somos5Nat_five]
      · intro _
        simp [somos5Nat_seven, somos5Nat_six, somos5Nat_five, somos5Nat_four, somos5Nat_three]
    · refine ⟨by simp [somos5Nat_eight], ?_, ?_, ?_⟩
      · rw [somos5Nat_eight, somos5_eight]; norm_num
      · intro _; simp [somos5Nat_eight, somos5Nat_seven, somos5Nat_six]
      · intro _
        simp [somos5Nat_eight, somos5Nat_seven, somos5Nat_six, somos5Nat_five, somos5Nat_four]
    · refine ⟨by simp [somos5Nat_nine], ?_, ?_, ?_⟩
      · rw [somos5Nat_nine, somos5_nine]; norm_num
      · intro _; simp [somos5Nat_nine, somos5Nat_eight, somos5Nat_seven]
      · intro _
        simp [somos5Nat_nine, somos5Nat_eight, somos5Nat_seven, somos5Nat_six, somos5Nat_five]
    · obtain ⟨hp0, hc0, _, _⟩ := ih k (by omega)
      obtain ⟨hp1, hc1, _, _⟩ := ih (k + 1) (by omega)
      obtain ⟨hp2, hc2, _, _⟩ := ih (k + 2) (by omega)
      obtain ⟨hp3, hc3, _, _⟩ := ih (k + 3) (by omega)
      obtain ⟨hp4, hc4, _, _⟩ := ih (k + 4) (by omega)
      obtain ⟨hp5, hc5, _, hcop5_4⟩ := ih (k + 5) (by omega)
      obtain ⟨hp6, hc6, _, _⟩ := ih (k + 6) (by omega)
      obtain ⟨hp7, hc7, hcop7_2, _⟩ := ih (k + 7) (by omega)
      obtain ⟨hp8, hc8, hcop8_2, _⟩ := ih (k + 8) (by omega)
      obtain ⟨hp9, hc9, hcop9_2, _⟩ := ih (k + 9) (by omega)
      have hr0 := somos5Nat_mul_of_cast hp0 hc0 hc1 hc2 hc3 hc4 hc5
      have hr1 := somos5Nat_mul_of_cast hp1 hc1 hc2 hc3 hc4 hc5 hc6
      have hr2 := somos5Nat_mul_of_cast hp2 hc2 hc3 hc4 hc5 hc6 hc7
      have hr3 := somos5Nat_mul_of_cast hp3 hc3 hc4 hc5 hc6 hc7 hc8
      have hr4 := somos5Nat_mul_of_cast hp4 hc4 hc5 hc6 hc7 hc8 hc9
      obtain ⟨_, _, hg52, hg51⟩ := hcop5_4 (by omega)
      have hdvd : somos5Nat (k + 5) ∣
          somos5Nat (k + 9) * somos5Nat (k + 6) + somos5Nat (k + 8) * somos5Nat (k + 7) :=
        (somos5_congruence_step hr0 hr1 hr2 hr3 hr4 hg52 hg51).2
      set num := somos5Nat (k + 9) * somos5Nat (k + 6) + somos5Nat (k + 8) * somos5Nat (k + 7)
      set q := num / somos5Nat (k + 5)
      have hq_mul : q * somos5Nat (k + 5) = num := Nat.div_mul_cancel hdvd
      have hq_cast : somos5 (k + 10) = (q : ℚ) := by
        rw [somos5_succ_five (k + 5), ← hc9, ← hc6, ← hc8, ← hc7, ← hc5]
        have hne5 : (somos5Nat (k + 5) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp5)
        rw [div_eq_iff hne5]
        exact_mod_cast hq_mul.symm
      have h10_eq : somos5Nat (k + 10) = q := somos5Nat_of_cast_eq hq_cast
      have hc10 : (somos5Nat (k + 10) : ℚ) = somos5 (k + 10) := by
        rw [h10_eq, hq_cast]
      have hnum_pos : 0 < num := Nat.add_pos_left (Nat.mul_pos hp9 hp6) _
      have hp10 : 0 < somos5Nat (k + 10) := by
        rw [h10_eq]
        exact Nat.div_pos (Nat.le_of_dvd hnum_pos hdvd) hp5
      have hr5 : somos5Nat (k + 10) * somos5Nat (k + 5) = num := by
        rw [h10_eq]
        exact hq_mul
      obtain ⟨hg98, hg97⟩ := hcop9_2 (by omega)
      obtain ⟨_, hg86⟩ := hcop8_2 (by omega)
      obtain ⟨hg76, _⟩ := hcop7_2 (by omega)
      obtain ⟨hg10_9, hg10_8, hg10_7, hg10_6⟩ :=
        somos5_coprime_step hr5 hg98 hg97 hg86 hg76
      refine ⟨hp10, hc10, ?_, ?_⟩
      · intro _
        exact ⟨hg10_9, hg10_8⟩
      · intro _
        exact ⟨hg10_9, hg10_8, hg10_7, hg10_6⟩

/-- Every term `somos5Nat n` of the Somos-5 sequence is strictly positive. -/
theorem somos5Nat_pos (n : ℕ) : 0 < somos5Nat n :=
  (somos5_nat_and_coprime_aux n).1

/-- Casting `somos5Nat n` to `ℚ` recovers the rational Somos-5 term `somos5 n`. -/
@[simp]
theorem somos5Nat_cast (n : ℕ) : (somos5Nat n : ℚ) = somos5 n :=
  (somos5_nat_and_coprime_aux n).2.1

/-- Every term `somos5 n` of the rational Somos-5 sequence is strictly positive. -/
theorem somos5_pos (n : ℕ) : 0 < somos5 n := by
  rw [← somos5Nat_cast n]
  exact Nat.cast_pos.mpr (somos5Nat_pos n)

/-- Every term `somos5 n` of the rational Somos-5 sequence is a natural number. -/
theorem somos5_isNat (n : ℕ) : ∃ m : ℕ, somos5 n = (m : ℚ) :=
  ⟨somos5Nat n, (somos5Nat_cast n).symm⟩

/-- Integer product form of the Somos-5 recurrence: for all `n ≥ 5`,
`aₙ * aₙ₋₅ = aₙ₋₁ * aₙ₋₄ + aₙ₋₂ * aₙ₋₃`. -/
theorem somos5Nat_mul_rec {n : ℕ} (hn : 5 ≤ n) :
    somos5Nat n * somos5Nat (n - 5) =
      somos5Nat (n - 1) * somos5Nat (n - 4) + somos5Nat (n - 2) * somos5Nat (n - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact somos5Nat_mul_of_cast (somos5Nat_pos k) (somos5Nat_cast k)
    (somos5Nat_cast (k + 1)) (somos5Nat_cast (k + 2)) (somos5Nat_cast (k + 3))
    (somos5Nat_cast (k + 4)) (somos5Nat_cast (k + 5))

/-- Divisibility relation for the Somos-5 numerator: for every `n ≥ 5`,
`aₙ₋₁ aₙ₋₄ + aₙ₋₂ aₙ₋₃ ≡ 0 [MOD aₙ₋₅]`. -/
theorem somos5_modEq_zero {n : ℕ} (hn : 5 ≤ n) :
    somos5Nat (n - 1) * somos5Nat (n - 4) + somos5Nat (n - 2) * somos5Nat (n - 3) ≡
      0 [MOD somos5Nat (n - 5)] := by
  rw [Nat.modEq_zero_iff_dvd]
  exact ⟨somos5Nat n, (somos5Nat_mul_rec hn).symm.trans (mul_comm _ _)⟩

/-- Divisibility form of the Somos-5 numerator relation: for every `n ≥ 5`,
`aₙ₋₅ ∣ aₙ₋₁ aₙ₋₄ + aₙ₋₂ aₙ₋₃`. -/
theorem somos5_dvd_num {n : ℕ} (hn : 5 ≤ n) :
    somos5Nat (n - 5) ∣
      somos5Nat (n - 1) * somos5Nat (n - 4) + somos5Nat (n - 2) * somos5Nat (n - 3) :=
  Nat.modEq_zero_iff_dvd.mp (somos5_modEq_zero hn)

/-- Each term `aₙ` (`n ≥ 2`) of the Somos-5 sequence is coprime to its two predecessors `aₙ₋₁`
and `aₙ₋₂`. -/
theorem somos5_coprime_two {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (somos5Nat n) (somos5Nat (n - 1)) = 1 ∧
      Nat.gcd (somos5Nat n) (somos5Nat (n - 2)) = 1 :=
  (somos5_nat_and_coprime_aux n).2.2.1 hn

/-- Rational-sequence formulation of two-predecessor coprimality: for every `n ≥ 2`, the three
rational terms `somos5 n`, `somos5 (n - 1)`, `somos5 (n - 2)` are casts of natural numbers
`m, m₁, m₂` such that `m` is coprime to `m₁` and `m₂`. -/
theorem somos5_rat_coprime_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ m m₁ m₂ : ℕ,
      somos5 n = (m : ℚ) ∧
      somos5 (n - 1) = (m₁ : ℚ) ∧
      somos5 (n - 2) = (m₂ : ℚ) ∧
      Nat.gcd m m₁ = 1 ∧
      Nat.gcd m m₂ = 1 := by
  obtain ⟨h1, h2⟩ := somos5_coprime_two hn
  exact ⟨somos5Nat n, somos5Nat (n - 1), somos5Nat (n - 2),
    (somos5Nat_cast n).symm, (somos5Nat_cast (n - 1)).symm, (somos5Nat_cast (n - 2)).symm, h1, h2⟩

/-- Each term `aₙ` (`n ≥ 4`) of the Somos-5 sequence is coprime to its four predecessors `aₙ₋₁`,
`aₙ₋₂`, `aₙ₋₃`, and `aₙ₋₄`. -/
theorem somos5_coprime_four {n : ℕ} (hn : 4 ≤ n) :
    Nat.gcd (somos5Nat n) (somos5Nat (n - 1)) = 1 ∧
      Nat.gcd (somos5Nat n) (somos5Nat (n - 2)) = 1 ∧
      Nat.gcd (somos5Nat n) (somos5Nat (n - 3)) = 1 ∧
      Nat.gcd (somos5Nat n) (somos5Nat (n - 4)) = 1 :=
  (somos5_nat_and_coprime_aux n).2.2.2 hn

/-- Rational-sequence formulation of predecessor coprimality: for every `n ≥ 4`, the five rational
terms `somos5 n, …, somos5 (n - 4)` are casts of natural numbers `m, m₁, m₂, m₃, m₄` such that
`m` is coprime to each of `m₁, m₂, m₃, m₄`. -/
theorem somos5_rat_coprime_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ m m₁ m₂ m₃ m₄ : ℕ,
      somos5 n = (m : ℚ) ∧
      somos5 (n - 1) = (m₁ : ℚ) ∧
      somos5 (n - 2) = (m₂ : ℚ) ∧
      somos5 (n - 3) = (m₃ : ℚ) ∧
      somos5 (n - 4) = (m₄ : ℚ) ∧
      Nat.gcd m m₁ = 1 ∧
      Nat.gcd m m₂ = 1 ∧
      Nat.gcd m m₃ = 1 ∧
      Nat.gcd m m₄ = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := somos5_coprime_four hn
  exact ⟨somos5Nat n, somos5Nat (n - 1), somos5Nat (n - 2), somos5Nat (n - 3), somos5Nat (n - 4),
    (somos5Nat_cast n).symm, (somos5Nat_cast (n - 1)).symm, (somos5Nat_cast (n - 2)).symm,
    (somos5Nat_cast (n - 3)).symm, (somos5Nat_cast (n - 4)).symm, h1, h2, h3, h4⟩

end Papers.arxiv_2105_03524
