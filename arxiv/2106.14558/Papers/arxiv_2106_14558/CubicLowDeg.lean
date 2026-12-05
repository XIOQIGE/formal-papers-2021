module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szabolcs Tengely, Maciej Ulas, "Diophantine
   problems related to cyclic cubic and quartic fields", arXiv:2106.14558,
   https://arxiv.org/abs/2106.14558v1, DOI: https://doi.org/10.1016/j.jnt.2022.01.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14558.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Low-Degree Solutions to the Cubic Congruence

Formalization of Sections 2.1–2.3 of Szabolcs Tengely and Maciej Ulas, *Diophantine problems related
to cyclic cubic and quartic fields* (`arXiv:2106.14558`), under standard Lean axioms:

1. **Polynomial helpers**: explicit coefficient forms for degree `≤ 3` polynomials and depressed
   degree-2 polynomials (`eq_C_mul_X_sq_add_C_of_isDepressed_deg_two`), remainder reduction modulo
   `C a₂ * X ^ 2 + C a₀` (`dvd_mod_quad_of_even`), and rational non-solvability lemmas.
2. **Section 2.1 ($\deg f = 1$)**: the three canonical non-trivial solutions `(t, -t - 1)`,
   `(t, -t^2 + t - 1)`, `(t, -t^3 - 1)` from equation (5), constant-right characterization
   (`eq_neg_one_of_isCubicCongSol_natDegree_zero`), and full classification
   (`cubic_deg_one_classification`).
3. **Section 2.2 ($\deg f = \deg g = 2$)**: the `b₁ = 0` trivial-family reduction
   (`cubic_deg_two_two_even_eq_neg_sub_one`), full classification Theorem 2.1 for
   `((t^2 - t + 1)/2, (t^2 + t + 1)/2)` (`cubic_deg_two_two_classification`), and Corollary 2.2
   for $f^3 + g^3 + 8 \equiv 0 \pmod{fg}$ (`cubic_eight_deg_two_two`).
4. **Section 2.3 ($\deg f = 2, \deg g = 3$)**: full classification Theorem 2.3 for
   `(-t^2, t^3 - 1)` (`cubic_deg_two_three_classification`).

## Main declarations

- `eq_C_mul_X_sq_add_C_of_isDepressed_deg_two`, `eq_C_quad_of_natDegree_two`,
  `eq_C_cubic_of_natDegree_three`, `dvd_mod_quad_of_even`
- `cubic_rat_cube_add_one_eq_zero`, `quad_no_rat_sol_one_sub_one`
- `cubicSol11`, `cubicSol12`, `cubicSol13`, `cubic_deg_one_classification`
- `cubicSol22`, `cubicSol22Alt`, `cubic_deg_two_two_even_eq_neg_sub_one`,
  `cubic_deg_two_two_classification`, `IsCubicEightCongSol`, `cubic_eight_deg_two_two`
- `cubicSol23`, `isNonTrivialCubicSol_cubicSol23`, `cubic_deg_two_three_classification`

## Source correspondence

- Section 2.1 (equation (5)): `cubicSol11`, `cubicSol12`, `cubicSol13`,
  `cubic_deg_one_classification`, `isCubicCongSol_neg_one_right`,
  `eq_neg_one_of_isCubicCongSol_natDegree_zero`.
- Section 2.2 (equation (6), Theorem 2.1, Corollary 2.2): `cubicSol22`,
  `cubic_deg_two_two_even_eq_neg_sub_one`, `cubic_deg_two_two_classification`,
  `IsCubicEightCongSol`, `isCubicEightCongSol_iff_half`, `cubic_eight_deg_two_two`.
- Section 2.3 (equation (7), Theorem 2.3): `cubicSol23`, `isNonTrivialCubicSol_cubicSol23`,
  `cubicLambda_cubicSol23`, `cubic_deg_two_three_classification`.
-/

public section

open Polynomial

namespace Papers.arxiv_2106_14558

/-! ## Rational Equation and Polynomial Coefficient Helpers -/

/-- The only rational solution to $r^3 + 1 = 0$ is $r = -1$. -/
theorem cubic_rat_cube_add_one_eq_zero : ∀ r : ℚ, r ^ 3 + 1 = 0 → r = -1 := by
  intro r hr
  have hfac : (r + 1) * ((2 * r - 1) ^ 2 + 3) = 4 * (r ^ 3 + 1) := by ring
  rw [hr, mul_zero] at hfac
  have hpos : (0 : ℚ) < (2 * r - 1) ^ 2 + 3 := by positivity
  rcases mul_eq_zero.mp hfac with h0 | h0
  · linarith
  · linarith

/-- The only rational solution to $r^3 = 1$ is $r = 1$. -/
theorem cubic_rat_cube_eq_one : ∀ r : ℚ, r ^ 3 = 1 → r = 1 := by
  intro r hr
  have h := cubic_rat_cube_add_one_eq_zero (-r) (by linear_combination -hr)
  linarith

/-- The only rational solution to $a^2 - ab + b^2 = 0$ is $(0, 0)$. -/
theorem quad_no_rat_sol_one_sub_one : ∀ a b : ℚ, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hsq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * hab
  have hb2 : 3 * b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg b]
  subst hb
  have ha : a = 0 := by nlinarith [sq_nonneg a]
  exact ⟨ha, rfl⟩

/-- No rational number has square `13`. -/
lemma not_exists_sq_eq_thirteen : ¬ ∃ x : ℚ, x ^ 2 = 13 := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hv := congrArg (padicValRat 13) hx
  rw [padicValRat.pow, show (13 : ℚ) = ((13 : ℕ) : ℚ) by norm_num,
    padicValRat.self (by decide)] at hv
  omega

private lemma ne_zero_of_natDegree_eq {f : ℚ[X]} {n : ℕ} (hn : 1 ≤ n) (hf : f.natDegree = n) :
    f ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by omega)

private lemma coeff_natDegree_ne_zero {f : ℚ[X]} {n : ℕ} (hn : 1 ≤ n) (hf : f.natDegree = n) :
    f.coeff n ≠ 0 := by
  rw [← hf]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_eq hn hf)

/-- Explicit coefficient expansion of a polynomial of degree `≤ 1`. -/
lemma eq_C_linear_of_natDegree_le_one {f : ℚ[X]} (hf : f.natDegree ≤ 1) :
    f = C (f.coeff 1) * X + C (f.coeff 0) := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

/-- Explicit coefficient expansion of a degree-1 polynomial. -/
theorem eq_C_linear_of_natDegree_one {f : ℚ[X]} (hf : f.natDegree = 1) :
    f = C (f.coeff 1) * X + C (f.coeff 0) :=
  eq_C_linear_of_natDegree_le_one hf.le

/-- Explicit coefficient expansion of a polynomial of degree `≤ 2`. -/
lemma eq_C_quad_of_natDegree_le_two {f : ℚ[X]} (hf : f.natDegree ≤ 2) :
    f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

/-- Explicit coefficient expansion of a degree-2 polynomial. -/
theorem eq_C_quad_of_natDegree_two {f : ℚ[X]} (hf : f.natDegree = 2) :
    f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) :=
  eq_C_quad_of_natDegree_le_two hf.le

/-- Explicit coefficient expansion of a polynomial of degree `≤ 3`. -/
lemma eq_C_cubic_of_natDegree_le_three {f : ℚ[X]} (hf : f.natDegree ≤ 3) :
    f = C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext k
  rcases k with _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

/-- Explicit coefficient expansion of a degree-3 polynomial. -/
theorem eq_C_cubic_of_natDegree_three {f : ℚ[X]} (hf : f.natDegree = 3) :
    f = C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) :=
  eq_C_cubic_of_natDegree_le_three hf.le

/-- A depressed degree-2 polynomial over `ℚ` has the form `C a₂ * X ^ 2 + C a₀` with
`a₂ ≠ 0`. -/
theorem eq_C_mul_X_sq_add_C_of_isDepressed_deg_two {f : ℚ[X]}
    (hf : f.natDegree = 2) (hd : IsDepressed f) :
    f = C (f.coeff 2) * X ^ 2 + C (f.coeff 0) ∧ f.coeff 2 ≠ 0 := by
  have h1 : f.coeff 1 = 0 := by
    have hdep := (isDepressed_iff f).mp hd (by omega)
    simpa [hf] using hdep
  have hquad := eq_C_quad_of_natDegree_two hf
  rw [h1, C_0, zero_mul, add_zero] at hquad
  exact ⟨hquad, coeff_natDegree_ne_zero (by omega) hf⟩

private lemma natDegree_C_mul_X_sq_add_C {a₂ : ℚ} (ha₂ : a₂ ≠ 0) (a₀ : ℚ) :
    (C a₂ * X ^ 2 + C a₀).natDegree = 2 := by
  have h2 : (C a₂ * X ^ 2).natDegree = 2 := by simp [natDegree_C_mul ha₂]
  have h0 : (C a₀).natDegree = 0 := natDegree_C a₀
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h2, h0]; decide), h2]

private lemma natDegree_C_mul_X_add_C {a₁ : ℚ} (ha₁ : a₁ ≠ 0) (a₀ : ℚ) :
    (C a₁ * X + C a₀).natDegree = 1 := by
  have h1 : (C a₁ * X).natDegree = 1 := by simp [natDegree_C_mul ha₁]
  have h0 : (C a₀).natDegree = 0 := natDegree_C a₀
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1, h0]; decide), h1]

private lemma linear_eq_zero_iff {c₁ c₀ : ℚ} : C c₁ * X + C c₀ = 0 ↔ c₁ = 0 ∧ c₀ = 0 := by
  constructor
  · intro h
    have h1 : c₁ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 1) h
    have h0 : c₀ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 0) h
    exact ⟨h1, h0⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma quad_eq_zero_iff {c₂ c₁ c₀ : ℚ} :
    C c₂ * X ^ 2 + C c₁ * X + C c₀ = 0 ↔ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  constructor
  · intro h
    have h2 : c₂ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 2) h
    have h1 : c₁ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 1) h
    have h0 : c₀ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 0) h
    exact ⟨h2, h1, h0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

private lemma cubic_eq_zero_iff {c₃ c₂ c₁ c₀ : ℚ} :
    C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ = 0 ↔
      c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  constructor
  · intro h
    have h3 : c₃ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 3) h
    have h2 : c₂ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 2) h
    have h1 : c₁ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 1) h
    have h0 : c₀ = 0 := by simpa using congrArg (fun p : ℚ[X] => p.coeff 0) h
    exact ⟨h3, h2, h1, h0⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp

private lemma natDegree_quad_le_two (c₂ c₁ c₀ : ℚ) :
    (C c₂ * X ^ 2 + C c₁ * X + C c₀).natDegree ≤ 2 := by
  have h2 : (C c₂ * X ^ 2).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow 2).le
  have h1 : (C c₁ * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X.le
  have h0 : (C c₀).natDegree = 0 := natDegree_C c₀
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h2 (by omega)))
    (by omega))

private lemma C_half_mul_two : C (1 / 2 : ℚ) * 2 = 1 := by
  rw [← C_ofNat, ← C_mul]
  norm_num

private lemma C_half_sq_mul_four : C (1 / 2 : ℚ) ^ 2 * 4 = 1 := by
  calc
    C (1 / 2 : ℚ) ^ 2 * 4 = (C (1 / 2 : ℚ) * 2) ^ 2 := by ring
    _ = 1 := by rw [C_half_mul_two, one_pow]

private lemma C_half_cube_mul_eight : C (1 / 2 : ℚ) ^ 3 * 8 = 1 := by
  calc
    C (1 / 2 : ℚ) ^ 3 * 8 = (C (1 / 2 : ℚ) * 2) ^ 3 := by ring
    _ = 1 := by rw [C_half_mul_two, one_pow]

private lemma C_half_cube_mul_two : C (1 / 2 : ℚ) ^ 3 * 2 = C (1 / 2 : ℚ) ^ 2 := by
  calc
    C (1 / 2 : ℚ) ^ 3 * 2 = C (1 / 2 : ℚ) ^ 2 * (C (1 / 2 : ℚ) * 2) := by ring
    _ = C (1 / 2 : ℚ) ^ 2 := by rw [C_half_mul_two, mul_one]

private lemma C_mul_C_inv_X_pow (a c : ℚ) (k : ℕ) :
    C a * (C c⁻¹ * X) ^ k = C (a / c ^ k) * X ^ k := by
  rw [mul_pow, ← mul_assoc, ← C_pow, ← C_mul, div_eq_mul_inv, inv_pow]

/-- General divisibility characterization by an explicit low-degree remainder: if `r` has degree
`< f.natDegree` (or `r = 0`) with `f ∣ p - r`, then `f ∣ p` iff `r = 0`. -/
lemma dvd_iff_remainder_eq_zero {f p r : ℚ[X]}
    (hr_deg : r = 0 ∨ r.natDegree < f.natDegree) (hdvd : f ∣ p - r) :
    f ∣ p ↔ r = 0 := by
  constructor
  · intro hp
    have hfr : f ∣ r := by
      have hsub := dvd_sub hp hdvd
      simpa using hsub
    rcases hr_deg with rfl | hlt
    · rfl
    · by_contra hr0
      have hle := natDegree_le_of_dvd hfr hr0
      omega
  · intro hr
    rw [hr, sub_zero] at hdvd
    exact hdvd

/-- For `f = C a₂ * X ^ 2 + C a₀` (`a₂ ≠ 0`), if `p - (C c₁ * X + C c₀)` is divisible by
`X ^ 2 + C (a₀ / a₂)`, then `f ∣ p` if and only if `c₁ = 0 ∧ c₀ = 0`. -/
theorem dvd_mod_quad_of_even {a₂ a₀ c₁ c₀ : ℚ} (ha₂ : a₂ ≠ 0) {p : ℚ[X]}
    (hdvd : X ^ 2 + C (a₀ / a₂) ∣ p - (C c₁ * X + C c₀)) :
    C a₂ * X ^ 2 + C a₀ ∣ p ↔ c₁ = 0 ∧ c₀ = 0 := by
  have hfac : C a₂ * X ^ 2 + C a₀ = C a₂ * (X ^ 2 + C (a₀ / a₂)) := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ _ ha₂]
  have hdeg : (C a₂ * X ^ 2 + C a₀).natDegree = 2 := natDegree_C_mul_X_sq_add_C ha₂ a₀
  have hdvd_f : C a₂ * X ^ 2 + C a₀ ∣ p - (C c₁ * X + C c₀) := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨C a₂⁻¹ * q, ?_⟩
    rw [hq, hfac]
    have hmul : C a₂ * (X ^ 2 + C (a₀ / a₂)) * (C a₂⁻¹ * q) =
        (C a₂ * C a₂⁻¹) * ((X ^ 2 + C (a₀ / a₂)) * q) := by ring
    rw [hmul, ← C_mul, mul_inv_cancel₀ ha₂, C_1, one_mul]
  have hr_deg :
      C c₁ * X + C c₀ = 0 ∨ (C c₁ * X + C c₀).natDegree < (C a₂ * X ^ 2 + C a₀).natDegree := by
    rw [hdeg]
    right
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    rw [natDegree_C, max_eq_left (Nat.zero_le _)]
    by_cases hc₁ : c₁ = 0
    · simp [hc₁]
    · simp [natDegree_C_mul hc₁]
  rw [dvd_iff_remainder_eq_zero hr_deg hdvd_f, linear_eq_zero_iff]

/-- Divisibility of `g ^ 3 + 1` by `C a₂ * X ^ 2 + C a₀` (`a₂ ≠ 0`), where `g` reduces modulo
`X ^ 2 + C (a₀ / a₂)` to `C B * X + C A`. -/
lemma dvd_cube_add_one_of_quad_even {a₂ a₀ A B : ℚ} (ha₂ : a₂ ≠ 0) {g : ℚ[X]}
    (hg : X ^ 2 + C (a₀ / a₂) ∣ g - (C B * X + C A)) :
    C a₂ * X ^ 2 + C a₀ ∣ g ^ 3 + 1 ↔
      B * (3 * A ^ 2 - (a₀ / a₂) * B ^ 2) = 0 ∧
        A ^ 3 - 3 * (a₀ / a₂) * A * B ^ 2 + 1 = 0 := by
  set u : ℚ := a₀ / a₂
  set r : ℚ[X] := C B * X + C A
  have hg3 : X ^ 2 + C u ∣ g ^ 3 - r ^ 3 := by
    have hid : g ^ 3 - r ^ 3 = (g - r) * (g ^ 2 + g * r + r ^ 2) := by ring
    rw [hid]
    exact dvd_mul_of_dvd_left hg _
  have hr3 : X ^ 2 + C u ∣
      (r ^ 3 + 1) - (C (B * (3 * A ^ 2 - u * B ^ 2)) * X +
        C (A ^ 3 - 3 * u * A * B ^ 2 + 1)) := by
    refine ⟨C (B ^ 3) * X + C (3 * A * B ^ 2), ?_⟩
    simp only [r, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  have hsum : X ^ 2 + C u ∣
      (g ^ 3 + 1) - (C (B * (3 * A ^ 2 - u * B ^ 2)) * X +
        C (A ^ 3 - 3 * u * A * B ^ 2 + 1)) := by
    have hsplit :
        (g ^ 3 + 1) - (C (B * (3 * A ^ 2 - u * B ^ 2)) * X +
          C (A ^ 3 - 3 * u * A * B ^ 2 + 1)) =
        (g ^ 3 - r ^ 3) + ((r ^ 3 + 1) - (C (B * (3 * A ^ 2 - u * B ^ 2)) * X +
          C (A ^ 3 - 3 * u * A * B ^ 2 + 1))) := by ring
    rw [hsplit]
    exact dvd_add hg3 hr3
  exact dvd_mod_quad_of_even ha₂ hsum

private lemma isPrimitivePair_C_mul_iff {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (f g : ℚ[X]) :
    IsPrimitivePair (C a * f) (C b * g) ↔ IsPrimitivePair f g := by
  rw [isPrimitivePair_iff, isPrimitivePair_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f₁, g₁, h, hh, hf, hg⟩
    refine ⟨C a⁻¹ * f₁, C b⁻¹ * g₁, h, hh, ?_, ?_⟩
    · rw [mul_comp, C_comp, ← hf, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
    · rw [mul_comp, C_comp, ← hg, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, C_1, one_mul]
  · rintro ⟨f₁, g₁, h, hh, hf, hg⟩
    refine ⟨C a * f₁, C b * g₁, h, hh, ?_, ?_⟩
    · rw [mul_comp, C_comp, hf]
    · rw [mul_comp, C_comp, hg]

/-! ## Section 2.1: The Case $\deg f = 1$ -/

/-- First canonical degree-1 cubic congruence solution `(t, -t - 1)`. -/
@[expose] noncomputable def cubicSol11 : ℚ[X] × ℚ[X] := (X, -X - 1)

lemma cubicSol11_def : cubicSol11 = (X, -X - 1) := rfl

/-- Second canonical degree-1 cubic congruence solution `(t, -t^2 + t - 1)`. -/
@[expose] noncomputable def cubicSol12 : ℚ[X] × ℚ[X] := (X, -X ^ 2 + X - 1)

lemma cubicSol12_def : cubicSol12 = (X, -X ^ 2 + X - 1) := rfl

/-- Third canonical degree-1 cubic congruence solution `(t, -t^3 - 1)`. -/
@[expose] noncomputable def cubicSol13 : ℚ[X] × ℚ[X] := (X, -X ^ 3 - 1)

lemma cubicSol13_def : cubicSol13 = (X, -X ^ 3 - 1) := rfl

theorem isNonTrivialCubicSol_cubicSol11 :
    IsNonTrivialCubicSol cubicSol11.1 cubicSol11.2 :=
  isNonTrivialCubicSol_X_neg_X_sub_one

theorem cubicLambda_cubicSol11 : cubicLambda cubicSol11.1 cubicSol11.2 = 3 := by
  have hsol := isNonTrivialCubicSol_cubicSol11.isCubicCongSol
  apply mul_left_cancel₀ (mul_ne_zero hsol.ne_zero_left hsol.ne_zero_right)
  rw [mul_cubicLambda_eq hsol]
  simp only [cubicSol11_def]
  ring

theorem isNonTrivialCubicSol_cubicSol12 :
    IsNonTrivialCubicSol cubicSol12.1 cubicSol12.2 := by
  rw [cubicSol12_def]
  refine (isNonTrivialCubicSol_iff _ _).mpr ⟨(isCubicCongSol_iff _ _).mpr ⟨X_ne_zero, ?_, ?_⟩,
    isDepressed_X, isPrimitivePair_of_natDegree_eq_one_left natDegree_X,
    hasPowerFreeLeadingCoeff_of_leadingCoeff_eq_one (by simp) leadingCoeff_X⟩
  · intro h0
    have hev := congrArg (eval 0) h0
    simp only [eval_sub, eval_add, eval_neg, eval_pow, eval_X, eval_one, eval_zero] at hev
    norm_num at hev
  · refine ⟨X ^ 3 - 2 * X ^ 2 + 3 * X - 3, ?_⟩
    ring

theorem cubicLambda_cubicSol12 :
    cubicLambda cubicSol12.1 cubicSol12.2 = X ^ 3 - 2 * X ^ 2 + 3 * X - 3 := by
  have hsol := isNonTrivialCubicSol_cubicSol12.isCubicCongSol
  apply mul_left_cancel₀ (mul_ne_zero hsol.ne_zero_left hsol.ne_zero_right)
  rw [mul_cubicLambda_eq hsol]
  simp only [cubicSol12_def]
  ring

theorem isNonTrivialCubicSol_cubicSol13 :
    IsNonTrivialCubicSol cubicSol13.1 cubicSol13.2 := by
  rw [cubicSol13_def]
  refine (isNonTrivialCubicSol_iff _ _).mpr ⟨(isCubicCongSol_iff _ _).mpr ⟨X_ne_zero, ?_, ?_⟩,
    isDepressed_X, isPrimitivePair_of_natDegree_eq_one_left natDegree_X,
    hasPowerFreeLeadingCoeff_of_leadingCoeff_eq_one (by simp) leadingCoeff_X⟩
  · intro h0
    have hev := congrArg (eval 0) h0
    simp only [eval_sub, eval_neg, eval_pow, eval_X, eval_one, eval_zero] at hev
    norm_num at hev
  · refine ⟨X ^ 2 * (X ^ 3 + 2), ?_⟩
    ring

theorem cubicLambda_cubicSol13 :
    cubicLambda cubicSol13.1 cubicSol13.2 = X ^ 2 * (X ^ 3 + 2) := by
  have hsol := isNonTrivialCubicSol_cubicSol13.isCubicCongSol
  apply mul_left_cancel₀ (mul_ne_zero hsol.ne_zero_left hsol.ne_zero_right)
  rw [mul_cubicLambda_eq hsol]
  simp only [cubicSol13_def]
  ring

/-- For every nonzero polynomial `f : ℚ[X]`, `(f, -1)` satisfies the cubic congruence. -/
theorem isCubicCongSol_neg_one_right {f : ℚ[X]} (hf : f ≠ 0) :
    IsCubicCongSol f (-1) := by
  refine (isCubicCongSol_iff _ _).mpr ⟨hf, neg_ne_zero.mpr one_ne_zero, ?_⟩
  refine ⟨-f ^ 2, ?_⟩
  ring

theorem cubicLambda_neg_one_right {f : ℚ[X]} (hf : f ≠ 0) :
    cubicLambda f (-1) = -f ^ 2 := by
  have hsol := isCubicCongSol_neg_one_right hf
  apply mul_left_cancel₀ (mul_ne_zero hsol.ne_zero_left hsol.ne_zero_right)
  rw [mul_cubicLambda_eq hsol]
  ring

/-- Any cubic congruence solution `(f, g)` with `1 ≤ f.natDegree` and `g.natDegree = 0` must have
`g = -1`. -/
theorem eq_neg_one_of_isCubicCongSol_natDegree_zero {f g : ℚ[X]} (h : IsCubicCongSol f g)
    (hf : 1 ≤ f.natDegree) (hg : g.natDegree = 0) : g = -1 := by
  have hg_eq : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hg
  have hdvd : f ∣ C ((g.coeff 0) ^ 3 + 1) := by
    have h1 := h.dvd_right_cube_add_one
    rwa [hg_eq, ← C_pow, ← C_1, ← C_add] at h1
  have hconst : (g.coeff 0) ^ 3 + 1 = 0 := by
    by_contra hne
    have hfne : C ((g.coeff 0) ^ 3 + 1) ≠ 0 := C_ne_zero.mpr hne
    have hle := natDegree_le_of_dvd hdvd hfne
    rw [natDegree_C] at hle
    omega
  rw [hg_eq, cubic_rat_cube_add_one_eq_zero _ hconst, C_neg, C_1]

/-- Boundary case of the degree-1 classification: if `(f, g)` solves the cubic congruence with
`f.natDegree = 1` and `g.natDegree = 0`, then `g = -1`. -/
theorem cubic_deg_one_const_right {f g : ℚ[X]} (h : IsCubicCongSol f g)
    (hf : f.natDegree = 1) (hg : g.natDegree = 0) : g = -1 :=
  eq_neg_one_of_isCubicCongSol_natDegree_zero h (by omega) hg

private lemma irreducible_X_add_one : Irreducible (X + 1 : ℚ[X]) := by
  refine irreducible_of_degree_eq_one ?_
  have h : (X + 1 : ℚ[X]) = C 1 * X + C 1 := by simp
  have hdeg : (C (1 : ℚ) * X + C 1).natDegree = 1 := natDegree_C_mul_X_add_C one_ne_zero 1
  have hne : (C (1 : ℚ) * X + C 1) ≠ 0 := ne_zero_of_natDegree_eq (by decide) hdeg
  rw [h, degree_eq_natDegree hne, hdeg]
  rfl

private lemma natDegree_X_sq_sub_X_add_one : (X ^ 2 - X + 1 : ℚ[X]).natDegree = 2 := by
  have h : (X ^ 2 - X + 1 : ℚ[X]) = C 1 * X ^ 2 + (C (-1) * X + C 1) := by
    simp only [C_1, one_mul, C_neg, neg_mul]
    ring
  rw [h, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · rw [natDegree_C_mul_X_add_C (by norm_num : (-1 : ℚ) ≠ 0) 1]
    simp

private lemma irreducible_X_sq_sub_X_add_one : Irreducible (X ^ 2 - X + 1 : ℚ[X]) := by
  have hdeg2 : (X ^ 2 - X + 1 : ℚ[X]).natDegree = 2 := natDegree_X_sq_sub_X_add_one
  have hne : (X ^ 2 - X + 1 : ℚ[X]) ≠ 0 := ne_zero_of_natDegree_eq (by decide) hdeg2
  refine ⟨?_, fun a b hab => ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := fun h0 => hne (by simpa [h0] using hab)
    have hb0 : b ≠ 0 := fun h0 => hne (by simpa [h0] using hab)
    have hdeg_sum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg2]
    rcases Nat.eq_zero_or_pos a.natDegree with ha | _
    · refine Or.inl (isUnit_iff.mpr ⟨a.coeff 0, isUnit_iff_ne_zero.mpr fun h0 => ha0 ?_, ?_⟩)
      · rw [eq_C_of_natDegree_eq_zero ha, h0, C_0]
      · exact (eq_C_of_natDegree_eq_zero ha).symm
    · rcases Nat.eq_zero_or_pos b.natDegree with hb | _
      · refine Or.inr (isUnit_iff.mpr ⟨b.coeff 0, isUnit_iff_ne_zero.mpr fun h0 => hb0 ?_, ?_⟩)
        · rw [eq_C_of_natDegree_eq_zero hb, h0, C_0]
        · exact (eq_C_of_natDegree_eq_zero hb).symm
      · have ha1 : a.natDegree = 1 := by omega
        have ha_eq := eq_C_linear_of_natDegree_one ha1
        have ha1_ne : a.coeff 1 ≠ 0 := coeff_natDegree_ne_zero (by omega) ha1
        set r : ℚ := -a.coeff 0 / a.coeff 1
        have har : a.eval r = 0 := by
          rw [ha_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [ha1_ne]
          ring
        have hev : (X ^ 2 - X + 1 : ℚ[X]).eval r = 0 := by
          rw [hab, eval_mul, har, zero_mul]
        simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] at hev
        have hzero := quad_no_rat_sol_one_sub_one r 1 (by linear_combination hev)
        norm_num at hzero

private lemma dvd_X_cube_add_one_cases {g : ℚ[X]} (hg_deg : 1 ≤ g.natDegree)
    (hdvd : g ∣ X ^ 3 + 1) :
    ∃ c : ℚ, c ≠ 0 ∧ (g = C c * (X + 1) ∨ g = C c * (X ^ 2 - X + 1) ∨ g = C c * (X ^ 3 + 1)) := by
  have hfac : X ^ 3 + 1 = (X + 1 : ℚ[X]) * (X ^ 2 - X + 1) := by ring
  rw [hfac] at hdvd
  rcases hdvd with ⟨h, hh⟩
  have hp_prime : Prime (X + 1 : ℚ[X]) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_X_add_one
  rcases hp_prime.dvd_or_dvd ⟨X ^ 2 - X + 1, hh.symm⟩ with hpg | hph
  · rcases hpg with ⟨g₁, rfl⟩
    have hmul : (X + 1 : ℚ[X]) * (g₁ * h) = (X + 1) * (X ^ 2 - X + 1) := by
      rw [← mul_assoc, hh]
    have hq : g₁ * h = X ^ 2 - X + 1 := mul_left_cancel₀ irreducible_X_add_one.ne_zero hmul
    rcases irreducible_X_sq_sub_X_add_one.isUnit_or_isUnit hq.symm with hg₁ | hh₁
    · obtain ⟨c, hc, hc_eq⟩ := isUnit_iff.mp hg₁
      exact ⟨c, isUnit_iff_ne_zero.mp hc, Or.inl (by rw [← hc_eq]; ring)⟩
    · obtain ⟨c, hc, hc_eq⟩ := isUnit_iff.mp hh₁
      have hc0 : c ≠ 0 := isUnit_iff_ne_zero.mp hc
      have hg₁_eq : g₁ = C c⁻¹ * (X ^ 2 - X + 1) := by
        apply mul_left_cancel₀ (C_ne_zero.mpr hc0)
        conv_lhs => rw [hc_eq, mul_comm h g₁, hq]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
      refine ⟨c⁻¹, inv_ne_zero hc0, Or.inr (Or.inr ?_)⟩
      rw [hg₁_eq, hfac]
      ring
  · rcases hph with ⟨h₁, hh₁⟩
    have hmul : (X + 1 : ℚ[X]) * (g * h₁) = (X + 1) * (X ^ 2 - X + 1) := by
      rw [hh₁] at hh
      linear_combination -hh
    have hq : g * h₁ = X ^ 2 - X + 1 := mul_left_cancel₀ irreducible_X_add_one.ne_zero hmul
    rcases irreducible_X_sq_sub_X_add_one.isUnit_or_isUnit hq.symm with hg₁ | hh₁
    · exfalso
      have h0 := natDegree_eq_zero_of_isUnit hg₁
      omega
    · obtain ⟨c, hc, hc_eq⟩ := isUnit_iff.mp hh₁
      have hc0 : c ≠ 0 := isUnit_iff_ne_zero.mp hc
      have hg_eq : g = C c⁻¹ * (X ^ 2 - X + 1) := by
        apply mul_left_cancel₀ (C_ne_zero.mpr hc0)
        conv_lhs => rw [hc_eq, mul_comm h₁ g, hq]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
      exact ⟨c⁻¹, inv_ne_zero hc0, Or.inr (Or.inl hg_eq)⟩

/-- Classification of cubic congruence solutions with $\deg f = 1$ and $\deg g \ge 1$:
every such `(f, g)` is affine equivalent to `(t, -t - 1)`, `(t, -t^2 + t - 1)`, or
`(t, -t^3 - 1)`. -/
theorem cubic_deg_one_classification {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 1) (hg : 1 ≤ g.natDegree) :
    AffineEquivSol f g cubicSol11.1 cubicSol11.2 ∨
      AffineEquivSol f g cubicSol12.1 cubicSol12.2 ∨
      AffineEquivSol f g cubicSol13.1 cubicSol13.2 := by
  have ha₁ : f.coeff 1 ≠ 0 := coeff_natDegree_ne_zero (by omega) hf
  have hf_eq := eq_C_linear_of_natDegree_one hf
  set u : ℚ := (f.coeff 1)⁻¹
  set v : ℚ := -f.coeff 0 / f.coeff 1
  have hu : u ≠ 0 := inv_ne_zero ha₁
  set f' : ℚ[X] := affineSub u v f
  set g' : ℚ[X] := affineSub u v g
  have hf'_eq : f' = X := by
    have hf_sub : f' = affineSub u v (C (f.coeff 1) * X + C (f.coeff 0)) := by
      rw [← hf_eq]
    rw [hf_sub, affineSub_add, affineSub_mul, affineSub_C, affineSub_C, affineSub_X]
    have hc1 : C (f.coeff 1) * C u = 1 := by
      rw [← C_mul, mul_inv_cancel₀ ha₁, C_1]
    have hc0 : C (f.coeff 1) * C v + C (f.coeff 0) = 0 := by
      rw [← C_mul, ← C_add, show f.coeff 1 * v + f.coeff 0 = 0 by dsimp [v]; field_simp [ha₁]; ring,
        C_0]
    linear_combination hc1 * X + hc0
  have hsol' : IsCubicCongSol X g' := by
    rw [← hf'_eq]
    exact hsol.affineSub u v hu
  have hg'_deg : 1 ≤ g'.natDegree := by
    simpa [g', affineSub_natDegree hu] using hg
  have hev0 : (g'.eval 0) ^ 3 + 1 = 0 := by
    obtain ⟨q, hq⟩ := hsol'.dvd_right_cube_add_one
    have h0 := congrArg (eval 0) hq
    simpa using h0
  have hg'0 : g'.eval 0 = -1 := cubic_rat_cube_add_one_eq_zero _ hev0
  have heq_f : AffineEquivSol f g X g' :=
    ((affineEquivSol_iff X g' f g).mpr ⟨u, v, hu, hf'_eq.symm, rfl⟩).symm
  rcases dvd_X_cube_add_one_cases hg'_deg hsol'.dvd_left_cube_add_one with
    ⟨c, _, hg1 | hg2 | hg3⟩
  · have hc : c = -1 := by
      have h0 := congrArg (eval 0) hg1
      simpa [hg'0] using h0.symm
    have hg1' : g' = cubicSol11.2 := by
      rw [hg1, hc, cubicSol11_def]
      simp only [C_neg, C_1]
      ring
    exact Or.inl (hg1' ▸ heq_f)
  · have hc : c = -1 := by
      have h0 := congrArg (eval 0) hg2
      simpa [hg'0] using h0.symm
    have hg2' : g' = cubicSol12.2 := by
      rw [hg2, hc, cubicSol12_def]
      simp only [C_neg, C_1]
      ring
    exact Or.inr (Or.inl (hg2' ▸ heq_f))
  · have hc : c = -1 := by
      have h0 := congrArg (eval 0) hg3
      simpa [hg'0] using h0.symm
    have hg3' : g' = cubicSol13.2 := by
      rw [hg3, hc, cubicSol13_def]
      simp only [C_neg, C_1]
      ring
    exact Or.inr (Or.inr (hg3' ▸ heq_f))

/-- Non-trivial cubic congruence classification for $\deg f = 1$ and $\deg g \ge 1$. -/
theorem cubic_deg_one_nonTrivial_classification {f g : ℚ[X]} (hsol : IsNonTrivialCubicSol f g)
    (hf : f.natDegree = 1) (hg : 1 ≤ g.natDegree) :
    AffineEquivSol f g cubicSol11.1 cubicSol11.2 ∨
      AffineEquivSol f g cubicSol12.1 cubicSol12.2 ∨
      AffineEquivSol f g cubicSol13.1 cubicSol13.2 :=
  cubic_deg_one_classification hsol.isCubicCongSol hf hg

/-! ## Section 2.2: The Case $\deg f = \deg g = 2$ and $f^3 + g^3 + 8 \equiv 0 \pmod{fg}$ -/

/-- Canonical `(2, 2)` cubic congruence solution `((t^2 - t + 1)/2, (t^2 + t + 1)/2)`. -/
@[expose] noncomputable def cubicSol22 : ℚ[X] × ℚ[X] :=
  (C (1 / 2 : ℚ) * (X ^ 2 - X + 1), C (1 / 2 : ℚ) * (X ^ 2 + X + 1))

lemma cubicSol22_def :
    cubicSol22 = (C (1 / 2 : ℚ) * (X ^ 2 - X + 1), C (1 / 2 : ℚ) * (X ^ 2 + X + 1)) :=
  rfl

/-- Canonical `(2, 2)` solution `(t^2 - t + 1, t^2 + t + 1)` to
$f^3 + g^3 + 8 \equiv 0 \pmod{fg}$. -/
@[expose] noncomputable def cubicSol22Alt : ℚ[X] × ℚ[X] :=
  (X ^ 2 - X + 1, X ^ 2 + X + 1)

lemma cubicSol22Alt_def : cubicSol22Alt = (X ^ 2 - X + 1, X ^ 2 + X + 1) := rfl

theorem isCubicCongSol_cubicSol22 : IsCubicCongSol cubicSol22.1 cubicSol22.2 := by
  refine (isCubicCongSol_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · simp only [cubicSol22_def]
    intro h0
    have hev := congrArg (eval 0) h0
    norm_num at hev
  · simp only [cubicSol22_def]
    intro h0
    have hev := congrArg (eval 0) h0
    norm_num at hev
  · refine ⟨X ^ 2 + 5, ?_⟩
    simp only [cubicSol22_def]
    set P : ℚ[X] := X ^ 2 - X + 1
    set Q : ℚ[X] := X ^ 2 + X + 1
    calc
      (C (1 / 2 : ℚ) * P) ^ 3 + (C (1 / 2 : ℚ) * Q) ^ 3 + 1
          = C (1 / 2 : ℚ) ^ 3 * (P ^ 3 + Q ^ 3 + 8) := by
              linear_combination -C_half_cube_mul_eight
      _ = C (1 / 2 : ℚ) ^ 3 * (2 * P * Q * (X ^ 2 + 5)) := by ring
      _ = (C (1 / 2 : ℚ) * P) * (C (1 / 2 : ℚ) * Q) * (X ^ 2 + 5) := by
            linear_combination P * Q * (X ^ 2 + 5) * C_half_cube_mul_two

theorem cubicLambda_cubicSol22 :
    cubicLambda cubicSol22.1 cubicSol22.2 = X ^ 2 + 5 := by
  have hsol := isCubicCongSol_cubicSol22
  apply mul_left_cancel₀ (mul_ne_zero hsol.ne_zero_left hsol.ne_zero_right)
  rw [mul_cubicLambda_eq hsol]
  simp only [cubicSol22_def]
  set P : ℚ[X] := X ^ 2 - X + 1
  set Q : ℚ[X] := X ^ 2 + X + 1
  calc
    (C (1 / 2 : ℚ) * P) ^ 3 + (C (1 / 2 : ℚ) * Q) ^ 3 + 1
        = C (1 / 2 : ℚ) ^ 3 * (P ^ 3 + Q ^ 3 + 8) := by
            linear_combination -C_half_cube_mul_eight
    _ = C (1 / 2 : ℚ) ^ 3 * (2 * P * Q * (X ^ 2 + 5)) := by ring
    _ = (C (1 / 2 : ℚ) * P) * (C (1 / 2 : ℚ) * Q) * (X ^ 2 + 5) := by
          linear_combination P * Q * (X ^ 2 + 5) * C_half_cube_mul_two

theorem isPrimitivePair_cubicSol22Alt :
    IsPrimitivePair cubicSol22Alt.1 cubicSol22Alt.2 := by
  rw [isPrimitivePair_iff]
  rintro ⟨f₁, g₁, h, hh, hf, hg⟩
  have hdeg_f : cubicSol22Alt.1.natDegree = 2 := by
    simpa [cubicSol22Alt_def] using natDegree_X_sq_sub_X_add_one
  have hdeg_g : cubicSol22Alt.2.natDegree = 2 := by
    have heq : (X ^ 2 + X + 1 : ℚ[X]) = C 1 * X ^ 2 + (C 1 * X + C 1) := by
      simp only [C_1, one_mul]
      ring
    rw [cubicSol22Alt_def, heq, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [natDegree_C_mul_X_add_C one_ne_zero 1]
      simp
  have hf_deg : f₁.natDegree * h.natDegree = 2 := by
    rw [← natDegree_comp, ← hf, hdeg_f]
  have hg_deg : g₁.natDegree * h.natDegree = 2 := by
    rw [← natDegree_comp, ← hg, hdeg_g]
  have hf₁_pos : 0 < f₁.natDegree := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hf_deg
  have hg₁_pos : 0 < g₁.natDegree := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hg_deg
  have hh_le : h.natDegree ≤ 2 := by nlinarith
  have hh2 : h.natDegree = 2 := by omega
  have hf₁1 : f₁.natDegree = 1 := by nlinarith
  have hg₁1 : g₁.natDegree = 1 := by nlinarith
  have hf₁_eq := eq_C_linear_of_natDegree_one hf₁1
  have hg₁_eq := eq_C_linear_of_natDegree_one hg₁1
  have hh_eq := eq_C_quad_of_natDegree_two hh2
  have hh2_ne : h.coeff 2 ≠ 0 := coeff_natDegree_ne_zero (by omega) hh2
  have hc1_ne : f₁.coeff 1 ≠ 0 := coeff_natDegree_ne_zero (by omega) hf₁1
  have hd1_ne : g₁.coeff 1 ≠ 0 := coeff_natDegree_ne_zero (by omega) hg₁1
  have hcomp_f : cubicSol22Alt.1 =
      C (f₁.coeff 1 * h.coeff 2) * X ^ 2 + C (f₁.coeff 1 * h.coeff 1) * X +
        C (f₁.coeff 1 * h.coeff 0 + f₁.coeff 0) := by
    calc
      cubicSol22Alt.1 = f₁.comp h := hf
      _ = (C (f₁.coeff 1) * X + C (f₁.coeff 0)).comp
          (C (h.coeff 2) * X ^ 2 + C (h.coeff 1) * X + C (h.coeff 0)) := by rw [← hf₁_eq, ← hh_eq]
      _ = _ := by
          simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul]
          ring
  have hcomp_g : cubicSol22Alt.2 =
      C (g₁.coeff 1 * h.coeff 2) * X ^ 2 + C (g₁.coeff 1 * h.coeff 1) * X +
        C (g₁.coeff 1 * h.coeff 0 + g₁.coeff 0) := by
    calc
      cubicSol22Alt.2 = g₁.comp h := hg
      _ = (C (g₁.coeff 1) * X + C (g₁.coeff 0)).comp
          (C (h.coeff 2) * X ^ 2 + C (h.coeff 1) * X + C (h.coeff 0)) := by rw [← hg₁_eq, ← hh_eq]
      _ = _ := by
          simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul]
          ring
  have hf_diff : C (f₁.coeff 1 * h.coeff 2 - 1) * X ^ 2 + C (f₁.coeff 1 * h.coeff 1 + 1) * X +
      C (f₁.coeff 1 * h.coeff 0 + f₁.coeff 0 - 1) = 0 := by
    have heq : cubicSol22Alt.1 - (X ^ 2 - X + 1) = 0 := by simp [cubicSol22Alt_def]
    rw [hcomp_f] at heq
    simp only [map_add, map_sub, map_mul, map_one] at heq ⊢
    linear_combination heq
  have hg_diff : C (g₁.coeff 1 * h.coeff 2 - 1) * X ^ 2 + C (g₁.coeff 1 * h.coeff 1 - 1) * X +
      C (g₁.coeff 1 * h.coeff 0 + g₁.coeff 0 - 1) = 0 := by
    have heq : cubicSol22Alt.2 - (X ^ 2 + X + 1) = 0 := by simp [cubicSol22Alt_def]
    rw [hcomp_g] at heq
    simp only [map_add, map_sub, map_mul, map_one] at heq ⊢
    linear_combination heq
  obtain ⟨hf2, hf1, _⟩ := quad_eq_zero_iff.mp hf_diff
  obtain ⟨hg2, hg1, _⟩ := quad_eq_zero_iff.mp hg_diff
  have heq1 : f₁.coeff 1 * (h.coeff 2 + h.coeff 1) = 0 := by linear_combination hf2 + hf1
  have heq2 : g₁.coeff 1 * (h.coeff 2 - h.coeff 1) = 0 := by linear_combination hg2 - hg1
  have hplus : h.coeff 2 + h.coeff 1 = 0 := (mul_eq_zero.mp heq1).resolve_left hc1_ne
  have hminus : h.coeff 2 - h.coeff 1 = 0 := (mul_eq_zero.mp heq2).resolve_left hd1_ne
  exact hh2_ne (by linarith)

theorem isPrimitivePair_cubicSol22 : IsPrimitivePair cubicSol22.1 cubicSol22.2 := by
  simpa [cubicSol22_def, cubicSol22Alt_def] using
    (isPrimitivePair_C_mul_iff (by norm_num : (1 / 2 : ℚ) ≠ 0)
      (by norm_num : (1 / 2 : ℚ) ≠ 0) cubicSol22Alt.1 cubicSol22Alt.2).mpr
      isPrimitivePair_cubicSol22Alt

/-- When `b₁ = 0` in the `(2, 2)` depressed system (`f = C a₂ * X ^ 2 + C a₀`,
`g = C b₂ * X ^ 2 + C b₀` with `a₂, b₂ ≠ 0`), any cubic congruence solution satisfies
`g = -f - 1`. -/
theorem cubic_deg_two_two_even_eq_neg_sub_one {a₂ a₀ b₂ b₀ : ℚ} (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hsol : IsCubicCongSol (C a₂ * X ^ 2 + C a₀) (C b₂ * X ^ 2 + C b₀)) :
    C b₂ * X ^ 2 + C b₀ = -(C a₂ * X ^ 2 + C a₀) - 1 := by
  have hdvd_f : X ^ 2 + C (a₀ / a₂) ∣
      (C b₂ * X ^ 2 + C b₀) - (C 0 * X + C (b₀ - b₂ * (a₀ / a₂))) := by
    refine ⟨C b₂, ?_⟩
    simp only [C_0, zero_mul, zero_add, map_sub, map_mul]
    ring
  have h1 := (dvd_cube_add_one_of_quad_even ha₂ hdvd_f).mp hsol.dvd_right_cube_add_one
  have hA1 : b₀ - b₂ * (a₀ / a₂) = -1 := by
    apply cubic_rat_cube_add_one_eq_zero
    linear_combination h1.2
  have hdvd_g : X ^ 2 + C (b₀ / b₂) ∣
      (C a₂ * X ^ 2 + C a₀) - (C 0 * X + C (a₀ - a₂ * (b₀ / b₂))) := by
    refine ⟨C a₂, ?_⟩
    simp only [C_0, zero_mul, zero_add, map_sub, map_mul]
    ring
  have h2 := (dvd_cube_add_one_of_quad_even hb₂ hdvd_g).mp hsol.dvd_left_cube_add_one
  have hA2 : a₀ - a₂ * (b₀ / b₂) = -1 := by
    apply cubic_rat_cube_add_one_eq_zero
    linear_combination h2.2
  have heq1 : a₂ * b₀ - a₀ * b₂ = -a₂ := by
    have hmul := congrArg (· * a₂) hA1
    field_simp [ha₂] at hmul
    linarith
  have heq2 : b₂ * a₀ - a₂ * b₀ = -b₂ := by
    have hmul := congrArg (· * b₂) hA2
    field_simp [hb₂] at hmul
    linarith
  have hb2_eq : b₂ = -a₂ := by linarith
  have ha0b0 : a₂ * (b₀ + a₀ + 1) = 0 := by
    rw [hb2_eq] at heq1
    linarith
  have hb0_eq : b₀ = -a₀ - 1 := by
    have := (mul_eq_zero.mp ha0b0).resolve_left ha₂
    linarith
  rw [hb2_eq, hb0_eq]
  simp only [map_neg, map_sub, map_one]
  ring

private lemma cubic_deg_two_two_depressed {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 2) (hprim : IsPrimitivePair f g)
    (hdep : IsDepressed f) :
    AffineEquivSol f g cubicSol22.1 cubicSol22.2 := by
  obtain ⟨hf_eq, ha₂⟩ := eq_C_mul_X_sq_add_C_of_isDepressed_deg_two hf hdep
  have hg_eq := eq_C_quad_of_natDegree_two hg
  have hb₂ : g.coeff 2 ≠ 0 := coeff_natDegree_ne_zero (by omega) hg
  set a₂ : ℚ := f.coeff 2
  set a₀ : ℚ := f.coeff 0
  set b₂ : ℚ := g.coeff 2
  set b₁ : ℚ := g.coeff 1
  set b₀ : ℚ := g.coeff 0
  have hb₁ : b₁ ≠ 0 := by
    intro hb10
    apply (isPrimitivePair_iff f g).mp hprim
    refine ⟨C a₂ * X + C a₀, C b₂ * X + C b₀, X ^ 2, by simp, ?_, ?_⟩
    · rw [hf_eq, add_comp, mul_comp, C_comp, X_comp, C_comp]
    · rw [hg_eq, hb10, C_0, zero_mul, add_zero, add_comp, mul_comp, C_comp, X_comp, C_comp]
  set u : ℚ := a₀ / a₂
  set A : ℚ := b₀ - b₂ * u
  have hdvd_f : X ^ 2 + C u ∣ g - (C b₁ * X + C A) := by
    refine ⟨C b₂, ?_⟩
    rw [hg_eq]
    simp only [A, map_sub, map_mul]
    ring
  have hmod_f := (dvd_cube_add_one_of_quad_even ha₂ hdvd_f).mp
    (hf_eq ▸ hsol.dvd_right_cube_add_one)
  have h3A2 : 3 * A ^ 2 = u * b₁ ^ 2 := by
    have h := (mul_eq_zero.mp hmod_f.1).resolve_left hb₁
    linarith
  have hA_eq : A = 1 / 2 := by
    have h8A3 : (2 * A) ^ 3 = 1 := by
      have h2 : A ^ 3 - 3 * u * A * b₁ ^ 2 + 1 = 0 := hmod_f.2
      linear_combination -h2 + 3 * A * h3A2
    have h2A := cubic_rat_cube_eq_one (2 * A) h8A3
    linarith
  have hu_eq : u = 3 / (4 * b₁ ^ 2) := by
    rw [hA_eq] at h3A2
    have h4 : 4 * b₁ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb₁)
    field_simp [h4]
    linarith
  have ha₀_eq : a₀ = 3 * a₂ / (4 * b₁ ^ 2) := by
    have hu_mul : u * a₂ = a₀ := div_mul_cancel₀ a₀ ha₂
    rw [← hu_mul, hu_eq]
    ring
  have hb₀_eq : b₀ = 3 * b₂ / (4 * b₁ ^ 2) + 1 / 2 := by
    have hA : b₀ = A + b₂ * u := by dsimp [A]; ring
    rw [hA, hA_eq, hu_eq]
    ring
  set c : ℚ := 2 * b₁
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) hb₁
  set f₂ : ℚ[X] := affineSub c⁻¹ 0 f
  set g₂ : ℚ[X] := affineSub c⁻¹ 0 g
  set α : ℚ := a₂ / c ^ 2
  set β : ℚ := b₂ / c ^ 2
  have hα : α ≠ 0 := div_ne_zero ha₂ (pow_ne_zero 2 hc)
  have hβ : β ≠ 0 := div_ne_zero hb₂ (pow_ne_zero 2 hc)
  have hf₂_eq : f₂ = C α * (X ^ 2 + 3) := by
    have hf_sub : f₂ = affineSub c⁻¹ 0 (C a₂ * X ^ 2 + C a₀) := by rw [← hf_eq]
    rw [hf_sub, affineSub_add, affineSub_mul, affineSub_C, affineSub_C, affineSub_pow,
      affineSub_X, C_0, add_zero]
    have h1 : C a₂ * (C c⁻¹ * X) ^ 2 = C α * X ^ 2 := C_mul_C_inv_X_pow a₂ c 2
    have h2 : C a₀ = C α * 3 := by
      have ha₀' : a₀ = α * 3 := by
        dsimp [α, c]
        rw [ha₀_eq]
        field_simp [hb₁]
        ring
      rw [ha₀', map_mul, map_ofNat]
    linear_combination h1 + h2
  have hg₂_eq : g₂ = C β * (X ^ 2 + 3) + C (1 / 2 : ℚ) * (X + 1) := by
    have hg_sub : g₂ = affineSub c⁻¹ 0 (C b₂ * X ^ 2 + C b₁ * X + C b₀) := by rw [← hg_eq]
    rw [hg_sub, affineSub_add, affineSub_add, affineSub_mul, affineSub_mul, affineSub_C,
      affineSub_C, affineSub_C, affineSub_pow, affineSub_X, C_0, add_zero]
    have h1 : C b₂ * (C c⁻¹ * X) ^ 2 = C β * X ^ 2 := C_mul_C_inv_X_pow b₂ c 2
    have h2 : C b₁ * (C c⁻¹ * X) = C (1 / 2 : ℚ) * X := by
      have hb₁' : b₁ * c⁻¹ = 1 / 2 := by dsimp [c]; field_simp [hb₁]
      rw [← mul_assoc, ← C_mul, hb₁']
    have h3 : C b₀ = C β * 3 + C (1 / 2 : ℚ) * 1 := by
      have hb₀' : b₀ = β * 3 + 1 / 2 := by
        dsimp [β, c]
        rw [hb₀_eq]
        field_simp [hb₁]
        ring
      rw [hb₀', map_add, map_mul, map_ofNat, mul_one]
    linear_combination h1 + h2 + h3
  set f₃ : ℚ[X] := affineSub 1 (-1) f₂
  set g₃ : ℚ[X] := affineSub 1 (-1) g₂
  have hf₃_eq : f₃ = C α * (X ^ 2 - 2 * X + 4) := by
    rw [show f₃ = affineSub 1 (-1) (C α * (X ^ 2 + 3)) by rw [← hf₂_eq]]
    simp only [affineSub_mul, affineSub_add, affineSub_pow, affineSub_X, affineSub_C,
      affineSub_ofNat, C_1, one_mul, C_neg]
    ring
  have hg₃_eq : g₃ = C β * (X ^ 2 - 2 * X + 4) + C (1 / 2 : ℚ) * X := by
    rw [show g₃ = affineSub 1 (-1) (C β * (X ^ 2 + 3) + C (1 / 2 : ℚ) * (X + 1)) by
      rw [← hg₂_eq]]
    simp only [affineSub_add, affineSub_mul, affineSub_pow, affineSub_X, affineSub_C,
      affineSub_one, affineSub_ofNat, C_1, one_mul, C_neg]
    ring
  have hsol₂ : IsCubicCongSol f₂ g₂ := hsol.affineSub c⁻¹ 0 (inv_ne_zero hc)
  have hsol₃ : IsCubicCongSol f₃ g₃ := hsol₂.affineSub 1 (-1) one_ne_zero
  have hg₃_deg : g₃.natDegree = 2 := by
    rw [show g₃ = affineSub 1 (-1) (affineSub c⁻¹ 0 g) from rfl,
      affineSub_natDegree one_ne_zero, affineSub_natDegree (inv_ne_zero hc), hg]
  set k : ℚ := α / β
  set m : ℚ := 2 - 1 / (2 * β)
  have hk : k ≠ 0 := div_ne_zero hα hβ
  have hg₃_fac : g₃ = C β * (X ^ 2 - C m * X + 4) := by
    rw [hg₃_eq]
    have hm : β * m = 2 * β - 1 / 2 := by dsimp [m]; field_simp [hβ]
    have hmul : C β * C m = 2 * C β - C (1 / 2 : ℚ) := by
      rw [← C_mul, hm, map_sub, map_mul, map_ofNat]
    linear_combination X * hmul
  have hg₃_dvd_diff : g₃ ∣ f₃ - (-C (k / 2) * X) := by
    refine ⟨C k, ?_⟩
    rw [hf₃_eq, hg₃_eq]
    have hkβ : k * β = α := div_mul_cancel₀ α hβ
    have hck : C k * C β = C α := by rw [← C_mul, hkβ]
    have hck2 : C k * C (1 / 2 : ℚ) = C (k / 2) := by
      rw [← C_mul]
      congr 1
      ring
    linear_combination -(X ^ 2 - 2 * X + 4) * hck - X * hck2
  have hg₃_dvd_cube : g₃ ∣ f₃ ^ 3 - (-C (k / 2) * X) ^ 3 := by
    have hid : f₃ ^ 3 - (-C (k / 2) * X) ^ 3 =
        (f₃ - (-C (k / 2) * X)) * (f₃ ^ 2 + f₃ * (-C (k / 2) * X) + (-C (k / 2) * X) ^ 2) := by
      ring
    rw [hid]
    exact dvd_mul_of_dvd_left hg₃_dvd_diff _
  have hrem_id : ((-C (k / 2) * X) ^ 3 + 1) -
      (C (-(k ^ 3 / 8) * (m ^ 2 - 4)) * X + C (k ^ 3 * m / 2 + 1)) =
      g₃ * (C (-(k ^ 3 / (8 * β))) * (X + C m)) := by
    rw [hg₃_fac]
    have hβ_cancel : C β * C (-(k ^ 3 / (8 * β))) = -C (k ^ 3 / 8) := by
      rw [← C_mul, ← C_neg]
      congr 1
      field_simp [hβ]
    have hk2 : (-C (k / 2) * X) ^ 3 = -C (k ^ 3 / 8) * X ^ 3 := by
      calc
        (-C (k / 2) * X) ^ 3 = -C (k / 2) ^ 3 * X ^ 3 := by ring
        _ = -C (k ^ 3 / 8) * X ^ 3 := by
            rw [← C_pow, show (k / 2) ^ 3 = k ^ 3 / 8 by ring]
    have hm_r1 : C (-(k ^ 3 / 8) * (m ^ 2 - 4)) = -C (k ^ 3 / 8) * (C m ^ 2 - 4) := by
      rw [map_mul, map_neg, map_sub, map_pow, map_ofNat]
    have hm_r0 : C (k ^ 3 * m / 2 + 1) = C (k ^ 3 / 8) * 4 * C m + 1 := by
      rw [map_add, map_one, show k ^ 3 * m / 2 = (k ^ 3 / 8) * 4 * m by ring,
        map_mul, map_mul, map_ofNat]
    rw [hk2, hm_r1, hm_r0]
    linear_combination -(X ^ 2 - C m * X + 4) * (X + C m) * hβ_cancel
  have hg₃_dvd_rem : g₃ ∣ (f₃ ^ 3 + 1) -
      (C (-(k ^ 3 / 8) * (m ^ 2 - 4)) * X + C (k ^ 3 * m / 2 + 1)) := by
    have hsplit : (f₃ ^ 3 + 1) -
        (C (-(k ^ 3 / 8) * (m ^ 2 - 4)) * X + C (k ^ 3 * m / 2 + 1)) =
        (f₃ ^ 3 - (-C (k / 2) * X) ^ 3) + (((-C (k / 2) * X) ^ 3 + 1) -
          (C (-(k ^ 3 / 8) * (m ^ 2 - 4)) * X + C (k ^ 3 * m / 2 + 1))) := by ring
    rw [hsplit]
    exact dvd_add hg₃_dvd_cube ⟨C (-(k ^ 3 / (8 * β))) * (X + C m), hrem_id⟩
  have hr_deg : C (-(k ^ 3 / 8) * (m ^ 2 - 4)) * X + C (k ^ 3 * m / 2 + 1) = 0 ∨
      (C (-(k ^ 3 / 8) * (m ^ 2 - 4)) * X + C (k ^ 3 * m / 2 + 1)).natDegree < g₃.natDegree := by
    rw [hg₃_deg]
    right
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    rw [natDegree_C, max_eq_left (Nat.zero_le _)]
    have h1 : (C (-(k ^ 3 / 8) * (m ^ 2 - 4)) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X.le
    omega
  have hr_zero := (dvd_iff_remainder_eq_zero hr_deg hg₃_dvd_rem).mp hsol₃.dvd_left_cube_add_one
  obtain ⟨hr1, hr0⟩ := linear_eq_zero_iff.mp hr_zero
  have hm2 : m ^ 2 = 4 := by
    have hk3 : -(k ^ 3 / 8) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 3 hk) (by norm_num))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr1).resolve_left hk3)
  have hm_eq : m = -2 := by
    have hfac : (m - 2) * (m + 2) = 0 := by linear_combination hm2
    have hne2 : m - 2 ≠ 0 := by
      intro h
      have h0 : 1 / (2 * β) = 0 := by
        dsimp [m] at h
        linarith
      exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hβ) h0
    linarith [(mul_eq_zero.mp hfac).resolve_left hne2]
  have hβ_eq : β = 1 / 8 := by
    have h1 : 2 - 1 / (2 * β) = -2 := hm_eq
    have h2 : 1 / (2 * β) = 4 := by linarith
    field_simp [hβ] at h2
    linarith
  have hα_eq : α = 1 / 8 := by
    have hk3 : k ^ 3 = 1 := by
      rw [hm_eq] at hr0
      linarith
    have hk1 : k = 1 := cubic_rat_cube_eq_one k hk3
    have hdiv : α / β = 1 := hk1
    rw [hβ_eq] at hdiv
    linarith [(div_eq_iff (by norm_num : (1 / 8 : ℚ) ≠ 0)).mp hdiv]
  have h84 : C (1 / 8 : ℚ) * 4 = C (1 / 2 : ℚ) := by
    rw [← C_ofNat, ← C_mul]
    norm_num
  have hf₂_final : affineSub 2 (-1) f₂ = cubicSol22.1 := by
    rw [hf₂_eq, hα_eq, cubicSol22_def]
    simp only [affineSub_mul, affineSub_add, affineSub_pow, affineSub_X, affineSub_C,
      affineSub_ofNat, C_neg, C_1, C_ofNat]
    linear_combination (X ^ 2 - X + 1) * h84
  have hg₂_final : affineSub 2 (-1) g₂ = cubicSol22.2 := by
    rw [hg₂_eq, hβ_eq, cubicSol22_def]
    simp only [affineSub_add, affineSub_mul, affineSub_pow, affineSub_X, affineSub_C,
      affineSub_one, affineSub_ofNat, C_neg, C_1, C_ofNat]
    linear_combination (X ^ 2 - X + 1) * h84
  have heq₁₂ : AffineEquivSol f g f₂ g₂ :=
    ((affineEquivSol_iff f₂ g₂ f g).mpr ⟨c⁻¹, 0, inv_ne_zero hc, rfl, rfl⟩).symm
  have heq₂₃ : AffineEquivSol f₂ g₂ cubicSol22.1 cubicSol22.2 :=
    ((affineEquivSol_iff cubicSol22.1 cubicSol22.2 f₂ g₂).mpr
      ⟨2, -1, by norm_num, hf₂_final.symm, hg₂_final.symm⟩).symm
  exact heq₁₂.trans heq₂₃

/-- Classification of primitive `(2, 2)` solutions to the cubic congruence: every primitive
solution `(f, g)` with $\deg f = \deg g = 2$ is affine equivalent to
`((t^2 - t + 1)/2, (t^2 + t + 1)/2)`. -/
theorem cubic_deg_two_two_classification {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 2) (hprim : IsPrimitivePair f g) :
    AffineEquivSol f g cubicSol22.1 cubicSol22.2 := by
  obtain ⟨v, hv⟩ := exists_affine_shift_isDepressed f
  set f₁ : ℚ[X] := affineSub 1 v f
  set g₁ : ℚ[X] := affineSub 1 v g
  have hsol₁ : IsCubicCongSol f₁ g₁ := hsol.affineSub 1 v one_ne_zero
  have hf₁ : f₁.natDegree = 2 := by simpa [f₁, affineSub_natDegree one_ne_zero] using hf
  have hg₁ : g₁.natDegree = 2 := by simpa [g₁, affineSub_natDegree one_ne_zero] using hg
  have hprim₁ : IsPrimitivePair f₁ g₁ := hprim.affineSub 1 v one_ne_zero
  have heq : AffineEquivSol f g f₁ g₁ :=
    ((affineEquivSol_iff f₁ g₁ f g).mpr ⟨1, v, one_ne_zero, rfl, rfl⟩).symm
  exact heq.trans (cubic_deg_two_two_depressed hsol₁ hf₁ hg₁ hprim₁ hv)

/-- Non-trivial cubic congruence classification for $\deg f = \deg g = 2$. -/
theorem cubic_deg_two_two_nonTrivial_classification {f g : ℚ[X]} (hsol : IsNonTrivialCubicSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 2) :
    AffineEquivSol f g cubicSol22.1 cubicSol22.2 :=
  cubic_deg_two_two_classification hsol.isCubicCongSol hf hg hsol.isPrimitivePair

/-- Predicate for rational polynomial solutions to $f^3 + g^3 + 8 \equiv 0 \pmod{fg}$. -/
def IsCubicEightCongSol (f g : ℚ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f * g ∣ f ^ 3 + g ^ 3 + 8

lemma isCubicEightCongSol_iff (f g : ℚ[X]) :
    IsCubicEightCongSol f g ↔ f ≠ 0 ∧ g ≠ 0 ∧ f * g ∣ f ^ 3 + g ^ 3 + 8 :=
  Iff.rfl

lemma IsCubicEightCongSol.ne_zero_left {f g : ℚ[X]} (h : IsCubicEightCongSol f g) : f ≠ 0 := h.1

lemma IsCubicEightCongSol.ne_zero_right {f g : ℚ[X]} (h : IsCubicEightCongSol f g) : g ≠ 0 := h.2.1

lemma IsCubicEightCongSol.dvd {f g : ℚ[X]} (h : IsCubicEightCongSol f g) :
    f * g ∣ f ^ 3 + g ^ 3 + 8 := h.2.2

/-- Equivalence between $f^3 + g^3 + 8 \equiv 0 \pmod{fg}$ and the standard cubic congruence
for `(f / 2, g / 2)`. -/
theorem isCubicEightCongSol_iff_half (f g : ℚ[X]) :
    IsCubicEightCongSol f g ↔ IsCubicCongSol (C (1 / 2 : ℚ) * f) (C (1 / 2 : ℚ) * g) := by
  have hc_ne : (C (1 / 2 : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr (by norm_num)
  rw [isCubicEightCongSol_iff, isCubicCongSol_iff]
  constructor
  · rintro ⟨hf, hg, ⟨q, hq⟩⟩
    refine ⟨mul_ne_zero hc_ne hf, mul_ne_zero hc_ne hg, ⟨C (1 / 2 : ℚ) * q, ?_⟩⟩
    calc
      (C (1 / 2 : ℚ) * f) ^ 3 + (C (1 / 2 : ℚ) * g) ^ 3 + 1
          = C (1 / 2 : ℚ) ^ 3 * (f ^ 3 + g ^ 3 + 8) := by
              linear_combination -C_half_cube_mul_eight
      _ = C (1 / 2 : ℚ) ^ 3 * (f * g * q) := by rw [hq]
      _ = (C (1 / 2 : ℚ) * f) * (C (1 / 2 : ℚ) * g) * (C (1 / 2 : ℚ) * q) := by ring
  · rintro ⟨hf, hg, ⟨q, hq⟩⟩
    refine ⟨(mul_ne_zero_iff.mp hf).2, (mul_ne_zero_iff.mp hg).2, ⟨2 * q, ?_⟩⟩
    calc
      f ^ 3 + g ^ 3 + 8
          = 8 * ((C (1 / 2 : ℚ) * f) ^ 3 + (C (1 / 2 : ℚ) * g) ^ 3 + 1) := by
              linear_combination -(f ^ 3 + g ^ 3) * C_half_cube_mul_eight
      _ = 8 * ((C (1 / 2 : ℚ) * f) * (C (1 / 2 : ℚ) * g) * q) := by rw [hq]
      _ = 2 * (C (1 / 2 : ℚ) ^ 2 * 4) * f * g * q := by ring
      _ = f * g * (2 * q) := by rw [C_half_sq_mul_four, mul_one]; ring

theorem isCubicEightCongSol_cubicSol22Alt :
    IsCubicEightCongSol cubicSol22Alt.1 cubicSol22Alt.2 := by
  rw [isCubicEightCongSol_iff_half, cubicSol22Alt_def]
  exact isCubicCongSol_cubicSol22

/-- Classification of primitive `(2, 2)` solutions to $f^3 + g^3 + 8 \equiv 0 \pmod{fg}$:
every such solution is affine equivalent to `(t^2 - t + 1, t^2 + t + 1)`. -/
theorem cubic_eight_deg_two_two {f g : ℚ[X]} (hsol : IsCubicEightCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 2) (hprim : IsPrimitivePair f g) :
    AffineEquivSol f g (X ^ 2 - X + 1) (X ^ 2 + X + 1) := by
  have hc_ne : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have hc_poly : (C (1 / 2 : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr hc_ne
  have hsol' : IsCubicCongSol (C (1 / 2 : ℚ) * f) (C (1 / 2 : ℚ) * g) :=
    (isCubicEightCongSol_iff_half f g).mp hsol
  have hf' : (C (1 / 2 : ℚ) * f).natDegree = 2 := by rw [natDegree_C_mul hc_ne, hf]
  have hg' : (C (1 / 2 : ℚ) * g).natDegree = 2 := by rw [natDegree_C_mul hc_ne, hg]
  have hprim' : IsPrimitivePair (C (1 / 2 : ℚ) * f) (C (1 / 2 : ℚ) * g) :=
    (isPrimitivePair_C_mul_iff hc_ne hc_ne f g).mpr hprim
  obtain ⟨u, v, hu, hfeq, hgeq⟩ :=
    (affineEquivSol_iff _ _ _ _).mp (cubic_deg_two_two_classification hsol' hf' hg' hprim')
  rw [cubicSol22_def, affineSub_mul, affineSub_C] at hfeq hgeq
  exact (affineEquivSol_iff _ _ _ _).mpr
    ⟨u, v, hu, mul_left_cancel₀ hc_poly hfeq, mul_left_cancel₀ hc_poly hgeq⟩

/-! ## Section 2.3: The Case $\deg f = 2, \deg g = 3$ -/

/-- Canonical `(2, 3)` cubic congruence solution `(-t^2, t^3 - 1)`. -/
@[expose] noncomputable def cubicSol23 : ℚ[X] × ℚ[X] := (-X ^ 2, X ^ 3 - 1)

lemma cubicSol23_def : cubicSol23 = (-X ^ 2, X ^ 3 - 1) := rfl

theorem isNonTrivialCubicSol_cubicSol23 :
    IsNonTrivialCubicSol cubicSol23.1 cubicSol23.2 := by
  have hdeg_f : cubicSol23.1.natDegree = 2 := by simp [cubicSol23_def]
  have hdeg_g : cubicSol23.2.natDegree = 3 := by
    rw [cubicSol23_def]
    have h3 : (X ^ 3 : ℚ[X]).natDegree = 3 := natDegree_X_pow 3
    have h0 : (1 : ℚ[X]).natDegree = 0 := natDegree_one
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h3, h0]; decide), h3]
  have hl : cubicSol23.1.leadingCoeff = -1 := by
    rw [cubicSol23_def]
    simp
  refine (isNonTrivialCubicSol_iff _ _).mpr ⟨(isCubicCongSol_iff _ _).mpr ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · exact ne_zero_of_natDegree_eq (by omega) hdeg_f
  · exact ne_zero_of_natDegree_eq (by omega) hdeg_g
  · refine ⟨-X * (X ^ 3 - 3), ?_⟩
    simp only [cubicSol23_def]
    ring
  · refine (isDepressed_iff _).mpr fun _ => ?_
    rw [hdeg_f, cubicSol23_def]
    simp
  · refine isPrimitivePair_of_coprime_natDegree ?_
    rw [hdeg_f, hdeg_g]
    decide
  · exact hasPowerFreeLeadingCoeff_of_leadingCoeff_eq_neg_one (by omega) hl

theorem cubicLambda_cubicSol23 :
    cubicLambda cubicSol23.1 cubicSol23.2 = -X * (X ^ 3 - 3) := by
  have hsol := isNonTrivialCubicSol_cubicSol23.isCubicCongSol
  apply mul_left_cancel₀ (mul_ne_zero hsol.ne_zero_left hsol.ne_zero_right)
  rw [mul_cubicLambda_eq hsol]
  simp only [cubicSol23_def]
  ring

private lemma cubic_deg_two_three_depressed {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 3) (hdep : IsDepressed f) :
    AffineEquivSol f g cubicSol23.1 cubicSol23.2 := by
  obtain ⟨hf_eq, ha₂⟩ := eq_C_mul_X_sq_add_C_of_isDepressed_deg_two hf hdep
  have hg_eq := eq_C_cubic_of_natDegree_three hg
  have hb₃ : g.coeff 3 ≠ 0 := coeff_natDegree_ne_zero (by omega) hg
  set a₂ : ℚ := f.coeff 2
  set a₀ : ℚ := f.coeff 0
  set b₃ : ℚ := g.coeff 3
  set b₂ : ℚ := g.coeff 2
  set b₁ : ℚ := g.coeff 1
  set b₀ : ℚ := g.coeff 0
  set u : ℚ := a₀ / a₂
  set A : ℚ := b₀ - b₂ * u
  set B : ℚ := b₁ - b₃ * u
  have hdvd_f : X ^ 2 + C u ∣ g - (C B * X + C A) := by
    refine ⟨C b₃ * X + C b₂, ?_⟩
    rw [hg_eq]
    simp only [A, B, map_sub, map_mul]
    ring
  have hmod_f := (dvd_cube_add_one_of_quad_even ha₂ hdvd_f).mp
    (hf_eq ▸ hsol.dvd_right_cube_add_one)
  by_cases hB : B = 0
  · have hA3 : A ^ 3 + 1 = 0 := by
      have h2 := hmod_f.2
      rw [hB] at h2
      linear_combination h2
    have hA_eq : A = -1 := cubic_rat_cube_add_one_eq_zero A hA3
    set L : ℚ[X] := C b₃ * X + C b₂
    set q : ℚ[X] := X ^ 2 + C u
    have hfq : f = C a₂ * q := by
      rw [hf_eq]
      simp only [q, u, mul_add, ← C_mul, mul_div_cancel₀ _ ha₂]
    have hLq : L * q = g + 1 := by
      have hg_diff : g - (C B * X + C A) = L * q := by
        rw [hg_eq]
        simp only [L, q, A, B, map_sub, map_mul]
        ring
      rw [hB, hA_eq, C_0, zero_mul, zero_add, C_neg, C_1] at hg_diff
      linear_combination -hg_diff
    have hdvd_L : g ∣ L ^ 3 + C (a₂ ^ 3) := by
      have hcube : g ∣ (g + 1) ^ 3 - 1 := by
        refine ⟨g ^ 2 + 3 * g + 3, ?_⟩
        ring
      have hmul : g ∣ L ^ 3 * (f ^ 3 + 1) := dvd_mul_of_dvd_right hsol.dvd_left_cube_add_one _
      have hid : L ^ 3 * (f ^ 3 + 1) - (L ^ 3 + C (a₂ ^ 3)) =
          C (a₂ ^ 3) * ((g + 1) ^ 3 - 1) := by
        rw [hfq, ← hLq]
        simp only [map_pow]
        ring
      have hdvd_diff : g ∣ L ^ 3 * (f ^ 3 + 1) - (L ^ 3 + C (a₂ ^ 3)) := by
        rw [hid]
        exact dvd_mul_of_dvd_right hcube _
      have := dvd_sub hmul hdvd_diff
      simpa using this
    rcases hdvd_L with ⟨k, hk⟩
    have hL_eq : L ^ 3 + C (a₂ ^ 3) =
        C (b₃ ^ 3) * X ^ 3 + (C (3 * b₃ ^ 2 * b₂) * X ^ 2 + C (3 * b₃ * b₂ ^ 2) * X +
          C (b₂ ^ 3 + a₂ ^ 3)) := by
      simp only [L, map_add, map_mul, map_pow, map_ofNat]
      ring
    have hL_deg : (L ^ 3 + C (a₂ ^ 3)).natDegree = 3 := by
      rw [hL_eq]
      have h3 : (C (b₃ ^ 3) * X ^ 3).natDegree = 3 := by
        rw [natDegree_C_mul (pow_ne_zero 3 hb₃), natDegree_X_pow]
      have hrem_le : (C (3 * b₃ ^ 2 * b₂) * X ^ 2 + C (3 * b₃ * b₂ ^ 2) * X +
          C (b₂ ^ 3 + a₂ ^ 3)).natDegree ≤ 2 := natDegree_quad_le_two _ _ _
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h3]
    have hL_ne : L ^ 3 + C (a₂ ^ 3) ≠ 0 := ne_zero_of_natDegree_eq (by omega) hL_deg
    have hk_ne : k ≠ 0 := fun h0 => hL_ne (by rw [hk, h0, mul_zero])
    have hk_deg : k.natDegree = 0 := by
      have hmul_deg := natDegree_mul hsol.ne_zero_right hk_ne
      rw [← hk, hL_deg, hg] at hmul_deg
      omega
    have hk_eq : k = C (k.coeff 0) := eq_C_of_natDegree_eq_zero hk_deg
    set c : ℚ := k.coeff 0
    have hcoeff3 : b₃ ^ 3 = b₃ * c := by
      have h3 := congrArg (fun p : ℚ[X] => p.coeff 3) hk
      rw [hL_eq, hk_eq, hg_eq] at h3
      simp only [coeff_add, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_X, coeff_C] at h3
      norm_num at h3
      exact h3
    have hc_eq : c = b₃ ^ 2 := by
      have : b₃ * (c - b₃ ^ 2) = 0 := by linear_combination -hcoeff3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb₃)
    have hL_id : L ^ 3 + C (a₂ ^ 3) = C (b₃ ^ 2) * g := by
      rw [hk, hk_eq, hc_eq, mul_comm]
    have hcoeff_all :
        C (b₃ ^ 3 - b₃ ^ 2 * b₃) * X ^ 3 + C (3 * b₃ ^ 2 * b₂ - b₃ ^ 2 * b₂) * X ^ 2 +
          C (3 * b₃ * b₂ ^ 2 - b₃ ^ 2 * b₁) * X + C (b₂ ^ 3 + a₂ ^ 3 - b₃ ^ 2 * b₀) = 0 := by
      have hdiff : (L ^ 3 + C (a₂ ^ 3)) - C (b₃ ^ 2) * g = 0 := sub_eq_zero.mpr hL_id
      rw [hL_eq, hg_eq] at hdiff
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hdiff ⊢
      linear_combination hdiff
    obtain ⟨_, h2, h1, h0⟩ := cubic_eq_zero_iff.mp hcoeff_all
    have hb₂_eq : b₂ = 0 := by
      have hmul : 2 * b₃ ^ 2 * b₂ = 0 := by linear_combination h2
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb₃))
    have hb₁_eq : b₁ = 0 := by
      rw [hb₂_eq] at h1
      have hmul : b₃ ^ 2 * b₁ = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hb₃)
    have hu_eq : u = 0 := by
      have hBu : b₁ - b₃ * u = 0 := hB
      rw [hb₁_eq, zero_sub, neg_eq_zero] at hBu
      exact (mul_eq_zero.mp hBu).resolve_left hb₃
    have ha₀_eq : a₀ = 0 := by
      have hu_mul : u * a₂ = a₀ := div_mul_cancel₀ a₀ ha₂
      rw [hu_eq, zero_mul] at hu_mul
      exact hu_mul.symm
    have hb₀_eq : b₀ = -1 := by
      have hAu : b₀ - b₂ * u = -1 := hA_eq
      rwa [hb₂_eq, zero_mul, sub_zero] at hAu
    have ha₂b₃ : a₂ ^ 3 = -b₃ ^ 2 := by
      rw [hb₂_eq, hb₀_eq] at h0
      linarith
    set w : ℚ := -b₃ / a₂
    have hw : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb₃) ha₂
    have ha₂_eq : a₂ = -w ^ 2 := by
      have hw2 : w ^ 2 = -a₂ := by
        dsimp [w]
        field_simp [ha₂]
        linear_combination ha₂b₃
      linarith
    have hb₃_eq : b₃ = w ^ 3 := by
      dsimp [w]
      field_simp [ha₂]
      linear_combination ha₂b₃
    have hf_final : affineSub w⁻¹ 0 f = cubicSol23.1 := by
      rw [hf_eq, ha₀_eq, ha₂_eq, cubicSol23_def]
      simp only [C_0, add_zero, affineSub_mul, affineSub_neg, affineSub_C, affineSub_pow,
        affineSub_X, C_neg, neg_mul]
      have hw1 : C (w ^ 2) * (C w⁻¹) ^ 2 = 1 := by
        rw [← C_pow, ← C_mul, show w ^ 2 * w⁻¹ ^ 2 = 1 by field_simp [hw], C_1]
      linear_combination -X ^ 2 * hw1
    have hg_final : affineSub w⁻¹ 0 g = cubicSol23.2 := by
      rw [hg_eq, hb₂_eq, hb₁_eq, hb₀_eq, hb₃_eq, cubicSol23_def]
      simp only [C_0, zero_mul, add_zero, C_neg, C_1, affineSub_add, affineSub_mul, affineSub_neg,
        affineSub_C, affineSub_one, affineSub_pow, affineSub_X]
      have hw1 : C (w ^ 3) * (C w⁻¹) ^ 3 = 1 := by
        rw [← C_pow, ← C_mul, show w ^ 3 * w⁻¹ ^ 3 = 1 by field_simp [hw], C_1]
      linear_combination X ^ 3 * hw1
    exact ((affineEquivSol_iff cubicSol23.1 cubicSol23.2 f g).mpr
      ⟨w⁻¹, 0, inv_ne_zero hw, hf_final.symm, hg_final.symm⟩).symm
  · exfalso
    have h3A2 : 3 * A ^ 2 = u * B ^ 2 := by
      have h := (mul_eq_zero.mp hmod_f.1).resolve_left hB
      linarith
    have hA_eq : A = 1 / 2 := by
      have h8A3 : (2 * A) ^ 3 = 1 := by
        have h2 : A ^ 3 - 3 * u * A * B ^ 2 + 1 = 0 := hmod_f.2
        linear_combination -h2 + 3 * A * h3A2
      have h2A := cubic_rat_cube_eq_one (2 * A) h8A3
      linarith
    have hu_eq : u = 3 / (4 * B ^ 2) := by
      rw [hA_eq] at h3A2
      have h4 : 4 * B ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hB)
      field_simp [h4]
      linarith
    have ha₀_eq : a₀ = 3 * a₂ / (4 * B ^ 2) := by
      have hu_mul : u * a₂ = a₀ := div_mul_cancel₀ a₀ ha₂
      rw [← hu_mul, hu_eq]
      ring
    set c : ℚ := 2 * B
    have hc : c ≠ 0 := mul_ne_zero (by norm_num) hB
    set f₂ : ℚ[X] := affineSub c⁻¹ 0 f
    set g₂ : ℚ[X] := affineSub c⁻¹ 0 g
    set α : ℚ := a₂ / c ^ 2
    set β₃ : ℚ := b₃ / c ^ 3
    set β₂ : ℚ := b₂ / c ^ 2
    have hα : α ≠ 0 := div_ne_zero ha₂ (pow_ne_zero 2 hc)
    have hβ₃ : β₃ ≠ 0 := div_ne_zero hb₃ (pow_ne_zero 3 hc)
    have hf₂_eq : f₂ = C α * (X ^ 2 + 3) := by
      have hf_sub : f₂ = affineSub c⁻¹ 0 (C a₂ * X ^ 2 + C a₀) := by rw [← hf_eq]
      rw [hf_sub, affineSub_add, affineSub_mul, affineSub_C, affineSub_C, affineSub_pow,
        affineSub_X, C_0, add_zero]
      have h1 : C a₂ * (C c⁻¹ * X) ^ 2 = C α * X ^ 2 := C_mul_C_inv_X_pow a₂ c 2
      have h2 : C a₀ = C α * 3 := by
        have ha₀' : a₀ = α * 3 := by
          dsimp [α, c]
          rw [ha₀_eq]
          field_simp [hB]
          ring
        rw [ha₀', map_mul, map_ofNat]
      linear_combination h1 + h2
    have hg₂_eq : 2 * g₂ = C (2 * β₃) * X ^ 3 + C (2 * β₂) * X ^ 2 +
        C (6 * β₃ + 1) * X + C (6 * β₂ + 1) := by
      have hg_sub : g₂ =
          affineSub c⁻¹ 0 (C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) := by
        rw [← hg_eq]
      have hg₂_step : g₂ = C β₃ * X ^ 3 + C β₂ * X ^ 2 +
          C (3 * β₃ + 1 / 2) * X + C (3 * β₂ + 1 / 2) := by
        rw [hg_sub, affineSub_add, affineSub_add, affineSub_add, affineSub_mul, affineSub_mul,
          affineSub_mul, affineSub_C, affineSub_C, affineSub_C, affineSub_C, affineSub_pow,
          affineSub_pow, affineSub_X, C_0, add_zero]
        have h3 : C b₃ * (C c⁻¹ * X) ^ 3 = C β₃ * X ^ 3 := C_mul_C_inv_X_pow b₃ c 3
        have h2 : C b₂ * (C c⁻¹ * X) ^ 2 = C β₂ * X ^ 2 := C_mul_C_inv_X_pow b₂ c 2
        have h1 : C b₁ * (C c⁻¹ * X) = C (3 * β₃ + 1 / 2) * X := by
          have hb₁' : b₁ * c⁻¹ = 3 * β₃ + 1 / 2 := by
            have hb₁_eq : b₁ = B + b₃ * u := by dsimp [B]; ring
            dsimp [β₃, c]
            rw [hb₁_eq, hu_eq]
            field_simp [hB]
            ring
          rw [← mul_assoc, ← C_mul, hb₁']
        have h0 : C b₀ = C (3 * β₂ + 1 / 2) := by
          have hb₀' : b₀ = 3 * β₂ + 1 / 2 := by
            have hb₀_eq : b₀ = A + b₂ * u := by dsimp [A]; ring
            dsimp [β₂, c]
            rw [hb₀_eq, hA_eq, hu_eq]
            field_simp [hB]
            ring
          rw [hb₀']
        linear_combination h3 + h2 + h1 + h0
      rw [hg₂_step]
      have hc3 : 2 * C (3 * β₃ + 1 / 2) = C (6 * β₃ + 1) := by
        rw [← C_ofNat, ← C_mul]
        congr 1
        ring
      have hc2 : 2 * C (3 * β₂ + 1 / 2) = C (6 * β₂ + 1) := by
        rw [← C_ofNat, ← C_mul]
        congr 1
        ring
      have hcb3 : 2 * C β₃ = C (2 * β₃) := by rw [← C_ofNat, ← C_mul]
      have hcb2 : 2 * C β₂ = C (2 * β₂) := by rw [← C_ofNat, ← C_mul]
      linear_combination X ^ 3 * hcb3 + X ^ 2 * hcb2 + X * hc3 + hc2
    have hsol₂ : IsCubicCongSol f₂ g₂ := hsol.affineSub c⁻¹ 0 (inv_ne_zero hc)
    have hg₂_deg : g₂.natDegree = 3 := by
      rw [show g₂ = affineSub c⁻¹ 0 g from rfl, affineSub_natDegree (inv_ne_zero hc), hg]
    set R₂ : ℚ := α ^ 3 * (72 * β₃ ^ 4 - 12 * β₃ ^ 3 + 2 * β₃ ^ 2 +
        48 * β₃ ^ 2 * β₂ ^ 2 - 12 * β₃ * β₂ ^ 2 + 8 * β₃ ^ 2 * β₂ + 8 * β₂ ^ 4)
    set R₁ : ℚ := 4 * α ^ 3 * (β₂ - β₃) * (β₂ ^ 2 + 3 * β₃ ^ 2 - β₃)
    set R₀ : ℚ := 8 * β₃ ^ 4 * (27 * α ^ 3 + 1) +
        α ^ 3 * (6 * β₂ + 1) *
          (24 * β₃ ^ 2 * β₂ - 4 * β₃ * β₂ + 4 * β₂ ^ 3 + 2 * β₃ ^ 2)
    set Q₂ : ℚ[X] := C (α ^ 3) * (C (4 * β₃ ^ 3) * X ^ 3 - C (4 * β₃ ^ 2 * β₂) * X ^ 2 +
        C (2 * β₃ * (12 * β₃ ^ 2 - β₃ + 2 * β₂ ^ 2)) * X -
        C (24 * β₃ ^ 2 * β₂ - 4 * β₃ * β₂ + 4 * β₂ ^ 3 + 2 * β₃ ^ 2))
    have hdiv_id :
        8 * C (β₃ ^ 4) * (f₂ ^ 3 + 1) - (C R₂ * X ^ 2 + C R₁ * X + C R₀) = (2 * g₂) * Q₂ := by
      rw [hf₂_eq, hg₂_eq]
      simp only [R₂, R₁, R₀, Q₂, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
      ring
    have hg₂_dvd_rem :
        g₂ ∣ 8 * C (β₃ ^ 4) * (f₂ ^ 3 + 1) - (C R₂ * X ^ 2 + C R₁ * X + C R₀) :=
      ⟨2 * Q₂, by linear_combination hdiv_id⟩
    have hg₂_dvd_scaled : g₂ ∣ 8 * C (β₃ ^ 4) * (f₂ ^ 3 + 1) :=
      dvd_mul_of_dvd_right hsol₂.dvd_left_cube_add_one _
    have hr_deg : C R₂ * X ^ 2 + C R₁ * X + C R₀ = 0 ∨
        (C R₂ * X ^ 2 + C R₁ * X + C R₀).natDegree < g₂.natDegree := by
      rw [hg₂_deg]
      right
      exact lt_of_le_of_lt (natDegree_quad_le_two R₂ R₁ R₀) (by decide)
    have hr_zero := (dvd_iff_remainder_eq_zero hr_deg hg₂_dvd_rem).mp hg₂_dvd_scaled
    obtain ⟨hR₂_eq, hR₁_eq, _⟩ := quad_eq_zero_iff.mp hr_zero
    have hfac₁ : (β₂ - β₃) * (β₂ ^ 2 + 3 * β₃ ^ 2 - β₃) = 0 := by
      have hmul : 4 * α ^ 3 * ((β₂ - β₃) * (β₂ ^ 2 + 3 * β₃ ^ 2 - β₃)) = 0 := by
        dsimp [R₁] at hR₁_eq
        linear_combination hR₁_eq
      have hne0 : 4 * α ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hα)
      exact (mul_eq_zero.mp hmul).resolve_left hne0
    have hR₂_core : 72 * β₃ ^ 4 - 12 * β₃ ^ 3 + 2 * β₃ ^ 2 +
        48 * β₃ ^ 2 * β₂ ^ 2 - 12 * β₃ * β₂ ^ 2 + 8 * β₃ ^ 2 * β₂ + 8 * β₂ ^ 4 = 0 := by
      have hα3 : α ^ 3 ≠ 0 := pow_ne_zero 3 hα
      exact (mul_eq_zero.mp hR₂_eq).resolve_left hα3
    rcases mul_eq_zero.mp hfac₁ with hsub | hquad
    · have hβ₂ : β₂ = β₃ := sub_eq_zero.mp hsub
      rw [hβ₂] at hR₂_core
      have hsq : β₃ ^ 2 * (64 * β₃ ^ 2 - 8 * β₃ + 1) = 0 := by
        linear_combination 1 / 2 * hR₂_core
      have hq : 64 * β₃ ^ 2 - 8 * β₃ + 1 = 0 :=
        (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hβ₃)
      have hpos : (16 * β₃ - 1) ^ 2 + 3 = 0 := by linear_combination 4 * hq
      linarith [sq_nonneg (16 * β₃ - 1)]
    · have hβ₂_sq : β₂ ^ 2 = β₃ - 3 * β₃ ^ 2 := by linarith
      have hlin : β₃ ^ 2 * (3 * β₃ + β₂ - 1 / 4) = 0 := by
        linear_combination 1 / 8 * hR₂_core -
          (6 * β₃ ^ 2 - 3 / 2 * β₃ + β₂ ^ 2 + (β₃ - 3 * β₃ ^ 2)) * hβ₂_sq
      have hβ₂_lin : β₂ = 1 / 4 - 3 * β₃ := by
        have h := (mul_eq_zero.mp hlin).resolve_left (pow_ne_zero 2 hβ₃)
        linarith
      rw [hβ₂_lin] at hquad
      have h13 : (48 * β₃ - 5) ^ 2 = 13 := by linear_combination 192 * hquad
      exact not_exists_sq_eq_thirteen ⟨48 * β₃ - 5, h13⟩

/-- Classification of `(2, 3)` solutions to the cubic congruence: every solution `(f, g)`
with $\deg f = 2$ and $\deg g = 3$ is affine equivalent to `(-t^2, t^3 - 1)`. -/
theorem cubic_deg_two_three_classification {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 3) :
    AffineEquivSol f g cubicSol23.1 cubicSol23.2 := by
  obtain ⟨v, hv⟩ := exists_affine_shift_isDepressed f
  set f₁ : ℚ[X] := affineSub 1 v f
  set g₁ : ℚ[X] := affineSub 1 v g
  have hsol₁ : IsCubicCongSol f₁ g₁ := hsol.affineSub 1 v one_ne_zero
  have hf₁ : f₁.natDegree = 2 := by simpa [f₁, affineSub_natDegree one_ne_zero] using hf
  have hg₁ : g₁.natDegree = 3 := by simpa [g₁, affineSub_natDegree one_ne_zero] using hg
  have heq : AffineEquivSol f g f₁ g₁ :=
    ((affineEquivSol_iff f₁ g₁ f g).mpr ⟨1, v, one_ne_zero, rfl, rfl⟩).symm
  exact heq.trans (cubic_deg_two_three_depressed hsol₁ hf₁ hg₁ hv)

/-- Non-trivial cubic congruence classification for $\deg f = 2$ and $\deg g = 3$. -/
theorem cubic_deg_two_three_nonTrivial_classification {f g : ℚ[X]} (hsol : IsNonTrivialCubicSol f g)
    (hf : f.natDegree = 2) (hg : g.natDegree = 3) :
    AffineEquivSol f g cubicSol23.1 cubicSol23.2 :=
  cubic_deg_two_three_classification hsol.isCubicCongSol hf hg

end Papers.arxiv_2106_14558
