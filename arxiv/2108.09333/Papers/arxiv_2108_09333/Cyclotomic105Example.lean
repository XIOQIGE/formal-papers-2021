module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2108_09333.NecklaceOperators

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Necklace and Cyclotomic Factorizations for `d = 105`

This module formalizes the explicit necklace polynomial and cyclotomic computations of
Example 1.3 and Section 1.3 ($d = 105$) from Doyle–Fili–Hyde (`arXiv:2108.09333v1`).

## Main declarations
- `Papers.arxiv_2108_09333.necklacePoly_105_eq`,
  `Papers.arxiv_2108_09333.X_pow_sub_one_dvd_necklacePoly_105`,
  `Papers.arxiv_2108_09333.cyclotomic_105_sub_one_factors`: explicit cyclotomic factorizations
  of $M_{105}(x)$ and $\Phi_{105}(x) - 1$ (Example 1.3 and Section 1.3).

## Source correspondence
- Example 1.3 (`\eqref{eqn neck factor}`): `necklacePoly_105_eq`,
  `X_pow_sub_one_dvd_necklacePoly_105`.
- Section 1.3: `cyclotomic_105_sub_one_factors`.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

/-! ### Cyclotomic factorizations of `M_{105}(x)` and `Φ_{105}(x) - 1` (Example 1.3 & §1.3) -/

/-- Example 1.3 (`\eqref{eqn neck factor}`): explicit expansion of `M_{105}(x)`. -/
theorem necklacePoly_105_eq :
    necklacePoly 105 =
      Polynomial.C (1 / 105 : ℚ) *
        (Polynomial.X ^ 105 - Polynomial.X ^ 35 - Polynomial.X ^ 21 - Polynomial.X ^ 15 +
          Polynomial.X ^ 7 + Polynomial.X ^ 5 + Polynomial.X ^ 3 - Polynomial.X) := by
  have hmp {a b : ℕ} (h : Nat.Coprime a b) : ArithmeticFunction.moebius (a * b) =
      ArithmeticFunction.moebius a * ArithmeticFunction.moebius b :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have hm3 : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm5 : ArithmeticFunction.moebius 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm7 : ArithmeticFunction.moebius 7 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm35 : ArithmeticFunction.moebius 35 = 1 := by
    rw [show (35 : ℕ) = 5 * 7 by decide, hmp (by decide), hm5, hm7]; ring
  calc necklacePoly 105
      = Polynomial.C (1 / 105 : ℚ) * (Polynomial.C ((105 : ℕ) : ℚ) * necklacePoly 105) := by
        rw [← mul_assoc, ← Polynomial.C_mul]; norm_num
    _ = Polynomial.C (1 / 105 : ℚ) *
          (Polynomial.X ^ 105 - Polynomial.X ^ 35 - Polynomial.X ^ 21 - Polynomial.X ^ 15 +
            Polynomial.X ^ 7 + Polynomial.X ^ 5 + Polynomial.X ^ 3 - Polynomial.X) := by
        rw [C_mul_necklacePoly (by decide : 1 ≤ 105),
          show (105 : ℕ).divisors = {1, 3, 5, 7, 15, 21, 35, 105} by decide]
        simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
          or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
          ArithmeticFunction.moebius_apply_one]
        rw [show (15 : ℕ) = 3 * 5 by decide, hmp (by decide),
          show (21 : ℕ) = 3 * 7 by decide, hmp (by decide),
          show (105 : ℕ) = 3 * 35 by decide, hmp (by decide), hm3, hm5, hm7, hm35]
        norm_num; ring

private lemma cyclotomic_prod_eight_six_eq :
    Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
      Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ =
      (Polynomial.X ^ 8 - 1) * (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) := by
  have h8 : ∏ i ∈ ({1, 2, 4, 8} : Finset ℕ), Polynomial.cyclotomic i ℚ = Polynomial.X ^ 8 - 1 :=
    (show (8 : ℕ).divisors = {1, 2, 4, 8} by decide) ▸
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by decide) ℚ
  have h6 : ∏ i ∈ ({1, 2, 3, 6} : Finset ℕ), Polynomial.cyclotomic i ℚ = Polynomial.X ^ 6 - 1 :=
    (show (6 : ℕ).divisors = {1, 2, 3, 6} by decide) ▸
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by decide) ℚ
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton] at h8 h6
  rw [Polynomial.cyclotomic_one, Polynomial.cyclotomic_two] at h6
  have h6_fac : (Polynomial.X - 1 : ℚ[X]) * ((Polynomial.X + 1) *
      (Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 6 ℚ)) =
      (Polynomial.X - 1) * ((Polynomial.X + 1) * (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1)) := by
    rw [h6]; ring
  have h36 : Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 6 ℚ =
      Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 :=
    mul_left_cancel₀ (by simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-1 : ℚ))
      (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) h6_fac)
  calc Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
        Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ
      = (Polynomial.cyclotomic 1 ℚ * (Polynomial.cyclotomic 2 ℚ *
          (Polynomial.cyclotomic 4 ℚ * Polynomial.cyclotomic 8 ℚ))) *
        (Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 6 ℚ) := by ring
    _ = (Polynomial.X ^ 8 - 1) * (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) := by rw [h8, h36]

private lemma isCoprime_X_pow_eight_sub_one_X_pow_four_add_sq_add_one :
    IsCoprime (Polynomial.X ^ 8 - 1 : ℚ[X]) (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) := by
  refine ⟨Polynomial.C (-1 / 3 : ℚ) * (Polynomial.X ^ 2 + 2),
    Polynomial.C (1 / 3 : ℚ) * (Polynomial.X ^ 6 + Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 1),
    ?_⟩
  have hc : Polynomial.C (-1 / 3 : ℚ) = -Polynomial.C (1 / 3 : ℚ) := by
    rw [← Polynomial.C_neg]; congr 1; norm_num
  rw [hc]
  calc -Polynomial.C (1 / 3 : ℚ) * (Polynomial.X ^ 2 + 2) * (Polynomial.X ^ 8 - 1) +
        Polynomial.C (1 / 3 : ℚ) *
          (Polynomial.X ^ 6 + Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 1) *
          (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1)
      = Polynomial.C (1 / 3 : ℚ) * Polynomial.C 3 := by rw [Polynomial.C_ofNat]; ring
    _ = 1 := by rw [← Polynomial.C_mul]; norm_num

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_of_modEq {m a b : ℕ} (hab : b ≤ a)
    (hmod : a ≡ b [MOD m]) :
    (Polynomial.X ^ m - 1 : ℚ[X]) ∣ Polynomial.X ^ a - Polynomial.X ^ b := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).mp hmod.symm
  have ha : a = b + m * k := by omega
  have hfac : (Polynomial.X ^ a - Polynomial.X ^ b : ℚ[X]) =
      Polynomial.X ^ b * ((Polynomial.X ^ m) ^ k - 1) := by
    rw [ha, pow_add, pow_mul]; ring
  rw [hfac]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one (Polynomial.X ^ m : ℚ[X]) k) _

private lemma X_pow_four_add_sq_add_one_dvd_X_pow_sub_X_pow_of_modEq_six {a b : ℕ} (hab : b ≤ a)
    (hmod : a ≡ b [MOD 6]) :
    (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : ℚ[X]) ∣ Polynomial.X ^ a - Polynomial.X ^ b :=
  dvd_trans ⟨Polynomial.X ^ 2 - 1, by ring⟩ (X_pow_sub_one_dvd_X_pow_sub_X_pow_of_modEq hab hmod)

private lemma X_pow_sub_one_dvd_of_cyclotomic_eight_six_X {P : ℚ[X]}
    (hdvd_full : Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
      Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ *
      Polynomial.X ∣ P)
    {n : ℕ} (hn : n ∈ ({1, 2, 3, 4, 6, 8} : Finset ℕ)) :
    (Polynomial.X ^ n - 1 : ℚ[X]) ∣ P := by
  have hn_pos : 0 < n := by fin_cases hn <;> decide
  have hsub : n.divisors ⊆ {1, 2, 3, 4, 6, 8} := by fin_cases hn <;> decide
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn_pos ℚ]
  have hprod_all : (∏ i ∈ ({1, 2, 3, 4, 6, 8} : Finset ℕ), Polynomial.cyclotomic i ℚ) =
      Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
        Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    ring
  have hdvd_eight : (∏ i ∈ n.divisors, Polynomial.cyclotomic i ℚ) ∣
      Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
        Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ :=
    hprod_all ▸ Finset.prod_dvd_prod_of_subset _ _ _ hsub
  exact dvd_trans (dvd_mul_of_dvd_left hdvd_eight _) hdvd_full

/-- Example 1.3: `Φ_8 Φ_6 Φ_4 Φ_3 Φ_2 Φ_1 X` divides `M_{105}(X)` and `X ^ n - 1 ∣ M_{105}(X)`
for `n ∈ {1, 2, 3, 4, 6, 8}`. -/
theorem X_pow_sub_one_dvd_necklacePoly_105 :
    (Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
        Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ *
        Polynomial.X ∣ necklacePoly 105) ∧
      ∀ n ∈ ({1, 2, 3, 4, 6, 8} : Finset ℕ),
        (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly 105 := by
  let Q : ℚ[X] := Polynomial.X ^ 104 - Polynomial.X ^ 34 - Polynomial.X ^ 20 - Polynomial.X ^ 14 +
    Polynomial.X ^ 6 + Polynomial.X ^ 4 + Polynomial.X ^ 2 - 1
  have d8 (a b : ℕ) (hab : b ≤ a) (hm : a ≡ b [MOD 8]) :
      (Polynomial.X ^ 8 - 1 : ℚ[X]) ∣ Polynomial.X ^ a - Polynomial.X ^ b :=
    X_pow_sub_one_dvd_X_pow_sub_X_pow_of_modEq hab hm
  have d6 (a b : ℕ) (hab : b ≤ a) (hm : a ≡ b [MOD 6]) :
      (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : ℚ[X]) ∣ Polynomial.X ^ a - Polynomial.X ^ b :=
    X_pow_four_add_sq_add_one_dvd_X_pow_sub_X_pow_of_modEq_six hab hm
  have hQ8 : (Polynomial.X ^ 8 - 1 : ℚ[X]) ∣ Q := by
    rw [show Q = (Polynomial.X ^ 104 - Polynomial.X ^ 0) - (Polynomial.X ^ 34 - Polynomial.X ^ 2) -
      (Polynomial.X ^ 20 - Polynomial.X ^ 4) - (Polynomial.X ^ 14 - Polynomial.X ^ 6) by
        dsimp only [Q]; ring]
    exact dvd_sub (dvd_sub (dvd_sub (d8 104 0 (by decide) (by decide))
      (d8 34 2 (by decide) (by decide))) (d8 20 4 (by decide) (by decide)))
      (d8 14 6 (by decide) (by decide))
  have hQ6 : (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : ℚ[X]) ∣ Q := by
    rw [show Q = (Polynomial.X ^ 104 - Polynomial.X ^ 2) - (Polynomial.X ^ 34 - Polynomial.X ^ 4) -
      (Polynomial.X ^ 20 - Polynomial.X ^ 2) - (Polynomial.X ^ 14 - Polynomial.X ^ 2) +
      (Polynomial.X ^ 6 - Polynomial.X ^ 0) by dsimp only [Q]; ring]
    exact dvd_add (dvd_sub (dvd_sub (dvd_sub (d6 104 2 (by decide) (by decide))
      (d6 34 4 (by decide) (by decide))) (d6 20 2 (by decide) (by decide)))
      (d6 14 2 (by decide) (by decide))) (d6 6 0 (by decide) (by decide))
  have hdvd_full :
      Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
        Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ *
        Polynomial.X ∣ necklacePoly 105 := by
    rw [cyclotomic_prod_eight_six_eq, necklacePoly_105_eq]
    have hmul : Polynomial.X ^ 105 - Polynomial.X ^ 35 - Polynomial.X ^ 21 - Polynomial.X ^ 15 +
        Polynomial.X ^ 7 + Polynomial.X ^ 5 + Polynomial.X ^ 3 - Polynomial.X =
        Polynomial.X * Q := by dsimp only [Q]; ring
    rw [hmul]
    obtain ⟨R, hR⟩ := isCoprime_X_pow_eight_sub_one_X_pow_four_add_sq_add_one.mul_dvd hQ8 hQ6
    refine ⟨Polynomial.C (1 / 105 : ℚ) * R, ?_⟩
    rw [hR]; ring
  exact ⟨hdvd_full, fun _ hn ↦ X_pow_sub_one_dvd_of_cyclotomic_eight_six_X hdvd_full hn⟩

private noncomputable def listToPoly : List ℤ → ℚ[X]
  | [] => 0
  | a :: as => Polynomial.C (a : ℚ) + Polynomial.X * listToPoly as

private def listPolyAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listPolyAdd xs ys

private def listPolyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: listPolyScale c xs

private def listPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => listPolyAdd (listPolyScale a bs) (0 :: listPolyMul as bs)

private def listMonomial (c : ℤ) : ℕ → List ℤ
  | 0 => [c]
  | n + 1 => 0 :: listMonomial c n

private def listXPowSubOne (n : ℕ) : List ℤ :=
  listPolyAdd (listMonomial 1 n) [-1]

private def listOfPairs : List (ℤ × ℕ × ℕ) → List ℤ
  | [] => []
  | (c, a, b) :: ts =>
    listPolyAdd (listPolyAdd (listMonomial c a) (listMonomial (-c) b)) (listOfPairs ts)

private lemma listToPoly_add (xs ys : List ℤ) :
    listToPoly (listPolyAdd xs ys) = listToPoly xs + listToPoly ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listPolyAdd, listToPoly]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listPolyAdd, listToPoly]
    | cons y ys =>
      simp only [listPolyAdd, listToPoly, Int.cast_add, Polynomial.C_add, ih]
      ring

private lemma listToPoly_scale (c : ℤ) (xs : List ℤ) :
    listToPoly (listPolyScale c xs) = Polynomial.C (c : ℚ) * listToPoly xs := by
  induction xs with
  | nil => simp [listPolyScale, listToPoly]
  | cons x xs ih =>
    simp only [listPolyScale, listToPoly, Int.cast_mul, Polynomial.C_mul, ih]
    ring

private lemma listToPoly_mul (xs ys : List ℤ) :
    listToPoly (listPolyMul xs ys) = listToPoly xs * listToPoly ys := by
  induction xs with
  | nil => simp [listPolyMul, listToPoly]
  | cons x xs ih =>
    simp only [listPolyMul, listToPoly_add, listToPoly_scale, listToPoly, Int.cast_zero,
      Polynomial.C_0, zero_add, ih]
    ring

private lemma listToPoly_monomial (c : ℤ) (n : ℕ) :
    listToPoly (listMonomial c n) = Polynomial.C (c : ℚ) * Polynomial.X ^ n := by
  induction n with
  | zero => simp [listMonomial, listToPoly]
  | succ n ih =>
    simp only [listMonomial, listToPoly, Int.cast_zero, Polynomial.C_0, zero_add, ih]
    ring

private lemma listToPoly_xPowSubOne (n : ℕ) :
    listToPoly (listXPowSubOne n) = Polynomial.X ^ n - 1 := by
  simp only [listXPowSubOne, listToPoly_add, listToPoly_monomial, Int.cast_one, Polynomial.C_1,
    one_mul, listToPoly, Int.cast_neg, Polynomial.C_neg, mul_zero, add_zero, sub_eq_add_neg]

private lemma listToPoly_ofPairs (L : List (ℤ × ℕ × ℕ)) :
    listToPoly (listOfPairs L) =
      (L.map fun t ↦ (t.1 : ℚ[X]) * (Polynomial.X ^ t.2.1 - Polynomial.X ^ t.2.2)).sum := by
  induction L with
  | nil => simp [listOfPairs, listToPoly]
  | cons t ts ih =>
    rcases t with ⟨c, a, b⟩
    simp only [listOfPairs, listToPoly_add, listToPoly_monomial, List.map_cons, List.sum_cons, ih]
    rw [Int.cast_neg, Polynomial.C_neg, Polynomial.C_eq_intCast]
    ring

/-- Section 1.3: `Φ_8 Φ_6 Φ_4 Φ_3 Φ_2 Φ_1 X` divides `Φ_{105}(X) - 1`, and `X ^ n - 1` divides
`Φ_{105}(X) - 1` for `n ∈ {1, 2, 3, 4, 6, 8}`. -/
theorem cyclotomic_105_sub_one_factors :
    (Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
        Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ *
        Polynomial.X ∣ Polynomial.cyclotomic 105 ℚ - 1) ∧
      ∀ n ∈ ({1, 2, 3, 4, 6, 8} : Finset ℕ),
        (Polynomial.X ^ n - 1 : ℚ[X]) ∣ Polynomial.cyclotomic 105 ℚ - 1 := by
  let X : ℚ[X] := Polynomial.X
  let q105List : List ℤ :=
    [1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0,
     -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]
  let Q105 : ℚ[X] := listToPoly q105List
  let P105 : ℚ[X] := listToPoly (1 :: q105List)
  have hcyc105 : Polynomial.cyclotomic 105 ℚ = P105 := by
    have hcyc_set (m : ℕ) (hm : 0 < m) (S : Finset ℕ) (hS : m.divisors = S) :
        ∏ i ∈ S, Polynomial.cyclotomic i ℚ = X ^ m - 1 :=
      hS ▸ Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℚ
    have hprod := hcyc_set 105 (by decide) {1, 3, 5, 7, 15, 21, 35, 105} (by decide)
    have h35 := hcyc_set 35 (by decide) {1, 5, 7, 35} (by decide)
    have h21 := hcyc_set 21 (by decide) {1, 3, 7, 21} (by decide)
    have h15 := hcyc_set 15 (by decide) {1, 3, 5, 15} (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      at hprod h35 h21 h15
    have hident :
        P105 * ((X ^ 35 - 1) * (X ^ 21 - 1) * (X ^ 15 - 1) * (X - 1)) =
        (X ^ 105 - 1) * ((X ^ 7 - 1) * (X ^ 5 - 1) * (X ^ 3 - 1)) := by
      dsimp only [P105, X]
      rw [← listToPoly_xPowSubOne 35, ← listToPoly_xPowSubOne 21, ← listToPoly_xPowSubOne 15,
        ← listToPoly_xPowSubOne 105, ← listToPoly_xPowSubOne 7, ← listToPoly_xPowSubOne 5,
        ← listToPoly_xPowSubOne 3, ← pow_one (Polynomial.X : ℚ[X]), ← listToPoly_xPowSubOne 1]
      simp only [← listToPoly_mul]
      exact congr_arg listToPoly (by decide)
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h7 := Polynomial.cyclotomic_prime_mul_X_sub_one ℚ 7
    have h5 := Polynomial.cyclotomic_prime_mul_X_sub_one ℚ 5
    have h3 := Polynomial.cyclotomic_prime_mul_X_sub_one ℚ 3
    let R := Polynomial.cyclotomic 1 ℚ * (Polynomial.cyclotomic 3 ℚ *
      (Polynomial.cyclotomic 5 ℚ * (Polynomial.cyclotomic 7 ℚ * (Polynomial.cyclotomic 15 ℚ *
      (Polynomial.cyclotomic 21 ℚ * Polynomial.cyclotomic 35 ℚ)))))
    have hR_mul :
        R * ((X ^ 7 - 1) * (X ^ 5 - 1) * (X ^ 3 - 1)) =
        (X ^ 35 - 1) * (X ^ 21 - 1) * (X ^ 15 - 1) * (X - 1) := by
      dsimp only [R, X]; rw [← h35, ← h21, ← h15, ← h7, ← h5, ← h3, Polynomial.cyclotomic_one]; ring
    have hstep : Polynomial.cyclotomic 105 ℚ *
        ((X ^ 35 - 1) * (X ^ 21 - 1) * (X ^ 15 - 1) * (X - 1)) =
        P105 * ((X ^ 35 - 1) * (X ^ 21 - 1) * (X ^ 15 - 1) * (X - 1)) := by
      rw [hident, ← hR_mul, ← hprod]; dsimp only [R, X]; ring
    have hfac_ne : (X ^ 35 - 1) * (X ^ 21 - 1) * (X ^ 15 - 1) * (X - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.X_pow_sub_C_ne_zero (by decide) 1)
        (Polynomial.X_pow_sub_C_ne_zero (by decide) 1))
        (Polynomial.X_pow_sub_C_ne_zero (by decide) 1)) (Polynomial.X_sub_C_ne_zero 1)
    exact mul_right_cancel₀ hfac_ne hstep
  have hQ105_eq : P105 - 1 = Polynomial.X * Q105 := by
    simp [P105, Q105, listToPoly]
  have hdvd_pair_sum : ∀ (m : ℕ) (L : List (ℤ × ℕ × ℕ)),
      (∀ t ∈ L, t.2.2 ≤ t.2.1 ∧ t.2.1 ≡ t.2.2 [MOD m]) →
      (Polynomial.X ^ m - 1 : ℚ[X]) ∣
        (L.map fun t ↦ (t.1 : ℚ[X]) * (X ^ t.2.1 - X ^ t.2.2)).sum := by
    intro m L hL
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have ht := hL t List.mem_cons_self
      exact dvd_add
        (dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_X_pow_of_modEq ht.1 ht.2) _)
        (ih fun s hs ↦ hL s (List.mem_cons_of_mem t hs))
  let L8 : List (ℤ × ℕ × ℕ) :=
    [(1, 47, 7), (1, 46, 6), (1, 45, 5), (-1, 42, 2), (-1, 41, 1), (-2, 40, 0), (-1, 39, 7),
     (-1, 38, 6), (1, 35, 3), (1, 34, 2), (1, 33, 1), (1, 32, 0), (1, 31, 7), (1, 30, 6),
     (-1, 27, 3), (-1, 25, 1), (-1, 23, 7), (-1, 21, 5), (-1, 19, 3), (1, 16, 0), (1, 15, 7),
     (1, 14, 6), (1, 13, 5), (1, 12, 4), (1, 11, 3), (-1, 8, 0)]
  have hQ105_8_eq : Q105 = (L8.map fun t ↦ (t.1 : ℚ[X]) * (X ^ t.2.1 - X ^ t.2.2)).sum := by
    dsimp only [Q105, X]
    rw [← listToPoly_ofPairs L8]
    exact congr_arg listToPoly (by decide)
  have hQ105_8 : (Polynomial.X ^ 8 - 1 : ℚ[X]) ∣ Q105 := by
    rw [hQ105_8_eq]
    exact hdvd_pair_sum 8 L8 (by decide)
  let L6 : List (ℤ × ℕ × ℕ) :=
    [(1, 47, 5), (1, 46, 4), (1, 45, 3), (-1, 42, 0), (-1, 41, 5), (-2, 40, 4), (-1, 39, 3),
     (-1, 38, 2), (1, 35, 5), (1, 34, 4), (1, 33, 3), (1, 32, 2), (1, 31, 1), (1, 30, 0),
     (-1, 27, 3), (-1, 25, 1), (-1, 23, 5), (-1, 21, 3), (-1, 19, 1), (1, 16, 4), (1, 15, 3),
     (1, 14, 2), (1, 13, 1), (1, 12, 0), (1, 11, 5), (-1, 8, 2), (-1, 7, 1), (-2, 6, 0)]
  have hQ105_6_eq : Q105 = (L6.map fun t ↦ (t.1 : ℚ[X]) * (X ^ t.2.1 - X ^ t.2.2)).sum := by
    dsimp only [Q105, X]
    rw [← listToPoly_ofPairs L6]
    exact congr_arg listToPoly (by decide)
  have hQ105_6 : (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 : ℚ[X]) ∣ Q105 := by
    rw [hQ105_6_eq]
    exact dvd_trans ⟨Polynomial.X ^ 2 - 1, by ring⟩ (hdvd_pair_sum 6 L6 (by decide))
  have hdvd_full :
      Polynomial.cyclotomic 8 ℚ * Polynomial.cyclotomic 6 ℚ * Polynomial.cyclotomic 4 ℚ *
        Polynomial.cyclotomic 3 ℚ * Polynomial.cyclotomic 2 ℚ * Polynomial.cyclotomic 1 ℚ *
        Polynomial.X ∣ Polynomial.cyclotomic 105 ℚ - 1 := by
    rw [hcyc105, hQ105_eq, cyclotomic_prod_eight_six_eq, mul_comm Polynomial.X Q105]
    exact mul_dvd_mul_right
      (isCoprime_X_pow_eight_sub_one_X_pow_four_add_sq_add_one.mul_dvd hQ105_8 hQ105_6) _
  exact ⟨hdvd_full, fun _ hn ↦ X_pow_sub_one_dvd_of_cyclotomic_eight_six_X hdvd_full hn⟩

end Papers.arxiv_2108_09333
