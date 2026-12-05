module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, Minh Quy Pham, Thang Pham,
   "Structural theorems on the distance sets over finite fields", arXiv:2111.14076,
   https://arxiv.org/abs/2111.14076. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14076.ExactFormulas

/-!
# Upper Bounds on Square-Plus-Zero Distance Pairs and Square Distance Sets

Upper bounds on the combined count $\mathcal{SQ}(A) + \mathcal{ZR}(A)$ of square-distance and
zero-distance pairs in finite subsets $A \subseteq F^d$ over finite fields of odd characteristic,
together with the resulting cardinality bounds on square distance sets across all residue classes
of the dimension $d$ and field size $|F|$ modulo $4$.

## Main declarations

- **Upper bounds on $\mathcal{SQ}(A) + \mathcal{ZR}(A)$**:
  `sqDistCount_add_zeroDistCount_le_of_three_three`,
  `sqDistCount_add_zeroDistCount_le_of_odd_one_or_one`,
  `sqDistCount_add_zeroDistCount_le_of_two_three`,
  `sqDistCount_add_zeroDistCount_le_of_even_zero_or_one`, `sqDistCount_add_zeroDistCount_le`.
- **Cardinality bounds for square distance sets**: `card_le_of_isSquareDistSet_three_three`,
  `card_le_of_isSquareDistSet_odd_one_or_one`, `card_le_of_isSquareDistSet_two_three`,
  `card_le_of_isSquareDistSet_even_zero_or_one`, `card_le_of_isSquareDistSet`.
- **Concrete non-vacuity and sharpness witnesses**:
  `sqDistCount_add_zeroDistCount_three_three_witness_zmod3`,
  `sqDistCount_add_zeroDistCount_odd_sharp_witness_zmod5`,
  `sqDistCount_add_zeroDistCount_two_three_sharp_witness_zmod3`,
  `sqDistCount_add_zeroDistCount_even_sharp_witness_zmod5`,
  `sqDistCount_add_zeroDistCount_four_zero_sharp_witness_zmod3`.

## Source correspondence

`main.tex`, Section 1 (``, ``) and
Section 4 (subsections 4.1–4.4).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2111_14076.FiniteFieldDistance

/-! ### Private Helpers -/

private lemma exists_isPrimitive_addChar (F : Type*) [Field F] [Finite F] :
    ∃ e : AddChar F ℂ, e.IsPrimitive := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact ⟨FiniteField.traceAddChar p F, FiniteField.isPrimitive_traceAddChar p F⟩

private lemma card_pos_real (F : Type*) [Field F] [Fintype F] : (0 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma two_lt_card_real {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    (2 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast two_lt_card_of_ringChar_ne_two hF

private lemma rpow_mul_rpow_of_pos {q : ℝ} (hq : 0 < q) (x y z : ℝ) (hxyz : x + y = z) :
    q ^ x * q ^ y = q ^ z := by rw [← Real.rpow_add hq, hxyz]

private lemma rpow_mul_sq_card_eq_div {q a x d z : ℝ} (hq : 0 < q) (hxd : x + -(2 * d) = -z) :
    q ^ x * (q ^ (-(2 * d)) * a ^ 2) = a ^ 2 / q ^ z := by
  have hp : q ^ x * q ^ (-(2 * d)) = (q ^ z)⁻¹ := by
    rw [← Real.rpow_add hq, hxd, Real.rpow_neg hq.le]
  calc q ^ x * (q ^ (-(2 * d)) * a ^ 2) = (q ^ x * q ^ (-(2 * d))) * a ^ 2 := by ring
    _ = (q ^ z)⁻¹ * a ^ 2 := by rw [hp]
    _ = a ^ 2 / q ^ z := by ring

private lemma mul_rpow_eq_of_pos {q : ℝ} (hq : 0 < q) (x z : ℝ) (hxz : 1 + x = z) :
    q * q ^ x = q ^ z := by
  nth_rw 1 [← Real.rpow_one q]
  exact rpow_mul_rpow_of_pos hq 1 x z hxz

private lemma div_rpow_eq_of_pos {q : ℝ} (hq : 0 < q) (x z : ℝ) (hxz : 1 - x = z) :
    q / q ^ x = q ^ z := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hq.le]
  exact mul_rpow_eq_of_pos hq (-x) z (by linarith)

private lemma half_rpow_mul_plancherel_sub {q a w u x d z : ℝ} (hq : 0 < q) (hxd : x + -d = z)
    (hw : w ≤ q ^ (-d) * a - u) :
    q ^ x / 2 * w ≤ q ^ z * a / 2 - q ^ x / 2 * u := by
  have hc : 0 ≤ q ^ x / 2 := div_nonneg (Real.rpow_nonneg hq.le x) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hw hc
  have hp := rpow_mul_rpow_of_pos hq x (-d) z hxd
  have heq : q ^ x / 2 * (q ^ (-d) * a) = q ^ z * a / 2 := by
    calc q ^ x / 2 * (q ^ (-d) * a) = (q ^ x * q ^ (-d)) * a / 2 := by ring
      _ = q ^ z * a / 2 := by rw [hp]
  linarith

private lemma le_of_sq_mul_le_mul {a B C : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (hC : 0 ≤ C)
    (h : a ^ 2 * B ≤ C * a) : a ≤ C / B := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact div_nonneg hC hB.le
  · have hlin : a * B ≤ C := le_of_mul_le_mul_left (by linarith : a * (a * B) ≤ a * C) ha_pos
    exact (le_div_iff₀ hB).mpr hlin

private lemma card_le_of_sq_le_sharp_rhs {q a u v : ℝ} (hq : 2 < q) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (huv : q * v = u) (h : a ^ 2 ≤ a ^ 2 / 2 + a ^ 2 / (2 * q) + u * a / 2 - v * a / 2) :
    a ≤ u := by
  have hq_pos : 0 < q := by linarith
  have hm := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * q)
  have ht1 : 2 * q * (a ^ 2 / 2 + a ^ 2 / (2 * q)) = a ^ 2 * (q + 1) := by field_simp [hq_pos.ne']
  have ht2 : 2 * q * (u * a / 2 - v * a / 2) = (q - 1) * u * a := by
    linear_combination -a * huv
  have hB : 0 < q - 1 := by linarith
  have hdiv := le_of_sq_mul_le_mul ha hB (mul_nonneg hB.le hu) (by linarith)
  rwa [mul_div_cancel_left₀ u hB.ne'] at hdiv

/-! ### 1. Upper Bounds on `SQ(A) + ZR(A)` -/

section SquarePlusZeroBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Upper bound on $\mathcal{SQ}(A) + \mathcal{ZR}(A)$ when $d \equiv 3 \pmod 4$ and
$|F| \equiv 3 \pmod 4$. -/
theorem sqDistCount_add_zeroDistCount_le_of_three_three {d : ℕ} (hd : d % 4 = 3)
    (hq : Fintype.card F % 4 = 3) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2)) +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) := by
  obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
  let q : ℝ := (Fintype.card F : ℝ)
  let a : ℝ := (A.card : ℝ)
  have hq_pos : 0 < q := card_pos_real F
  have h1 := sqDistCount_add_half_zeroDistCount_of_three_three hd hq he A
  have h2 := half_zeroDistCount_of_three_three hd hq he A
  have hω0 : q ^ (-(2 * (d : ℝ))) * a ^ 2 ≤ omegaZero e A := sq_card_mul_le_omegaZero e A
  have hωneg : omegaNeg e A ≤ q ^ (-(d : ℝ)) * a - q ^ (-(2 * (d : ℝ))) * a ^ 2 :=
    (omegaNeg_le_plancherel_sub_omegaZero he A).trans (by linarith)
  have hc1 : 0 ≤ q ^ ((3 * (d : ℝ) + 1) / 2) / 2 :=
    div_nonneg (Real.rpow_nonneg hq_pos.le _) (by norm_num)
  have hc2 : 0 ≤ q ^ ((3 * (d : ℝ) - 1) / 2) / 2 :=
    div_nonneg (Real.rpow_nonneg hq_pos.le _) (by norm_num)
  have hb1 : a ^ 2 / (2 * q ^ (((d : ℝ) - 1) / 2)) ≤
      q ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaZero e A := by
    have hp := rpow_mul_sq_card_eq_div (a := a) hq_pos
      (show (3 * (d : ℝ) + 1) / 2 + -(2 * (d : ℝ)) = -(((d : ℝ) - 1) / 2) by ring)
    have hm := mul_le_mul_of_nonneg_left hω0 hc1
    have heq : q ^ ((3 * (d : ℝ) + 1) / 2) / 2 * (q ^ (-(2 * (d : ℝ))) * a ^ 2) =
        a ^ 2 / (2 * q ^ (((d : ℝ) - 1) / 2)) := by linear_combination hp / 2
    linarith
  have hb2 : q ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A ≤
      q ^ (((d : ℝ) - 1) / 2) * a / 2 - a ^ 2 / (2 * q ^ (((d : ℝ) + 1) / 2)) := by
    have hb2' := half_rpow_mul_plancherel_sub hq_pos
      (show (3 * (d : ℝ) - 1) / 2 + -(d : ℝ) = ((d : ℝ) - 1) / 2 by ring) hωneg
    have hp := rpow_mul_sq_card_eq_div (a := a) hq_pos
      (show (3 * (d : ℝ) - 1) / 2 + -(2 * (d : ℝ)) = -(((d : ℝ) + 1) / 2) by ring)
    have heq : q ^ ((3 * (d : ℝ) - 1) / 2) / 2 * (q ^ (-(2 * (d : ℝ))) * a ^ 2) =
        a ^ 2 / (2 * q ^ (((d : ℝ) + 1) / 2)) := by linear_combination hp / 2
    linarith
  have hpos_nonneg : 0 ≤ q ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaPos e A :=
    mul_nonneg hc2 (omegaPos_nonneg e A)
  dsimp only [q, a] at hb1 hb2 hpos_nonneg
  linarith

/-- Upper bound on $\mathcal{SQ}(A) + \mathcal{ZR}(A)$ over a finite field of odd characteristic
when $d \equiv 1 \pmod 4$, or $d \equiv 3 \pmod 4$ and $|F| \equiv 1 \pmod 4$. -/
theorem sqDistCount_add_zeroDistCount_le_of_odd_one_or_one (hF : ringChar F ≠ 2) {d : ℕ}
    (hcase : d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
        (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2 -
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 := by
  obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
  let q : ℝ := (Fintype.card F : ℝ)
  let a : ℝ := (A.card : ℝ)
  have hq2 : 2 < q := two_lt_card_real hF
  have hq_pos : 0 < q := by linarith
  have h1 := sqDistCount_add_half_zeroDistCount_of_odd_one_or_one hF hcase he A
  have h2 := half_zeroDistCount_of_odd_one_or_one hF hcase he A
  have hc1 : 0 ≤ q ^ ((3 * (d : ℝ) + 1) / 2) / 2 :=
    div_nonneg (Real.rpow_nonneg hq_pos.le _) (by norm_num)
  have hc2 : 0 ≤ q ^ ((3 * (d : ℝ) - 1) / 2) / 2 :=
    div_nonneg (Real.rpow_nonneg hq_pos.le _) (by norm_num)
  have hb1 := half_rpow_mul_plancherel_sub hq_pos
    (show (3 * (d : ℝ) + 1) / 2 + -(d : ℝ) = ((d : ℝ) + 1) / 2 by ring)
    (omegaZero_le_plancherel_sub_omegaPos he A)
  have hmon : q ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaPos e A ≤
      q ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaPos e A := by
    refine mul_le_mul_of_nonneg_right ?_ (omegaPos_nonneg e A)
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ q) (by linarith)) (by norm_num)
  have hneg_nonneg : 0 ≤ q ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A :=
    mul_nonneg hc2 (omegaNeg_nonneg e A)
  dsimp only [q] at hb1 hmon hneg_nonneg
  linarith

/-- Upper bound on $\mathcal{SQ}(A) + \mathcal{ZR}(A)$ when $d \equiv 2 \pmod 4$ and
$|F| \equiv 3 \pmod 4$. -/
theorem sqDistCount_add_zeroDistCount_le_of_two_three {d : ℕ} (hd : d % 4 = 2)
    (hq : Fintype.card F % 4 = 3) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
        (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) +
        (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
  let q : ℝ := (Fintype.card F : ℝ)
  let a : ℝ := (A.card : ℝ)
  have hq_pos : 0 < q := card_pos_real F
  have h1 := sqDistCount_add_half_zeroDistCount_even_two_mod_four hF hd he A
  have h2 := half_zeroDistCount_of_two_three hd hq he A
  have hc : 0 ≤ q ^ (3 * (d : ℝ) / 2) / 2 :=
    div_nonneg (Real.rpow_nonneg hq_pos.le _) (by norm_num)
  have hb1 := half_rpow_mul_plancherel_sub hq_pos
    (show 3 * (d : ℝ) / 2 + -(d : ℝ) = (d : ℝ) / 2 by ring)
    (omegaPos_le_plancherel_sub_omegaZero he A)
  have hb0 : a ^ 2 / q ^ ((d : ℝ) / 2) ≤ q ^ (3 * (d : ℝ) / 2) * omegaZero e A := by
    have hω0 := mul_le_mul_of_nonneg_left (sq_card_mul_le_omegaZero e A)
      (Real.rpow_nonneg hq_pos.le (3 * (d : ℝ) / 2))
    have hp := rpow_mul_sq_card_eq_div (a := a) hq_pos
      (show 3 * (d : ℝ) / 2 + -(2 * (d : ℝ)) = -((d : ℝ) / 2) by ring)
    linarith
  have hneg_nonneg : 0 ≤ q ^ (3 * (d : ℝ) / 2) / 2 * omegaNeg e A :=
    mul_nonneg hc (omegaNeg_nonneg e A)
  dsimp only [q, a] at hb1 hb0 hneg_nonneg
  linarith

/-- Upper bound on $\mathcal{SQ}(A) + \mathcal{ZR}(A)$ over a finite field of odd characteristic
when $d \equiv 0 \pmod 4$, or $d \equiv 2 \pmod 4$ and $|F| \equiv 1 \pmod 4$. -/
theorem sqDistCount_add_zeroDistCount_le_of_even_zero_or_one (hF : ringChar F ≠ 2) {d : ℕ}
    (hcase : d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
        (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := card_pos_real F
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [sqDistCount_fin_zero, zeroDistCount_fin_zero, Nat.cast_zero, zero_add, Nat.cast_pow,
      show (0 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero, one_mul,
      show ((0 : ℝ) - 2) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hcard : A.card ≤ 1 := card_le_one_of_fin_zero A
    interval_cases hA : A.card
    · simp
    · simp only [Nat.cast_one]
      have hcancel : (1 : ℝ) ^ 2 / (2 * q) - q⁻¹ * 1 / 2 = 0 := by field_simp [hq_pos.ne']; ring
      linarith
  · have hev : Even d := Nat.even_iff.mpr (by rcases hcase with h0 | ⟨h2, _⟩ <;> omega)
    have hd2 : 2 ≤ d := by obtain ⟨k, rfl⟩ := hev; omega
    obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
    have h1 := sqDistCount_add_half_zeroDistCount_even_le_max hF hd2 hev he A
    have h2 := half_zeroDistCount_of_even_zero_or_one hF hcase he A
    have hmax := max_le (omegaPos_le_plancherel_sub_omegaZero he A)
      (omegaNeg_le_plancherel_sub_omegaZero he A)
    have hb1 := half_rpow_mul_plancherel_sub hq_pos
      (show 3 * (d : ℝ) / 2 + -(d : ℝ) = (d : ℝ) / 2 by ring) hmax
    dsimp only [q] at hb1
    linarith

/-- Combined four-case upper bound on $\mathcal{SQ}(A) + \mathcal{ZR}(A)$ across all residue
classes of $d$ and $|F|$ modulo $4$ over a finite field of odd characteristic. -/
theorem sqDistCount_add_zeroDistCount_le (hF : ringChar F ≠ 2) {d : ℕ}
    (A : Finset (Fin d → F)) :
    (d % 4 = 3 → Fintype.card F % 4 = 3 →
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2)) +
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ)) ∧
    ((d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) →
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
          (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2 -
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2) ∧
    (d % 4 = 2 → Fintype.card F % 4 = 3 →
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
          (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) +
          (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 +
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2) ∧
    ((d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) →
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
          (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2) :=
  ⟨fun hd hq ↦ sqDistCount_add_zeroDistCount_le_of_three_three hd hq A,
   fun hcase ↦ sqDistCount_add_zeroDistCount_le_of_odd_one_or_one hF hcase A,
   fun hd hq ↦ sqDistCount_add_zeroDistCount_le_of_two_three hd hq A,
   fun hcase ↦ sqDistCount_add_zeroDistCount_le_of_even_zero_or_one hF hcase A⟩

end SquarePlusZeroBounds

/-! ### 2. Cardinality Bounds for Square Distance Sets -/

section SquareDistSetBounds

variable {F : Type*} [Field F] [Fintype F]

/-- Cardinality upper bound for a square distance set $A \subseteq F^d$ when $d \equiv 3 \pmod 4$
and $|F| \equiv 3 \pmod 4$. -/
theorem card_le_of_isSquareDistSet_three_three {d : ℕ} {A : Finset (Fin d → F)}
    (hA : IsSquareDistSet A) (hd : d % 4 = 3) (hq : Fintype.card F % 4 = 3) :
    (A.card : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) /
        ((Fintype.card F : ℝ) - 1 +
          ((Fintype.card F : ℝ) + 1) * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2))) := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  have hsum : (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet hA
  have hmain := sqDistCount_add_zeroDistCount_le_of_three_three hd hq A
  rw [hsum] at hmain
  have hq2 : 2 < (Fintype.card F : ℝ) := two_lt_card_real hF
  set q : ℝ := (Fintype.card F : ℝ)
  set a : ℝ := (A.card : ℝ)
  have hq_pos : 0 < q := by linarith
  have hm := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 * q)
  have ht1 : 2 * q * (a ^ 2 / 2 + a ^ 2 / (2 * q)) = a ^ 2 * (q + 1) := by field_simp [hq_pos.ne']
  have ht2 : 2 * q * (a ^ 2 / (2 * q ^ (((d : ℝ) - 1) / 2))) =
      a ^ 2 * (q * q ^ (-(((d : ℝ) - 1) / 2))) := by
    rw [Real.rpow_neg hq_pos.le]; field_simp [(Real.rpow_pos_of_pos hq_pos _).ne']
  have ht3 : 2 * q * (a ^ 2 / (2 * q ^ (((d : ℝ) + 1) / 2))) =
      a ^ 2 * q ^ (-(((d : ℝ) - 1) / 2)) := by
    have hp := div_rpow_eq_of_pos hq_pos (((d : ℝ) + 1) / 2) (-(((d : ℝ) - 1) / 2)) (by ring)
    linear_combination a ^ 2 * hp
  have ht4 : 2 * q * (q ^ (((d : ℝ) - 1) / 2) * a) = 2 * q ^ (((d : ℝ) + 1) / 2) * a := by
    have hp := mul_rpow_eq_of_pos hq_pos (((d : ℝ) - 1) / 2) (((d : ℝ) + 1) / 2) (by ring)
    linear_combination 2 * a * hp
  have hB : 0 < q - 1 + (q + 1) * q ^ (-(((d : ℝ) - 1) / 2)) :=
    add_pos (by linarith) (mul_pos (by linarith) (Real.rpow_pos_of_pos hq_pos _))
  exact le_of_sq_mul_le_mul (Nat.cast_nonneg _) hB
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) (by linarith)

/-- Sharp cardinality upper bound $|A| \le |F|^{(d+1)/2}$ for a square distance set
$A \subseteq F^d$ over a finite field of odd characteristic when $d \equiv 1 \pmod 4$, or
$d \equiv 3 \pmod 4$ and $|F| \equiv 1 \pmod 4$. -/
theorem card_le_of_isSquareDistSet_odd_one_or_one (hF : ringChar F ≠ 2) {d : ℕ}
    {A : Finset (Fin d → F)} (hA : IsSquareDistSet A)
    (hcase : d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) :
    (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) := by
  classical
  have hsum : (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet hA
  have hmain := sqDistCount_add_zeroDistCount_le_of_odd_one_or_one hF hcase A
  rw [hsum] at hmain
  exact card_le_of_sq_le_sharp_rhs (two_lt_card_real hF) (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_rpow_eq_of_pos (card_pos_real F) (((d : ℝ) - 1) / 2) (((d : ℝ) + 1) / 2) (by ring)) hmain

/-- Cardinality upper bound for a square distance set $A \subseteq F^d$ when $d \equiv 2 \pmod 4$
and $|F| \equiv 3 \pmod 4$. -/
theorem card_le_of_isSquareDistSet_two_three {d : ℕ} {A : Finset (Fin d → F)}
    (hA : IsSquareDistSet A) (hd : d % 4 = 2) (hq : Fintype.card F % 4 = 3) :
    (A.card : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) +
        2 * ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2) - (Fintype.card F : ℝ)) /
          ((Fintype.card F : ℝ) - 1 +
            2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))) := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  have hsum : (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet hA
  have hmain := sqDistCount_add_zeroDistCount_le_of_two_three hd hq A
  rw [hsum] at hmain
  have hq2 : 2 < (Fintype.card F : ℝ) := two_lt_card_real hF
  set q : ℝ := (Fintype.card F : ℝ); set a : ℝ := (A.card : ℝ)
  have hq_pos : 0 < q := by linarith
  have hm := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 * q)
  have ht1 : 2 * q * (a ^ 2 / 2 + a ^ 2 / (2 * q)) = a ^ 2 * (q + 1) := by field_simp [hq_pos.ne']
  have ht2 : 2 * q * (a ^ 2 / q ^ ((d : ℝ) / 2)) =
      a ^ 2 * (2 * q ^ (-(((d : ℝ) - 2) / 2))) := by
    have hp := div_rpow_eq_of_pos hq_pos ((d : ℝ) / 2) (-(((d : ℝ) - 2) / 2)) (by ring)
    linear_combination 2 * a ^ 2 * hp
  have ht3 : 2 * q * (q ^ ((d : ℝ) / 2) * a / 2 + q ^ (((d : ℝ) - 2) / 2) * a / 2) =
      (q + 1) * q ^ ((d : ℝ) / 2) * a := by
    have hp := mul_rpow_eq_of_pos hq_pos (((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (by ring)
    linear_combination a * hp
  let B : ℝ := q - 1 + 2 * q ^ (-(((d : ℝ) - 2) / 2))
  have hB : 0 < B := add_pos (by linarith) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hq_pos _))
  have hdiv : a ≤ (q + 1) * q ^ ((d : ℝ) / 2) / B :=
    le_of_sq_mul_le_mul (Nat.cast_nonneg _) hB
      (mul_nonneg (by linarith) (Real.rpow_nonneg hq_pos.le _)) (by linarith)
  have hp : q ^ ((d : ℝ) / 2) * q ^ (-(((d : ℝ) - 2) / 2)) = q := by
    simpa using rpow_mul_rpow_of_pos hq_pos ((d : ℝ) / 2) (-(((d : ℝ) - 2) / 2)) 1 (by ring)
  have hnum : (q + 1) * q ^ ((d : ℝ) / 2) =
      q ^ ((d : ℝ) / 2) * B + 2 * (q ^ ((d : ℝ) / 2) - q) := by
    dsimp only [B]; linear_combination -2 * hp
  rw [hnum, add_div, mul_div_cancel_right₀ _ hB.ne'] at hdiv
  exact hdiv

/-- Sharp cardinality upper bound $|A| \le |F|^{d/2}$ for a square distance set $A \subseteq F^d$
over a finite field of odd characteristic when $d \equiv 0 \pmod 4$, or $d \equiv 2 \pmod 4$ and
$|F| \equiv 1 \pmod 4$. -/
theorem card_le_of_isSquareDistSet_even_zero_or_one (hF : ringChar F ≠ 2) {d : ℕ}
    {A : Finset (Fin d → F)} (hA : IsSquareDistSet A)
    (hcase : d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) :
    (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
  classical
  have hsum : (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet hA
  have hmain := sqDistCount_add_zeroDistCount_le_of_even_zero_or_one hF hcase A
  rw [hsum] at hmain
  exact card_le_of_sq_le_sharp_rhs (two_lt_card_real hF) (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_rpow_eq_of_pos (card_pos_real F) (((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (by ring)) hmain

/-- Combined four-case cardinality bound on square distance sets $A \subseteq F^d$ across all
residue classes of $d$ and $|F|$ modulo $4$ over a finite field of odd characteristic. -/
theorem card_le_of_isSquareDistSet (hF : ringChar F ≠ 2) {d : ℕ} {A : Finset (Fin d → F)}
    (hA : IsSquareDistSet A) :
    (d % 4 = 3 → Fintype.card F % 4 = 3 →
      (A.card : ℝ) ≤
        2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) /
          ((Fintype.card F : ℝ) - 1 +
            ((Fintype.card F : ℝ) + 1) * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)))) ∧
    ((d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) →
      (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2)) ∧
    (d % 4 = 2 → Fintype.card F % 4 = 3 →
      (A.card : ℝ) ≤
        (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) +
          2 * ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2) - (Fintype.card F : ℝ)) /
            ((Fintype.card F : ℝ) - 1 +
              2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2)))) ∧
    ((d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) →
      (A.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) :=
  ⟨fun hd hq ↦ card_le_of_isSquareDistSet_three_three hA hd hq,
   fun hcase ↦ card_le_of_isSquareDistSet_odd_one_or_one hF hA hcase,
   fun hd hq ↦ card_le_of_isSquareDistSet_two_three hA hd hq,
   fun hcase ↦ card_le_of_isSquareDistSet_even_zero_or_one hF hA hcase⟩

end SquareDistSetBounds

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

local instance instFactPrimeThreeSqZeroWitness : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFiveSqZeroWitness : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma zmod3_ringChar_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

private lemma zmod5_ringChar_ne_two : ringChar (ZMod 5) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

/-- Non-trivial four-element square distance set
`A = {![1, 0, 0], ![2, 0, 0], ![0, 1, 1], ![0, 2, 1]}` in `Fin 3 → ZMod 3` (`d = 3`, `q = 3`)
witnessing `sqDistCount_add_zeroDistCount_le_of_three_three` and
`card_le_of_isSquareDistSet_three_three` (`sqDistCount A = 4`, `zeroDistCount A = 12`,
`A.card = 4 ≤ 27 / 5`). -/
theorem sqDistCount_add_zeroDistCount_three_three_witness_zmod3 :
    let A : Finset (Fin 3 → ZMod 3) := {![1, 0, 0], ![2, 0, 0], ![0, 1, 1], ![0, 2, 1]}
    A.card = 4 ∧ IsSquareDistSet A ∧ sqDistCount A = 4 ∧ zeroDistCount A = 12 ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * 3) -
          (A.card : ℝ) ^ 2 / (2 * (3 : ℝ) ^ (((3 : ℝ) - 1) / 2)) -
          (A.card : ℝ) ^ 2 / (2 * (3 : ℝ) ^ (((3 : ℝ) + 1) / 2)) +
          (3 : ℝ) ^ (((3 : ℝ) - 1) / 2) * (A.card : ℝ) ∧
      (A.card : ℝ) ≤
        2 * (3 : ℝ) ^ (((3 : ℝ) + 1) / 2) /
          ((3 : ℝ) - 1 + ((3 : ℝ) + 1) * (3 : ℝ) ^ (-(((3 : ℝ) - 1) / 2))) := by
  intro A; have hcard : A.card = 4 := by decide
  let d3 (p : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3)) : ZMod 3 :=
    (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 + (p.1 2 - p.2 2) ^ 2
  have hd3 : ∀ p, sqDist p.1 p.2 = d3 p := fun p ↦ by
    simp [d3, sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_three, add_assoc]
  have hzr : zeroDistCount A = 12 := by
    rw [zeroDistCount_eq_card_filter_sqDist_eq_zero]; simp_rw [hd3]; decide
  have hsq : sqDistCount A = 4 := by
    rw [sqDistCount_eq_card_filter_isSquare_ne_zero,
      show ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 ≠ 0 ∧ IsSquare (sqDist p.1 p.2)) =
        ((A ×ˢ A).filter fun p ↦ d3 p ≠ 0 ∧ ∃ r : ZMod 3, d3 p = r * r) by
        congr 1; ext p; simp [hd3, IsSquare]]; decide
  have his : IsSquareDistSet A := by
    have hdisj : Disjoint
        ((A ×ˢ A).filter fun p ↦ quadraticChar (ZMod 3) (sqDist p.1 p.2) = 1)
        ((A ×ˢ A).filter fun p ↦ quadraticChar (ZMod 3) (sqDist p.1 p.2) = 0) :=
      Finset.disjoint_left.mpr fun _ hp1 hp0 ↦ by
        simp only [Finset.mem_filter] at hp1 hp0; linarith [hp1.2, hp0.2]
    have hunion : ((A ×ˢ A).filter fun p ↦ quadraticChar (ZMod 3) (sqDist p.1 p.2) = 1) ∪
        ((A ×ˢ A).filter fun p ↦ quadraticChar (ZMod 3) (sqDist p.1 p.2) = 0) = A ×ˢ A := by
      refine Finset.eq_of_subset_of_card_le
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      rw [Finset.card_union_of_disjoint hdisj, ← sqDistCount_def, ← zeroDistCount_def,
        Finset.card_product, hsq, hzr, hcard]
    rw [isSquareDistSet_iff_quadraticChar]; intro x hx y hy
    have hmem : (x, y) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨hx, hy⟩
    rw [← hunion, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hmem
    exact hmem.imp And.right And.right
  have hb1 := sqDistCount_add_zeroDistCount_le_of_three_three (F := ZMod 3) (d := 3) rfl
    (by simp [ZMod.card]) A
  have hb2 := card_le_of_isSquareDistSet_three_three his rfl (by simp [ZMod.card])
  rw [ZMod.card, Nat.cast_ofNat] at hb1 hb2; exact ⟨hcard, his, hsq, hzr, hb1, hb2⟩

/-- Sharp equality witness for `sqDistCount_add_zeroDistCount_le_of_odd_one_or_one` and
`card_le_of_isSquareDistSet_odd_one_or_one`: the plane `{(t, 2t, s) | t, s ∈ ZMod 5}` in
`Fin 3 → ZMod 5` (`d = 3`, `q = 5`) is a square distance set of maximum cardinality
`25 = 5 ^ ((3 + 1) / 2)` attaining equality `625 = 625` in the square-plus-zero upper bound. -/
theorem sqDistCount_add_zeroDistCount_odd_sharp_witness_zmod5 :
    let A : Finset (Fin 3 → ZMod 5) :=
      ((Finset.univ : Finset (ZMod 5)) ×ˢ (Finset.univ : Finset (ZMod 5))).image
        fun p ↦ ![p.1, 2 * p.1, p.2]
    IsSquareDistSet A ∧ A.card = 25 ∧
      (A.card : ℝ) = (5 : ℝ) ^ (((3 : ℝ) + 1) / 2) ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) =
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * 5) +
          (5 : ℝ) ^ (((3 : ℝ) + 1) / 2) * (A.card : ℝ) / 2 -
          (5 : ℝ) ^ (((3 : ℝ) - 1) / 2) * (A.card : ℝ) / 2 := by
  intro A; have hcard : A.card = 25 := by
    rw [Finset.card_image_of_injective _ fun p q hpq ↦ Prod.ext (by simpa using congrFun hpq 0)
      (by simpa using congrFun hpq 2), Finset.card_product, Finset.card_univ, ZMod.card]
  have his : IsSquareDistSet A := by
    rw [isSquareDistSet_iff_isSquare]; intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨⟨t₁, s₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨t₂, s₂⟩, _, rfl⟩
    refine ⟨s₁ - s₂, ?_⟩; rw [sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_three]
    change (t₁ - t₂) ^ 2 + (2 * t₁ - 2 * t₂) ^ 2 + (s₁ - s₂) ^ 2 = (s₁ - s₂) * (s₁ - s₂)
    have h5 : ((t₁ - t₂) ^ 2 + (2 * t₁ - 2 * t₂) ^ 2 : ZMod 5) = 0 := by
      rw [show ((t₁ - t₂) ^ 2 + (2 * t₁ - 2 * t₂) ^ 2 : ZMod 5) = (5 : ZMod 5) * (t₁ - t₂) ^ 2
        by ring, show (5 : ZMod 5) = 0 by decide, zero_mul]
    linear_combination h5 + sq (s₁ - s₂)
  have hle := sqDistCount_add_zeroDistCount_le_of_odd_one_or_one zmod5_ringChar_ne_two (d := 3)
    (Or.inr ⟨rfl, by simp [ZMod.card]⟩) A
  have hcle := card_le_of_isSquareDistSet_odd_one_or_one zmod5_ringChar_ne_two his
    (Or.inr ⟨rfl, by simp [ZMod.card]⟩)
  have hsum : (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet his
  rw [ZMod.card, Nat.cast_ofNat] at hle hcle
  exact ⟨his, hcard, le_antisymm hcle (by rw [hcard]; norm_num),
    le_antisymm hle (by rw [hsum, hcard]; norm_num)⟩

/-- Sharp equality witness for `sqDistCount_add_zeroDistCount_le_of_two_three` and
`card_le_of_isSquareDistSet_two_three`: the coordinate line `A = {![0, 0], ![1, 0], ![2, 0]}` in
`Fin 2 → ZMod 3` (`d = 2`, `q = 3`) is a square distance set of size `3` attaining exact equality
in both bounds (`sqDistCount A + zeroDistCount A = 9`). -/
theorem sqDistCount_add_zeroDistCount_two_three_sharp_witness_zmod3 :
    let A : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0]}
    IsSquareDistSet A ∧ A.card = 3 ∧ sqDistCount A = 6 ∧ zeroDistCount A = 3 ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) =
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * 3) -
          (A.card : ℝ) ^ 2 / (3 : ℝ) ^ ((2 : ℝ) / 2) +
          (3 : ℝ) ^ ((2 : ℝ) / 2) * (A.card : ℝ) / 2 +
          (3 : ℝ) ^ (((2 : ℝ) - 2) / 2) * (A.card : ℝ) / 2 ∧
      (A.card : ℝ) =
        (3 : ℝ) ^ ((2 : ℝ) / 2) +
          2 * ((3 : ℝ) ^ ((2 : ℝ) / 2) - 3) /
            ((3 : ℝ) - 1 + 2 * (3 : ℝ) ^ (-(((2 : ℝ) - 2) / 2))) := by
  intro A
  have hcard : A.card = 3 := by decide
  have his : IsSquareDistSet A := by
    rw [isSquareDistSet_iff_isSquare]
    intro x hx y hy; refine ⟨x 0 - y 0, ?_⟩
    have hx1 : x 1 = 0 := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
    have hy1 : y 1 = 0 := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> rfl
    rw [sqDist_def, sqNorm_eq_sum_sq, Fin.sum_univ_two]; simp [hx1, hy1, sq]
  have hsq : sqDistCount A = 6 := exactFormulas_even_two_three_witness_zmod3.1
  have hzr : zeroDistCount A = 3 := exactFormulas_even_two_three_witness_zmod3.2.1
  have hle := sqDistCount_add_zeroDistCount_le_of_two_three (F := ZMod 3) (d := 2) rfl
    (by simp [ZMod.card]) A
  have hcle := card_le_of_isSquareDistSet_two_three his rfl (by simp [ZMod.card])
  rw [ZMod.card, Nat.cast_ofNat] at hle hcle
  exact ⟨his, hcard, hsq, hzr, le_antisymm hle (by rw [hsq, hzr, hcard]; norm_num),
    le_antisymm hcle (by rw [hcard]; norm_num)⟩

/-- Sharp equality witness for `sqDistCount_add_zeroDistCount_le_of_even_zero_or_one` and
`card_le_of_isSquareDistSet_even_zero_or_one`: the isotropic line `{t • ![1, 2] | t ∈ ZMod 5}` in
`Fin 2 → ZMod 5` (`d = 2`, `q = 5`) has maximum cardinality `5 = 5 ^ (2 / 2)` and attains exact
equality `25 = 25` in the square-plus-zero upper bound. -/
theorem sqDistCount_add_zeroDistCount_even_sharp_witness_zmod5 :
    let A : Finset (Fin 2 → ZMod 5) :=
      (Finset.univ : Finset (ZMod 5)).image fun t ↦ t • ![(1 : ZMod 5), 2]
    IsSquareDistSet A ∧ A.card = 5 ∧ sqDistCount A = 0 ∧ zeroDistCount A = 25 ∧
      (A.card : ℝ) = (5 : ℝ) ^ ((2 : ℝ) / 2) ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) =
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * 5) +
          (5 : ℝ) ^ ((2 : ℝ) / 2) * (A.card : ℝ) / 2 -
          (5 : ℝ) ^ (((2 : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  intro A
  have hcard : A.card = 5 := by
    rw [Finset.card_image_of_injective _ fun s t hst ↦ by simpa using congrFun hst 0,
      Finset.card_univ, ZMod.card]
  have hiso : ∀ x ∈ A, ∀ y ∈ A, sqDist x y = 0 := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    rw [sqDist_def, ← sub_smul, sqNorm_smul, sqNorm_eq_sum_sq, Fin.sum_univ_two,
      show (![(1 : ZMod 5), 2] 0 ^ 2 + ![(1 : ZMod 5), 2] 1 ^ 2 : ZMod 5) = 0 by decide, mul_zero]
  have his : IsSquareDistSet A := fun x hx y hy ↦ Or.inl (hiso x hx y hy)
  have hsq : sqDistCount A = 0 := by
    rw [sqDistCount_eq_card_filter_isSquare_ne_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp; rw [Finset.mem_product] at hp; simp [hiso x hp.1 y hp.2]
  have hzr : zeroDistCount A = 25 := by
    have hsum := sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet his
    rw [hsq, zero_add, hcard] at hsum; exact hsum
  have hle := sqDistCount_add_zeroDistCount_le_of_even_zero_or_one zmod5_ringChar_ne_two (d := 2)
    (Or.inr ⟨rfl, by simp [ZMod.card]⟩) A
  have hcle := card_le_of_isSquareDistSet_even_zero_or_one zmod5_ringChar_ne_two his
    (Or.inr ⟨rfl, by simp [ZMod.card]⟩)
  rw [ZMod.card, Nat.cast_ofNat] at hle hcle
  exact ⟨his, hcard, hsq, hzr, le_antisymm hcle (by rw [hcard]; norm_num),
    le_antisymm hle (by rw [hsq, hzr, hcard]; norm_num)⟩

/-- Sharp equality witness for the `d % 4 = 0` branch of `sqDistCount_add_zeroDistCount_le` and
`card_le_of_isSquareDistSet`: the totally isotropic plane spanned by `![1, 1, 1, 0]` and
`![0, 1, 2, 1]` in `Fin 4 → ZMod 3` (`d = 4`, `q = 3`) has maximum cardinality
`9 = 3 ^ (4 / 2)` and attains exact equality `81 = 81`. -/
theorem sqDistCount_add_zeroDistCount_four_zero_sharp_witness_zmod3 :
    let u : Fin 4 → ZMod 3 := ![1, 1, 1, 0]
    let v : Fin 4 → ZMod 3 := ![0, 1, 2, 1]
    let A : Finset (Fin 4 → ZMod 3) :=
      ((Finset.univ : Finset (ZMod 3)) ×ˢ (Finset.univ : Finset (ZMod 3))).image
        fun p ↦ p.1 • u + p.2 • v
    IsSquareDistSet A ∧ A.card = 9 ∧
      (A.card : ℝ) = (3 : ℝ) ^ ((4 : ℝ) / 2) ∧
      (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) =
        (A.card : ℝ) ^ 2 / 2 + (A.card : ℝ) ^ 2 / (2 * 3) +
          (3 : ℝ) ^ ((4 : ℝ) / 2) * (A.card : ℝ) / 2 -
          (3 : ℝ) ^ (((4 : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  intro u v A
  have hcard : A.card = 9 := by
    rw [Finset.card_image_of_injective _ fun p q hpq ↦
      Prod.ext (by simpa [u, v] using congrFun hpq 0) (by simpa [u, v] using congrFun hpq 3),
      Finset.card_product, Finset.card_univ, ZMod.card]
  have hu : sqNorm u = 0 := by rw [sqNorm_eq_sum_sq, Fin.sum_univ_four]; decide
  have hv : sqNorm v = 0 := by rw [sqNorm_eq_sum_sq, Fin.sum_univ_four]; decide
  have huv : FiniteFieldRestriction.dotProd u v = 0 := by
    rw [FiniteFieldRestriction.dotProd_def, Fin.sum_univ_four]; decide
  have his : IsSquareDistSet A := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨⟨s₁, t₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨s₂, t₂⟩, _, rfl⟩
    left; rw [sqDist_def, show (s₁ • u + t₁ • v) - (s₂ • u + t₂ • v) =
      (s₁ - s₂) • u + (t₁ - t₂) • v by module, sqNorm_add, sqNorm_smul, sqNorm_smul,
      FiniteFieldRestriction.dotProd_smul_left, FiniteFieldRestriction.dotProd_smul_right,
      hu, hv, huv]; simp
  have hle := (sqDistCount_add_zeroDistCount_le zmod3_ringChar_ne_two A).2.2.2 (Or.inl rfl)
  have hcle := (card_le_of_isSquareDistSet zmod3_ringChar_ne_two his).2.2.2 (Or.inl rfl)
  have hsum : (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sqDistCount_add_zeroDistCount_eq_sq_of_isSquareDistSet his
  rw [ZMod.card, Nat.cast_ofNat] at hle hcle
  exact ⟨his, hcard, le_antisymm hcle (by rw [hcard]; norm_num),
    le_antisymm hle (by rw [hsum, hcard]; norm_num)⟩

end Witnesses

end Papers.arxiv_2111_14076.FiniteFieldDistance
