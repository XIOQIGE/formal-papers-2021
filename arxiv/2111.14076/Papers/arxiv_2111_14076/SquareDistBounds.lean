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
# Upper Bounds on Nonzero Square Quadratic Distances

Upper bounds on the number $\mathcal{SQ}(A)$ of ordered pairs with nonzero square quadratic
distance in finite subsets $A \subseteq F^d$ over finite fields of odd characteristic, partitioned
by the residue classes of $d$ and $|F|$ modulo $4$ and cardinality thresholds on $|A|$.

## Main declarations

- **Odd-dimensional bounds**:
  `sqDistCount_le_of_three_three_large`, `sqDistCount_le_of_three_three_small`,
  `sqDistCount_le_of_three_three_ge`, `sqDistCount_le_of_three_three_le`,
  `sqDistCount_le_of_odd_one_or_one`, `sqDistCount_odd_bounds`.
- **General even-dimensional bound**: `sqDistCount_le_of_even`.
- **Refined even-dimensional bounds**:
  `sqDistCount_le_of_two_three`, `sqDistCount_le_of_even_zero_or_one_ge`,
  `sqDistCount_le_of_even_zero_or_one_le`, `sqDistCount_even_bounds`.
- **Concrete witnesses**:
  `sqDistCount_three_three_small_witness_zmod3`,
  `sqDistCount_three_three_large_witness_zmod3`,
  `sqDistCount_odd_one_or_one_witnesses`,
  `sqDistCount_even_two_three_witness_zmod3`,
  `sqDistCount_even_zero_or_one_fin_zero_witness_zmod3`,
  `sqDistCount_even_zero_or_one_dim_four_witness_zmod3`,
  `sqDistCount_even_zero_or_one_witness_zmod5`.

## Source correspondence

`main.tex`, Sections 1, 5, and 6 (``,
``, ``).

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

private lemma half_rpow_mul_rpow_mul {q : ℝ} (hq : 0 < q) (u v x : ℝ) :
    q ^ u / 2 * (q ^ v * x) = q ^ (u + v) * x / 2 := by
  rw [div_mul_eq_mul_div, ← mul_assoc, ← Real.rpow_add hq]

private lemma half_rpow_mul_rpow_eq_div {q : ℝ} (hq : 0 < q) (u v w x : ℝ) (hw : u + v = -w) :
    q ^ u / 2 * (q ^ v * x) = x / (2 * q ^ w) := by
  rw [half_rpow_mul_rpow_mul hq, hw, Real.rpow_neg hq.le, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv_rev]
  ring

private lemma half_rpow_mul_plancherel_sub_sq {q : ℝ} (hq : 0 < q) (u d a v w : ℝ)
    (hv : u + -d = v) (hw : u + -(2 * d) = -w) :
    q ^ u / 2 * (q ^ (-d) * a - q ^ (-(2 * d)) * a ^ 2) =
      q ^ v * a / 2 - a ^ 2 / (2 * q ^ w) := by
  rw [mul_sub, half_rpow_mul_rpow_mul hq, hv, half_rpow_mul_rpow_eq_div hq u (-(2 * d)) w _ hw]

private lemma threshold_diff_eq {q : ℝ} (hq : 0 < q) (v a : ℝ) :
    q ^ v * a / 2 + a / 2 - a ^ 2 / (2 * q) - a ^ 2 / (2 * q ^ (v + 1)) =
      a / (2 * q) * ((q ^ (v + 1) + q) - a * (1 + q ^ (-v))) := by
  have hq_ne : q ≠ 0 := hq.ne'
  have hqv_pos : 0 < q ^ v := Real.rpow_pos_of_pos hq v
  rw [show q ^ (v + 1) = q ^ v * q by rw [Real.rpow_add hq, Real.rpow_one], Real.rpow_neg hq.le]
  field_simp [hq_ne, hqv_pos.ne']
  ring

private lemma threshold_diff_nonpos_of_ge {q : ℝ} (hq : 0 < q) {v u a : ℝ} (hu : u = v + 1)
    (ha : 0 ≤ a) (hA : (q ^ u + q) / (1 + q ^ (-v)) ≤ a) :
    q ^ v * a / 2 + a / 2 - a ^ 2 / (2 * q) - a ^ 2 / (2 * q ^ u) ≤ 0 := by
  subst hu
  have hden : 0 < 1 + q ^ (-v) := by positivity
  have hmul : q ^ (v + 1) + q ≤ a * (1 + q ^ (-v)) := (div_le_iff₀ hden).mp hA
  rw [threshold_diff_eq hq]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private lemma threshold_diff_nonneg_of_le {q : ℝ} (hq : 0 < q) {v u a : ℝ} (hu : u = v + 1)
    (ha : 0 ≤ a) (hA : a ≤ (q ^ u + q) / (1 + q ^ (-v))) :
    0 ≤ q ^ v * a / 2 + a / 2 - a ^ 2 / (2 * q) - a ^ 2 / (2 * q ^ u) := by
  subst hu
  have hden : 0 < 1 + q ^ (-v) := by positivity
  have hmul : a * (1 + q ^ (-v)) ≤ q ^ (v + 1) + q := (le_div_iff₀ hden).mp hA
  rw [threshold_diff_eq hq]
  exact mul_nonneg (by positivity) (by linarith)

private lemma sqDistCount_add_half_zeroDistCount_le_of_three_three {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {d : ℕ} (A : Finset (Fin d → F)) (hd : d % 4 = 3)
    (hq : Fintype.card F % 4 = 3) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 ≤
      (A.card : ℝ) ^ 2 / 2 -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 := by
  obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 ≤ (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 := by positivity
  have hlow := mul_le_mul_of_nonneg_left (sq_card_mul_le_omegaZero e A) hc
  rw [half_rpow_mul_rpow_eq_div hq_pos _ _ (((d : ℝ) - 1) / 2) _ (by ring)] at hlow
  linarith [sqDistCount_add_half_zeroDistCount_of_three_three hd hq he A]

private lemma sqDistCount_add_half_zeroDistCount_even_le_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} (A : Finset (Fin d → F)) (hF : ringChar F ≠ 2) (hd2 : 2 ≤ d)
    (hd : Even d) :
    (sqDistCount A : ℝ) + (zeroDistCount A : ℝ) / 2 ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) := by
  obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 ≤ (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 := by positivity
  have hmax : max (omegaPos e A) (omegaNeg e A) ≤
      (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (A.card : ℝ) -
        (Fintype.card F : ℝ) ^ (-(2 * (d : ℝ))) * (A.card : ℝ) ^ 2 :=
    max_le (by linarith [omegaPos_le_plancherel_sub_omegaZero he A, sq_card_mul_le_omegaZero e A])
      (by linarith [omegaNeg_le_plancherel_sub_omegaZero he A, sq_card_mul_le_omegaZero e A])
  have hmul := mul_le_mul_of_nonneg_left hmax hc
  rw [half_rpow_mul_plancherel_sub_sq hq_pos _ _ _ ((d : ℝ) / 2) ((d : ℝ) / 2) (by ring)
    (by ring)] at hmul
  linarith [sqDistCount_add_half_zeroDistCount_even_le_max hF hd2 hd he A]

/-! ### 1. Odd-Dimensional Bounds on `SQ(A)` -/

section OddBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Unconditional large-set upper bound on $\mathcal{SQ}(A)$ when $d \equiv 3 \pmod 4$ and
$|F| \equiv 3 \pmod 4$. -/
theorem sqDistCount_le_of_three_three_large (A : Finset (Fin d → F)) (hd : d % 4 = 3)
    (hq : Fintype.card F % 4 = 3) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2)) := by
  obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 ≤ (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 := by positivity
  have hpos : omegaPos e A ≤
      (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (A.card : ℝ) -
        (Fintype.card F : ℝ) ^ (-(2 * (d : ℝ))) * (A.card : ℝ) ^ 2 := by
    linarith [omegaPos_le_plancherel_sub_omegaZero he A, sq_card_mul_le_omegaZero e A]
  have hmul := mul_le_mul_of_nonneg_left hpos hc
  rw [half_rpow_mul_plancherel_sub_sq hq_pos _ _ _ (((d : ℝ) - 1) / 2) (((d : ℝ) + 1) / 2)
    (by ring) (by ring)] at hmul
  have hneg : 0 ≤ (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A :=
    mul_nonneg hc (omegaNeg_nonneg e A)
  linarith [sqDistCount_add_half_zeroDistCount_le_of_three_three A hd hq,
    half_zeroDistCount_of_three_three hd hq he A]

/-- Unconditional small-set upper bound on $\mathcal{SQ}(A)$ when $d \equiv 3 \pmod 4$ and
$|F| \equiv 3 \pmod 4$. -/
theorem sqDistCount_le_of_three_three_small (A : Finset (Fin d → F)) (hd : d % 4 = 3)
    (hq : Fintype.card F % 4 = 3) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) -
        (A.card : ℝ) / 2 := by
  have hzr : (A.card : ℝ) ≤ (zeroDistCount A : ℝ) := by exact_mod_cast card_le_zeroDistCount A
  linarith [sqDistCount_add_half_zeroDistCount_le_of_three_three A hd hq]

/-- Upper bound on $\mathcal{SQ}(A)$ when $d \equiv 3 \pmod 4$, $|F| \equiv 3 \pmod 4$, and
$|A| \ge (|F|^{(d+1)/2} + |F|) / (1 + |F|^{-(d-1)/2})$. -/
theorem sqDistCount_le_of_three_three_ge (A : Finset (Fin d → F)) (hd : d % 4 = 3)
    (hq : Fintype.card F % 4 = 3)
    (hA : ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) + (Fintype.card F : ℝ)) /
      (1 + (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2))) ≤ (A.card : ℝ)) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2)) := by
  have hmin := le_min (sqDistCount_le_of_three_three_large A hd hq)
    (sqDistCount_le_of_three_three_small A hd hq)
  have hdiff := threshold_diff_nonpos_of_ge (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))
    (by ring) (Nat.cast_nonneg A.card) hA
  rwa [min_eq_left (by linarith)] at hmin

/-- Upper bound on $\mathcal{SQ}(A)$ when $d \equiv 3 \pmod 4$, $|F| \equiv 3 \pmod 4$, and
$|A| \le (|F|^{(d+1)/2} + |F|) / (1 + |F|^{-(d-1)/2})$. -/
theorem sqDistCount_le_of_three_three_le (A : Finset (Fin d → F)) (hd : d % 4 = 3)
    (hq : Fintype.card F % 4 = 3)
    (hA : (A.card : ℝ) ≤
      ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) + (Fintype.card F : ℝ)) /
        (1 + (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)))) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) -
        (A.card : ℝ) / 2 := by
  have hmin := le_min (sqDistCount_le_of_three_three_large A hd hq)
    (sqDistCount_le_of_three_three_small A hd hq)
  have hdiff := threshold_diff_nonneg_of_le (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))
    (by ring) (Nat.cast_nonneg A.card) hA
  rwa [min_eq_right (by linarith)] at hmin

/-- Upper bound on $\mathcal{SQ}(A)$ over a finite field of odd characteristic when
$d \equiv 1 \pmod 4$, or $d \equiv 3 \pmod 4$ and $|F| \equiv 1 \pmod 4$. -/
theorem sqDistCount_le_of_odd_one_or_one (A : Finset (Fin d → F)) (hF : ringChar F ≠ 2)
    (hcase : d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 - (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) / 2 +
        min ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2)
          (min ((Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 +
              (A.card : ℝ) ^ 2 / 2)
            ((A.card : ℝ) / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2 -
              (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)))) := by
  obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
  have hodd : Odd d := Nat.odd_iff.mpr (by rcases hcase with h1 | ⟨h3, _⟩ <;> omega)
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge_one : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hc : 0 ≤ (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 := by positivity
  have hsq := sqDistCount_add_half_zeroDistCount_of_odd_one_or_one hF hcase he A
  have hzr_card : (A.card : ℝ) ≤ (zeroDistCount A : ℝ) := by exact_mod_cast card_le_zeroDistCount A
  have hω_min := omegaZero_le_min_odd hF hodd he A
  have h1 : (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaZero e A ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left (hω_min.trans (min_le_left _ _)) hc
    rw [half_rpow_mul_rpow_mul hq_pos, show (3 * (d : ℝ) + 1) / 2 + -(d : ℝ) =
      ((d : ℝ) + 1) / 2 by ring] at hm
    exact hm
  have h2 : (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaZero e A ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 + (A.card : ℝ) ^ 2 / 2 := by
    have hm := mul_le_mul_of_nonneg_left (hω_min.trans (min_le_right _ _)) hc
    rw [mul_add, half_rpow_mul_rpow_mul hq_pos, half_rpow_mul_rpow_mul hq_pos,
      show (3 * (d : ℝ) + 1) / 2 + -((d : ℝ) + 1) = ((d : ℝ) - 1) / 2 by ring,
      show (3 * (d : ℝ) + 1) / 2 + -((3 * (d : ℝ) + 1) / 2) = 0 by ring, Real.rpow_zero,
      one_mul] at hm
    exact hm
  have h3 : (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2 -
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) := by
    have hω_pl := mul_le_mul_of_nonneg_left (omegaZero_le_plancherel_sub_omegaNeg he A) hc
    rw [mul_sub, half_rpow_mul_rpow_mul hq_pos,
      show (3 * (d : ℝ) + 1) / 2 + -(d : ℝ) = ((d : ℝ) + 1) / 2 by ring] at hω_pl
    have hzr := half_zeroDistCount_of_odd_one_or_one hF hcase he A
    have hpos_nn : 0 ≤ (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaPos e A :=
      mul_nonneg (by positivity) (omegaPos_nonneg e A)
    have hrpow_le : (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) ≤
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge_one (by linarith)
    have hneg_cmp : (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) - 1) / 2) / 2 * omegaNeg e A ≤
        (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) / 2 * omegaNeg e A :=
      mul_le_mul_of_nonneg_right (by linarith) (omegaNeg_nonneg e A)
    linarith
  have hmin : (sqDistCount A : ℝ) -
        ((A.card : ℝ) ^ 2 / 2 - (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 -
          (A.card : ℝ) / 2) ≤
      min ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2)
        (min ((Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 +
            (A.card : ℝ) ^ 2 / 2)
          ((A.card : ℝ) / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2 -
            (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)))) :=
    le_min (by linarith) (le_min (by linarith) (by linarith))
  linarith

/-- Combined odd-dimensional upper bounds on $\mathcal{SQ}(A)$ over a finite field of odd
characteristic across all residue classes of $d$ and $|F|$ modulo $4$. -/
theorem sqDistCount_odd_bounds (A : Finset (Fin d → F)) (hF : ringChar F ≠ 2) :
    (d % 4 = 3 → Fintype.card F % 4 = 3 →
      ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) + (Fintype.card F : ℝ)) /
          (1 + (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2))) ≤ (A.card : ℝ) →
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2))) ∧
    (d % 4 = 3 → Fintype.card F % 4 = 3 →
      (A.card : ℝ) ≤
        ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) + (Fintype.card F : ℝ)) /
          (1 + (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2))) →
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) -
          (A.card : ℝ) / 2) ∧
    ((d % 4 = 1 ∨ (d % 4 = 3 ∧ Fintype.card F % 4 = 1)) →
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 - (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 -
          (A.card : ℝ) / 2 +
          min ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2)
            (min ((Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (A.card : ℝ) / 2 +
                (A.card : ℝ) ^ 2 / 2)
              ((A.card : ℝ) / 2 + (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) * (A.card : ℝ) / 2 -
                (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ))))) :=
  ⟨fun hd hq hA ↦ sqDistCount_le_of_three_three_ge A hd hq hA,
   fun hd hq hA ↦ sqDistCount_le_of_three_three_le A hd hq hA,
   fun hcase ↦ sqDistCount_le_of_odd_one_or_one A hF hcase⟩

end OddBounds

/-! ### 2. Even-Dimensional Bounds on `SQ(A)` -/

section EvenBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- General upper bound on $\mathcal{SQ}(A)$ in even dimension $d \ge 2$ over a finite field of odd
characteristic. -/
theorem sqDistCount_le_of_even (A : Finset (Fin d → F)) (hF : ringChar F ≠ 2) (hd2 : 2 ≤ d)
    (hd : Even d) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) / 2 * (A.card : ℝ) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) - (A.card : ℝ) / 2 := by
  have hzr : (A.card : ℝ) ≤ (zeroDistCount A : ℝ) := by exact_mod_cast card_le_zeroDistCount A
  have heasy := sqDistCount_add_half_zeroDistCount_even_le_bound A hF hd2 hd
  have hmul : (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) / 2 * (A.card : ℝ) =
      (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 := by ring
  linarith

/-- Upper bound on $\mathcal{SQ}(A)$ when $d \equiv 2 \pmod 4$ and $|F| \equiv 3 \pmod 4$. -/
theorem sqDistCount_le_of_two_three (A : Finset (Fin d → F)) (hd : d % 4 = 2)
    (hq : Fintype.card F % 4 = 3) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
  have hF := ringChar_ne_two_of_card_mod_four_eq_one_or_three (Or.inr hq)
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 ≤ (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 := by positivity
  have hpl := mul_le_mul_of_nonneg_left (omegaPos_le_plancherel_sub_omegaZero he A) hc
  rw [mul_sub, half_rpow_mul_rpow_mul hq_pos,
    show 3 * (d : ℝ) / 2 + -(d : ℝ) = (d : ℝ) / 2 by ring] at hpl
  have hneg : 0 ≤ (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 * omegaNeg e A :=
    mul_nonneg hc (omegaNeg_nonneg e A)
  linarith [sqDistCount_add_half_zeroDistCount_even_two_mod_four hF hd he A,
    half_zeroDistCount_of_two_three hd hq he A]

private lemma sqDistCount_le_of_even_zero_or_one_large (A : Finset (Fin d → F))
    (hF : ringChar F ≠ 2) (hcase : d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_ne d 0 with rfl | hd0
  · have hcard : A.card ≤ 1 := card_le_one_of_fin_zero A
    rw [sqDistCount_fin_zero, Nat.cast_zero]
    interval_cases h : A.card
    · simp
    · rw [Nat.cast_one, zero_div, Real.rpow_zero, show ((0 : ℝ) - 2) / 2 = -1 by norm_num,
        Real.rpow_neg_one]
      field_simp [hq_pos.ne']
      linarith
  · obtain ⟨e, he⟩ := exists_isPrimitive_addChar F
    have hev : Even d := Nat.even_iff.mpr (by rcases hcase with h0 | ⟨h2, _⟩ <;> omega)
    have hd2 : 2 ≤ d := by obtain ⟨k, rfl⟩ := hev; omega
    have hc : 0 ≤ (Fintype.card F : ℝ) ^ (3 * (d : ℝ) / 2) / 2 := by positivity
    have hlow := mul_le_mul_of_nonneg_left (sq_card_mul_le_omegaZero e A) hc
    rw [half_rpow_mul_rpow_eq_div hq_pos _ _ ((d : ℝ) / 2) _ (by ring)] at hlow
    have htwo : (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) +
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) =
        (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
      rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring
    linarith [sqDistCount_add_half_zeroDistCount_even_le_bound A hF hd2 hev,
      half_zeroDistCount_of_even_zero_or_one hF hcase he A]

private lemma sqDistCount_le_of_even_zero_or_one_small (A : Finset (Fin d → F))
    (hF : ringChar F ≠ 2) (hcase : d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) - (A.card : ℝ) / 2 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hcard : A.card ≤ 1 := card_le_one_of_fin_zero A
    rw [sqDistCount_fin_zero, Nat.cast_zero]
    interval_cases h : A.card <;> norm_num
  · have hev : Even d := Nat.even_iff.mpr (by rcases hcase with h0 | ⟨h2, _⟩ <;> omega)
    have hd2 : 2 ≤ d := by obtain ⟨k, rfl⟩ := hev; omega
    have h := sqDistCount_le_of_even A hF hd2 hev
    have hmul : (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) / 2 * (A.card : ℝ) =
        (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 := by ring
    linarith

/-- Upper bound on $\mathcal{SQ}(A)$ over a finite field of odd characteristic when
$d \equiv 0 \pmod 4$, or $d \equiv 2 \pmod 4$ and $|F| \equiv 1 \pmod 4$, in the large-cardinality
regime $|A| \ge (|F|^{d/2} + |F|) / (1 + |F|^{-(d-2)/2})$. -/
theorem sqDistCount_le_of_even_zero_or_one_ge (A : Finset (Fin d → F)) (hF : ringChar F ≠ 2)
    (hcase : d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1))
    (hA : ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2) + (Fintype.card F : ℝ)) /
      (1 + (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))) ≤ (A.card : ℝ)) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  have hmin := le_min (sqDistCount_le_of_even_zero_or_one_large A hF hcase)
    (sqDistCount_le_of_even_zero_or_one_small A hF hcase)
  have hdiff := threshold_diff_nonpos_of_ge (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))
    (by ring) (Nat.cast_nonneg A.card) hA
  have htwo : (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) +
      (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) =
      (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
    rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring
  rwa [min_eq_left (by linarith)] at hmin

/-- Upper bound on $\mathcal{SQ}(A)$ over a finite field of odd characteristic when
$d \equiv 0 \pmod 4$, or $d \equiv 2 \pmod 4$ and $|F| \equiv 1 \pmod 4$, in the small-cardinality
regime $|A| \le (|F|^{d/2} + |F|) / (1 + |F|^{-(d-2)/2})$. -/
theorem sqDistCount_le_of_even_zero_or_one_le (A : Finset (Fin d → F)) (hF : ringChar F ≠ 2)
    (hcase : d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1))
    (hA : (A.card : ℝ) ≤
      ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2) + (Fintype.card F : ℝ)) /
        (1 + (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2)))) :
    (sqDistCount A : ℝ) ≤
      (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
        (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) - (A.card : ℝ) / 2 := by
  have hmin := le_min (sqDistCount_le_of_even_zero_or_one_large A hF hcase)
    (sqDistCount_le_of_even_zero_or_one_small A hF hcase)
  have hdiff := threshold_diff_nonneg_of_le (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))
    (by ring) (Nat.cast_nonneg A.card) hA
  have htwo : (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) +
      (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) =
      (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
    rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring
  rwa [min_eq_right (by linarith)] at hmin

/-- Combined even-dimensional upper bounds on $\mathcal{SQ}(A)$ over a finite field of odd
characteristic across all residue classes of $d$ and $|F|$ modulo $4$. -/
theorem sqDistCount_even_bounds (A : Finset (Fin d → F)) (hF : ringChar F ≠ 2) :
    (d % 4 = 2 → Fintype.card F % 4 = 3 →
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) -
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2) ∧
    ((d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) →
      ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2) + (Fintype.card F : ℝ)) /
          (1 + (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))) ≤ (A.card : ℝ) →
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
          (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) +
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) * (A.card : ℝ) / 2) ∧
    ((d % 4 = 0 ∨ (d % 4 = 2 ∧ Fintype.card F % 4 = 1)) →
      (A.card : ℝ) ≤
        ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2) + (Fintype.card F : ℝ)) /
          (1 + (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))) →
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (A.card : ℝ) / 2 -
          (A.card : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) - (A.card : ℝ) / 2) :=
  ⟨fun hd hq ↦ sqDistCount_le_of_two_three A hd hq,
   fun hcase hA ↦ sqDistCount_le_of_even_zero_or_one_ge A hF hcase hA,
   fun hcase hA ↦ sqDistCount_le_of_even_zero_or_one_le A hF hcase hA⟩

end EvenBounds

/-! ### 3. Concrete Witnesses over `ZMod 3` and `ZMod 5` -/

section Witnesses

local instance instFactPrimeFiveSqDistWitness : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma zmod3_ringChar_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

private lemma zmod5_ringChar_ne_two : ringChar (ZMod 5) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

private lemma sqDistCount_eq_card_sum_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (A : Finset (Fin d → F)) :
    sqDistCount A =
      ((A ×ˢ A).filter fun p ↦ quadraticChar F (∑ i : Fin d, (p.1 i - p.2 i) ^ 2) = 1).card := by
  simp only [sqDistCount_def, sqDist_def, sqNorm_eq_sum_sq, Pi.sub_apply]

/-- Concrete small-cardinality witness for `sqDistCount_le_of_three_three_le` on
`Fin 3 → ZMod 3` (`d = 3`, `|F| = 3`, threshold `9`, `|A| = 3 < 9`, sharp `sqDistCount A = 6`). -/
theorem sqDistCount_three_three_small_witness_zmod3 :
    let A : Finset (Fin 3 → ZMod 3) := {![0, 0, 0], ![1, 0, 0], ![2, 0, 0]}
    A.card = 3 ∧ sqDistCount A = 6 ∧
      (A.card : ℝ) <
        ((3 : ℝ) ^ (((3 : ℝ) + 1) / 2) + 3) / (1 + (3 : ℝ) ^ (-(((3 : ℝ) - 1) / 2))) ∧
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ (((3 : ℝ) - 1) / 2) * (A.card : ℝ) / 2 -
          (A.card : ℝ) ^ 2 / (2 * (3 : ℝ) ^ (((3 : ℝ) - 1) / 2)) - (A.card : ℝ) / 2 := by
  intro A
  have hcard : A.card = 3 := by decide
  have hsq : sqDistCount A = 6 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hlt : (A.card : ℝ) <
      ((3 : ℝ) ^ (((3 : ℝ) + 1) / 2) + 3) / (1 + (3 : ℝ) ^ (-(((3 : ℝ) - 1) / 2))) := by
    rw [hcard]; norm_num
  have hbound := (sqDistCount_odd_bounds A zmod3_ringChar_ne_two).2.1 rfl (by simp [ZMod.card])
    (by simpa [ZMod.card] using hlt.le)
  rw [ZMod.card, Nat.cast_ofNat] at hbound
  exact ⟨hcard, hsq, hlt, by simpa using hbound⟩

/-- Concrete large-cardinality witness for `sqDistCount_le_of_three_three_ge` on
`Fin 3 → ZMod 3` (`d = 3`, `|F| = 3`, threshold `9`, `|A| = 12 > 9`, `sqDistCount A = 48 ≤ 52`). -/
theorem sqDistCount_three_three_large_witness_zmod3 :
    let A : Finset (Fin 3 → ZMod 3) :=
      Finset.univ.filter fun x ↦ x 2 = 0 ∨ (x 2 = 1 ∧ x 1 = 0)
    A.card = 12 ∧ sqDistCount A = 48 ∧
      ((3 : ℝ) ^ (((3 : ℝ) + 1) / 2) + 3) / (1 + (3 : ℝ) ^ (-(((3 : ℝ) - 1) / 2))) <
        (A.card : ℝ) ∧
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ (((3 : ℝ) - 1) / 2) * (A.card : ℝ) -
          (A.card : ℝ) ^ 2 / (2 * 3) -
          (A.card : ℝ) ^ 2 / (2 * (3 : ℝ) ^ (((3 : ℝ) - 1) / 2)) -
          (A.card : ℝ) ^ 2 / (2 * (3 : ℝ) ^ (((3 : ℝ) + 1) / 2)) := by
  intro A
  have hcard : A.card = 12 := by decide
  have hsq : sqDistCount A = 48 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hgt : ((3 : ℝ) ^ (((3 : ℝ) + 1) / 2) + 3) / (1 + (3 : ℝ) ^ (-(((3 : ℝ) - 1) / 2))) <
      (A.card : ℝ) := by
    rw [hcard]; norm_num
  have hbound := (sqDistCount_odd_bounds A zmod3_ringChar_ne_two).1 rfl (by simp [ZMod.card])
    (by simpa [ZMod.card] using hgt.le)
  rw [ZMod.card, Nat.cast_ofNat] at hbound
  exact ⟨hcard, hsq, hgt, by simpa using hbound⟩

/-- Concrete witnesses for both branches of `sqDistCount_le_of_odd_one_or_one`:
`d = 1` over `ZMod 3` (`d ≡ 1 (mod 4)`) and `d = 3` over `ZMod 5`
(`d ≡ 3 (mod 4)` and `|F| ≡ 1 (mod 4)`). -/
theorem sqDistCount_odd_one_or_one_witnesses :
    let A1 : Finset (Fin 1 → ZMod 3) := {![0], ![1], ![2]}
    let A3 : Finset (Fin 3 → ZMod 5) := {![0, 0, 0], ![1, 0, 0], ![2, 0, 0]}
    sqDistCount A1 = 6 ∧ sqDistCount A3 = 6 ∧
      (sqDistCount A1 : ℝ) ≤
        (A1.card : ℝ) ^ 2 / 2 - (3 : ℝ) ^ (((1 : ℝ) - 1) / 2) * (A1.card : ℝ) / 2 -
          (A1.card : ℝ) / 2 +
          min ((3 : ℝ) ^ (((1 : ℝ) + 1) / 2) * (A1.card : ℝ) / 2)
            (min ((3 : ℝ) ^ (((1 : ℝ) - 1) / 2) * (A1.card : ℝ) / 2 + (A1.card : ℝ) ^ 2 / 2)
              ((A1.card : ℝ) / 2 + (3 : ℝ) ^ (((1 : ℝ) + 1) / 2) * (A1.card : ℝ) / 2 -
                (A1.card : ℝ) ^ 2 / (2 * 3))) ∧
      (sqDistCount A3 : ℝ) ≤
        (A3.card : ℝ) ^ 2 / 2 - (5 : ℝ) ^ (((3 : ℝ) - 1) / 2) * (A3.card : ℝ) / 2 -
          (A3.card : ℝ) / 2 +
          min ((5 : ℝ) ^ (((3 : ℝ) + 1) / 2) * (A3.card : ℝ) / 2)
            (min ((5 : ℝ) ^ (((3 : ℝ) - 1) / 2) * (A3.card : ℝ) / 2 + (A3.card : ℝ) ^ 2 / 2)
              ((A3.card : ℝ) / 2 + (5 : ℝ) ^ (((3 : ℝ) + 1) / 2) * (A3.card : ℝ) / 2 -
                (A3.card : ℝ) ^ 2 / (2 * 5))) := by
  intro A1 A3
  have hsq1 : sqDistCount A1 = 6 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hsq3 : sqDistCount A3 = 6 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hb1 := (sqDistCount_odd_bounds A1 zmod3_ringChar_ne_two).2.2 (Or.inl rfl)
  have hb3 := (sqDistCount_odd_bounds A3 zmod5_ringChar_ne_two).2.2
    (Or.inr ⟨rfl, by simp [ZMod.card]⟩)
  rw [ZMod.card, Nat.cast_ofNat] at hb1 hb3
  exact ⟨hsq1, hsq3, by simpa using hb1, by simpa using hb3⟩

/-- Concrete witness for `sqDistCount_le_of_even` and `sqDistCount_le_of_two_three` on
`Fin 2 → ZMod 3` (`d = 2`, `|F| = 3`, sharp `sqDistCount A = 6`). -/
theorem sqDistCount_even_two_three_witness_zmod3 :
    let A : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0]}
    A.card = 3 ∧ sqDistCount A = 6 ∧
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ ((2 : ℝ) / 2) / 2 * (A.card : ℝ) -
          (A.card : ℝ) ^ 2 / (2 * (3 : ℝ) ^ ((2 : ℝ) / 2)) - (A.card : ℝ) / 2 ∧
      (sqDistCount A : ℝ) ≤
        (A.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ ((2 : ℝ) / 2) * (A.card : ℝ) / 2 -
          (A.card : ℝ) ^ 2 / (2 * 3) - (3 : ℝ) ^ (((2 : ℝ) - 2) / 2) * (A.card : ℝ) / 2 := by
  intro A
  have hcard : A.card = 3 := by decide
  have hsq : sqDistCount A = 6 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hev := sqDistCount_le_of_even A zmod3_ringChar_ne_two (by decide) (by decide)
  have h23 := (sqDistCount_even_bounds A zmod3_ringChar_ne_two).1 rfl (by simp [ZMod.card])
  rw [ZMod.card, Nat.cast_ofNat] at hev h23
  exact ⟨hcard, hsq, by simpa using hev, by simpa using h23⟩

/-- Concrete `d = 0` witnesses for both `sqDistCount_le_of_even_zero_or_one_le` and
`sqDistCount_le_of_even_zero_or_one_ge` on `Fin 0 → ZMod 3` (`∅` and `{0}`, threshold `1`). -/
theorem sqDistCount_even_zero_or_one_fin_zero_witness_zmod3 :
    let A0 : Finset (Fin 0 → ZMod 3) := ∅
    let A1 : Finset (Fin 0 → ZMod 3) := {0}
    sqDistCount A0 = 0 ∧ sqDistCount A1 = 0 ∧
      (sqDistCount A0 : ℝ) ≤
        (A0.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ ((0 : ℝ) / 2) * (A0.card : ℝ) / 2 -
          (A0.card : ℝ) ^ 2 / (2 * (3 : ℝ) ^ ((0 : ℝ) / 2)) - (A0.card : ℝ) / 2 ∧
      (sqDistCount A1 : ℝ) ≤
        (A1.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ ((0 : ℝ) / 2) * (A1.card : ℝ) / 2 -
          (A1.card : ℝ) ^ 2 / (3 : ℝ) ^ ((0 : ℝ) / 2) - (A1.card : ℝ) ^ 2 / (2 * 3) +
          (3 : ℝ) ^ (((0 : ℝ) - 2) / 2) * (A1.card : ℝ) / 2 := by
  intro A0 A1
  have hb0 := (sqDistCount_even_bounds A0 zmod3_ringChar_ne_two).2.2 (Or.inl rfl)
    (by simp only [A0, Finset.card_empty, Nat.cast_zero, ZMod.card]; norm_num)
  have hb1 := (sqDistCount_even_bounds A1 zmod3_ringChar_ne_two).2.1 (Or.inl rfl)
    (by simp only [A1, Finset.card_singleton, Nat.cast_one, ZMod.card]; norm_num)
  simp only [ZMod.card, Nat.cast_ofNat, Nat.cast_zero] at hb0 hb1
  exact ⟨sqDistCount_fin_zero A0, sqDistCount_fin_zero A1, hb0, hb1⟩

/-- Concrete `d = 4` small- and large-cardinality witnesses for
`sqDistCount_le_of_even_zero_or_one_le` and `sqDistCount_le_of_even_zero_or_one_ge` on
`Fin 4 → ZMod 3` (`d ≡ 0 (mod 4)`, threshold `9`, `|As| = 3 < 9` and `|Al| = 12 > 9`). -/
theorem sqDistCount_even_zero_or_one_dim_four_witness_zmod3 :
    let As : Finset (Fin 4 → ZMod 3) := {![0, 0, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 0]}
    let Al : Finset (Fin 4 → ZMod 3) :=
      Finset.univ.filter fun x ↦ x 3 = 0 ∧ (x 2 = 0 ∨ (x 2 = 1 ∧ x 1 = 0))
    As.card = 3 ∧ Al.card = 12 ∧ sqDistCount As = 6 ∧ sqDistCount Al = 48 ∧
      (sqDistCount As : ℝ) ≤
        (As.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ ((4 : ℝ) / 2) * (As.card : ℝ) / 2 -
          (As.card : ℝ) ^ 2 / (2 * (3 : ℝ) ^ ((4 : ℝ) / 2)) - (As.card : ℝ) / 2 ∧
      (sqDistCount Al : ℝ) ≤
        (Al.card : ℝ) ^ 2 / 2 + (3 : ℝ) ^ ((4 : ℝ) / 2) * (Al.card : ℝ) / 2 -
          (Al.card : ℝ) ^ 2 / (3 : ℝ) ^ ((4 : ℝ) / 2) - (Al.card : ℝ) ^ 2 / (2 * 3) +
          (3 : ℝ) ^ (((4 : ℝ) - 2) / 2) * (Al.card : ℝ) / 2 := by
  intro As Al
  have hcs : As.card = 3 := by decide
  have hcl : Al.card = 12 := by decide
  have hsqs : sqDistCount As = 6 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hsql : sqDistCount Al = 48 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hbs := (sqDistCount_even_bounds As zmod3_ringChar_ne_two).2.2 (Or.inl rfl)
    (by rw [hcs, ZMod.card]; norm_num)
  have hbl := (sqDistCount_even_bounds Al zmod3_ringChar_ne_two).2.1 (Or.inl rfl)
    (by rw [hcl, ZMod.card]; norm_num)
  rw [ZMod.card, Nat.cast_ofNat] at hbs hbl
  exact ⟨hcs, hcl, hsqs, hsql, by simpa using hbs, by simpa using hbl⟩

/-- Concrete `d = 2` small- and large-cardinality witnesses over `ZMod 5`
(`d ≡ 2 (mod 4)`, `|F| ≡ 1 (mod 4)`, threshold `5`, `|As| = 3 < 5` and `|Al| = 6 > 5`). -/
theorem sqDistCount_even_zero_or_one_witness_zmod5 :
    let As : Finset (Fin 2 → ZMod 5) := {![0, 0], ![1, 0], ![2, 0]}
    let Al : Finset (Fin 2 → ZMod 5) :=
      Finset.univ.filter fun x ↦ x 1 = 0 ∨ (x 1 = 1 ∧ x 0 = 0)
    As.card = 3 ∧ Al.card = 6 ∧ sqDistCount As = 6 ∧ sqDistCount Al = 22 ∧
      (sqDistCount As : ℝ) ≤
        (As.card : ℝ) ^ 2 / 2 + (5 : ℝ) ^ ((2 : ℝ) / 2) * (As.card : ℝ) / 2 -
          (As.card : ℝ) ^ 2 / (2 * (5 : ℝ) ^ ((2 : ℝ) / 2)) - (As.card : ℝ) / 2 ∧
      (sqDistCount Al : ℝ) ≤
        (Al.card : ℝ) ^ 2 / 2 + (5 : ℝ) ^ ((2 : ℝ) / 2) * (Al.card : ℝ) / 2 -
          (Al.card : ℝ) ^ 2 / (5 : ℝ) ^ ((2 : ℝ) / 2) - (Al.card : ℝ) ^ 2 / (2 * 5) +
          (5 : ℝ) ^ (((2 : ℝ) - 2) / 2) * (Al.card : ℝ) / 2 := by
  intro As Al
  have hcs : As.card = 3 := by decide
  have hcl : Al.card = 6 := by decide
  have hsqs : sqDistCount As = 6 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hsql : sqDistCount Al = 22 := by rw [sqDistCount_eq_card_sum_sq]; decide
  have hbs := (sqDistCount_even_bounds As zmod5_ringChar_ne_two).2.2
    (Or.inr ⟨rfl, by simp [ZMod.card]⟩) (by rw [hcs, ZMod.card]; norm_num)
  have hbl := (sqDistCount_even_bounds Al zmod5_ringChar_ne_two).2.1
    (Or.inr ⟨rfl, by simp [ZMod.card]⟩) (by rw [hcl, ZMod.card]; norm_num)
  rw [ZMod.card, Nat.cast_ofNat] at hbs hbl
  exact ⟨hcs, hcl, hsqs, hsql, by simpa using hbs, by simpa using hbl⟩

end Witnesses

end Papers.arxiv_2111_14076.FiniteFieldDistance
