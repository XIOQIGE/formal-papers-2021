module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez, "Palindromic and Colored Superdiagonal
Compositions", arXiv:2101.07733 (v1), https://arxiv.org/abs/2101.07733. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2101_07733.Defs

/-!
# Colored Superdiagonal Polynomials $Q_m(x)$ and Coefficient Array $T(m, k)$

Formalization of the auxiliary polynomials $Q_m(x)$ and their Stirling--binomial coefficient
expansion from Section 3 of *Palindromic and Colored Superdiagonal Compositions* by Jazmín Mantilla,
Wilson Olaya-León, and José L. Ramírez (`arXiv:2101.07733v1`).

## Main declarations

- `Papers.arxiv_2101_07733.coloredSuperdiagExample21`,
  `Papers.arxiv_2101_07733.coloredSuperdiagExample21_isSuperdiagonal`: Section 3 $n = 21$
  illustrative witness $(3_2, 2_1, 5_3, 5_2, 6_6)$.
- `Papers.arxiv_2101_07733.coloredSuperdiagPoly`,
  `Papers.arxiv_2101_07733.coloredSuperdiagPoly_succ`,
  `Papers.arxiv_2101_07733.natDegree_coloredSuperdiagPoly`: auxiliary polynomials $Q_m(x)$ and
  explicit values $Q_0, \dots, Q_6$.
- `Papers.arxiv_2101_07733.coloredSuperdiagPolyCoeff`,
  `Papers.arxiv_2101_07733.coloredSuperdiagPolyCoeff_succ`,
  `Papers.arxiv_2101_07733.coeff_coloredSuperdiagPoly`,
  `Papers.arxiv_2101_07733.coloredSuperdiagPoly_eq_sum`: coefficient array $T(m, k)$ and the
  monomial expansion $Q_m(x) = \sum_{k=0}^m T(m, k) x^k$.

## Source correspondence

Source file: `PalindromicSuperDiagonal.tex` (`arXiv:2101.07733v1`):

- Section 3 (line 216): `coloredSuperdiagExample21`, `coloredSuperdiagExample21_isSuperdiagonal`.
- Section 3 (Equation (4), lines 232--242): `coloredSuperdiagPoly`, `coloredSuperdiagPoly_def`,
  `coloredSuperdiagPoly_zero`, `coloredSuperdiagPoly_one`, `coloredSuperdiagPoly_succ`,
  `natDegree_coloredSuperdiagPoly_le`, `natDegree_coloredSuperdiagPoly`,
  `coloredSuperdiagPoly_two`--`coloredSuperdiagPoly_six`.
- Section 3 (Proposition 3.1, lines 244--262): `coloredSuperdiagPolyCoeff`,
  `coloredSuperdiagPolyCoeff_def`, `coloredSuperdiagPolyCoeff_natCast_of_le`,
  `coloredSuperdiagPolyCoeff_of_neg`, `coloredSuperdiagPolyCoeff_of_gt`,
  `coloredSuperdiagPolyCoeff_zero_zero`, `coloredSuperdiagPolyCoeff_one_zero`,
  `coloredSuperdiagPolyCoeff_one_one`, `coloredSuperdiagPolyCoeff_succ`,
  `coeff_coloredSuperdiagPoly`, `coloredSuperdiagPoly_eq_sum`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2101_07733

/-! ### 1. Auxiliary Polynomials $Q_m(x)$ -/

/-- Auxiliary polynomial $Q_m(x) = \prod_{\ell=1}^m (\ell - (\ell - 1) x)$ in $\mathbb{Z}[x]$
governing the generating function for $m$-part colored superdiagonal compositions. -/
noncomputable def coloredSuperdiagPoly (m : ℕ) : Polynomial ℤ :=
  ∏ l ∈ Finset.Icc 1 m, ((l : Polynomial ℤ) - ((l - 1 : ℕ) : Polynomial ℤ) * Polynomial.X)

/-- Definitional unfolding of `coloredSuperdiagPoly`. -/
theorem coloredSuperdiagPoly_def (m : ℕ) :
    coloredSuperdiagPoly m =
      ∏ l ∈ Finset.Icc 1 m, ((l : Polynomial ℤ) - ((l - 1 : ℕ) : Polynomial ℤ) * Polynomial.X) :=
  rfl

/-- Base value $Q_0(x) = 1$. -/
@[simp, grind =]
theorem coloredSuperdiagPoly_zero : coloredSuperdiagPoly 0 = 1 := by
  simp [coloredSuperdiagPoly_def]

/-- Initial value $Q_1(x) = 1$. -/
@[simp]
theorem coloredSuperdiagPoly_one : coloredSuperdiagPoly 1 = 1 := by
  simp [coloredSuperdiagPoly_def]

/-- Recurrence $Q_{m+1}(x) = Q_m(x) \cdot ((m + 1) - m x)$ for all $m \in \mathbb{N}$. -/
theorem coloredSuperdiagPoly_succ (m : ℕ) :
    coloredSuperdiagPoly (m + 1) =
      coloredSuperdiagPoly m * ((m + 1 : Polynomial ℤ) - (m : Polynomial ℤ) * Polynomial.X) := by
  rw [coloredSuperdiagPoly_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1),
    ← coloredSuperdiagPoly_def]
  simp

private lemma coloredSuperdiagPoly_ne_zero (m : ℕ) : coloredSuperdiagPoly m ≠ 0 := by
  have hev : ∀ k : ℕ, (coloredSuperdiagPoly k).eval 0 = (k.factorial : ℤ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [coloredSuperdiagPoly_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_natCast, Polynomial.eval_X, mul_zero, sub_zero, Nat.factorial_succ]
      push_cast; ring
  intro h; have h0 := congrArg (Polynomial.eval 0) h
  rw [hev, Polynomial.eval_zero] at h0
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) h0

/-- Upper bound `natDegree (coloredSuperdiagPoly m) ≤ m` for all $m \in \mathbb{N}$. -/
theorem natDegree_coloredSuperdiagPoly_le (m : ℕ) : (coloredSuperdiagPoly m).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [coloredSuperdiagPoly_succ]
    have hconst : ((m + 1 : Polynomial ℤ)).natDegree ≤ 0 := by
      rw [show (m + 1 : Polynomial ℤ) = Polynomial.C ((m + 1 : ℕ) : ℤ) by simp,
        Polynomial.natDegree_C]
    have hlin : ((m + 1 : Polynomial ℤ) - (m : Polynomial ℤ) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_sub_le_of_le hconst ((Polynomial.natDegree_mul_le).trans (by simp))
    exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- For $1 \le m$, the degree of `coloredSuperdiagPoly m` is $m - 1$. -/
theorem natDegree_coloredSuperdiagPoly {m : ℕ} (hm : 1 ≤ m) :
    (coloredSuperdiagPoly m).natDegree = m - 1 := by
  rcases m with _ | k
  · omega
  · induction k with
    | zero => simp
    | succ k ih =>
      have hfac :
          (((k + 1 : ℕ) : Polynomial ℤ) + 1 - ((k + 1 : ℕ) : Polynomial ℤ) * Polynomial.X) =
            Polynomial.C (-((k + 1 : ℕ) : ℤ)) * Polynomial.X +
              Polynomial.C ((k + 2 : ℕ) : ℤ) := by
        simp only [map_neg, map_natCast]; push_cast; ring
      have hdeg :
          (((k + 1 : ℕ) : Polynomial ℤ) + 1 -
              ((k + 1 : ℕ) : Polynomial ℤ) * Polynomial.X).natDegree = 1 := by
        rw [hfac, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by omega)]
      have hfac_ne :
          (((k + 1 : ℕ) : Polynomial ℤ) + 1 - ((k + 1 : ℕ) : Polynomial ℤ) * Polynomial.X) ≠ 0 :=
        fun hz ↦ by rw [hz, Polynomial.natDegree_zero] at hdeg; omega
      rw [coloredSuperdiagPoly_succ,
        Polynomial.natDegree_mul (coloredSuperdiagPoly_ne_zero (k + 1)) hfac_ne,
        ih (by omega), hdeg]
      omega

/-- Explicit evaluation $Q_2(x) = 2 - x$. -/
theorem coloredSuperdiagPoly_two : coloredSuperdiagPoly 2 = 2 - Polynomial.X := by
  rw [coloredSuperdiagPoly_succ, coloredSuperdiagPoly_one]; push_cast; ring

/-- Explicit evaluation $Q_3(x) = 2x^2 - 7x + 6$. -/
theorem coloredSuperdiagPoly_three :
    coloredSuperdiagPoly 3 = 2 * Polynomial.X ^ 2 - 7 * Polynomial.X + 6 := by
  rw [coloredSuperdiagPoly_succ, coloredSuperdiagPoly_two]; push_cast; ring

/-- Explicit evaluation $Q_4(x) = -6x^3 + 29x^2 - 46x + 24$. -/
theorem coloredSuperdiagPoly_four :
    coloredSuperdiagPoly 4 =
      -6 * Polynomial.X ^ 3 + 29 * Polynomial.X ^ 2 - 46 * Polynomial.X + 24 := by
  rw [coloredSuperdiagPoly_succ, coloredSuperdiagPoly_three]; push_cast; ring

/-- Explicit evaluation $Q_5(x) = 24x^4 - 146x^3 + 329x^2 - 326x + 120$. -/
theorem coloredSuperdiagPoly_five :
    coloredSuperdiagPoly 5 =
      24 * Polynomial.X ^ 4 - 146 * Polynomial.X ^ 3 + 329 * Polynomial.X ^ 2 -
        326 * Polynomial.X + 120 := by
  rw [coloredSuperdiagPoly_succ, coloredSuperdiagPoly_four]; push_cast; ring

/-- Explicit evaluation $Q_6(x) = -120x^5 + 874x^4 - 2521x^3 + 3604x^2 - 2556x + 720$. -/
theorem coloredSuperdiagPoly_six :
    coloredSuperdiagPoly 6 =
      -120 * Polynomial.X ^ 5 + 874 * Polynomial.X ^ 4 - 2521 * Polynomial.X ^ 3 +
        3604 * Polynomial.X ^ 2 - 2556 * Polynomial.X + 720 := by
  rw [coloredSuperdiagPoly_succ, coloredSuperdiagPoly_five]; push_cast; ring

/-! ### 2. Coefficient Array $T(m, k)$ and Polynomial Expansion -/

/-- Explicit Stirling--binomial alternating sum defining the coefficient array $T(m, k)$ of the
polynomials $Q_m(x)$. -/
def coloredSuperdiagPolyCoeff (m : ℕ) (k : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1),
    (subsetBinom (i : ℤ) ((m : ℤ) - k) : ℤ) *
      ((m + 1).stirlingFirst (m + 1 - i) : ℤ) *
      (((m : ℤ) + (i : ℤ) + k).negOnePow : ℤ)

/-- Definitional unfolding of `coloredSuperdiagPolyCoeff`. -/
theorem coloredSuperdiagPolyCoeff_def (m : ℕ) (k : ℤ) :
    coloredSuperdiagPolyCoeff m k =
      ∑ i ∈ Finset.range (m + 1),
        (subsetBinom (i : ℤ) ((m : ℤ) - k) : ℤ) *
          ((m + 1).stirlingFirst (m + 1 - i) : ℤ) *
          (((m : ℤ) + (i : ℤ) + k).negOnePow : ℤ) :=
  rfl

/-- For `k ≤ m`, `coloredSuperdiagPolyCoeff m (k : ℤ)` reduces to the natural-number binomial and
integer-power formula. -/
theorem coloredSuperdiagPolyCoeff_natCast_of_le {m k : ℕ} (hkm : k ≤ m) :
    coloredSuperdiagPolyCoeff m (k : ℤ) =
      ∑ i ∈ Finset.range (m + 1),
        (i.choose (m - k) : ℤ) *
          ((m + 1).stirlingFirst (m + 1 - i) : ℤ) *
          (-1 : ℤ) ^ (m + i + k) := by
  rw [coloredSuperdiagPolyCoeff_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) := by omega
  have hadd : (m : ℤ) + (i : ℤ) + (k : ℤ) = ((m + i + k : ℕ) : ℤ) := by omega
  rw [hsub, subsetBinom_natCast, hadd, Int.coe_negOnePow_natCast]

/-- For negative `k`, `coloredSuperdiagPolyCoeff m k` vanishes. -/
theorem coloredSuperdiagPolyCoeff_of_neg (m : ℕ) {k : ℤ} (hk : k < 0) :
    coloredSuperdiagPolyCoeff m k = 0 := by
  rw [coloredSuperdiagPolyCoeff_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [subsetBinom_of_lt (by omega : (i : ℤ) < (m : ℤ) - k), Nat.cast_zero, zero_mul, zero_mul]

/-- For `(m : ℤ) < k`, `coloredSuperdiagPolyCoeff m k` vanishes. -/
theorem coloredSuperdiagPolyCoeff_of_gt {m : ℕ} {k : ℤ} (hk : (m : ℤ) < k) :
    coloredSuperdiagPolyCoeff m k = 0 := by
  rw [coloredSuperdiagPolyCoeff_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [subsetBinom_of_neg_right (i : ℤ) (by omega : (m : ℤ) - k < 0), Nat.cast_zero, zero_mul,
    zero_mul]

/-- Base value $T(0, 0) = 1$. -/
@[simp]
theorem coloredSuperdiagPolyCoeff_zero_zero : coloredSuperdiagPolyCoeff 0 0 = 1 := by
  rw [coloredSuperdiagPolyCoeff_def, Finset.sum_range_one]; decide

/-- Initial value $T(1, 0) = 1$. -/
theorem coloredSuperdiagPolyCoeff_one_zero : coloredSuperdiagPolyCoeff 1 0 = 1 := by
  rw [coloredSuperdiagPolyCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]; decide

/-- Initial value $T(1, 1) = 0$. -/
theorem coloredSuperdiagPolyCoeff_one_one : coloredSuperdiagPolyCoeff 1 1 = 0 := by
  rw [coloredSuperdiagPolyCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]; decide

private lemma subsetBinom_natCast_succ_left (i : ℕ) (r : ℤ) :
    (subsetBinom ((i + 1 : ℕ) : ℤ) r : ℤ) =
      (subsetBinom (i : ℤ) r : ℤ) + (subsetBinom (i : ℤ) (r - 1) : ℤ) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [subsetBinom_of_neg_right _ hr, subsetBinom_of_neg_right _ hr,
      subsetBinom_of_neg_right _ (by omega : r - 1 < 0)]; norm_num
  · rw [subsetBinom_of_neg_right (i : ℤ) (by omega : (0 : ℤ) - 1 < 0),
      show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, subsetBinom_natCast, subsetBinom_natCast]; simp
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, r = ((j + 1 : ℕ) : ℤ) := ⟨(r - 1).toNat, by omega⟩
    rw [hj, subsetBinom_natCast, subsetBinom_natCast,
      show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, subsetBinom_natCast,
      Nat.choose_succ_succ, add_comm]
    push_cast; rfl

/-- Recurrence $T(m + 1, k) = (m + 1) T(m, k) - m T(m, k - 1)$ for all $m \in \mathbb{N}$ and
$k \in \mathbb{Z}$. -/
theorem coloredSuperdiagPolyCoeff_succ (m : ℕ) (k : ℤ) :
    coloredSuperdiagPolyCoeff (m + 1) k =
      ((m + 1 : ℕ) : ℤ) * coloredSuperdiagPolyCoeff m k -
        (m : ℤ) * coloredSuperdiagPolyCoeff m (k - 1) := by
  rw [coloredSuperdiagPolyCoeff_def]
  have htwo : (Int.negOnePow 2 : ℤ) = 1 := rfl
  have hsplit :
      ∑ i ∈ Finset.range (m + 2),
          (subsetBinom (i : ℤ) (((m + 1 : ℕ) : ℤ) - k) : ℤ) *
            (((m + 1) + 1).stirlingFirst (((m + 1) + 1) - i) : ℤ) *
            ((((m + 1 : ℕ) : ℤ) + (i : ℤ) + k).negOnePow : ℤ) =
        (∑ i ∈ Finset.range (m + 2),
          (subsetBinom (i : ℤ) ((m : ℤ) + 1 - k) : ℤ) *
            (((m + 1 : ℕ) : ℤ) * ((m + 1).stirlingFirst (m + 2 - i) : ℤ)) *
            (((m : ℤ) + 1 + (i : ℤ) + k).negOnePow : ℤ)) +
        (∑ i ∈ Finset.range (m + 2),
          (subsetBinom (i : ℤ) ((m : ℤ) + 1 - k) : ℤ) *
            ((m + 1).stirlingFirst (m + 1 - i) : ℤ) *
            (((m : ℤ) + 1 + (i : ℤ) + k).negOnePow : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show m + 1 + 1 - i = (m + 1 - i) + 1 by omega, Nat.stirlingFirst_succ_succ]
    push_cast; ring
  have hs1 :
      ∑ i ∈ Finset.range (m + 2),
          (subsetBinom (i : ℤ) ((m : ℤ) + 1 - k) : ℤ) *
            (((m + 1 : ℕ) : ℤ) * ((m + 1).stirlingFirst (m + 2 - i) : ℤ)) *
            (((m : ℤ) + 1 + (i : ℤ) + k).negOnePow : ℤ) =
        ((m + 1 : ℕ) : ℤ) * coloredSuperdiagPolyCoeff m k -
          ((m + 1 : ℕ) : ℤ) * coloredSuperdiagPolyCoeff m (k - 1) := by
    rw [Finset.sum_range_succ' _ (m + 1)]
    have h0 :
        (subsetBinom ((0 : ℕ) : ℤ) ((m : ℤ) + 1 - k) : ℤ) *
            (((m + 1 : ℕ) : ℤ) * ((m + 1).stirlingFirst (m + 2 - 0) : ℤ)) *
            (((m : ℤ) + 1 + ((0 : ℕ) : ℤ) + k).negOnePow : ℤ) = 0 := by
      simp [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (m + 1))]
    rw [h0, add_zero]
    have hcongr :
        (∑ i ∈ Finset.range (m + 1),
          (subsetBinom ((i + 1 : ℕ) : ℤ) ((m : ℤ) + 1 - k) : ℤ) *
            (((m + 1 : ℕ) : ℤ) * ((m + 1).stirlingFirst (m + 2 - (i + 1)) : ℤ)) *
            (((m : ℤ) + 1 + ((i + 1 : ℕ) : ℤ) + k).negOnePow : ℤ)) =
          ∑ i ∈ Finset.range (m + 1),
            (((m + 1 : ℕ) : ℤ) *
              ((subsetBinom (i : ℤ) ((m : ℤ) - k) : ℤ) *
                ((m + 1).stirlingFirst (m + 1 - i) : ℤ) *
                (((m : ℤ) + (i : ℤ) + k).negOnePow : ℤ)) -
             ((m + 1 : ℕ) : ℤ) *
              ((subsetBinom (i : ℤ) ((m : ℤ) - (k - 1)) : ℤ) *
                ((m + 1).stirlingFirst (m + 1 - i) : ℤ) *
                (((m : ℤ) + (i : ℤ) + (k - 1)).negOnePow : ℤ))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow1 : (((m : ℤ) + 1 + ((i + 1 : ℕ) : ℤ) + k).negOnePow : ℤ) =
          (((m : ℤ) + (i : ℤ) + k).negOnePow : ℤ) := by
        rw [show (m : ℤ) + 1 + ((i + 1 : ℕ) : ℤ) + k = ((m : ℤ) + (i : ℤ) + k) + 2 by
          push_cast; ring, Int.negOnePow_add, Units.val_mul, htwo, mul_one]
      have hpow2 : (((m : ℤ) + (i : ℤ) + k).negOnePow : ℤ) =
          -(((m : ℤ) + (i : ℤ) + (k - 1)).negOnePow : ℤ) := by
        rw [show (m : ℤ) + (i : ℤ) + k = ((m : ℤ) + (i : ℤ) + (k - 1)) + 1 by ring,
          Int.negOnePow_succ]; simp
      rw [subsetBinom_natCast_succ_left i ((m : ℤ) + 1 - k),
        show m + 2 - (i + 1) = m + 1 - i by omega, hpow1,
        show (m : ℤ) + 1 - k - 1 = (m : ℤ) - k by ring,
        show (m : ℤ) + 1 - k = (m : ℤ) - (k - 1) by ring, hpow2]; ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      coloredSuperdiagPolyCoeff_def, coloredSuperdiagPolyCoeff_def]
  have hs2 :
      ∑ i ∈ Finset.range (m + 2),
          (subsetBinom (i : ℤ) ((m : ℤ) + 1 - k) : ℤ) *
            ((m + 1).stirlingFirst (m + 1 - i) : ℤ) *
            (((m : ℤ) + 1 + (i : ℤ) + k).negOnePow : ℤ) =
        coloredSuperdiagPolyCoeff m (k - 1) := by
    rw [Finset.sum_range_succ]
    have htop :
        (subsetBinom ((m + 1 : ℕ) : ℤ) ((m : ℤ) + 1 - k) : ℤ) *
            ((m + 1).stirlingFirst (m + 1 - (m + 1)) : ℤ) *
            (((m : ℤ) + 1 + ((m + 1 : ℕ) : ℤ) + k).negOnePow : ℤ) = 0 := by
      simp [Nat.stirlingFirst_succ_zero]
    rw [htop, add_zero, coloredSuperdiagPolyCoeff_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : (((m : ℤ) + 1 + (i : ℤ) + k).negOnePow : ℤ) =
        (((m : ℤ) + (i : ℤ) + (k - 1)).negOnePow : ℤ) := by
      rw [show (m : ℤ) + 1 + (i : ℤ) + k = ((m : ℤ) + (i : ℤ) + (k - 1)) + 2 by ring,
        Int.negOnePow_add, Units.val_mul, htwo, mul_one]
    rw [show (m : ℤ) + 1 - k = (m : ℤ) - (k - 1) by ring, hpow]
  rw [show m + 1 + 1 = m + 2 by rfl] at hsplit
  rw [hsplit, hs1, hs2]; push_cast; ring

/-- The $k$-th coefficient of $Q_m(x)$ equals `coloredSuperdiagPolyCoeff m (k : ℤ)`. -/
theorem coeff_coloredSuperdiagPoly (m k : ℕ) :
    (coloredSuperdiagPoly m).coeff k = coloredSuperdiagPolyCoeff m (k : ℤ) := by
  induction m generalizing k with
  | zero =>
    rw [coloredSuperdiagPoly_zero]
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_one, ite_eq_right (by omega),
        coloredSuperdiagPolyCoeff_of_gt (by omega : (0 : ℤ) < ((k + 1 : ℕ) : ℤ))]
  | succ m ih =>
    rw [coloredSuperdiagPoly_succ, mul_sub, Polynomial.coeff_sub]
    have hmul_c :
        (coloredSuperdiagPoly m * (m + 1 : Polynomial ℤ)).coeff k =
          ((m + 1 : ℕ) : ℤ) * (coloredSuperdiagPoly m).coeff k := by
      rw [show (m + 1 : Polynomial ℤ) = Polynomial.C ((m + 1 : ℕ) : ℤ) by simp,
        mul_comm, Polynomial.coeff_C_mul]
    rw [hmul_c, ← mul_assoc (coloredSuperdiagPoly m) (m : Polynomial ℤ)]
    rcases k with _ | k'
    · rw [Polynomial.coeff_mul_X_zero, ih 0, coloredSuperdiagPolyCoeff_succ,
        coloredSuperdiagPolyCoeff_of_neg m (by omega : ((0 : ℕ) : ℤ) - 1 < 0),
        mul_zero, sub_zero, Nat.cast_zero]
    · rw [Polynomial.coeff_mul_X, show (m : Polynomial ℤ) = Polynomial.C (m : ℤ) by rfl,
        mul_comm (coloredSuperdiagPoly m), Polynomial.coeff_C_mul, ih (k' + 1), ih k',
        coloredSuperdiagPolyCoeff_succ]
      push_cast
      rw [add_sub_cancel_right]

/-- Expansion of $Q_m(x)$ in the monomial basis:
$Q_m(x) = \sum_{k=0}^m T(m, k) x^k$. -/
theorem coloredSuperdiagPoly_eq_sum (m : ℕ) :
    coloredSuperdiagPoly m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (coloredSuperdiagPolyCoeff m (k : ℤ)) * Polynomial.X ^ k := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · exact coeff_coloredSuperdiagPoly m k
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_coloredSuperdiagPoly_le m) (by omega))

/-- Concrete illustrative witness: $(3_2, 2_1, 5_3, 5_2, 6_6)$ as an element of
`NColorComposition 21`. -/
def coloredSuperdiagExample21 : NColorComposition 21 :=
  let c : Composition 21 := ⟨[3, 2, 5, 5, 6], by decide, rfl⟩
  ⟨c, fun i ↦ ⟨![1, 0, 2, 1, 5] (Fin.cast (by decide) i), by
    fin_cases i <;> decide⟩⟩

/-- The colored composition `(3_2, 2_1, 5_3, 5_2, 6_6)` of `21` is superdiagonal. -/
theorem coloredSuperdiagExample21_isSuperdiagonal : coloredSuperdiagExample21.IsSuperdiagonal := by
  rw [NColorComposition.isSuperdiagonal_iff, isSuperdiagonal_iff_blocks_getElem]
  decide

end Papers.arxiv_2101_07733
