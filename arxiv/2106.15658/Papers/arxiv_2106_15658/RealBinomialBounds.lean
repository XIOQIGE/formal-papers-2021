module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Brustenga i Moncusí, Shreedevi K.
   Masuti, "The Waring rank of binary binomial forms", arXiv:2106.15658,
   https://arxiv.org/abs/2106.15658, DOI: https://doi.org/10.2140/pjm.2021.313.327. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15658.HyperbolicRealRank

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Real Binomial Coefficient Orbits, Apolar Upper Bounds, and Hyperbolic Examples

Coefficient-dependence classification for real binary binomial forms, direct square-free real
apolar upper bounds, and hyperbolic real Waring rank evaluations under standard Lean axioms:
1. **Real binomial coefficient orbits (`\label{Prop:RealBinomial}`)**:
   - `realBinomial_waringRank_odd`: for odd `α`, the real Waring rank of
     `binaryBinomial ℝ a b r s α` is independent of the nonzero coefficients `a, b`.
   - `realBinomial_waringRank_even_pos`, `realBinomial_waringRank_even_neg`,
     `realBinomial_waringRank_even`: for even `α ≥ 1`, there are at most two orbits, determined by
     the sign of `a * b`.
2. **Equal real rank remark**: `realWaringRank_even_pow_add_eq_two` and
   `realWaringRank_even_pow_sub_eq_two` show `rk_ℝ(x^{2k} ± y^{2k}) = 2` for all `k ≥ 1`.
3. **Unconditional real apolar upper bounds**:
   - `realWaringRank_Y_pow_mul_X_sq_add_Y_sq_le`: `rk_ℝ(y^k (x^2 + y^2)) ≤ k + 1` for `k ≥ 1`.
   - `realWaringRank_monomial_mul_X_sq_add_Y_sq_lt`: `rk_ℝ(x^r y^s (x^2 + y^2)) < r + s + 2` for
     `r + s ≥ 1`.
4. **Hyperbolic real rank examples (`\label{exm:real-vs-complex-1st}` through
   `\label{exm:real-vs-complex-4th}`)**:
   - `realWaringRank_exm1`, `realWaringRank_exm2_sub`, `realWaringRank_exm3_sub`,
     `realWaringRank_exm4_sub`, and `realWaringRank_exm4_add_le`.

## Main declarations

- `Papers.arxiv_2106_15658.realBinomial_waringRank_odd`
- `Papers.arxiv_2106_15658.realBinomial_waringRank_even_pos`
- `Papers.arxiv_2106_15658.realBinomial_waringRank_even_neg`
- `Papers.arxiv_2106_15658.realBinomial_waringRank_even`
- `Papers.arxiv_2106_15658.realWaringRank_even_pow_add_eq_two`
- `Papers.arxiv_2106_15658.realWaringRank_even_pow_sub_eq_two`
- `Papers.arxiv_2106_15658.realWaringRank_Y_pow_mul_X_sq_add_Y_sq_le`
- `Papers.arxiv_2106_15658.realWaringRank_monomial_mul_X_sq_add_Y_sq_lt`
- `Papers.arxiv_2106_15658.realWaringRank_exm1`
- `Papers.arxiv_2106_15658.realWaringRank_exm2_sub`
- `Papers.arxiv_2106_15658.realWaringRank_exm3_sub`
- `Papers.arxiv_2106_15658.realWaringRank_exm4_sub`
- `Papers.arxiv_2106_15658.realWaringRank_exm4_add_le`

## Source correspondence

- Proposition 3.3 (`Prop:RealBinomial`): `realBinomial_waringRank_odd`,
  `realBinomial_waringRank_even_pos`, `realBinomial_waringRank_even_neg`,
  `realBinomial_waringRank_even`.
- Remark following Proposition 3.3 (`Prop:RealBinomial`): `realWaringRank_even_pow_add_eq_two`,
  `realWaringRank_even_pow_sub_eq_two`.
- Example 3.3 (`exm:real-vs-complex-1st`): `realWaringRank_exm1`.
- Example 3.4 (`exm:real-vs-complex-2nd`): `realWaringRank_exm2_sub`.
- Example 3.6 (`exm:real-vs-complex-3rd`): `realWaringRank_exm3_sub`,
  `realWaringRank_monomial_mul_X_sq_add_Y_sq_lt`.
- Example 3.5 (`exm:real-vs-complex-4th`): `realWaringRank_exm4_sub`, `realWaringRank_exm4_add_le`,
  `realWaringRank_Y_pow_mul_X_sq_add_Y_sq_le`.
-/

public section

namespace Papers.arxiv_2106_15658

open MvPolynomial

/-! ### 1. Real Binomial Coefficient Orbits -/

section RealBinomialOrbits

private lemma realBinomial_waringRank_of_pow_eq {a b σ t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0)
    {r s α : ℕ} (htpow : σ * t ^ α = b / a) :
    MvPolynomial.waringRank (binaryBinomial ℝ a b r s α) (r + s + α) =
      MvPolynomial.waringRank (binaryBinomial ℝ 1 σ r s α) (r + s + α) := by
  have hscale :
      C (a / t ^ r) *
          aeval (![C t * X 0, C (1 : ℝ) * X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ)
            (binaryBinomial ℝ 1 σ r s α) =
        binaryBinomial ℝ a b r s α := by
    simp only [binaryBinomial_def, binaryMonomial_def, map_add, map_mul, map_pow, aeval_C,
      MvPolynomial.algebraMap_eq, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_one,
      one_mul, mul_pow, pow_add]
    have htr : t ^ r ≠ 0 := pow_ne_zero r ht
    have hc1 : C (a / t ^ r) * C t ^ r = (C a : MvPolynomial (Fin 2) ℝ) := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ a htr]
    have hc2 : C (a / t ^ r) * (C σ * (C t ^ r * C t ^ α)) = (C b : MvPolynomial (Fin 2) ℝ) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      have hmul : a * (σ * t ^ α) = b := by rw [htpow, mul_div_cancel₀ b ha]
      field_simp [htr]
      linear_combination hmul
    linear_combination
      (X 0 ^ r * (X 1 ^ s * X 1 ^ α)) * hc1 + (X 0 ^ r * X 0 ^ α * X 1 ^ s) * hc2
  have hca : a / t ^ r ≠ 0 := div_ne_zero ha (pow_ne_zero r ht)
  rw [← hscale, waringRank_smul hca, waringRank_scale_vars ht one_ne_zero]

private lemma exists_pos_pow_eq {c : ℝ} (hc : 0 < c) {α : ℕ} (hα : 1 ≤ α) :
    ∃ t : ℝ, 0 < t ∧ t ^ α = c := by
  refine ⟨c ^ ((α : ℝ)⁻¹), Real.rpow_pos_of_pos hc _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- **Proposition (`\label{Prop:RealBinomial}`, odd exponent)**: when `α` is odd, the real Waring
rank of `binaryBinomial ℝ a b r s α` does not depend on the nonzero coefficients `a, b`. -/
theorem realBinomial_waringRank_odd {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {r s α : ℕ}
    (hα : Odd α) :
    MvPolynomial.waringRank (binaryBinomial ℝ a b r s α) (r + s + α) =
      MvPolynomial.waringRank (binaryBinomial ℝ 1 1 r s α) (r + s + α) := by
  have hα1 : 1 ≤ α := by obtain ⟨k, rfl⟩ := hα; omega
  rcases lt_or_gt_of_ne (div_ne_zero hb ha) with hlt | hgt
  · obtain ⟨t, ht_pos, ht_pow⟩ := exists_pos_pow_eq (neg_pos.mpr hlt) hα1
    refine realBinomial_waringRank_of_pow_eq ha (neg_ne_zero.mpr ht_pos.ne') ?_
    rw [one_mul, hα.neg_pow, ht_pow, neg_neg]
  · obtain ⟨t, ht_pos, ht_pow⟩ := exists_pos_pow_eq hgt hα1
    exact realBinomial_waringRank_of_pow_eq ha ht_pos.ne' (by rw [one_mul, ht_pow])

/-- **Proposition (`\label{Prop:RealBinomial}`, `a * b > 0` orbit)**: for any `α ≥ 1` (in
particular, even `α ≥ 1`) and `a * b > 0`, `binaryBinomial ℝ a b r s α` has the same real Waring
rank as `binaryBinomial ℝ 1 1 r s α`. -/
theorem realBinomial_waringRank_even_pos {a b : ℝ} (hab : 0 < a * b) {r s α : ℕ}
    (hα : 1 ≤ α) :
    MvPolynomial.waringRank (binaryBinomial ℝ a b r s α) (r + s + α) =
      MvPolynomial.waringRank (binaryBinomial ℝ 1 1 r s α) (r + s + α) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  have hdiv : 0 < b / a := by
    rw [show b / a = (a * b) / a ^ 2 by field_simp [ha]]
    exact div_pos hab (sq_pos_of_ne_zero ha)
  obtain ⟨t, ht_pos, ht_pow⟩ := exists_pos_pow_eq hdiv hα
  exact realBinomial_waringRank_of_pow_eq ha ht_pos.ne' (by rw [one_mul, ht_pow])

/-- **Proposition (`\label{Prop:RealBinomial}`, `a * b < 0` orbit)**: for any `α ≥ 1` (in
particular, even `α ≥ 1`) and `a * b < 0`, `binaryBinomial ℝ a b r s α` has the same real Waring
rank as `binaryBinomial ℝ 1 (-1) r s α`. -/
theorem realBinomial_waringRank_even_neg {a b : ℝ} (hab : a * b < 0) {r s α : ℕ}
    (hα : 1 ≤ α) :
    MvPolynomial.waringRank (binaryBinomial ℝ a b r s α) (r + s + α) =
      MvPolynomial.waringRank (binaryBinomial ℝ 1 (-1) r s α) (r + s + α) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne
  have hdiv : 0 < -(b / a) := by
    rw [show -(b / a) = -(a * b) / a ^ 2 by field_simp [ha]]
    exact div_pos (neg_pos.mpr hab) (sq_pos_of_ne_zero ha)
  obtain ⟨t, ht_pos, ht_pow⟩ := exists_pos_pow_eq hdiv hα
  exact realBinomial_waringRank_of_pow_eq ha ht_pos.ne' (by rw [neg_one_mul, ht_pow, neg_neg])

/-- **Proposition (`\label{Prop:RealBinomial}`, at most two orbits)**: for any `α ≥ 1` (in
particular, even `α ≥ 1`) and `a, b ≠ 0`, the real Waring rank of `binaryBinomial ℝ a b r s α`
takes one of at most two values, matching either `binaryBinomial ℝ 1 1 r s α` or
`binaryBinomial ℝ 1 (-1) r s α`. -/
theorem realBinomial_waringRank_even {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {r s α : ℕ}
    (hα : 1 ≤ α) :
    MvPolynomial.waringRank (binaryBinomial ℝ a b r s α) (r + s + α) =
        MvPolynomial.waringRank (binaryBinomial ℝ 1 1 r s α) (r + s + α) ∨
      MvPolynomial.waringRank (binaryBinomial ℝ a b r s α) (r + s + α) =
        MvPolynomial.waringRank (binaryBinomial ℝ 1 (-1) r s α) (r + s + α) := by
  rcases lt_or_gt_of_ne (mul_ne_zero ha hb) with hneg | hpos
  · exact Or.inr (realBinomial_waringRank_even_neg hneg hα)
  · exact Or.inl (realBinomial_waringRank_even_pos hpos hα)

end RealBinomialOrbits

/-! ### 2. Real Waring Rank of `x^{2k} ± y^{2k}` -/

section EvenPowerSumDiff

private lemma waringRank_X_pow_add_C_mul_Y_pow_eq_two {K : Type*} [Field K] [CharZero K]
    {σ : K} (hσ : σ ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    MvPolynomial.waringRank (X 0 ^ d + C σ * X 1 ^ d : MvPolynomial (Fin 2) K) d = 2 := by
  let F : MvPolynomial (Fin 2) K := X 0 ^ d + C σ * X 1 ^ d
  have hF_hom : F.IsHomogeneous d :=
    (isHomogeneous_X_pow (R := K) (0 : Fin 2) d).add <| by
      simpa using (isHomogeneous_C (σ := Fin 2) σ).mul
        (isHomogeneous_X_pow (R := K) (1 : Fin 2) d)
  refine le_antisymm ?_ ?_
  · refine waringRank_le_of_hasWaringDecomp ?_
    rw [hasWaringDecomp_def]
    refine ⟨![1, σ], ![ ![1, 0], ![0, 1] ], ?_, ?_⟩
    · intro i; fin_cases i
      · exact fun h0 ↦ one_ne_zero (congrFun h0 0)
      · exact fun h0 ↦ one_ne_zero (congrFun h0 1)
    · rw [Fin.sum_univ_two]
      simp [linearForm_def, Fin.sum_univ_two]
  · rw [le_waringRank_iff hF_hom]
    intro r hr
    by_contra hlt
    rw [hasWaringDecomp_def] at hr
    obtain ⟨α, v, hv, hdecomp⟩ := hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hdecomp
      have hev := congrArg (eval (![1, 0] : Fin 2 → K)) hdecomp
      simp [F, zero_pow (by omega : d ≠ 0)] at hev
    · rw [Fin.sum_univ_one] at hdecomp
      have hev0 := congrArg (eval (![1, 0] : Fin 2 → K)) hdecomp
      simp only [F, map_add, map_mul, map_pow, eval_X, eval_C, eval_linearForm, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, zero_pow (by omega : d ≠ 0),
        mul_zero, add_zero, mul_one] at hev0
      have hev1 := congrArg (eval (![0, 1] : Fin 2 → K)) hdecomp
      simp only [F, map_add, map_mul, map_pow, eval_X, eval_C, eval_linearForm, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, zero_pow (by omega : d ≠ 0),
        mul_zero, zero_add, mul_one] at hev1
      have hα0 : α 0 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [hev0, h0, zero_mul])
      have hv0 : v 0 0 ≠ 0 := fun h0 ↦
        one_ne_zero (by rw [hev0, h0, zero_pow (by omega : d ≠ 0), mul_zero])
      have hv1 : v 0 1 ≠ 0 := fun h0 ↦
        hσ (by rw [hev1, h0, zero_pow (by omega : d ≠ 0), mul_zero])
      have hdiff_F : diffOp (binaryMonomial K 1 1) F = 0 := by
        have hF_eq : F = binaryMonomial K d 0 + C σ * binaryMonomial K 0 d := by
          simp [F, binaryMonomial_def]
        rw [hF_eq, map_add, ← smul_eq_C_mul, map_smul, diffOp_binaryMonomial,
          diffOp_binaryMonomial]
        simp
      have hdiff_rhs : diffOp (binaryMonomial K 1 1) (C (α 0) * linearForm (v 0) ^ d) =
          C (α 0 * ((d.descFactorial 2 : ℕ) : K) * (v 0 0 * v 0 1)) *
            linearForm (v 0) ^ (d - 2) := by
        rw [← smul_eq_C_mul, map_smul, diffOp_linearForm_pow (v 0)
          (isHomogeneous_binaryMonomial K 1 1) hd, smul_eq_C_mul, eval_binaryMonomial]
        simp only [pow_one, map_mul]
        ring
      rw [hdecomp, hdiff_rhs] at hdiff_F
      have hdesc : d.descFactorial 2 ≠ 0 := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one]
        exact mul_ne_zero (by omega) (by omega)
      have hc_ne : α 0 * ((d.descFactorial 2 : ℕ) : K) * (v 0 0 * v 0 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hα0 (Nat.cast_ne_zero.mpr hdesc)) (mul_ne_zero hv0 hv1)
      have hlin_ne : linearForm (v 0) ≠ 0 := mt linearForm_eq_zero_iff.mp (hv 0)
      exact mul_ne_zero (C_ne_zero.mpr hc_ne) (pow_ne_zero (d - 2) hlin_ne) hdiff_F

/-- Remark following `\label{Prop:RealBinomial}`: for every `k ≥ 1`, the real Waring rank of
`x^{2k} + y^{2k}` is `2`. -/
theorem realWaringRank_even_pow_add_eq_two {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.waringRank (X 0 ^ (2 * k) + X 1 ^ (2 * k) : MvPolynomial (Fin 2) ℝ) (2 * k) =
      2 := by
  have h := waringRank_X_pow_add_C_mul_Y_pow_eq_two (K := ℝ) (σ := 1) one_ne_zero (d := 2 * k)
    (by omega)
  simpa using h

/-- Remark following `\label{Prop:RealBinomial}`: for every `k ≥ 1`, the real Waring rank of
`x^{2k} - y^{2k}` is `2`. -/
theorem realWaringRank_even_pow_sub_eq_two {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.waringRank (X 0 ^ (2 * k) - X 1 ^ (2 * k) : MvPolynomial (Fin 2) ℝ) (2 * k) =
      2 := by
  have h := waringRank_X_pow_add_C_mul_Y_pow_eq_two (K := ℝ) (σ := -1) (by norm_num) (d := 2 * k)
    (by omega)
  simpa [sub_eq_add_neg] using h

end EvenPowerSumDiff

/-! ### 3. Direct Real Split Square-Free Apolar Upper Bounds -/

section RealApolarUpperBounds

private lemma fallingFact_pred_self {n : ℕ} (hn : 1 ≤ n) :
    fallingFact n (n - 1) = n.factorial := by
  rw [fallingFact_def, Nat.descFactorial_eq_factorial_mul_choose]
  have hch : n.choose (n - 1) = n := by
    rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.choose_one_right]
  rw [hch, mul_comm, Nat.mul_factorial_pred (by omega)]

private lemma prod_X0_sub_splits_real {d : ℕ} (t : Fin d → ℝ) :
    splitsIntoLinearFactors (∏ i : Fin d, (X 0 - C (t i) * X 1)) d := by
  rw [splitsIntoLinearFactors_iff]
  refine ⟨1, fun i ↦ ![1, -t i], one_ne_zero, fun i h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
  rw [map_one, one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]

private lemma prod_X0_sub_squarefree_real {d : ℕ} {t : Fin d → ℝ} (ht : Function.Injective t) :
    Squarefree (∏ i : Fin d, (X 0 - C (t i) * X 1) : MvPolynomial (Fin 2) ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have h0_prime : Prime (X 0 - C (t 0) * X 1 : MvPolynomial (Fin 2) ℝ) := by
      have hlin : X 0 - C (t 0) * X 1 = linearForm ![1, -t 0] := by
        simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]
      rw [hlin]
      exact (linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 0))).prime
    have hcop : IsRelPrime (X 0 - C (t 0) * X 1 : MvPolynomial (Fin 2) ℝ)
        (∏ i : Fin d, (X 0 - C (t i.succ) * X 1)) := by
      refine h0_prime.irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_
      obtain ⟨j, _, hj⟩ := h0_prime.exists_mem_finset_dvd hdvd
      obtain ⟨q, hq⟩ := hj
      have hev := congrArg (eval ![t 0, 1]) hq
      simp only [map_sub, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, sub_self, zero_mul] at hev
      exact Fin.succ_ne_zero j (ht (sub_eq_zero.mp hev)).symm
    exact squarefree_mul_of_isRelPrime hcop h0_prime.squarefree
      (ih (ht.comp (Fin.succ_injective d)))

private lemma prod_X1_sub_splits_real {d : ℕ} (u : Fin d → ℝ) :
    splitsIntoLinearFactors (∏ i : Fin d, (X 1 - C (u i) * X 0)) d := by
  rw [splitsIntoLinearFactors_iff]
  refine ⟨1, fun i ↦ ![-u i, 1], one_ne_zero, fun i h0 ↦ one_ne_zero (congrFun h0 1), ?_⟩
  rw [map_one, one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

private lemma prod_X1_sub_squarefree_real {d : ℕ} {u : Fin d → ℝ} (hu : Function.Injective u) :
    Squarefree (∏ i : Fin d, (X 1 - C (u i) * X 0) : MvPolynomial (Fin 2) ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have h0_prime : Prime (X 1 - C (u 0) * X 0 : MvPolynomial (Fin 2) ℝ) := by
      have hlin : X 1 - C (u 0) * X 0 = linearForm ![-u 0, 1] := by
        simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg, add_comm]
      rw [hlin]
      exact (linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 1))).prime
    have hcop : IsRelPrime (X 1 - C (u 0) * X 0 : MvPolynomial (Fin 2) ℝ)
        (∏ i : Fin d, (X 1 - C (u i.succ) * X 0)) := by
      refine h0_prime.irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_
      obtain ⟨j, _, hj⟩ := h0_prime.exists_mem_finset_dvd hdvd
      obtain ⟨q, hq⟩ := hj
      have hev := congrArg (eval ![1, u 0]) hq
      simp only [map_sub, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, sub_self, zero_mul] at hev
      exact Fin.succ_ne_zero j (hu (sub_eq_zero.mp hev)).symm
    exact squarefree_mul_of_isRelPrime hcop h0_prime.squarefree
      (ih (hu.comp (Fin.succ_injective d)))

private lemma prod_one_sub_C_mul_X_props {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    let p : Polynomial ℝ := ∏ i ∈ s, (1 - Polynomial.C (u i) * Polynomial.X)
    p.natDegree ≤ s.card ∧
      p.coeff 0 = 1 ∧
      p.coeff 1 = -∑ i ∈ s, u i ∧
      2 * p.coeff 2 = (∑ i ∈ s, u i) ^ 2 - ∑ i ∈ s, u i ^ 2 ∧
      (∏ i ∈ s, (X 1 - C (u i) * X 0) : MvPolynomial (Fin 2) ℝ) =
        ∑ m ∈ Finset.range (s.card + 1), C (p.coeff m) * binaryMonomial ℝ m (s.card - m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, by simp [Polynomial.coeff_one], by simp [Polynomial.coeff_one], ?_⟩
    simp
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    obtain ⟨hdeg, hc0, hc1, hc2, hexp⟩ := ih
    set q : Polynomial ℝ := ∏ i ∈ s, (1 - Polynomial.C (u i) * Polynomial.X)
    set p : Polynomial ℝ := ∏ i ∈ insert a s, (1 - Polynomial.C (u i) * Polynomial.X)
    have hp_eq : p = (1 - Polynomial.C (u a) * Polynomial.X) * q := Finset.prod_insert ha
    have hcoeff0 : p.coeff 0 = q.coeff 0 := by
      rw [hp_eq, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]
    have hcoeff_succ : ∀ m : ℕ, p.coeff (m + 1) = q.coeff (m + 1) - u a * q.coeff m := fun m ↦ by
      rw [hp_eq, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    have hdeg1 : (1 - Polynomial.C (u a) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have hp_deg : p.natDegree ≤ (insert a s).card := by
      rw [hp_eq, Finset.card_insert_of_notMem ha]
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg1 hdeg |> fun h ↦ by omega)
    have hp0 : p.coeff 0 = 1 := by rw [hcoeff0, hc0]
    have hp1 : p.coeff 1 = -∑ i ∈ insert a s, u i := by
      rw [hcoeff_succ 0, hc1, hc0, Finset.sum_insert ha]; ring
    have hp2 : 2 * p.coeff 2 = (∑ i ∈ insert a s, u i) ^ 2 - ∑ i ∈ insert a s, u i ^ 2 := by
      rw [hcoeff_succ 1, Finset.sum_insert ha, Finset.sum_insert ha]
      linear_combination hc2 - 2 * u a * hc1
    refine ⟨hp_deg, hp0, hp1, hp2, ?_⟩
    rw [Finset.prod_insert ha, hexp, Finset.card_insert_of_notMem ha]
    set n := s.card
    have hq_top : q.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hmul_sum :
        (X 1 - C (u a) * X 0) *
            ∑ m ∈ Finset.range (n + 1), C (q.coeff m) * binaryMonomial ℝ m (n - m) =
          (∑ m ∈ Finset.range (n + 1), C (q.coeff m) * binaryMonomial ℝ m (n + 1 - m)) -
            ∑ m ∈ Finset.range (n + 1),
              C (u a * q.coeff m) * binaryMonomial ℝ (m + 1) (n - m) := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [binaryMonomial_def, binaryMonomial_def, show n + 1 - m = (n - m) + 1 by omega,
          pow_succ]
        ring
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [binaryMonomial_def, binaryMonomial_def, map_mul, pow_succ]
        ring
    rw [hmul_sum, Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right, hcoeff0, hcoeff_succ, hq_top,
      zero_sub, map_sub, map_neg, sub_mul, neg_mul, Finset.sum_sub_distrib]
    ring

/-- Unconditional real apolar upper bound: for every `k ≥ 1`,
`MvPolynomial.waringRank (X 1 ^ k * (X 0 ^ 2 + X 1 ^ 2)) (k + 2) ≤ k + 1`. -/
theorem realWaringRank_Y_pow_mul_X_sq_add_Y_sq_le {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.waringRank (X 1 ^ k * (X 0 ^ 2 + X 1 ^ 2) : MvPolynomial (Fin 2) ℝ) (k + 2) ≤
      k + 1 := by
  let F : MvPolynomial (Fin 2) ℝ := X 1 ^ k * (X 0 ^ 2 + X 1 ^ 2)
  have hF_eq : F = binaryMonomial ℝ 2 k + binaryMonomial ℝ 0 (k + 2) := by
    simp only [F, binaryMonomial_def, pow_add]; ring
  have hF_hom : F.IsHomogeneous (k + 2) := by
    rw [hF_eq]
    refine IsHomogeneous.add ?_ ?_
    · convert isHomogeneous_binaryMonomial ℝ 2 k using 1; omega
    · simpa using isHomogeneous_binaryMonomial ℝ 0 (k + 2)
  let v : Fin (k + 1) → ℝ := fun i ↦ 2 * (i.1 : ℝ) - (k : ℝ)
  have hv_mono : StrictMono v := fun i j hij ↦ by
    dsimp only [v]
    have hlt : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
    linarith
  have hv_sum : ∑ i : Fin (k + 1), v i = 0 := by
    have hrev : ∀ i : Fin (k + 1), v (Fin.rev i) = -v i := fun i ↦ by
      dsimp only [v]
      have hval : (Fin.rev i).1 = k - i.1 := by simp [Fin.val_rev]
      have hcast : ((k - i.1 : ℕ) : ℝ) = (k : ℝ) - (i.1 : ℝ) := Nat.cast_sub (by omega)
      rw [hval, hcast]
      ring
    have heq : ∑ i : Fin (k + 1), v i = -∑ i : Fin (k + 1), v i := by
      calc ∑ i : Fin (k + 1), v i
          = ∑ i : Fin (k + 1), v (Fin.rev i) :=
            (Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)).symm
        _ = ∑ i : Fin (k + 1), (-v i) := Finset.sum_congr rfl fun i _ ↦ hrev i
        _ = -∑ i : Fin (k + 1), v i := Finset.sum_neg_distrib v
    linarith
  let S : ℝ := ∑ i : Fin (k + 1), v i ^ 2
  have hS_pos : 0 < S := by
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i)) ⟨0, Finset.mem_univ 0, ?_⟩
    have hv0 : v 0 = -(k : ℝ) := by simp [v]
    rw [hv0]
    exact sq_pos_of_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
  let c : ℝ := ((k + 1 : ℝ) * (k + 2 : ℝ)) / 2
  have hc_pos : 0 < c := by positivity
  let lam : ℝ := Real.sqrt (2 * c / S)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by linarith) hS_pos)
  have hlam_sq : lam ^ 2 = 2 * c / S := Real.sq_sqrt (div_pos (by linarith) hS_pos).le
  let u : Fin (k + 1) → ℝ := fun i ↦ lam * v i
  have hu_mono : StrictMono u := fun i j hij ↦ mul_lt_mul_of_pos_left (hv_mono hij) hlam_pos
  have hu_sum : ∑ i : Fin (k + 1), u i = 0 := by
    simp only [u, ← Finset.mul_sum, hv_sum, mul_zero]
  have hu_sq : ∑ i : Fin (k + 1), u i ^ 2 = (k + 1 : ℝ) * (k + 2 : ℝ) := by
    have h1 : ∑ i : Fin (k + 1), u i ^ 2 = lam ^ 2 * S := by
      simp only [u, mul_pow, ← Finset.mul_sum, S]
    rw [h1, hlam_sq, div_mul_cancel₀ _ hS_pos.ne']
    dsimp only [c]; ring
  let g : MvPolynomial (Fin 2) ℝ := ∏ i : Fin (k + 1), (X 1 - C (u i) * X 0)
  have hg_split : splitsIntoLinearFactors g (k + 1) := prod_X1_sub_splits_real u
  have hg_sq : Squarefree g := prod_X1_sub_squarefree_real hu_mono.injective
  have hg_in : g ∈ apolarIdeal F := by
    rw [mem_apolarIdeal_iff]
    obtain ⟨_, hp0, hp1, hp2, hexp⟩ :=
      prod_one_sub_C_mul_X_props (Finset.univ : Finset (Fin (k + 1))) u
    set p : Polynomial ℝ := ∏ i : Fin (k + 1), (1 - Polynomial.C (u i) * Polynomial.X)
    have hp1' : p.coeff 1 = 0 := by rw [hp1, hu_sum, neg_zero]
    have hp2' : 2 * p.coeff 2 = -((k + 1 : ℝ) * (k + 2 : ℝ)) := by
      rw [hp2, hu_sum, zero_pow two_ne_zero, zero_sub, hu_sq]
    have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := Fintype.card_fin (k + 1)
    rw [hcard] at hexp
    dsimp only [g]
    rw [hexp, hF_eq, map_sum, LinearMap.sum_apply]
    have hsum1 : ∑ m ∈ Finset.range (k + 2),
        diffOp (C (p.coeff m) * binaryMonomial ℝ m (k + 1 - m)) (binaryMonomial ℝ 2 k) =
        C (p.coeff 2 * (2 * (k.factorial : ℝ))) * X 1 := by
      rw [Finset.sum_eq_single 2]
      · rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial, smul_eq_C_mul]
        have hsub : k + 1 - 2 = k - 1 := by omega
        have hksub : k - (k - 1) = 1 := by omega
        rw [hsub, hksub, Nat.sub_self, fallingFact_self, fallingFact_pred_self hk]
        simp only [Nat.factorial_two, Nat.cast_mul, Nat.cast_ofNat, binaryMonomial_def, pow_zero,
          pow_one, one_mul, ← mul_assoc, ← map_mul]
      · intro m hm hm2
        rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial, smul_eq_C_mul]
        by_cases hm0 : m = 0
        · subst hm0
          rw [Nat.sub_zero, fallingFact_of_lt (by omega : k < k + 1)]
          simp
        · by_cases hm1 : m = 1
          · subst hm1; rw [hp1']; simp
          · rw [fallingFact_of_lt (by omega : 2 < m)]; simp
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    have hsum2 : ∑ m ∈ Finset.range (k + 2),
        diffOp (C (p.coeff m) * binaryMonomial ℝ m (k + 1 - m)) (binaryMonomial ℝ 0 (k + 2)) =
        C (((k + 2).factorial : ℝ)) * X 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial, smul_eq_C_mul,
          hp0, map_one, one_mul, Nat.sub_zero, Nat.sub_zero,
          show k + 2 - (k + 1) = 1 by omega, fallingFact_zero, one_mul,
          show k + 1 = (k + 2) - 1 by omega, fallingFact_pred_self (by omega)]
        simp [binaryMonomial_def]
      · intro m _ hm0
        rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial, smul_eq_C_mul,
          fallingFact_of_lt (by omega : 0 < m)]
        simp
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    have hsplit_sum :
        (∑ m ∈ Finset.range (k + 2),
          diffOp (C (p.coeff m) * binaryMonomial ℝ m (k + 1 - m))
            (binaryMonomial ℝ 2 k + binaryMonomial ℝ 0 (k + 2))) =
        (∑ m ∈ Finset.range (k + 2),
          diffOp (C (p.coeff m) * binaryMonomial ℝ m (k + 1 - m)) (binaryMonomial ℝ 2 k)) +
        (∑ m ∈ Finset.range (k + 2),
          diffOp (C (p.coeff m) * binaryMonomial ℝ m (k + 1 - m))
            (binaryMonomial ℝ 0 (k + 2))) := by
      simp_rw [map_add, Finset.sum_add_distrib]
    rw [hsplit_sum, hsum1, hsum2, ← add_mul, ← map_add]
    have hfac : ((k + 2).factorial : ℝ) = (k + 2 : ℝ) * (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hzero : p.coeff 2 * (2 * (k.factorial : ℝ)) + ((k + 2).factorial : ℝ) = 0 := by
      rw [hfac]
      linear_combination (k.factorial : ℝ) * hp2'
    rw [hzero, map_zero, zero_mul]
  exact waringRank_le_of_splits_squarefree_mem_apolar hF_hom hg_in hg_split hg_sq

private lemma prod_X_sub_C_alt_sign {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) :
    let P : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
    P.natDegree ≤ s.card ∧
      ∀ d ≤ s.card, 0 < (-1 : ℝ) ^ (s.card - d) * P.coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun d hd ↦ ?_⟩
    rw [Finset.card_empty] at hd
    obtain rfl : d = 0 := by omega
    simp
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    obtain ⟨hdeg, hsign⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    set P : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
    set P' : Polynomial ℝ := ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (f i))
    have hP'_eq : P' = (Polynomial.X - Polynomial.C (f a)) * P := Finset.prod_insert ha
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hdeg' : P'.natDegree ≤ (insert a s).card := by
      rw [hP'_eq, Finset.card_insert_of_notMem ha]
      exact Polynomial.natDegree_mul_le.trans
        (by linarith [Polynomial.natDegree_X_sub_C (f a)])
    refine ⟨hdeg', fun d hd ↦ ?_⟩
    rw [Finset.card_insert_of_notMem ha] at hd ⊢
    set n := s.card
    by_cases hd0 : d = 0
    · subst hd0
      have hc0 : P'.coeff 0 = -f a * P.coeff 0 := by
        rw [hP'_eq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub, neg_mul]
      rw [hc0, Nat.sub_zero, pow_succ]
      have h0 := hsign 0 (Nat.zero_le n)
      rw [Nat.sub_zero] at h0
      nlinarith
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hc : P'.coeff (d' + 1) = P.coeff d' - f a * P.coeff (d' + 1) := by
        rw [hP'_eq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hc]
      by_cases htop : d' = n
      · subst htop
        rw [Nat.sub_self, pow_zero, one_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 1), mul_zero,
          sub_zero]
        simpa using hsign n le_rfl
      · have h1 := hsign d' (by omega)
        have h2 := hsign (d' + 1) (by omega)
        have hsub1 : n + 1 - (d' + 1) = n - d' := by omega
        have hsub2 : n - d' = (n - (d' + 1)) + 1 := by omega
        rw [hsub1]
        have hrearr : (-1 : ℝ) ^ (n - d') * (P.coeff d' - f a * P.coeff (d' + 1)) =
            (-1 : ℝ) ^ (n - d') * P.coeff d' +
              f a * ((-1 : ℝ) ^ (n - (d' + 1)) * P.coeff (d' + 1)) := by
          rw [hsub2, pow_succ]; ring
        rw [hrearr]
        exact add_pos h1 (mul_pos hfa h2)

private lemma prod_X_sub_C_scale_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ) (lam : ℝ) :
    let P : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
    let Plam : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (lam * f i))
    ∀ d ≤ s.card, Plam.coeff d = lam ^ (s.card - d) * P.coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    dsimp only
    intro d hd
    rw [Finset.card_empty] at hd
    obtain rfl : d = 0 := by omega
    simp
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    set P : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
    set Plam : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (lam * f i))
    set P' : Polynomial ℝ := ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (f i))
    set Plam' : Polynomial ℝ := ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (lam * f i))
    have hP'_eq : P' = (Polynomial.X - Polynomial.C (f a)) * P := Finset.prod_insert ha
    have hPlam'_eq : Plam' = (Polynomial.X - Polynomial.C (lam * f a)) * Plam :=
      Finset.prod_insert ha
    have hdegP : P.natDegree ≤ s.card :=
      (Polynomial.natDegree_prod_le _ _).trans <| by
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, le_rfl]
    have hdegPlam : Plam.natDegree ≤ s.card :=
      (Polynomial.natDegree_prod_le _ _).trans <| by
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, le_rfl]
    intro d hd
    rw [Finset.card_insert_of_notMem ha] at hd ⊢
    set n := s.card
    by_cases hd0 : d = 0
    · subst hd0
      rw [hPlam'_eq, hP'_eq, sub_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, zero_sub, zero_sub, ih 0 (Nat.zero_le n), Nat.sub_zero,
        Nat.sub_zero, pow_succ]
      ring
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [hPlam'_eq, hP'_eq, sub_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul]
      by_cases htop : d' = n
      · subst htop
        rw [Nat.sub_self, pow_zero, one_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Plam.natDegree < n + 1),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 1),
          mul_zero, mul_zero, sub_zero, sub_zero, ih n le_rfl, Nat.sub_self, pow_zero, one_mul]
      · have h1 := ih d' (by omega)
        have h2 := ih (d' + 1) (by omega)
        have hsub1 : n + 1 - (d' + 1) = n - d' := by omega
        have hsub2 : n - d' = (n - (d' + 1)) + 1 := by omega
        rw [h1, h2, hsub1, hsub2, pow_succ]
        ring

private lemma prod_X0_sq_sub_C_mul_X1_sq_expand {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    let P : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (b i))
    (∏ i ∈ s, (X 0 ^ 2 - C (b i) * X 1 ^ 2) : MvPolynomial (Fin 2) ℝ) =
      ∑ d ∈ Finset.range (s.card + 1),
        C (P.coeff d) * binaryMonomial ℝ (2 * d) (2 * (s.card - d)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    set P : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (b i))
    set P' : Polynomial ℝ := ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (b i))
    have hP'_eq : P' = (Polynomial.X - Polynomial.C (b a)) * P := Finset.prod_insert ha
    have hdegP : P.natDegree ≤ s.card :=
      (Polynomial.natDegree_prod_le _ _).trans <| by
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, le_rfl]
    have hcoeff0 : P'.coeff 0 = -(b a * P.coeff 0) := by
      rw [hP'_eq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_C_mul, zero_sub]
    have hcoeff_succ : ∀ d : ℕ, P'.coeff (d + 1) = P.coeff d - b a * P.coeff (d + 1) := fun d ↦ by
      rw [hP'_eq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha]
    set n := s.card
    have hP_top : P.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hmul_sum :
        (X 0 ^ 2 - C (b a) * X 1 ^ 2) *
            ∑ d ∈ Finset.range (n + 1), C (P.coeff d) * binaryMonomial ℝ (2 * d) (2 * (n - d)) =
          (∑ d ∈ Finset.range (n + 1),
              C (P.coeff d) * binaryMonomial ℝ (2 * (d + 1)) (2 * (n - d))) -
            ∑ d ∈ Finset.range (n + 1),
              C (b a * P.coeff d) * binaryMonomial ℝ (2 * d) (2 * (n + 1 - d)) := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [binaryMonomial_def, binaryMonomial_def, show 2 * (d + 1) = 2 * d + 2 by omega,
          pow_add]
        ring
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [binaryMonomial_def, binaryMonomial_def, map_mul,
          show 2 * (n + 1 - d) = 2 * (n - d) + 2 by omega, pow_add]
        ring
    rw [hmul_sum, Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n]
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right, hcoeff0, hcoeff_succ, hP_top,
      mul_zero, sub_zero, map_sub, map_neg, sub_mul, neg_mul, Finset.sum_sub_distrib]
    ring

/-- Unconditional real apolar upper bound (`\label{exm:real-vs-complex-3rd}`): for every `r, s`
with `r + s ≥ 1`, `MvPolynomial.waringRank (binaryMonomial ℝ r s * (X 0 ^ 2 + X 1 ^ 2)) (r + s + 2)
< r + s + 2`. -/
theorem realWaringRank_monomial_mul_X_sq_add_Y_sq_lt {r s : ℕ} (hrs : 1 ≤ r + s) :
    MvPolynomial.waringRank (binaryMonomial ℝ r s * (X 0 ^ 2 + X 1 ^ 2)) (r + s + 2) <
      r + s + 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    have h := realWaringRank_Y_pow_mul_X_sq_add_Y_sq_le (k := s) (by omega)
    have heq : binaryMonomial ℝ 0 s * (X 0 ^ 2 + X 1 ^ 2) =
        X 1 ^ s * (X 0 ^ 2 + X 1 ^ 2) := by simp [binaryMonomial_def]
    rw [heq, zero_add]
    omega
  · by_cases hs0 : s = 0
    · subst hs0
      have h := realWaringRank_Y_pow_mul_X_sq_add_Y_sq_le (k := r) (by omega)
      have hsw : rename (Equiv.swap (0 : Fin 2) 1)
          (binaryMonomial ℝ r 0 * (X 0 ^ 2 + X 1 ^ 2)) =
          X 1 ^ r * (X 0 ^ 2 + X 1 ^ 2) := by
        simp only [binaryMonomial_def, map_mul, map_add, map_pow, rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right, pow_zero, mul_one, add_comm]
      rw [← waringRank_swap_vars, hsw, add_zero]
      omega
    · have hr1 : 1 ≤ r := by omega
      have hs1 : 1 ≤ s := by omega
      let F : MvPolynomial (Fin 2) ℝ := binaryMonomial ℝ r s * (X 0 ^ 2 + X 1 ^ 2)
      have hF_eq : F = binaryMonomial ℝ (r + 2) s + binaryMonomial ℝ r (s + 2) := by
        simp only [F, binaryMonomial_def, pow_add]; ring
      have hF_hom : F.IsHomogeneous (r + s + 2) := by
        rw [hF_eq]
        refine IsHomogeneous.add ?_ ?_
        · convert isHomogeneous_binaryMonomial ℝ (r + 2) s using 1; omega
        · convert isHomogeneous_binaryMonomial ℝ r (s + 2) using 1
      let N : ℕ := r + s + 1
      let m : ℕ := N / 2
      let ε : ℕ := N % 2
      have hN_eq : 2 * m + ε = N := by dsimp [m, ε]; omega
      have hε_le : ε ≤ 1 := by dsimp [ε]; omega
      let a : Fin m → ℝ := fun j ↦ ((j.1 + 1 : ℕ) : ℝ)
      have ha_pos : ∀ j : Fin m, 0 < a j := fun j ↦ by
        dsimp [a]; exact_mod_cast Nat.succ_pos j.1
      have ha_mono : StrictMono a := fun i j hij ↦ by
        dsimp [a]; exact_mod_cast Nat.add_lt_add_right hij 1
      let Q : Polynomial ℝ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (a j))
      have hQ_alt := (prod_X_sub_C_alt_sign (Finset.univ : Finset (Fin m)) (fun j _ ↦ ha_pos j)).2
      rw [Finset.card_univ, Fintype.card_fin] at hQ_alt
      have hQ_ratio_pos : ∀ p : ℕ, 1 ≤ p → p ≤ m → 0 < -Q.coeff p / Q.coeff (p - 1) := by
        intro p hp1 hpm
        have h1 := hQ_alt p hpm
        have h2 := hQ_alt (p - 1) (by omega)
        have hprod_pos := mul_pos h1 h2
        have hsub : m - (p - 1) = (m - p) + 1 := by omega
        have hsq : (-1 : ℝ) ^ (m - p) * (-1 : ℝ) ^ (m - p) = 1 := by rw [← mul_pow]; norm_num
        have hneg : 0 < -(Q.coeff p * Q.coeff (p - 1)) := by
          rw [hsub, pow_succ] at hprod_pos
          have hrearr :
              (-1 : ℝ) ^ (m - p) * Q.coeff p *
                ((-1 : ℝ) ^ (m - p) * (-1) * Q.coeff (p - 1)) =
              ((-1 : ℝ) ^ (m - p) * (-1 : ℝ) ^ (m - p)) *
                (-(Q.coeff p * Q.coeff (p - 1))) := by ring
          rwa [hrearr, hsq, one_mul] at hprod_pos
        have hqp1_ne : Q.coeff (p - 1) ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero, neg_zero] at hneg; exact lt_irrefl 0 hneg
        rw [show -Q.coeff p / Q.coeff (p - 1) =
          -(Q.coeff p * Q.coeff (p - 1)) / Q.coeff (p - 1) ^ 2 by field_simp [hqp1_ne]]
        exact div_pos hneg (sq_pos_of_ne_zero hqp1_ne)
      let p : ℕ := if (r + 1) % 2 = ε then (r + 1) / 2 else (r + 2) / 2
      have hp1 : 1 ≤ p := by dsimp [p]; split_ifs <;> omega
      have hpm : p ≤ m := by dsimp [p]; split_ifs <;> omega
      let facA : ℝ := ((r + 2).factorial * s.factorial : ℝ)
      let facB : ℝ := (r.factorial * (s + 2).factorial : ℝ)
      have hfacA_pos : 0 < facA := by
        dsimp [facA]; positivity
      have hfacB_pos : 0 < facB := by
        dsimp [facB]; positivity
      let lam : ℝ := (-Q.coeff p / Q.coeff (p - 1)) * (facA / facB)
      have hlam_pos : 0 < lam := mul_pos (hQ_ratio_pos p hp1 hpm) (div_pos hfacA_pos hfacB_pos)
      let Qlam : Polynomial ℝ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (lam * a j))
      have hQlam_coeff : ∀ d ≤ m, Qlam.coeff d = lam ^ (m - d) * Q.coeff d := by
        have h := prod_X_sub_C_scale_coeff (Finset.univ : Finset (Fin m)) a lam
        simpa [Q, Qlam] using h
      let g : MvPolynomial (Fin 2) ℝ :=
        X 0 ^ ε * ∏ j : Fin m, (X 0 ^ 2 - C (lam * a j) * X 1 ^ 2)
      let ρ : Fin m → ℝ := fun j ↦ Real.sqrt (lam * a j)
      have hρ_pos : ∀ j : Fin m, 0 < ρ j := fun j ↦
        Real.sqrt_pos.mpr (mul_pos hlam_pos (ha_pos j))
      have hρ_sq : ∀ j : Fin m, ρ j ^ 2 = lam * a j := fun j ↦
        Real.sq_sqrt (mul_pos hlam_pos (ha_pos j)).le
      have hρ_mono : StrictMono ρ := fun i j hij ↦
        Real.sqrt_lt_sqrt (mul_pos hlam_pos (ha_pos i)).le
          (mul_lt_mul_of_pos_left (ha_mono hij) hlam_pos)
      let e : Fin N ≃ Fin ε ⊕ (Fin m ⊕ Fin m) :=
        (finCongr (by omega : N = ε + (m + m))).trans
          (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
      let t₀ : Fin ε ⊕ (Fin m ⊕ Fin m) → ℝ :=
        Sum.elim (fun _ ↦ 0) (Sum.elim ρ (fun j ↦ -ρ j))
      have ht₀_inj : Function.Injective t₀ := by
        intro x y hxy
        cases x with
        | inl i₁ =>
          cases y with
          | inl i₂ => congr 1; exact Fin.ext (by omega)
          | inr y' =>
            cases y' with
            | inl j => exact absurd hxy.symm (hρ_pos j).ne'
            | inr j => exact absurd hxy.symm (neg_lt_zero.mpr (hρ_pos j)).ne
        | inr x' =>
          cases x' with
          | inl j₁ =>
            cases y with
            | inl _ => exact absurd hxy (hρ_pos j₁).ne'
            | inr y' =>
              cases y' with
              | inl j₂ => exact congrArg (Sum.inr ∘ Sum.inl) (hρ_mono.injective hxy)
              | inr j₂ =>
                simp only [t₀, Sum.elim_inl, Sum.elim_inr] at hxy
                linarith [hρ_pos j₁, hρ_pos j₂]
          | inr j₁ =>
            cases y with
            | inl _ => exact absurd hxy (neg_lt_zero.mpr (hρ_pos j₁)).ne
            | inr y' =>
              cases y' with
              | inl j₂ =>
                simp only [t₀, Sum.elim_inl, Sum.elim_inr] at hxy
                linarith [hρ_pos j₁, hρ_pos j₂]
              | inr j₂ => exact congrArg (Sum.inr ∘ Sum.inr) (hρ_mono.injective (neg_inj.mp hxy))
      let t : Fin N → ℝ := fun i ↦ t₀ (e i)
      have ht_inj : Function.Injective t := ht₀_inj.comp e.injective
      have hg_prod : g = ∏ i : Fin N, (X 0 - C (t i) * X 1) := by
        symm
        calc
          (∏ i : Fin N, (X 0 - C (t i) * X 1) : MvPolynomial (Fin 2) ℝ)
              = ∏ x : Fin ε ⊕ (Fin m ⊕ Fin m), (X 0 - C (t₀ x) * X 1) :=
                Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
          _ = (∏ _ : Fin ε, (X 0 - C (0 : ℝ) * X 1)) *
                ((∏ j : Fin m, (X 0 - C (ρ j) * X 1)) *
                  (∏ j : Fin m, (X 0 - C (-ρ j) * X 1))) := by
                rw [Fintype.prod_sum_type, Fintype.prod_sum_type]; rfl
          _ = X 0 ^ ε * ∏ j : Fin m, ((X 0 - C (ρ j) * X 1) * (X 0 - C (-ρ j) * X 1)) := by
                rw [← Finset.prod_mul_distrib]
                simp
          _ = g := by
                dsimp only [g]; congr 1
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                have hsq : C (ρ j) * C (ρ j) = (C (lam * a j) : MvPolynomial (Fin 2) ℝ) := by
                  rw [← map_mul, ← sq, hρ_sq j]
                rw [map_neg]
                linear_combination -(X 1 ^ 2) * hsq
      have hg_split : splitsIntoLinearFactors g N := hg_prod ▸ prod_X0_sub_splits_real t
      have hg_sq : Squarefree g := hg_prod ▸ prod_X0_sub_squarefree_real ht_inj
      have hg_expand : g = ∑ d ∈ Finset.range (m + 1),
          C (Qlam.coeff d) * binaryMonomial ℝ (2 * d + ε) (2 * (m - d)) := by
        have hex :=
          prod_X0_sq_sub_C_mul_X1_sq_expand (Finset.univ : Finset (Fin m)) (fun j ↦ lam * a j)
        rw [Finset.card_univ, Fintype.card_fin] at hex
        dsimp only [g]
        rw [hex, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [binaryMonomial_def, pow_add]; ring
      have hcancel : Qlam.coeff p * facA + Qlam.coeff (p - 1) * facB = 0 := by
        rw [hQlam_coeff p hpm, hQlam_coeff (p - 1) (by omega)]
        have hsub : m - (p - 1) = (m - p) + 1 := by omega
        have hqp1_ne : Q.coeff (p - 1) ≠ 0 := by
          have h := hQ_alt (p - 1) (by omega)
          intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
        rw [hsub, pow_succ]
        dsimp only [lam]
        field_simp [hqp1_ne, hfacB_pos.ne']
        ring
      have hg_in : g ∈ apolarIdeal F := by
        rw [mem_apolarIdeal_iff, hg_expand, hF_eq, map_sum, LinearMap.sum_apply]
        have hsplit_sum :
            (∑ d ∈ Finset.range (m + 1),
              diffOp (C (Qlam.coeff d) * binaryMonomial ℝ (2 * d + ε) (2 * (m - d)))
                (binaryMonomial ℝ (r + 2) s + binaryMonomial ℝ r (s + 2))) =
            (∑ d ∈ Finset.range (m + 1),
              diffOp (C (Qlam.coeff d) * binaryMonomial ℝ (2 * d + ε) (2 * (m - d)))
                (binaryMonomial ℝ (r + 2) s)) +
            (∑ d ∈ Finset.range (m + 1),
              diffOp (C (Qlam.coeff d) * binaryMonomial ℝ (2 * d + ε) (2 * (m - d)))
                (binaryMonomial ℝ r (s + 2))) := by
          simp_rw [map_add, Finset.sum_add_distrib]
        rw [hsplit_sum]
        by_cases hpar : (r + 1) % 2 = ε
        · have hp_val : 2 * p + ε = r + 1 := by dsimp [p]; simp only [hpar, ↓reduceIte]; omega
          have hp_prev : 2 * (p - 1) + ε = r - 1 := by omega
          have hsum1 : ∑ d ∈ Finset.range (m + 1),
              diffOp (C (Qlam.coeff d) * binaryMonomial ℝ (2 * d + ε) (2 * (m - d)))
                (binaryMonomial ℝ (r + 2) s) = C (Qlam.coeff p * facA) * X 0 := by
            rw [Finset.sum_eq_single p]
            · rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial,
                smul_eq_C_mul, hp_val, show 2 * (m - p) = s by omega,
                show r + 2 - (r + 1) = 1 by omega, Nat.sub_self,
                show r + 1 = (r + 2) - 1 by omega, fallingFact_pred_self (by omega),
                fallingFact_self]
              simp [facA, binaryMonomial_def]; ring
            · intro d hd hdp
              rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial,
                smul_eq_C_mul]
              have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              by_cases hlt : d < p
              · rw [fallingFact_of_lt (by omega : s < 2 * (m - d))]; simp
              · rw [fallingFact_of_lt (by omega : r + 2 < 2 * d + ε)]; simp
            · intro hnot; rw [Finset.mem_range] at hnot; omega
          have hsum2 : ∑ d ∈ Finset.range (m + 1),
              diffOp (C (Qlam.coeff d) * binaryMonomial ℝ (2 * d + ε) (2 * (m - d)))
                (binaryMonomial ℝ r (s + 2)) = C (Qlam.coeff (p - 1) * facB) * X 0 := by
            rw [Finset.sum_eq_single (p - 1)]
            · rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial,
                smul_eq_C_mul, hp_prev, show 2 * (m - (p - 1)) = s + 2 by omega,
                show r - (r - 1) = 1 by omega, Nat.sub_self,
                fallingFact_pred_self hr1, fallingFact_self]
              simp [facB, binaryMonomial_def]; ring
            · intro d hd hdp
              rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial,
                smul_eq_C_mul]
              have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              by_cases hlt : d < p - 1
              · rw [fallingFact_of_lt (by omega : s + 2 < 2 * (m - d))]; simp
              · rw [fallingFact_of_lt (by omega : r < 2 * d + ε)]; simp
            · intro hnot; rw [Finset.mem_range] at hnot; omega
          rw [hsum1, hsum2, ← add_mul, ← map_add, hcancel, map_zero, zero_mul]
        · have hp_val : 2 * p + ε = r + 2 := by dsimp [p]; simp only [hpar, ↓reduceIte]; omega
          have hp_prev : 2 * (p - 1) + ε = r := by omega
          have hsum1 : ∑ d ∈ Finset.range (m + 1),
              diffOp (C (Qlam.coeff d) * binaryMonomial ℝ (2 * d + ε) (2 * (m - d)))
                (binaryMonomial ℝ (r + 2) s) = C (Qlam.coeff p * facA) * X 1 := by
            rw [Finset.sum_eq_single p]
            · rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial,
                smul_eq_C_mul, hp_val, show 2 * (m - p) = s - 1 by omega,
                Nat.sub_self, show s - (s - 1) = 1 by omega,
                fallingFact_self, fallingFact_pred_self hs1]
              simp [facA, binaryMonomial_def]; ring
            · intro d hd hdp
              rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial,
                smul_eq_C_mul]
              have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              by_cases hlt : d < p
              · rw [fallingFact_of_lt (by omega : s < 2 * (m - d))]; simp
              · rw [fallingFact_of_lt (by omega : r + 2 < 2 * d + ε)]; simp
            · intro hnot; rw [Finset.mem_range] at hnot; omega
          have hsum2 : ∑ d ∈ Finset.range (m + 1),
              diffOp (C (Qlam.coeff d) * binaryMonomial ℝ (2 * d + ε) (2 * (m - d)))
                (binaryMonomial ℝ r (s + 2)) = C (Qlam.coeff (p - 1) * facB) * X 1 := by
            rw [Finset.sum_eq_single (p - 1)]
            · rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial,
                smul_eq_C_mul, hp_prev, show 2 * (m - (p - 1)) = s + 1 by omega,
                Nat.sub_self, show s + 2 - (s + 1) = 1 by omega,
                fallingFact_self, show s + 1 = (s + 2) - 1 by omega,
                fallingFact_pred_self (by omega)]
              simp [facB, binaryMonomial_def]; ring
            · intro d hd hdp
              rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial,
                smul_eq_C_mul]
              have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              by_cases hlt : d < p - 1
              · rw [fallingFact_of_lt (by omega : s + 2 < 2 * (m - d))]; simp
              · rw [fallingFact_of_lt (by omega : r < 2 * d + ε)]; simp
            · intro hnot; rw [Finset.mem_range] at hnot; omega
          rw [hsum1, hsum2, ← add_mul, ← map_add, hcancel, map_zero, zero_mul]
      have hle := waringRank_le_of_splits_squarefree_mem_apolar hF_hom hg_in hg_split hg_sq
      exact Nat.lt_succ_of_le hle

end RealApolarUpperBounds

/-! ### 4. Hyperbolic Real Rank Examples -/

section HyperbolicExamples

private lemma splitsIntoLinearFactors_linearForm_pow {K : Type*} [Field K] {v : Fin 2 → K}
    (hv : v ≠ 0) (k : ℕ) :
    splitsIntoLinearFactors (linearForm v ^ k) k := by
  rw [splitsIntoLinearFactors_iff]
  refine ⟨1, fun _ ↦ v, one_ne_zero, fun _ ↦ hv, ?_⟩
  simp

private lemma splitsIntoLinearFactors_mul {K : Type*} [Field K] {F G : MvPolynomial (Fin 2) K}
    {m n : ℕ} (hF : splitsIntoLinearFactors F m) (hG : splitsIntoLinearFactors G n) :
    splitsIntoLinearFactors (F * G) (m + n) := by
  rw [splitsIntoLinearFactors_iff] at hF hG ⊢
  obtain ⟨c₁, v₁, hc₁, hv₁, rfl⟩ := hF
  obtain ⟨c₂, v₂, hc₂, hv₂, rfl⟩ := hG
  refine ⟨c₁ * c₂, fun i ↦ Sum.elim v₁ v₂ (finSumFinEquiv.symm i), mul_ne_zero hc₁ hc₂, ?_, ?_⟩
  · intro i
    dsimp only
    generalize finSumFinEquiv.symm i = x
    rcases x with j | j
    · exact hv₁ j
    · exact hv₂ j
  · have hprod : ∏ i : Fin (m + n), linearForm (Sum.elim v₁ v₂ (finSumFinEquiv.symm i)) =
        (∏ i : Fin m, linearForm (v₁ i)) * (∏ j : Fin n, linearForm (v₂ j)) := by
      calc ∏ i : Fin (m + n), linearForm (Sum.elim v₁ v₂ (finSumFinEquiv.symm i))
          = ∏ x : Fin m ⊕ Fin n, linearForm (Sum.elim v₁ v₂ x) :=
            Fintype.prod_equiv finSumFinEquiv.symm _ _ (fun _ ↦ rfl)
        _ = (∏ i : Fin m, linearForm (v₁ i)) * (∏ j : Fin n, linearForm (v₂ j)) :=
            Fintype.prod_sum_type _
    rw [hprod, map_mul]
    ring

private lemma splitsIntoLinearFactors_binaryMonomial {K : Type*} [Field K] (r s : ℕ) :
    splitsIntoLinearFactors (binaryMonomial K r s) (r + s) := by
  have h1 : splitsIntoLinearFactors (linearForm (![1, 0] : Fin 2 → K) ^ r) r :=
    splitsIntoLinearFactors_linearForm_pow (fun h0 ↦ one_ne_zero (congrFun h0 0)) r
  have h2 : splitsIntoLinearFactors (linearForm (![0, 1] : Fin 2 → K) ^ s) s :=
    splitsIntoLinearFactors_linearForm_pow (fun h0 ↦ one_ne_zero (congrFun h0 1)) s
  have heq : binaryMonomial K r s =
      linearForm (![1, 0] : Fin 2 → K) ^ r * linearForm (![0, 1] : Fin 2 → K) ^ s := by
    simp [binaryMonomial_def, linearForm_def, Fin.sum_univ_two]
  rw [heq]
  exact splitsIntoLinearFactors_mul h1 h2

private lemma splitsIntoLinearFactors_X_sq_sub_Y_sq {K : Type*} [Field K] :
    splitsIntoLinearFactors (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) K) 2 := by
  have h1 : splitsIntoLinearFactors (linearForm (![1, -1] : Fin 2 → K) ^ 1) 1 :=
    splitsIntoLinearFactors_linearForm_pow (fun h0 ↦ one_ne_zero (congrFun h0 0)) 1
  have h2 : splitsIntoLinearFactors (linearForm (![1, 1] : Fin 2 → K) ^ 1) 1 :=
    splitsIntoLinearFactors_linearForm_pow (fun h0 ↦ one_ne_zero (congrFun h0 0)) 1
  have heq : (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) K) =
      linearForm (![1, -1] : Fin 2 → K) ^ 1 * linearForm (![1, 1] : Fin 2 → K) ^ 1 := by
    simp only [pow_one, linearForm_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, map_neg, one_mul, neg_mul]
    ring
  rw [heq]
  exact splitsIntoLinearFactors_mul h1 h2

private lemma not_isPowerOfLinearForm_of_eval_zero_two {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 1 ≤ d) (hF0 : F ≠ 0) {p q : Fin 2 → K}
    (hp : eval p F = 0) (hq : eval q F = 0) (hdet : p 0 * q 1 - p 1 * q 0 ≠ 0) :
    ¬ isPowerOfLinearForm F d := by
  intro hpow
  obtain ⟨c, v, rfl⟩ := isPowerOfLinearForm_iff.mp hpow
  have hc0 : c ≠ 0 := fun h0 ↦ hF0 (by simp [h0])
  simp only [map_mul, eval_C, map_pow, eval_linearForm, Fin.sum_univ_two] at hp hq
  have hp' : v 0 * p 0 + v 1 * p 1 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp).resolve_left hc0)
  have hq' : v 0 * q 0 + v 1 * q 1 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq).resolve_left hc0)
  have hv0 : v 0 = 0 := by
    have h1 : v 0 * (p 0 * q 1 - p 1 * q 0) = 0 := by linear_combination q 1 * hp' - p 1 * hq'
    exact (mul_eq_zero.mp h1).resolve_right hdet
  have hv1 : v 1 = 0 := by
    have h1 : v 1 * (p 0 * q 1 - p 1 * q 0) = 0 := by linear_combination p 0 * hq' - q 0 * hp'
    exact (mul_eq_zero.mp h1).resolve_right hdet
  have hv : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1]
  exact hF0 (by rw [hv, linearForm_zero, zero_pow (by omega : d ≠ 0), mul_zero])

/-- **Example (`\label{exm:real-vs-complex-1st}`)**: for `r ≥ 1` and `σ ∈ {1, -1}`, the hyperbolic
form `x^r y^r (x + σ y)` has real Waring rank `2 * r + 1`. -/
theorem realWaringRank_exm1 {r : ℕ} (hr : 1 ≤ r) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    MvPolynomial.waringRank (binaryMonomial ℝ r r * (X 0 + C σ * X 1)) (2 * r + 1) =
      2 * r + 1 := by
  let F : MvPolynomial (Fin 2) ℝ := binaryMonomial ℝ r r * (X 0 + C σ * X 1)
  have hlin : (X 0 + C σ * X 1 : MvPolynomial (Fin 2) ℝ) = linearForm ![1, σ] := by
    simp [linearForm_def, Fin.sum_univ_two]
  have hF_split : splitsIntoLinearFactors F (2 * r + 1) := by
    have h := splitsIntoLinearFactors_mul (splitsIntoLinearFactors_binaryMonomial (K := ℝ) r r)
      (splitsIntoLinearFactors_linearForm_pow (K := ℝ) (v := ![1, σ])
        (fun h0 ↦ one_ne_zero (congrFun h0 0)) 1)
    rw [pow_one, ← hlin, show r + r + 1 = 2 * r + 1 by omega] at h
    exact h
  have hF0 : F ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval (![1, σ] : Fin 2 → ℝ)) h0
    simp only [F, map_mul, eval_binaryMonomial, map_add, eval_X, eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, one_mul, map_zero] at hev
    rcases hσ with rfl | rfl <;> norm_num at hev
  have hnotpow : ¬ isPowerOfLinearForm F (2 * r + 1) :=
    not_isPowerOfLinearForm_of_eval_zero_two (by omega) hF0 (p := ![1, 0]) (q := ![0, 1])
      (by simp [F, zero_pow (by omega : r ≠ 0)])
      (by simp [F, zero_pow (by omega : r ≠ 0)])
      (by norm_num)
  exact sylvester_hyperbolic_real_waringRank hF_split.isHomogeneous (by omega) hnotpow hF_split

/-- **Example (`\label{exm:real-vs-complex-3rd}`, hyperbolic case)**: for `r + s ≥ 1`, the real
Waring rank of `x^r y^s (x^2 - y^2)` is `r + s + 2`. -/
theorem realWaringRank_exm3_sub {r s : ℕ} (hrs : 1 ≤ r + s) :
    MvPolynomial.waringRank (binaryMonomial ℝ r s * (X 0 ^ 2 - X 1 ^ 2)) (r + s + 2) =
      r + s + 2 := by
  let F : MvPolynomial (Fin 2) ℝ := binaryMonomial ℝ r s * (X 0 ^ 2 - X 1 ^ 2)
  have hF_split : splitsIntoLinearFactors F (r + s + 2) :=
    splitsIntoLinearFactors_mul (splitsIntoLinearFactors_binaryMonomial (K := ℝ) r s)
      splitsIntoLinearFactors_X_sq_sub_Y_sq
  have hF0 : F ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval (![2, 1] : Fin 2 → ℝ)) h0
    simp only [F, map_mul, eval_binaryMonomial, map_sub, map_pow, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, mul_one, map_zero] at hev
    have hpos : (0 : ℝ) < (2 : ℝ) ^ r * ((2 : ℝ) ^ 2 - 1) := by positivity
    linarith
  have hnotpow : ¬ isPowerOfLinearForm F (r + s + 2) :=
    not_isPowerOfLinearForm_of_eval_zero_two (by omega) hF0 (p := ![1, 1]) (q := ![1, -1])
      (by simp [F]) (by simp [F]) (by norm_num)
  exact sylvester_hyperbolic_real_waringRank hF_split.isHomogeneous (by omega) hnotpow hF_split

/-- **Example (`\label{exm:real-vs-complex-2nd}`, hyperbolic case)**: the real Waring rank of
`x^3 - x y^2` is `3`. -/
theorem realWaringRank_exm2_sub :
    MvPolynomial.waringRank (X 0 ^ 3 - X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) 3 = 3 := by
  have h := realWaringRank_exm3_sub (r := 1) (s := 0) (by omega)
  have heq : binaryMonomial ℝ 1 0 * (X 0 ^ 2 - X 1 ^ 2) =
      (X 0 ^ 3 - X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
    simp only [binaryMonomial_def, pow_one, pow_zero, mul_one]
    ring
  simpa [heq] using h

/-- **Example (`\label{exm:real-vs-complex-4th}`, hyperbolic case)**: for any nonzero real linear
form `A x + B y` and `k ≥ 1`, the real Waring rank of `(A x + B y)^k (x^2 - y^2)` is `k + 2`. -/
theorem realWaringRank_exm4_sub {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.waringRank (linearForm ![A, B] ^ k * (X 0 ^ 2 - X 1 ^ 2)) (k + 2) = k + 2 := by
  let F : MvPolynomial (Fin 2) ℝ := linearForm ![A, B] ^ k * (X 0 ^ 2 - X 1 ^ 2)
  have hv_ne : (![A, B] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    rcases hAB with hA | hB
    · exact hA (by simpa using congrFun h0 0)
    · exact hB (by simpa using congrFun h0 1)
  have hF_split : splitsIntoLinearFactors F (k + 2) :=
    splitsIntoLinearFactors_mul (splitsIntoLinearFactors_linearForm_pow hv_ne k)
      splitsIntoLinearFactors_X_sq_sub_Y_sq
  have hF0 : F ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero k (mt linearForm_eq_zero_iff.mp hv_ne)) ?_
    intro h0
    have hev := congrArg (eval (![1, 0] : Fin 2 → ℝ)) h0
    simp at hev
  have hnotpow : ¬ isPowerOfLinearForm F (k + 2) :=
    not_isPowerOfLinearForm_of_eval_zero_two (by omega) hF0 (p := ![1, 1]) (q := ![1, -1])
      (by simp [F]) (by simp [F]) (by norm_num)
  exact sylvester_hyperbolic_real_waringRank hF_split.isHomogeneous (by omega) hnotpow hF_split

/-- **Example (`\label{exm:real-vs-complex-4th}`, elliptic upper bound)**: for any nonzero real
linear form `A x + B y` and `k ≥ 1`, the real Waring rank of `(A x + B y)^k (x^2 + y^2)` is at
most `k + 1`. -/
theorem realWaringRank_exm4_add_le {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.waringRank (linearForm ![A, B] ^ k * (X 0 ^ 2 + X 1 ^ 2)) (k + 2) ≤ k + 1 := by
  have hsum_pos : 0 < A ^ 2 + B ^ 2 := by
    rcases hAB with hA | hB
    · linarith [sq_pos_of_ne_zero hA, sq_nonneg B]
    · linarith [sq_nonneg A, sq_pos_of_ne_zero hB]
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![B, -A], ![A, B]]
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : B * B - -A * A = A ^ 2 + B ^ 2 := by ring
    rw [this]
    exact hsum_pos.ne'
  have hcoord :
      coordChange M (X 1 ^ k * (X 0 ^ 2 + X 1 ^ 2)) =
        C (A ^ 2 + B ^ 2) * (linearForm ![A, B] ^ k * (X 0 ^ 2 + X 1 ^ 2)) := by
    simp only [map_mul, map_pow, map_add, coordChange_X, linearForm_def, Fin.sum_univ_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
    ring
  rw [← waringRank_smul hsum_pos.ne', ← hcoord, waringRank_coordChange hM_det]
  exact realWaringRank_Y_pow_mul_X_sq_add_Y_sq_le hk

end HyperbolicExamples

end Papers.arxiv_2106_15658
