module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "A matrix with sums of
   Catalan numbers -- LU-decomposition and determinant", arXiv:2104.03921,
   https://arxiv.org/abs/2104.03921. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03921.BinomialSums

import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial-Fraction Decomposition and Evaluation of `L * U` in the Auxiliary Variable

This module executes the partial-fraction decomposition of `F(k, i) * F(k, j) / (g(k) * g(k - 1))`
under the auxiliary parameterization `x = -u / (1 + u)^2`, shifts and telescopes the polar terms
`1 / (1 - u^(2k + 1))` and `1 / (1 - u^(2k - 1))`, and combines the remaining quadratic sums with
the Vandermonde identities from `BinomialSums.lean` to prove
`LMatrix n (xOfU u) * UMatrix n (xOfU u) = catalanParamMatrix n (xOfU u)`. All results are proved
under standard Lean axioms.

## Main declarations

* `pfConst`, `pfResUpper`, `pfResLower`: the polynomial part and partial-fraction residues over
  `1 - u^(2k + 1)` and `1 - u^(2k - 1)` in the decomposition of
  `F(k, i) * F(k, j) / (g(k) * g(k - 1))`.
* `term_partial_fraction_xOfU`: single-term partial-fraction identity.
* `pfResUpper_eq_neg_pfResLower_succ`, `sum_pfRes_telescoping`: index-shift cancellation of the
  polar terms down to the `k = 0` boundary correction.
* `sum_pfConst_add_boundary_xOfU`, `sum_LU_terms_xOfU`: evaluation of the summed terms to
  `C_{i+j-2} + xOfU u * C_{i+j-1}`.
* `LMatrix_mul_UMatrix_xOfU`, `LMatrix_mul_UMatrix_xOfU_of_Ioo`: matrix identity
  `LMatrix n (xOfU u) * UMatrix n (xOfU u) = catalanParamMatrix n (xOfU u)`.

## Source correspondence

* `main.tex` (arXiv:2104.03921): Section 2 (partial-fraction
  decomposition of `F(k, i) * F(k, j) / (g(k) * g(k - 1))`, index shift `k → k - 1` with `k = 0`
  boundary correction, and evaluation of `(L * U)[i, j]` to `C_{i+j-2} + x * C_{i+j-1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03921

open Finset

section PartialFractionTerms

/-- The pole-free (`u`-rational, `k`-dependent) part of the partial-fraction decomposition of
`F(k, i) * F(k, j) / (g(k) * g(k - 1))` under `x = -u / (1 + u)^2`. -/
def pfConst {K : Type*} [Field K] (k i j : ℕ) (u : K) : K :=
  ((-(1 + u) * (aCoeff k i : K) + (1 - u) * (bCoeff k i : K)) *
      (-(1 + u) * (aCoeff k j : K) + (1 - u) * (bCoeff k j : K))) /
    (1 + u) ^ 2

/-- Unfolding lemma for `pfConst`. -/
theorem pfConst_def {K : Type*} [Field K] (k i j : ℕ) (u : K) :
    pfConst k i j u =
      ((-(1 + u) * (aCoeff k i : K) + (1 - u) * (bCoeff k i : K)) *
          (-(1 + u) * (aCoeff k j : K) + (1 - u) * (bCoeff k j : K))) /
        (1 + u) ^ 2 := by
  rfl

/-- The residue numerator over `1 - u^(2k + 1)` in the partial-fraction decomposition of
`F(k, i) * F(k, j) / (g(k) * g(k - 1))`. -/
def pfResUpper {K : Type*} [Field K] (k i j : ℕ) (u : K) : K :=
  -((1 - u) / (1 + u)) *
    (((bCoeff k i : K) - (aCoeff k i : K)) * ((bCoeff k j : K) - (aCoeff k j : K)))

/-- Unfolding lemma for `pfResUpper`. -/
theorem pfResUpper_def {K : Type*} [Field K] (k i j : ℕ) (u : K) :
    pfResUpper k i j u =
      -((1 - u) / (1 + u)) *
        (((bCoeff k i : K) - (aCoeff k i : K)) * ((bCoeff k j : K) - (aCoeff k j : K))) := by
  rfl

/-- The residue numerator over `1 - u^(2k - 1)` in the partial-fraction decomposition of
`F(k, i) * F(k, j) / (g(k) * g(k - 1))`. -/
def pfResLower {K : Type*} [Field K] (k i j : ℕ) (u : K) : K :=
  ((1 - u) / (1 + u)) *
    (((aCoeff k i : K) + (bCoeff k i : K)) * ((aCoeff k j : K) + (bCoeff k j : K)))

/-- Unfolding lemma for `pfResLower`. -/
theorem pfResLower_def {K : Type*} [Field K] (k i j : ℕ) (u : K) :
    pfResLower k i j u =
      ((1 - u) / (1 + u)) *
        (((aCoeff k i : K) + (bCoeff k i : K)) * ((aCoeff k j : K) + (bCoeff k j : K))) := by
  rfl

/-- Partial-fraction decomposition of the `k`-th summand of `(L * U)[i, j]` under
`x = -u / (1 + u)^2`. -/
theorem term_partial_fraction_xOfU {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (i j : ℕ) {u : K} (hu1 : 1 - u ≠ 0) (hu2 : 1 + u ≠ 0)
    (h1 : 1 - u ^ (2 * k + 1) ≠ 0) (h2 : 1 - u ^ (2 * k - 1) ≠ 0) :
    (FVal k i (xOfU u) * FVal k j (xOfU u)) / (gVal k (xOfU u) * gVal (k - 1) (xOfU u)) =
      pfConst k i j u + pfResUpper k i j u / (1 - u ^ (2 * k + 1)) +
        pfResLower k i j u / (1 - u ^ (2 * k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub1 : m + 1 - 1 = m := by omega
  have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hadd1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  rw [hsub2] at h2
  rw [hadd1] at h1
  rw [FVal_xOfU (by omega : 1 ≤ m + 1) i hu1 hu2, FVal_xOfU (by omega : 1 ≤ m + 1) j hu1 hu2,
    hsub1, gVal_xOfU (m + 1) hu1 hu2, gVal_xOfU m hu1 hu2,
    pfConst_def, pfResUpper_def, pfResLower_def, hsub2, hadd1]
  have hp1 : (1 + u) ^ (2 * (m + 1)) = (1 + u) ^ (2 * m) * (1 + u) ^ 2 := by
    rw [← pow_add]
    congr 1
  have hp2 : (1 + u) ^ (2 * m + 1) = (1 + u) ^ (2 * m) * (1 + u) := by
    rw [pow_succ]
  have hu_pow2 : u ^ (2 * (m + 1)) = u ^ (2 * m + 1) * u := by
    rw [← pow_succ]
    congr 1
  have hu_pow3 : u ^ (2 * m + 3) = u ^ (2 * m + 1) * u ^ 2 := by
    rw [← pow_add]
  rw [hu_pow3] at h1
  rw [hp1, hp2, hu_pow2, hu_pow3]
  field

/-- Index-shift identity connecting consecutive partial-fraction residues:
`pfResUpper k i j u = -pfResLower (k + 1) i j u` for `i, j ≥ 1`. -/
theorem pfResUpper_eq_neg_pfResLower_succ {K : Type*} [Field K] [CharZero K] (k : ℕ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (u : K) :
    pfResUpper k i j u = -pfResLower (k + 1) i j u := by
  rw [pfResUpper_def, pfResLower_def]
  have hi' : (bCoeff k i : K) - (aCoeff k i : K) =
      (aCoeff (k + 1) i : K) + (bCoeff (k + 1) i : K) := by
    exact_mod_cast bCoeff_sub_aCoeff_eq_succ k hi
  have hj' : (bCoeff k j : K) - (aCoeff k j : K) =
      (aCoeff (k + 1) j : K) + (bCoeff (k + 1) j : K) := by
    exact_mod_cast bCoeff_sub_aCoeff_eq_succ k hj
  rw [hi', hj']
  ring

/-- The `k = 0` boundary correction term simplifies to `(aCoeff 0 i * aCoeff 0 j) / (1 + u)`. -/
theorem neg_pfResUpper_zero_div {K : Type*} [Field K] [CharZero K] {i j : ℕ} {u : K}
    (hu1 : 1 - u ≠ 0) (hu2 : 1 + u ≠ 0) :
    -pfResUpper 0 i j u / (1 - u) = ((aCoeff 0 i * aCoeff 0 j : ℚ) : K) / (1 + u) := by
  rw [pfResUpper_def]
  have hbi : bCoeff 0 i = 0 := by simp [bCoeff_def]
  have hbj : bCoeff 0 j = 0 := by simp [bCoeff_def]
  rw [hbi, hbj]
  simp only [Rat.cast_zero, zero_sub, neg_mul, mul_neg, neg_neg]
  rw [Rat.cast_mul]
  field_simp [hu1, hu2]

/-- Telescoping cancellation of the polar partial-fraction terms over `1 ≤ k ≤ min i j`,
leaving only the `k = 0` boundary correction `-pfResUpper 0 i j u / (1 - u)`. -/
theorem sum_pfRes_telescoping {K : Type*} [Field K] [CharZero K] {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {u : K} (hu1 : 1 - u ≠ 0) (hu2 : 1 + u ≠ 0) :
    ∑ k ∈ Finset.Icc 1 (min i j),
        (pfResUpper k i j u / (1 - u ^ (2 * k + 1)) +
          pfResLower k i j u / (1 - u ^ (2 * k - 1))) =
      ((aCoeff 0 i * aCoeff 0 j : ℚ) : K) / (1 + u) := by
  set m := min i j with hm_def
  let f : ℕ → K := fun k ↦ pfResLower (k + 1) i j u / (1 - u ^ (2 * k + 1))
  have hreindex :
      ∑ k ∈ Finset.Icc 1 m,
          (pfResUpper k i j u / (1 - u ^ (2 * k + 1)) +
            pfResLower k i j u / (1 - u ^ (2 * k - 1))) =
        ∑ k ∈ Finset.range m, (f k - f (k + 1)) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro a ha b hb h
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨r + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
      have hr : r + 1 - 1 = r := by omega
      have h2r : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [hr, h2r, pfResUpper_eq_neg_pfResLower_succ (r + 1) hi hj u]
      dsimp only [f]
      ring
  rw [hreindex, Finset.sum_range_sub' f m]
  have hfm : f m = 0 := by
    dsimp only [f]
    rw [pfResLower_def]
    rcases min_cases i j with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm_def, hm, aCoeff_eq_zero_of_lt (Nat.lt_succ_self i),
        bCoeff_eq_zero_of_lt (Nat.lt_succ_self i)]
      simp
    · rw [hm_def, hm, aCoeff_eq_zero_of_lt (Nat.lt_succ_self j),
        bCoeff_eq_zero_of_lt (Nat.lt_succ_self j)]
      simp
  have hf0 : f 0 = ((aCoeff 0 i * aCoeff 0 j : ℚ) : K) / (1 + u) := by
    dsimp only [f]
    have hpow : 1 - u ^ (2 * 0 + 1) = 1 - u := by simp
    have hshift : pfResLower 1 i j u = -pfResUpper 0 i j u := by
      rw [pfResUpper_eq_neg_pfResLower_succ 0 hi hj u, neg_neg]
    rw [hpow, hshift, neg_pfResUpper_zero_div hu1 hu2]
  rw [hfm, sub_zero, hf0]

end PartialFractionTerms

section SumEvaluation

/-- Combining the pole-free partial-fraction sum with the boundary correction yields
`C_{i + j - 2} + xOfU u * C_{i + j - 1}`. -/
theorem sum_pfConst_add_boundary_xOfU {K : Type*} [Field K] [CharZero K] {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {u : K} (hu2 : 1 + u ≠ 0) :
    ∑ k ∈ Finset.Icc 1 (min i j), pfConst k i j u +
        ((aCoeff 0 i * aCoeff 0 j : ℚ) : K) / (1 + u) =
      (catalan (i + j - 2) : K) + xOfU u * (catalan (i + j - 1) : K) := by
  have hexpand :
      ∀ k : ℕ,
        pfConst k i j u =
          ((aCoeff k i * aCoeff k j : ℚ) : K) -
            (1 - u) / (1 + u) *
              ((aCoeff k i * bCoeff k j + bCoeff k i * aCoeff k j : ℚ) : K) +
            ((1 - u) / (1 + u)) ^ 2 * ((bCoeff k i * bCoeff k j : ℚ) : K) := by
    intro k
    rw [pfConst_def]
    push_cast
    field_simp [hu2]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  set m := min i j
  set Saa : K := ∑ k ∈ Finset.Icc 1 m, ((aCoeff k i * aCoeff k j : ℚ) : K)
  set Sbb : K := ∑ k ∈ Finset.Icc 1 m, ((bCoeff k i * bCoeff k j : ℚ) : K)
  set Sab : K :=
    ∑ k ∈ Finset.Icc 1 m, ((aCoeff k i * bCoeff k j + bCoeff k i * aCoeff k j : ℚ) : K)
  set P0 : K := ((aCoeff 0 i * aCoeff 0 j : ℚ) : K)
  have hSab : Sab = (1 / 2 : K) * P0 := by
    have h := sum_ab_telescoping hi hj
    have hK : ((∑ k ∈ Finset.Icc 1 m, (aCoeff k i * bCoeff k j + bCoeff k i * aCoeff k j) : ℚ) :
        K) = (((1 / 2 : ℚ) * aCoeff 0 i * aCoeff 0 j : ℚ) : K) := by
      exact_mod_cast h
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hK
    dsimp only [Sab, P0]
    simpa only [Rat.cast_mul, mul_assoc] using hK
  have hSbb : 4 * Sbb = (catalan (i + j - 1) : K) := by
    have h := sum_bCoeff_mul_bCoeff hi hj
    have hK : ((4 * ∑ k ∈ Finset.Icc 1 m, bCoeff k i * bCoeff k j : ℚ) : K) =
        (((catalan (i + j - 1) : ℚ) : K)) := by
      exact_mod_cast h
    simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_natCast] at hK
    dsimp only [Sbb]
    simpa only [Rat.cast_mul] using hK
  have hSaa : Saa + Sbb + (1 / 2 : K) * P0 = (catalan (i + j - 2) : K) := by
    have h := sum_aa_add_bb_eq_catalan hi hj
    have hK :
        ((∑ k ∈ Finset.Icc 1 m, (aCoeff k i * aCoeff k j + bCoeff k i * bCoeff k j) +
            (1 / 2 : ℚ) * aCoeff 0 i * aCoeff 0 j : ℚ) : K) =
          ((catalan (i + j - 2) : ℚ) : K) := by
      exact_mod_cast h
    simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_natCast, Finset.sum_add_distrib] at hK
    dsimp only [Saa, Sbb, P0]
    simpa only [Rat.cast_mul, mul_assoc] using hK
  have hSaa_eq : Saa = (catalan (i + j - 2) : K) - Sbb - (1 / 2 : K) * P0 := by
    rw [← hSaa]
    ring
  have hSbb_eq : Sbb = (catalan (i + j - 1) : K) / 4 := by
    have h4 : (4 : K) ≠ 0 := by norm_num
    rw [← hSbb]
    field_simp [h4]
  rw [hSab, hSaa_eq, hSbb_eq, xOfU_def]
  field_simp [hu2]
  ring

/-- Evaluation of the truncated `(i, j)` sum of `(L * U)[i, j]` terms in the auxiliary variable
`x = -u / (1 + u)^2`. -/
theorem sum_LU_terms_xOfU {K : Type*} [Field K] [CharZero K] {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {u : K} (hu2 : 1 + u ≠ 0)
    (hu_odd : ∀ r ∈ Finset.range (min i j + 1), 1 - u ^ (2 * r + 1) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 (min i j),
        (FVal k i (xOfU u) * FVal k j (xOfU u)) /
          (gVal k (xOfU u) * gVal (k - 1) (xOfU u)) =
      (catalan (i + j - 2) : K) + xOfU u * (catalan (i + j - 1) : K) := by
  have hu1 : 1 - u ≠ 0 := by
    have h0 := hu_odd 0 (Finset.mem_range.mpr (Nat.succ_pos _))
    simpa using h0
  have hsplit :
      ∑ k ∈ Finset.Icc 1 (min i j),
          (FVal k i (xOfU u) * FVal k j (xOfU u)) /
            (gVal k (xOfU u) * gVal (k - 1) (xOfU u)) =
        ∑ k ∈ Finset.Icc 1 (min i j),
          (pfConst k i j u +
            (pfResUpper k i j u / (1 - u ^ (2 * k + 1)) +
              pfResLower k i j u / (1 - u ^ (2 * k - 1)))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have h1 : 1 - u ^ (2 * k + 1) ≠ 0 :=
      hu_odd k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2))
    have h2 : 1 - u ^ (2 * k - 1) ≠ 0 := by
      have hpred : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      rw [hpred]
      exact hu_odd (k - 1) (Finset.mem_range.mpr (by omega))
    rw [term_partial_fraction_xOfU hk.1 i j hu1 hu2 h1 h2, add_assoc]
  rw [hsplit, Finset.sum_add_distrib, sum_pfRes_telescoping hi hj hu1 hu2,
    sum_pfConst_add_boundary_xOfU hi hj hu2]

/-- Matrix factorization `L * U = M(x)` for `x = -u / (1 + u)^2` whenever `1 + u ≠ 0` and
`1 - u^(2r + 1) ≠ 0` for all `0 ≤ r ≤ n`. -/
theorem LMatrix_mul_UMatrix_xOfU {K : Type*} [Field K] [CharZero K] (n : ℕ) {u : K}
    (hu2 : 1 + u ≠ 0) (hu_odd : ∀ r ∈ Finset.range (n + 1), 1 - u ^ (2 * r + 1) ≠ 0) :
    LMatrix n (xOfU u) * UMatrix n (xOfU u) = catalanParamMatrix n (xOfU u) := by
  ext i j
  rw [LMatrix_mul_UMatrix_apply, catalanParamMatrix_apply]
  have hmin : min (i.1 + 1) (j.1 + 1) = min i.1 j.1 + 1 := by omega
  have hreindex :
      ∑ k ∈ Finset.range (min i.1 j.1 + 1),
          (FVal (k + 1) (i.1 + 1) (xOfU u) * FVal (k + 1) (j.1 + 1) (xOfU u)) /
            (gVal (k + 1) (xOfU u) * gVal k (xOfU u)) =
        ∑ k ∈ Finset.Icc 1 (min (i.1 + 1) (j.1 + 1)),
          (FVal k (i.1 + 1) (xOfU u) * FVal k (j.1 + 1) (xOfU u)) /
            (gVal k (xOfU u) * gVal (k - 1) (xOfU u)) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro a _ b _ h; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
  rw [hreindex]
  have hodd : ∀ r ∈ Finset.range (min (i.1 + 1) (j.1 + 1) + 1), 1 - u ^ (2 * r + 1) ≠ 0 := by
    intro r hr
    apply hu_odd r
    simp only [Finset.mem_range] at hr ⊢
    omega
  have hsum := sum_LU_terms_xOfU (Nat.succ_pos i.1) (Nat.succ_pos j.1) hu2 hodd
  have hsub2 : i.1 + 1 + (j.1 + 1) - 2 = i.1 + j.1 := by omega
  have hsub1 : i.1 + 1 + (j.1 + 1) - 1 = i.1 + j.1 + 1 := by omega
  rw [hsub2, hsub1] at hsum
  exact hsum

/-- Matrix factorization `L * U = M(x)` for every `u ∈ (0, 1)` in a strictly ordered field. -/
theorem LMatrix_mul_UMatrix_xOfU_of_Ioo {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) {u : K} (hu0 : 0 < u) (hu1 : u < 1) :
    LMatrix n (xOfU u) * UMatrix n (xOfU u) = catalanParamMatrix n (xOfU u) := by
  have hu2 : 1 + u ≠ 0 := (by linarith : (0 : K) < 1 + u).ne'
  refine LMatrix_mul_UMatrix_xOfU n hu2 fun r _ ↦ ?_
  have hlt : u ^ (2 * r + 1) < 1 := pow_lt_one₀ hu0.le hu1 (Nat.succ_ne_zero _)
  exact (sub_pos.mpr hlt).ne'

end SumEvaluation

end Papers.arxiv_2104_03921
