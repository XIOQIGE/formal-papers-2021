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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2104_03921.Defs
public import TauCeti.LinearAlgebra.Matrix.LDU

import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary-Variable Simplifications for `g(k)`, `F(k, j)`, `L`, and `U`

This module establishes the auxiliary-variable bijection between `x` and `u`, simplifies the
reciprocal Fibonacci sums `fibRecipVal`, `gVal`, and `FVal` under `x = -u / (1 + u)^2`, verifies
the diagonal identity `F(k, k) = g(k)` (yielding unitriangularity of `L` and the diagonal entries
of `U`), and proves the partial-fraction decomposition of `1 / (g(k) * g(k - 1))`. All results are
proved under standard Lean axioms.

## Main declarations

* `uOfX`, `xOfU_uOfX`, `uOfX_xOfU`, `xOfU_strictAntiOn`, `xOfU_mem_Ioi`, `xOfU_bijOn`: the inverse
  map `u = (-1 - 2x + √(1 + 4x)) / (2x)` and bijection between `(-1, 1) \ {0}` and
  `(-1/4, ∞) \ {0}`.
* `fibRecipVal_add_two`, `fibRecipVal_xOfU`, `gVal_xOfU`, `gVal_xOfU_ne_zero_of_lt_one`:
  two-step recurrence and closed-form rational expressions for `fibRecipVal` and `gVal`.
* `aCoeff`, `bCoeff`, `FVal_xOfU`: simplified closed form of `F(k, j)` in terms of `u`.
* `FVal_diag_eq_gVal`, `LMatrix_diag`, `LMatrix_blockUnitriangular`, `UMatrix_diag`: the diagonal
  identity `F(k, k) = g(k)`, unitriangularity of `L`, and `U[k, k] = g(k) / g(k - 1)`.
* `inv_gVal_mul_gVal_pred_xOfU`: partial-fraction formula for `1 / (g(k) * g(k - 1))`.

## Source correspondence

* `main.tex` (arXiv:2104.03921): Section 2 (auxiliary substitution
  `x = -u / (1 + u)^2` and inverse `u = (-1 - 2x + √(1 + 4x)) / (2x)`, bijection for small `x`
  and `u`, closed forms of `g(k)` and `F(k, j)`, diagonal identity `F(k, k) = g(k)`, `L` having
  `1`s on the main diagonal, and the partial-fraction identity for `1 / (g(k) * g(k - 1))`) and
  Section 3 (diagonal entries `U[k, k] = g(k) / g(k - 1)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03921

open Finset

section AuxiliaryBijection

/-- The inverse auxiliary substitution `u = (-1 - 2x + √(1 + 4x)) / (2x)` on `ℝ`. -/
noncomputable def uOfX (x : ℝ) : ℝ :=
  (-1 - 2 * x + Real.sqrt (1 + 4 * x)) / (2 * x)

/-- Unfolding lemma for `uOfX`. -/
theorem uOfX_def (x : ℝ) : uOfX x = (-1 - 2 * x + Real.sqrt (1 + 4 * x)) / (2 * x) := by
  rfl

/-- Applying `xOfU` after `uOfX` recovers `x` on `(-1 / 4, ∞) \ {0}`. -/
theorem xOfU_uOfX {x : ℝ} (hx4 : -1 / 4 < x) (hx0 : x ≠ 0) : xOfU (uOfX x) = x := by
  rw [xOfU_def, uOfX_def]
  have h14 : 0 < 1 + 4 * x := by linarith
  set s : ℝ := Real.sqrt (1 + 4 * x) with hs_def
  have hs_sq : s ^ 2 = 1 + 4 * x := Real.sq_sqrt h14.le
  have hs_ne_one : s ≠ 1 := by
    intro h1
    rw [h1, one_pow] at hs_sq
    exact hx0 (by linarith)
  have h2x : (2 : ℝ) * x ≠ 0 := mul_ne_zero two_ne_zero hx0
  have h1u : 1 + (-1 - 2 * x + s) / (2 * x) = (s - 1) / (2 * x) := by
    rw [one_add_div h2x]
    ring
  have hs1 : (s - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr hs_ne_one
  rw [h1u]
  field_simp [h2x, hs1]
  nlinarith [hs_sq]

/-- Applying `uOfX` after `xOfU` recovers `u` on `(-1, 1) \ {0}`. -/
theorem uOfX_xOfU {u : ℝ} (hu_lo : -1 < u) (hu_hi : u < 1) (hu0 : u ≠ 0) :
    uOfX (xOfU u) = u := by
  rw [uOfX_def, xOfU_def]
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1u_ne : (1 + u : ℝ) ≠ 0 := h1u.ne'
  have hrad : 1 + 4 * (-u / (1 + u) ^ 2) = ((1 - u) / (1 + u)) ^ 2 := by
    field_simp [h1u_ne]
    ring
  rw [hrad, Real.sqrt_sq (div_nonneg h1mu.le h1u.le)]
  have hx_ne : 2 * (-u / (1 + u) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.mpr hu0) (pow_ne_zero 2 h1u_ne))
  field_simp [h1u_ne, hx_ne]
  ring

/-- The map `u ↦ -u / (1 + u)^2` is strictly antitone on `(-1, 1)`. -/
theorem xOfU_strictAntiOn : StrictAntiOn (xOfU : ℝ → ℝ) (Set.Ioo (-1) 1) := by
  intro u hu v hv huv
  rw [xOfU_def, xOfU_def]
  have hu1 : 0 < 1 + u := by linarith [hu.1]
  have hv1 : 0 < 1 + v := by linarith [hv.1]
  have huv_prod : u * v < 1 := by
    have habs : |u * v| < 1 := by
      rw [abs_mul]
      have hau : |u| < 1 := abs_lt.mpr ⟨hu.1, hu.2⟩
      have hav : |v| < 1 := abs_lt.mpr ⟨hv.1, hv.2⟩
      nlinarith [abs_nonneg u, abs_nonneg v]
    exact (abs_lt.mp habs).2
  have hdiff :
      -u / (1 + u) ^ 2 - -v / (1 + v) ^ 2 =
        (v - u) * (1 - u * v) / ((1 + u) ^ 2 * (1 + v) ^ 2) := by
    field_simp [hu1.ne', hv1.ne']
    ring
  have hpos : 0 < (v - u) * (1 - u * v) / ((1 + u) ^ 2 * (1 + v) ^ 2) := by
    have hnum : 0 < (v - u) * (1 - u * v) := mul_pos (by linarith) (by linarith)
    have hden : 0 < (1 + u) ^ 2 * (1 + v) ^ 2 := mul_pos (sq_pos_of_pos hu1) (sq_pos_of_pos hv1)
    exact div_pos hnum hden
  linarith

/-- For every `u ∈ (-1, 1)`, the auxiliary variable satisfies `-1 / 4 < xOfU u`. -/
theorem xOfU_mem_Ioi {u : ℝ} (hu_lo : -1 < u) (hu_hi : u < 1) : -1 / 4 < xOfU u := by
  rw [xOfU_def]
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hdiff : -u / (1 + u) ^ 2 - (-1 / 4) = (1 - u) ^ 2 / (4 * (1 + u) ^ 2) := by
    field_simp [h1u.ne']
    ring
  have hpos : 0 < (1 - u) ^ 2 / (4 * (1 + u) ^ 2) := by
    exact div_pos (sq_pos_of_pos h1mu) (by positivity)
  linarith

/-- `xOfU` is a bijection from `(-1, 1) \ {0}` onto `(-1 / 4, ∞) \ {0}`, with inverse `uOfX`. -/
theorem xOfU_bijOn :
    Set.BijOn (xOfU : ℝ → ℝ) (Set.Ioo (-1 : ℝ) 1 \ {0}) (Set.Ioi (-1 / 4 : ℝ) \ {0}) := by
  refine ⟨?_, xOfU_strictAntiOn.injOn.mono Set.sdiff_subset, ?_⟩
  · intro u hu
    refine ⟨xOfU_mem_Ioi hu.1.1 hu.1.2, ?_⟩
    rw [Set.mem_singleton_iff, xOfU_def]
    have h1u : (1 + u : ℝ) ≠ 0 := by linarith [hu.1.1]
    exact div_ne_zero (neg_ne_zero.mpr hu.2) (pow_ne_zero 2 h1u)
  · intro x hx
    have hx4 : -1 / 4 < x := hx.1
    have hx0 : x ≠ 0 := hx.2
    refine ⟨uOfX x, ?_, xOfU_uOfX hx4 hx0⟩
    have h14 : 0 < 1 + 4 * x := by linarith
    set s : ℝ := Real.sqrt (1 + 4 * x) with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h14
    have hs_sq : s ^ 2 = 1 + 4 * x := Real.sq_sqrt h14.le
    have h2x : (2 : ℝ) * x ≠ 0 := mul_ne_zero two_ne_zero hx0
    have hs1_pos : 0 < s + 1 := by linarith
    have hu_add : uOfX x + 1 = 2 / (s + 1) := by
      rw [uOfX_def, ← hs_def, div_add_one h2x, div_eq_div_iff h2x hs1_pos.ne']
      nlinarith [hs_sq]
    have hu_sub : 1 - uOfX x = 2 * s / (s + 1) := by
      rw [uOfX_def, ← hs_def, one_sub_div h2x, div_eq_div_iff h2x hs1_pos.ne']
      nlinarith [hs_sq]
    have hu_lo : -1 < uOfX x := by
      have : (0 : ℝ) < 2 / (s + 1) := by positivity
      linarith
    have hu_hi : uOfX x < 1 := by
      have : (0 : ℝ) < 2 * s / (s + 1) := by positivity
      linarith
    have hu_ne : uOfX x ≠ 0 := by
      intro h0
      have hxeq := xOfU_uOfX hx4 hx0
      rw [h0, xOfU_zero] at hxeq
      exact hx0 hxeq.symm
    exact ⟨⟨hu_lo, hu_hi⟩, hu_ne⟩

end AuxiliaryBijection

section ReciprocalFibonacci

private theorem fibRecipVal_eq_sum_range_of_le {R : Type*} [Semiring R] {m N : ℕ}
    (hN : m / 2 + 1 ≤ N) (x : R) :
    fibRecipVal m x = ∑ r ∈ Finset.range N, ((m - r).choose r : R) * x ^ r := by
  rw [fibRecipVal_def]
  refine Finset.sum_subset (Finset.range_mono hN) ?_
  intro r _ hr
  rw [Finset.mem_range, not_lt] at hr
  have hlt : m - r < r := by omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]

/-- The reciprocal Fibonacci sums satisfy the two-step recurrence
`h_{m + 2}(x) = h_{m + 1}(x) + x * h_m(x)` in any commutative semiring. -/
theorem fibRecipVal_add_two {R : Type*} [CommSemiring R] (m : ℕ) (x : R) :
    fibRecipVal (m + 2) x = fibRecipVal (m + 1) x + x * fibRecipVal m x := by
  have hm2 : (m + 2) / 2 + 1 = m / 2 + 2 := by omega
  have hm1 : (m + 1) / 2 + 1 ≤ m / 2 + 2 := by omega
  rw [fibRecipVal_def (m + 2) x, hm2, fibRecipVal_eq_sum_range_of_le hm1 x, fibRecipVal_def m x]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hsub1 : m + 2 - (r + 1) = (m - r) + 1 := by omega
  have hsub2 : m + 1 - (r + 1) = m - r := by omega
  rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- Closed form of the reciprocal Fibonacci sum under `x = -u / (1 + u)^2`:
`h_m(xOfU u) = (1 - u^(m + 1)) / ((1 - u) * (1 + u)^m)`. -/
theorem fibRecipVal_xOfU {K : Type*} [Field K] (m : ℕ) {u : K}
    (hu1 : 1 - u ≠ 0) (hu2 : 1 + u ≠ 0) :
    fibRecipVal m (xOfU u) = (1 - u ^ (m + 1)) / ((1 - u) * (1 + u) ^ m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      simp [hu1]
    | 1 =>
      rw [fibRecipVal_one]
      field_simp [hu1, hu2]
      ring
    | m + 2 =>
      rw [fibRecipVal_add_two, ih (m + 1) (by omega), ih m (by omega), xOfU_def]
      field_simp [hu1, hu2]
      ring

/-- Closed form of `g(k)` under `x = -u / (1 + u)^2`:
`g(k) = (1 - u^(2k + 1)) / ((1 - u) * (1 + u)^(2k))`. -/
theorem gVal_xOfU {K : Type*} [Field K] (k : ℕ) {u : K}
    (hu1 : 1 - u ≠ 0) (hu2 : 1 + u ≠ 0) :
    gVal k (xOfU u) = (1 - u ^ (2 * k + 1)) / ((1 - u) * (1 + u) ^ (2 * k)) := by
  rw [gVal_eq_fibRecipVal, fibRecipVal_xOfU (2 * k) hu1 hu2]

/-- For `0 < u < 1` in a strictly ordered field, `g(k)` evaluated at `xOfU u` is nonzero. -/
theorem gVal_xOfU_ne_zero_of_lt_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {u : K} (hu0 : 0 < u) (hu1 : u < 1) : gVal k (xOfU u) ≠ 0 := by
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have h1pu : 0 < 1 + u := by linarith
  rw [gVal_xOfU k h1mu.ne' h1pu.ne']
  have hpow : u ^ (2 * k + 1) < 1 := pow_lt_one₀ hu0.le hu1 (Nat.succ_ne_zero (2 * k))
  exact div_ne_zero (sub_pos.mpr hpow).ne' (mul_ne_zero h1mu.ne' (pow_ne_zero _ h1pu.ne'))

end ReciprocalFibonacci

section FSimplification

/-- The rational coefficient of `(1 - u^(2k)) / ((1 - u) * (1 + u)^(2k - 1))` in the simplified
form of `F(k, j)`. -/
def aCoeff (k j : ℕ) : ℚ :=
  if k ≤ j then
    ((2 * j).choose (j - k) : ℚ) * ((2 * (k : ℚ) ^ 2 - j) / (2 * j * (2 * j - 1)))
  else 0

/-- Unfolding lemma for `aCoeff`. -/
theorem aCoeff_def (k j : ℕ) :
    aCoeff k j =
      if k ≤ j then
        ((2 * j).choose (j - k) : ℚ) * ((2 * (k : ℚ) ^ 2 - j) / (2 * j * (2 * j - 1)))
      else 0 := by
  rfl

/-- `aCoeff k j` vanishes whenever `j < k`. -/
@[simp]
theorem aCoeff_eq_zero_of_lt {k j : ℕ} (h : j < k) : aCoeff k j = 0 := by
  simp [aCoeff_def, Nat.not_le_of_gt h]

/-- The rational coefficient of `(1 + u^(2k)) / (1 + u)^(2k)` in the simplified form
of `F(k, j)`. -/
def bCoeff (k j : ℕ) : ℚ :=
  if k ≤ j then ((2 * j).choose (j - k) : ℚ) * ((k : ℚ) / (2 * j)) else 0

/-- Unfolding lemma for `bCoeff`. -/
theorem bCoeff_def (k j : ℕ) :
    bCoeff k j =
      if k ≤ j then ((2 * j).choose (j - k) : ℚ) * ((k : ℚ) / (2 * j)) else 0 := by
  rfl

/-- `bCoeff k j` vanishes whenever `j < k`. -/
@[simp]
theorem bCoeff_eq_zero_of_lt {k j : ℕ} (h : j < k) : bCoeff k j = 0 := by
  simp [bCoeff_def, Nat.not_le_of_gt h]

private theorem choose_mul_two_k_sub_r {k r : ℕ} (hr : r < k) :
    (2 * k - r) * (2 * k - 1 - r).choose r = 2 * (k - r) * (2 * k - r).choose r := by
  set a : ℕ := 2 * k - 1 - 2 * r with ha_def
  have h1 : 2 * k - 1 - r = r + a := by omega
  have h2 : 2 * k - r = r + (a + 1) := by omega
  have h3 : 2 * (k - r) = a + 1 := by omega
  rw [h1, h2, h3, Nat.choose_symm_add, Nat.choose_symm_add]
  rw [Nat.add_comm r a, show r + (a + 1) = a + r + 1 by omega,
    Nat.add_one_mul_choose_eq, mul_comm]

private theorem FCoeffInt_eq_decomp (k j r : ℕ) :
    FCoeffInt k j r =
      (2 * (k : ℤ) ^ 2 - j) * ((k : ℤ) - r) + (2 * (j : ℤ) - 1) * (k : ℤ) ^ 2 := by
  rw [FCoeffInt_def]
  ring

private theorem two_mul_sub_cast_ne_zero {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (h : b < 2 * a) : (2 * (a : K) - b) ≠ 0 := by
  have hpos : (0 : ℕ) < 2 * a - b := by omega
  have hcast : ((2 * a - b : ℕ) : K) = 2 * (a : K) - b := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  rw [← hcast]
  exact Nat.cast_ne_zero.mpr hpos.ne'

private theorem sum_k_sub_r_div_two_k_sub_r {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (x : K) :
    ∑ r ∈ Finset.range (k + 1),
      ((2 * k - r).choose r : K) / (2 * (k : K) - r) * ((k : K) - r) * x ^ r =
      (1 / 2 : K) * fibRecipVal (2 * k - 1) x := by
  rw [Finset.sum_range_succ]
  simp only [sub_self, mul_zero, zero_mul, add_zero]
  rw [fibRecipVal_def, Finset.mul_sum]
  have hlen : (2 * k - 1) / 2 + 1 = k := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hden : (2 * (k : K) - r) ≠ 0 := two_mul_sub_cast_ne_zero (by omega)
  have hnat := choose_mul_two_k_sub_r hr
  have hK :
      (2 * (k : K) - r) * ((2 * k - 1 - r).choose r : K) =
        2 * ((k : K) - r) * ((2 * k - r).choose r : K) := by
    have h := congrArg (Nat.cast (R := K)) hnat
    push_cast [Nat.cast_sub (by omega : r ≤ 2 * k),
      Nat.cast_sub (by omega : r ≤ k)] at h
    exact h
  have hK' :
      ((2 * k - r).choose r : K) * (2 * ((k : K) - r)) =
        (2 * (k : K) - r) * ((2 * k - 1 - r).choose r : K) := by
    rw [hK]
    ring
  field_simp [hden]
  calc
    ((2 * k - r).choose r : K) * 2 * ((k : K) - r) * x ^ r =
        (((2 * k - r).choose r : K) * (2 * ((k : K) - r))) * x ^ r := by ring
    _ = ((2 * (k : K) - r) * ((2 * k - 1 - r).choose r : K)) * x ^ r := by rw [hK']
    _ = (2 * (k : K) - r) * x ^ r * ((2 * k - 1 - r).choose r : K) := by ring

private theorem sum_k_div_two_k_sub_r {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (x : K) :
    ∑ r ∈ Finset.range (k + 1),
      ((2 * k - r).choose r : K) / (2 * (k : K) - r) * (k : K) * x ^ r =
      gVal k x - (1 / 2 : K) * fibRecipVal (2 * k - 1) x := by
  rw [← sum_k_sub_r_div_two_k_sub_r hk x, gVal_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hden : (2 * (k : K) - r) ≠ 0 := two_mul_sub_cast_ne_zero (by omega)
  field_simp [hden]
  ring

private theorem FVal_eq_aCoeff_add_bCoeff {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (x : K) :
    FVal k j x =
      (aCoeff k j : K) * fibRecipVal (2 * k - 1) x +
        (bCoeff k j : K) * (2 * gVal k x - fibRecipVal (2 * k - 1) x) := by
  by_cases hkj : k ≤ j
  · have hj1 : 1 ≤ j := le_trans hk hkj
    have hj_ne : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2j1_ne : (2 * (j : K) - 1) ≠ 0 := by
      simpa using two_mul_sub_cast_ne_zero (K := K) (a := j) (b := 1) (by omega)
    rw [FVal_def, aCoeff_def, bCoeff_def]
    simp only [hkj, ↓reduceIte]
    have hsum :
        ∑ r ∈ Finset.range (k + 1),
            ((2 * k - r).choose r : K) / (2 * (k : K) - r) * (FCoeffInt k j r : K) * x ^ r =
          (2 * (k : K) ^ 2 - j) * ((1 / 2 : K) * fibRecipVal (2 * k - 1) x) +
            (2 * (j : K) - 1) * (k : K) *
              (gVal k x - (1 / 2 : K) * fibRecipVal (2 * k - 1) x) := by
      rw [← sum_k_div_two_k_sub_r hk x, ← sum_k_sub_r_div_two_k_sub_r hk x,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [FCoeffInt_eq_decomp]
      push_cast
      ring
    rw [hsum]
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
    have h2j1_ne' : (j : K) * 2 - 1 ≠ 0 := by rwa [mul_comm]
    field
  · have hlt : j < k := Nat.lt_of_not_ge hkj
    rw [FVal_eq_zero_of_lt hlt, aCoeff_eq_zero_of_lt hlt, bCoeff_eq_zero_of_lt hlt]
    simp

/-- Simplified closed form of `F(k, j)` under the auxiliary substitution `x = -u / (1 + u)^2`:
`F(k, j, xOfU u) = (1 - u^(2k)) * aCoeff k j / ((1 - u) * (1 + u)^(2k - 1))`
`+ (1 + u^(2k)) * bCoeff k j / (1 + u)^(2k)`. -/
theorem FVal_xOfU {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) (j : ℕ)
    {u : K} (hu1 : 1 - u ≠ 0) (hu2 : 1 + u ≠ 0) :
    FVal k j (xOfU u) =
      (1 - u ^ (2 * k)) * (aCoeff k j : K) / ((1 - u) * (1 + u) ^ (2 * k - 1)) +
        (1 + u ^ (2 * k)) * (bCoeff k j : K) / (1 + u) ^ (2 * k) := by
  rw [FVal_eq_aCoeff_add_bCoeff hk j (xOfU u), fibRecipVal_xOfU (2 * k - 1) hu1 hu2,
    gVal_xOfU k hu1 hu2]
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  have hpow : (1 + u) ^ (2 * k) = (1 + u) ^ (2 * k - 1) * (1 + u) := by
    rw [← pow_succ, h2k]
  have hupow : u ^ (2 * k + 1) = u ^ (2 * k) * u := pow_succ u (2 * k)
  rw [h2k, hpow, hupow]
  field_simp [hu1, hu2]
  ring

end FSimplification

section DiagonalAndTriangularity

private theorem FCoeffInt_diag (k r : ℕ) :
    FCoeffInt k k r = (k : ℤ) * (2 * (k : ℤ) - 1) * (2 * (k : ℤ) - r) := by
  rw [FCoeffInt_def]
  ring

/-- Along the diagonal `i = k ≥ 1`, `F(k, k)` collapses to `g(k)`. -/
theorem FVal_diag_eq_gVal {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) (x : K) :
    FVal k k x = gVal k x := by
  rw [FVal_def, gVal_def]
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
    Finset.mul_sum]
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k1_ne : (2 * (k : K) - 1) ≠ 0 := by
    simpa using two_mul_sub_cast_ne_zero (K := K) (a := k) (b := 1) (by omega)
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hden : (2 * (k : K) - r) ≠ 0 := two_mul_sub_cast_ne_zero (by omega)
  rw [FCoeffInt_diag]
  push_cast
  have h1 : (1 : K) / ((k : K) * (2 * (k : K) - 1)) *
      (((2 * k - r).choose r : K) / (2 * (k : K) - r) *
        ((k : K) * (2 * (k : K) - 1) * (2 * (k : K) - r)) * x ^ r) =
      ((2 * k - r).choose r : K) * x ^ r *
        (((k : K) * (2 * (k : K) - 1)) / ((k : K) * (2 * (k : K) - 1))) *
        ((2 * (k : K) - r) / (2 * (k : K) - r)) := by
    ring
  rw [h1, div_self (mul_ne_zero hk_ne h2k1_ne), div_self hden, mul_one, mul_one]

/-- Whenever `g(i + 1, x) ≠ 0`, the `(i, i)` diagonal entry of `LMatrix n x` equals `1`. -/
theorem LMatrix_diag {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) (i : Fin n)
    (hg : gVal (i.1 + 1) x ≠ 0) : LMatrix n x i i = 1 := by
  rw [LMatrix_apply, FVal_diag_eq_gVal (Nat.succ_pos i.1) x, div_self hg]

/-- Whenever all `g(k + 1, x)` are nonzero for `k : Fin n`, `LMatrix n x` is unit lower
triangular (`BlockUnitriangular OrderDual.toDual`). -/
theorem LMatrix_blockUnitriangular {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K)
    (hg : ∀ k : Fin n, gVal (k.1 + 1) x ≠ 0) :
    (LMatrix n x).BlockUnitriangular OrderDual.toDual := by
  rw [Matrix.blockUnitriangular_iff]
  refine ⟨LMatrix_isLowerTriangular n x, fun i j hij ↦ ?_⟩
  have hEq : i = j := OrderDual.toDual.injective hij
  subst hEq
  rw [Matrix.one_apply_eq, LMatrix_diag n x i (hg i)]

/-- The `(k, k)` diagonal entry of `UMatrix n x` equals `g(k + 1, x) / g(k, x)`. -/
theorem UMatrix_diag {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) (k : Fin n) :
    UMatrix n x k k = gVal (k.1 + 1) x / gVal k.1 x := by
  rw [UMatrix_apply, FVal_diag_eq_gVal (Nat.succ_pos k.1) x]

end DiagonalAndTriangularity

section PartialFraction

/-- Partial-fraction decomposition of `1 / (g(k) * g(k - 1))` under `x = -u / (1 + u)^2`:
`1 / (g(k) * g(k - 1)) = (1 - u) * (1 + u)^(4k - 3) *`
`(1 / (1 - u^(2k - 1)) - u^2 / (1 - u^(2k + 1)))`. -/
theorem inv_gVal_mul_gVal_pred_xOfU {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {u : K}
    (hu1 : 1 - u ≠ 0) (hu2 : 1 + u ≠ 0)
    (h1 : 1 - u ^ (2 * k + 1) ≠ 0) (h2 : 1 - u ^ (2 * k - 1) ≠ 0) :
    1 / (gVal k (xOfU u) * gVal (k - 1) (xOfU u)) =
      (1 - u) * (1 + u) ^ (4 * k - 3) *
        (1 / (1 - u ^ (2 * k - 1)) - u ^ 2 / (1 - u ^ (2 * k + 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub1 : m + 1 - 1 = m := by omega
  have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hsub3 : 4 * (m + 1) - 3 = 4 * m + 1 := by omega
  have hadd1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  rw [hsub2] at h2
  rw [hadd1] at h1
  rw [hsub1, hsub2, hsub3, hadd1]
  rw [gVal_xOfU (m + 1) hu1 hu2, gVal_xOfU m hu1 hu2]
  have hpow1 : (1 + u) ^ (2 * (m + 1)) = (1 + u) ^ (2 * m) * (1 + u) ^ 2 := by
    rw [← pow_add]
    congr 1
  have hpow2 : (1 + u) ^ (4 * m + 1) = (1 + u) ^ (2 * m) * (1 + u) ^ (2 * m) * (1 + u) := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have hupow : u ^ (2 * m + 3) = u ^ (2 * m + 1) * u ^ 2 := by
    rw [← pow_add]
  rw [hupow] at h1
  rw [hadd1, hpow1, hpow2, hupow]
  field

end PartialFraction

end Papers.arxiv_2104_03921
