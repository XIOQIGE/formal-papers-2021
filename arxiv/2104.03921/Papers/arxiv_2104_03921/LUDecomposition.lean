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

public import Papers.arxiv_2104_03921.PartialFractions

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LU-Decomposition of the Parametrized Catalan-Sum Matrix

This module lifts the auxiliary-variable matrix factorization from `PartialFractions.lean` to the
polynomial ring `ℚ[X]` via infinitely many rational parameters `x = -u / (1 + u)^2` with
`u ∈ (0, 1) ∩ ℚ`, and thereby establishes the main LU-decomposition theorem of `arXiv:2104.03921`
over every field of characteristic zero (whenever the diagonal polynomials `g(1), …, g(n)` are
nonzero), together with the unconditional specialization for `x ≥ 0` and concrete non-vacuity
checks. All results are proved under standard Lean axioms.

## Main declarations

* `gDenomPoly`, `luClearedPoly`, `catalanEntryPoly`: polynomial representations of the cleared
  denominator product, the cleared `(L * U)[i, j]` entry, and `C_{i+j} + X * C_{i+j+1}` in `ℚ[X]`.
* `luClearedPoly_eq`: polynomial identity `luClearedPoly i j = gDenomPoly (min i j) *`
  `catalanEntryPoly i j` in `ℚ[X]`.
* `LMatrix_mul_UMatrix_eq_catalanParamMatrix`: `LMatrix n x * UMatrix n x = catalanParamMatrix n x`
  over any field `K` of characteristic zero with `gVal (k + 1) x ≠ 0` for all `k : Fin n`.
* `catalanParamMatrix_LU_decomposition`: full LU-decomposition package combining lower
  unitriangularity of `L`, upper triangularity and diagonal formula of `U`, and `L * U = M(x)`.
* `LMatrix_mul_UMatrix_eq_catalanParamMatrix_of_nonneg`: specialization to any strictly ordered
  field with `0 ≤ x` (no separate nonvanishing assumption on `g`).
* `lu_witness_dim2_at_one`: concrete `2 × 2` evaluation witness at `x = 1` over `ℚ`.

## Source correspondence

* `main.tex` (arXiv:2104.03921): Section 1 (Theorem: explicit
  LU-decomposition `L * U = M` with `L[i, k] = F(k, i) / g(k)` and `U[k, j] = F(k, j) / g(k - 1)`)
  and Section 2 (lifting from small `u` back to the `x`-variable).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03921

open Finset Polynomial

section PolynomialLift

/-- The cleared denominator polynomial `∏ k ≤ m, g(k + 1) * g(k)` in `ℚ[X]`. -/
noncomputable def gDenomPoly (m : ℕ) : ℚ[X] :=
  ∏ k ∈ Finset.range (m + 1), (gPoly (k + 1) * gPoly k)

/-- Unfolding lemma for `gDenomPoly`. -/
theorem gDenomPoly_def (m : ℕ) :
    gDenomPoly m = ∏ k ∈ Finset.range (m + 1), (gPoly (k + 1) * gPoly k) := by
  rfl

/-- The denominator-cleared `(i, j)` entry polynomial of `L * U` in `ℚ[X]` (0-based indices). -/
noncomputable def luClearedPoly (i j : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (min i j + 1),
    FPoly (k + 1) (i + 1) * FPoly (k + 1) (j + 1) *
      ∏ r ∈ (Finset.range (min i j + 1)).erase k, (gPoly (r + 1) * gPoly r)

/-- Unfolding lemma for `luClearedPoly`. -/
theorem luClearedPoly_def (i j : ℕ) :
    luClearedPoly i j =
      ∑ k ∈ Finset.range (min i j + 1),
        FPoly (k + 1) (i + 1) * FPoly (k + 1) (j + 1) *
          ∏ r ∈ (Finset.range (min i j + 1)).erase k, (gPoly (r + 1) * gPoly r) := by
  rfl

/-- The `(i, j)` entry polynomial `C_{i+j} + X * C_{i+j+1}` in `ℚ[X]` (0-based indices). -/
noncomputable def catalanEntryPoly (i j : ℕ) : ℚ[X] :=
  C (catalan (i + j) : ℚ) + X * C (catalan (i + j + 1) : ℚ)

/-- Unfolding lemma for `catalanEntryPoly`. -/
theorem catalanEntryPoly_def (i j : ℕ) :
    catalanEntryPoly i j = C (catalan (i + j) : ℚ) + X * C (catalan (i + j + 1) : ℚ) := by
  rfl

private theorem eval₂_gPoly {K : Type*} [Field K] [CharZero K] (k : ℕ) (x : K) :
    Polynomial.eval₂ (Rat.castHom K) x (gPoly k) = gVal k x := by
  rw [gPoly_def, gVal_def, ← Polynomial.coe_eval₂RingHom, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

private theorem eval₂_FPoly {K : Type*} [Field K] [CharZero K] (k i : ℕ) (x : K) :
    Polynomial.eval₂ (Rat.castHom K) x (FPoly k i) = FVal k i x := by
  by_cases hki : k ≤ i
  · rw [FPoly_def, FVal_def]
    simp only [hki, ↓reduceIte]
    rw [← Polynomial.coe_eval₂RingHom, map_mul, map_sum]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Rat.coe_castHom,
      Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Rat.coe_castHom, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat]
    ring
  · rw [FPoly_def, FVal_def]
    simp [hki]

private theorem eval₂_gDenomPoly {K : Type*} [Field K] [CharZero K] (m : ℕ) (x : K) :
    Polynomial.eval₂ (Rat.castHom K) x (gDenomPoly m) =
      ∏ k ∈ Finset.range (m + 1), (gVal (k + 1) x * gVal k x) := by
  rw [gDenomPoly_def, ← Polynomial.coe_eval₂RingHom, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, eval₂_gPoly, eval₂_gPoly]

private theorem eval₂_catalanEntryPoly {K : Type*} [Field K] [CharZero K] (i j : ℕ) (x : K) :
    Polynomial.eval₂ (Rat.castHom K) x (catalanEntryPoly i j) =
      (catalan (i + j) : K) + x * (catalan (i + j + 1) : K) := by
  simp [catalanEntryPoly_def, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X]

private theorem eval₂_luClearedPoly {K : Type*} [Field K] [CharZero K] (i j : ℕ) (x : K)
    (hg : ∀ k ∈ Finset.range (min i j + 1), gVal (k + 1) x ≠ 0) :
    Polynomial.eval₂ (Rat.castHom K) x (luClearedPoly i j) =
      (∏ k ∈ Finset.range (min i j + 1), (gVal (k + 1) x * gVal k x)) *
        ∑ k ∈ Finset.range (min i j + 1),
          (FVal (k + 1) (i + 1) x * FVal (k + 1) (j + 1) x) /
            (gVal (k + 1) x * gVal k x) := by
  rw [luClearedPoly_def, ← Polynomial.coe_eval₂RingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_mul, eval₂_FPoly,
    eval₂_FPoly, ← Polynomial.coe_eval₂RingHom, map_prod]
  have hprod :
      ∏ r ∈ (Finset.range (min i j + 1)).erase k,
          Polynomial.eval₂RingHom (Rat.castHom K) x (gPoly (r + 1) * gPoly r) =
        ∏ r ∈ (Finset.range (min i j + 1)).erase k, (gVal (r + 1) x * gVal r x) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, eval₂_gPoly, eval₂_gPoly]
  rw [hprod]
  have hgk1_ne : gVal (k + 1) x ≠ 0 := hg k hk
  have hgk_ne : gVal k x ≠ 0 := by
    cases k with
    | zero => simp
    | succ k' =>
      apply hg k'
      simp only [Finset.mem_range] at hk ⊢
      omega
  have hsplit := Finset.mul_prod_erase (Finset.range (min i j + 1))
    (fun r ↦ gVal (r + 1) x * gVal r x) hk
  rw [← hsplit]
  field_simp [hgk1_ne, hgk_ne]

private theorem xOfU_rat_strictAntiOn_Ioo :
    StrictAntiOn (xOfU : ℚ → ℚ) (Set.Ioo (0 : ℚ) 1) := by
  intro u hu v hv huv
  rw [xOfU_def, xOfU_def]
  have hu1 : (0 : ℚ) < 1 + u := by linarith [hu.1]
  have hv1 : (0 : ℚ) < 1 + v := by linarith [hv.1]
  have huv_prod : u * v < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hdiff :
      -u / (1 + u) ^ 2 - -v / (1 + v) ^ 2 =
        (v - u) * (1 - u * v) / ((1 + u) ^ 2 * (1 + v) ^ 2) := by
    field_simp [hu1.ne', hv1.ne']
    ring
  have hpos : (0 : ℚ) < (v - u) * (1 - u * v) / ((1 + u) ^ 2 * (1 + v) ^ 2) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (sq_pos_of_pos hu1) (sq_pos_of_pos hv1))
  linarith

private theorem infinite_image_xOfU_Ioo_rat :
    Set.Infinite {x : ℚ | ∃ u : ℚ, 0 < u ∧ u < 1 ∧ xOfU u = x} := by
  let seq : ℕ → ℚ := fun m ↦ xOfU (1 / ((m : ℚ) + 2))
  have hmem : ∀ m : ℕ, 0 < (1 / ((m : ℚ) + 2)) ∧ (1 / ((m : ℚ) + 2)) < 1 := by
    intro m
    have hm : (2 : ℚ) ≤ (m : ℚ) + 2 := by
      have : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      linarith
    refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  have hinj : Function.Injective seq := by
    intro a b hab
    by_contra hne
    have hlt_or : a < b ∨ b < a := Nat.lt_or_gt.mp hne
    rcases hlt_or with hlt | hlt
    · have hab_q : (a : ℚ) < (b : ℚ) := Nat.cast_lt.mpr hlt
      have hfrac : (1 / ((b : ℚ) + 2)) < (1 / ((a : ℚ) + 2)) := by
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hxlt := xOfU_rat_strictAntiOn_Ioo (hmem b) (hmem a) hfrac
      exact hxlt.ne hab
    · have hab_q : (b : ℚ) < (a : ℚ) := Nat.cast_lt.mpr hlt
      have hfrac : (1 / ((a : ℚ) + 2)) < (1 / ((b : ℚ) + 2)) := by
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hxlt := xOfU_rat_strictAntiOn_Ioo (hmem a) (hmem b) hfrac
      exact hxlt.ne' hab
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro x ⟨m, rfl⟩
  exact ⟨1 / ((m : ℚ) + 2), (hmem m).1, (hmem m).2, rfl⟩

/-- Exact polynomial identity in `ℚ[X]` underlying the `(i, j)` entry of `L * U = M(x)`. -/
theorem luClearedPoly_eq (i j : ℕ) :
    luClearedPoly i j = gDenomPoly (min i j) * catalanEntryPoly i j := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine infinite_image_xOfU_Ioo_rat.mono ?_
  rintro x ⟨u, hu0, hu1, rfl⟩
  change Polynomial.eval (xOfU u) (luClearedPoly i j) =
    Polynomial.eval (xOfU u) (gDenomPoly (min i j) * catalanEntryPoly i j)
  have hhom : Rat.castHom ℚ = RingHom.id ℚ := Subsingleton.elim _ _
  have heval_eq : ∀ p : ℚ[X], Polynomial.eval (xOfU u) p =
      Polynomial.eval₂ (Rat.castHom ℚ) (xOfU u) p := by
    intro p
    rw [hhom, Polynomial.eval₂_id]
  rw [heval_eq, heval_eq, Polynomial.eval₂_mul, eval₂_gDenomPoly, eval₂_catalanEntryPoly]
  have hg : ∀ k ∈ Finset.range (min i j + 1), gVal (k + 1) (xOfU u) ≠ 0 :=
    fun k _ ↦ gVal_xOfU_ne_zero_of_lt_one (k + 1) hu0 hu1
  rw [eval₂_luClearedPoly i j (xOfU u) hg]
  congr 1
  let n : ℕ := max i j + 1
  have hi_lt : i < n := by omega
  have hj_lt : j < n := by omega
  have hmat := congrFun (congrFun (LMatrix_mul_UMatrix_xOfU_of_Ioo n hu0 hu1) ⟨i, hi_lt⟩) ⟨j, hj_lt⟩
  rw [LMatrix_mul_UMatrix_apply, catalanParamMatrix_apply] at hmat
  exact hmat

end PolynomialLift

section MainTheorem

/-- Main matrix factorization identity `L * U = M(x)` over any field `K` of characteristic zero
whenever `g(1, x), …, g(n, x)` are nonzero. -/
theorem LMatrix_mul_UMatrix_eq_catalanParamMatrix {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (x : K) (hg : ∀ k : Fin n, gVal (k.1 + 1) x ≠ 0) :
    LMatrix n x * UMatrix n x = catalanParamMatrix n x := by
  ext i j
  rw [LMatrix_mul_UMatrix_apply, catalanParamMatrix_apply]
  have hg_range : ∀ k ∈ Finset.range (min i.1 j.1 + 1), gVal (k + 1) x ≠ 0 := by
    intro k hk
    have hkn : k < n := by
      have hk' := Finset.mem_range.mp hk
      have hi := i.isLt
      omega
    exact hg ⟨k, hkn⟩
  have hpoly := congrArg (Polynomial.eval₂ (Rat.castHom K) x) (luClearedPoly_eq i.1 j.1)
  rw [eval₂_luClearedPoly i.1 j.1 x hg_range, Polynomial.eval₂_mul, eval₂_gDenomPoly,
    eval₂_catalanEntryPoly] at hpoly
  have hprod_ne : ∏ k ∈ Finset.range (min i.1 j.1 + 1), (gVal (k + 1) x * gVal k x) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ mul_ne_zero (hg_range k hk) ?_
    cases k with
    | zero => simp
    | succ k' =>
      apply hg_range k'
      simp only [Finset.mem_range] at hk ⊢
      omega
  exact mul_left_cancel₀ hprod_ne hpoly

/-- Full LU-decomposition theorem for the parametrized Catalan-sum matrix `catalanParamMatrix n x`:
`L` is unit lower triangular, `U` is upper triangular with diagonal `g(k + 1) / g(k)`, and
`L * U = catalanParamMatrix n x`. -/
theorem catalanParamMatrix_LU_decomposition {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (x : K) (hg : ∀ k : Fin n, gVal (k.1 + 1) x ≠ 0) :
    (LMatrix n x).IsLowerTriangular ∧
      (LMatrix n x).BlockUnitriangular OrderDual.toDual ∧
      (UMatrix n x).IsUpperTriangular ∧
      (∀ k : Fin n, UMatrix n x k k = gVal (k.1 + 1) x / gVal k.1 x) ∧
      LMatrix n x * UMatrix n x = catalanParamMatrix n x :=
  ⟨LMatrix_isLowerTriangular n x,
    LMatrix_blockUnitriangular n x hg,
    UMatrix_isUpperTriangular n x,
    UMatrix_diag n x,
    LMatrix_mul_UMatrix_eq_catalanParamMatrix n x hg⟩

/-- In any strictly ordered field with `0 ≤ x`, the diagonal polynomials `g(k + 1, x)` are
automatically positive, so `LMatrix n x * UMatrix n x = catalanParamMatrix n x` holds
unconditionally. -/
theorem LMatrix_mul_UMatrix_eq_catalanParamMatrix_of_nonneg {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) {x : K} (hx : 0 ≤ x) :
    LMatrix n x * UMatrix n x = catalanParamMatrix n x :=
  LMatrix_mul_UMatrix_eq_catalanParamMatrix n x fun k ↦ gVal_ne_zero_of_nonneg (k.1 + 1) hx

/-- Concrete intended-domain non-vacuity check: at `n = 2` and `x = 1` over `ℚ`, the hypotheses of
`catalanParamMatrix_LU_decomposition` hold, `M(1)` has entries `[[2, 3], [3, 7]]`, and
`L * U = M(1)`. -/
theorem lu_witness_dim2_at_one :
    (∀ k : Fin 2, gVal (k.1 + 1) (1 : ℚ) ≠ 0) ∧
      catalanParamMatrix 2 (1 : ℚ) 0 0 = 2 ∧
      catalanParamMatrix 2 (1 : ℚ) 0 1 = 3 ∧
      catalanParamMatrix 2 (1 : ℚ) 1 0 = 3 ∧
      catalanParamMatrix 2 (1 : ℚ) 1 1 = 7 ∧
      LMatrix 2 (1 : ℚ) * UMatrix 2 (1 : ℚ) = catalanParamMatrix 2 (1 : ℚ) := by
  have hg : ∀ k : Fin 2, gVal (k.1 + 1) (1 : ℚ) ≠ 0 :=
    fun k ↦ gVal_ne_zero_of_nonneg (k.1 + 1) zero_le_one
  refine ⟨hg, ?_, ?_, ?_, ?_, LMatrix_mul_UMatrix_eq_catalanParamMatrix 2 1 hg⟩ <;>
    simp [catalanParamMatrix_apply, catalan_zero, catalan_one, catalan_two, catalan_three] <;>
    norm_num

end MainTheorem

end Papers.arxiv_2104_03921
