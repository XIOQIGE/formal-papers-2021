module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2111_03213.Preliminaries
public import Papers.arxiv_2111_03213.SrinivasanBasis

import Mathlib.Tactic.FinCases

/-!
# Full-Rank Nullspace Basis and the Slice Fourier Transform

This module formalizes full-rank surjectivity of the downward operator $P^{\downarrow}_{n, k}$,
the orthonormal basis of $\ker P^{\downarrow}_{n, k}$, and the slice Fourier transform with
Fourier inversion and Parseval's identity for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`):

1. **Injectivity of `upOp`, full row rank of `downOp`, and nullspace basis**:
   `upOp_injective` for `2 * k + 1 ≤ n`, `downOp_surjective` for `1 ≤ k` and `2 * k ≤ n + 1`,
   `kerDownOpBasisVec`, and complete orthonormal basis `kerDownOpOrthonormalBasis` of
   `LinearMap.ker (downOp (α := Fin n) k)`.
2. **Slice Fourier coefficients, inversion, and Parseval's identity**:
   `sliceFourierCoeff` on `Space (Fin n) k` (explicitly guarded by
   $k \le n \wedge S \in \mathcal{H}_{n, \min\{k, n - k\}}$ so empty slices and non-ballot subsets
   evaluate to `0`), linearity, `fourier_inversion_slice`, and Parseval's identities
   (`sum_sliceFourierCoeff_sq_ballotSubsets`, `sum_sliceFourierCoeff_sq`).
3. **Boolean-slice wrappers and concrete non-vacuity checks**:
   `toSliceSpace` and `boolSliceFourierCoeff` on `BoolSlice n k → ℝ`, Parseval's identity for
   `{-1, 1}`-valued functions (`sum_boolSliceFourierCoeff_sq_of_pm_one`), and explicit
   `n = 4, k = 2` eigenvector and squared-norm checks (`chiVec_pair_one_three_benchmark`).

## Main declarations

- `Papers.arxiv_2111_03213.upOp_injective`, `Papers.arxiv_2111_03213.downOp_surjective`,
  `Papers.arxiv_2111_03213.kerDownOpBasisVec`,
  `Papers.arxiv_2111_03213.orthonormal_kerDownOpBasisVec`,
  `Papers.arxiv_2111_03213.kerDownOpOrthonormalBasis`: full-rank surjectivity and nullspace
  orthonormal basis.
- `Papers.arxiv_2111_03213.sliceFourierCoeff`,
  `Papers.arxiv_2111_03213.sliceFourierCoeff_eq_inner_sliceBasisVec`,
  `Papers.arxiv_2111_03213.sliceFourierCoeff_eq_repr`,
  `Papers.arxiv_2111_03213.fourier_inversion_slice`,
  `Papers.arxiv_2111_03213.sum_sliceFourierCoeff_sq_ballotSubsets`,
  `Papers.arxiv_2111_03213.sum_sliceFourierCoeff_sq`: slice Fourier transform, inversion, and
  Parseval's identity.
- `Papers.arxiv_2111_03213.toSliceSpace`, `Papers.arxiv_2111_03213.boolSliceFourierCoeff`,
  `Papers.arxiv_2111_03213.sum_boolSliceFourierCoeff_sq`,
  `Papers.arxiv_2111_03213.sum_boolSliceFourierCoeff_sq_of_pm_one`,
  `Papers.arxiv_2111_03213.chiVec_pair_one_three_benchmark`: Boolean-slice Fourier transform,
  Parseval's identity, and concrete `n = 4, k = 2` benchmark.

## Source correspondence

From Shravas Rao, *"The Fourier Transform of Restrictions of Functions on the Slice"*,
`arXiv:2111.03213v1` (`slicenew.tex`):

- Section 3.1, full rank of $P^{\downarrow}_{n, k}$ and nullspace basis (`slicenew.tex`,
  lines 264, 332–333, 386, 415–416): `upOp_injective`, `downOp_surjective`, `kerDownOpBasisVec`,
  `orthonormal_kerDownOpBasisVec`, `kerDownOpOrthonormalBasis`.
- Section 1 & Section 3.2, Fourier transform definition (`slicenew.tex`, lines 158–159, 564–571):
  `sliceFourierCoeff`, `toSliceSpace`, `boolSliceFourierCoeff`, `fourier_inversion_slice`,
  `sum_sliceFourierCoeff_sq`, `sum_boolSliceFourierCoeff_sq_of_pm_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset Johnson
open scoped RealInnerProductSpace

/-! ### 1. Injectivity of `upOp`, Surjectivity of `downOp`, and Nullspace Basis -/

/-- Injectivity of `upOp k` on `Space (Fin n) k` whenever `2 * k + 1 ≤ n`. -/
theorem upOp_injective {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    Function.Injective (upOp (α := Fin n) k) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hkn : k ≤ n := by omega
  have hw : wedgeOp k u = 0 := by rw [wedgeOp_apply, hu, map_zero]
  have hrepr : ∀ S : {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))},
      (sliceOrthonormalBasis hkn).repr u S = 0 := fun S ↦ by
    obtain ⟨hcard, hbal⟩ := mem_ballotSubsets.mp S.2
    have hSk : #S.1 ≤ k := hcard.trans (min_le_left _ _)
    have h1 : 0 < (n : ℝ) - k - #S.1 := by
      have : (k : ℝ) + #S.1 + 1 ≤ n := by exact_mod_cast (by omega : k + #S.1 + 1 ≤ n)
      linarith
    have h2 : 0 < (k : ℝ) - #S.1 + 1 := by
      have : (#S.1 : ℝ) ≤ k := by exact_mod_cast hSk
      linarith
    have heig_ne : ((n : ℝ) - k - #S.1) * ((k : ℝ) - #S.1 + 1) ≠ 0 :=
      mul_ne_zero h1.ne' h2.ne'
    have hinner :
        (((n : ℝ) - k - #S.1) * ((k : ℝ) - #S.1 + 1)) * ⟪sliceBasisVec n k S.1, u⟫ = 0 := by
      calc (((n : ℝ) - k - #S.1) * ((k : ℝ) - #S.1 + 1)) * ⟪sliceBasisVec n k S.1, u⟫
          = ⟪(((n : ℝ) - k - #S.1) * ((k : ℝ) - #S.1 + 1)) • sliceBasisVec n k S.1, u⟫ := by
            rw [inner_smul_left, conj_trivial]
        _ = ⟪wedgeOp k (sliceBasisVec n k S.1), u⟫ := by rw [wedgeOp_sliceBasisVec hbal]
        _ = ⟪sliceBasisVec n k S.1, wedgeOp k u⟫ := inner_wedgeOp_eq_inner k _ u
        _ = 0 := by rw [hw, inner_zero_right]
    rw [OrthonormalBasis.repr_apply_apply, sliceOrthonormalBasis_apply]
    exact (mul_eq_zero.mp hinner).resolve_left heig_ne
  rw [← (sliceOrthonormalBasis hkn).sum_repr u]
  exact sum_eq_zero fun S _ ↦ by rw [hrepr S, zero_smul]

/-- Surjectivity (full row rank) of `downOp k` on `Space (Fin n) k` whenever `1 ≤ k` and
`2 * k ≤ n + 1`. -/
theorem downOp_surjective {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n + 1) :
    Function.Surjective (downOp (α := Fin n) k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu; refine upOp_injective (by omega : 2 * m + 1 ≤ n) ?_
  rw [map_zero]; refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_zero_right, ← inner_downOp_eq_inner_upOp]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ v) hu

/-- Normalized harmonic vector in `LinearMap.ker (downOp (α := Fin n) k)` attached to
`S : {S : Finset (Fin n) // S ∈ ballotSubsetsOfCard n k}`. -/
noncomputable def kerDownOpBasisVec {n k : ℕ}
    (S : {S : Finset (Fin n) // S ∈ ballotSubsetsOfCard n k}) :
    LinearMap.ker (downOp (α := Fin n) k) :=
  ⟨(‖chiVecAux n k S.1 (mem_ballotSubsetsOfCard.mp S.2).1‖⁻¹) •
      chiVecAux n k S.1 (mem_ballotSubsetsOfCard.mp S.2).1, by
    rw [LinearMap.mem_ker, map_smul, downOp_chiVecAux_eq_zero (mem_ballotSubsetsOfCard.mp S.2).1
      (mem_ballotSubsetsOfCard.mp S.2).2, smul_zero]⟩

/-- Orthonormality of `kerDownOpBasisVec` across `ballotSubsetsOfCard n k`. -/
theorem orthonormal_kerDownOpBasisVec (n k : ℕ) :
    Orthonormal ℝ (kerDownOpBasisVec (n := n) (k := k)) := by
  refine ⟨fun S ↦ ?_, fun S₁ S₂ hne ↦ ?_⟩
  · obtain ⟨hc, hbal⟩ := mem_ballotSubsetsOfCard.mp S.2
    have hsq : 0 < ‖chiVecAux n k S.1 hc‖ ^ 2 := by
      rw [norm_chiVecAux_sq hc hbal]; exact ballotNormSq_pos hbal
    have hpos : 0 < ‖chiVecAux n k S.1 hc‖ := lt_of_not_ge fun hle ↦ by
      rw [le_antisymm hle (norm_nonneg _)] at hsq; norm_num at hsq
    rw [← Submodule.norm_coe, kerDownOpBasisVec, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · obtain ⟨hc₁, hb₁⟩ := mem_ballotSubsetsOfCard.mp S₁.2
    obtain ⟨hc₂, hb₂⟩ := mem_ballotSubsetsOfCard.mp S₂.2
    rw [kerDownOpBasisVec, kerDownOpBasisVec, Submodule.coe_inner, inner_smul_left,
      inner_smul_right, inner_chiVecAux_eq_zero hc₁ hc₂ hb₁ hb₂ (Subtype.coe_ne_coe.mpr hne)]; simp

/-- Complete `OrthonormalBasis` of the nullspace `LinearMap.ker (downOp (α := Fin n) k)` indexed
by `ballotSubsetsOfCard n k` whenever `2 * k ≤ n + 1`. -/
noncomputable def kerDownOpOrthonormalBasis {n k : ℕ} (h2k : 2 * k ≤ n + 1) :
    OrthonormalBasis {S : Finset (Fin n) // S ∈ ballotSubsetsOfCard n k} ℝ
      (LinearMap.ker (downOp (α := Fin n) k)) := by
  have hcard : Fintype.card {S : Finset (Fin n) // S ∈ ballotSubsetsOfCard n k} =
      Module.finrank ℝ (LinearMap.ker (downOp (α := Fin n) k)) := by
    rw [Fintype.card_coe]; cases k with
    | zero =>
      have hker : LinearMap.ker (downOp (α := Fin n) 0) = ⊤ := by simp
      rw [card_ballotSubsetsOfCard_zero, hker, finrank_top, finrank_euclideanSpace, card_slice,
        Nat.choose_zero_right]
    | succ m =>
      have hrk := LinearMap.finrank_range_add_finrank_ker (downOp (α := Fin n) (m + 1))
      rw [LinearMap.range_eq_top.mpr (downOp_surjective (by omega : 1 ≤ m + 1) h2k), finrank_top,
        finrank_euclideanSpace, finrank_euclideanSpace, card_slice, card_slice,
        Fintype.card_fin] at hrk
      rw [card_ballotSubsetsOfCard (by omega : 1 ≤ m + 1) h2k]; omega
  exact (basisOfLinearIndependentOfCardEqFinrank' _
    (orthonormal_kerDownOpBasisVec n k).linearIndependent hcard).toOrthonormalBasis
    (by simpa using orthonormal_kerDownOpBasisVec n k)

/-! ### 2. Slice Fourier Coefficients, Inversion, and Parseval's Identity -/

/-- The slice Fourier coefficient $\widehat{f}(S)$ of `f : Space (Fin n) k` at `S : Finset (Fin n)`,
defined as `⟪f, unnormSliceBasisVec n k S⟫ / ‖unnormSliceBasisVec n k S‖` when `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`, and `0` otherwise. -/
noncomputable def sliceFourierCoeff {n k : ℕ} (f : Space (Fin n) k) (S : Finset (Fin n)) : ℝ :=
  if k ≤ n ∧ S ∈ ballotSubsets n (min k (n - k)) then
    ⟪f, unnormSliceBasisVec n k S⟫ / ‖unnormSliceBasisVec n k S‖
  else 0

/-- Definitional unfolding of `sliceFourierCoeff`. -/
theorem sliceFourierCoeff_def {n k : ℕ} (f : Space (Fin n) k) (S : Finset (Fin n)) :
    sliceFourierCoeff f S =
      if k ≤ n ∧ S ∈ ballotSubsets n (min k (n - k)) then
        ⟪f, unnormSliceBasisVec n k S⟫ / ‖unnormSliceBasisVec n k S‖
      else 0 := by rfl

/-- Evaluation of `sliceFourierCoeff f S` in the active regime `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`. -/
theorem sliceFourierCoeff_of_mem {n k : ℕ} (hkn : k ≤ n) (f : Space (Fin n) k)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n - k))) :
    sliceFourierCoeff f S = ⟪f, unnormSliceBasisVec n k S⟫ / ‖unnormSliceBasisVec n k S‖ := by
  simp only [sliceFourierCoeff_def, hkn, hS, and_self, ↓reduceIte]

/-- Inner-product expression for `sliceFourierCoeff f S` against the unit vector
`sliceBasisVec n k S` when `k ≤ n` and `S ∈ ballotSubsets n (min k (n - k))`. -/
theorem sliceFourierCoeff_eq_inner_sliceBasisVec {n k : ℕ} (hkn : k ≤ n) (f : Space (Fin n) k)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n - k))) :
    sliceFourierCoeff f S = ⟪f, sliceBasisVec n k S⟫ := by
  rw [sliceFourierCoeff_of_mem hkn f hS, sliceBasisVec_def, inner_smul_right, div_eq_mul_inv,
    mul_comm]

/-- Identification of `sliceFourierCoeff f S.1` with `(sliceOrthonormalBasis hkn).repr f S`. -/
theorem sliceFourierCoeff_eq_repr {n k : ℕ} (hkn : k ≤ n) (f : Space (Fin n) k)
    (S : {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))}) :
    sliceFourierCoeff f S.1 = (sliceOrthonormalBasis hkn).repr f S := by
  rw [sliceFourierCoeff_eq_inner_sliceBasisVec hkn f S.2, OrthonormalBasis.repr_apply_apply,
    sliceOrthonormalBasis_apply, real_inner_comm]

/-- On an empty slice (`n < k`), every slice Fourier coefficient is `0`. -/
@[simp, grind =] theorem sliceFourierCoeff_of_lt {n k : ℕ} (h : n < k) (f : Space (Fin n) k)
    (S : Finset (Fin n)) : sliceFourierCoeff f S = 0 := by
  simp only [sliceFourierCoeff_def, show ¬ k ≤ n by omega, false_and, ↓reduceIte]

/-- Outside `ballotSubsets n (min k (n - k))`, `sliceFourierCoeff f S` vanishes. -/
theorem sliceFourierCoeff_of_notMem {n k : ℕ} (f : Space (Fin n) k) {S : Finset (Fin n)}
    (hS : S ∉ ballotSubsets n (min k (n - k))) : sliceFourierCoeff f S = 0 := by
  simp only [sliceFourierCoeff_def, hS, and_false, ↓reduceIte]

@[simp, grind =] theorem sliceFourierCoeff_zero {n k : ℕ} (S : Finset (Fin n)) :
    sliceFourierCoeff (0 : Space (Fin n) k) S = 0 := by simp [sliceFourierCoeff_def]

/-- Additivity of `sliceFourierCoeff` in the vector argument. -/
theorem sliceFourierCoeff_add {n k : ℕ} (f g : Space (Fin n) k) (S : Finset (Fin n)) :
    sliceFourierCoeff (f + g) S = sliceFourierCoeff f S + sliceFourierCoeff g S := by
  rw [sliceFourierCoeff_def, sliceFourierCoeff_def, sliceFourierCoeff_def]
  split_ifs <;> [rw [inner_add_left, add_div]; simp]

/-- Homogeneous scaling of `sliceFourierCoeff` in the vector argument. -/
theorem sliceFourierCoeff_smul {n k : ℕ} (c : ℝ) (f : Space (Fin n) k) (S : Finset (Fin n)) :
    sliceFourierCoeff (c • f) S = c * sliceFourierCoeff f S := by
  rw [sliceFourierCoeff_def, sliceFourierCoeff_def]
  split_ifs <;> [rw [inner_smul_left, conj_trivial, mul_div_assoc]; simp]

@[simp] theorem sliceFourierCoeff_neg {n k : ℕ} (f : Space (Fin n) k) (S : Finset (Fin n)) :
    sliceFourierCoeff (-f) S = -sliceFourierCoeff f S := by
  simpa using sliceFourierCoeff_smul (-1 : ℝ) f S

/-- Subtraction linearity of `sliceFourierCoeff` in the vector argument. -/
theorem sliceFourierCoeff_sub {n k : ℕ} (f g : Space (Fin n) k) (S : Finset (Fin n)) :
    sliceFourierCoeff (f - g) S = sliceFourierCoeff f S - sliceFourierCoeff g S := by
  rw [sub_eq_add_neg, sliceFourierCoeff_add, sliceFourierCoeff_neg, ← sub_eq_add_neg]

/-- **Slice Fourier inversion**: for every `k ≤ n` and `f : Space (Fin n) k`, `f` is recovered as
the sum of `sliceFourierCoeff f S • sliceBasisVec n k S` over `ballotSubsets n (min k (n - k))`. -/
theorem fourier_inversion_slice {n k : ℕ} (hkn : k ≤ n) (f : Space (Fin n) k) :
    ∑ S ∈ ballotSubsets n (min k (n - k)), sliceFourierCoeff f S • sliceBasisVec n k S = f := by
  rw [← sum_attach]; conv_rhs => rw [← (sliceOrthonormalBasis hkn).sum_repr f]
  exact Fintype.sum_congr _ _ fun S ↦ by
    rw [sliceFourierCoeff_eq_repr hkn f S, sliceOrthonormalBasis_apply]

/-- **Parseval's identity on `ballotSubsets`**: for all `n, k : ℕ` and `f : Space (Fin n) k`,
`∑ S ∈ ballotSubsets n (min k (n - k)), sliceFourierCoeff f S ^ 2 = ‖f‖ ^ 2`. -/
theorem sum_sliceFourierCoeff_sq_ballotSubsets (n k : ℕ) (f : Space (Fin n) k) :
    ∑ S ∈ ballotSubsets n (min k (n - k)), sliceFourierCoeff f S ^ 2 = ‖f‖ ^ 2 := by
  rcases le_or_gt k n with hkn | hlt
  · rw [← sum_attach, ← (sliceOrthonormalBasis hkn).sum_sq_inner_left f]
    exact Fintype.sum_congr _ _ fun S ↦ by
      rw [sliceFourierCoeff_eq_inner_sliceBasisVec hkn f S.2, sliceOrthonormalBasis_apply]
  · have hf0 : f = 0 := by
      ext A; have hle : k ≤ n := A.2 ▸ (A.1.card_le_univ.trans_eq (Fintype.card_fin n)); omega
    subst hf0; simp [sliceFourierCoeff_of_lt hlt]

/-- **Parseval's identity over all subsets of `Fin n`**: for all `n, k : ℕ` and
`f : Space (Fin n) k`, `∑ S : Finset (Fin n), sliceFourierCoeff f S ^ 2 = ‖f‖ ^ 2`. -/
theorem sum_sliceFourierCoeff_sq (n k : ℕ) (f : Space (Fin n) k) :
    ∑ S : Finset (Fin n), sliceFourierCoeff f S ^ 2 = ‖f‖ ^ 2 := by
  rw [← sum_subset (subset_univ (ballotSubsets n (min k (n - k))))
    (fun S _ hS ↦ by rw [sliceFourierCoeff_of_notMem f hS]; ring),
    sum_sliceFourierCoeff_sq_ballotSubsets]

/-! ### 3. Boolean-Slice Function Wrappers and Concrete Benchmark -/

/-- Isometric identification of a real-valued function `f : BoolSlice n k → ℝ` on the Boolean
slice with a vector in `Space (Fin n) k` via `boolSliceSpaceEquiv n k`. -/
noncomputable def toSliceSpace {n k : ℕ} (f : BoolSlice n k → ℝ) : Space (Fin n) k :=
  boolSliceSpaceEquiv n k (WithLp.toLp 2 f)

/-- Definitional unfolding of `toSliceSpace`. -/
theorem toSliceSpace_def {n k : ℕ} (f : BoolSlice n k → ℝ) :
    toSliceSpace f = boolSliceSpaceEquiv n k (WithLp.toLp 2 f) := by rfl

@[simp, grind =] theorem toSliceSpace_apply {n k : ℕ} (f : BoolSlice n k → ℝ)
    (A : Slice (Fin n) k) : toSliceSpace f A = f ((boolSliceEquivSlice n k).symm A) := by
  rw [toSliceSpace_def, boolSliceSpaceEquiv_apply]

@[simp] theorem toSliceSpace_zero (n k : ℕ) : toSliceSpace (0 : BoolSlice n k → ℝ) = 0 := by
  ext A; simp

/-- Additivity of `toSliceSpace`. -/
theorem toSliceSpace_add {n k : ℕ} (f g : BoolSlice n k → ℝ) :
    toSliceSpace (f + g) = toSliceSpace f + toSliceSpace g := by ext A; simp

/-- Scalar-multiplication linearity of `toSliceSpace`. -/
theorem toSliceSpace_smul {n k : ℕ} (c : ℝ) (f : BoolSlice n k → ℝ) :
    toSliceSpace (c • f) = c • toSliceSpace f := by ext A; simp

@[simp] theorem toSliceSpace_neg {n k : ℕ} (f : BoolSlice n k → ℝ) :
    toSliceSpace (-f) = -toSliceSpace f := by ext A; simp

/-- Subtraction linearity of `toSliceSpace`. -/
theorem toSliceSpace_sub {n k : ℕ} (f g : BoolSlice n k → ℝ) :
    toSliceSpace (f - g) = toSliceSpace f - toSliceSpace g := by ext A; simp

/-- Inner product of `toSliceSpace f` and `toSliceSpace g` as a sum over `BoolSlice n k`. -/
theorem inner_toSliceSpace {n k : ℕ} (f g : BoolSlice n k → ℝ) :
    ⟪toSliceSpace f, toSliceSpace g⟫ = ∑ x : BoolSlice n k, f x * g x := by
  rw [toSliceSpace_def, toSliceSpace_def, LinearIsometryEquiv.inner_map_map,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Squared $\ell_2$ norm of `toSliceSpace f` as a sum of squares over `BoolSlice n k`. -/
theorem norm_toSliceSpace_sq {n k : ℕ} (f : BoolSlice n k → ℝ) :
    ‖toSliceSpace f‖ ^ 2 = ∑ x : BoolSlice n k, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toSliceSpace]
  exact sum_congr rfl fun _ _ ↦ (sq _).symm

/-- The slice Fourier coefficient $\widehat{f}(S)$ of a Boolean-slice function
`f : BoolSlice n k → ℝ` at `S : Finset (Fin n)`. -/
noncomputable def boolSliceFourierCoeff {n k : ℕ} (f : BoolSlice n k → ℝ)
    (S : Finset (Fin n)) : ℝ := sliceFourierCoeff (toSliceSpace f) S

/-- Definitional unfolding of `boolSliceFourierCoeff`. -/
theorem boolSliceFourierCoeff_def {n k : ℕ} (f : BoolSlice n k → ℝ) (S : Finset (Fin n)) :
    boolSliceFourierCoeff f S = sliceFourierCoeff (toSliceSpace f) S := by rfl

/-- Evaluation of `boolSliceFourierCoeff f S` when `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`. -/
theorem boolSliceFourierCoeff_of_mem {n k : ℕ} (hkn : k ≤ n) (f : BoolSlice n k → ℝ)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n - k))) :
    boolSliceFourierCoeff f S =
      ⟪toSliceSpace f, unnormSliceBasisVec n k S⟫ / ‖unnormSliceBasisVec n k S‖ :=
  sliceFourierCoeff_of_mem hkn (toSliceSpace f) hS

@[simp, grind =] theorem boolSliceFourierCoeff_of_lt {n k : ℕ} (h : n < k) (f : BoolSlice n k → ℝ)
    (S : Finset (Fin n)) : boolSliceFourierCoeff f S = 0 :=
  sliceFourierCoeff_of_lt h (toSliceSpace f) S

/-- Outside `ballotSubsets n (min k (n - k))`, `boolSliceFourierCoeff f S` vanishes. -/
theorem boolSliceFourierCoeff_of_notMem {n k : ℕ} (f : BoolSlice n k → ℝ) {S : Finset (Fin n)}
    (hS : S ∉ ballotSubsets n (min k (n - k))) : boolSliceFourierCoeff f S = 0 :=
  sliceFourierCoeff_of_notMem (toSliceSpace f) hS

@[simp, grind =] theorem boolSliceFourierCoeff_zero {n k : ℕ} (S : Finset (Fin n)) :
    boolSliceFourierCoeff (0 : BoolSlice n k → ℝ) S = 0 := by
  rw [boolSliceFourierCoeff_def, toSliceSpace_zero, sliceFourierCoeff_zero]

/-- Additivity of `boolSliceFourierCoeff`. -/
theorem boolSliceFourierCoeff_add {n k : ℕ} (f g : BoolSlice n k → ℝ) (S : Finset (Fin n)) :
    boolSliceFourierCoeff (f + g) S = boolSliceFourierCoeff f S + boolSliceFourierCoeff g S := by
  rw [boolSliceFourierCoeff_def, toSliceSpace_add, sliceFourierCoeff_add]; rfl

/-- Scalar-multiplication linearity of `boolSliceFourierCoeff`. -/
theorem boolSliceFourierCoeff_smul {n k : ℕ} (c : ℝ) (f : BoolSlice n k → ℝ) (S : Finset (Fin n)) :
    boolSliceFourierCoeff (c • f) S = c * boolSliceFourierCoeff f S := by
  rw [boolSliceFourierCoeff_def, toSliceSpace_smul, sliceFourierCoeff_smul]; rfl

@[simp] theorem boolSliceFourierCoeff_neg {n k : ℕ} (f : BoolSlice n k → ℝ) (S : Finset (Fin n)) :
    boolSliceFourierCoeff (-f) S = -boolSliceFourierCoeff f S := by
  rw [boolSliceFourierCoeff_def, toSliceSpace_neg, sliceFourierCoeff_neg]; rfl

/-- Subtraction linearity of `boolSliceFourierCoeff`. -/
theorem boolSliceFourierCoeff_sub {n k : ℕ} (f g : BoolSlice n k → ℝ) (S : Finset (Fin n)) :
    boolSliceFourierCoeff (f - g) S = boolSliceFourierCoeff f S - boolSliceFourierCoeff g S := by
  rw [boolSliceFourierCoeff_def, toSliceSpace_sub, sliceFourierCoeff_sub]; rfl

/-- **Parseval's identity for Boolean-slice functions on `ballotSubsets`**:
`∑ S ∈ ballotSubsets n (min k (n - k)), boolSliceFourierCoeff f S ^ 2 = ∑ x, f x ^ 2`. -/
theorem sum_boolSliceFourierCoeff_sq_ballotSubsets (n k : ℕ) (f : BoolSlice n k → ℝ) :
    ∑ S ∈ ballotSubsets n (min k (n - k)), boolSliceFourierCoeff f S ^ 2 =
      ∑ x : BoolSlice n k, f x ^ 2 := by
  simp_rw [boolSliceFourierCoeff_def]
  rw [sum_sliceFourierCoeff_sq_ballotSubsets, norm_toSliceSpace_sq]

/-- **Parseval's identity for Boolean-slice functions**:
`∑ S : Finset (Fin n), boolSliceFourierCoeff f S ^ 2 = ∑ x : BoolSlice n k, f x ^ 2`. -/
theorem sum_boolSliceFourierCoeff_sq (n k : ℕ) (f : BoolSlice n k → ℝ) :
    ∑ S : Finset (Fin n), boolSliceFourierCoeff f S ^ 2 = ∑ x : BoolSlice n k, f x ^ 2 := by
  simp_rw [boolSliceFourierCoeff_def]; rw [sum_sliceFourierCoeff_sq, norm_toSliceSpace_sq]

/-- **Parseval's identity for `{-1, 1}`-valued Boolean-slice functions**: for every
`f : BoolSlice n k → ℝ` taking values in `{1, -1}`,
`∑ S : Finset (Fin n), boolSliceFourierCoeff f S ^ 2 = n.choose k`. -/
theorem sum_boolSliceFourierCoeff_sq_of_pm_one {n k : ℕ} {f : BoolSlice n k → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S : Finset (Fin n), boolSliceFourierCoeff f S ^ 2 = (n.choose k : ℝ) := by
  rw [sum_boolSliceFourierCoeff_sq]
  have h1 : ∀ x : BoolSlice n k, f x ^ 2 = 1 := fun x ↦ by rcases hf x with hx | hx <;> simp [hx]
  simp_rw [h1]; simp [card_boolSlice]

/-- On `n = 4, k = 2`, the ballot set `{1, 3} ⊆ Fin 4` (representing `{2, 4} ⊆ {1, 2, 3, 4}`)
gives a harmonic vector `chiVec {1, 3}` in `ker (downOp 2)` of squared norm `4` which is an
eigenvector of `johnsonAdjOp 2` with eigenvalue `-2`. -/
theorem chiVec_pair_one_three_benchmark :
    downOp #({1, 3} : Finset (Fin 4)) (chiVec ({1, 3} : Finset (Fin 4))) = 0 ∧
      ‖chiVec ({1, 3} : Finset (Fin 4))‖ ^ 2 = 4 ∧
      johnsonAdjOp 2 (unnormSliceBasisVec 4 2 ({1, 3} : Finset (Fin 4))) =
        (-2 : ℝ) • unnormSliceBasisVec 4 2 ({1, 3} : Finset (Fin 4)) := by
  have hmem := pair_one_three_mem_ballotSubsets_four_two
  have hbal : IsBallotSet ({1, 3} : Finset (Fin 4)) := (mem_ballotSubsets.mp hmem).2
  have hcard : #({1, 3} : Finset (Fin 4)) = 2 := by decide
  refine ⟨downOp_chiVec_eq_zero hbal, ?_, ?_⟩
  · rw [norm_chiVec_sq hbal]
    have heq : ({1, 3} : Finset (Fin 4)) =
        insert (Fin.last 3) (liftFinset ({1} : Finset (Fin 3))) := by
      ext x; fin_cases x <;> simp [mem_liftFinset]
    have heq1 : ({1} : Finset (Fin 3)) =
        liftFinset (insert (Fin.last 1) (liftFinset (∅ : Finset (Fin 1)))) := by
      ext x; fin_cases x <;> simp [mem_liftFinset]
    have hc1 : #({1} : Finset (Fin 3)) = 1 := by decide
    rw [heq, ballotNormSq_insert_last_liftFinset, hc1, heq1, ballotNormSq_liftFinset,
      ballotNormSq_insert_last_liftFinset, ballotNormSq_empty]
    norm_num
  · rw [johnsonAdjOp_unnormSliceBasisVec (k := 2) ({1, 3} : Finset (Fin 4)) hbal, hcard]
    congr 1; norm_num

end Papers.arxiv_2111_03213
