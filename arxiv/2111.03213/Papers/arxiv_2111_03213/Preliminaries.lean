module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.JohnsonSpace
public import PaperLib.Probability.Concentration.SlicePoincare

/-!
# Preliminaries: Boolean Slice Vectors and $\ell_1$–$\ell_2$ Norm Bounds

This module formalizes the Boolean slice carrier, Hamming weight, and $\ell_1$/$\ell_2$ norm
inequality for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`):

1. **Boolean strings, Hamming weight, and Boolean slice equivalence**: Hamming weight
   `hammingWeight` on `Fin n → Bool`, the fixed-weight Boolean slice carrier `BoolSlice n k`, its
   explicit equivalence `boolSliceEquivSlice` with `Johnson.Slice (Fin n) k` (via
   `ProbabilityTheory.boolSupport` and `ProbabilityTheory.finsetToBool`), and the induced linear
   isometric equivalence `boolSliceSpaceEquiv` between `EuclideanSpace ℝ (BoolSlice n k)` and
   `Johnson.Space (Fin n) k`.
2. **$\ell_1$ and $\ell_2$ norms on finite Euclidean spaces**: the $\ell_1$ norm `l1Norm` on
   `EuclideanSpace ℝ ι`, its bridge `norm_toLp_one_eq_l1Norm` to `PiLp 1`, and the Cauchy–Schwarz
   inequality $\|v\|_1 \le \sqrt{N}\,\|v\|_2$ (`l1Norm_le_sqrt_card_mul_norm`,
   `l1Norm_fin_le_sqrt_mul_norm`, `sum_abs_le_sqrt_mul_norm`).

## Main declarations

- `Papers.arxiv_2111_03213.hammingWeight`, `Papers.arxiv_2111_03213.BoolSlice`,
  `Papers.arxiv_2111_03213.boolSliceEquivSlice`, `Papers.arxiv_2111_03213.card_boolSlice`,
  `Papers.arxiv_2111_03213.boolSliceSpaceEquiv`: Hamming weight, Boolean slice carrier, and
  linear isometric equivalence with `Johnson.Space (Fin n) k`.
- `Papers.arxiv_2111_03213.l1Norm`, `Papers.arxiv_2111_03213.norm_toLp_one_eq_l1Norm`,
  `Papers.arxiv_2111_03213.l1Norm_le_sqrt_card_mul_norm`,
  `Papers.arxiv_2111_03213.l1Norm_fin_le_sqrt_mul_norm`,
  `Papers.arxiv_2111_03213.sum_abs_le_sqrt_mul_norm`: $\ell_1$ norm on `EuclideanSpace ℝ ι`
  and the $\ell_1$-versus-$\ell_2$ Cauchy–Schwarz bound.

## Source correspondence

From Shravas Rao, *"The Fourier Transform of Restrictions of Functions on the Slice"*,
`arXiv:2111.03213v1` (`slicenew.tex`):

- Section 1 & Section 2 (`slicenew.tex`, lines 120, 191–208): Boolean slice $\binom{[n]}{k}$,
  Hamming weight $|x|$, Euclidean inner product and $\ell_p$ norms (`hammingWeight`, `BoolSlice`,
  `boolSliceEquivSlice`, `boolSliceSpaceEquiv`, `l1Norm`, `norm_toLp_one_eq_l1Norm`).
- $\ell_1$–$\ell_2$ Cauchy–Schwarz claim (`\label{claim:l1vsl2}`, `slicenew.tex`, lines 210–215):
  `l1Norm_le_sqrt_card_mul_norm`, `l1Norm_fin_le_sqrt_mul_norm`, `sum_abs_le_sqrt_mul_norm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset Johnson
open scoped RealInnerProductSpace

/-! ### 1. Boolean Strings, Hamming Weight, and Boolean Slice Bridge -/

/-- The Hamming weight $|x| = |\{i \in \{0, \ldots, n - 1\} : x_i = \mathrm{true}\}|$ of a Boolean
string `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #{i : Fin n | x i = true}

/-- Definitional unfolding of `hammingWeight`. -/
theorem hammingWeight_def {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = #{i : Fin n | x i = true} := by rfl

/-- Every Boolean string of length `0` has Hamming weight `0`. -/
@[simp, grind =]
theorem hammingWeight_zero (x : Fin 0 → Bool) : hammingWeight x = 0 := by
  simp [hammingWeight]

/-- The all-`false` Boolean string of length `n` has Hamming weight `0`. -/
@[simp, grind =]
theorem hammingWeight_false (n : ℕ) : hammingWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [hammingWeight]

/-- The all-`true` Boolean string of length `n` has Hamming weight `n`. -/
@[simp, grind =]
theorem hammingWeight_true (n : ℕ) : hammingWeight (fun _ : Fin n ↦ true) = n := by
  simp [hammingWeight]

/-- The Hamming weight of `x : Fin n → Bool` is at most `n`. -/
@[simp]
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using card_filter_le (univ : Finset (Fin n)) (fun i ↦ x i = true)

/-- The Hamming weight of `x` equals the cardinality of `ProbabilityTheory.boolSupport x`. -/
theorem hammingWeight_eq_card_boolSupport {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = #(ProbabilityTheory.boolSupport x) := by
  rw [hammingWeight_def, ProbabilityTheory.boolSupport_def]

/-- The Boolean indicator vector `ProbabilityTheory.finsetToBool A` has Hamming weight `#A`. -/
@[simp, grind =]
theorem hammingWeight_finsetToBool {n : ℕ} (A : Finset (Fin n)) :
    hammingWeight (ProbabilityTheory.finsetToBool A) = #A := by
  rw [hammingWeight_eq_card_boolSupport, ProbabilityTheory.boolSupport_finsetToBool]

/-- Appending a Boolean `b` at the end via `Fin.snoc` adds `1` to `hammingWeight` when `b = true`
and `0` when `b = false`. -/
@[simp, grind =]
theorem hammingWeight_snoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    hammingWeight (Fin.snoc x b) = hammingWeight x + if b then 1 else 0 := by
  rw [hammingWeight_def, hammingWeight_def, card_filter, card_filter]
  change (∑ j : Fin (n + 1), if Fin.snoc (α := fun _ ↦ Bool) x b j = true then 1 else 0) = _
  rw [Fin.sum_univ_castSucc]
  cases b <;> simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The Boolean slice carrier $\binom{[n]}{k} = \{x \in \{\mathrm{false}, \mathrm{true}\}^n :
|x| = k\}$ of length-`n` Boolean strings of Hamming weight `k`. -/
@[expose]
def BoolSlice (n k : ℕ) : Type :=
  {x : Fin n → Bool // hammingWeight x = k}

/-- Finite-type instance on `BoolSlice n k`. -/
instance instFintypeBoolSlice (n k : ℕ) : Fintype (BoolSlice n k) := by
  unfold BoolSlice; infer_instance

/-- Decidable equality instance on `BoolSlice n k`. -/
instance instDecidableEqBoolSlice (n k : ℕ) : DecidableEq (BoolSlice n k) := by
  unfold BoolSlice; infer_instance

/-- Extensionality for elements of `BoolSlice n k`. -/
@[ext]
theorem BoolSlice.ext {n k : ℕ} {x y : BoolSlice n k} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Explicit equivalence between the Boolean-vector slice `BoolSlice n k` and the `Finset` slice
`Johnson.Slice (Fin n) k` via `ProbabilityTheory.boolSupport` and
`ProbabilityTheory.finsetToBool`. -/
def boolSliceEquivSlice (n k : ℕ) : BoolSlice n k ≃ Slice (Fin n) k where
  toFun x := ⟨ProbabilityTheory.boolSupport x.1, by
    rw [← hammingWeight_eq_card_boolSupport, x.2]⟩
  invFun A := ⟨ProbabilityTheory.finsetToBool A.1, by
    rw [hammingWeight_finsetToBool, A.2]⟩
  left_inv x := Subtype.ext (ProbabilityTheory.finsetToBool_boolSupport x.1)
  right_inv A := Subtype.ext (ProbabilityTheory.boolSupport_finsetToBool A.1)

/-- Forward evaluation of `boolSliceEquivSlice` on underlying sets. -/
@[simp, grind =]
theorem boolSliceEquivSlice_apply {n k : ℕ} (x : BoolSlice n k) :
    (boolSliceEquivSlice n k x).1 = ProbabilityTheory.boolSupport x.1 := by rfl

/-- Inverse evaluation of `boolSliceEquivSlice` on underlying Boolean strings. -/
@[simp, grind =]
theorem boolSliceEquivSlice_symm_apply {n k : ℕ} (A : Slice (Fin n) k) :
    ((boolSliceEquivSlice n k).symm A).1 = ProbabilityTheory.finsetToBool A.1 := by rfl

/-- The cardinality of `BoolSlice n k` is `n.choose k`. -/
@[simp]
theorem card_boolSlice (n k : ℕ) : Fintype.card (BoolSlice n k) = n.choose k := by
  rw [Fintype.card_congr (boolSliceEquivSlice n k), card_slice, Fintype.card_fin]

/-- `BoolSlice n k` is empty if and only if `n < k`. -/
theorem isEmpty_boolSlice_iff {n k : ℕ} : IsEmpty (BoolSlice n k) ↔ n < k := by
  rw [← Fintype.card_eq_zero_iff, card_boolSlice, Nat.choose_eq_zero_iff]

/-- `BoolSlice n k` is nonempty if and only if `k ≤ n`. -/
theorem nonempty_boolSlice_iff {n k : ℕ} : Nonempty (BoolSlice n k) ↔ k ≤ n := by
  rw [← not_isEmpty_iff, isEmpty_boolSlice_iff, not_lt]

/-- Linear isometric equivalence between `EuclideanSpace ℝ (BoolSlice n k)` and
`Johnson.Space (Fin n) k` induced by `boolSliceEquivSlice n k`. -/
noncomputable def boolSliceSpaceEquiv (n k : ℕ) :
    EuclideanSpace ℝ (BoolSlice n k) ≃ₗᵢ[ℝ] Space (Fin n) k :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (boolSliceEquivSlice n k)

/-- Definitional unfolding of `boolSliceSpaceEquiv`. -/
theorem boolSliceSpaceEquiv_def (n k : ℕ) :
    boolSliceSpaceEquiv n k =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (boolSliceEquivSlice n k) := by rfl

/-- Coordinate evaluation of `boolSliceSpaceEquiv`. -/
@[simp]
theorem boolSliceSpaceEquiv_apply {n k : ℕ} (v : EuclideanSpace ℝ (BoolSlice n k))
    (A : Slice (Fin n) k) :
    boolSliceSpaceEquiv n k v A = v ((boolSliceEquivSlice n k).symm A) := by rfl

/-- Coordinate evaluation of `(boolSliceSpaceEquiv n k).symm`. -/
@[simp]
theorem boolSliceSpaceEquiv_symm_apply {n k : ℕ} (w : Space (Fin n) k) (x : BoolSlice n k) :
    (boolSliceSpaceEquiv n k).symm w x = w (boolSliceEquivSlice n k x) := by
  rw [boolSliceSpaceEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-! ### 2. $\ell_1$ and $\ell_2$ Norms on Finite Euclidean Spaces -/

section Norms

variable {ι : Type*} [Fintype ι]

/-- The $\ell_1$ norm $\|v\|_1 = \sum_{i \in \iota} |v_i|$ of a vector `v : EuclideanSpace ℝ ι`. -/
noncomputable def l1Norm (v : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, |v i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (v : EuclideanSpace ℝ ι) : l1Norm v = ∑ i : ι, |v i| := by rfl

/-- The $\ell_1$ norm of the zero vector is `0`. -/
@[simp]
theorem l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [l1Norm]

/-- The $\ell_1$ norm is always nonnegative. -/
theorem l1Norm_nonneg (v : EuclideanSpace ℝ ι) : 0 ≤ l1Norm v :=
  sum_nonneg fun i _ ↦ abs_nonneg (v i)

/-- Homogeneous scaling of `l1Norm` under scalar multiplication. -/
theorem l1Norm_smul (c : ℝ) (v : EuclideanSpace ℝ ι) : l1Norm (c • v) = |c| * l1Norm v := by
  rw [l1Norm_def, l1Norm_def, mul_sum]
  exact sum_congr rfl fun i _ ↦ abs_mul c (v i)

/-- `l1Norm v` vanishes if and only if `v = 0`. -/
theorem l1Norm_eq_zero_iff (v : EuclideanSpace ℝ ι) : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm_def, sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (v i))]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by simp [h]⟩
  ext i
  exact abs_eq_zero.mp (h i (mem_univ i))

/-- Exact bridge between `‖WithLp.toLp 1 v.ofLp‖` on `PiLp 1` and `l1Norm v`. -/
theorem norm_toLp_one_eq_l1Norm (v : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 1 v.ofLp‖ = l1Norm v := by
  rw [PiLp.norm_eq_sum (by simp), ENNReal.toReal_one, div_one, Real.rpow_one, l1Norm_def]
  exact sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

/-- **Cauchy–Schwarz $\ell_1$-versus-$\ell_2$ inequality**: for every finite index type `ι` and
every `v : EuclideanSpace ℝ ι`, `l1Norm v ≤ √(Fintype.card ι) * ‖v‖`. -/
theorem l1Norm_le_sqrt_card_mul_norm (v : EuclideanSpace ℝ ι) :
    l1Norm v ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖v‖ := by
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let absVec : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ |v i|
  have hinner : ⟪ones, absVec⟫ = l1Norm v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, l1Norm_def]
    simp [ones, absVec, dotProduct]
  have hones_sq : ‖ones‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ones, dotProduct]
  have hones_norm : ‖ones‖ = Real.sqrt (Fintype.card ι : ℝ) := by
    rw [← hones_sq, Real.sqrt_sq (norm_nonneg ones)]
  have habs_sq : ‖absVec‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [absVec, dotProduct, star_trivial]
    exact sum_congr rfl fun i _ ↦ by rw [← sq, ← sq, sq_abs]
  have habs_norm : ‖absVec‖ = ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg absVec), ← Real.sqrt_sq (norm_nonneg v), habs_sq]
  calc l1Norm v = ⟪ones, absVec⟫ := hinner.symm
    _ ≤ ‖ones‖ * ‖absVec‖ := real_inner_le_norm ones absVec
    _ = Real.sqrt (Fintype.card ι : ℝ) * ‖v‖ := by rw [hones_norm, habs_norm]

end Norms

/-- **Cauchy–Schwarz $\ell_1$-versus-$\ell_2$ inequality on `Fin N`**: for every
`v : EuclideanSpace ℝ (Fin N)`, `l1Norm v ≤ √N * ‖v‖`. -/
theorem l1Norm_fin_le_sqrt_mul_norm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    l1Norm v ≤ Real.sqrt (N : ℝ) * ‖v‖ := by
  simpa [Fintype.card_fin] using l1Norm_le_sqrt_card_mul_norm v

/-- Coordinate-sum form of the $\ell_1$-versus-$\ell_2$ inequality on `EuclideanSpace ℝ (Fin N)`:
`∑ i : Fin N, |v i| ≤ √N * ‖v‖`. -/
theorem sum_abs_le_sqrt_mul_norm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, |v i| ≤ Real.sqrt (N : ℝ) * ‖v‖ :=
  l1Norm_fin_le_sqrt_mul_norm v

end Papers.arxiv_2111_03213
