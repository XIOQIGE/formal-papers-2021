module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12620.SliceRank

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polynomial Contraction, Moment-Vanishing Extensions, and Matrix Rank Bounds

Formalization of the random polynomial-contraction setup and matrix rank bounds from Section 5 of
Dion Gijswijt, *Excluding affine configurations over a finite field* (`arXiv:2112.12620`), under
standard Lean axioms:

- **Lemma 5.2**: if every row and every column of `M : Matrix I J F`
  over a field has at most `k` nonzero entries, then `|supp(M)| ≤ k^2 · rank(M)`.
- **Three-block partition & contracted matrix**: splitting `Fin k → α` under `r + r + t = k` via
  `joinThree` / `splitThreeEquiv`, and contracting `f : (Fin k → S) → F` against
  `g : (Fin t → S) → F` into `contractedMatrix hpart f g : Matrix (Fin r → S) (Fin r → S) F`.
- **Moment-vanishing submodule `V` & factorized submodule `W = V^{⊗ t}`**: dimension bound
  `|S| - m_{q,n,d} ≤ dim_F V`, monomial annihilation on `W` when some block has degree `≤ d`, and
  unique coordinate extension from `(S')^t → F` to `W` for `S' ⊆ S` with `|S \ S'| ≤ m_{q,n,d}`.
- **Claim 1 & Claim 2**: upper bound `rank M(1_T) ≤ 2 · m_{q, r n, r d}` for `g ∈ W`, and
  quantitative lower bound on the uniform expectation (and maximum) of `rank M(1_T)` over
  `h : (S')^t → F` when all solutions in `S` have affine rank at most `r`.

## Main declarations

- `Papers.arxiv_2112_12620.rowSupportFinset`, `Papers.arxiv_2112_12620.colSupportFinset`,
  `Papers.arxiv_2112_12620.matrixSupportFinset`,
  `Papers.arxiv_2112_12620.card_matrixSupportFinset_le_sq_mul_rank`,
  `Papers.arxiv_2112_12620.div_sq_le_rank_of_row_col_support_le`
- `Papers.arxiv_2112_12620.joinThree`, `Papers.arxiv_2112_12620.splitThreeEquiv`,
  `Papers.arxiv_2112_12620.contractedMatrix`
- `Papers.arxiv_2112_12620.momentVanishingSubmodule`,
  `Papers.arxiv_2112_12620.sub_reducedMonomialCount_le_finrank_momentVanishingSubmodule`,
  `Papers.arxiv_2112_12620.factorizedSubmodule`,
  `Papers.arxiv_2112_12620.sum_mul_prod_eq_zero_of_mem_factorizedSubmodule`,
  `Papers.arxiv_2112_12620.exists_support_and_factorizedExtension`
- `Papers.arxiv_2112_12620.solutionsIndicator`,
  `Papers.arxiv_2112_12620.rank_contractedMatrix_solutionsIndicator_le`
- `Papers.arxiv_2112_12620.solutionsBlockMaxRankFinset`,
  `Papers.arxiv_2112_12620.expected_rank_contractedMatrix_solutionsIndicator_ge`,
  `Papers.arxiv_2112_12620.exists_contractedMatrix_solutionsIndicator_rank_ge`

## Source correspondence

- Section 5, Lemma 5.2 (lines 805–810): `rowSupportFinset`,
  `colSupportFinset`, `matrixSupportFinset`, `card_matrixSupportFinset_le_sq_mul_rank`,
  `div_sq_le_rank_of_row_col_support_le`.
- Section 5, random polynomial contraction setup (lines 934–952): `joinThree`, `splitThreeEquiv`,
  `contractedMatrix`, `momentVanishingSubmodule`,
  `sub_reducedMonomialCount_le_finrank_momentVanishingSubmodule`, `factorizedSubmodule`,
  `sum_mul_prod_eq_zero_of_mem_factorizedSubmodule`, `exists_support_and_factorizedExtension`,
  `solutionsIndicator`.
- Section 5, Claim 1 (lines 953–974): `rank_contractedMatrix_solutionsIndicator_le`.
- Section 5, Claim 2 (lines 978–1007): `solutionsBlockMaxRankFinset`,
  `expected_rank_contractedMatrix_solutionsIndicator_ge`,
  `exists_contractedMatrix_solutionsIndicator_rank_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12620

open Function
open scoped Matrix

/-! ### 1. Sparse Matrix Support vs. Rank (Lemma 5.2) -/

/-- The finset of column indices `j : J` where row `i` of `M : Matrix I J F` is nonzero. -/
noncomputable def rowSupportFinset {I J F : Type*} [Zero F] [Fintype J]
    (M : Matrix I J F) (i : I) : Finset J :=
  @Finset.filter J (fun j ↦ M i j ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `rowSupportFinset`. -/
theorem rowSupportFinset_def {I J F : Type*} [Zero F] [Fintype J] (M : Matrix I J F) (i : I) :
    rowSupportFinset M i =
      @Finset.filter J (fun j ↦ M i j ≠ 0) (Classical.decPred _) Finset.univ := rfl

/-- Membership in `rowSupportFinset M i` holds iff `M i j ≠ 0`. -/
@[simp, grind =]
theorem mem_rowSupportFinset_iff {I J F : Type*} [Zero F] [Fintype J]
    {M : Matrix I J F} {i : I} {j : J} :
    j ∈ rowSupportFinset M i ↔ M i j ≠ 0 := by simp [rowSupportFinset_def]

/-- The finset of row indices `i : I` where column `j` of `M : Matrix I J F` is nonzero. -/
noncomputable def colSupportFinset {I J F : Type*} [Zero F] [Fintype I]
    (M : Matrix I J F) (j : J) : Finset I :=
  @Finset.filter I (fun i ↦ M i j ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `colSupportFinset`. -/
theorem colSupportFinset_def {I J F : Type*} [Zero F] [Fintype I] (M : Matrix I J F) (j : J) :
    colSupportFinset M j =
      @Finset.filter I (fun i ↦ M i j ≠ 0) (Classical.decPred _) Finset.univ := rfl

/-- Membership in `colSupportFinset M j` holds iff `M i j ≠ 0`. -/
@[simp, grind =]
theorem mem_colSupportFinset_iff {I J F : Type*} [Zero F] [Fintype I]
    {M : Matrix I J F} {j : J} {i : I} :
    i ∈ colSupportFinset M j ↔ M i j ≠ 0 := by simp [colSupportFinset_def]

/-- The support finset of nonzero entry positions `(i, j)` of a matrix `M : Matrix I J F`. -/
noncomputable def matrixSupportFinset {I J F : Type*} [Zero F] [Fintype I] [Fintype J]
    (M : Matrix I J F) : Finset (I × J) :=
  @Finset.filter (I × J) (fun p ↦ M p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `matrixSupportFinset`. -/
theorem matrixSupportFinset_def {I J F : Type*} [Zero F] [Fintype I] [Fintype J]
    (M : Matrix I J F) :
    matrixSupportFinset M =
      @Finset.filter (I × J) (fun p ↦ M p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ := rfl

/-- Membership in `matrixSupportFinset M` holds iff `M p.1 p.2 ≠ 0`. -/
@[simp, grind =]
theorem mem_matrixSupportFinset_iff {I J F : Type*} [Zero F] [Fintype I] [Fintype J]
    {M : Matrix I J F} {p : I × J} :
    p ∈ matrixSupportFinset M ↔ M p.1 p.2 ≠ 0 := by simp [matrixSupportFinset_def]

/-- **Lemma 5.2 (multiplicative form)**: if every row and every column of `M : Matrix I J F` over a
field has at most `k` nonzero entries, then `|supp(M)| ≤ k^2 · rank(M)`. -/
theorem card_matrixSupportFinset_le_sq_mul_rank {I J F : Type*} [Field F] [Fintype I] [Fintype J]
    (M : Matrix I J F) {k : ℕ}
    (hrow : ∀ i : I, (rowSupportFinset M i).card ≤ k)
    (hcol : ∀ j : J, (colSupportFinset M j).card ≤ k) :
    (matrixSupportFinset M).card ≤ k ^ 2 * M.rank := by
  classical
  let B : Finset J := Mᵀ.rowBasisFinset
  have hB_card : B.card = M.rank := Mᵀ.card_rowBasisFinset.trans M.rank_transpose
  let R : Finset I := B.biUnion (colSupportFinset M)
  have hR_card : R.card ≤ B.card * k :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ ↦ hcol j).trans (by simp))
  have hsupp_sub : matrixSupportFinset M ⊆
      R.biUnion (fun i ↦ (rowSupportFinset M i).image (Prod.mk i)) := by
    intro ⟨i, j⟩ hp; rw [mem_matrixSupportFinset_iff] at hp
    have hiR : i ∈ R := by
      by_contra hi
      let v : Submodule.span F (Set.range Mᵀᵀ) := ⟨M i, Submodule.subset_span ⟨i, rfl⟩⟩
      have hv_proj : Mᵀ.colSpaceProjLinearMap B v = 0 := by
        ext c; rw [Matrix.colSpaceProjLinearMap_apply, Pi.zero_apply]; by_contra hne
        exact hi (Finset.mem_biUnion.mpr ⟨c.1, c.2, mem_colSupportFinset_iff.mpr hne⟩)
      exact hp (congr_fun (congr_arg Subtype.val
        (Mᵀ.colSpaceProjLinearMap_injective Mᵀ.span_rowBasisFinset
          (hv_proj.trans (map_zero _).symm))) j)
    exact Finset.mem_biUnion.mpr
      ⟨i, hiR, Finset.mem_image.mpr ⟨j, mem_rowSupportFinset_iff.mpr hp, rfl⟩⟩
  calc (matrixSupportFinset M).card
      ≤ (R.biUnion fun i ↦ (rowSupportFinset M i).image (Prod.mk i)).card :=
        Finset.card_le_card hsupp_sub
    _ ≤ ∑ i ∈ R, (rowSupportFinset M i).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    _ ≤ R.card * k := (Finset.sum_le_sum fun i _ ↦ hrow i).trans (by simp)
    _ ≤ (B.card * k) * k := Nat.mul_le_mul_right k hR_card
    _ = k ^ 2 * M.rank := by rw [hB_card]; ring

/-- **Lemma 5.2 (division form, )**: if every row and every column of
`M : Matrix I J F` over a field has at most `k` nonzero entries, then
`|supp(M)| / k^2 ≤ rank(M)`. -/
theorem div_sq_le_rank_of_row_col_support_le {I J F : Type*} [Field F] [Fintype I] [Fintype J]
    (M : Matrix I J F) {k : ℕ}
    (hrow : ∀ i : I, (rowSupportFinset M i).card ≤ k)
    (hcol : ∀ j : J, (colSupportFinset M j).card ≤ k) :
    ((matrixSupportFinset M).card : ℝ) / ((k : ℝ) ^ 2) ≤ (M.rank : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [div_le_iff₀ (by positivity)]
    have hnat : ((matrixSupportFinset M).card : ℝ) ≤ ((k ^ 2 * M.rank : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_matrixSupportFinset_le_sq_mul_rank M hrow hcol)
    push_cast at hnat; linarith

/-! ### 2. Three-Block Variable Partition and Contracted Matrix -/

/-- Concatenate three tuples `x y : Fin r → α` and `z : Fin t → α` along `r + r + t = k`. -/
def joinThree {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (x y : Fin r → α) (z : Fin t → α) : Fin k → α :=
  fun j ↦ Fin.addCases (Fin.addCases x y) z (Fin.cast hpart.symm j)

/-- Definitional unfolding of `joinThree`. -/
theorem joinThree_def {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (x y : Fin r → α) (z : Fin t → α) :
    joinThree hpart x y z =
      fun j ↦ Fin.addCases (Fin.addCases x y) z (Fin.cast hpart.symm j) := rfl

/-- Evaluating `joinThree` on the first `Fin r` block returns `x i`. -/
@[simp, grind =]
theorem joinThree_first {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (x y : Fin r → α) (z : Fin t → α) (i : Fin r) :
    joinThree hpart x y z (Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i))) = x i := by
  simp [joinThree_def]

/-- Evaluating `joinThree` on the second `Fin r` block returns `y i`. -/
@[grind =]
theorem joinThree_second {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (x y : Fin r → α) (z : Fin t → α) (i : Fin r) :
    joinThree hpart x y z (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r i))) = y i := by
  simp only [joinThree_def, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.addCases_left,
    Fin.addCases_right]

/-- Simp-normal form of `joinThree_second` with `Fin.addNat`. -/
@[simp]
theorem joinThree_second_addNat {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (x y : Fin r → α) (z : Fin t → α) (i : Fin r) :
    joinThree hpart x y z (Fin.cast hpart (Fin.castAdd t (i.addNat r))) = y i := by
  rw [← Fin.natAdd_eq_addNat, joinThree_second]

/-- Evaluating `joinThree` on the third `Fin t` block returns `z i`. -/
@[simp, grind =]
theorem joinThree_third {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (x y : Fin r → α) (z : Fin t → α) (i : Fin t) :
    joinThree hpart x y z (Fin.cast hpart (Fin.natAdd (r + r) i)) = z i := by
  simp [joinThree_def]

/-- Equivalence splitting `Fin k → α` along `r + r + t = k` into three blocks. -/
def splitThreeEquiv {α : Type*} {r t k : ℕ} (hpart : r + r + t = k) :
    (Fin k → α) ≃ (Fin r → α) × (Fin r → α) × (Fin t → α) where
  toFun w := (fun i ↦ w (Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i))),
    fun i ↦ w (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r i))),
    fun i ↦ w (Fin.cast hpart (Fin.natAdd (r + r) i)))
  invFun p := joinThree hpart p.1 p.2.1 p.2.2
  left_inv w := by
    ext j; obtain ⟨u, rfl⟩ : ∃ u : Fin (r + r + t), Fin.cast hpart u = j :=
      ⟨Fin.cast hpart.symm j, by simp⟩
    refine Fin.addCases (fun uv ↦ ?_) (fun i ↦ joinThree_third hpart _ _ _ i) u
    exact Fin.addCases (fun i ↦ joinThree_first hpart _ _ _ i)
      (fun i ↦ joinThree_second hpart _ _ _ i) uv
  right_inv := fun ⟨x, y, z⟩ ↦ Prod.ext (funext fun i ↦ joinThree_first hpart x y z i)
    (Prod.ext (funext fun i ↦ joinThree_second hpart x y z i)
      (funext fun i ↦ joinThree_third hpart x y z i))

/-- Definitional unfolding of `splitThreeEquiv` on a tuple `w : Fin k → α`. -/
theorem splitThreeEquiv_def {α : Type*} {r t k : ℕ} (hpart : r + r + t = k) (w : Fin k → α) :
    splitThreeEquiv hpart w = (fun i ↦ w (Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i))),
      fun i ↦ w (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r i))),
      fun i ↦ w (Fin.cast hpart (Fin.natAdd (r + r) i))) := rfl

/-- First block projection of `splitThreeEquiv`. -/
@[simp, grind =]
theorem splitThreeEquiv_fst {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (w : Fin k → α) (i : Fin r) :
    (splitThreeEquiv hpart w).1 i = w (Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i))) := rfl

/-- Second block projection of `splitThreeEquiv`. -/
@[simp, grind =]
theorem splitThreeEquiv_snd_fst {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (w : Fin k → α) (i : Fin r) :
    (splitThreeEquiv hpart w).2.1 i = w (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r i))) := rfl

/-- Third block projection of `splitThreeEquiv`. -/
@[simp, grind =]
theorem splitThreeEquiv_snd_snd {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (w : Fin k → α) (i : Fin t) :
    (splitThreeEquiv hpart w).2.2 i = w (Fin.cast hpart (Fin.natAdd (r + r) i)) := rfl

/-- Inverse of `splitThreeEquiv` evaluates to `joinThree`. -/
@[simp, grind =]
theorem splitThreeEquiv_symm_apply {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (p : (Fin r → α) × (Fin r → α) × (Fin t → α)) :
    (splitThreeEquiv hpart).symm p = joinThree hpart p.1 p.2.1 p.2.2 := rfl

/-- Splitting `joinThree hpart x y z` recovers `(x, y, z)`. -/
@[simp]
theorem splitThreeEquiv_joinThree {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (x y : Fin r → α) (z : Fin t → α) :
    splitThreeEquiv hpart (joinThree hpart x y z) = (x, y, z) :=
  (splitThreeEquiv hpart).apply_symm_apply (x, y, z)

/-- Joining the three blocks of `splitThreeEquiv hpart w` recovers `w`. -/
@[simp]
theorem joinThree_splitThreeEquiv {α : Type*} {r t k : ℕ} (hpart : r + r + t = k)
    (w : Fin k → α) :
    joinThree hpart (splitThreeEquiv hpart w).1 (splitThreeEquiv hpart w).2.1
      (splitThreeEquiv hpart w).2.2 = w :=
  (splitThreeEquiv hpart).symm_apply_apply w

/-- Contracted `S^r × S^r` matrix `M(f)` with `(x, y)` entry
`∑ z : Fin t → S, f (joinThree hpart x y z) * g z`. -/
def contractedMatrix {F : Type*} [CommSemiring F] {S : Type*} [Fintype S] {r t k : ℕ}
    (hpart : r + r + t = k) (f : (Fin k → S) → F) (g : (Fin t → S) → F) :
    Matrix (Fin r → S) (Fin r → S) F :=
  Matrix.of fun x y ↦ ∑ z : Fin t → S, f (joinThree hpart x y z) * g z

/-- Definitional unfolding of `contractedMatrix`. -/
theorem contractedMatrix_def {F : Type*} [CommSemiring F] {S : Type*} [Fintype S] {r t k : ℕ}
    (hpart : r + r + t = k) (f : (Fin k → S) → F) (g : (Fin t → S) → F) :
    contractedMatrix hpart f g =
      Matrix.of fun x y ↦ ∑ z : Fin t → S, f (joinThree hpart x y z) * g z := rfl

/-- Entrywise evaluation of `contractedMatrix`. -/
@[simp, grind =]
theorem contractedMatrix_apply {F : Type*} [CommSemiring F] {S : Type*} [Fintype S] {r t k : ℕ}
    (hpart : r + r + t = k) (f : (Fin k → S) → F) (g : (Fin t → S) → F) (x y : Fin r → S) :
    contractedMatrix hpart f g x y = ∑ z : Fin t → S, f (joinThree hpart x y z) * g z := rfl

/-- Contracting the zero function produces the zero matrix. -/
@[simp]
theorem contractedMatrix_zero {F : Type*} [CommSemiring F] {S : Type*} [Fintype S] {r t k : ℕ}
    (hpart : r + r + t = k) (g : (Fin t → S) → F) :
    contractedMatrix hpart 0 g = 0 := by ext x y; simp

/-- Additivity of `contractedMatrix` in the contracted function `f`. -/
theorem contractedMatrix_add {F : Type*} [CommSemiring F] {S : Type*} [Fintype S] {r t k : ℕ}
    (hpart : r + r + t = k) (f₁ f₂ : (Fin k → S) → F) (g : (Fin t → S) → F) :
    contractedMatrix hpart (f₁ + f₂) g =
      contractedMatrix hpart f₁ g + contractedMatrix hpart f₂ g := by
  ext x y; simp [add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `contractedMatrix` in the contracted function `f`. -/
theorem contractedMatrix_sub {F : Type*} [CommRing F] {S : Type*} [Fintype S] {r t k : ℕ}
    (hpart : r + r + t = k) (f₁ f₂ : (Fin k → S) → F) (g : (Fin t → S) → F) :
    contractedMatrix hpart (f₁ - f₂) g =
      contractedMatrix hpart f₁ g - contractedMatrix hpart f₂ g := by
  ext x y; simp [sub_mul, Finset.sum_sub_distrib]

/-! ### 3. Moment-Vanishing Submodule `V` and Tensorized Extension `W` -/

/-- Submodule `V ≤ (S → F)` orthogonal on `S` to `q`-reduced monomials of degree `≤ d`. -/
noncomputable def momentVanishingSubmodule {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (d : ℝ) : Submodule F (S → F) where
  carrier := { g : S → F | ∀ α ∈ reducedMonomialSet (Fintype.card F) n d,
    ∑ z : S, g z * (∏ ℓ : Fin n, z.1 ℓ ^ (α ℓ : ℕ)) = 0 }
  zero_mem' _ _ := by simp
  add_mem' {g₁ g₂} hg₁ hg₂ α hα := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hg₁ α hα, hg₂ α hα, add_zero]
  smul_mem' c g hg α hα := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hg α hα, mul_zero]

/-- Definitional unfolding of the carrier of `momentVanishingSubmodule`. -/
theorem momentVanishingSubmodule_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (d : ℝ) :
    (momentVanishingSubmodule S d : Set (S → F)) =
      { g : S → F | ∀ α ∈ reducedMonomialSet (Fintype.card F) n d,
        ∑ z : S, g z * (∏ ℓ : Fin n, z.1 ℓ ^ (α ℓ : ℕ)) = 0 } := rfl

/-- Membership in `momentVanishingSubmodule S d`. -/
@[simp, grind =]
theorem mem_momentVanishingSubmodule_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S : Finset (Fin n → F)} {d : ℝ} {g : S → F} :
    g ∈ momentVanishingSubmodule S d ↔ ∀ α ∈ reducedMonomialSet (Fintype.card F) n d,
      ∑ z : S, g z * (∏ ℓ : Fin n, z.1 ℓ ^ (α ℓ : ℕ)) = 0 := Iff.rfl

/-- Rank-nullity lower bound `|S| - m_{q, n, d} ≤ dim_F (momentVanishingSubmodule S d)`. -/
theorem sub_reducedMonomialCount_le_finrank_momentVanishingSubmodule
    {F : Type*} [Field F] [Fintype F] {n : ℕ} (S : Finset (Fin n → F)) (d : ℝ) :
    S.card - reducedMonomialCount (Fintype.card F) n d ≤
      Module.finrank F (momentVanishingSubmodule S d) := by
  let M := reducedMonomialSet (Fintype.card F) n d; let Φ : (S → F) →ₗ[F] (M → F) :=
    { toFun := fun g α ↦ ∑ z : S, g z * (∏ ℓ : Fin n, z.1 ℓ ^ (α.1 ℓ : ℕ))
      map_add' := fun _ _ ↦ funext fun α ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun α ↦ by simp [mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker Φ = momentVanishingSubmodule S d := by
    ext g; simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Φ, LinearMap.coe_mk,
      AddHom.coe_mk, Subtype.forall, mem_momentVanishingSubmodule_iff, M]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker, Module.finrank_pi, Fintype.card_coe] at hrn
  have hrng : Module.finrank F (LinearMap.range Φ) ≤ reducedMonomialCount (Fintype.card F) n d :=
    (Submodule.finrank_le _).trans_eq
      (by rw [Module.finrank_pi, Fintype.card_coe, reducedMonomialCount_def])
  omega

/-- Factorized submodule `W = V^{⊗ t} ≤ ((Fin t → S) → F)` (`main.tex`, line 941). -/
noncomputable def factorizedSubmodule {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (d : ℝ) (t : ℕ) : Submodule F ((Fin t → S) → F) :=
  Submodule.span F { G : (Fin t → S) → F |
    ∃ g : Fin t → momentVanishingSubmodule S d, G = fun z ↦ ∏ i : Fin t, (g i).1 (z i) }

/-- Definitional unfolding of `factorizedSubmodule`. -/
theorem factorizedSubmodule_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (d : ℝ) (t : ℕ) :
    factorizedSubmodule S d t = Submodule.span F { G : (Fin t → S) → F |
      ∃ g : Fin t → momentVanishingSubmodule S d, G = fun z ↦ ∏ i : Fin t, (g i).1 (z i) } := rfl

/-- Equation (5) (`main.tex`, line 943): `g ∈ factorizedSubmodule S d t` annihilates
`∏ i, z_i^{γ_i}` whenever some block `γ i` has degree `≤ d`. -/
theorem sum_mul_prod_eq_zero_of_mem_factorizedSubmodule
    {F : Type*} [Field F] [Fintype F] {n t : ℕ} (S : Finset (Fin n → F)) (d : ℝ)
    (g : factorizedSubmodule S d t) (γ : Fin t → Fin n → Fin (Fintype.card F))
    (hγ : ∃ i : Fin t, γ i ∈ reducedMonomialSet (Fintype.card F) n d) :
    ∑ z : Fin t → S, g.1 z * (∏ i : Fin t, ∏ ℓ : Fin n, (z i).1 ℓ ^ (γ i ℓ : ℕ)) = 0 := by
  rcases g with ⟨G, hG⟩
  change ∑ z : Fin t → S, G z * (∏ i : Fin t, ∏ ℓ : Fin n, (z i).1 ℓ ^ (γ i ℓ : ℕ)) = 0
  rw [factorizedSubmodule_def] at hG
  induction hG using Submodule.span_induction with
  | mem G hmem =>
    obtain ⟨gVec, rfl⟩ := hmem; obtain ⟨i₀, hi₀⟩ := hγ
    have hprod : (∑ z : Fin t → S, (∏ i : Fin t, (gVec i).1 (z i)) *
        (∏ i : Fin t, ∏ ℓ : Fin n, (z i).1 ℓ ^ (γ i ℓ : ℕ))) =
        ∏ i : Fin t, ∑ s : S, (gVec i).1 s * (∏ ℓ : Fin n, s.1 ℓ ^ (γ i ℓ : ℕ)) := by
      simp_rw [← Finset.prod_mul_distrib]; exact (Fintype.prod_sum fun (i : Fin t) (s : S) ↦
        (gVec i).1 s * ∏ ℓ : Fin n, s.1 ℓ ^ (γ i ℓ : ℕ)).symm
    rw [hprod]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) ((gVec i₀).2 (γ i₀) hi₀)
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ih₁, ih₂, add_zero]
  | smul c _ _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih, mul_zero]

/-- Support selection `S' ⊆ S` (`|S \ S'| ≤ m_{q, n, d}`) and unique tensorized extension
`extEquiv : ((Fin t → S') → F) ≃ₗ[F] factorizedSubmodule S d t` (`main.tex`, lines 941–945). -/
theorem exists_support_and_factorizedExtension
    {F : Type*} [Field F] [Fintype F] {n : ℕ} [DecidableEq (Fin n → F)]
    (S : Finset (Fin n → F)) (d : ℝ) (t : ℕ) :
    ∃ (S' : Finset (Fin n → F)) (hS' : S' ⊆ S)
      (extEquiv : ((Fin t → S') → F) ≃ₗ[F] factorizedSubmodule S d t),
      S'.card = Module.finrank F (momentVanishingSubmodule S d) ∧
      (S \ S').card ≤ reducedMonomialCount (Fintype.card F) n d ∧
      ∀ (h : (Fin t → S') → F) (w : Fin t → S'),
        (extEquiv h).1 (fun i ↦ ⟨(w i).1, hS' (w i).2⟩) = h w := by
  classical
  let V := momentVanishingSubmodule S d
  obtain ⟨T, eV, hT_card, heV⟩ := exists_submodRestrict_linearEquiv V
  let S' : Finset (Fin n → F) := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS' : S' ⊆ S := fun _ hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
  have hS'_card : S'.card = Module.finrank F V := (Finset.card_map _).trans hT_card
  have hdiff_le : (S \ S').card ≤ reducedMonomialCount (Fintype.card F) n d := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS'
    have h2 := sub_reducedMonomialCount_le_finrank_momentVanishingSubmodule S d
    dsimp only [V] at hS'_card; omega
  let toT : S' → T := fun x ↦ ⟨⟨x.1, hS' x.2⟩, by
    obtain ⟨u, huT, hux⟩ := Finset.mem_map.mp x.2
    exact (Subtype.ext hux : u = ⟨x.1, hS' x.2⟩) ▸ huT⟩
  have htoT_inj : Injective toT := fun _ _ h ↦ Subtype.ext (congr_arg (fun u : T ↦ u.1.1) h)
  let δV : S' → V := fun x ↦ eV.symm (Pi.single (toT x) 1)
  have hδV_eval : ∀ x y : S', (δV x).1 ⟨y.1, hS' y.2⟩ = if x = y then 1 else 0 := fun x y ↦ by
    change (δV x).1 (toT y).1 = _; rw [← heV (δV x) (toT y), LinearEquiv.apply_symm_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Pi.single_eq_of_ne (fun h ↦ hxy (htoT_inj h.symm)), hxy]
  let B : (Fin t → S') → factorizedSubmodule S d t := fun w ↦
    ⟨fun z ↦ ∏ i : Fin t, (δV (w i)).1 (z i), Submodule.subset_span ⟨fun i ↦ δV (w i), rfl⟩⟩
  have hB_eval : ∀ w w' : Fin t → S',
      (B w).1 (fun i ↦ ⟨(w' i).1, hS' (w' i).2⟩) = if w = w' then 1 else 0 := fun w w' ↦ by
    change (∏ i : Fin t, (δV (w i)).1 ⟨(w' i).1, hS' (w' i).2⟩) = _; simp_rw [hδV_eval]
    by_cases hww' : w = w'
    · subst hww'; simp
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp (hww' ∘ funext)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hww']
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
  let extLin : ((Fin t → S') → F) →ₗ[F] factorizedSubmodule S d t :=
    { toFun := fun h ↦ ∑ w : Fin t → S', h w • B w
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hext_eval : ∀ (h : (Fin t → S') → F) (w' : Fin t → S'),
      (extLin h).1 (fun i ↦ ⟨(w' i).1, hS' (w' i).2⟩) = h w' := fun h w' ↦ by
    rw [show (extLin h).1 = ∑ w : Fin t → S', h w • (B w).1 by simp [extLin], Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul, hB_eval]; simp
  have hinj : Injective extLin := injective_iff_map_eq_zero _ |>.mpr fun h hh ↦ funext fun w' ↦ by
    have h0 := hext_eval h w'; rw [hh] at h0; exact h0.symm
  have hsurj : Surjective extLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff]; rintro ⟨G, hG⟩ _
    let W := factorizedSubmodule S d t
    have hspan_le : W ≤ Submodule.map W.subtype (LinearMap.range extLin) := by
      conv_lhs => dsimp only [W]; rw [factorizedSubmodule_def]
      rw [Submodule.span_le]; rintro _ ⟨gVec, rfl⟩
      have hdecomp_V : ∀ (v : V) (s : S), v.1 s = ∑ x : S', v.1 ⟨x.1, hS' x.2⟩ * (δV x).1 s := by
        intro v s
        have heV_eq : eV v = ∑ x : S', v.1 ⟨x.1, hS' x.2⟩ • Pi.single (toT x) 1 := by
          ext ⟨s₀, hs₀⟩; let x₀ : S' := ⟨s₀.1, Finset.mem_map.mpr ⟨s₀, hs₀, rfl⟩⟩
          rw [Finset.sum_apply, Finset.sum_eq_single x₀]
          · rw [Pi.smul_apply, smul_eq_mul, show toT x₀ = ⟨s₀, hs₀⟩ from Subtype.ext
              (Subtype.ext rfl), Pi.single_eq_same, mul_one, heV]
          · intro x _ hx_ne; rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (fun h ↦ hx_ne
              (htoT_inj (h.symm.trans (Subtype.ext (Subtype.ext rfl))))), mul_zero]
          · intro hx₀; exact absurd (Finset.mem_univ x₀) hx₀
        have hv_eq : v = ∑ x : S', v.1 ⟨x.1, hS' x.2⟩ • δV x := (eV.symm_apply_apply v).symm.trans
          ((congr_arg eV.symm heV_eq).trans (by rw [map_sum]; simp only [map_smul, δV]))
        calc v.1 s = (∑ x : S', v.1 ⟨x.1, hS' x.2⟩ • δV x).1 s := by rw [← hv_eq]
          _ = ∑ x : S', v.1 ⟨x.1, hS' x.2⟩ * (δV x).1 s := by
              rw [Submodule.coe_sum, Finset.sum_apply]
              simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
      let hCoeff : (Fin t → S') → F := fun w ↦ ∏ i : Fin t, (gVec i).1 ⟨(w i).1, hS' (w i).2⟩
      refine ⟨extLin hCoeff, ⟨hCoeff, rfl⟩, funext fun z ↦ ?_⟩
      simp only [Submodule.subtype_apply, extLin, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, B, hCoeff]; symm
      exact (Finset.prod_congr rfl fun i _ ↦ hdecomp_V (gVec i) (z i)).trans
        (by rw [Fintype.prod_sum]; simp_rw [Finset.prod_mul_distrib])
    obtain ⟨u, hu_mem, hu_eq⟩ := hspan_le hG; exact (Subtype.ext hu_eq : u = ⟨G, hG⟩) ▸ hu_mem
  exact ⟨S', hS', LinearEquiv.ofBijective extLin ⟨hinj, hsurj⟩, hS'_card, hdiff_le, hext_eval⟩

/-! ### 4. Claim 1: Rank Upper Bound on `M(1_T)` -/

/-- The `0`–`1` solution indicator `1_T : (Fin k → S) → F` of `{ w ∈ S^k : IsSolution A w }`
(`main.tex`, line 951). -/
noncomputable def solutionsIndicator {F : Type*} [Field F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) : (Fin k → S) → F :=
  fun w ↦ @ite F (IsSolution A (fun j ↦ (w j).1)) (Classical.dec _) 1 0

/-- Definitional unfolding of `solutionsIndicator`. -/
theorem solutionsIndicator_def {F : Type*} [Field F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) :
    solutionsIndicator A S =
      fun w ↦ @ite F (IsSolution A (fun j ↦ (w j).1)) (Classical.dec _) 1 0 := rfl

/-- `solutionsIndicator` evaluates to `1` on solutions of `A`. -/
@[grind =]
theorem solutionsIndicator_apply_of_isSolution {F : Type*} [Field F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)} {w : Fin k → S}
    (hw : IsSolution A (fun j ↦ (w j).1)) :
    solutionsIndicator A S w = 1 :=
  (@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ absurd hw h

/-- `solutionsIndicator` evaluates to `0` on non-solutions of `A`. -/
@[grind =]
theorem solutionsIndicator_apply_of_not_isSolution {F : Type*} [Field F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)} {w : Fin k → S}
    (hw : ¬ IsSolution A (fun j ↦ (w j).1)) :
    solutionsIndicator A S w = 0 :=
  (@ite_eq_right_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ absurd h hw

private noncomputable def indicatorPoly {F : Type*} [CommRing F] [Fintype F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (n : ℕ) : MvPolynomial (Fin k × Fin n) F :=
  ∏ i : Fin m, ∏ ℓ : Fin n,
    (1 - (∑ j : Fin k, MvPolynomial.C (A i j) * MvPolynomial.X (j, ℓ)) ^ (Fintype.card F - 1))

private lemma totalDegree_indicatorPoly_le {F : Type*} [Field F] [Fintype F]
    {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) (n : ℕ) :
    (indicatorPoly A n).totalDegree ≤ m * n * (Fintype.card F - 1) := by
  unfold indicatorPoly
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ show (∏ ℓ : Fin n, (1 - (∑ j : Fin k, MvPolynomial.C (A i j) *
        MvPolynomial.X (j, ℓ)) ^ (Fintype.card F - 1))).totalDegree ≤
        n * (Fintype.card F - 1) from (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun (ℓ : Fin n) _ ↦ show (1 - (∑ j : Fin k, MvPolynomial.C (A i j) *
          MvPolynomial.X (j, ℓ)) ^ (Fintype.card F - 1)).totalDegree ≤ Fintype.card F - 1 from
        (MvPolynomial.totalDegree_sub _ _).trans (by
          have hlin : (∑ j : Fin k, MvPolynomial.C (A i j) *
              MvPolynomial.X (σ := Fin k × Fin n) (j, ℓ)).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
              (MvPolynomial.totalDegree_mul _ _).trans
                (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
          have hpow := (MvPolynomial.totalDegree_pow (∑ j : Fin k, MvPolynomial.C (A i j) *
            MvPolynomial.X (σ := Fin k × Fin n) (j, ℓ)) (Fintype.card F - 1)).trans
              ((Nat.mul_le_mul_left _ hlin).trans (Nat.mul_one _).le)
          simp [hpow])).trans (by simp))).trans (by simp [Nat.mul_assoc]))

private lemma solutionsIndicator_eq_eval_indicatorPoly {F : Type*} [Field F] [Fintype F]
    {m k n : ℕ} (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) (w : Fin k → S) :
    solutionsIndicator A S w =
      MvPolynomial.eval (fun p : Fin k × Fin n ↦ (w p.1).1 p.2) (indicatorPoly A n) := by
  have hq1_ne : Fintype.card F - 1 ≠ 0 := by have := Fintype.one_lt_card (α := F); omega
  unfold indicatorPoly
  simp only [map_prod, map_sub, map_one, map_pow, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  by_cases hsol : IsSolution A (fun j ↦ (w j).1)
  · rw [solutionsIndicator_apply_of_isSolution hsol]; symm
    refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun ℓ _ ↦ ?_
    rw [show ∑ j : Fin k, A i j * (w j).1 ℓ = 0 by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun (hsol i) ℓ,
      zero_pow hq1_ne, sub_zero]
  · rw [solutionsIndicator_apply_of_not_isSolution hsol]; symm
    rw [isSolution_iff] at hsol; push Not at hsol; obtain ⟨i₀, hi₀⟩ := hsol
    obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ : Fin n, ∑ j : Fin k, A i₀ j * (w j).1 ℓ ≠ 0 := by
      by_contra hall; push Not at hall; exact hi₀ (funext fun ℓ ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall ℓ)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Finset.prod_eq_zero (Finset.mem_univ ℓ₀)
      (by rw [FiniteField.pow_card_sub_one_eq_one _ hℓ₀, sub_self]))

private lemma sum_fin_splitThree {M : Type*} [AddCommMonoid M] {r t k : ℕ}
    (hpart : r + r + t = k) (f : Fin k → M) :
    ∑ j : Fin k, f j = (∑ i : Fin r, f (Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i)))) +
      (∑ i : Fin r, f (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r i)))) +
      (∑ i : Fin t, f (Fin.cast hpart (Fin.natAdd (r + r) i))) := by
  rw [← Equiv.sum_comp (Fin.castOrderIso hpart).toEquiv, Fin.sum_univ_add, Fin.sum_univ_add]; rfl

private lemma prod_fin_splitThree {M : Type*} [CommMonoid M] {r t k : ℕ}
    (hpart : r + r + t = k) (f : Fin k → M) :
    ∏ j : Fin k, f j = (∏ i : Fin r, f (Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i)))) *
      (∏ i : Fin r, f (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r i)))) *
      (∏ i : Fin t, f (Fin.cast hpart (Fin.natAdd (r + r) i))) := by
  rw [← Equiv.prod_comp (Fin.castOrderIso hpart).toEquiv, Fin.prod_univ_add, Fin.prod_univ_add]; rfl

/-- **Section 5, Claim 1 (`main.tex`, lines 953–974)**: for `r + r + t = 2 * m + 1`,
`d = n (q - 1) m / (2m + 1)`, and any `g ∈ factorizedSubmodule S d t`, the contracted
solution-indicator matrix `contractedMatrix hpart (solutionsIndicator A S) g.1` has rank at most
`2 · reducedMonomialCount q (r * n) (r * d)`. -/
theorem rank_contractedMatrix_solutionsIndicator_le
    {F : Type*} [Field F] [Fintype F] {m r t n : ℕ}
    (hpart : r + r + t = 2 * m + 1) (A : Matrix (Fin m) (Fin (2 * m + 1)) F)
    (S : Finset (Fin n → F))
    (g : factorizedSubmodule S
      ((n : ℝ) * ((Fintype.card F : ℝ) - 1) * ((m : ℝ) / (2 * (m : ℝ) + 1))) t) :
    (contractedMatrix hpart (solutionsIndicator A S) g.1).rank ≤
      2 * reducedMonomialCount (Fintype.card F) (r * n)
        ((r : ℝ) * ((n : ℝ) * ((Fintype.card F : ℝ) - 1) * ((m : ℝ) / (2 * (m : ℝ) + 1)))) := by
  classical
  let q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card; have ht_pos : 1 ≤ t := by omega
  let d : ℝ := (n : ℝ) * ((q : ℝ) - 1) * ((m : ℝ) / (2 * (m : ℝ) + 1))
  obtain ⟨c, hc_deg, hc_eval⟩ :=
    exists_reducedMonomial_expansion (indicatorPoly A n) (totalDegree_indicatorPoly_le A n)
  let N := r * n
  let eBlk : (Fin N → Fin q) ≃ (Fin r → Fin n → Fin q) :=
    { toFun := fun α i ℓ ↦ α (finProdFinEquiv (i, ℓ))
      invFun := fun f u ↦ f (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
      left_inv := fun _ ↦ funext fun _ ↦ by simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp }
  let eExp : ((Fin N → Fin q) × (Fin N → Fin q) × (Fin t → Fin n → Fin q)) ≃
      (Fin (2 * m + 1) × Fin n → Fin q) :=
    ((Equiv.prodCongr eBlk (Equiv.prodCongr eBlk (Equiv.refl _))).trans
      (splitThreeEquiv hpart).symm).trans (Equiv.curry _ _ _).symm
  let φ : (Fin r → S) → (Fin N → F) :=
    fun x u ↦ (x (finProdFinEquiv.symm u).1).1 (finProdFinEquiv.symm u).2
  let c' : (Fin N → Fin q) → (Fin N → Fin q) → F := fun α β ↦
    ∑ γ : Fin t → Fin n → Fin q, c (eExp (α, β, γ)) *
      (∑ z : Fin t → S, g.1 z * ∏ i : Fin t, ∏ ℓ : Fin n, (z i).1 ℓ ^ (γ i ℓ : ℕ))
  have hmat_eq : contractedMatrix hpart (solutionsIndicator A S) g.1 =
      Matrix.of fun x y : Fin r → S ↦ ∑ α : Fin N → Fin q, ∑ β : Fin N → Fin q,
        c' α β * (∏ u : Fin N, φ x u ^ (α u : ℕ)) * (∏ u : Fin N, φ y u ^ (β u : ℕ)) := by
    ext x y; rw [contractedMatrix_apply, Matrix.of_apply]
    have hblock_prod : ∀ (u : Fin r → S) (α' : Fin N → Fin q),
        (∏ i : Fin r, ∏ ℓ : Fin n, (u i).1 ℓ ^ (α' (finProdFinEquiv (i, ℓ)) : ℕ)) =
          ∏ v : Fin N, φ u v ^ (α' v : ℕ) := fun u α' ↦ by
      rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun ℓ _ ↦ by
        simp only [φ, Equiv.symm_apply_apply]
    have hexpand : ∀ z : Fin t → S, solutionsIndicator A S (joinThree hpart x y z) =
        ∑ α : Fin N → Fin q, ∑ β : Fin N → Fin q, ∑ γ : Fin t → Fin n → Fin q,
          c (eExp (α, β, γ)) * (∏ u : Fin N, φ x u ^ (α u : ℕ)) *
            (∏ u : Fin N, φ y u ^ (β u : ℕ)) *
            (∏ i : Fin t, ∏ ℓ : Fin n, (z i).1 ℓ ^ (γ i ℓ : ℕ)) := fun z ↦ by
      rw [solutionsIndicator_eq_eval_indicatorPoly, hc_eval, ← Equiv.sum_comp eExp,
        Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Fintype.prod_prod_type, prod_fin_splitThree hpart]
      simp only [eExp, eBlk, Equiv.trans_apply, Equiv.curry_symm_apply, Function.uncurry_apply_pair,
        splitThreeEquiv_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        Equiv.coe_fn_mk, joinThree_first, joinThree_second, joinThree_third, hblock_prod]; ring
    simp_rw [hexpand, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.sum_comm]
    simp only [c', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_; ring
  have hc'_vanish : ∀ α β : Fin N → Fin q,
      2 * ((r : ℝ) * d) < ((∑ u : Fin N, (α u : ℕ) + ∑ u : Fin N, (β u : ℕ) : ℕ) : ℝ) →
        c' α β = 0 := by
    intro α β hdeg_ab; refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases htot : m * n * (q - 1) < ∑ p : Fin (2 * m + 1) × Fin n, (eExp (α, β, γ) p : ℕ)
    · rw [hc_deg _ htot, zero_mul]
    · push Not at htot
      have hblock_sum : ∀ α' : Fin N → Fin q,
          (∑ i : Fin r, ∑ ℓ : Fin n, (α' (finProdFinEquiv (i, ℓ)) : ℕ)) = ∑ u : Fin N, (α' u : ℕ) :=
        fun α' ↦ by rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type, sum_fin_splitThree hpart] at htot
      simp only [eExp, eBlk, Equiv.trans_apply, Equiv.curry_symm_apply, Function.uncurry_apply_pair,
        splitThreeEquiv_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        Equiv.coe_fn_mk, joinThree_first, joinThree_second, joinThree_third, hblock_sum] at htot
      have hd_ident : ((m * n * (q - 1) : ℕ) : ℝ) = 2 * ((r : ℝ) * d) + (t : ℝ) * d := by
        have hpart_real : (r : ℝ) + (r : ℝ) + (t : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hpart
        have hm : (m : ℝ) = ((r : ℝ) + (r : ℝ) + (t : ℝ)) * ((m : ℝ) / (2 * (m : ℝ) + 1)) := by
          rw [hpart_real, mul_div_cancel₀ _ (by positivity)]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one, hm]
        dsimp [d]; ring
      have hcast := Nat.cast_le (α := ℝ).mpr htot; rw [Nat.cast_add, hd_ident] at hcast
      have hex_i : ∃ i : Fin t, γ i ∈ reducedMonomialSet q n d := by
        by_contra hall; push Not at hall
        have hsum_gt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          fun i _ ↦ show d < ((∑ ℓ : Fin n, (γ i ℓ : ℕ) : ℕ) : ℝ) by
            have hi := hall i; rwa [mem_reducedMonomialSet_iff, not_le] at hi
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
        rw [← Nat.cast_sum] at hsum_gt; linarith
      rw [sum_mul_prod_eq_zero_of_mem_factorizedSubmodule S d g γ hex_i, mul_zero]
  rw [hmat_eq]; simpa only [show 2 * ((r : ℝ) * d) / 2 = (r : ℝ) * d by ring] using
    rank_matrix_of_reduced_bivariate_le φ φ (2 * ((r : ℝ) * d)) c' hc'_vanish

/-! ### 5. Claim 2: Affine-Hull Counting and Expected Rank Lower Bound on `M(1_T)` -/

/-- The subset `T_2 ⊆ S^k` (`main.tex`, line 930) of solutions `w` of `A` in `S` whose total affine
rank and first two `r`-block affine ranks all equal `r`. -/
noncomputable def solutionsBlockMaxRankFinset {F : Type*} [Field F] {m r t k n : ℕ}
    (hpart : r + r + t = k) (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) :
    Finset (Fin k → S) :=
  @Finset.filter (Fin k → S)
    (fun w ↦ IsSolution A (fun j ↦ (w j).1) ∧ affineRankTuple (fun j ↦ (w j).1) = r ∧
      affineRankTuple (fun i : Fin r ↦ ((splitThreeEquiv hpart w).1 i).1) = r ∧
      affineRankTuple (fun i : Fin r ↦ ((splitThreeEquiv hpart w).2.1 i).1) = r)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `solutionsBlockMaxRankFinset`. -/
theorem solutionsBlockMaxRankFinset_def {F : Type*} [Field F] {m r t k n : ℕ}
    (hpart : r + r + t = k) (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) :
    solutionsBlockMaxRankFinset hpart A S =
      @Finset.filter (Fin k → S)
        (fun w ↦ IsSolution A (fun j ↦ (w j).1) ∧ affineRankTuple (fun j ↦ (w j).1) = r ∧
          affineRankTuple (fun i : Fin r ↦ ((splitThreeEquiv hpart w).1 i).1) = r ∧
          affineRankTuple (fun i : Fin r ↦ ((splitThreeEquiv hpart w).2.1 i).1) = r)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `solutionsBlockMaxRankFinset`. -/
@[simp, grind =]
theorem mem_solutionsBlockMaxRankFinset_iff {F : Type*} [Field F] {m r t k n : ℕ}
    {hpart : r + r + t = k} {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)}
    {w : Fin k → S} :
    w ∈ solutionsBlockMaxRankFinset hpart A S ↔
      IsSolution A (fun j ↦ (w j).1) ∧ affineRankTuple (fun j ↦ (w j).1) = r ∧
      affineRankTuple (fun i : Fin r ↦ ((splitThreeEquiv hpart w).1 i).1) = r ∧
      affineRankTuple (fun i : Fin r ↦ ((splitThreeEquiv hpart w).2.1 i).1) = r := by
  rw [solutionsBlockMaxRankFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]

private noncomputable def homSpan {F ι : Type*} [Field F] {n : ℕ} (x : ι → (Fin n → F)) :
    Submodule F ((Fin n → F) × F) := Submodule.span F (Set.range fun i : ι ↦ (x i, (1 : F)))

private lemma finrank_homSpan_eq_affineRankTuple {F ι : Type*} [Field F] [Fintype ι] {n : ℕ}
    (x : ι → (Fin n → F)) : Module.finrank F (homSpan x) = affineRankTuple x := by
  classical
  rw [affineRankTuple_eq_affineRank_image, Finset.affineRank_def, homSpan]
  have hset : (Set.range fun i : ι ↦ (x i, (1 : F))) =
      (fun v : Fin n → F ↦ (v, (1 : F))) '' ((Finset.univ.image x : Finset (Fin n → F)) :
        Set (Fin n → F)) := by ext p; simp
  rw [hset]

private lemma homSpan_eq_of_range_subset_of_affineRankTuple_eq {F : Type*} [Field F] {r k n : ℕ}
    {x : Fin r → (Fin n → F)} {w : Fin k → (Fin n → F)} (hx : affineRankTuple x = r)
    (hw : affineRankTuple w = r) (hsub : Set.range x ⊆ Set.range w) : homSpan x = homSpan w :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ by
    obtain ⟨j, hj⟩ := hsub ⟨i, rfl⟩; exact h ▸ Submodule.subset_span ⟨j, Prod.ext hj rfl⟩)
    (by rw [finrank_homSpan_eq_affineRankTuple, finrank_homSpan_eq_affineRankTuple, hx, hw])

private lemma card_filter_mem_homSpan_le {F : Type*} [Field F] [Fintype F] {r n : ℕ} (hr : 1 ≤ r)
    {x : Fin r → (Fin n → F)} (hx : affineRankTuple x = r) :
    (@Finset.filter (Fin n → F) (fun v ↦ (v, (1 : F)) ∈ homSpan x) (Classical.decPred _)
      Finset.univ).card ≤ Fintype.card F ^ (r - 1) := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  have hv₀ : (x i₀, (1 : F)) ∈ homSpan x := Submodule.subset_span ⟨i₀, rfl⟩
  let sndMap : homSpan x →ₗ[F] F := (LinearMap.snd F (Fin n → F) F).comp (homSpan x).subtype
  have hrng_top : LinearMap.range sndMap = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨c • ⟨(x i₀, (1 : F)), hv₀⟩, by simp [sndMap]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker sndMap
  rw [hrng_top, finrank_top, Module.finrank_self, finrank_homSpan_eq_affineRankTuple, hx] at hrn
  let H := @Finset.filter (Fin n → F) (fun v ↦ (v, (1 : F)) ∈ homSpan x) (Classical.decPred _)
    Finset.univ
  let toKer : H → LinearMap.ker sndMap := fun v ↦ ⟨⟨(v.1 - x i₀, 0),
    by simpa using (homSpan x).sub_mem ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
      v.2).2 hv₀⟩, rfl⟩
  have htoKer_inj : Injective toKer := fun _ _ h ↦
    Subtype.ext (sub_left_inj.mp (congr_arg (fun u : LinearMap.ker sndMap ↦ u.1.1.1) h))
  exact ((@Fintype.card_coe _ H _).symm.le.trans (Fintype.card_le_of_injective toKer htoKer_inj)
    ).trans (by rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker sndMap),
      show Module.finrank F (LinearMap.ker sndMap) = r - 1 by omega])

private lemma card_tuples_in_homSpan_le {F : Type*} [Field F] [Fintype F] {r m' n : ℕ} (hr : 1 ≤ r)
    {S : Finset (Fin n → F)} {x : Fin r → (Fin n → F)} (hx : affineRankTuple x = r)
    (P : Finset (Fin m' → S)) (hP : ∀ u ∈ P, ∀ i : Fin m', ((u i).1, (1 : F)) ∈ homSpan x) :
    P.card ≤ Fintype.card F ^ (m' * (r - 1)) := by
  let H := @Finset.filter (Fin n → F) (fun v ↦ (v, (1 : F)) ∈ homSpan x) (Classical.decPred _)
    Finset.univ
  let emb : P → (Fin m' → H) := fun u i ↦ ⟨(u.1 i).1,
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hP u.1 u.2 i⟩⟩
  have hemb_inj : Injective emb := fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦
    Subtype.ext (congr_arg (Subtype.val : H → (Fin n → F)) (congr_fun h i)))
  exact (((Fintype.card_coe P).symm.le.trans (Fintype.card_le_of_injective emb hemb_inj)).trans
    (by simpa using Nat.pow_le_pow_left (card_filter_mem_homSpan_le hr hx) m')).trans_eq
    (by rw [← pow_mul, Nat.mul_comm])

private lemma card_subtype_tuples_le_not_li {F U : Type*} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {r n : ℕ} {S : Finset (Fin n → F)}
    (Sub : Finset (Fin r → S)) {φ : (Fin n → F) → U} (hφ : Injective φ)
    (himp : ∀ x ∈ Sub, ¬ LinearIndependent F (fun j ↦ φ (x j).1)) :
    Sub.card ≤ r * Fintype.card F ^ (r - 1) * Fintype.card F ^ ((r - 1) * n) := by
  classical
  let q := Fintype.card F
  let Dj : Fin r → Finset (Fin r → (Fin n → F)) := fun j₀ ↦ Finset.univ.filter fun x ↦
    φ (x j₀) ∈ Submodule.span F (Set.range fun j : {j : Fin r // j ≠ j₀} ↦ φ (x j.1))
  let emb : Sub → Finset.univ.biUnion Dj := fun x ↦ ⟨fun j ↦ (x.1 j).1, by
    obtain ⟨g, hsum, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp (himp x.1 x.2)
    refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ g j • φ (x.1 j).1) (Finset.mem_univ j₀)
    rw [hsum] at hsplit
    have hiso : φ (x.1 j₀).1 = ∑ j ∈ Finset.univ.erase j₀, (-(g j₀)⁻¹ * g j) • φ (x.1 j).1 := by
      rw [show φ (x.1 j₀).1 = (g j₀)⁻¹ • (-(∑ j ∈ Finset.univ.erase j₀, g j • φ (x.1 j).1)) by
        rw [← eq_neg_of_add_eq_zero_left hsplit, inv_smul_smul₀ hj₀], smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← neg_smul, smul_smul, neg_mul]
    rw [hiso]; exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨j, Finset.ne_of_mem_erase hj⟩, rfl⟩)⟩
  have hemb_inj : Injective emb := fun _ _ h ↦
    Subtype.ext (funext fun j ↦ Subtype.ext (congr_fun (congr_arg Subtype.val h) j))
  have hDj_card : ∀ j₀ : Fin r, (Dj j₀).card ≤ q ^ (r - 1) * q ^ ((r - 1) * n) := fun j₀ ↦ by
    let Rest := {j : Fin r // j ≠ j₀} → (Fin n → F)
    let fiber : Rest → Finset (Fin n → F) := fun rest ↦ Finset.univ.filter fun v ↦
      φ v ∈ Submodule.span F (Set.range fun j : {j : Fin r // j ≠ j₀} ↦ φ (rest j))
    have hfiber_le : ∀ rest : Rest, (fiber rest).card ≤ q ^ (r - 1) := fun rest ↦ by
      let W := Submodule.span F (Set.range fun j : {j : Fin r // j ≠ j₀} ↦ φ (rest j))
      have hW_dim : Module.finrank F W ≤ r - 1 := (finrank_span_le_card _).trans
        ((Finset.card_le_card fun u hu ↦ by
          rcases Set.mem_toFinset.mp hu with ⟨j, rfl⟩
          exact Finset.mem_image_of_mem (fun j : {j : Fin r // j ≠ j₀} ↦ φ (rest j))
            (Finset.mem_univ j)).trans (Finset.card_image_le.trans (by simp)))
      let toW : fiber rest → W := fun v ↦ ⟨φ v.1, (Finset.mem_filter.mp v.2).2⟩
      have htoW_inj : Injective toW := fun _ _ h ↦ Subtype.ext (hφ (congr_arg Subtype.val h))
      let instW : Fintype W := Module.fintypeOfFintype (Module.Free.chooseBasis F W)
      exact (((Fintype.card_coe _).symm.le.trans
        (@Fintype.card_le_of_injective _ _ _ instW toW htoW_inj)).trans_eq
        (@Module.card_eq_pow_finrank F W _ _ _ _ instW)).trans
        (Nat.pow_le_pow_right Fintype.one_lt_card.le hW_dim)
    let toSigma : Dj j₀ → Σ rest : Rest, fiber rest := fun x ↦ ⟨fun j ↦ x.1 j.1,
      ⟨x.1 j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩⟩
    have htoSigma_inj : Injective toSigma := fun x₁ x₂ h ↦ Subtype.ext (funext fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; exact congr_arg (fun s : Σ rest : Rest, fiber rest ↦ s.2.1) h
      · exact congr_fun (congr_arg Sigma.fst h) ⟨j, hj⟩)
    calc (Dj j₀).card = Fintype.card (Dj j₀) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Σ rest : Rest, fiber rest) :=
          Fintype.card_le_of_injective toSigma htoSigma_inj
      _ = ∑ rest : Rest, (fiber rest).card := by simp only [Fintype.card_sigma, Fintype.card_coe]
      _ ≤ ∑ _rest : Rest, q ^ (r - 1) := Finset.sum_le_sum fun rest _ ↦ hfiber_le rest
      _ = q ^ (r - 1) * q ^ ((r - 1) * n) := by simp [Rest, q, ← pow_mul, Nat.mul_comm]
  calc Sub.card ≤ (Finset.univ.biUnion Dj).card :=
        (Fintype.card_coe Sub).symm.le.trans
          ((Fintype.card_le_of_injective emb hemb_inj).trans (Fintype.card_coe _).le)
    _ ≤ ∑ j₀ : Fin r, (Dj j₀).card := Finset.card_biUnion_le
    _ ≤ ∑ _j₀ : Fin r, q ^ (r - 1) * q ^ ((r - 1) * n) := Finset.sum_le_sum fun j₀ _ ↦ hDj_card j₀
    _ = r * Fintype.card F ^ (r - 1) * Fintype.card F ^ ((r - 1) * n) := by
        simp [q, Nat.mul_assoc]

private lemma card_low_affineRank_tuples_le {F : Type*} [Field F] [Fintype F] {r n : ℕ} (hr : 1 ≤ r)
    {S : Finset (Fin n → F)} (Sub : Finset (Fin r → S))
    (hSub : ∀ x ∈ Sub, affineRankTuple (fun j ↦ (x j).1) ≤ r - 1) :
    Sub.card ≤ r * Fintype.card F ^ (r - 1) * Fintype.card F ^ ((r - 1) * n) :=
  card_subtype_tuples_le_not_li Sub (φ := fun v : Fin n → F ↦ (v, (1 : F)))
    (fun _ _ h ↦ (Prod.mk.inj h).1) fun x hx hli ↦ by
      have hle := hSub x hx
      have hcard := finrank_span_eq_card hli
      rw [Fintype.card_fin] at hcard
      have hreq : Module.finrank F (Submodule.span F (Set.range fun j : Fin r ↦ ((x j).1, (1 : F))))
          = affineRankTuple (fun j ↦ (x j).1) := finrank_homSpan_eq_affineRankTuple _
      rw [hreq] at hcard; omega

private lemma card_homSpan_contains_fixed_le {F : Type*} [Field F] [Fintype F] {r n : ℕ}
    {S : Finset (Fin n → F)} (b : Fin n → F) (Sub : Finset (Fin r → S))
    (hSub : ∀ x ∈ Sub, (b, (1 : F)) ∈ homSpan (fun j ↦ (x j).1)) :
    Sub.card ≤ r * Fintype.card F ^ (r - 1) * Fintype.card F ^ ((r - 1) * n) :=
  card_subtype_tuples_le_not_li Sub (φ := fun v : Fin n → F ↦ v - b)
    (fun _ _ h ↦ sub_left_inj.mp h) fun x hx hli ↦ by
      have hmem := hSub x hx
      rw [homSpan, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc1 : ∑ j : Fin r, c j • (x j).1 = b := by
        simpa [Prod.fst_sum] using congr_arg Prod.fst hc
      have hc2 : ∑ j : Fin r, c j = 1 := by simpa [Prod.snd_sum] using congr_arg Prod.snd hc
      have hrel : ∑ j : Fin r, c j • ((x j).1 - b) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hc1, ← Finset.sum_smul, hc2, one_smul,
          sub_self]
      simp [Fintype.linearIndependent_iff.mp hli c hrel] at hc2

private lemma matrix_rank_le_card_row_superset {I J F : Type*} [Field F] [Finite I] [Fintype J]
    (M : Matrix I J F) (R₀ : Finset I) (hsupp : ∀ i : I, i ∉ R₀ → M i = 0) :
    M.rank ≤ R₀.card := by
  classical
  rw [M.rank_eq_finrank_span_row]; have hle : Submodule.span F (Set.range M) ≤
      Submodule.span F ((R₀.image M : Finset (J → F)) : Set (J → F)) :=
    Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ if hi : i ∈ R₀ then
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem M hi))
    else by rw [hsupp i hi]; exact Submodule.zero_mem _
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans
    (by simpa using Finset.card_image_le (f := M) (s := R₀)))

private lemma matrix_rank_le_card_matrixSupportFinset {I J F : Type*} [Field F]
    [Fintype I] [Fintype J] (M : Matrix I J F) : M.rank ≤ (matrixSupportFinset M).card := by
  classical
  refine (matrix_rank_le_card_row_superset M ((matrixSupportFinset M).image Prod.fst)
    fun i hi ↦ ?_).trans Finset.card_image_le
  ext j; by_contra hne
  exact hi (Finset.mem_image.mpr ⟨(i, j), mem_matrixSupportFinset_iff.mpr hne, rfl⟩)

private lemma matrix_rank_add_le_local {I J F : Type*} [Field F] [Fintype J]
    (M₁ M₂ : Matrix I J F) : (M₁ + M₂).rank ≤ M₁.rank + M₂.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (M₁.mulVecLin + M₂.mulVecLin) ≤
      LinearMap.range M₁.mulVecLin ⊔ LinearMap.range M₂.mulVecLin := fun _ ⟨v, h⟩ ↦
    h ▸ Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M₁.mulVecLin) (LinearMap.range M₂.mulVecLin)
  have hmono := Submodule.finrank_mono hle; omega

private lemma card_filter_sum_ne_zero_eq {F α : Type*} [Field F] [Fintype F]
    [Fintype α] [DecidableEq α] {U : Finset α} (hU : U.Nonempty) :
    ((@Finset.filter (α → F) (fun h ↦ ∑ u ∈ U, h u ≠ 0) (Classical.decPred _) Finset.univ).card :
      ℝ) = (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) *
        ((Fintype.card F : ℝ) ^ Fintype.card α) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU; let L : (α → F) →ₗ[F] F :=
    { toFun := fun h ↦ ∑ u ∈ U, h u
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hrng : LinearMap.range L = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨c • Pi.single u₀ 1, by simp [L, hu₀]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrng, finrank_top, Module.finrank_self] at hrn
  have hcard_tot : Fintype.card (α → F) = Fintype.card F * Fintype.card (LinearMap.ker L) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := α → F),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L), ← hrn, pow_add, pow_one, mul_comm]
  let Z := Finset.univ.filter fun h : α → F ↦ ∑ u ∈ U, h u = 0
  let NZ := Finset.univ.filter fun h : α → F ↦ ∑ u ∈ U, h u ≠ 0
  have hZ_card : Z.card = Fintype.card (LinearMap.ker L) :=
    (Fintype.card_coe Z).symm.trans (Fintype.card_congr
      ⟨fun h ↦ ⟨h.1, (Finset.mem_filter.mp h.2).2⟩,
        fun h ↦ ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)
  have hNZ_nat : NZ.card = (Fintype.card F - 1) * Fintype.card (LinearMap.ker L) := by
    have hpart : NZ.card + Z.card = Fintype.card (α → F) := by
      rw [show NZ = Finset.univ \ Z by ext h; simp [NZ, Z]]
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
    rw [hZ_card, hcard_tot] at hpart
    have hmul : (Fintype.card F - 1) * Fintype.card (LinearMap.ker L) +
        Fintype.card (LinearMap.ker L) = Fintype.card F * Fintype.card (LinearMap.ker L) := by
      simpa [Nat.sub_mul, one_mul] using Nat.sub_add_cancel
        (Nat.mul_le_mul_right (Fintype.card (LinearMap.ker L)) Fintype.card_pos)
    omega
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hNZ_real : (NZ.card : ℝ) = ((Fintype.card F : ℝ) - 1) *
      (Fintype.card (LinearMap.ker L) : ℝ) := by
    rw [hNZ_nat, Nat.cast_mul, Nat.cast_sub Fintype.card_pos]; simp
  have htot_real : ((Fintype.card F : ℝ) ^ Fintype.card α) =
      (Fintype.card F : ℝ) * (Fintype.card (LinearMap.ker L) : ℝ) := by
    exact_mod_cast (by rwa [Fintype.card_fun] at hcard_tot :
      Fintype.card F ^ Fintype.card α = Fintype.card F * Fintype.card (LinearMap.ker L))
  rw [show (@Finset.filter (α → F) (fun h ↦ ∑ u ∈ U, h u ≠ 0) (Classical.decPred _)
    Finset.univ) = NZ by ext h; simp [NZ], hNZ_real, htot_real]; field_simp [hq_ne]

private noncomputable def indOf {α F : Type*} [Zero F] [One F] (X : Finset α) : α → F :=
  fun w ↦ @ite F (w ∈ X) (Classical.dec _) 1 0

private lemma mem_homSpan_first_of_mem_T₂ {F : Type*} [Field F] {m r t k n : ℕ}
    {hpart : r + r + t = k} {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)}
    {x y : Fin r → S} {z : Fin t → S}
    (hw : joinThree hpart x y z ∈ solutionsBlockMaxRankFinset hpart A S) (j : Fin k) :
    ((joinThree hpart x y z j).1, (1 : F)) ∈ homSpan (fun a ↦ (x a).1) := by
  obtain ⟨_, hwr, hxr, _⟩ := mem_solutionsBlockMaxRankFinset_iff.mp hw
  rw [splitThreeEquiv_joinThree] at hxr; dsimp only at hxr
  rw [homSpan_eq_of_range_subset_of_affineRankTuple_eq hxr hwr fun _ ⟨i, h⟩ ↦
    ⟨Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i)), by simp [← h]⟩]
  exact Submodule.subset_span ⟨j, rfl⟩

private lemma first_mem_homSpan_second_of_mem_T₂ {F : Type*} [Field F] {m r t k n : ℕ}
    {hpart : r + r + t = k} {A : Matrix (Fin m) (Fin k) F} {S : Finset (Fin n → F)}
    {x y : Fin r → S} {z : Fin t → S}
    (hw : joinThree hpart x y z ∈ solutionsBlockMaxRankFinset hpart A S) (i : Fin r) :
    ((x i).1, (1 : F)) ∈ homSpan (fun a ↦ (y a).1) := by
  obtain ⟨_, hwr, _, hyr⟩ := mem_solutionsBlockMaxRankFinset_iff.mp hw
  rw [splitThreeEquiv_joinThree] at hyr; dsimp only at hyr
  rw [homSpan_eq_of_range_subset_of_affineRankTuple_eq hyr hwr fun _ ⟨a, h⟩ ↦
    ⟨Fin.cast hpart (Fin.castAdd t (Fin.natAdd r a)), by dsimp only; rw [joinThree_second, ← h]⟩]
  exact Submodule.subset_span
    ⟨Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i)), by simp only [joinThree_first]⟩

private lemma card_sdiff_solutionsBlockMaxRank_le {F : Type*} [Field F] [Fintype F]
    {m r t k n : ℕ} [DecidableEq (Fin n → F)] (hr : 1 ≤ r) (ht1 : 1 ≤ t) (hpart : r + r + t = k)
    (A : Matrix (Fin m) (Fin k) F) (S S' : Finset (Fin n → F)) (T₃ : Finset (Fin k → S))
    (hT₃_mem : ∀ w, w ∈ T₃ ↔
      w ∈ solutionsBlockMaxRankFinset hpart A S ∧
        ∀ i : Fin t, ((splitThreeEquiv hpart w).2.2 i).1 ∈ S') :
    2 * (solutionsBlockMaxRankFinset hpart A S \ T₃).card ≤
      t * (S \ S').card * (r * Fintype.card F ^ (r - 1 + r * (r - 1) + r * t)) *
        Fintype.card F ^ ((r - 1) * n) := by
  classical
  let T₂ := solutionsBlockMaxRankFinset hpart A S; let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let Bad : Fin t → (Fin n → F) → Finset (Fin k → S) := fun i b ↦
    T₂.filter fun w ↦ ((splitThreeEquiv hpart w).2.2 i).1 = b
  have hsdiff_sub : T₂ \ T₃ ⊆ Finset.univ.biUnion fun i : Fin t ↦ (S \ S').biUnion (Bad i) := by
    intro w hw; obtain ⟨hw₂, hw₃⟩ := Finset.mem_sdiff.mp hw
    have hnot : ¬ ∀ i : Fin t, ((splitThreeEquiv hpart w).2.2 i).1 ∈ S' :=
      fun hall ↦ hw₃ ((hT₃_mem w).mpr ⟨hw₂, hall⟩)
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨_, Finset.mem_sdiff.mpr ⟨((splitThreeEquiv hpart w).2.2 i).2, hi⟩,
        Finset.mem_filter.mpr ⟨hw₂, rfl⟩⟩⟩
  have hBad_card : ∀ (i : Fin t) (b : Fin n → F),
      2 * (Bad i b).card ≤ r * q ^ (r - 1 + r * (r - 1) + r * t) * q ^ ((r - 1) * n) := fun i b ↦ by
    let XsetR := Finset.univ.filter fun x : Fin r → S ↦
      (b, (1 : F)) ∈ homSpan (fun a ↦ (x a).1) ∧ affineRankTuple (fun a ↦ (x a).1) = r
    have hXsetR_le :=
      card_homSpan_contains_fixed_le b XsetR fun x hx ↦ (Finset.mem_filter.mp hx).2.1
    let Yset : (Fin r → S) → Finset (Fin r → S) := fun x ↦
      Finset.univ.filter fun y ↦ ∀ a : Fin r, ((y a).1, (1 : F)) ∈ homSpan (fun c ↦ (x c).1)
    let Zrest : (Fin r → S) → Finset ({j : Fin t // j ≠ i} → S) := fun x ↦
      Finset.univ.filter fun z' ↦
        ∀ j : {j : Fin t // j ≠ i}, ((z' j).1, (1 : F)) ∈ homSpan (fun c ↦ (x c).1)
    have hYZR_le : ∀ x : XsetR, (Yset x.1).card * (Zrest x.1).card ≤
        q ^ (r * (r - 1)) * q ^ ((t - 1) * (r - 1)) := fun x ↦ by
      have hxr : affineRankTuple (fun a ↦ (x.1 a).1) = r := (Finset.mem_filter.mp x.2).2.2
      have hZ : (Zrest x.1).card ≤ q ^ ((t - 1) * (r - 1)) := by
        have eqv : {j : Fin t // j ≠ i} ≃ Fin (t - 1) := Fintype.equivFinOfCardEq (by simp)
        let P' := Finset.univ.filter fun u : Fin (t - 1) → S ↦
          ∀ j : Fin (t - 1), ((u j).1, (1 : F)) ∈ homSpan (fun c ↦ (x.1 c).1)
        let embZ : Zrest x.1 → P' := fun z' ↦ ⟨fun j ↦ z'.1 (eqv.symm j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (Finset.mem_filter.mp z'.2).2 _⟩⟩
        have hembZ_inj : Injective embZ := fun z₁ z₂ h ↦ Subtype.ext (funext fun j ↦ by
          simpa [embZ] using congr_fun (congr_arg Subtype.val h) (eqv j))
        exact ((Fintype.card_coe _).symm.le.trans
          ((Fintype.card_le_of_injective embZ hembZ_inj).trans (Fintype.card_coe P').le)).trans
          (card_tuples_in_homSpan_le hr hxr P' fun u hu ↦ (Finset.mem_filter.mp hu).2)
      exact Nat.mul_le_mul
        (card_tuples_in_homSpan_le hr hxr (Yset x.1) fun y hy ↦ (Finset.mem_filter.mp hy).2) hZ
    let toSigma : Bad i b → Σ x : XsetR, Yset x.1 ×ˢ Zrest x.1 := fun w ↦ by
      let x := (splitThreeEquiv hpart w.1).1; let y := (splitThreeEquiv hpart w.1).2.1
      let z := (splitThreeEquiv hpart w.1).2.2; have hw_bad := Finset.mem_filter.mp w.2
      have hw₂ : joinThree hpart x y z ∈ T₂ := by simpa [x, y, z] using hw_bad.1
      have hxr := (mem_solutionsBlockMaxRankFinset_iff.mp hw_bad.1).2.2.1
      have hz_i : ((z i).1, (1 : F)) ∈ homSpan (fun a ↦ (x a).1) := by
        simpa only [joinThree_third] using
          mem_homSpan_first_of_mem_T₂ hw₂ (Fin.cast hpart (Fin.natAdd (r + r) i))
      exact ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_bad.2 ▸ hz_i, hxr⟩⟩,
        ⟨(y, fun j ↦ z j.1), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ by
              simpa only [joinThree_second] using
                mem_homSpan_first_of_mem_T₂ hw₂ (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r a)))⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
              simpa only [joinThree_third] using
                mem_homSpan_first_of_mem_T₂ hw₂ (Fin.cast hpart (Fin.natAdd (r + r) j.1))⟩⟩⟩⟩
    have htoSigma_inj : Injective toSigma := fun w₁ w₂ h ↦ Subtype.ext
      ((splitThreeEquiv hpart).injective (Prod.ext
        (congr_arg (fun s : Σ x : XsetR, Yset x.1 ×ˢ Zrest x.1 ↦ s.1.1) h) (Prod.ext
        (congr_arg (fun s : Σ x : XsetR, Yset x.1 ×ˢ Zrest x.1 ↦ s.2.1.1) h) (funext fun j ↦ by
          by_cases hji : j = i
          · subst hji; exact Subtype.ext ((Finset.mem_filter.mp w₁.2).2.trans
              (Finset.mem_filter.mp w₂.2).2.symm)
          · exact Subtype.ext (congr_arg Subtype.val (congr_fun
              (congr_arg (fun s : Σ x : XsetR, Yset x.1 ×ˢ Zrest x.1 ↦ s.2.1.2) h) ⟨j, hji⟩))))))
    have hBad_raw : (Bad i b).card ≤ XsetR.card * (q ^ (r * (r - 1)) * q ^ ((t - 1) * (r - 1))) :=
      calc (Bad i b).card = Fintype.card (Bad i b) := (Fintype.card_coe _).symm
        _ ≤ Fintype.card (Σ x : XsetR, Yset x.1 ×ˢ Zrest x.1) :=
            Fintype.card_le_of_injective toSigma htoSigma_inj
        _ = ∑ x : XsetR, (Yset x.1).card * (Zrest x.1).card := by
            simp only [Fintype.card_sigma, Fintype.card_coe]; simp_rw [Finset.card_product]
        _ ≤ ∑ _x : XsetR, q ^ (r * (r - 1)) * q ^ ((t - 1) * (r - 1)) :=
            Finset.sum_le_sum fun x _ ↦ hYZR_le x
        _ = XsetR.card * (q ^ (r * (r - 1)) * q ^ ((t - 1) * (r - 1))) := by simp
    have hpow_two : 2 * q ^ ((t - 1) * (r - 1)) ≤ q ^ (r * t) :=
      (Nat.mul_le_mul_right _ hq2).trans (by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega)
          ((Nat.add_le_add (Nat.mul_le_mul_left (t - 1) (Nat.sub_le r 1)) hr).trans_eq
            (by rw [← Nat.add_one_mul, Nat.sub_add_cancel ht1, Nat.mul_comm])))
    calc 2 * (Bad i b).card
        ≤ (XsetR.card * q ^ (r * (r - 1))) * (2 * q ^ ((t - 1) * (r - 1))) := by
          have := Nat.mul_le_mul_left 2 hBad_raw; linarith
      _ ≤ ((r * q ^ (r - 1) * q ^ ((r - 1) * n)) * q ^ (r * (r - 1))) * q ^ (r * t) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hXsetR_le) hpow_two
      _ = r * q ^ (r - 1 + r * (r - 1) + r * t) * q ^ ((r - 1) * n) := by
          rw [pow_add, pow_add]; ring
  calc 2 * (T₂ \ T₃).card
      ≤ 2 * (Finset.univ.biUnion fun i : Fin t ↦ (S \ S').biUnion (Bad i)).card :=
        Nat.mul_le_mul_left 2 (Finset.card_le_card hsdiff_sub)
    _ ≤ ∑ i : Fin t, 2 * ((S \ S').biUnion (Bad i)).card := by
        simpa only [Finset.mul_sum] using Nat.mul_le_mul_left 2 Finset.card_biUnion_le
    _ ≤ ∑ i : Fin t, ∑ b ∈ S \ S', 2 * (Bad i b).card := Finset.sum_le_sum fun i _ ↦ by
        simpa only [Finset.mul_sum] using Nat.mul_le_mul_left 2 Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin t, ∑ _b ∈ S \ S', r * q ^ (r - 1 + r * (r - 1) + r * t) * q ^ ((r - 1) * n) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun b _ ↦ hBad_card i b
    _ = t * (S \ S').card * (r * q ^ (r - 1 + r * (r - 1) + r * t)) * q ^ ((r - 1) * n) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private lemma expected_rank_contractedMatrix_T₃_ge {F : Type*} [Field F] [Fintype F]
    {m r t k n : ℕ} [DecidableEq (Fin n → F)] (hr : 1 ≤ r) (hpart : r + r + t = k)
    (A : Matrix (Fin m) (Fin k) F) {S S' : Finset (Fin n → F)} (hS' : S' ⊆ S)
    (ext : ((Fin t → S') → F) → ((Fin t → S) → F))
    (hext : ∀ (h : (Fin t → S') → F) (w : Fin t → S'),
      ext h (fun i ↦ ⟨(w i).1, hS' (w i).2⟩) = h w)
    (T₃ : Finset (Fin k → S))
    (hT₃_mem : ∀ w, w ∈ T₃ ↔
      w ∈ solutionsBlockMaxRankFinset hpart A S ∧
        ∀ i : Fin t, ((splitThreeEquiv hpart w).2.2 i).1 ∈ S') :
    let q := Fintype.card F
    (((q : ℝ) - 1) / ((q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)) * (q : ℝ) ^ (r * t))) *
        (T₃.card : ℝ) ≤
      (∑ h : (Fin t → S') → F, ((contractedMatrix hpart (indOf T₃) (ext h)).rank : ℝ)) /
        (Fintype.card ((Fin t → S') → F) : ℝ) := by
  classical
  intro q; let Ω := (Fin t → S') → F; let M₃ : Ω → Matrix (Fin r → S) (Fin r → S) F :=
    fun h ↦ contractedMatrix hpart (indOf T₃) (ext h)
  have hT₃_sub_T₂ : ∀ {w}, w ∈ T₃ → w ∈ solutionsBlockMaxRankFinset hpart A S :=
    fun hw ↦ ((hT₃_mem _).mp hw).1
  generalize hR_def : (Finset.univ.filter fun p : (Fin r → S) × (Fin r → S) ↦
    ∃ z : Fin t → S, joinThree hpart p.1 p.2 z ∈ T₃) = R
  have hR_mem : ∀ p, p ∈ R ↔ ∃ z : Fin t → S, joinThree hpart p.1 p.2 z ∈ T₃ := fun p ↦ by
    rw [← hR_def]; simp
  have hT₃_le_R : T₃.card ≤ R.card * q ^ (r * t) := by
    let Zfib : (Fin r → S) × (Fin r → S) → Finset (Fin t → S) := fun p ↦
      Finset.univ.filter fun z ↦ joinThree hpart p.1 p.2 z ∈ T₃
    have hZfib_le : ∀ p ∈ R, (Zfib p).card ≤ q ^ (r * t) := fun p hp ↦ by
      obtain ⟨z₀, hz₀⟩ := (hR_mem p).mp hp
      have hxr : affineRankTuple (fun a ↦ (p.1 a).1) = r := by
        simpa [splitThreeEquiv_joinThree] using
          (mem_solutionsBlockMaxRankFinset_iff.mp (hT₃_sub_T₂ hz₀)).2.2.1
      exact (card_tuples_in_homSpan_le hr hxr (Zfib p) fun z hz i ↦ by
        simpa only [joinThree_third] using mem_homSpan_first_of_mem_T₂
          (hT₃_sub_T₂ (Finset.mem_filter.mp hz).2) (Fin.cast hpart (Fin.natAdd (r + r) i))).trans
        (Nat.pow_le_pow_right Fintype.card_pos
          (by rw [Nat.mul_comm t]; exact Nat.mul_le_mul_right t (Nat.sub_le r 1)))
    let toSigmaR : T₃ → Σ p : R, Zfib p.1 := fun w ↦ by
      let s := splitThreeEquiv hpart w.1
      have hw₃ : joinThree hpart s.1 s.2.1 s.2.2 ∈ T₃ := by simp [s, w.2]
      exact ⟨⟨(s.1, s.2.1), (hR_mem _).mpr ⟨s.2.2, hw₃⟩⟩,
        ⟨s.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₃⟩⟩⟩
    have htoSigmaR_inj : Injective toSigmaR := fun w₁ w₂ h ↦ Subtype.ext
      ((splitThreeEquiv hpart).injective (Prod.ext
        (Prod.mk.inj (congr_arg (fun s : Σ p : R, Zfib p.1 ↦ s.1.1) h)).1
        (Prod.ext (Prod.mk.inj (congr_arg (fun s : Σ p : R, Zfib p.1 ↦ s.1.1) h)).2
          (congr_arg (fun s : Σ p : R, Zfib p.1 ↦ s.2.1) h))))
    calc T₃.card = Fintype.card T₃ := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Σ p : R, Zfib p.1) := Fintype.card_le_of_injective toSigmaR htoSigmaR_inj
      _ = ∑ p : R, (Zfib p.1).card := by simp only [Fintype.card_sigma, Fintype.card_coe]
      _ ≤ ∑ _p : R, q ^ (r * t) := Finset.sum_le_sum fun p _ ↦ hZfib_le p.1 p.2
      _ = R.card * q ^ (r * t) := by simp
  have hM₃_row_col : ∀ h : Ω,
      ((matrixSupportFinset (M₃ h)).card : ℝ) / ((q : ℝ) ^ (2 * r * (r - 1))) ≤
        ((M₃ h).rank : ℝ) := fun h ↦ by
    have hsupp_in_R : ∀ x y : Fin r → S, M₃ h x y ≠ 0 → (x, y) ∈ R := fun x y hne ↦
      (hR_mem (x, y)).mpr (by
        by_contra hno; push Not at hno
        exact hne (Finset.sum_eq_zero fun z _ ↦ by simp [indOf, hno z]))
    have hrow_deg : ∀ x : Fin r → S, (rowSupportFinset (M₃ h) x).card ≤ q ^ (r * (r - 1)) :=
      fun x ↦ (rowSupportFinset (M₃ h) x).eq_empty_or_nonempty.elim (by simp +contextual)
        fun ⟨y₀, hy₀⟩ ↦ by
          obtain ⟨z₀, hz₀⟩ :=
            (hR_mem (x, y₀)).mp (hsupp_in_R x y₀ (mem_rowSupportFinset_iff.mp hy₀))
          have hxr : affineRankTuple (fun a ↦ (x a).1) = r := by
            simpa [splitThreeEquiv_joinThree] using
              (mem_solutionsBlockMaxRankFinset_iff.mp (hT₃_sub_T₂ hz₀)).2.2.1
          exact card_tuples_in_homSpan_le hr hxr (rowSupportFinset (M₃ h) x) fun y hy a ↦ by
            obtain ⟨z, hz⟩ := (hR_mem (x, y)).mp (hsupp_in_R x y (mem_rowSupportFinset_iff.mp hy))
            simpa only [joinThree_second] using mem_homSpan_first_of_mem_T₂
              (hT₃_sub_T₂ hz) (Fin.cast hpart (Fin.castAdd t (Fin.natAdd r a)))
    have hcol_deg : ∀ y : Fin r → S, (colSupportFinset (M₃ h) y).card ≤ q ^ (r * (r - 1)) :=
      fun y ↦ (colSupportFinset (M₃ h) y).eq_empty_or_nonempty.elim (by simp +contextual)
        fun ⟨x₀, hx₀⟩ ↦ by
          obtain ⟨z₀, hz₀⟩ :=
            (hR_mem (x₀, y)).mp (hsupp_in_R x₀ y (mem_colSupportFinset_iff.mp hx₀))
          have hyr : affineRankTuple (fun a ↦ (y a).1) = r := by
            simpa [splitThreeEquiv_joinThree] using
              (mem_solutionsBlockMaxRankFinset_iff.mp (hT₃_sub_T₂ hz₀)).2.2.2
          exact card_tuples_in_homSpan_le hr hyr (colSupportFinset (M₃ h) y) fun x hx a ↦ by
            obtain ⟨z, hz⟩ := (hR_mem (x, y)).mp (hsupp_in_R x y (mem_colSupportFinset_iff.mp hx))
            exact first_mem_homSpan_second_of_mem_T₂ (hT₃_sub_T₂ hz) a
    have hlem := div_sq_le_rank_of_row_col_support_le (M₃ h) hrow_deg hcol_deg
    have hpow_sq : (((q ^ (r * (r - 1)) : ℕ) : ℝ) ^ 2) = (q : ℝ) ^ (2 * r * (r - 1)) := by
      rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
    rwa [hpow_sq] at hlem
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩ_card : (Fintype.card Ω : ℝ) = (q : ℝ) ^ Fintype.card (Fin t → S') := by
    rw [Fintype.card_fun, Nat.cast_pow]
  let ιS' : (Fin t → S') → (Fin t → S) := fun w i ↦ ⟨(w i).1, hS' (w i).2⟩
  have hιS'_inj : Injective ιS' := fun w₁ w₂ h ↦
    funext fun i ↦ Subtype.ext (congr_arg (Subtype.val : S → (Fin n → F)) (congr_fun h i))
  have hexp_supp : (∑ h : Ω, ((matrixSupportFinset (M₃ h)).card : ℝ)) =
      (((q : ℝ) - 1) / (q : ℝ)) * (R.card : ℝ) * (Fintype.card Ω : ℝ) := by
    have hcard_R : ∀ h : Ω, (matrixSupportFinset (M₃ h)).card =
        ∑ p ∈ R, if M₃ h p.1 p.2 ≠ 0 then 1 else 0 := fun h ↦ by
      rw [← Finset.card_filter]; refine congr_arg Finset.card (Finset.ext fun p ↦ ?_)
      simp only [mem_matrixSupportFinset_iff, Finset.mem_filter]
      refine ⟨fun hne ↦ ⟨(hR_mem p).mpr ?_, hne⟩, fun hp ↦ hp.2⟩
      by_contra hno; push Not at hno
      exact hne (Finset.sum_eq_zero fun z _ ↦ by simp [indOf, hno z])
    simp_rw [hcard_R, Nat.cast_sum]; rw [Finset.sum_comm]
    have hp_each : ∀ p ∈ R, (∑ h : Ω, ((if M₃ h p.1 p.2 ≠ 0 then 1 else 0 : ℕ) : ℝ)) =
        (((q : ℝ) - 1) / (q : ℝ)) * ((q : ℝ) ^ Fintype.card (Fin t → S')) := fun p hp ↦ by
      let U := Finset.univ.filter fun w : Fin t → S' ↦ joinThree hpart p.1 p.2 (ιS' w) ∈ T₃
      have hex_pre : ∀ z, joinThree hpart p.1 p.2 z ∈ T₃ → ∃ w : Fin t → S', ιS' w = z :=
        fun z hz ↦ by
          have hz_S' := ((hT₃_mem _).mp hz).2; simp only [splitThreeEquiv_joinThree] at hz_S'
          exact ⟨fun i ↦ ⟨(z i).1, hz_S' i⟩, funext fun i ↦ Subtype.ext rfl⟩
      have hU_nonempty : U.Nonempty := by
        obtain ⟨z, hz⟩ := (hR_mem p).mp hp; obtain ⟨w, rfl⟩ := hex_pre z hz
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
      have hentry_eq : ∀ h : Ω, M₃ h p.1 p.2 = ∑ w ∈ U, h w := fun h ↦ by
        have hmap_eq : ∑ w ∈ U, h w = ∑ z ∈ U.map ⟨ιS', hιS'_inj⟩,
            indOf T₃ (joinThree hpart p.1 p.2 z) * ext h z := by
          simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hw_mem := (Finset.mem_filter.mp hw).2
          simp only [indOf, hw_mem, ↓reduceIte, one_mul]; exact (hext h w).symm
        change ∑ z : Fin t → S, indOf T₃ (joinThree hpart p.1 p.2 z) * ext h z = _
        rw [hmap_eq]; refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz_not ↦ ?_).symm
        by_cases hz_T₃ : joinThree hpart p.1 p.2 z ∈ T₃
        · obtain ⟨w, rfl⟩ := hex_pre z hz_T₃
          exact absurd (Finset.mem_map.mpr
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_T₃⟩, rfl⟩) hz_not
        · simp only [indOf, hz_T₃, ↓reduceIte, zero_mul]
      simp_rw [hentry_eq]
      have hsum_filter : (∑ h : Ω, ((if ∑ w ∈ U, h w ≠ 0 then 1 else 0 : ℕ) : ℝ)) =
          ((@Finset.filter Ω (fun h ↦ ∑ w ∈ U, h w ≠ 0) (Classical.decPred _)
            Finset.univ).card : ℝ) := by
        rw [← Nat.cast_sum, Finset.card_filter]; congr 1
        exact Finset.sum_congr rfl fun h _ ↦ by by_cases hh : ∑ w ∈ U, h w ≠ 0 <;> simp [hh]
      rw [hsum_filter]; exact card_filter_sum_ne_zero_eq (α := Fin t → S') hU_nonempty
    rw [Finset.sum_congr rfl hp_each, Finset.sum_const, nsmul_eq_mul, hΩ_card]; ring
  have hsum_supp : (∑ h : Ω, ((matrixSupportFinset (M₃ h)).card : ℝ)) /
      ((q : ℝ) ^ (2 * r * (r - 1))) ≤ ∑ h : Ω, ((M₃ h).rank : ℝ) := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum fun h _ ↦ hM₃_row_col h
  have hR_real : (T₃.card : ℝ) / ((q : ℝ) ^ (r * t)) ≤ (R.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hT₃_le_R
  have hq1 : 0 ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Fintype.one_lt_card.le
    linarith
  rw [hexp_supp] at hsum_supp; rw [le_div_iff₀ hΩ_pos]
  calc (((q : ℝ) - 1) / ((q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)) * (q : ℝ) ^ (r * t))) *
          (T₃.card : ℝ) * (Fintype.card Ω : ℝ)
      = (((q : ℝ) - 1) / ((q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)))) *
          ((T₃.card : ℝ) / ((q : ℝ) ^ (r * t))) * (Fintype.card Ω : ℝ) := by field_simp
    _ ≤ (((q : ℝ) - 1) / ((q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)))) *
          (R.card : ℝ) * (Fintype.card Ω : ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR_real (div_nonneg hq1 (by positivity))) hΩ_pos.le
    _ = (((q : ℝ) - 1) / (q : ℝ)) * (R.card : ℝ) *
          (Fintype.card Ω : ℝ) / ((q : ℝ) ^ (2 * r * (r - 1))) := by field_simp
    _ ≤ ∑ h : Ω, ((M₃ h).rank : ℝ) := hsum_supp

private lemma rank_contractedMatrix_sdiff_le {F : Type*} [Field F] [Fintype F]
    {m r t k n : ℕ} [DecidableEq (Fin n → F)] (hr : 1 ≤ r) (hpart : r + r + t = k)
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F))
    (hmax : ∀ w : Fin k → S,
      IsSolution A (fun j ↦ (w j).1) → affineRankTuple (fun j ↦ (w j).1) ≤ r)
    (T T₃ : Finset (Fin k → S)) (hT_mem : ∀ w, w ∈ T ↔ IsSolution A (fun j ↦ (w j).1))
    (g : (Fin t → S) → F) :
    let T₂ := solutionsBlockMaxRankFinset hpart A S
    (contractedMatrix hpart (indOf (T₂ \ T₃)) g).rank ≤ (T₂ \ T₃).card ∧
    (contractedMatrix hpart (indOf (T \ T₂)) g).rank ≤
      2 * r * Fintype.card F ^ (r - 1) * Fintype.card F ^ ((r - 1) * n) := by
  classical
  intro T₂; refine ⟨?_, ?_⟩
  · let M₂₃ := contractedMatrix hpart (indOf (T₂ \ T₃)) g; let Supp := matrixSupportFinset M₂₃
    have hex_z : ∀ p : Supp, ∃ z : Fin t → S, joinThree hpart p.1.1 p.1.2 z ∈ T₂ \ T₃ := fun p ↦ by
      by_contra hno; push Not at hno
      exact (mem_matrixSupportFinset_iff.mp p.2)
        (Finset.sum_eq_zero fun z _ ↦ by simp [indOf, hno z])
    let f_wit : Supp → (T₂ \ T₃ : Finset (Fin k → S)) := fun p ↦
      ⟨joinThree hpart p.1.1 p.1.2 (hex_z p).choose, (hex_z p).choose_spec⟩
    have hf_inj : Injective f_wit := fun p₁ p₂ hp ↦ by
      have hs := congr_arg (splitThreeEquiv hpart) (congr_arg Subtype.val hp)
      simp only [f_wit, splitThreeEquiv_joinThree] at hs
      exact Subtype.ext (Prod.ext (Prod.mk.inj hs).1 (Prod.mk.inj (Prod.mk.inj hs).2).1)
    exact (matrix_rank_le_card_matrixSupportFinset M₂₃).trans ((Fintype.card_coe _).symm.le.trans
      ((Fintype.card_le_of_injective f_wit hf_inj).trans (Fintype.card_coe _).le))
  · let U_x := (T \ T₂).filter fun w ↦
      affineRankTuple (fun a : Fin r ↦ ((splitThreeEquiv hpart w).1 a).1) ≤ r - 1
    let U_y := (T \ T₂) \ U_x
    have hind_split : indOf (F := F) (T \ T₂) = indOf (F := F) U_x + indOf (F := F) U_y := by
      ext w; by_cases hw : w ∈ T \ T₂
      · by_cases hwx : w ∈ U_x <;> simp [indOf, U_y, hw, hwx]
      · simp [indOf, U_y, hw, show w ∉ U_x from fun hx ↦ hw (Finset.filter_subset _ _ hx)]
    rw [hind_split, contractedMatrix_add]
    let LowS := Finset.univ.filter fun x : Fin r → S ↦ affineRankTuple (fun a ↦ (x a).1) ≤ r - 1
    have hLowS_le := card_low_affineRank_tuples_le hr LowS fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hrank_Ux : (contractedMatrix hpart (indOf U_x) g).rank ≤ LowS.card := by
      refine matrix_rank_le_card_row_superset _ LowS fun x hx ↦ ?_
      ext y; simp only [contractedMatrix_apply, Pi.zero_apply, indOf]
      exact Finset.sum_eq_zero fun z _ ↦ by
        simp [show joinThree hpart x y z ∉ U_x from fun hmem ↦ hx (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
            by simpa [splitThreeEquiv_joinThree] using (Finset.mem_filter.mp hmem).2⟩)]
    have hrank_Uy : (contractedMatrix hpart (indOf U_y) g).rank ≤ LowS.card := by
      rw [← Matrix.rank_transpose]; refine matrix_rank_le_card_row_superset _ LowS fun y hy ↦ ?_
      ext x; simp only [Matrix.transpose_apply, contractedMatrix_apply, Pi.zero_apply, indOf]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hnot : joinThree hpart x y z ∉ U_y := fun hmem ↦ by
        obtain ⟨hw_diff, hnot_Ux⟩ := Finset.mem_sdiff.mp hmem
        obtain ⟨hw_T, hnot_T₂⟩ := Finset.mem_sdiff.mp hw_diff
        have hsol := (hT_mem _).mp hw_T; have hwr_le := hmax _ hsol
        have hx_gt : ¬ affineRankTuple (fun a ↦ (x a).1) ≤ r - 1 := fun hle ↦
          hnot_Ux (Finset.mem_filter.mpr ⟨hw_diff, by simp [hle]⟩)
        have hxr : affineRankTuple (fun a ↦ (x a).1) = r := by
          have := affineRankTuple_le_card (fun a ↦ (x a).1); omega
        have hwr_ge : r ≤ affineRankTuple (fun j ↦ (joinThree hpart x y z j).1) := by
          have hle : affineRankTuple (fun a ↦ (x a).1) ≤
              affineRankTuple (fun j ↦ (joinThree hpart x y z j).1) := by
            rw [← finrank_homSpan_eq_affineRankTuple, ← finrank_homSpan_eq_affineRankTuple]
            exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦
              h ▸ Submodule.subset_span
                ⟨Fin.cast hpart (Fin.castAdd t (Fin.castAdd r i)), by simp⟩)
          omega
        have hy_le : affineRankTuple (fun a ↦ (y a).1) ≤ r - 1 := by
          have := affineRankTuple_le_card (fun a ↦ (y a).1); by_contra hy_gt; apply hnot_T₂
          rw [mem_solutionsBlockMaxRankFinset_iff, splitThreeEquiv_joinThree]; dsimp only
          exact ⟨hsol, by omega, hxr, by omega⟩
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_le⟩)
      simp [hnot]
    exact ((matrix_rank_add_le_local _ _).trans (Nat.add_le_add hrank_Ux hrank_Uy)).trans
      ((Nat.add_le_add hLowS_le hLowS_le).trans_eq (by ring))

/-- **Section 5, Claim 2 (`main.tex`, lines 978–1007)**: quantitative lower bound on the uniform
expectation of `(contractedMatrix hpart (solutionsIndicator A S) (ext h)).rank`. -/
theorem expected_rank_contractedMatrix_solutionsIndicator_ge
    {F : Type*} [Field F] [Fintype F] {m r t n : ℕ} [DecidableEq (Fin n → F)]
    (hr : 1 ≤ r) (hpart : r + r + t = 2 * m + 1) (A : Matrix (Fin m) (Fin (2 * m + 1)) F)
    {S S' : Finset (Fin n → F)} (hS' : S' ⊆ S)
    (ext : ((Fin t → S') → F) → ((Fin t → S) → F))
    (hext : ∀ (h : (Fin t → S') → F) (w : Fin t → S'),
      ext h (fun i ↦ ⟨(w i).1, hS' (w i).2⟩) = h w)
    (hmax : ∀ w : Fin (2 * m + 1) → S,
      IsSolution A (fun j ↦ (w j).1) → affineRankTuple (fun j ↦ (w j).1) ≤ r) :
    let q := Fintype.card F
    (((q : ℝ) - 1) / ((q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)) * (q : ℝ) ^ (r * t))) *
        ((solutionsBlockMaxRankFinset hpart A S).card : ℝ) -
      ((t : ℝ) * ((S \ S').card : ℝ) * ((r : ℝ) * (q : ℝ) ^ (r - 1 + r * (r - 1) + r * t)) +
        2 * (r : ℝ) * (q : ℝ) ^ (r - 1)) * (q : ℝ) ^ ((r - 1) * n) ≤
      (∑ h : (Fin t → S') → F,
        ((contractedMatrix hpart (solutionsIndicator A S) (ext h)).rank : ℝ)) /
        (Fintype.card ((Fin t → S') → F) : ℝ) := by
  classical
  intro q; have ht1 : 1 ≤ t := by omega
  let Ω := (Fin t → S') → F
  let T := Finset.univ.filter fun w : Fin (2 * m + 1) → S ↦ IsSolution A (fun j ↦ (w j).1)
  let T₂ := solutionsBlockMaxRankFinset hpart A S
  let T₃ := T₂.filter fun w ↦ ∀ i : Fin t, ((splitThreeEquiv hpart w).2.2 i).1 ∈ S'
  have hT_mem : ∀ w, w ∈ T ↔ IsSolution A (fun j ↦ (w j).1) := fun _ ↦ by simp [T]
  have hT₃_mem : ∀ w, w ∈ T₃ ↔
      w ∈ T₂ ∧ ∀ i : Fin t, ((splitThreeEquiv hpart w).2.2 i).1 ∈ S' := fun _ ↦ Finset.mem_filter
  have hT₂_sub_T : T₂ ⊆ T := fun w hw ↦ (hT_mem w).mpr (mem_solutionsBlockMaxRankFinset_iff.mp hw).1
  have hT₃_sub_T₂ : T₃ ⊆ T₂ := Finset.filter_subset _ _
  have hind_T : solutionsIndicator A S = indOf T := by
    ext w; by_cases hsol : IsSolution A (fun j ↦ (w j).1)
    · rw [solutionsIndicator_apply_of_isSolution hsol]
      simp only [indOf, hT_mem w, hsol, ↓reduceIte]
    · rw [solutionsIndicator_apply_of_not_isSolution hsol]
      simp only [indOf, hT_mem w, hsol, ↓reduceIte]
  have hcard_sdiff := card_sdiff_solutionsBlockMaxRank_le hr ht1 hpart A S S' T₃ hT₃_mem
  have hExp_M₃ := expected_rank_contractedMatrix_T₃_ge hr hpart A hS' ext hext T₃ hT₃_mem
  dsimp only at hExp_M₃
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpointwise_T₃_le : ∀ h : Ω,
      (contractedMatrix hpart (indOf T₃) (ext h)).rank ≤
        (contractedMatrix hpart (solutionsIndicator A S) (ext h)).rank +
          (T₂ \ T₃).card + 2 * r * q ^ (r - 1) * q ^ ((r - 1) * n) := fun h ↦ by
    obtain ⟨hr23, hr12⟩ :=
      rank_contractedMatrix_sdiff_le (k := 2 * m + 1) hr hpart A S hmax T T₃ hT_mem (ext h)
    have hind_sum : indOf (F := F) T =
        indOf (F := F) T₃ + indOf (F := F) (T₂ \ T₃) + indOf (F := F) (T \ T₂) := by
      ext w; by_cases hwT : w ∈ T
      · by_cases hw₂ : w ∈ T₂
        · by_cases hw₃ : w ∈ T₃ <;> simp [indOf, hwT, hw₂, hw₃]
        · simp [indOf, hwT, hw₂, show w ∉ T₃ from fun hm ↦ hw₂ (hT₃_sub_T₂ hm)]
      · have hw₂ : w ∉ T₂ := fun hm ↦ hwT (hT₂_sub_T hm)
        simp [indOf, hwT, hw₂, show w ∉ T₃ from fun hm ↦ hw₂ (hT₃_sub_T₂ hm)]
    have hM_eq : contractedMatrix hpart (indOf T₃) (ext h) =
        (contractedMatrix hpart (solutionsIndicator A S) (ext h) +
          -contractedMatrix hpart (indOf (T₂ \ T₃)) (ext h)) +
          -contractedMatrix hpart (indOf (T \ T₂)) (ext h) := by
      rw [hind_T, hind_sum, contractedMatrix_add, contractedMatrix_add]; abel
    rw [hM_eq]
    refine ((matrix_rank_add_le_local _ _).trans
      (Nat.add_le_add_right (matrix_rank_add_le_local _ _) _)).trans ?_
    rw [Matrix.rank_neg, Matrix.rank_neg]
    exact Nat.add_le_add (Nat.add_le_add_left hr23 _) hr12
  let α_q : ℝ := ((q : ℝ) - 1) / ((q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)) * (q : ℝ) ^ (r * t))
  have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Fintype.one_lt_card.le
  have hα_le_one : α_q ≤ 1 := by
    dsimp [α_q]; rw [div_le_one (by positivity)]
    calc (q : ℝ) - 1 ≤ (q : ℝ) * 1 * 1 := by linarith
      _ ≤ (q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)) * (q : ℝ) ^ (r * t) := mul_le_mul
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hq_ge_one) (by positivity))
          (one_le_pow₀ hq_ge_one) zero_le_one (by positivity)
  have hExp_rel :
      (∑ h : Ω, ((contractedMatrix hpart (indOf T₃) (ext h)).rank : ℝ)) / (Fintype.card Ω : ℝ) ≤
        (∑ h : Ω, ((contractedMatrix hpart (solutionsIndicator A S) (ext h)).rank : ℝ)) /
          (Fintype.card Ω : ℝ) + ((T₂ \ T₃).card : ℝ) +
          (2 * (r : ℝ) * (q : ℝ) ^ (r - 1)) * (q : ℝ) ^ ((r - 1) * n) := by
    rw [div_le_iff₀ hΩ_pos]
    calc ∑ h : Ω, ((contractedMatrix hpart (indOf T₃) (ext h)).rank : ℝ)
        ≤ ∑ h : Ω, (((contractedMatrix hpart (solutionsIndicator A S) (ext h)).rank : ℝ) +
            ((T₂ \ T₃).card : ℝ) +
            (2 * (r : ℝ) * (q : ℝ) ^ (r - 1)) * (q : ℝ) ^ ((r - 1) * n)) :=
          Finset.sum_le_sum fun h _ ↦ by
            have hp := Nat.cast_le (α := ℝ).mpr (hpointwise_T₃_le h); push_cast at hp; linarith
      _ = ((∑ h : Ω, ((contractedMatrix hpart (solutionsIndicator A S) (ext h)).rank : ℝ)) /
            (Fintype.card Ω : ℝ) + ((T₂ \ T₃).card : ℝ) +
            (2 * (r : ℝ) * (q : ℝ) ^ (r - 1)) * (q : ℝ) ^ ((r - 1) * n)) *
            (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]; field_simp [hΩ_pos.ne']
  have hT₂_split_card : (T₂.card : ℝ) = (T₃.card : ℝ) + ((T₂ \ T₃).card : ℝ) := by
    have hcast := congr_arg (Nat.cast (R := ℝ)) (Finset.card_sdiff_add_card_eq_card hT₃_sub_T₂)
    push_cast at hcast; linarith
  have htwo_sdiff_real : 2 * ((T₂ \ T₃).card : ℝ) ≤ (t : ℝ) * ((S \ S').card : ℝ) *
      ((r : ℝ) * (q : ℝ) ^ (r - 1 + r * (r - 1) + r * t)) * (q : ℝ) ^ ((r - 1) * n) := by
    have hcast := Nat.cast_le (α := ℝ).mpr hcard_sdiff; push_cast at hcast; linarith
  have hloss_sdiff : (1 + α_q) * ((T₂ \ T₃).card : ℝ) ≤ 2 * ((T₂ \ T₃).card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  change α_q * (T₂.card : ℝ) - _ ≤ _
  have h1 : α_q * (T₂.card : ℝ) - α_q * ((T₂ \ T₃).card : ℝ) = α_q * (T₃.card : ℝ) := by
    rw [hT₂_split_card]; ring
  linarith

/-- Existential consequence of Claim 2: there exists `h : (Fin t → S') → F` achieving the lower
bound of `expected_rank_contractedMatrix_solutionsIndicator_ge`. -/
theorem exists_contractedMatrix_solutionsIndicator_rank_ge
    {F : Type*} [Field F] [Fintype F] {m r t n : ℕ} [DecidableEq (Fin n → F)]
    (hr : 1 ≤ r) (hpart : r + r + t = 2 * m + 1) (A : Matrix (Fin m) (Fin (2 * m + 1)) F)
    {S S' : Finset (Fin n → F)} (hS' : S' ⊆ S)
    (ext : ((Fin t → S') → F) → ((Fin t → S) → F))
    (hext : ∀ (h : (Fin t → S') → F) (w : Fin t → S'),
      ext h (fun i ↦ ⟨(w i).1, hS' (w i).2⟩) = h w)
    (hmax : ∀ w : Fin (2 * m + 1) → S,
      IsSolution A (fun j ↦ (w j).1) → affineRankTuple (fun j ↦ (w j).1) ≤ r) :
    let q := Fintype.card F
    ∃ h : (Fin t → S') → F,
      (((q : ℝ) - 1) / ((q : ℝ) * (q : ℝ) ^ (2 * r * (r - 1)) * (q : ℝ) ^ (r * t))) *
          ((solutionsBlockMaxRankFinset hpart A S).card : ℝ) -
        ((t : ℝ) * ((S \ S').card : ℝ) * ((r : ℝ) * (q : ℝ) ^ (r - 1 + r * (r - 1) + r * t)) +
          2 * (r : ℝ) * (q : ℝ) ^ (r - 1)) * (q : ℝ) ^ ((r - 1) * n) ≤
        ((contractedMatrix hpart (solutionsIndicator A S) (ext h)).rank : ℝ) := by
  classical
  intro q; have hexp := expected_rank_contractedMatrix_solutionsIndicator_ge
    hr hpart A hS' ext hext hmax; dsimp only at hexp
  by_contra hno; push Not at hno
  have hsum_lt := Finset.sum_lt_sum_of_nonempty
    ⟨(0 : (Fin t → S') → F), Finset.mem_univ _⟩ fun h _ ↦ hno h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hexp; linarith

end Papers.arxiv_2112_12620
