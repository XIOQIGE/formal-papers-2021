module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Jana, A. K. Das, "On Column
   Competent Matrices and Linear Complementarity Problem", arXiv:2108.06495v1,
   https://arxiv.org/abs/2108.06495. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BrouwerDegree.Basic
public import PaperLib.Optimization.Complementarity.Copositive
public import PaperLib.Optimization.Complementarity.MonotoneLCP
public import Papers.arxiv_2108_06495.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Regular Matrices and Degree Theory for LCP (`arXiv:2108.06495v1`, Section 2 & 2.1)

This module formalizes the remaining Section 2 and Section 2.1 results of A. Dutta, R. Jana, and
A. K. Das, *"On Column Competent Matrices and Linear Complementarity Problem"*
(`arXiv:2108.06495v1`):

- `IsRMatrix`: Karamardian's class `R` of regular matrices (`d`-regular for some `d > 0`).
- **Theorem 2.3** (``, `IsE0Matrix.isR0Matrix_iff_isRMatrix`): An `E₀`-matrix is an
  `R₀`-matrix if and only if it is an `R`-matrix.
- Section 2.1 piecewise-linear LCP map `f_A(z) = z⁺ - A z⁻` (`lcpPiecewiseMap`), the union `K(A)`
  of facets of complementary cones (`complementaryFacetUnion`), local index `ind f_A(q, z)`
  (`lcpLocalIndex`), and local degree `deg_A(q)` (`lcpDegree`) via `TauCeti.brouwerDegree`.
- **Theorem 2.4** (``, `lcpDegree_principalPivotTransform`): Invariance of local LCP
  degree up to `sgn(det A_{β, β})` under principal pivot transformation `A' = 𝒫_β(A)`.

## Main declarations

- `Papers.arxiv_2108_06495.IsRMatrix`
- `Papers.arxiv_2108_06495.IsE0Matrix.isR0Matrix_iff_isRMatrix`
- `Papers.arxiv_2108_06495.lcpPiecewiseMap`
- `Papers.arxiv_2108_06495.complementaryFacetUnion`
- `Papers.arxiv_2108_06495.IsNondegenerateLCPPoint`
- `Papers.arxiv_2108_06495.lcpLocalIndex`
- `Papers.arxiv_2108_06495.lcpDegree`
- `Papers.arxiv_2108_06495.lcpDegree_eq_sum_lcpLocalIndex`
- `Papers.arxiv_2108_06495.lcpDegree_principalPivotTransform`

## Source correspondence

- `samplepaper.tex` (`arXiv:2108.06495v1`, Section 2 & Section 2.1):
  - Theorem 2.3 (``, `samplepaper.tex:L226–232`):
    `IsE0Matrix.isR0Matrix_iff_isRMatrix`.
  - Section 2.1 piecewise-linear map `f_A(z) = z⁺ - A z⁻`: `lcpPiecewiseMap`,
    `lcpPiecewiseMap_single`, `lcpPiecewiseMap_neg_single`,
    `isLCPSolution_negPartVec_of_lcpPiecewiseMap_eq`,
    `exists_lcpPiecewiseMap_eq_iff_exists_isLCPSolution`.
  - Section 2.1 local index and degree `deg_A(q)`: `complementaryFacetUnion`,
    `IsNondegenerateLCPPoint`, `lcpLocalIndex`, `lcpDegree`, `lcpDegree_eq_sum_lcpLocalIndex`.
  - Theorem 2.4 (``, `samplepaper.tex:L274–278`): `pptRHS`,
    `lcpDegree_principalPivotTransform`.

## Formalization notes

None in this module. See `Papers/arxiv_2108_06495/README.md` (`## Formalization Notes`) for
Section 3 statement notes.
-/

public section

namespace Papers.arxiv_2108_06495

open scoped Matrix

section RMatrixSection

variable {ι : Type*} [Fintype ι]

/-- A square real matrix `A : Matrix ι ι ℝ` is an **`R`-matrix** (regular matrix in the sense of
Karamardian 1972 / Cottle–Pang–Stone §3.9) if there exists a strictly positive vector
`d ∈ Complementarity.posOrthant ι` such that `x ↦ A *ᵥ x` is `d`-regular. -/
def IsRMatrix (A : Matrix ι ι ℝ) : Prop :=
  ∃ d ∈ Complementarity.posOrthant ι, Complementarity.IsDRegular (A *ᵥ ·) d

theorem isRMatrix_def (A : Matrix ι ι ℝ) :
    IsRMatrix A ↔ ∃ d ∈ Complementarity.posOrthant ι, Complementarity.IsDRegular (A *ᵥ ·) d :=
  Iff.rfl

/-- Every `R`-matrix is an `R₀`-matrix (setting `t = 0` in the `d`-regularity condition). -/
theorem IsRMatrix.isR0Matrix {A : Matrix ι ι ℝ} (hR : IsRMatrix A) : A.IsR0Matrix := by
  obtain ⟨d, _, hreg⟩ := hR
  rw [Matrix.isR0Matrix_iff]
  intro z hz
  by_contra hzne
  apply (Complementarity.isDRegular_iff_not_exists_isNCPSolution.mp hreg)
  refine ⟨z, 0, hzne, le_rfl, ?_⟩
  rw [Complementarity.isLCPSolution_iff] at hz
  rw [Complementarity.isNCPSolution_iff]
  simpa using hz

/-- For an `E₀`-matrix that is also an `R₀`-matrix, `x ↦ A *ᵥ x` is `1`-regular. -/
theorem IsE0Matrix.isDRegular_one_of_isR0Matrix {A : Matrix ι ι ℝ}
    (hE0 : IsE0Matrix A) (hR0 : A.IsR0Matrix) :
    Complementarity.IsDRegular (A *ᵥ ·) (fun _ ↦ 1) := by
  rw [Complementarity.isDRegular_iff_not_exists_isNCPSolution]
  rintro ⟨z, t, hzne, ht, hsol⟩
  rcases lt_or_eq_of_le ht with ht_pos | rfl
  · obtain ⟨i, hzi_pos, hAzi_nonneg⟩ := hE0 z hsol.nonneg hzne
    have hcomp := hsol.mul_eq_zero i
    have hpos : 0 < (A *ᵥ z) i + t * 1 := by linarith
    exact (mul_pos hzi_pos hpos).ne' hcomp
  · have hzLCP : Complementarity.IsLCPSolution A 0 z := by
      rw [Complementarity.isLCPSolution_iff]
      rw [Complementarity.isNCPSolution_iff] at hsol
      simpa using hsol
    exact hzne (Matrix.isR0Matrix_iff.mp hR0 z hzLCP)

/-- **Theorem 2.3** (``, `samplepaper.tex:L226–232`, Cottle–Pang–Stone):
An `E₀`-matrix `A` is an `R₀`-matrix if and only if `A` is an `R`-matrix. -/
theorem IsE0Matrix.isR0Matrix_iff_isRMatrix {A : Matrix ι ι ℝ} (hE0 : IsE0Matrix A) :
    A.IsR0Matrix ↔ IsRMatrix A :=
  ⟨fun hR0 ↦ ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, hE0.isDRegular_one_of_isR0Matrix hR0⟩,
    IsRMatrix.isR0Matrix⟩

end RMatrixSection

section DegreeTheorySection

variable {ι : Type*} [Fintype ι]

/-- The piecewise-linear LCP mapping `f_A : (ι → ℝ) → (ι → ℝ)` defined by
`f_A(z) = z⁺ - A z⁻` (`samplepaper.tex`, Section 2.1). -/
def lcpPiecewiseMap (A : Matrix ι ι ℝ) (z : ι → ℝ) : ι → ℝ :=
  posPartVec z - A *ᵥ negPartVec z

theorem lcpPiecewiseMap_def (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    lcpPiecewiseMap A z = posPartVec z - A *ᵥ negPartVec z := by
  unfold lcpPiecewiseMap
  rfl

@[simp, grind =]
theorem lcpPiecewiseMap_apply (A : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) :
    lcpPiecewiseMap A z i = posPartVec z i - (A *ᵥ negPartVec z) i := by
  unfold lcpPiecewiseMap
  rfl

/-- `lcpPiecewiseMap A` is continuous on `ι → ℝ`. -/
theorem continuous_lcpPiecewiseMap (A : Matrix ι ι ℝ) : Continuous (lcpPiecewiseMap A) := by
  have hpos : Continuous (posPartVec : (ι → ℝ) → (ι → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    exact continuous_const.max (continuous_apply i)
  have hneg : Continuous (negPartVec : (ι → ℝ) → (ι → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    exact continuous_const.max (continuous_apply i).neg
  have hlin : Continuous (fun v : ι → ℝ ↦ A *ᵥ v) :=
    A.mulVecLin.toContinuousLinearMap.continuous
  exact hpos.sub (hlin.comp hneg)

/-- On standard basis vectors, `f_A(e_i) = e_i` (`samplepaper.tex`, Section 2.1). -/
theorem lcpPiecewiseMap_single [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    lcpPiecewiseMap A (Pi.single i 1) = Pi.single i 1 := by
  have hpos : posPartVec (Pi.single i (1 : ℝ)) = Pi.single i 1 := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  have hneg : negPartVec (Pi.single i (1 : ℝ)) = 0 := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  simp [lcpPiecewiseMap_def, hpos, hneg, Matrix.mulVec_zero]

/-- On negated basis vectors, `f_A(-e_i) = -A e_i` (`samplepaper.tex`, Section 2.1). -/
theorem lcpPiecewiseMap_neg_single [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    lcpPiecewiseMap A (-Pi.single i 1) = -(A *ᵥ Pi.single i 1) := by
  have hpos : posPartVec (-Pi.single i (1 : ℝ)) = 0 := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  have hneg : negPartVec (-Pi.single i (1 : ℝ)) = Pi.single i 1 := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  simp [lcpPiecewiseMap_def, hpos, hneg]

/-- Any preimage `z` with `f_A(z) = q` yields an LCP solution `x = z⁻` with `w = z⁺ = A z⁻ + q`. -/
theorem isLCPSolution_negPartVec_of_lcpPiecewiseMap_eq {A : Matrix ι ι ℝ} {q z : ι → ℝ}
    (hz : lcpPiecewiseMap A z = q) :
    Complementarity.IsLCPSolution A q (negPartVec z) := by
  rw [Complementarity.isLCPSolution_iff]
  have hw : A *ᵥ negPartVec z + q = posPartVec z := by
    ext i
    have hi := congrFun hz i
    simp only [lcpPiecewiseMap_apply] at hi
    simp only [Pi.add_apply]
    linarith
  rw [hw]
  refine ⟨negPartVec_nonneg z, posPartVec_nonneg z, fun i ↦ ?_⟩
  rw [mul_comm]
  exact posPartVec_mul_negPartVec z i

/-- `LCP(q, A)` has a solution if and only if `q` lies in the range of `f_A`. -/
theorem exists_lcpPiecewiseMap_eq_iff_exists_isLCPSolution (A : Matrix ι ι ℝ) (q : ι → ℝ) :
    (∃ z : ι → ℝ, lcpPiecewiseMap A z = q) ↔
      ∃ x : ι → ℝ, Complementarity.IsLCPSolution A q x := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨negPartVec z, isLCPSolution_negPartVec_of_lcpPiecewiseMap_eq hz⟩, ?_⟩
  rintro ⟨x, hx⟩
  rw [Complementarity.isLCPSolution_iff] at hx
  refine ⟨(A *ᵥ x + q) - x, ?_⟩
  have hpos : posPartVec ((A *ᵥ x + q) - x) = A *ᵥ x + q := by
    ext i
    rw [posPartVec_apply, Pi.sub_apply]
    rcases mul_eq_zero.mp (hx.2.2 i) with hxi | hwi
    · rw [hxi, sub_zero, max_eq_right (hx.2.1 i)]
    · rw [hwi, zero_sub, max_eq_left (neg_nonpos.mpr (hx.1 i))]
  have hneg : negPartVec ((A *ᵥ x + q) - x) = x := by
    ext i
    rw [negPartVec_apply, Pi.sub_apply, neg_sub]
    rcases mul_eq_zero.mp (hx.2.2 i) with hxi | hwi
    · rw [hxi, zero_sub, max_eq_left (neg_nonpos.mpr (hx.2.1 i))]
    · rw [hwi, sub_zero, max_eq_right (hx.1 i)]
  simp [lcpPiecewiseMap_def, hpos, hneg]

/-- The union `K(A)` of all facets of the complementary cones of `(I, -A)` consists of all `q`
represented by some `z` on the boundary of the coordinate orthants (`∃ i, z_i = 0`). -/
def complementaryFacetUnion (A : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {q : ι → ℝ | ∃ z : ι → ℝ, lcpPiecewiseMap A z = q ∧ ∃ i : ι, z i = 0}

/-- A vector `q` is nondegenerate with respect to `A` if `q ∉ K(A)` and at every `z ∈ f_A⁻¹(q)`
the principal submatrix `A_{α, α}` for `α = {i : z_i < 0}` is nonsingular. -/
def IsNondegenerateLCPPoint [DecidableEq ι] (A : Matrix ι ι ℝ) (q : ι → ℝ) : Prop :=
  q ∉ complementaryFacetUnion A ∧
    ∀ z : ι → ℝ, lcpPiecewiseMap A z = q →
      IsUnit (A.submatrix (Subtype.val : {i // z i < 0} → ι) Subtype.val).det

/-- The local index `ind f_A(q, z) = sgn(det A_{α, α})` where `α = {i : z_i < 0}`
(`samplepaper.tex`, Section 2.1). -/
noncomputable def lcpLocalIndex [DecidableEq ι] (A : Matrix ι ι ℝ) (z : ι → ℝ) : ℤ :=
  (SignType.sign (A.submatrix (Subtype.val : {i // z i < 0} → ι) Subtype.val).det : ℤ)

/-- The local degree `deg_A(q)` of `A` at `q`, defined as the eventual Brouwer degree of
`f_A(z) = z⁺ - A z⁻` on balls `Metric.ball 0 r` as `r → ∞` (`samplepaper.tex`, Section 2.1). -/
noncomputable def lcpDegree (A : Matrix ι ι ℝ) (q : ι → ℝ) : ℤ :=
  Filter.limUnder Filter.atTop
    (fun r : ℝ ↦ TauCeti.brouwerDegree (lcpPiecewiseMap A) (Metric.ball 0 r) q)

private lemma eq_of_lcpPiecewiseMap_eq_of_negSet_eq [DecidableEq ι] {A : Matrix ι ι ℝ}
    {z₁ z₂ : ι → ℝ} (hf : lcpPiecewiseMap A z₁ = lcpPiecewiseMap A z₂)
    (hneg_eq : (Finset.univ.filter fun i ↦ z₁ i < 0) = Finset.univ.filter fun i ↦ z₂ i < 0)
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // z₁ i < 0} → ι) Subtype.val).det) :
    z₁ = z₂ := by
  have hsign_iff : ∀ i, z₁ i < 0 ↔ z₂ i < 0 := by
    intro i
    simpa [Finset.mem_filter] using Finset.ext_iff.mp hneg_eq i
  have hpos_eq : posPartVec z₁ - posPartVec z₂ =
      fun i ↦ if z₁ i < 0 then 0 else z₁ i - z₂ i := by
    ext i
    simp only [Pi.sub_apply, posPartVec_apply]
    by_cases hi : z₁ i < 0
    · have hi2 : z₂ i < 0 := (hsign_iff i).mp hi
      simp [hi, max_eq_left hi.le, max_eq_left hi2.le]
    · have hi2 : ¬ z₂ i < 0 := fun h ↦ hi ((hsign_iff i).mpr h)
      have hge1 : 0 ≤ z₁ i := not_lt.mp hi
      have hge2 : 0 ≤ z₂ i := not_lt.mp hi2
      simp [hi, max_eq_right hge1, max_eq_right hge2]
  have hneg_diff : negPartVec z₁ - negPartVec z₂ =
      fun i ↦ if z₁ i < 0 then -(z₁ i - z₂ i) else 0 := by
    ext i
    simp only [Pi.sub_apply, negPartVec_apply]
    by_cases hi : z₁ i < 0
    · have hi2 : z₂ i < 0 := (hsign_iff i).mp hi
      simp [hi, max_eq_right (neg_nonneg.mpr hi.le), max_eq_right (neg_nonneg.mpr hi2.le)]
      ring
    · have hi2 : ¬ z₂ i < 0 := fun h ↦ hi ((hsign_iff i).mpr h)
      have hge1 : 0 ≤ z₁ i := not_lt.mp hi
      have hge2 : 0 ≤ z₂ i := not_lt.mp hi2
      simp [hi, max_eq_left (neg_nonpos.mpr hge1), max_eq_left (neg_nonpos.mpr hge2)]
  have hlin : (posPartVec z₁ - posPartVec z₂) - A *ᵥ (negPartVec z₁ - negPartVec z₂) = 0 := by
    rw [Matrix.mulVec_sub]
    ext i
    have hi := congrFun hf i
    simp only [lcpPiecewiseMap_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hsub_neg : ∀ i : {i // z₁ i < 0}, (z₁ - z₂) i.1 = 0 := by
    have hmul : A.submatrix (Subtype.val : {i // z₁ i < 0} → ι) Subtype.val *ᵥ
        (fun i : {i // z₁ i < 0} ↦ z₁ i.1 - z₂ i.1) = 0 := by
      ext ⟨i, hi⟩
      have hi0 := congrFun hlin i
      rw [hpos_eq, hneg_diff] at hi0
      simp only [Pi.sub_apply, hi, ↓reduceIte, zero_sub, neg_eq_zero, Pi.zero_apply] at hi0
      have hsum : (A *ᵥ fun j ↦ if z₁ j < 0 then -(z₁ j - z₂ j) else 0) i =
          -(A.submatrix (Subtype.val : {i // z₁ i < 0} → ι) Subtype.val *ᵥ
            fun j : {i // z₁ i < 0} ↦ z₁ j.1 - z₂ j.1) ⟨i, hi⟩ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_ite, mul_zero]
        rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
        have heq :
            (∑ x : {j // j ∈ Finset.univ.filter fun j ↦ z₁ j < 0},
              A i x.1 * -(z₁ x.1 - z₂ x.1)) =
            ∑ x : {j // z₁ j < 0}, A i x.1 * -(z₁ x.1 - z₂ x.1) :=
          Finset.sum_nbij (s := Finset.univ) (t := Finset.univ)
            (fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦
              Subtype.ext (congrArg (Subtype.val : {j // z₁ j < 0} → ι) h))
            (fun y _ ↦
              ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [heq]
        simp only [mul_neg, Finset.sum_neg_distrib]
      rw [hsum, neg_eq_zero] at hi0
      exact hi0
    have hinv := congrArg ((A.submatrix (Subtype.val : {i // z₁ i < 0} → ι) Subtype.val)⁻¹ *ᵥ ·)
      hmul
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec] at hinv
    intro i
    exact congrFun hinv i
  ext i
  by_cases hi : z₁ i < 0
  · exact sub_eq_zero.mp (hsub_neg ⟨i, hi⟩)
  · have hi0 := congrFun hlin i
    rw [hpos_eq, hneg_diff] at hi0
    simp only [Pi.sub_apply, hi, ↓reduceIte, Pi.zero_apply] at hi0
    have hneg0 : (fun j ↦ if z₁ j < 0 then -(z₁ j - z₂ j) else 0) = 0 := by
      ext j
      by_cases hj : z₁ j < 0
      · simp [sub_eq_zero.mp (hsub_neg ⟨j, hj⟩)]
      · simp [hj]
    rw [hneg0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at hi0
    exact sub_eq_zero.mp hi0

/-- For a nondegenerate point `q`, the fiber `f_A⁻¹(q)` is finite (at most `2^|ι|` points,
at most one in each coordinate orthant). -/
theorem finite_lcpPiecewiseMap_preimage [DecidableEq ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    (hq : IsNondegenerateLCPPoint A q) :
    {z : ι → ℝ | lcpPiecewiseMap A z = q}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun z : ι → ℝ ↦ Finset.univ.filter fun i ↦ z i < 0) ?_ ?_
  · exact (Set.toFinite _).subset (Set.subset_univ _)
  · intro z₁ hz₁ z₂ hz₂ hneg_eq
    exact eq_of_lcpPiecewiseMap_eq_of_negSet_eq (hz₁.trans hz₂.symm) hneg_eq (hq.2 z₁ hz₁)

/-- The linear branch map of `f_A` on the orthant containing `z`. -/
noncomputable def lcpBranchLinearMap (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun y := (fun i ↦ if z i < 0 then 0 else y i) - A *ᵥ (fun j ↦ if z j < 0 then -y j else 0)
  map_add' y₁ y₂ := by
    have h1 : (fun i ↦ if z i < 0 then (0 : ℝ) else (y₁ + y₂) i) =
        (fun i ↦ if z i < 0 then 0 else y₁ i) + (fun i ↦ if z i < 0 then 0 else y₂ i) := by
      ext i
      by_cases hi : z i < 0
      · simp [hi]
      · simp [hi]
    have h2 : (fun j ↦ if z j < 0 then -(y₁ + y₂) j else (0 : ℝ)) =
        (fun j ↦ if z j < 0 then -y₁ j else 0) + (fun j ↦ if z j < 0 then -y₂ j else 0) := by
      ext j
      by_cases hj : z j < 0
      · simp only [Pi.add_apply, hj, ↓reduceIte]
        ring
      · simp [hj]
    rw [h1, h2, Matrix.mulVec_add]
    abel
  map_smul' c y := by
    have h1 : (fun i ↦ if z i < 0 then (0 : ℝ) else (c • y) i) =
        c • (fun i ↦ if z i < 0 then 0 else y i) := by
      ext i
      by_cases hi : z i < 0
      · simp [hi]
      · simp [hi]
    have h2 : (fun j ↦ if z j < 0 then -(c • y) j else (0 : ℝ)) =
        c • (fun j ↦ if z j < 0 then -y j else 0) := by
      ext j
      by_cases hj : z j < 0
      · simp [hj]
      · simp [hj]
    rw [h1, h2, Matrix.mulVec_smul, RingHom.id_apply, smul_sub]

/-- At any interior orthant point `z` (`∀ i, z_i ≠ 0`), `f_A` agrees locally with
`lcpBranchLinearMap A z` and has Fréchet derivative
`(lcpBranchLinearMap A z).toContinuousLinearMap`. -/
theorem hasFDerivAt_lcpPiecewiseMap (A : Matrix ι ι ℝ) {z : ι → ℝ}
    (hz : ∀ i, z i ≠ 0) :
    HasFDerivAt (lcpPiecewiseMap A) (lcpBranchLinearMap A z).toContinuousLinearMap z := by
  let L := (lcpBranchLinearMap A z).toContinuousLinearMap
  have hL : HasFDerivAt (fun y : ι → ℝ ↦ L y) L z := L.hasFDerivAt
  refine hL.congr_of_eventuallyEq ?_
  let U : Set (ι → ℝ) :=
    {y : ι → ℝ | ∀ i : ι, (z i < 0 → y i < 0) ∧ (0 < z i → 0 < y i)}
  have hU_open : IsOpen U := by
    have heq : U = (⋂ i : ι, {y : ι → ℝ | z i < 0 → y i < 0}) ∩
        (⋂ i : ι, {y : ι → ℝ | 0 < z i → 0 < y i}) := by
      ext y
      simp [U, forall_and]
    rw [heq]
    refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_) (isOpen_iInter_of_finite fun i ↦ ?_)
    · by_cases hi : z i < 0
      · simp [hi, isOpen_lt (continuous_apply i) continuous_const]
      · simp [hi]
    · by_cases hi : 0 < z i
      · simp [hi, isOpen_lt continuous_const (continuous_apply i)]
      · simp [hi]
  have hzU : z ∈ U := fun _ ↦ ⟨id, id⟩
  filter_upwards [hU_open.mem_nhds hzU] with y hy
  have hpos : posPartVec y = fun i ↦ if z i < 0 then 0 else y i := by
    ext i
    simp only [posPartVec_apply]
    by_cases hi : z i < 0
    · simp [hi, max_eq_left ((hy i).1 hi).le]
    · have hpos_zi : 0 < z i := lt_of_le_of_ne (not_lt.mp hi) (hz i).symm
      simp [hi, max_eq_right ((hy i).2 hpos_zi).le]
  have hneg : negPartVec y = fun j ↦ if z j < 0 then -y j else 0 := by
    ext j
    simp only [negPartVec_apply]
    by_cases hj : z j < 0
    · simp [hj, max_eq_right (neg_nonneg.mpr ((hy j).1 hj).le)]
    · have hpos_zj : 0 < z j := lt_of_le_of_ne (not_lt.mp hj) (hz j).symm
      simp [hj, max_eq_left (neg_nonpos.mpr ((hy j).2 hpos_zj).le)]
  change lcpPiecewiseMap A y = lcpBranchLinearMap A z y
  rw [lcpPiecewiseMap_def, hpos, hneg]
  rfl

/-- The Jacobian determinant of `f_A` at an interior orthant point `z` equals `det A_{α, α}`
where `α = {i : z_i < 0}` (`samplepaper.tex`, Section 2.1). -/
theorem det_lcpBranchLinearMap [DecidableEq ι] (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    (lcpBranchLinearMap A z).toContinuousLinearMap.det =
      (A.submatrix (Subtype.val : {i // z i < 0} → ι) Subtype.val).det := by
  let p : ι → Prop := fun i ↦ z i < 0
  let e : {i // p i} ⊕ {i // ¬ p i} ≃ ι := Equiv.sumCompl p
  let Φ : (ι → ℝ) ≃ₗ[ℝ] ({i // p i} ⊕ {i // ¬ p i} → ℝ) :=
    { toFun := fun w k ↦ w (e k)
      invFun := fun v j ↦ v (e.symm j)
      left_inv := fun w ↦ by
        ext j
        simp
      right_inv := fun v ↦ by
        ext k
        simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change (lcpBranchLinearMap A z).det = _
  rw [← LinearMap.det_conj (lcpBranchLinearMap A z) Φ]
  let A_aa : Matrix {i // p i} {i // p i} ℝ :=
    A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val
  let A_ba : Matrix {i // ¬ p i} {i // p i} ℝ :=
    A.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // p i} → ι)
  let B : Matrix ({i // p i} ⊕ {i // ¬ p i}) ({i // p i} ⊕ {i // ¬ p i}) ℝ :=
    Matrix.fromBlocks A_aa 0 A_ba 1
  have hmat : Φ.conj (lcpBranchLinearMap A z) = Matrix.mulVecLin B := by
    refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
    simp only [Φ, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_symm_mk, lcpBranchLinearMap, Matrix.mulVecLin_apply, Pi.sub_apply]
    have hsum : (A *ᵥ fun j ↦ if p j then -(v (e.symm j)) else 0) (e k) =
        ∑ x : {i // p i}, A (e k) x.1 * (-v (Sum.inl x)) := by
      have h1 : (A *ᵥ fun j ↦ if p j then -(v (e.symm j)) else 0) (e k) =
          ∑ s : {i // p i} ⊕ {i // ¬ p i},
            A (e k) (e s) * (if p (e s) then -(v (e.symm (e s))) else 0) :=
        (Equiv.sum_comp e _).symm
      rw [h1, Fintype.sum_sum_type]
      have hl : (∑ x : {i // p i},
          A (e k) (e (Sum.inl x)) *
            (if p (e (Sum.inl x)) then -(v (e.symm (e (Sum.inl x)))) else 0)) =
          ∑ x : {i // p i}, A (e k) x.1 * (-v (Sum.inl x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [e, x.2]
      have hr : (∑ x : {i // ¬ p i},
          A (e k) (e (Sum.inr x)) *
            (if p (e (Sum.inr x)) then -(v (e.symm (e (Sum.inr x)))) else 0)) =
          0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [e, x.2]
      rw [hl, hr, add_zero]
    dsimp only [p] at hsum
    rw [hsum]
    cases k with
    | inl i =>
      have hi : z i.1 < 0 := i.2
      simp only [B, e, Equiv.sumCompl_apply_inl, hi, ↓reduceIte, zero_sub, neg_neg, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, A_aa,
        Matrix.submatrix_apply, mul_neg, Finset.sum_neg_distrib]
      rfl
    | inr i =>
      have hi : ¬ z i.1 < 0 := i.2
      have hsymm : (Equiv.sumCompl p).symm i.1 = Sum.inr i :=
        (Equiv.sumCompl p).symm_apply_eq.mpr (Equiv.sumCompl_apply_inr i).symm
      simp only [B, e, Equiv.sumCompl_apply_inr, hi, ↓reduceIte, hsymm, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        A_ba, Matrix.submatrix_apply, mul_neg, Finset.sum_neg_distrib]
      ring
  change (Φ.conj (lcpBranchLinearMap A z)).det = _
  rw [hmat]
  change (Matrix.toLin' B).det = _
  rw [LinearMap.det_toLin', Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- **Section 2.1, Local Degree Formula** (`samplepaper.tex`, lines 271–272):
For a nondegenerate point `q`, `deg_A(q)` equals the sum of local indices
`ind f_A(q, z) = sgn(det A_{α, α})` over all `z ∈ f_A⁻¹(q)`. -/
theorem lcpDegree_eq_sum_lcpLocalIndex [DecidableEq ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    (hq : IsNondegenerateLCPPoint A q) :
    lcpDegree A q =
      ∑ z ∈ (finite_lcpPiecewiseMap_preimage hq).toFinset, lcpLocalIndex A z := by
  have hfin := finite_lcpPiecewiseMap_preimage hq
  obtain ⟨K, hK⟩ := hfin.isBounded.exists_norm_le
  let R : ℝ := max K 0 + 1
  have hKR : K < R := by
    have : K ≤ max K 0 := le_max_left K 0
    linarith
  have hR_pos : 0 < R := by
    have : 0 ≤ max K 0 := le_max_right K 0
    linarith
  rw [lcpDegree,
    TauCeti.limUnder_brouwerDegree_ball_eq (continuous_lcpPiecewiseMap A)
      (fun x hx ↦ hK x hx) hKR]
  have hp_frontier : q ∉ lcpPiecewiseMap A '' frontier (Metric.ball (0 : ι → ℝ) R) := by
    rintro ⟨z, hz_fr, hfz⟩
    rw [frontier_ball (0 : ι → ℝ) hR_pos.ne', Metric.mem_sphere, dist_zero_right] at hz_fr
    linarith [hK z hfz]
  rw [TauCeti.brouwerDegree_eq_sum_sign_det Metric.isOpen_ball Metric.isBounded_ball
    (continuous_lcpPiecewiseMap A).continuousOn hp_frontier
    (fun z _ hfz ↦ hasFDerivAt_lcpPiecewiseMap A fun i hi ↦ hq.1 ⟨z, hfz, i, hi⟩)
    (fun z _ hfz ↦ by
      rw [det_lcpBranchLinearMap]
      exact (hq.2 z hfz).ne_zero)]
  refine Finset.sum_bij (fun z _ ↦ z) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Set.Finite.mem_toFinset] at hz ⊢
    exact hz.2
  · intro _ _ _ _ h
    exact h
  · intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    refine ⟨z, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, hz⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hK z hz) hKR
  · intro z _
    rw [det_lcpBranchLinearMap]
    rfl

/-- Sign-flip involution `R_β` negating coordinates in `β` and fixing `βᶜ`. -/
def pptFlipVec (β : Set ι) [DecidablePred (· ∈ β)] (u : ι → ℝ) : ι → ℝ :=
  fun i ↦ if i ∈ β then -u i else u i

omit [Fintype ι] in
@[simp, grind =]
theorem pptFlipVec_apply (β : Set ι) [DecidablePred (· ∈ β)] (u : ι → ℝ) (i : ι) :
    pptFlipVec β u i = if i ∈ β then -u i else u i := by
  unfold pptFlipVec
  rfl

omit [Fintype ι] in
theorem pptFlipVec_involutive (β : Set ι) [DecidablePred (· ∈ β)] :
    Function.Involutive (pptFlipVec β) := by
  intro u
  ext i
  by_cases hi : i ∈ β
  · simp [hi]
  · simp [hi]

omit [Fintype ι] in
theorem posPartVec_pptFlipVec (β : Set ι) [DecidablePred (· ∈ β)] (u : ι → ℝ) (i : ι) :
    posPartVec (pptFlipVec β u) i = if i ∈ β then negPartVec u i else posPartVec u i := by
  by_cases hi : i ∈ β
  · simp [hi, posPartVec_apply, negPartVec_apply]
  · simp [hi, posPartVec_apply]

omit [Fintype ι] in
theorem negPartVec_pptFlipVec (β : Set ι) [DecidablePred (· ∈ β)] (u : ι → ℝ) (i : ι) :
    negPartVec (pptFlipVec β u) i = if i ∈ β then posPartVec u i else negPartVec u i := by
  by_cases hi : i ∈ β
  · simp [hi, posPartVec_apply, negPartVec_apply]
  · simp [hi, negPartVec_apply]

/-- Block lower-triangular scaling matrix `M_β` with `M_{β, β} = -A_{β, β}`,
`M_{βᶜ, β} = -A_{βᶜ, β}`, and `M_{βᶜ, βᶜ} = I`. -/
def pptScaleMatrix [DecidableEq ι] (A : Matrix ι ι ℝ) (β : Set ι) [DecidablePred (· ∈ β)] :
    Matrix ι ι ℝ :=
  fun i j ↦ if i ∈ β then (if j ∈ β then -A i j else 0)
    else (if j ∈ β then -A i j else if i = j then 1 else 0)

/-- Inverse scaling matrix `M_β⁻¹` mapping `q` to the PPT right-hand side `q'`. -/
noncomputable def pptScaleInvMatrix [DecidableEq ι] (A : Matrix ι ι ℝ) (β : Set ι)
    [DecidablePred (· ∈ β)] : Matrix ι ι ℝ :=
  fun i j ↦
    if hi : i ∈ β then
      if hj : j ∈ β then
        -((A.submatrix (Subtype.val : {k // k ∈ β} → ι) Subtype.val)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩)
      else 0
    else
      if hj : j ∈ β then
        -((A.submatrix (Subtype.val : {k // k ∉ β} → ι) (Subtype.val : {k // k ∈ β} → ι) *
          (A.submatrix (Subtype.val : {k // k ∈ β} → ι) Subtype.val)⁻¹) ⟨i, hi⟩ ⟨j, hj⟩)
      else if i = j then 1 else 0

/-- The transformed right-hand side `q'` under principal pivot transformation with respect to `β`,
given by `q'_β = -A_{β, β}⁻¹ q_β` and `q'_{βᶜ} = q_{βᶜ} - A_{βᶜ, β} A_{β, β}⁻¹ q_β`. -/
noncomputable def pptRHS [DecidableEq ι] (A : Matrix ι ι ℝ) (β : Set ι) [DecidablePred (· ∈ β)]
    (q : ι → ℝ) : ι → ℝ :=
  pptScaleInvMatrix A β *ᵥ q

theorem pptScaleMatrix_mul_pptScaleInvMatrix [DecidableEq ι] {A : Matrix ι ι ℝ} {β : Set ι}
    [DecidablePred (· ∈ β)]
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det) :
    pptScaleMatrix A β * pptScaleInvMatrix A β = 1 := by
  let e : {i // i ∈ β} ⊕ {i // i ∉ β} ≃ ι := Equiv.sumCompl (· ∈ β)
  let A_bb : Matrix {i // i ∈ β} {i // i ∈ β} ℝ :=
    A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val
  let A_cb : Matrix {i // i ∉ β} {i // i ∈ β} ℝ :=
    A.submatrix (Subtype.val : {i // i ∉ β} → ι) (Subtype.val : {i // i ∈ β} → ι)
  have hM : (pptScaleMatrix A β).submatrix e e = Matrix.fromBlocks (-A_bb) 0 (-A_cb) 1 := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [e, pptScaleMatrix, A_bb, i.2, j.2]
      | inr j => simp [e, pptScaleMatrix, i.2, j.2]
    | inr i =>
      cases b with
      | inl j => simp [e, pptScaleMatrix, A_cb, i.2, j.2]
      | inr j => simp [e, pptScaleMatrix, i.2, j.2, Matrix.one_apply, Subtype.val_inj]
  have hMinv : (pptScaleInvMatrix A β).submatrix e e =
      Matrix.fromBlocks (-A_bb⁻¹) 0 (-(A_cb * A_bb⁻¹)) 1 := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [e, pptScaleInvMatrix, A_bb, i.2, j.2]
      | inr j => simp [e, pptScaleInvMatrix, i.2, j.2]
    | inr i =>
      cases b with
      | inl j => simp [e, pptScaleInvMatrix, A_cb, A_bb, i.2, j.2]
      | inr j => simp [e, pptScaleInvMatrix, i.2, j.2, Matrix.one_apply, Subtype.val_inj]
  have hblock : (pptScaleMatrix A β * pptScaleInvMatrix A β).submatrix e e =
      (1 : Matrix ({i // i ∈ β} ⊕ {i // i ∉ β}) ({i // i ∈ β} ⊕ {i // i ∉ β}) ℝ) := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ e, hM, hMinv, Matrix.fromBlocks_multiply]
    simp [A_bb, Matrix.mul_nonsing_inv _ hunit]
  ext i j
  have hij := congrFun (congrFun hblock (e.symm i)) (e.symm j)
  simpa [Matrix.submatrix_apply, Matrix.one_apply] using hij

theorem pptScaleInvMatrix_mul_pptScaleMatrix [DecidableEq ι] {A : Matrix ι ι ℝ} {β : Set ι}
    [DecidablePred (· ∈ β)]
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det) :
    pptScaleInvMatrix A β * pptScaleMatrix A β = 1 :=
  mul_eq_one_comm.mp (pptScaleMatrix_mul_pptScaleInvMatrix hunit)

theorem pptScaleMatrix_mulVec_pptRHS [DecidableEq ι] {A : Matrix ι ι ℝ} {β : Set ι}
    [DecidablePred (· ∈ β)]
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det)
    (q : ι → ℝ) :
    pptScaleMatrix A β *ᵥ pptRHS A β q = q := by
  rw [pptRHS, Matrix.mulVec_mulVec, pptScaleMatrix_mul_pptScaleInvMatrix hunit, Matrix.one_mulVec]

theorem pptScaleInvMatrix_mulVec_pptScaleMatrix [DecidableEq ι] {A : Matrix ι ι ℝ} {β : Set ι}
    [DecidablePred (· ∈ β)]
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det)
    (v : ι → ℝ) :
    pptScaleInvMatrix A β *ᵥ (pptScaleMatrix A β *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, pptScaleInvMatrix_mul_pptScaleMatrix hunit, Matrix.one_mulVec]

/-- Global intertwining identity `f_A(R_β u) = M_β f_{A'}(u)` relating the piecewise-linear LCP
map of `A` and its principal pivot transform `A' = 𝒫_β(A)`. -/
theorem lcpPiecewiseMap_pptFlipVec [DecidableEq ι] {A : Matrix ι ι ℝ} {β : Set ι}
    [DecidablePred (· ∈ β)]
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det)
    (u : ι → ℝ) :
    lcpPiecewiseMap A (pptFlipVec β u) =
      pptScaleMatrix A β *ᵥ lcpPiecewiseMap (Complementarity.principalPivotTransform A β) u := by
  let A' := Complementarity.principalPivotTransform A β
  let e : {i // i ∈ β} ⊕ {i // i ∉ β} ≃ ι := Equiv.sumCompl (· ∈ β)
  let A_bb : Matrix {i // i ∈ β} {i // i ∈ β} ℝ :=
    A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val
  let A_bc : Matrix {i // i ∈ β} {i // i ∉ β} ℝ :=
    A.submatrix (Subtype.val : {i // i ∈ β} → ι) (Subtype.val : {i // i ∉ β} → ι)
  let A_cb : Matrix {i // i ∉ β} {i // i ∈ β} ℝ :=
    A.submatrix (Subtype.val : {i // i ∉ β} → ι) (Subtype.val : {i // i ∈ β} → ι)
  let A_cc : Matrix {i // i ∉ β} {i // i ∉ β} ℝ :=
    A.submatrix (Subtype.val : {i // i ∉ β} → ι) (Subtype.val : {i // i ∉ β} → ι)
  let uPos_b : {i // i ∈ β} → ℝ := fun i ↦ posPartVec u i.1
  let uPos_c : {i // i ∉ β} → ℝ := fun i ↦ posPartVec u i.1
  let uNeg_b : {i // i ∈ β} → ℝ := fun i ↦ negPartVec u i.1
  let uNeg_c : {i // i ∉ β} → ℝ := fun i ↦ negPartVec u i.1
  have hA'_blocks :
      ∀ s : {i // i ∈ β} ⊕ {i // i ∉ β},
        (A' *ᵥ negPartVec u) (e s) =
          Sum.elim (A_bb⁻¹ *ᵥ uNeg_b + (-(A_bb⁻¹ * A_bc)) *ᵥ uNeg_c)
            ((A_cb * A_bb⁻¹) *ᵥ uNeg_b + (A_cc - A_cb * A_bb⁻¹ * A_bc) *ᵥ uNeg_c) s := by
    intro s
    have h1 : (A' *ᵥ negPartVec u) (e s) =
        ∑ t : {i // i ∈ β} ⊕ {i // i ∉ β}, A' (e s) (e t) * negPartVec u (e t) :=
      (Equiv.sum_comp e _).symm
    rw [h1, Fintype.sum_sum_type]
    cases s with
    | inl i =>
      simp [A', Complementarity.principalPivotTransform_def, e, i.2, A_bb, A_bc, uNeg_b, uNeg_c,
        Matrix.mulVec, dotProduct]
    | inr i =>
      simp [A', Complementarity.principalPivotTransform_def, e, i.2, A_bb, A_bc, A_cb, A_cc,
        uNeg_b, uNeg_c, Matrix.mulVec, dotProduct]
  have hfA_blocks :
      ∀ s : {i // i ∈ β} ⊕ {i // i ∉ β},
        lcpPiecewiseMap A (pptFlipVec β u) (e s) =
          Sum.elim (uNeg_b - A_bb *ᵥ uPos_b - A_bc *ᵥ uNeg_c)
            (uPos_c - A_cb *ᵥ uPos_b - A_cc *ᵥ uNeg_c) s := by
    intro s
    simp only [lcpPiecewiseMap_apply]
    have hsum : (A *ᵥ negPartVec (pptFlipVec β u)) (e s) =
        ∑ t : {i // i ∈ β} ⊕ {i // i ∉ β},
          A (e s) (e t) * negPartVec (pptFlipVec β u) (e t) :=
      (Equiv.sum_comp e _).symm
    rw [hsum, Fintype.sum_sum_type]
    have hl :
        (∑ x : {i // i ∈ β},
          A (e s) (e (Sum.inl x)) * negPartVec (pptFlipVec β u) (e (Sum.inl x))) =
        ∑ x : {i // i ∈ β}, A (e s) x.1 * uPos_b x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [negPartVec_pptFlipVec]
      simp only [e, Equiv.sumCompl_apply_inl, x.2, ↓reduceIte]
      rfl
    have hr :
        (∑ x : {i // i ∉ β},
          A (e s) (e (Sum.inr x)) * negPartVec (pptFlipVec β u) (e (Sum.inr x))) =
        ∑ x : {i // i ∉ β}, A (e s) x.1 * uNeg_c x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [negPartVec_pptFlipVec]
      simp only [e, Equiv.sumCompl_apply_inr, x.2, ↓reduceIte]
      rfl
    rw [hl, hr]
    cases s with
    | inl i =>
      rw [posPartVec_pptFlipVec]
      simp only [e, Equiv.sumCompl_apply_inl, i.2, ↓reduceIte, Sum.elim_inl, Pi.sub_apply,
        Matrix.mulVec, dotProduct, A_bb, A_bc, Matrix.submatrix_apply, uNeg_b, uPos_b, uNeg_c]
      ring
    | inr i =>
      rw [posPartVec_pptFlipVec]
      simp only [e, Equiv.sumCompl_apply_inr, i.2, ↓reduceIte, Sum.elim_inr, Pi.sub_apply,
        Matrix.mulVec, dotProduct, A_cb, A_cc, Matrix.submatrix_apply, uPos_b, uNeg_c]
      ring
  have hRHS_blocks :
      ∀ s : {i // i ∈ β} ⊕ {i // i ∉ β},
        (pptScaleMatrix A β *ᵥ lcpPiecewiseMap A' u) (e s) =
          Sum.elim ((-A_bb) *ᵥ (uPos_b - (A_bb⁻¹ *ᵥ uNeg_b + (-(A_bb⁻¹ * A_bc)) *ᵥ uNeg_c)))
            ((-A_cb) *ᵥ (uPos_b - (A_bb⁻¹ *ᵥ uNeg_b + (-(A_bb⁻¹ * A_bc)) *ᵥ uNeg_c)) +
              (uPos_c - ((A_cb * A_bb⁻¹) *ᵥ uNeg_b + (A_cc - A_cb * A_bb⁻¹ * A_bc) *ᵥ uNeg_c)))
            s := by
    intro s
    have h1 : (pptScaleMatrix A β *ᵥ lcpPiecewiseMap A' u) (e s) =
        ∑ t : {i // i ∈ β} ⊕ {i // i ∉ β},
          pptScaleMatrix A β (e s) (e t) * lcpPiecewiseMap A' u (e t) :=
      (Equiv.sum_comp e _).symm
    rw [h1, Fintype.sum_sum_type]
    cases s with
    | inl i =>
      have hl :
          (∑ x : {i // i ∈ β},
            pptScaleMatrix A β (e (Sum.inl i)) (e (Sum.inl x)) *
              lcpPiecewiseMap A' u (e (Sum.inl x))) =
          ((-A_bb) *ᵥ (uPos_b - (A_bb⁻¹ *ᵥ uNeg_b + (-(A_bb⁻¹ * A_bc)) *ᵥ uNeg_c))) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hA'x : lcpPiecewiseMap A' u (e (Sum.inl x)) =
            (uPos_b - (A_bb⁻¹ *ᵥ uNeg_b + (-(A_bb⁻¹ * A_bc)) *ᵥ uNeg_c)) x := by
          rw [lcpPiecewiseMap_apply, hA'_blocks (Sum.inl x), Sum.elim_inl]
          rfl
        rw [hA'x]
        simp [e, i.2, x.2, pptScaleMatrix, A_bb]
      have hr :
          (∑ x : {i // i ∉ β},
            pptScaleMatrix A β (e (Sum.inl i)) (e (Sum.inr x)) *
              lcpPiecewiseMap A' u (e (Sum.inr x))) =
          0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [e, i.2, x.2, pptScaleMatrix]
      rw [hl, hr, add_zero, Sum.elim_inl]
    | inr i =>
      have hl :
          (∑ x : {i // i ∈ β},
            pptScaleMatrix A β (e (Sum.inr i)) (e (Sum.inl x)) *
              lcpPiecewiseMap A' u (e (Sum.inl x))) =
          ((-A_cb) *ᵥ (uPos_b - (A_bb⁻¹ *ᵥ uNeg_b + (-(A_bb⁻¹ * A_bc)) *ᵥ uNeg_c))) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hA'x : lcpPiecewiseMap A' u (e (Sum.inl x)) =
            (uPos_b - (A_bb⁻¹ *ᵥ uNeg_b + (-(A_bb⁻¹ * A_bc)) *ᵥ uNeg_c)) x := by
          rw [lcpPiecewiseMap_apply, hA'_blocks (Sum.inl x), Sum.elim_inl]
          rfl
        rw [hA'x]
        simp [e, i.2, x.2, pptScaleMatrix, A_cb]
      have hr :
          (∑ x : {i // i ∉ β},
            pptScaleMatrix A β (e (Sum.inr i)) (e (Sum.inr x)) *
              lcpPiecewiseMap A' u (e (Sum.inr x))) =
          (uPos_c - ((A_cb * A_bb⁻¹) *ᵥ uNeg_b + (A_cc - A_cb * A_bb⁻¹ * A_bc) *ᵥ uNeg_c)) i := by
        have hsum_eq :
            (∑ x : {i // i ∉ β},
              pptScaleMatrix A β (e (Sum.inr i)) (e (Sum.inr x)) *
                lcpPiecewiseMap A' u (e (Sum.inr x))) =
            ∑ x : {i // i ∉ β}, if i = x then lcpPiecewiseMap A' u (e (Sum.inr x)) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hix : i = x
          · subst hix
            simp [e, i.2, pptScaleMatrix]
          · have hval : (i : ι) ≠ x := fun h ↦ hix (Subtype.ext h)
            simp [e, i.2, x.2, pptScaleMatrix, hix, hval]
        rw [hsum_eq, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, lcpPiecewiseMap_apply, hA'_blocks (Sum.inr i),
          Sum.elim_inr]
        rfl
      rw [hl, hr, ← Pi.add_apply, Sum.elim_inr]
  ext k
  obtain ⟨s, rfl⟩ := e.surjective k
  rw [hfA_blocks s, hRHS_blocks s]
  cases s with
  | inl i =>
    have h1 : ((-A_bb) * A_bb⁻¹) *ᵥ uNeg_b = -uNeg_b := by
      rw [Matrix.neg_mul, Matrix.mul_nonsing_inv A_bb hunit, Matrix.neg_mulVec, Matrix.one_mulVec]
    have h2 : A_bb *ᵥ (-((A_bb⁻¹ * A_bc) *ᵥ uNeg_c)) = -(A_bc *ᵥ uNeg_c) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A_bb hunit, Matrix.one_mul]
    simp only [Sum.elim_inl, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.neg_mulVec, h1, h2]
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
    linarith
  | inr i =>
    have h1 : ((-A_cb) * A_bb⁻¹) *ᵥ uNeg_b = -((A_cb * A_bb⁻¹) *ᵥ uNeg_b) := by
      rw [Matrix.neg_mul, Matrix.neg_mulVec]
    have h2 : A_cb *ᵥ (-((A_bb⁻¹ * A_bc) *ᵥ uNeg_c)) = -((A_cb * A_bb⁻¹ * A_bc) *ᵥ uNeg_c) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    simp only [Sum.elim_inr, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.neg_mulVec, Matrix.sub_mulVec, h1, h2]
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
    linarith

private lemma det_pptScaleMatrix_eq_det_mul_det_flip [DecidableEq ι] (A : Matrix ι ι ℝ)
    (β : Set ι) [DecidablePred (· ∈ β)] :
    (pptScaleMatrix A β).det =
      (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det *
        (Matrix.diagonal fun i : ι ↦ if i ∈ β then (-1 : ℝ) else 1).det := by
  let e : {i // i ∈ β} ⊕ {i // i ∉ β} ≃ ι := Equiv.sumCompl (· ∈ β)
  let A_bb : Matrix {i // i ∈ β} {i // i ∈ β} ℝ :=
    A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val
  let A_cb : Matrix {i // i ∉ β} {i // i ∈ β} ℝ :=
    A.submatrix (Subtype.val : {i // i ∉ β} → ι) (Subtype.val : {i // i ∈ β} → ι)
  rw [← Matrix.det_submatrix_equiv_self e (pptScaleMatrix A β),
    ← Matrix.det_submatrix_equiv_self e (Matrix.diagonal fun i : ι ↦ if i ∈ β then (-1 : ℝ) else 1)]
  have hM : (pptScaleMatrix A β).submatrix e e = Matrix.fromBlocks (-A_bb) 0 (-A_cb) 1 := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [e, pptScaleMatrix, A_bb, i.2, j.2]
      | inr j => simp [e, pptScaleMatrix, i.2, j.2]
    | inr i =>
      cases b with
      | inl j => simp [e, pptScaleMatrix, A_cb, i.2, j.2]
      | inr j => simp [e, pptScaleMatrix, i.2, j.2, Matrix.one_apply, Subtype.val_inj]
  have hD : (Matrix.diagonal fun i : ι ↦ if i ∈ β then (-1 : ℝ) else 1).submatrix e e =
      Matrix.fromBlocks (-1 : Matrix {i // i ∈ β} {i // i ∈ β} ℝ) 0 0 1 := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        by_cases hij : i = j
        · subst hij
          simp [e, Matrix.diagonal, i.2]
        · have hval : (i : ι) ≠ j := fun h ↦ hij (Subtype.ext h)
          simp [e, Matrix.diagonal, hij, hval]
      | inr j =>
        have hij : (i : ι) ≠ j := fun h ↦ j.2 (h ▸ i.2)
        simp [e, Matrix.diagonal, hij]
    | inr i =>
      cases b with
      | inl j =>
        have hij : (i : ι) ≠ j := fun h ↦ i.2 (h ▸ j.2)
        simp [e, Matrix.diagonal, hij]
      | inr j => simp [e, Matrix.diagonal, i.2, Matrix.one_apply, Subtype.val_inj]
  rw [hM, hD, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one, mul_one, Matrix.det_neg, Matrix.det_neg, Matrix.det_one, mul_one, mul_comm]

private lemma int_sign_mul_real (a b : ℝ) :
    (SignType.sign (a * b) : ℤ) = (SignType.sign a : ℤ) * (SignType.sign b : ℤ) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [ha, hb, mul_pos_of_neg_of_neg]
    · simp [ha]
    · simp [ha, hb, mul_neg_of_neg_of_pos]
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [ha, hb, mul_neg_of_pos_of_neg]
    · simp [ha]
    · simp [ha, hb]

/-- Differentiating `f_A ∘ R_β = M_β ∘ f_{A'}` at an interior orthant point `u` relates the local
indices of `A` at `R_β u` and `A'` at `u` by `sgn(det A_{β, β})`. -/
theorem lcpLocalIndex_pptFlipVec [DecidableEq ι] {A : Matrix ι ι ℝ} {β : Set ι}
    [DecidablePred (· ∈ β)]
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det)
    {u : ι → ℝ} (hu : ∀ i, u i ≠ 0) :
    lcpLocalIndex A (pptFlipVec β u) =
      (SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ) *
        lcpLocalIndex (Complementarity.principalPivotTransform A β) u := by
  let A' := Complementarity.principalPivotTransform A β
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i : ι ↦ if i ∈ β then (-1 : ℝ) else 1
  have hR_eq : (pptFlipVec β : (ι → ℝ) → (ι → ℝ)) = fun x ↦ D *ᵥ x := by
    ext x i
    by_cases hi : i ∈ β
    · simp [D, pptFlipVec, Matrix.mulVec_diagonal, hi]
    · simp [D, pptFlipVec, Matrix.mulVec_diagonal, hi]
  have hz_ne : ∀ i, pptFlipVec β u i ≠ 0 := by
    intro i
    by_cases hi : i ∈ β
    · simp [pptFlipVec, hi, hu i]
    · simp [pptFlipVec, hi, hu i]
  let L_lhs : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (lcpBranchLinearMap A (pptFlipVec β u)).toContinuousLinearMap.comp
      D.mulVecLin.toContinuousLinearMap
  let L_rhs : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (pptScaleMatrix A β).mulVecLin.toContinuousLinearMap.comp
      (lcpBranchLinearMap A' u).toContinuousLinearMap
  have hd1 : HasFDerivAt (fun x ↦ lcpPiecewiseMap A (pptFlipVec β x)) L_lhs u := by
    have hz_eq : pptFlipVec β u = D *ᵥ u := congrFun hR_eq u
    have hDu_ne : ∀ i, (D *ᵥ u) i ≠ 0 := fun i ↦ by
      rw [← hz_eq]
      exact hz_ne i
    have hD_deriv : HasFDerivAt (fun x : ι → ℝ ↦ D *ᵥ x) D.mulVecLin.toContinuousLinearMap u :=
      D.mulVecLin.toContinuousLinearMap.hasFDerivAt
    have hcomp : HasFDerivAt (lcpPiecewiseMap A ∘ D.mulVec)
        ((lcpBranchLinearMap A (D *ᵥ u)).toContinuousLinearMap.comp
          D.mulVecLin.toContinuousLinearMap) u :=
      (hasFDerivAt_lcpPiecewiseMap A hDu_ne).comp u hD_deriv
    have hfun_comp :
        lcpPiecewiseMap A ∘ D.mulVec = fun x ↦ lcpPiecewiseMap A (pptFlipVec β x) :=
      funext fun x ↦ congrArg (lcpPiecewiseMap A) (congrFun hR_eq x).symm
    rw [← hz_eq, hfun_comp] at hcomp
    exact hcomp
  have hd2 : HasFDerivAt (fun x ↦ pptScaleMatrix A β *ᵥ lcpPiecewiseMap A' x) L_rhs u :=
    (pptScaleMatrix A β).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp u
      (hasFDerivAt_lcpPiecewiseMap A' hu)
  have hfun_eq : (fun x ↦ lcpPiecewiseMap A (pptFlipVec β x)) =
      (fun x ↦ pptScaleMatrix A β *ᵥ lcpPiecewiseMap A' x) :=
    funext (lcpPiecewiseMap_pptFlipVec hunit)
  rw [hfun_eq] at hd1
  have hL_eq : L_lhs = L_rhs := hd1.unique hd2
  have hdet_eq : (lcpBranchLinearMap A (pptFlipVec β u)).toContinuousLinearMap.det * D.det =
      (pptScaleMatrix A β).det * (lcpBranchLinearMap A' u).toContinuousLinearMap.det := by
    have hD_det : D.mulVecLin.det = D.det := by
      change (Matrix.toLin' D).det = D.det
      exact LinearMap.det_toLin' D
    have hM_det : (pptScaleMatrix A β).mulVecLin.det = (pptScaleMatrix A β).det := by
      change (Matrix.toLin' (pptScaleMatrix A β)).det = (pptScaleMatrix A β).det
      exact LinearMap.det_toLin' (pptScaleMatrix A β)
    have h1 : L_lhs.det =
        (lcpBranchLinearMap A (pptFlipVec β u)).toContinuousLinearMap.det * D.det := by
      change ((lcpBranchLinearMap A (pptFlipVec β u)).comp D.mulVecLin).det = _
      rw [LinearMap.det_comp, hD_det]
      rfl
    have h2 : L_rhs.det =
        (pptScaleMatrix A β).det * (lcpBranchLinearMap A' u).toContinuousLinearMap.det := by
      change ((pptScaleMatrix A β).mulVecLin.comp (lcpBranchLinearMap A' u)).det = _
      rw [LinearMap.det_comp, hM_det]
      rfl
    rw [← h1, ← h2]
    exact congrArg ContinuousLinearMap.det hL_eq
  rw [det_lcpBranchLinearMap, det_lcpBranchLinearMap,
    det_pptScaleMatrix_eq_det_mul_det_flip] at hdet_eq
  have hD_det_ne : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi : i ∈ β
    · simp [hi]
    · simp [hi]
  have hdet_rel :
      (A.submatrix (Subtype.val : {i // pptFlipVec β u i < 0} → ι) Subtype.val).det =
        (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det *
          (A'.submatrix (Subtype.val : {i // u i < 0} → ι) Subtype.val).det := by
    apply mul_right_cancel₀ hD_det_ne
    calc
      (A.submatrix (Subtype.val : {i // pptFlipVec β u i < 0} → ι) Subtype.val).det * D.det
          = (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det * D.det *
              (A'.submatrix (Subtype.val : {i // u i < 0} → ι) Subtype.val).det := hdet_eq
      _ = (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det *
            (A'.submatrix (Subtype.val : {i // u i < 0} → ι) Subtype.val).det * D.det := by ring
  dsimp only [lcpLocalIndex, A'] at hdet_rel ⊢
  rw [hdet_rel]
  exact int_sign_mul_real _ _

/-- Nondegeneracy transfers from `(A, q)` to `(𝒫_β(A), q')`. -/
theorem isNondegenerateLCPPoint_pptRHS [DecidableEq ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    (hq : IsNondegenerateLCPPoint A q) (β : Set ι) [DecidablePred (· ∈ β)]
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det) :
    IsNondegenerateLCPPoint (Complementarity.principalPivotTransform A β) (pptRHS A β q) := by
  let A' := Complementarity.principalPivotTransform A β
  have hfiber : ∀ u : ι → ℝ, lcpPiecewiseMap A' u = pptRHS A β q ↔
      lcpPiecewiseMap A (pptFlipVec β u) = q := by
    intro u
    rw [lcpPiecewiseMap_pptFlipVec hunit]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, pptScaleMatrix_mulVec_pptRHS hunit]
    · have h1 := congrArg (pptScaleInvMatrix A β *ᵥ ·) h
      rwa [pptScaleInvMatrix_mulVec_pptScaleMatrix hunit] at h1
  refine ⟨?_, ?_⟩
  · rintro ⟨u, huq, i, hui⟩
    apply hq.1
    refine ⟨pptFlipVec β u, (hfiber u).mp huq, i, ?_⟩
    by_cases hi : i ∈ β
    · simp [pptFlipVec, hi, hui]
    · simp [pptFlipVec, hi, hui]
  · intro u huq
    have hz_eq : lcpPiecewiseMap A (pptFlipVec β u) = q := (hfiber u).mp huq
    have hu_ne : ∀ i, u i ≠ 0 := by
      intro i hui
      apply hq.1
      refine ⟨pptFlipVec β u, hz_eq, i, ?_⟩
      by_cases hi : i ∈ β
      · simp [pptFlipVec, hi, hui]
      · simp [pptFlipVec, hi, hui]
    have hidx := lcpLocalIndex_pptFlipVec hunit hu_ne
    have hdet_z_ne :
        (A.submatrix (Subtype.val : {i // pptFlipVec β u i < 0} → ι) Subtype.val).det ≠ 0 :=
      (hq.2 _ hz_eq).ne_zero
    have hsgn_z_ne :
        (SignType.sign
          (A.submatrix (Subtype.val : {i // pptFlipVec β u i < 0} → ι) Subtype.val).det :
          ℤ) ≠ 0 := by
      intro hs0
      cases h : SignType.sign
          (A.submatrix (Subtype.val : {i // pptFlipVec β u i < 0} → ι) Subtype.val).det
      · apply hdet_z_ne
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt] at h
        · simp [hgt] at h
      · simp [h] at hs0
      · simp [h] at hs0
    rw [isUnit_iff_ne_zero]
    intro hdet_u0
    have hsgn_u0 : lcpLocalIndex A' u = 0 := by
      dsimp only [lcpLocalIndex]
      rw [hdet_u0]
      simp
    rw [hsgn_u0, mul_zero] at hidx
    exact hsgn_z_ne hidx

/-- **Theorem 2.4** (``, `samplepaper.tex:L274–278`, Mohan–Neogy–Das 2001):
Let `q ∉ K(A)` be nondegenerate with respect to `A`, let `β ⊆ ι` satisfy `det A_{β, β} ≠ 0`, and
let `A' = 𝒫_β(A)` be the principal pivot transform of `A` with respect to `β`, with transformed
right-hand side `q' = pptRHS A β q`. Then
`deg_{A'}(q') = sgn(det A_{β, β}) · deg_A(q)`. -/
theorem lcpDegree_principalPivotTransform [DecidableEq ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    (hq : IsNondegenerateLCPPoint A q) (β : Set ι) [DecidablePred (· ∈ β)]
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det) :
    lcpDegree (Complementarity.principalPivotTransform A β) (pptRHS A β q) =
      (SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ) *
        lcpDegree A q := by
  let A' := Complementarity.principalPivotTransform A β
  have hq' : IsNondegenerateLCPPoint A' (pptRHS A β q) := isNondegenerateLCPPoint_pptRHS hq β hunit
  rw [lcpDegree_eq_sum_lcpLocalIndex hq', lcpDegree_eq_sum_lcpLocalIndex hq, Finset.mul_sum]
  have hfiber : ∀ u : ι → ℝ, lcpPiecewiseMap A' u = pptRHS A β q ↔
      lcpPiecewiseMap A (pptFlipVec β u) = q := by
    intro u
    rw [lcpPiecewiseMap_pptFlipVec hunit]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, pptScaleMatrix_mulVec_pptRHS hunit]
    · have h1 := congrArg (pptScaleInvMatrix A β *ᵥ ·) h
      rwa [pptScaleInvMatrix_mulVec_pptScaleMatrix hunit] at h1
  refine Finset.sum_bij (fun u _ ↦ pptFlipVec β u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Set.Finite.mem_toFinset] at hu ⊢
    exact (hfiber u).mp hu
  · intro u₁ _ u₂ _ h
    exact (pptFlipVec_involutive β).injective h
  · intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    refine ⟨pptFlipVec β z, ?_, pptFlipVec_involutive β z⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hfiber, pptFlipVec_involutive β z]
    exact hz
  · intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    have hu_ne : ∀ i, u i ≠ 0 := by
      intro i hui
      exact hq'.1 ⟨u, hu, i, hui⟩
    have hidx := lcpLocalIndex_pptFlipVec hunit hu_ne
    have hsgn_sq :
        (SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ) *
          (SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ) =
          1 := by
      have hdet_ne := hunit.ne_zero
      rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
      · simp [hlt]
      · simp [hgt]
    calc
      lcpLocalIndex A' u
          = 1 * lcpLocalIndex A' u := (one_mul _).symm
      _ = ((SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ) *
            (SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ)) *
            lcpLocalIndex A' u := by rw [hsgn_sq]
      _ = (SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ) *
            ((SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ) *
              lcpLocalIndex A' u) := mul_assoc _ _ _
      _ = (SignType.sign (A.submatrix (Subtype.val : {i // i ∈ β} → ι) Subtype.val).det : ℤ) *
            lcpLocalIndex A (pptFlipVec β u) := by rw [← hidx]

end DegreeTheorySection

end Papers.arxiv_2108_06495
