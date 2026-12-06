module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshan Bi, Zhen-Feng Cai, Kit Ian Kou,
   "Biquaternion Z Transform", arXiv:2108.02975, https://arxiv.org/abs/2108.02975. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Quaternion.Biquaternion
public import PaperLib.Algebra.Quaternion.PureLie
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Ring.Units
public import TauCeti.Algebra.Quaternion.ComplexMatrix

/-!
# Biquaternion Algebra, Banach-Algebra Norm, and Z-Transform Preliminaries

This module formalizes Section 2 of Wenshan Bi, Zhen-Feng Cai, and Kit Ian Kou,
*Biquaternion Z Transform* (`arXiv:2108.02975v1`, `elsarticle-Z-0130.tex`, lines 128–379) under
standard Lean axioms, building on `PaperLib.Algebra.Quaternion.Biquaternion`,
`PaperLib.Algebra.Quaternion.PureLie`, `TauCeti.Algebra.Quaternion.ComplexMatrix`, and
`Mathlib.Analysis.CStarAlgebra.Matrix`.

## Main declarations

* `Papers.arxiv_2108_02975.biquatI`, `Papers.arxiv_2108_02975.biquatJ`,
  `Papers.arxiv_2108_02975.biquatK`, `Papers.arxiv_2108_02975.biquatSc`,
  `Papers.arxiv_2108_02975.biquatVec`, `Papers.arxiv_2108_02975.biquatVecDot`,
  `Papers.arxiv_2108_02975.biquatVecCross`, `Papers.arxiv_2108_02975.mul_eq_sc_vec_cross`:
  biquaternion basis units, scalar-vector projections, and Hamilton's scalar-vector product formula.
* `Papers.arxiv_2108_02975.biquatInv`,
  `Papers.arxiv_2108_02975.biquatInv_eq_normSq_inv_smul_star`,
  `Papers.arxiv_2108_02975.gurlebeckModulus`,
  `Papers.arxiv_2108_02975.isUnit_iff_gurlebeckModulus_pos`: two-sided biquaternion inverse and
  Gürlebeck's multiplicative pseudomodulus.
* `Papers.arxiv_2108_02975.biquatEquivMatrix`,
  `Papers.arxiv_2108_02975.biquatLinearIsometryEquivMatrix`,
  `Papers.arxiv_2108_02975.norm_toComplex`, `Papers.arxiv_2108_02975.gurlebeckModulus_le_norm`:
  splitting `ℍ[ℂ] ≃ₐ[ℂ] M₂(ℂ)` and the induced `L²`-operator unital Banach-algebra norm on `ℍ[ℂ]`.
* `Papers.arxiv_2108_02975.hasSum_biquat_iff`, `Papers.arxiv_2108_02975.summable_biquat_iff`,
  `Papers.arxiv_2108_02975.tsum_biquat_eq`: coordinatewise characterization of convergent
  biquaternion series.
* `Papers.arxiv_2108_02975.hasSum_geometric_biquat`,
  `Papers.arxiv_2108_02975.tsum_geometric_biquat`,
  `Papers.arxiv_2108_02975.biquatZTransform`, `Papers.arxiv_2108_02975.BiquatZConvergesAt`:
  Neumann geometric series in `ℍ[ℂ]` and the unilateral biquaternion Z transform.
* `Papers.arxiv_2108_02975.biquatZTransform_const_one`,
  `Papers.arxiv_2108_02975.biquatZTransform_geom_complex`,
  `Papers.arxiv_2108_02975.biquatZTransform_complex_geom`,
  `Papers.arxiv_2108_02975.biquatZTransform_classical_geom`: elementary Z transforms and regions
  of convergence.

## Source correspondence

* Section 2.1 (`\label{d}`, lines 129–171): Eq. (1) (`eq_re_add_imI_add_imJ_add_imK`,
  `commute_coe_complex`); Eq. (2) (`biquatI_sq`, `biquatJ_sq`, `biquatK_sq`,
  `biquatI_mul_biquatJ_mul_biquatK`, `biquatI_mul_biquatJ`, `biquatJ_mul_biquatK`,
  `biquatK_mul_biquatI`, `biquatJ_mul_biquatI`, `biquatK_mul_biquatJ`, `biquatI_mul_biquatK`);
  scalar-vector product formula (`biquatSc`, `biquatVec`, `biquatVecDot`, `biquatVecCross`,
  `mul_eq_sc_vec_cross`); Eq. (3) and inverse (`mul_star_eq_normSq`,
  `normSq_eq_realPart_imagPart_sc_vecDot`, `biquatInv`, `biquatInv_eq_normSq_inv_smul_star`,
  `mul_biquatInv`, `biquatInv_mul`); Eq. (4) (`gurlebeckModulus`, `gurlebeckModulus_pow_four`,
  `gurlebeckModulus_mul`).
* Section 2.2 (lines 187–234): sequence limits and uniqueness (`tendsto_biquat_iff_norm`,
  `tendsto_biquat_unique`, `tendsto_biquat_iff_coords`); Proposition 2.1 (`\label{theorem}`,
  `tendsto_sum_range_biquat_iff`, `hasSum_biquat_iff`, `summable_biquat_iff`, `tsum_biquat_eq`).
* Section 2.3 (lines 276–379): Lemma 2.1 (`\label{theorem1}`, `isUnit_one_sub_of_norm_lt_one`,
  `geom_sum_biquat_eq`, `hasSum_geometric_biquat`, `summable_geometric_biquat`,
  `tsum_geometric_biquat`); Definition 2.1 (`biquatZTransform`, `BiquatZConvergesAt`); Remark 2.1
  (`\label{de}`, `biquatZTransform_const_one`, `biquatZTransform_const_one_toComplex`,
  `const_one_roc_counterexample`, `exists_norm_gt_one_not_biquatZConvergesAt_const_one`,
  `biquatZTransform_geom_complex`, `biquatZTransform_complex_geom`,
  `biquatZTransform_complex_geom_toComplex`, `biquatZTransform_classical_geom`).

## Formalization Notes

* Section 2.1–2.3 (`arXiv:2108.02975v1`, Eq. (4) on line 162, limit uniqueness on line 202,
  Proposition 2.1 on lines 222–234, Lemma 2.1 on lines 279–321, and Remark 2.1(i),(iii) on lines
  344–367): Eq. (4) defines `‖x‖ = |‖x‖_ℂ²|^{1/2}` (`gurlebeckModulus`), which is multiplicative on
  `ℍ[ℂ]` and agrees with the Euclidean norm on `ℂ` and `ℍ[ℝ]`, but vanishes on nonzero null
  biquaternions (`gurlebeckModulus_null_ne_zero`), fails the triangle inequality
  (`gurlebeckModulus_triangle_counterexample`), fails Hausdorff limit uniqueness and coordinatewise
  series equivalence (`gurlebeckModulus_limit_nonunique`), and fails both `1 - y` invertibility
  (`gurlebeckModulus_lt_one_not_isUnit_one_sub`) and geometric series convergence
  (`gurlebeckModulus_lt_one_not_summable_pow`) under `gurlebeckModulus y < 1`. Equipping `ℍ[ℂ]`
  with its canonical unital `C*`/Banach-algebra norm via `ℍ[ℂ] ≃ₐ[ℂ] M₂(ℂ)` restores Hausdorff
  limits, Proposition 2.1, and Lemma 2.1 (`‖y‖ < 1`); because `ℍ[ℂ]` has zero divisors, exterior
  convergence conditions on `x⁻¹` take the form `IsUnit x ∧ ‖biquatInv x‖ < 1`
  (`exists_norm_gt_one_not_biquatZConvergesAt_const_one`), specializing on `ℂ` and `ℍ[ℝ]` to
  `1 < ‖x‖` (`biquatZTransform_const_one_toComplex`).
-/

public section

open Filter Topology
open scoped Quaternion RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2108_02975

/-! ### 1. Biquaternion Basis, Vector Calculus, Inverse, and Gürlebeck Pseudomodulus -/

/-- The first standard quaternion imaginary unit `i = ⟨0, 1, 0, 0⟩` in `ℍ[ℂ]`. -/
def biquatI : ℍ[ℂ] := Quaternion.basisI ℂ
/-- The second standard quaternion imaginary unit `j = ⟨0, 0, 1, 0⟩` in `ℍ[ℂ]`. -/
def biquatJ : ℍ[ℂ] := Quaternion.basisJ ℂ
/-- The third standard quaternion imaginary unit `k = ⟨0, 0, 0, 1⟩` in `ℍ[ℂ]`. -/
def biquatK : ℍ[ℂ] := Quaternion.basisK ℂ

/-- Defining relation `biquatI = Quaternion.basisI ℂ`. -/
theorem biquatI_def : biquatI = Quaternion.basisI ℂ := by rfl
/-- Defining relation `biquatJ = Quaternion.basisJ ℂ`. -/
theorem biquatJ_def : biquatJ = Quaternion.basisJ ℂ := by rfl
/-- Defining relation `biquatK = Quaternion.basisK ℂ`. -/
theorem biquatK_def : biquatK = Quaternion.basisK ℂ := by rfl

/-- Scalar coordinate of `biquatI`. -/
@[simp, grind =] theorem re_biquatI : biquatI.re = 0 := by rfl
/-- First imaginary coordinate of `biquatI`. -/
@[simp, grind =] theorem imI_biquatI : biquatI.imI = 1 := by rfl
/-- Second imaginary coordinate of `biquatI`. -/
@[simp, grind =] theorem imJ_biquatI : biquatI.imJ = 0 := by rfl
/-- Third imaginary coordinate of `biquatI`. -/
@[simp, grind =] theorem imK_biquatI : biquatI.imK = 0 := by rfl

/-- Scalar coordinate of `biquatJ`. -/
@[simp, grind =] theorem re_biquatJ : biquatJ.re = 0 := by rfl
/-- First imaginary coordinate of `biquatJ`. -/
@[simp, grind =] theorem imI_biquatJ : biquatJ.imI = 0 := by rfl
/-- Second imaginary coordinate of `biquatJ`. -/
@[simp, grind =] theorem imJ_biquatJ : biquatJ.imJ = 1 := by rfl
/-- Third imaginary coordinate of `biquatJ`. -/
@[simp, grind =] theorem imK_biquatJ : biquatJ.imK = 0 := by rfl

/-- Scalar coordinate of `biquatK`. -/
@[simp, grind =] theorem re_biquatK : biquatK.re = 0 := by rfl
/-- First imaginary coordinate of `biquatK`. -/
@[simp, grind =] theorem imI_biquatK : biquatK.imI = 0 := by rfl
/-- Second imaginary coordinate of `biquatK`. -/
@[simp, grind =] theorem imJ_biquatK : biquatK.imJ = 0 := by rfl
/-- Third imaginary coordinate of `biquatK`. -/
@[simp, grind =] theorem imK_biquatK : biquatK.imK = 1 := by rfl

/-- Embedding `Quaternion.basisI ℝ` via `Quaternion.toComplex` yields `biquatI`. -/
@[grind =]
theorem toComplex_basisI_eq_biquatI : Quaternion.toComplex (Quaternion.basisI ℝ) = biquatI :=
  Quaternion.toComplex_basisI
/-- Embedding `Quaternion.basisJ ℝ` via `Quaternion.toComplex` yields `biquatJ`. -/
@[grind =]
theorem toComplex_basisJ_eq_biquatJ : Quaternion.toComplex (Quaternion.basisJ ℝ) = biquatJ :=
  Quaternion.toComplex_basisJ
/-- Embedding `Quaternion.basisK ℝ` via `Quaternion.toComplex` yields `biquatK`. -/
@[grind =]
theorem toComplex_basisK_eq_biquatK : Quaternion.toComplex (Quaternion.basisK ℝ) = biquatK :=
  Quaternion.toComplex_basisK

/-- Quaternion conjugate of `biquatI`. -/
@[simp, grind =] theorem star_biquatI : star biquatI = -biquatI := by ext <;> simp
/-- Quaternion conjugate of `biquatJ`. -/
@[simp, grind =] theorem star_biquatJ : star biquatJ = -biquatJ := by ext <;> simp
/-- Quaternion conjugate of `biquatK`. -/
@[simp, grind =] theorem star_biquatK : star biquatK = -biquatK := by ext <;> simp

/-- Complex quadratic semi-norm of `biquatI`. -/
@[simp, grind =] theorem normSq_biquatI : biquatI.normSq = 1 := by simp [Quaternion.normSq_def']
/-- Complex quadratic semi-norm of `biquatJ`. -/
@[simp, grind =] theorem normSq_biquatJ : biquatJ.normSq = 1 := by simp [Quaternion.normSq_def']
/-- Complex quadratic semi-norm of `biquatK`. -/
@[simp, grind =] theorem normSq_biquatK : biquatK.normSq = 1 := by simp [Quaternion.normSq_def']

/-- Hamilton square identity `biquatI ^ 2 = -1`. -/
@[simp, grind =] theorem biquatI_sq : biquatI ^ 2 = -1 := by ext <;> simp [sq]
/-- Hamilton square identity `biquatJ ^ 2 = -1`. -/
@[simp, grind =] theorem biquatJ_sq : biquatJ ^ 2 = -1 := by ext <;> simp [sq]
/-- Hamilton square identity `biquatK ^ 2 = -1`. -/
@[simp, grind =] theorem biquatK_sq : biquatK ^ 2 = -1 := by ext <;> simp [sq]

/-- Hamilton product `biquatI * biquatJ = biquatK`. -/
@[simp, grind =] theorem biquatI_mul_biquatJ : biquatI * biquatJ = biquatK := by ext <;> simp
/-- Hamilton product `biquatJ * biquatK = biquatI`. -/
@[simp, grind =] theorem biquatJ_mul_biquatK : biquatJ * biquatK = biquatI := by ext <;> simp
/-- Hamilton product `biquatK * biquatI = biquatJ`. -/
@[simp, grind =] theorem biquatK_mul_biquatI : biquatK * biquatI = biquatJ := by ext <;> simp
/-- Hamilton product `biquatJ * biquatI = -biquatK`. -/
@[simp, grind =] theorem biquatJ_mul_biquatI : biquatJ * biquatI = -biquatK := by ext <;> simp
/-- Hamilton product `biquatK * biquatJ = -biquatI`. -/
@[simp, grind =] theorem biquatK_mul_biquatJ : biquatK * biquatJ = -biquatI := by ext <;> simp
/-- Hamilton product `biquatI * biquatK = -biquatJ`. -/
@[simp, grind =] theorem biquatI_mul_biquatK : biquatI * biquatK = -biquatJ := by ext <;> simp

/-- Hamilton triple-product identity `biquatI * biquatJ * biquatK = -1`. -/
theorem biquatI_mul_biquatJ_mul_biquatK : biquatI * biquatJ * biquatK = -1 := by
  rw [biquatI_mul_biquatJ, ← sq, biquatK_sq]

/-- Every embedded complex scalar `(z : ℍ[ℂ])` commutes with every biquaternion `q : ℍ[ℂ]`. -/
theorem commute_coe_complex (z : ℂ) (q : ℍ[ℂ]) : Commute (z : ℍ[ℂ]) q :=
  Quaternion.coe_commute z q

/-- Standard basis expansion of a biquaternion `q : ℍ[ℂ]` into its four complex coordinates. -/
theorem eq_re_add_imI_add_imJ_add_imK (q : ℍ[ℂ]) :
    q = (q.re : ℍ[ℂ]) + q.imI • biquatI + q.imJ • biquatJ + q.imK • biquatK := by
  ext <;> simp

/-- Scalar part `p₀ ∈ ℂ` of a biquaternion `p : ℍ[ℂ]`. -/
def biquatSc (p : ℍ[ℂ]) : ℂ := p.re
/-- Defining formula for `biquatSc`. -/
theorem biquatSc_def (p : ℍ[ℂ]) : biquatSc p = p.re := by rfl
/-- Evaluation of `biquatSc` as `QuaternionAlgebra.re`. -/
@[simp, grind =] theorem biquatSc_apply (p : ℍ[ℂ]) : biquatSc p = p.re := by rfl

/-- Vector (purely imaginary) part `p₁ i + p₂ j + p₃ k` of a biquaternion `p : ℍ[ℂ]`. -/
def biquatVec (p : ℍ[ℂ]) : ℍ[ℂ] := p.im
/-- Defining formula for `biquatVec`. -/
theorem biquatVec_def (p : ℍ[ℂ]) : biquatVec p = p.im := by rfl
/-- Evaluation of `biquatVec` as `Quaternion.im`. -/
@[simp, grind =] theorem biquatVec_apply (p : ℍ[ℂ]) : biquatVec p = p.im := by rfl

/-- Decomposition of a biquaternion into scalar part plus vector part. -/
theorem eq_biquatSc_add_biquatVec (p : ℍ[ℂ]) : p = (biquatSc p : ℍ[ℂ]) + biquatVec p :=
  (Quaternion.re_add_im p).symm

/-- Quaternion conjugation expressed as scalar part minus vector part. -/
theorem star_eq_biquatSc_sub_biquatVec (p : ℍ[ℂ]) :
    star p = (biquatSc p : ℍ[ℂ]) - biquatVec p := by ext <;> simp

/-- Complex-bilinear dot product `p₁ q₁ + p₂ q₂ + p₃ q₃` of the vector parts of `p, q : ℍ[ℂ]`. -/
def biquatVecDot (p q : ℍ[ℂ]) : ℂ := p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK

/-- Defining coordinate formula for `biquatVecDot`. -/
theorem biquatVecDot_def (p q : ℍ[ℂ]) :
    biquatVecDot p q = p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by rfl

/-- Symmetry of the complex bilinear vector dot product `biquatVecDot`. -/
theorem biquatVecDot_comm (p q : ℍ[ℂ]) : biquatVecDot p q = biquatVecDot q p := by
  simp only [biquatVecDot_def]; ring

/-- `biquatVecDot` vanishes when its left argument is zero. -/
@[simp, grind =] theorem biquatVecDot_zero_left (q : ℍ[ℂ]) : biquatVecDot 0 q = 0 := by
  simp [biquatVecDot_def]
/-- `biquatVecDot` vanishes when its right argument is zero. -/
@[simp, grind =] theorem biquatVecDot_zero_right (p : ℍ[ℂ]) : biquatVecDot p 0 = 0 := by
  simp [biquatVecDot_def]
/-- `biquatVecDot` vanishes on coerced complex scalars on the left. -/
@[simp, grind =] theorem biquatVecDot_coe_left (z : ℂ) (q : ℍ[ℂ]) :
    biquatVecDot (z : ℍ[ℂ]) q = 0 := by simp [biquatVecDot_def]
/-- `biquatVecDot` vanishes on coerced complex scalars on the right. -/
@[simp, grind =] theorem biquatVecDot_coe_right (p : ℍ[ℂ]) (z : ℂ) :
    biquatVecDot p (z : ℍ[ℂ]) = 0 := by simp [biquatVecDot_def]
/-- `biquatVecDot` depends only on `p.im` in its first argument. -/
@[simp, grind =] theorem biquatVecDot_im_left (p q : ℍ[ℂ]) :
    biquatVecDot p.im q = biquatVecDot p q := by rfl
/-- `biquatVecDot` depends only on `q.im` in its second argument. -/
@[simp, grind =] theorem biquatVecDot_im_right (p q : ℍ[ℂ]) :
    biquatVecDot p q.im = biquatVecDot p q := by rfl

/-- Complex-bilinear cross product of the vector parts of two biquaternions `p, q : ℍ[ℂ]`. -/
def biquatVecCross (p q : ℍ[ℂ]) : ℍ[ℂ] := QuaternionAlgebra.crossProd (-1) (-1) p.im q.im

/-- Defining formula for `biquatVecCross` via `QuaternionAlgebra.crossProd`. -/
theorem biquatVecCross_def (p q : ℍ[ℂ]) :
    biquatVecCross p q = QuaternionAlgebra.crossProd (-1) (-1) p.im q.im := by rfl

/-- Scalar coordinate of `biquatVecCross p q`. -/
@[simp, grind =] theorem re_biquatVecCross (p q : ℍ[ℂ]) : (biquatVecCross p q).re = 0 := by
  simp [biquatVecCross_def]
/-- First imaginary coordinate of `biquatVecCross p q`. -/
@[simp, grind =] theorem imI_biquatVecCross (p q : ℍ[ℂ]) :
    (biquatVecCross p q).imI = p.imJ * q.imK - p.imK * q.imJ := by
  simp only [biquatVecCross_def, QuaternionAlgebra.imI_crossProd, Quaternion.imJ_im,
    Quaternion.imK_im]; ring
/-- Second imaginary coordinate of `biquatVecCross p q`. -/
@[simp, grind =] theorem imJ_biquatVecCross (p q : ℍ[ℂ]) :
    (biquatVecCross p q).imJ = p.imK * q.imI - p.imI * q.imK := by
  simp only [biquatVecCross_def, QuaternionAlgebra.imJ_crossProd, Quaternion.imI_im,
    Quaternion.imK_im]; ring
/-- Third imaginary coordinate of `biquatVecCross p q`. -/
@[simp, grind =] theorem imK_biquatVecCross (p q : ℍ[ℂ]) :
    (biquatVecCross p q).imK = p.imI * q.imJ - p.imJ * q.imI := by simp [biquatVecCross_def]

/-- Skew-symmetry of `biquatVecCross`. -/
theorem biquatVecCross_anticomm (p q : ℍ[ℂ]) : biquatVecCross p q = -biquatVecCross q p :=
  QuaternionAlgebra.crossProd_anticomm (-1) (-1) p.im q.im

/-- Scalar-vector expansion of Hamilton's biquaternion product `p * q` in `ℍ[ℂ]`. -/
theorem mul_eq_sc_vec_cross (p q : ℍ[ℂ]) :
    p * q =
      ((biquatSc p * biquatSc q - biquatVecDot p q : ℂ) : ℍ[ℂ]) +
        biquatSc p • biquatVec q + biquatSc q • biquatVec p + biquatVecCross p q := by
  ext <;> simp [biquatVecDot_def] <;> ring

/-- Product of a biquaternion `x : ℍ[ℂ]` with its quaternion conjugate equals `x.normSq`. -/
theorem mul_star_eq_normSq (x : ℍ[ℂ]) : x * star x = (x.normSq : ℍ[ℂ]) :=
  Quaternion.self_mul_star x

/-- Decomposition of the complex quadratic semi-norm `x.normSq : ℂ` on `ℍ[ℂ]` in terms of the real
and imaginary quaternion components `a = x.realPart` and `b = x.imagPart`, matching
`‖a‖² - ‖b‖² + 2 I (a₀ b₀ + (aVec, bVec))`. -/
theorem normSq_eq_realPart_imagPart_sc_vecDot (x : ℍ[ℂ]) :
    x.normSq =
      ((‖x.realPart‖ ^ 2 - ‖x.imagPart‖ ^ 2 : ℝ) : ℂ) +
        2 * Complex.I *
          (((x.realPart.re * x.imagPart.re : ℝ) : ℂ) +
            biquatVecDot (Quaternion.toComplex x.realPart) (Quaternion.toComplex x.imagPart)) := by
  rw [Quaternion.normSq_complex_eq_sub_add_two_inner_mul_I, Quaternion.inner_eq_re_mul_add,
    Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp only [biquatVecDot_def, Quaternion.imI_toComplex, Quaternion.imJ_toComplex,
    Quaternion.imK_toComplex, sq]
  push_cast; ring

/-- Totalized two-sided biquaternion inverse `x⁻¹ = Ring.inverse x` on `ℍ[ℂ]`, equal to the unique
two-sided multiplicative inverse of `x` when `IsUnit x` (`x.normSq ≠ 0`) and `0` otherwise. -/
noncomputable def biquatInv (x : ℍ[ℂ]) : ℍ[ℂ] := Ring.inverse x

/-- Defining formula `biquatInv x = Ring.inverse x`. -/
theorem biquatInv_def (x : ℍ[ℂ]) : biquatInv x = Ring.inverse x := by rfl

/-- Explicit conjugate-over-`normSq` formula `biquatInv x = (x.normSq)⁻¹ • star x`, valid for all
`x : ℍ[ℂ]` (both invertible and null biquaternions). -/
theorem biquatInv_eq_normSq_inv_smul_star (x : ℍ[ℂ]) :
    biquatInv x = (x.normSq)⁻¹ • star x := by
  by_cases hx : x.normSq = 0
  · have hnu : ¬ IsUnit x := mt Quaternion.isUnit_iff_normSq_ne_zero.mp (not_not.mpr hx)
    rw [biquatInv_def, Ring.inverse_non_unit x hnu, hx, inv_zero, zero_smul]
  · let u : (ℍ[ℂ])ˣ :=
      { val := x
        inv := (x.normSq)⁻¹ • star x
        val_inv := by
          rw [Algebra.mul_smul_comm, Quaternion.self_mul_star, Quaternion.smul_coe,
            inv_mul_cancel₀ hx, Quaternion.coe_one]
        inv_val := by
          rw [Algebra.smul_mul_assoc, Quaternion.star_mul_self, Quaternion.smul_coe,
            inv_mul_cancel₀ hx, Quaternion.coe_one] }
    change Ring.inverse (u : ℍ[ℂ]) = ↑u⁻¹
    exact Ring.inverse_unit u

/-- `biquatInv` maps `0` to `0`. -/
@[simp, grind =] theorem biquatInv_zero : biquatInv 0 = 0 := by simp [biquatInv_def]
/-- `biquatInv` maps `1` to `1`. -/
@[simp, grind =] theorem biquatInv_one : biquatInv 1 = 1 := by simp [biquatInv_def]
/-- `biquatInv` vanishes on non-units (zero divisors and `0`). -/
theorem biquatInv_eq_zero_of_not_isUnit {x : ℍ[ℂ]} (hx : ¬ IsUnit x) : biquatInv x = 0 :=
  Ring.inverse_non_unit x hx
/-- Right inverse identity `x * biquatInv x = 1` for invertible biquaternions. -/
theorem mul_biquatInv {x : ℍ[ℂ]} (hx : IsUnit x) : x * biquatInv x = 1 :=
  Ring.mul_inverse_cancel x hx
/-- Left inverse identity `biquatInv x * x = 1` for invertible biquaternions. -/
theorem biquatInv_mul {x : ℍ[ℂ]} (hx : IsUnit x) : biquatInv x * x = 1 :=
  Ring.inverse_mul_cancel x hx

/-- Complex quadratic semi-norm of `biquatInv x`. -/
@[simp, grind =] theorem normSq_biquatInv (x : ℍ[ℂ]) : (biquatInv x).normSq = (x.normSq)⁻¹ := by
  rw [biquatInv_eq_normSq_inv_smul_star, Quaternion.normSq_smul, Quaternion.normSq_star]
  by_cases hx : x.normSq = 0 <;> [simp [hx]; field_simp [hx]]

/-- `biquatInv x` is a unit if and only if `x` is a unit. -/
@[simp, grind =] theorem isUnit_biquatInv_iff {x : ℍ[ℂ]} : IsUnit (biquatInv x) ↔ IsUnit x := by
  rw [Quaternion.isUnit_iff_normSq_ne_zero, Quaternion.isUnit_iff_normSq_ne_zero,
    normSq_biquatInv, ne_eq, inv_eq_zero]

/-- For every invertible biquaternion `x`, `biquatInv x` is invertible. -/
theorem isUnit_biquatInv {x : ℍ[ℂ]} (hx : IsUnit x) : IsUnit (biquatInv x) :=
  isUnit_biquatInv_iff.mpr hx

/-- Double inversion `biquatInv (biquatInv x) = x` for invertible biquaternions. -/
theorem biquatInv_biquatInv {x : ℍ[ℂ]} (hx : IsUnit x) : biquatInv (biquatInv x) = x := by
  obtain ⟨u, rfl⟩ := hx; simp [biquatInv_def]

/-- Compatibility of `biquatInv` with complex scalar coercion `ℂ → ℍ[ℂ]` for all `z : ℂ`. -/
@[simp, grind =] theorem biquatInv_coe_complex (z : ℂ) :
    biquatInv (z : ℍ[ℂ]) = ((z⁻¹ : ℂ) : ℍ[ℂ]) := by
  rw [biquatInv_eq_normSq_inv_smul_star, Quaternion.normSq_coe, Quaternion.star_coe,
    Quaternion.smul_coe]
  congr 1
  by_cases hz : z = 0 <;> [simp [hz]; field_simp [hz]]

/-- Compatibility of `biquatInv` with real quaternion embedding `Quaternion.toComplex`. -/
@[simp, grind =] theorem biquatInv_toComplex (q : ℍ[ℝ]) :
    biquatInv (Quaternion.toComplex q) = Quaternion.toComplex q⁻¹ := by
  ext <;> simp [biquatInv_eq_normSq_inv_smul_star, Quaternion.inv_def]

/-- Order-reversing multiplicativity `biquatInv (p * q) = biquatInv q * biquatInv p`. -/
theorem biquatInv_mul_rev (p q : ℍ[ℂ]) : biquatInv (p * q) = biquatInv q * biquatInv p := by
  rw [biquatInv_eq_normSq_inv_smul_star, biquatInv_eq_normSq_inv_smul_star,
    biquatInv_eq_normSq_inv_smul_star, map_mul, star_mul, mul_inv, mul_comm (p.normSq)⁻¹,
    smul_mul_smul_comm]

/-- If `p` and `q` commute in `ℍ[ℂ]`, then `biquatInv p` and `q` commute. -/
theorem Commute.biquatInv_left {p q : ℍ[ℂ]} (hc : Commute p q) : Commute (biquatInv p) q := by
  rw [biquatInv_eq_normSq_inv_smul_star, Quaternion.star_eq_two_re_sub]
  exact ((commute_coe_complex (2 * p.re) q).sub_left hc).smul_left (p.normSq)⁻¹

/-- If `p` and `q` commute in `ℍ[ℂ]`, then `p` and `biquatInv q` commute. -/
theorem Commute.biquatInv_right {p q : ℍ[ℂ]} (hc : Commute p q) : Commute p (biquatInv q) :=
  (Commute.biquatInv_left hc.symm).symm

/-- For commuting biquaternions `p, q : ℍ[ℂ]`, `biquatInv (p * q) = biquatInv p * biquatInv q`. -/
theorem biquatInv_mul_rev_of_commute {p q : ℍ[ℂ]} (hc : Commute p q) :
    biquatInv (p * q) = biquatInv p * biquatInv q := by
  rw [biquatInv_mul_rev, (Commute.biquatInv_right (Commute.biquatInv_left hc)).eq]

/-- Power compatibility `biquatInv (x ^ n) = biquatInv x ^ n` for all `x : ℍ[ℂ]` and `n : ℕ`. -/
@[simp, grind =] theorem biquatInv_pow (x : ℍ[ℂ]) (n : ℕ) :
    biquatInv (x ^ n) = biquatInv x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, biquatInv_mul_rev, ih, pow_succ']

/-- Gürlebeck's real-valued multiplicative pseudomodulus `√‖x.normSq‖` on `ℍ[ℂ]`. -/
noncomputable def gurlebeckModulus (x : ℍ[ℂ]) : ℝ := Real.sqrt ‖x.normSq‖
/-- Defining formula `gurlebeckModulus x = Real.sqrt ‖x.normSq‖`. -/
theorem gurlebeckModulus_def (x : ℍ[ℂ]) : gurlebeckModulus x = Real.sqrt ‖x.normSq‖ := by rfl
/-- Nonnegativity of `gurlebeckModulus`. -/
theorem gurlebeckModulus_nonneg (x : ℍ[ℂ]) : 0 ≤ gurlebeckModulus x := Real.sqrt_nonneg ‖x.normSq‖
/-- Square identity `gurlebeckModulus x ^ 2 = ‖x.normSq‖`. -/
theorem gurlebeckModulus_sq (x : ℍ[ℂ]) : gurlebeckModulus x ^ 2 = ‖x.normSq‖ :=
  Real.sq_sqrt (norm_nonneg x.normSq)

/-- Fourth-power identity `gurlebeckModulus x ^ 4 = ‖x.normSq‖ ^ 2`. -/
theorem gurlebeckModulus_pow_four (x : ℍ[ℂ]) : gurlebeckModulus x ^ 4 = ‖x.normSq‖ ^ 2 := by
  rw [show gurlebeckModulus x ^ 4 = (gurlebeckModulus x ^ 2) ^ 2 by ring, gurlebeckModulus_sq]

/-- `gurlebeckModulus` of `0` is `0`. -/
@[simp, grind =] theorem gurlebeckModulus_zero : gurlebeckModulus 0 = 0 := by
  simp [gurlebeckModulus_def]
/-- `gurlebeckModulus` of `1` is `1`. -/
@[simp, grind =] theorem gurlebeckModulus_one : gurlebeckModulus 1 = 1 := by
  simp [gurlebeckModulus_def]
/-- `gurlebeckModulus` is invariant under negation. -/
@[simp, grind =] theorem gurlebeckModulus_neg (x : ℍ[ℂ]) :
    gurlebeckModulus (-x) = gurlebeckModulus x := by simp [gurlebeckModulus_def]
/-- `gurlebeckModulus` is invariant under quaternion conjugation `star`. -/
@[simp, grind =] theorem gurlebeckModulus_star (x : ℍ[ℂ]) :
    gurlebeckModulus (star x) = gurlebeckModulus x := by simp [gurlebeckModulus_def]

/-- Exact multiplicativity `gurlebeckModulus (x * y) = gurlebeckModulus x * gurlebeckModulus y`. -/
theorem gurlebeckModulus_mul (x y : ℍ[ℂ]) :
    gurlebeckModulus (x * y) = gurlebeckModulus x * gurlebeckModulus y := by
  rw [gurlebeckModulus_def, gurlebeckModulus_def, gurlebeckModulus_def, map_mul, norm_mul,
    Real.sqrt_mul (norm_nonneg _)]

/-- On embedded complex scalars `(z : ℍ[ℂ])`, `gurlebeckModulus` coincides with `‖z‖`. -/
@[simp, grind =] theorem gurlebeckModulus_coe_complex (z : ℂ) :
    gurlebeckModulus (z : ℍ[ℂ]) = ‖z‖ := by
  rw [gurlebeckModulus_def, Quaternion.normSq_coe, norm_pow, Real.sqrt_sq (norm_nonneg z)]

/-- Complex scalar homogeneity of `gurlebeckModulus`. -/
theorem gurlebeckModulus_smul (z : ℂ) (x : ℍ[ℂ]) :
    gurlebeckModulus (z • x) = ‖z‖ * gurlebeckModulus x := by
  rw [← Quaternion.coe_mul_eq_smul, gurlebeckModulus_mul, gurlebeckModulus_coe_complex]

/-- On embedded real quaternions `Quaternion.toComplex q`, `gurlebeckModulus` equals `‖q‖`. -/
@[simp, grind =] theorem gurlebeckModulus_toComplex (q : ℍ[ℝ]) :
    gurlebeckModulus (Quaternion.toComplex q) = ‖q‖ := by
  rw [gurlebeckModulus_def, Quaternion.normSq_toComplex, Complex.norm_real,
    Real.norm_of_nonneg Quaternion.normSq_nonneg, Quaternion.normSq_eq_norm_mul_self, ← sq,
    Real.sqrt_sq (norm_nonneg q)]

/-- A biquaternion `x : ℍ[ℂ]` is a unit if and only if `0 < gurlebeckModulus x`. -/
theorem isUnit_iff_gurlebeckModulus_pos {x : ℍ[ℂ]} : IsUnit x ↔ 0 < gurlebeckModulus x := by
  rw [Quaternion.isUnit_iff_normSq_ne_zero, ← norm_pos_iff, ← Real.sqrt_pos,
    ← gurlebeckModulus_def]

/-- Inversion compatibility `gurlebeckModulus (biquatInv x) = (gurlebeckModulus x)⁻¹`. -/
@[simp, grind =] theorem gurlebeckModulus_biquatInv (x : ℍ[ℂ]) :
    gurlebeckModulus (biquatInv x) = (gurlebeckModulus x)⁻¹ := by
  rw [gurlebeckModulus_def, gurlebeckModulus_def, normSq_biquatInv, norm_inv, Real.sqrt_inv]

/-! ### 2. Canonical Unital Complex Banach-Algebra Structure on `ℍ[ℂ]` -/

/-- Explicit `ℂ`-algebra isomorphism `ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` extending the Pauli-type
quaternion matrix embedding `Quaternion.toComplexMatrix` from `ℍ[ℝ]` to `ℍ[ℂ]`. -/
noncomputable def biquatEquivMatrix : ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => q.re + Complex.I * q.imI
      | ⟨0, _⟩, ⟨1, _⟩ => q.imJ + Complex.I * q.imK
      | ⟨1, _⟩, ⟨0, _⟩ => -q.imJ + Complex.I * q.imK
      | ⟨1, _⟩, ⟨1, _⟩ => q.re - Complex.I * q.imI
  invFun M :=
    (2⁻¹ : ℂ) • ⟨M 0 0 + M 1 1, -Complex.I * (M 0 0 - M 1 1),
      M 0 1 - M 1 0, -Complex.I * (M 0 1 + M 1 0)⟩
  left_inv q := by ext <;> apply Complex.ext <;> simp <;> ring
  right_inv M := by
    ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp <;> ring)
  map_mul' p q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.add_apply]; ring)
  commutes' z := by ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- `(0, 0)` entry of `biquatEquivMatrix q`. -/
@[simp, grind =] theorem biquatEquivMatrix_apply_zero_zero (q : ℍ[ℂ]) :
    biquatEquivMatrix q 0 0 = q.re + Complex.I * q.imI := by rfl
/-- `(0, 1)` entry of `biquatEquivMatrix q`. -/
@[simp, grind =] theorem biquatEquivMatrix_apply_zero_one (q : ℍ[ℂ]) :
    biquatEquivMatrix q 0 1 = q.imJ + Complex.I * q.imK := by rfl
/-- `(1, 0)` entry of `biquatEquivMatrix q`. -/
@[simp, grind =] theorem biquatEquivMatrix_apply_one_zero (q : ℍ[ℂ]) :
    biquatEquivMatrix q 1 0 = -q.imJ + Complex.I * q.imK := by rfl
/-- `(1, 1)` entry of `biquatEquivMatrix q`. -/
@[simp, grind =] theorem biquatEquivMatrix_apply_one_one (q : ℍ[ℂ]) :
    biquatEquivMatrix q 1 1 = q.re - Complex.I * q.imI := by rfl

/-- Explicit inverse formula for `biquatEquivMatrix.symm` on `M : Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem biquatEquivMatrix_symm_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    biquatEquivMatrix.symm M =
      (2⁻¹ : ℂ) • ⟨M 0 0 + M 1 1, -Complex.I * (M 0 0 - M 1 1),
        M 0 1 - M 1 0, -Complex.I * (M 0 1 + M 1 0)⟩ := by rfl

/-- Restricting `biquatEquivMatrix` along `Quaternion.toComplex` recovers
`Quaternion.toComplexMatrix` on `ℍ[ℝ]`. -/
theorem biquatEquivMatrix_toComplex (q : ℍ[ℝ]) :
    biquatEquivMatrix (Quaternion.toComplex q) = Quaternion.toComplexMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Quaternion.toComplexMatrix_apply, mul_comm]

/-- The determinant of `biquatEquivMatrix q` equals the complex quadratic semi-norm `q.normSq`. -/
@[grind =] theorem det_biquatEquivMatrix (q : ℍ[ℂ]) :
    (biquatEquivMatrix q).det = q.normSq := by
  apply Complex.ext <;> simp [Matrix.det_fin_two, Quaternion.normSq_def', sq] <;> ring

/-- Canonical `L²`-operator norm on `ℍ[ℂ]` induced via `biquatEquivMatrix`. -/
noncomputable scoped instance instNormBiquat : Norm ℍ[ℂ] where
  norm q := ‖biquatEquivMatrix q‖

/-- Normed-space core axioms for `ℍ[ℂ]` under the `L²` operator norm of `biquatEquivMatrix`. -/
theorem biquatNormCore : NormedSpace.Core ℂ ℍ[ℂ] where
  norm_nonneg q := norm_nonneg (biquatEquivMatrix q)
  norm_smul c q := by
    change ‖biquatEquivMatrix (c • q)‖ = ‖c‖ * ‖biquatEquivMatrix q‖; rw [map_smul, norm_smul]
  norm_triangle p q := by
    change ‖biquatEquivMatrix (p + q)‖ ≤ ‖biquatEquivMatrix p‖ + ‖biquatEquivMatrix q‖
    rw [map_add]; exact norm_add_le _ _
  norm_eq_zero_iff q := by
    change ‖biquatEquivMatrix q‖ = 0 ↔ q = 0
    rw [norm_eq_zero, map_eq_zero_iff biquatEquivMatrix biquatEquivMatrix.injective]

/-- Scoped `NormedAddCommGroup` structure on `ℍ[ℂ]` extending Mathlib's `AddCommGroup ℍ[ℂ]`. -/
noncomputable scoped instance instNormedAddCommGroupBiquat : NormedAddCommGroup ℍ[ℂ] :=
  NormedAddCommGroup.ofCore biquatNormCore

/-- Scoped `NormedRing` structure on `ℍ[ℂ]` induced by the `L²` operator norm on `M₂(ℂ)`. -/
noncomputable scoped instance instNormedRingBiquat : NormedRing ℍ[ℂ] where
  __ := (inferInstance : Ring ℍ[ℂ])
  __ := instNormedAddCommGroupBiquat.toMetricSpace
  norm := instNormBiquat.norm
  dist_eq := by exact instNormedAddCommGroupBiquat.dist_eq
  norm_mul_le := by
    intro p q
    change ‖biquatEquivMatrix (p * q)‖ ≤ ‖biquatEquivMatrix p‖ * ‖biquatEquivMatrix q‖
    rw [map_mul]; exact norm_mul_le _ _

/-- Scoped `NormOneClass` structure on `ℍ[ℂ]`. -/
scoped instance instNormOneClassBiquat : NormOneClass ℍ[ℂ] where
  norm_one := by change ‖biquatEquivMatrix 1‖ = 1; rw [map_one, norm_one]

/-- Scoped `NormedAlgebra ℂ ℍ[ℂ]` structure extending Mathlib's `Algebra ℂ ℍ[ℂ]`. -/
noncomputable scoped instance instNormedAlgebraComplexBiquat : NormedAlgebra ℂ ℍ[ℂ] where
  __ := (inferInstance : Algebra ℂ ℍ[ℂ])
  norm_smul_le := by exact fun c q ↦ (biquatNormCore.norm_smul c q).le

/-- Scoped `NormedAlgebra ℝ ℍ[ℂ]` structure extending Mathlib's `Algebra ℝ ℍ[ℂ]`. -/
noncomputable scoped instance instNormedAlgebraRealBiquat : NormedAlgebra ℝ ℍ[ℂ] where
  __ := (inferInstance : Algebra ℝ ℍ[ℂ])
  norm_smul_le := by
    intro r q; rw [← IsScalarTower.algebraMap_smul ℂ r q, norm_smul, norm_algebraMap']

/-- Scoped `NormedAlgebra ℚ ℍ[ℂ]` structure extending Mathlib's `Algebra ℚ ℍ[ℂ]`. -/
noncomputable scoped instance instNormedAlgebraRatBiquat : NormedAlgebra ℚ ℍ[ℂ] where
  __ := (inferInstance : Algebra ℚ ℍ[ℂ])
  norm_smul_le := by
    intro r q; rw [← IsScalarTower.algebraMap_smul ℂ r q, norm_smul, norm_algebraMap']

/-- Bundled `ℂ`-linear isometric equivalence `ℍ[ℂ] ≃ₗᵢ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def biquatLinearIsometryEquivMatrix : ℍ[ℂ] ≃ₗᵢ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  { biquatEquivMatrix.toLinearEquiv with norm_map' := by intro _; rfl }

/-- `biquatLinearIsometryEquivMatrix` agrees with `biquatEquivMatrix` on elements. -/
@[simp, grind =] theorem biquatLinearIsometryEquivMatrix_apply (q : ℍ[ℂ]) :
    biquatLinearIsometryEquivMatrix q = biquatEquivMatrix q := by rfl
/-- `biquatLinearIsometryEquivMatrix.symm` agrees with `biquatEquivMatrix.symm` on matrices. -/
@[simp, grind =] theorem biquatLinearIsometryEquivMatrix_symm_apply
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    biquatLinearIsometryEquivMatrix.symm M = biquatEquivMatrix.symm M := by rfl

/-- Completeness of `ℍ[ℂ]` under the canonical Banach-algebra norm. -/
scoped instance instCompleteSpaceBiquat : CompleteSpace ℍ[ℂ] := by
  have h : IsUniformEmbedding biquatLinearIsometryEquivMatrix.toLinearEquiv.toEquiv.symm :=
    biquatLinearIsometryEquivMatrix.toContinuousLinearEquiv.symm.isUniformEmbedding
  exact (completeSpace_congr h).mp inferInstance

private theorem addCommGroup_diamond_check :
    (@NormedAddCommGroup.toAddCommGroup ℍ[ℂ] instNormedAddCommGroupBiquat) =
      QuaternionAlgebra.instAddCommGroup := rfl
private theorem normedRing_addCommGroup_diamond_check :
    (@NormedAddCommGroup.toAddCommGroup ℍ[ℂ] NonUnitalNormedRing.toNormedAddCommGroup) =
      QuaternionAlgebra.instAddCommGroup := rfl
private theorem ring_diamond_check :
    (@NormedRing.toRing ℍ[ℂ] instNormedRingBiquat) = QuaternionAlgebra.instRing := rfl
private theorem algebra_complex_diamond_check :
    (@NormedAlgebra.toAlgebra ℂ ℍ[ℂ] _ _ instNormedAlgebraComplexBiquat) =
      QuaternionAlgebra.instAlgebra := rfl
private theorem algebra_real_diamond_check :
    (@NormedAlgebra.toAlgebra ℝ ℍ[ℂ] _ _ instNormedAlgebraRealBiquat) =
      QuaternionAlgebra.instAlgebra := rfl
private theorem algebra_rat_diamond_check :
    (@NormedAlgebra.toAlgebra ℚ ℍ[ℂ] _ _ instNormedAlgebraRatBiquat) =
      QuaternionAlgebra.instAlgebra := rfl

/-- The `L²` operator norm of `biquatEquivMatrix q` equals `‖q‖`. -/
@[simp, grind =] theorem norm_biquatEquivMatrix (q : ℍ[ℂ]) : ‖biquatEquivMatrix q‖ = ‖q‖ := by rfl

/-- The `L²` operator norm of `biquatEquivMatrix.symm M` equals `‖M‖`. -/
@[simp, grind =] theorem norm_biquatEquivMatrix_symm (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖biquatEquivMatrix.symm M‖ = ‖M‖ := by
  change ‖biquatEquivMatrix (biquatEquivMatrix.symm M)‖ = ‖M‖
  rw [biquatEquivMatrix.apply_symm_apply]

/-- Complex scalar coercion `ℂ → ℍ[ℂ]` is an isometry (`‖(z : ℍ[ℂ])‖ = ‖z‖`). -/
@[simp, grind =] theorem norm_coe_complex (z : ℂ) : ‖(z : ℍ[ℂ])‖ = ‖z‖ := norm_algebraMap' ℍ[ℂ] z

/-- Real quaternion embedding `Quaternion.toComplex : ℍ[ℝ] →ₐ[ℝ] ℍ[ℂ]` is an isometry: on `ℍ[ℝ]`,
the Banach-algebra norm on `ℍ[ℂ]` coincides with the Euclidean quaternion norm `‖q‖`. -/
@[simp, grind =] theorem norm_toComplex (q : ℍ[ℝ]) : ‖Quaternion.toComplex q‖ = ‖q‖ := by
  refine (mul_self_inj_of_nonneg (norm_nonneg (Quaternion.toComplex q)) (norm_nonneg q)).mp ?_
  calc
    ‖Quaternion.toComplex q‖ * ‖Quaternion.toComplex q‖
        = ‖Quaternion.toComplexMatrix q‖ * ‖Quaternion.toComplexMatrix q‖ := by
            rw [← norm_biquatEquivMatrix, biquatEquivMatrix_toComplex]
    _ = ‖(Quaternion.toComplexMatrix q)ᴴ * Quaternion.toComplexMatrix q‖ :=
          (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
    _ = ‖Quaternion.toComplexMatrix (star q * q)‖ := by
          change ‖star (Quaternion.toComplexMatrix q) * Quaternion.toComplexMatrix q‖ = _
          rw [← map_star, ← map_mul]
    _ = ‖Quaternion.toComplexMatrix ((q.normSq : ℝ) : ℍ[ℝ])‖ := by rw [Quaternion.star_mul_self]
    _ = ‖(q.normSq : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
          rw [← Quaternion.algebraMap_def, AlgHomClass.commutes Quaternion.toComplexMatrix,
            Algebra.algebraMap_eq_smul_one]
    _ = q.normSq := by
          rw [norm_smul, Real.norm_of_nonneg Quaternion.normSq_nonneg, norm_one, mul_one]
    _ = ‖q‖ * ‖q‖ := Quaternion.normSq_eq_norm_mul_self q

private theorem norm_real_quat_of_normSq_eq_one {u : ℍ[ℝ]} (hu : u.normSq = 1) : ‖u‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self u
  nlinarith [norm_nonneg u]

/-- Unit Banach-algebra norm of `biquatI`. -/
@[simp, grind =] theorem norm_biquatI : ‖biquatI‖ = 1 := by
  rw [← toComplex_basisI_eq_biquatI, norm_toComplex]
  exact norm_real_quat_of_normSq_eq_one (by simp [Quaternion.normSq_def'])
/-- Unit Banach-algebra norm of `biquatJ`. -/
@[simp, grind =] theorem norm_biquatJ : ‖biquatJ‖ = 1 := by
  rw [← toComplex_basisJ_eq_biquatJ, norm_toComplex]
  exact norm_real_quat_of_normSq_eq_one (by simp [Quaternion.normSq_def'])
/-- Unit Banach-algebra norm of `biquatK`. -/
@[simp, grind =] theorem norm_biquatK : ‖biquatK‖ = 1 := by
  rw [← toComplex_basisK_eq_biquatK, norm_toComplex]
  exact norm_real_quat_of_normSq_eq_one (by simp [Quaternion.normSq_def'])

private theorem matrix_col_sq_le_opNorm_sq (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    ‖M 0 j‖ ^ 2 + ‖M 1 j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  let e : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have he : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases j <;> simp [e]
    nlinarith [norm_nonneg e]
  have hmv := M.l2_opNorm_mulVec e
  rw [he, mul_one] at hmv
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg M)).mpr hmv
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa [e, Matrix.mulVec_single_one] using hsq

private theorem matrix_entry_norm_le_opNorm (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖M i j‖ ≤ ‖M‖ := by
  have hcol := matrix_col_sq_le_opNorm_sq M j
  have hsq : ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    fin_cases i <;> (dsimp; nlinarith [sq_nonneg ‖M 0 j‖, sq_nonneg ‖M 1 j‖])
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Hadamard inequality comparing Gürlebeck's multiplicative pseudomodulus with the `L²`
Banach-algebra norm: `gurlebeckModulus x ≤ ‖x‖` for every `x : ℍ[ℂ]`. -/
theorem gurlebeckModulus_le_norm (x : ℍ[ℂ]) : gurlebeckModulus x ≤ ‖x‖ := by
  let M := biquatEquivMatrix x
  have hcol0 := matrix_col_sq_le_opNorm_sq M 0
  have hcol1 := matrix_col_sq_le_opNorm_sq M 1
  have hdet_tri : ‖M.det‖ ≤ ‖M 0 0‖ * ‖M 1 1‖ + ‖M 1 0‖ * ‖M 0 1‖ := by
    rw [Matrix.det_fin_two]
    calc
      ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ ≤ ‖M 0 0 * M 1 1‖ + ‖M 0 1 * M 1 0‖ := norm_sub_le _ _
      _ = ‖M 0 0‖ * ‖M 1 1‖ + ‖M 1 0‖ * ‖M 0 1‖ := by rw [norm_mul, norm_mul, mul_comm ‖M 0 1‖]
  have hsum_sq : (‖M 0 0‖ * ‖M 1 1‖ + ‖M 1 0‖ * ‖M 0 1‖) ^ 2 ≤ (‖M‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (‖M 0 0‖ * ‖M 0 1‖ - ‖M 1 0‖ * ‖M 1 1‖),
      sq_nonneg ‖M 0 0‖, sq_nonneg ‖M 1 0‖, sq_nonneg ‖M 0 1‖, sq_nonneg ‖M 1 1‖]
  have hdet_le : ‖M.det‖ ≤ ‖x‖ ^ 2 :=
    hdet_tri.trans ((sq_le_sq₀ (by positivity) (sq_nonneg ‖x‖)).mp hsum_sq)
  rw [gurlebeckModulus_def, ← det_biquatEquivMatrix x]
  exact (Real.sqrt_le_sqrt hdet_le).trans_eq (Real.sqrt_sq (norm_nonneg x))

private theorem norm_half_sum_entries_le {q : ℍ[ℂ]} {z : ℂ} (i₁ j₁ i₂ j₂ : Fin 2)
    (hz : ‖z‖ ≤ 2⁻¹ * (‖biquatEquivMatrix q i₁ j₁‖ + ‖biquatEquivMatrix q i₂ j₂‖)) :
    ‖z‖ ≤ ‖q‖ := by
  have h1 := matrix_entry_norm_le_opNorm (biquatEquivMatrix q) i₁ j₁
  have h2 := matrix_entry_norm_le_opNorm (biquatEquivMatrix q) i₂ j₂
  rw [norm_biquatEquivMatrix] at h1 h2; linarith

/-- Coordinate bound `‖q.re‖ ≤ ‖q‖` for `q : ℍ[ℂ]`. -/
theorem norm_re_le_norm (q : ℍ[ℂ]) : ‖q.re‖ ≤ ‖q‖ := by
  refine norm_half_sum_entries_le 0 0 1 1 ?_
  have hq : q.re = (2⁻¹ : ℂ) * (biquatEquivMatrix q 0 0 + biquatEquivMatrix q 1 1) := by simp; ring
  rw [hq, norm_mul, norm_inv, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _

/-- Coordinate bound `‖q.imI‖ ≤ ‖q‖` for `q : ℍ[ℂ]`. -/
theorem norm_imI_le_norm (q : ℍ[ℂ]) : ‖q.imI‖ ≤ ‖q‖ := by
  refine norm_half_sum_entries_le 0 0 1 1 ?_
  have hq :
      q.imI = (2⁻¹ : ℂ) * (-Complex.I) * (biquatEquivMatrix q 0 0 - biquatEquivMatrix q 1 1) := by
    simp; ring_nf; rw [Complex.I_sq]; ring
  rw [hq, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, norm_neg, Complex.norm_I, mul_one]
  gcongr; exact norm_sub_le _ _

/-- Coordinate bound `‖q.imJ‖ ≤ ‖q‖` for `q : ℍ[ℂ]`. -/
theorem norm_imJ_le_norm (q : ℍ[ℂ]) : ‖q.imJ‖ ≤ ‖q‖ := by
  refine norm_half_sum_entries_le 0 1 1 0 ?_
  have hq : q.imJ = (2⁻¹ : ℂ) * (biquatEquivMatrix q 0 1 - biquatEquivMatrix q 1 0) := by simp; ring
  rw [hq, norm_mul, norm_inv, Complex.norm_ofNat]; gcongr; exact norm_sub_le _ _

/-- Coordinate bound `‖q.imK‖ ≤ ‖q‖` for `q : ℍ[ℂ]`. -/
theorem norm_imK_le_norm (q : ℍ[ℂ]) : ‖q.imK‖ ≤ ‖q‖ := by
  refine norm_half_sum_entries_le 0 1 1 0 ?_
  have hq :
      q.imK = (2⁻¹ : ℂ) * (-Complex.I) * (biquatEquivMatrix q 0 1 + biquatEquivMatrix q 1 0) := by
    simp; ring_nf; rw [Complex.I_sq]; ring
  rw [hq, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, norm_neg, Complex.norm_I, mul_one]
  gcongr; exact norm_add_le _ _

/-- Upper `ℓ¹`-coordinate bound `‖q‖ ≤ ‖q.re‖ + ‖q.imI‖ + ‖q.imJ‖ + ‖q.imK‖` on `ℍ[ℂ]`. -/
theorem norm_le_add_norm_coords (q : ℍ[ℂ]) :
    ‖q‖ ≤ ‖q.re‖ + ‖q.imI‖ + ‖q.imJ‖ + ‖q.imK‖ := by
  conv_lhs => rw [eq_re_add_imI_add_imJ_add_imK q]
  calc
    ‖(q.re : ℍ[ℂ]) + q.imI • biquatI + q.imJ • biquatJ + q.imK • biquatK‖
        ≤ ‖(q.re : ℍ[ℂ]) + q.imI • biquatI + q.imJ • biquatJ‖ + ‖q.imK • biquatK‖ :=
          norm_add_le _ _
    _ ≤ ‖(q.re : ℍ[ℂ]) + q.imI • biquatI‖ + ‖q.imJ • biquatJ‖ + ‖q.imK • biquatK‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ ‖(q.re : ℍ[ℂ])‖ + ‖q.imI • biquatI‖ + ‖q.imJ • biquatJ‖ + ‖q.imK • biquatK‖ := by
          gcongr; exact norm_add_le _ _
    _ = ‖q.re‖ + ‖q.imI‖ + ‖q.imJ‖ + ‖q.imK‖ := by
          rw [norm_coe_complex, norm_smul, norm_smul, norm_smul, norm_biquatI, norm_biquatJ,
            norm_biquatK, mul_one, mul_one, mul_one]

/-- Continuity of the scalar-part projection `q ↦ q.re` on `ℍ[ℂ]`. -/
@[continuity, fun_prop] theorem continuous_re_biquat : Continuous fun q : ℍ[ℂ] ↦ q.re :=
  ((QuaternionAlgebra.reₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ).mkContinuous 1 fun q ↦ by
    rw [one_mul]; exact norm_re_le_norm q).continuous
/-- Continuity of the `imI`-coordinate projection `q ↦ q.imI` on `ℍ[ℂ]`. -/
@[continuity, fun_prop] theorem continuous_imI_biquat : Continuous fun q : ℍ[ℂ] ↦ q.imI :=
  ((QuaternionAlgebra.imIₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ).mkContinuous 1 fun q ↦ by
    rw [one_mul]; exact norm_imI_le_norm q).continuous
/-- Continuity of the `imJ`-coordinate projection `q ↦ q.imJ` on `ℍ[ℂ]`. -/
@[continuity, fun_prop] theorem continuous_imJ_biquat : Continuous fun q : ℍ[ℂ] ↦ q.imJ :=
  ((QuaternionAlgebra.imJₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ).mkContinuous 1 fun q ↦ by
    rw [one_mul]; exact norm_imJ_le_norm q).continuous
/-- Continuity of the `imK`-coordinate projection `q ↦ q.imK` on `ℍ[ℂ]`. -/
@[continuity, fun_prop] theorem continuous_imK_biquat : Continuous fun q : ℍ[ℂ] ↦ q.imK :=
  ((QuaternionAlgebra.imKₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ).mkContinuous 1 fun q ↦ by
    rw [one_mul]; exact norm_imK_le_norm q).continuous
/-- Continuity of complex scalar coercion `ℂ → ℍ[ℂ]`. -/
@[continuity, fun_prop] theorem continuous_coe_complex : Continuous (Quaternion.coe : ℂ → ℍ[ℂ]) :=
  continuous_algebraMap ℂ ℍ[ℂ]

/-! ### 3. Sequence Convergence, Coordinatewise Series, and Pseudomodulus Counterexamples -/

/-- Epsilon-`N` characterization of biquaternion sequence convergence `Tendsto f atTop (𝓝 L)`. -/
theorem tendsto_biquat_iff_norm (f : ℕ → ℍ[ℂ]) (L : ℍ[ℂ]) :
    Tendsto f atTop (𝓝 L) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ‖f n - L‖ < ε := by
  simp_rw [Metric.tendsto_atTop, dist_eq_norm]

/-- Uniqueness of sequence limits in `ℍ[ℂ]`. -/
theorem tendsto_biquat_unique {f : ℕ → ℍ[ℂ]} {L₁ L₂ : ℍ[ℂ]}
    (h₁ : Tendsto f atTop (𝓝 L₁)) (h₂ : Tendsto f atTop (𝓝 L₂)) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A sequence in `ℍ[ℂ]` converges to `L` if and only if its four complex coordinate sequences
converge to `L.re`, `L.imI`, `L.imJ`, and `L.imK`. -/
theorem tendsto_biquat_iff_coords (f : ℕ → ℍ[ℂ]) (L : ℍ[ℂ]) :
    Tendsto f atTop (𝓝 L) ↔
      Tendsto (fun n ↦ (f n).re) atTop (𝓝 L.re) ∧
        Tendsto (fun n ↦ (f n).imI) atTop (𝓝 L.imI) ∧
        Tendsto (fun n ↦ (f n).imJ) atTop (𝓝 L.imJ) ∧
        Tendsto (fun n ↦ (f n).imK) atTop (𝓝 L.imK) := by
  refine ⟨fun h ↦ ⟨(continuous_re_biquat.tendsto L).comp h,
    (continuous_imI_biquat.tendsto L).comp h, (continuous_imJ_biquat.tendsto L).comp h,
    (continuous_imK_biquat.tendsto L).comp h⟩, ?_⟩
  rintro ⟨hre, himI, himJ, himK⟩
  have hsum :
      Tendsto
        (fun n ↦
          ((f n).re : ℍ[ℂ]) + (f n).imI • biquatI + (f n).imJ • biquatJ + (f n).imK • biquatK)
        atTop (𝓝 ((L.re : ℍ[ℂ]) + L.imI • biquatI + L.imJ • biquatJ + L.imK • biquatK)) :=
    ((((continuous_coe_complex.tendsto L.re).comp hre).add (himI.smul_const biquatI)).add
      (himJ.smul_const biquatJ)).add (himK.smul_const biquatK)
  simpa only [← eq_re_add_imI_add_imJ_add_imK] using hsum

/-- Partial sums `∑ n ∈ Finset.range N, f n` converge to `S` in `ℍ[ℂ]` if and only if the four
complex coordinate partial sums converge to `S.re`, `S.imI`, `S.imJ`, and `S.imK`. -/
theorem tendsto_sum_range_biquat_iff (f : ℕ → ℍ[ℂ]) (S : ℍ[ℂ]) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 S) ↔
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (f n).re) atTop (𝓝 S.re) ∧
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (f n).imI) atTop (𝓝 S.imI) ∧
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (f n).imJ) atTop (𝓝 S.imJ) ∧
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (f n).imK) atTop (𝓝 S.imK) := by
  have hre (N : ℕ) : (∑ n ∈ Finset.range N, f n).re = ∑ n ∈ Finset.range N, (f n).re :=
    map_sum (QuaternionAlgebra.reₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ) f (Finset.range N)
  have himI (N : ℕ) : (∑ n ∈ Finset.range N, f n).imI = ∑ n ∈ Finset.range N, (f n).imI :=
    map_sum (QuaternionAlgebra.imIₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ) f (Finset.range N)
  have himJ (N : ℕ) : (∑ n ∈ Finset.range N, f n).imJ = ∑ n ∈ Finset.range N, (f n).imJ :=
    map_sum (QuaternionAlgebra.imJₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ) f (Finset.range N)
  have himK (N : ℕ) : (∑ n ∈ Finset.range N, f n).imK = ∑ n ∈ Finset.range N, (f n).imK :=
    map_sum (QuaternionAlgebra.imKₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ) f (Finset.range N)
  rw [tendsto_biquat_iff_coords]; simp_rw [hre, himI, himJ, himK]

/-- Coordinatewise characterization of summability with sum `S` in `ℍ[ℂ]`: `HasSum f S` holds if
and only if each of the four complex coordinate series sums to the corresponding coordinate of `S`.
-/
theorem hasSum_biquat_iff (f : ℕ → ℍ[ℂ]) (S : ℍ[ℂ]) :
    HasSum f S ↔
      HasSum (fun n ↦ (f n).re) S.re ∧ HasSum (fun n ↦ (f n).imI) S.imI ∧
        HasSum (fun n ↦ (f n).imJ) S.imJ ∧ HasSum (fun n ↦ (f n).imK) S.imK := by
  refine ⟨fun h ↦
    ⟨h.map (QuaternionAlgebra.reₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ) continuous_re_biquat,
      h.map (QuaternionAlgebra.imIₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ) continuous_imI_biquat,
      h.map (QuaternionAlgebra.imJₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ) continuous_imJ_biquat,
      h.map (QuaternionAlgebra.imKₗ (-1 : ℂ) 0 (-1) : ℍ[ℂ] →ₗ[ℂ] ℂ) continuous_imK_biquat⟩, ?_⟩
  rintro ⟨hre, himI, himJ, himK⟩
  have hcoe : HasSum (fun n ↦ ((f n).re : ℍ[ℂ])) (S.re : ℍ[ℂ]) :=
    hre.map (algebraMap ℂ ℍ[ℂ]) (continuous_algebraMap ℂ ℍ[ℂ])
  simpa only [← eq_re_add_imI_add_imJ_add_imK] using
    ((hcoe.add (himI.smul_const biquatI)).add (himJ.smul_const biquatJ)).add
      (himK.smul_const biquatK)

/-- A biquaternion series `f : ℕ → ℍ[ℂ]` is summable if and only if all four complex coordinate
series are summable. -/
theorem summable_biquat_iff (f : ℕ → ℍ[ℂ]) :
    Summable f ↔
      Summable (fun n ↦ (f n).re) ∧ Summable (fun n ↦ (f n).imI) ∧
        Summable (fun n ↦ (f n).imJ) ∧ Summable (fun n ↦ (f n).imK) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨hre, himI, himJ, himK⟩ ↦
    ⟨⟨∑' n, (f n).re, ∑' n, (f n).imI, ∑' n, (f n).imJ, ∑' n, (f n).imK⟩,
      (hasSum_biquat_iff f _).mpr ⟨hre.hasSum, himI.hasSum, himJ.hasSum, himK.hasSum⟩⟩⟩
  obtain ⟨hre, himI, himJ, himK⟩ := (hasSum_biquat_iff f S).mp hS
  exact ⟨hre.summable, himI.summable, himJ.summable, himK.summable⟩

/-- Coordinate decomposition of `∑' n, f n` for any summable biquaternion series `f`. -/
theorem tsum_biquat_eq {f : ℕ → ℍ[ℂ]} (hf : Summable f) :
    ∑' n, f n =
      ((∑' n, (f n).re : ℂ) : ℍ[ℂ]) + (∑' n, (f n).imI) • biquatI +
        (∑' n, (f n).imJ) • biquatJ + (∑' n, (f n).imK) • biquatK := by
  obtain ⟨hre, himI, himJ, himK⟩ := (hasSum_biquat_iff f (∑' n, f n)).mp hf.hasSum
  rw [hre.tsum_eq, himI.tsum_eq, himJ.tsum_eq, himK.tsum_eq, ← eq_re_add_imI_add_imJ_add_imK]

/-- Nonzero null biquaternion witness showing `gurlebeckModulus` is not positive-definite:
`1 + Complex.I • biquatK ≠ 0` whereas `gurlebeckModulus (1 + Complex.I • biquatK) = 0`. -/
theorem gurlebeckModulus_null_ne_zero :
    1 + Complex.I • biquatK ≠ 0 ∧ gurlebeckModulus (1 + Complex.I • biquatK) = 0 := by
  refine ⟨fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg QuaternionAlgebra.re h), ?_⟩
  have hns : (1 + Complex.I • biquatK).normSq = 0 := by simp [Quaternion.normSq_def', sq]
  rw [gurlebeckModulus_def, hns, norm_zero, Real.sqrt_zero]

/-- Explicit counterexample to the triangle inequality for `gurlebeckModulus`:
`gurlebeckModulus ((1 + I • k) + (1 - I • k)) = 2 > 0`. -/
theorem gurlebeckModulus_triangle_counterexample :
    gurlebeckModulus ((1 + Complex.I • biquatK) + (1 - Complex.I • biquatK)) >
      gurlebeckModulus (1 + Complex.I • biquatK) + gurlebeckModulus (1 - Complex.I • biquatK) := by
  have h2 : gurlebeckModulus (1 - Complex.I • biquatK) = 0 := by
    have hns : (1 - Complex.I • biquatK).normSq = 0 := by simp [Quaternion.normSq_def', sq]
    rw [gurlebeckModulus_def, hns, norm_zero, Real.sqrt_zero]
  have hsum : (1 + Complex.I • biquatK) + (1 - Complex.I • biquatK) = ((2 : ℂ) : ℍ[ℂ]) := by
    ext <;> simp; norm_num
  rw [hsum, gurlebeckModulus_coe_complex, Complex.norm_ofNat, gurlebeckModulus_null_ne_zero.2, h2]
  norm_num

/-- Non-uniqueness of sequence limits when convergence is defined via `gurlebeckModulus`: the
constant zero sequence satisfies the `gurlebeckModulus` epsilon-`N` condition for both `L = 0` and
`L = 1 + Complex.I • biquatK ≠ 0`. -/
theorem gurlebeckModulus_limit_nonunique :
    (0 : ℍ[ℂ]) ≠ 1 + Complex.I • biquatK ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, gurlebeckModulus ((0 : ℍ[ℂ]) - 0) < ε) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        gurlebeckModulus ((0 : ℍ[ℂ]) - (1 + Complex.I • biquatK)) < ε) := by
  refine ⟨gurlebeckModulus_null_ne_zero.1.symm, fun ε hε ↦ ⟨0, fun _ _ ↦ by simpa using hε⟩,
    fun ε hε ↦ ⟨0, fun _ _ ↦ ?_⟩⟩
  rw [zero_sub, gurlebeckModulus_neg, gurlebeckModulus_null_ne_zero.2]; exact hε

/-! ### 4. Geometric Series, Biquaternion Z Transform, and Elementary Convergence Regions -/

/-- For any `y : ℍ[ℂ]` with Banach-algebra norm `‖y‖ < 1`, `1 - y` is a two-sided unit in `ℍ[ℂ]`. -/
theorem isUnit_one_sub_of_norm_lt_one {y : ℍ[ℂ]} (hy : ‖y‖ < 1) : IsUnit (1 - y) :=
  _root_.isUnit_one_sub_of_norm_lt_one hy

/-- Finite geometric partial-sum formula in `ℍ[ℂ]` whenever `1 - y` is invertible. -/
theorem geom_sum_biquat_eq {y : ℍ[ℂ]} (hy : IsUnit (1 - y)) (N : ℕ) :
    ∑ n ∈ Finset.range N, y ^ n = biquatInv (1 - y) * (1 - y ^ N) := by
  calc
    ∑ n ∈ Finset.range N, y ^ n
        = (biquatInv (1 - y) * (1 - y)) * ∑ n ∈ Finset.range N, y ^ n := by
            rw [biquatInv_mul hy, one_mul]
    _ = biquatInv (1 - y) * (1 - y ^ N) := by rw [mul_assoc, mul_neg_geom_sum]

/-- Convergent biquaternion geometric series: for `‖y‖ < 1`, `∑' n, y ^ n` sums to
`biquatInv (1 - y)`. -/
theorem hasSum_geometric_biquat {y : ℍ[ℂ]} (hy : ‖y‖ < 1) :
    HasSum (fun n : ℕ ↦ y ^ n) (biquatInv (1 - y)) := by
  rw [biquatInv_def]; exact hasSum_geom_series_inverse y hy

/-- Summability of the biquaternion geometric series `fun n : ℕ ↦ y ^ n` when `‖y‖ < 1`. -/
theorem summable_geometric_biquat {y : ℍ[ℂ]} (hy : ‖y‖ < 1) : Summable (fun n : ℕ ↦ y ^ n) :=
  (hasSum_geometric_biquat hy).summable

/-- Evaluation `∑' n : ℕ, y ^ n = biquatInv (1 - y)` of the geometric series for `‖y‖ < 1`. -/
theorem tsum_geometric_biquat {y : ℍ[ℂ]} (hy : ‖y‖ < 1) : ∑' n : ℕ, y ^ n = biquatInv (1 - y) :=
  (hasSum_geometric_biquat hy).tsum_eq

/-- Counterexample to `IsUnit (1 - y)` under `gurlebeckModulus y < 1`: the idempotent null
biquaternion `y = (2⁻¹ : ℂ) • (1 + Complex.I • biquatK)` satisfies `gurlebeckModulus y = 0 < 1`,
yet `1 - y` is a nonzero zero divisor (`¬ IsUnit (1 - y)`). -/
theorem gurlebeckModulus_lt_one_not_isUnit_one_sub :
    let y : ℍ[ℂ] := (2⁻¹ : ℂ) • (1 + Complex.I • biquatK)
    gurlebeckModulus y < 1 ∧ ¬ IsUnit (1 - y) := by
  dsimp only
  refine ⟨by rw [gurlebeckModulus_smul, gurlebeckModulus_null_ne_zero.2, mul_zero]; exact one_pos,
    ?_⟩
  rw [Quaternion.isUnit_iff_normSq_ne_zero, not_not, ← det_biquatEquivMatrix, Matrix.det_fin_two]
  simp [Complex.ext_iff]; norm_num

/-- Counterexample to geometric series summability under `gurlebeckModulus y < 1` even when
`IsUnit (1 - y)` holds: `y = 1 + Complex.I • biquatK` has `gurlebeckModulus y = 0 < 1` and
`IsUnit (1 - y)`, yet `(y ^ (n + 1)).re = 2 ^ n`, so `fun n : ℕ ↦ y ^ n` diverges. -/
theorem gurlebeckModulus_lt_one_not_summable_pow :
    let y : ℍ[ℂ] := 1 + Complex.I • biquatK
    gurlebeckModulus y < 1 ∧ IsUnit (1 - y) ∧ ¬ Summable (fun n : ℕ ↦ y ^ n) := by
  dsimp only
  let y : ℍ[ℂ] := 1 + Complex.I • biquatK
  have hy_sq : y * y = (2 : ℂ) • y := by ext <;> simp [y, Complex.ext_iff] <;> norm_num
  have hy_pow : ∀ n : ℕ, y ^ (n + 1) = ((2 : ℂ) ^ n) • y := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, smul_mul_assoc, hy_sq, smul_smul, ← pow_succ]
  refine ⟨by rw [gurlebeckModulus_null_ne_zero.2]; exact zero_lt_one, ?_, fun hsum ↦ ?_⟩
  · rw [Quaternion.isUnit_iff_normSq_ne_zero]
    have hns : (1 - y).normSq = -1 := by simp [y, Quaternion.normSq_def', sq]
    rw [hns]; exact neg_ne_zero.mpr one_ne_zero
  · have hre := (_root_.summable_nat_add_iff 1).mpr (((summable_biquat_iff _).mp hsum).1)
    have hlt := summable_geometric_iff_norm_lt_one.mp
      (hre.congr fun n ↦ by simp [hy_pow n, y] : Summable fun n : ℕ ↦ (2 : ℂ) ^ n)
    rw [Complex.norm_ofNat] at hlt; linarith

/-- The biquaternion Z transform `𝒳[f](x) = ∑' n : ℕ, f n * (biquatInv x) ^ n` of a unilateral
sequence `f : ℕ → ℍ[ℂ]` evaluated at `x : ℍ[ℂ]`. -/
noncomputable def biquatZTransform (f : ℕ → ℍ[ℂ]) (x : ℍ[ℂ]) : ℍ[ℂ] :=
  ∑' n : ℕ, f n * biquatInv x ^ n

/-- Defining series formula for `biquatZTransform`. -/
theorem biquatZTransform_def (f : ℕ → ℍ[ℂ]) (x : ℍ[ℂ]) :
    biquatZTransform f x = ∑' n : ℕ, f n * biquatInv x ^ n := by rfl

/-- `HasSum` presentation of `biquatZTransform f x` when the defining series is summable. -/
theorem hasSum_biquatZTransform {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (h : Summable fun n : ℕ ↦ f n * biquatInv x ^ n) :
    HasSum (fun n : ℕ ↦ f n * biquatInv x ^ n) (biquatZTransform f x) := h.hasSum

/-- Domain/region-of-convergence predicate for `biquatZTransform f` at `x : ℍ[ℂ]`: `x` is a
two-sided unit in `ℍ[ℂ]` and the Z-transform series `∑' n, f n * biquatInv x ^ n` is summable. -/
def BiquatZConvergesAt (f : ℕ → ℍ[ℂ]) (x : ℍ[ℂ]) : Prop :=
  IsUnit x ∧ Summable fun n : ℕ ↦ f n * biquatInv x ^ n

/-- Defining formula for `BiquatZConvergesAt`. -/
theorem biquatZConvergesAt_def (f : ℕ → ℍ[ℂ]) (x : ℍ[ℂ]) :
    BiquatZConvergesAt f x = (IsUnit x ∧ Summable fun n : ℕ ↦ f n * biquatInv x ^ n) := by rfl
/-- Equivalence unfolding `BiquatZConvergesAt f x`. -/
@[simp, grind =] theorem biquatZConvergesAt_iff {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]} :
    BiquatZConvergesAt f x ↔ IsUnit x ∧ Summable fun n : ℕ ↦ f n * biquatInv x ^ n := by rfl
/-- Invertibility of `x` from `BiquatZConvergesAt f x`. -/
theorem BiquatZConvergesAt.isUnit {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]} (h : BiquatZConvergesAt f x) :
    IsUnit x := h.1
/-- Summability of `fun n ↦ f n * biquatInv x ^ n` from `BiquatZConvergesAt f x`. -/
theorem BiquatZConvergesAt.summable {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]} (h : BiquatZConvergesAt f x) :
    Summable fun n : ℕ ↦ f n * biquatInv x ^ n := h.2
/-- `HasSum` convergence to `biquatZTransform f x` from `BiquatZConvergesAt f x`. -/
theorem BiquatZConvergesAt.hasSum {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]} (h : BiquatZConvergesAt f x) :
    HasSum (fun n : ℕ ↦ f n * biquatInv x ^ n) (biquatZTransform f x) := h.2.hasSum

/-- Z transform of the constant-one sequence `fun _ ↦ 1` at `x : ℍ[ℂ]` in the exterior convergence
domain `IsUnit x` and `‖biquatInv x‖ < 1`: `𝒳[1](x) = biquatInv (1 - biquatInv x)`. -/
theorem biquatZTransform_const_one {x : ℍ[ℂ]} (hx : IsUnit x) (hroc : ‖biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun _ ↦ 1) x ∧
      biquatZTransform (fun _ ↦ 1) x = biquatInv (1 - biquatInv x) :=
  ⟨⟨hx, by simpa only [one_mul] using summable_geometric_biquat hroc⟩,
    by simpa only [biquatZTransform_def, one_mul] using tsum_geometric_biquat hroc⟩

/-- Real-quaternion specialization of the constant-one Z transform: for `q : ℍ[ℝ]` with `1 < ‖q‖`,
`Quaternion.toComplex q` satisfies `BiquatZConvergesAt (fun _ ↦ 1)` with value
`biquatInv (1 - biquatInv (Quaternion.toComplex q))`. -/
theorem biquatZTransform_const_one_toComplex {q : ℍ[ℝ]} (hq : 1 < ‖q‖) :
    BiquatZConvergesAt (fun _ ↦ 1) (Quaternion.toComplex q) ∧
      biquatZTransform (fun _ ↦ 1) (Quaternion.toComplex q) =
        biquatInv (1 - biquatInv (Quaternion.toComplex q)) := by
  refine biquatZTransform_const_one ?_ ?_
  · rw [isUnit_iff_gurlebeckModulus_pos, gurlebeckModulus_toComplex]; exact zero_lt_one.trans hq
  · rw [biquatInv_toComplex, norm_toComplex, norm_inv]; exact inv_lt_one_of_one_lt₀ hq

/-- Explicit witness `x = (9/4 : ℝ) - ((7/4 : ℝ) * I) • biquatI` (with matrix `diag(4, 1/2)`)
showing that `1 < gurlebeckModulus x`, `1 < ‖x‖`, and `IsUnit x` do not imply convergence of
`𝒳[1](x) = ∑' n, biquatInv x ^ n` in `ℍ[ℂ]`. -/
theorem const_one_roc_counterexample :
    let x : ℍ[ℂ] := (((9 / 4 : ℝ) : ℂ) : ℍ[ℂ]) - (((7 / 4 : ℝ) : ℂ) * Complex.I) • biquatI
    1 < gurlebeckModulus x ∧ 1 < ‖x‖ ∧ IsUnit x ∧
      ¬ Summable (fun n : ℕ ↦ biquatInv x ^ n) ∧ ¬ BiquatZConvergesAt (fun _ ↦ 1) x := by
  dsimp only
  let x : ℍ[ℂ] := (((9 / 4 : ℝ) : ℂ) : ℍ[ℂ]) - (((7 / 4 : ℝ) : ℂ) * Complex.I) • biquatI
  have hx_ns : x.normSq = 2 := by
    rw [← det_biquatEquivMatrix, Matrix.det_fin_two]; simp [x, Complex.ext_iff]; norm_num
  have hg : 1 < gurlebeckModulus x := by
    rw [gurlebeckModulus_def, hx_ns, Complex.norm_ofNat]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hnorm : 1 < ‖x‖ := hg.trans_le (gurlebeckModulus_le_norm x)
  have hunit : IsUnit x := isUnit_iff_gurlebeckModulus_pos.mpr (zero_lt_one.trans hg)
  have hmat_inv : biquatEquivMatrix (biquatInv x) = Matrix.diagonal ![(4⁻¹ : ℂ), (2 : ℂ)] := by
    have hmul : biquatEquivMatrix x * Matrix.diagonal ![(4⁻¹ : ℂ), (2 : ℂ)] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [x, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
    rw [← mul_one (biquatEquivMatrix (biquatInv x)), ← hmul, ← mul_assoc, ← map_mul,
      biquatInv_mul hunit, map_one, one_mul]
  have hnot_sum : ¬ Summable (fun n : ℕ ↦ biquatInv x ^ n) := by
    intro hsum
    have htend := tendsto_zero_iff_norm_tendsto_zero.mp hsum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    have hdiag : ‖biquatInv x ^ N‖ = ‖(fun i : Fin 2 ↦ (![(4⁻¹ : ℂ), (2 : ℂ)] i) ^ N)‖ := by
      rw [← norm_biquatEquivMatrix, map_pow, hmat_inv, Matrix.diagonal_pow,
        Matrix.l2_opNorm_diagonal]; rfl
    have hle := norm_le_pi_norm (fun i : Fin 2 ↦ (![(4⁻¹ : ℂ), (2 : ℂ)] i) ^ N) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, norm_pow, Complex.norm_ofNat] at hle
    linarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (hdiag.symm ▸ hle)]
  exact ⟨hg, hnorm, hunit, hnot_sum, fun hconv ↦ hnot_sum (by simpa only [one_mul] using hconv.2)⟩

/-- Existence of an invertible biquaternion `x : ℍ[ℂ]` with `1 < gurlebeckModulus x` and `1 < ‖x‖`
for which `𝒳[1](x)` fails to converge because `1 < ‖biquatInv x‖`. -/
theorem exists_norm_gt_one_not_biquatZConvergesAt_const_one :
    ∃ x : ℍ[ℂ], 1 < gurlebeckModulus x ∧ 1 < ‖x‖ ∧ IsUnit x ∧
      ¬ Summable (fun n : ℕ ↦ biquatInv x ^ n) ∧ ¬ BiquatZConvergesAt (fun _ ↦ 1) x :=
  ⟨_, const_one_roc_counterexample⟩

/-- Z transform of a right-geometric biquaternion sequence `fun n ↦ p ^ n` evaluated at a complex
scalar `(x : ℍ[ℂ])` with `‖p‖ < ‖x‖`: `𝒳[pⁿ](x) = biquatInv (1 - p * x⁻¹)`. -/
theorem biquatZTransform_geom_complex (p : ℍ[ℂ]) {x : ℂ} (hx : ‖p‖ < ‖x‖) :
    BiquatZConvergesAt (fun n ↦ p ^ n) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ p ^ n) (x : ℍ[ℂ]) =
        biquatInv (1 - p * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  have hx_pos : 0 < ‖x‖ := (norm_nonneg p).trans_lt hx
  have hunit : IsUnit (x : ℍ[ℂ]) := by
    rw [Quaternion.isUnit_iff_normSq_ne_zero, Quaternion.normSq_coe]
    exact pow_ne_zero 2 (norm_pos_iff.mp hx_pos)
  let y : ℍ[ℂ] := p * ((x⁻¹ : ℂ) : ℍ[ℂ])
  have hy_norm : ‖y‖ < 1 := by
    rw [show y = x⁻¹ • p from Quaternion.mul_coe_eq_smul x⁻¹ p, norm_smul, norm_inv,
      inv_mul_lt_iff₀ hx_pos, mul_one]; exact hx
  have hterm (n : ℕ) : p ^ n * biquatInv (x : ℍ[ℂ]) ^ n = y ^ n := by
    rw [biquatInv_coe_complex, ← ((commute_coe_complex x⁻¹ p).symm).mul_pow]
  refine ⟨⟨hunit, (summable_geometric_biquat hy_norm).congr fun n ↦ (hterm n).symm⟩, ?_⟩
  simp_rw [biquatZTransform_def, hterm]; exact tsum_geometric_biquat hy_norm

/-- Z transform of a complex geometric sequence `fun n ↦ (p ^ n : ℍ[ℂ])` evaluated at `x : ℍ[ℂ]`
with `IsUnit x` and `‖p‖ * ‖biquatInv x‖ < 1`: `𝒳[pⁿ](x) = biquatInv (1 - p * biquatInv x)`. -/
theorem biquatZTransform_complex_geom (p : ℂ) {x : ℍ[ℂ]} (hx : IsUnit x)
    (hroc : ‖p‖ * ‖biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n ↦ ((p ^ n : ℂ) : ℍ[ℂ])) x ∧
      biquatZTransform (fun n ↦ ((p ^ n : ℂ) : ℍ[ℂ])) x =
        biquatInv (1 - (p : ℍ[ℂ]) * biquatInv x) := by
  let y : ℍ[ℂ] := (p : ℍ[ℂ]) * biquatInv x
  have hy_norm : ‖y‖ < 1 := by
    rwa [show y = p • biquatInv x from Quaternion.coe_mul_eq_smul p (biquatInv x), norm_smul]
  have hterm (n : ℕ) : ((p ^ n : ℂ) : ℍ[ℂ]) * biquatInv x ^ n = y ^ n := by
    rw [Quaternion.coe_pow, ← (commute_coe_complex p (biquatInv x)).mul_pow]
  refine ⟨⟨hx, (summable_geometric_biquat hy_norm).congr fun n ↦ (hterm n).symm⟩, ?_⟩
  simp_rw [biquatZTransform_def, hterm]; exact tsum_geometric_biquat hy_norm

/-- Real-quaternion specialization of the complex geometric Z transform: for `p : ℂ` and
`q : ℍ[ℝ]` with `‖p‖ < ‖q‖`, `𝒳[pⁿ](q) = biquatInv (1 - p * biquatInv (Quaternion.toComplex q))`. -/
theorem biquatZTransform_complex_geom_toComplex (p : ℂ) {q : ℍ[ℝ]} (hq : ‖p‖ < ‖q‖) :
    BiquatZConvergesAt (fun n ↦ ((p ^ n : ℂ) : ℍ[ℂ])) (Quaternion.toComplex q) ∧
      biquatZTransform (fun n ↦ ((p ^ n : ℂ) : ℍ[ℂ])) (Quaternion.toComplex q) =
        biquatInv (1 - (p : ℍ[ℂ]) * biquatInv (Quaternion.toComplex q)) := by
  have hq_pos : 0 < ‖q‖ := (norm_nonneg p).trans_lt hq
  refine biquatZTransform_complex_geom p ?_ ?_
  · rw [isUnit_iff_gurlebeckModulus_pos, gurlebeckModulus_toComplex]; exact hq_pos
  · rw [biquatInv_toComplex, norm_toComplex, norm_inv, mul_inv_lt_iff₀ hq_pos, one_mul]; exact hq

/-- Classical complex specialization of the biquaternion Z transform: for `p, x : ℂ` with
`‖p‖ < ‖x‖`, `𝒳[pⁿ](x) = ((1 - p * x⁻¹)⁻¹ : ℍ[ℂ])`. -/
theorem biquatZTransform_classical_geom (p : ℂ) {x : ℂ} (hx : ‖p‖ < ‖x‖) :
    BiquatZConvergesAt (fun n ↦ ((p ^ n : ℂ) : ℍ[ℂ])) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ ((p ^ n : ℂ) : ℍ[ℂ])) (x : ℍ[ℂ]) =
        (((1 - p * x⁻¹)⁻¹ : ℂ) : ℍ[ℂ]) := by
  obtain ⟨hconv, hval⟩ := biquatZTransform_geom_complex (p : ℍ[ℂ]) (by rwa [norm_coe_complex])
  have hfn : (fun n : ℕ ↦ (p : ℍ[ℂ]) ^ n) = fun n : ℕ ↦ ((p ^ n : ℂ) : ℍ[ℂ]) :=
    funext fun n ↦ (Quaternion.coe_pow p n).symm
  rw [hfn] at hconv hval
  refine ⟨hconv, hval.trans ?_⟩
  rw [← Quaternion.coe_mul, ← Quaternion.coe_one, ← Quaternion.coe_sub, biquatInv_coe_complex]

end Papers.arxiv_2108_02975
