module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loučka, Petr Vašík, "On
   multi-conditioned conic fitting in Geometric algebra for conics", arXiv:2103.14072,
   https://arxiv.org/abs/2103.14072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Geometric Algebra for Conics (GAC) and Conic Characterizations

This module formalizes the foundational setup of Geometric Algebra for Conics
(`GAC = 𝔾_{5,3}`), the point embedding `C : ℝ² → ℝ^{5,3}`, the IPNS conic
representation and conic matrix, the geometric characterizations of axes-aligned
and origin-centred conics, and the CRA metric submatrices and GAC data matrix
used in the conic fitting optimization problems, all under standard Lean axioms.

## Main Definitions

- `gacMetricMatrix`: the `8 × 8` metric matrix `B` of signature `(5, 3)`.
- `gacQuadraticForm`, `GAC`, `gacInner`: the Clifford algebra `Cl(5, 3)` and inner product.
- `gacEmbed`, `gacEmbedClifford`: the null-cone embedding of `ℝ²` into `ℝ^{5,3}` and `GAC`.
- `IsIPNSConic`, `ipnsConic`, `conicEval`, `conicMatrix`, `conicQuadMatrix`: IPNS conics.
- `IsAxesAligned`, `IsCentralConic`, `IsConicCentre`, `conicCentre`: geometric predicates.
- `craMetricMatrix`, `craCentredMetricMatrix`, `gacDataMatrix`, `gacCost`: fitting matrices.

## Main Theorems

- `gacMetricMatrix_signature`: `B` is orthogonally congruent to `diag(1,1,1,1,1,-1,-1,-1)`.
- `gacEmbed_inner`, `gacEmbed_null`, `gacEmbedClifford_sq`: distance linearization and nullity.
- `theorem_aligned`: axes-alignment holds iff `Q 0 = 0`.
- `theorem_centred`: a central conic is centred at `(0, 0)` iff `Q 3 = 0 ∧ Q 4 = 0`.
- `theorem_aligned_centred`: combined characterization for axes-aligned origin-centred conics.
- `conicMatrix_diag_inner_counterexample`: refutation of the printed diagonal extraction sign swap.
- `gacCost_eq_quadForm`, `gacDataMatrix_posSemidef`: quadratic form and PSD data matrix.
-/

namespace Papers.arxiv_2103_14072

open Matrix

public section

noncomputable section

/-! ## Section 1: GAC Metric Matrix `B` and Signature `(5, 3)` -/

/-- The `8 × 8` metric matrix `B` of Geometric Algebra for Conics in the ordered basis
`(n̄_×, n̄_-, n̄_+, e_1, e_2, n_+, n_-, n_×)`. -/
def gacMetricMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 7 | 7, 0 | 1, 6 | 6, 1 | 2, 5 | 5, 2 => -1
    | 3, 3 | 4, 4 => 1
    | _, _ => 0

/-- Definitional equation for `gacMetricMatrix`. -/
theorem gacMetricMatrix_def :
    gacMetricMatrix =
      Matrix.of fun i j : Fin 8 ↦
        match i.val, j.val with
        | 0, 7 | 7, 0 | 1, 6 | 6, 1 | 2, 5 | 5, 2 => (-1 : ℝ)
        | 3, 3 | 4, 4 => 1
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `gacMetricMatrix`. -/
theorem gacMetricMatrix_apply (i j : Fin 8) :
    gacMetricMatrix i j =
      match i.val, j.val with
      | 0, 7 | 7, 0 | 1, 6 | 6, 1 | 2, 5 | 5, 2 => (-1 : ℝ)
      | 3, 3 | 4, 4 => 1
      | _, _ => 0 := by rfl

/-- Action of `gacMetricMatrix` on a vector in `ℝ⁸`. -/
theorem gacMetricMatrix_mulVec (v : Fin 8 → ℝ) :
    gacMetricMatrix *ᵥ v = ![-v 7, -v 6, -v 5, v 3, v 4, -v 2, -v 1, -v 0] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_eight, gacMetricMatrix_apply]

/-- The GAC metric matrix `B` is symmetric. -/
theorem gacMetricMatrix_isSymm : gacMetricMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gacMetricMatrix_apply]

/-- The GAC metric matrix `B` is Hermitian. -/
theorem gacMetricMatrix_isHermitian : gacMetricMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact gacMetricMatrix_isSymm.eq

private theorem eq_of_mulVec_eq {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using hij

/-- The GAC metric matrix `B` is involutory: `B * B = 1`. -/
theorem gacMetricMatrix_mul_self : gacMetricMatrix * gacMetricMatrix = 1 := by
  refine eq_of_mulVec_eq fun v ↦ ?_
  rw [← Matrix.mulVec_mulVec, gacMetricMatrix_mulVec, gacMetricMatrix_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp

/-- Orthogonal change-of-basis matrix diagonalizing `gacMetricMatrix` to signature `(5, 3)`. -/
def gacSigChange : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 2, 5 | 5, 5 | 1, 6 | 6, 6 | 0, 7 | 7, 7 => (Real.sqrt 2)⁻¹
    | 7, 0 | 6, 1 | 5, 2 => -((Real.sqrt 2)⁻¹)
    | 3, 3 | 4, 4 => 1
    | _, _ => 0

/-- Definitional equation for `gacSigChange`. -/
theorem gacSigChange_def :
    gacSigChange =
      Matrix.of fun i j : Fin 8 ↦
        match i.val, j.val with
        | 0, 0 | 1, 1 | 2, 2 | 2, 5 | 5, 5 | 1, 6 | 6, 6 | 0, 7 | 7, 7 => (Real.sqrt 2)⁻¹
        | 7, 0 | 6, 1 | 5, 2 => -((Real.sqrt 2)⁻¹)
        | 3, 3 | 4, 4 => 1
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `gacSigChange`. -/
theorem gacSigChange_apply (i j : Fin 8) :
    gacSigChange i j =
      match i.val, j.val with
      | 0, 0 | 1, 1 | 2, 2 | 2, 5 | 5, 5 | 1, 6 | 6, 6 | 0, 7 | 7, 7 => (Real.sqrt 2)⁻¹
      | 7, 0 | 6, 1 | 5, 2 => -((Real.sqrt 2)⁻¹)
      | 3, 3 | 4, 4 => 1
      | _, _ => 0 := by rfl

private theorem inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem gacSigChange_mulVec (v : Fin 8 → ℝ) :
    gacSigChange *ᵥ v =
      ![(Real.sqrt 2)⁻¹ * v 0 + (Real.sqrt 2)⁻¹ * v 7,
        (Real.sqrt 2)⁻¹ * v 1 + (Real.sqrt 2)⁻¹ * v 6,
        (Real.sqrt 2)⁻¹ * v 2 + (Real.sqrt 2)⁻¹ * v 5,
        v 3, v 4,
        -(Real.sqrt 2)⁻¹ * v 2 + (Real.sqrt 2)⁻¹ * v 5,
        -(Real.sqrt 2)⁻¹ * v 1 + (Real.sqrt 2)⁻¹ * v 6,
        -(Real.sqrt 2)⁻¹ * v 0 + (Real.sqrt 2)⁻¹ * v 7] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_eight, gacSigChange_apply]

private theorem gacSigChange_transpose_mulVec (v : Fin 8 → ℝ) :
    gacSigChangeᵀ *ᵥ v =
      ![(Real.sqrt 2)⁻¹ * v 0 - (Real.sqrt 2)⁻¹ * v 7,
        (Real.sqrt 2)⁻¹ * v 1 - (Real.sqrt 2)⁻¹ * v 6,
        (Real.sqrt 2)⁻¹ * v 2 - (Real.sqrt 2)⁻¹ * v 5,
        v 3, v 4,
        (Real.sqrt 2)⁻¹ * v 2 + (Real.sqrt 2)⁻¹ * v 5,
        (Real.sqrt 2)⁻¹ * v 1 + (Real.sqrt 2)⁻¹ * v 6,
        (Real.sqrt 2)⁻¹ * v 0 + (Real.sqrt 2)⁻¹ * v 7] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_eight, gacSigChange_apply] <;> ring

/-- `gacSigChange` is an orthogonal matrix: `Pᵀ * P = 1`. -/
theorem gacSigChange_transpose_mul_self : gacSigChangeᵀ * gacSigChange = 1 := by
  refine eq_of_mulVec_eq fun v ↦ ?_
  rw [← Matrix.mulVec_mulVec, gacSigChange_mulVec, gacSigChange_transpose_mulVec, Matrix.one_mulVec]
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [sq, inv_sqrt_two_mul_self]
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, cons_val_zero, cons_val, cons_val_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    (ring_nf; rw [hs]; ring)

/-- `gacSigChange` is invertible (its determinant is a unit). -/
theorem gacSigChange_isUnit_det : IsUnit gacSigChange.det := by
  have h : gacSigChange.det * gacSigChange.det = 1 := by
    have h1 := congrArg Matrix.det gacSigChange_transpose_mul_self
    simpa [Matrix.det_mul, Matrix.det_transpose] using h1
  exact IsUnit.of_mul_eq_one gacSigChange.det h

/-- The GAC metric matrix `B` has exact signature `(5, 3)`. -/
theorem gacMetricMatrix_signature :
    gacSigChangeᵀ * gacMetricMatrix * gacSigChange =
      Matrix.diagonal ![1, 1, 1, 1, 1, -1, -1, -1] := by
  refine eq_of_mulVec_eq fun v ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gacSigChange_mulVec,
    gacMetricMatrix_mulVec, gacSigChange_transpose_mulVec]
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [sq, inv_sqrt_two_mul_self]
  have hdiag (j : Fin 8) :
      (Matrix.diagonal ![1, 1, 1, 1, 1, -1, -1, -1] *ᵥ v) j =
        (![1, 1, 1, 1, 1, -1, -1, -1] : Fin 8 → ℝ) j * v j := by
    simp [mulVec, dotProduct, Matrix.diagonal_apply]
  ext i
  rw [hdiag]
  fin_cases i <;>
    simp only [Fin.isValue, cons_val_zero, cons_val, cons_val_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    first | (ring_nf; rw [hs]; ring) | ring

/-! ## Section 2: Clifford Algebra `GAC = 𝔾_{5,3}` and Inner Product -/

/-- The quadratic form on `ℝ⁸` associated with the GAC metric matrix `B`. -/
def gacQuadraticForm : QuadraticForm ℝ (Fin 8 → ℝ) :=
  gacMetricMatrix.toQuadraticForm'

/-- Definitional equation for `gacQuadraticForm`. -/
theorem gacQuadraticForm_def : gacQuadraticForm = gacMetricMatrix.toQuadraticForm' := by rfl

/-- Geometric Algebra for Conics (`GAC`), the Clifford algebra `Cl(5, 3)`. -/
abbrev GAC : Type := CliffordAlgebra gacQuadraticForm

/-- The bilinear inner product on `ℝ^{5,3}` induced by `gacMetricMatrix`. -/
def gacInner (u v : Fin 8 → ℝ) : ℝ :=
  u ⬝ᵥ (gacMetricMatrix *ᵥ v)

/-- Definitional equation for `gacInner`. -/
theorem gacInner_def : gacInner = fun u v ↦ u ⬝ᵥ (gacMetricMatrix *ᵥ v) := by rfl

/-- Evaluation of `gacInner`. -/
@[simp]
theorem gacInner_apply (u v : Fin 8 → ℝ) :
    gacInner u v = u ⬝ᵥ (gacMetricMatrix *ᵥ v) := by rfl

/-- Explicit 8-term coordinate expansion of `gacInner`. -/
theorem gacInner_eq (u v : Fin 8 → ℝ) :
    gacInner u v =
      -(u 0 * v 7) - u 1 * v 6 - u 2 * v 5 + u 3 * v 3 +
        u 4 * v 4 - u 5 * v 2 - u 6 * v 1 - u 7 * v 0 := by
  rw [gacInner_apply, gacMetricMatrix_mulVec]
  simp only [dotProduct, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Symmetry of the GAC inner product. -/
theorem gacInner_comm (u v : Fin 8 → ℝ) : gacInner u v = gacInner v u := by
  rw [gacInner_eq, gacInner_eq]
  ring

/-- The diagonal of `gacInner` equals `gacQuadraticForm`. -/
theorem gacInner_self_eq_quadraticForm (v : Fin 8 → ℝ) :
    gacInner v v = gacQuadraticForm v := by
  rw [gacInner_apply, gacQuadraticForm_def, Matrix.toQuadraticForm'_apply]

/-- Evaluation of `gacQuadraticForm` in terms of `gacInner`. -/
theorem gacQuadraticForm_apply (v : Fin 8 → ℝ) :
    gacQuadraticForm v = gacInner v v :=
  (gacInner_self_eq_quadraticForm v).symm

/-- Squaring a 1-vector in `GAC` produces the scalar `gacInner v v`. -/
theorem clifford_iota_sq (v : Fin 8 → ℝ) :
    CliffordAlgebra.ι gacQuadraticForm v * CliffordAlgebra.ι gacQuadraticForm v =
      algebraMap ℝ GAC (gacInner v v) := by
  rw [CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply]

/-- Power-of-two form of `clifford_iota_sq`. -/
theorem clifford_iota_sq_pow (v : Fin 8 → ℝ) :
    CliffordAlgebra.ι gacQuadraticForm v ^ 2 = algebraMap ℝ GAC (gacInner v v) := by
  rw [sq, clifford_iota_sq]

/-- A GAC 1-vector squares to `1` in the Clifford algebra iff its GAC inner square is `1`. -/
theorem clifford_sq_eq_one_iff (v : Fin 8 → ℝ) :
    CliffordAlgebra.ι gacQuadraticForm v ^ 2 = 1 ↔ gacInner v v = 1 := by
  rw [clifford_iota_sq_pow, ← map_one (algebraMap ℝ GAC)]
  have hinj := CliffordAlgebra.algebraMap_injective gacQuadraticForm
  exact hinj.eq_iff

/-! ## Section 3: Point Embedding `C : ℝ² → ℝ^{5,3}` -/

/-- The GAC point embedding `C : ℝ² → ℝ^{5,3}`. -/
def gacEmbed (p : ℝ × ℝ) : Fin 8 → ℝ :=
  ![0, 0, 1, p.1, p.2, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2, p.1 * p.2]

/-- Definitional equation for `gacEmbed`. -/
theorem gacEmbed_def :
    gacEmbed = fun p : ℝ × ℝ ↦
      ![0, 0, 1, p.1, p.2, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2, p.1 * p.2] := by
  rfl

/-- Coordinate 0 of `gacEmbed`. -/
@[simp] theorem gacEmbed_zero (p : ℝ × ℝ) : gacEmbed p 0 = 0 := by rfl

/-- Coordinate 1 of `gacEmbed`. -/
@[simp] theorem gacEmbed_one (p : ℝ × ℝ) : gacEmbed p 1 = 0 := by rfl

/-- Coordinate 2 of `gacEmbed`. -/
@[simp] theorem gacEmbed_two (p : ℝ × ℝ) : gacEmbed p 2 = 1 := by rfl

/-- Coordinate 3 of `gacEmbed`. -/
@[simp] theorem gacEmbed_three (p : ℝ × ℝ) : gacEmbed p 3 = p.1 := by rfl

/-- Coordinate 4 of `gacEmbed`. -/
@[simp] theorem gacEmbed_four (p : ℝ × ℝ) : gacEmbed p 4 = p.2 := by rfl

/-- Coordinate 5 of `gacEmbed`. -/
@[simp] theorem gacEmbed_five (p : ℝ × ℝ) : gacEmbed p 5 = (p.1 ^ 2 + p.2 ^ 2) / 2 := by rfl

/-- Coordinate 6 of `gacEmbed`. -/
@[simp] theorem gacEmbed_six (p : ℝ × ℝ) : gacEmbed p 6 = (p.1 ^ 2 - p.2 ^ 2) / 2 := by rfl

/-- Coordinate 7 of `gacEmbed`. -/
@[simp] theorem gacEmbed_seven (p : ℝ × ℝ) : gacEmbed p 7 = p.1 * p.2 := by rfl

/-- The embedded point viewed as a 1-vector inside the Clifford algebra `GAC`. -/
def gacEmbedClifford (p : ℝ × ℝ) : GAC :=
  CliffordAlgebra.ι gacQuadraticForm (gacEmbed p)

/-- Definitional equation for `gacEmbedClifford`. -/
theorem gacEmbedClifford_def :
    gacEmbedClifford = fun p : ℝ × ℝ ↦ CliffordAlgebra.ι gacQuadraticForm (gacEmbed p) := by rfl

/-- Evaluation of `gacEmbedClifford`. -/
@[simp]
theorem gacEmbedClifford_apply (p : ℝ × ℝ) :
    gacEmbedClifford p = CliffordAlgebra.ι gacQuadraticForm (gacEmbed p) := by rfl

/-- The GAC inner product of two embedded points equals minus half their squared Euclidean
distance. -/
theorem gacEmbed_inner (p q : ℝ × ℝ) :
    gacInner (gacEmbed p) (gacEmbed q) = -(1 / 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [gacInner_eq]
  simp only [gacEmbed_zero, gacEmbed_one, gacEmbed_two, gacEmbed_three, gacEmbed_four,
    gacEmbed_five, gacEmbed_six, gacEmbed_seven]
  ring

/-- Every embedded point is a null vector in `ℝ^{5,3}`. -/
theorem gacEmbed_null (p : ℝ × ℝ) : gacInner (gacEmbed p) (gacEmbed p) = 0 := by
  rw [gacEmbed_inner]
  ring

/-- Every embedded point squares to zero in the Clifford algebra `GAC`. -/
theorem gacEmbedClifford_sq (p : ℝ × ℝ) : gacEmbedClifford p ^ 2 = 0 := by
  rw [gacEmbedClifford_apply, clifford_iota_sq_pow, gacEmbed_null, map_zero]

/-! ## Section 4: IPNS Conic Representation, Polynomial Form, and Conic Matrix -/

/-- A GAC vector is in canonical IPNS conic form iff its last two coordinates (`n_-` and `n_×`)
vanish. -/
def IsIPNSConic (Q : Fin 8 → ℝ) : Prop :=
  Q 6 = 0 ∧ Q 7 = 0

/-- Definitional equation for `IsIPNSConic`. -/
theorem isIPNSConic_def : IsIPNSConic = fun Q : Fin 8 → ℝ ↦ Q 6 = 0 ∧ Q 7 = 0 := by rfl

/-- Characterization of `IsIPNSConic`. -/
@[simp]
theorem isIPNSConic_iff (Q : Fin 8 → ℝ) : IsIPNSConic Q ↔ Q 6 = 0 ∧ Q 7 = 0 := by rfl

/-- Constructor for an IPNS conic vector `(v̄^×, v̄^-, v̄^+, v^1, v^2, v^+, 0, 0)`. -/
def ipnsConic (vbarX vbarM vbarP v1 v2 vp : ℝ) : Fin 8 → ℝ :=
  ![vbarX, vbarM, vbarP, v1, v2, vp, 0, 0]

/-- Definitional equation for `ipnsConic`. -/
theorem ipnsConic_def :
    ipnsConic = fun vbarX vbarM vbarP v1 v2 vp : ℝ ↦
      ![vbarX, vbarM, vbarP, v1, v2, vp, 0, 0] := by rfl

/-- Coordinate 0 of `ipnsConic`. -/
@[simp] theorem ipnsConic_zero (a b c d e f : ℝ) : ipnsConic a b c d e f 0 = a := by rfl

/-- Coordinate 1 of `ipnsConic`. -/
@[simp] theorem ipnsConic_one (a b c d e f : ℝ) : ipnsConic a b c d e f 1 = b := by rfl

/-- Coordinate 2 of `ipnsConic`. -/
@[simp] theorem ipnsConic_two (a b c d e f : ℝ) : ipnsConic a b c d e f 2 = c := by rfl

/-- Coordinate 3 of `ipnsConic`. -/
@[simp] theorem ipnsConic_three (a b c d e f : ℝ) : ipnsConic a b c d e f 3 = d := by rfl

/-- Coordinate 4 of `ipnsConic`. -/
@[simp] theorem ipnsConic_four (a b c d e f : ℝ) : ipnsConic a b c d e f 4 = e := by rfl

/-- Coordinate 5 of `ipnsConic`. -/
@[simp] theorem ipnsConic_five (a b c d e f : ℝ) : ipnsConic a b c d e f 5 = f := by rfl

/-- Coordinate 6 of `ipnsConic`. -/
@[simp] theorem ipnsConic_six (a b c d e f : ℝ) : ipnsConic a b c d e f 6 = 0 := by rfl

/-- Coordinate 7 of `ipnsConic`. -/
@[simp] theorem ipnsConic_seven (a b c d e f : ℝ) : ipnsConic a b c d e f 7 = 0 := by rfl

/-- Every vector constructed by `ipnsConic` satisfies `IsIPNSConic`. -/
theorem isIPNSConic_ipnsConic (a b c d e f : ℝ) :
    IsIPNSConic (ipnsConic a b c d e f) := by
  exact ⟨rfl, rfl⟩

/-- Evaluation of the implicit conic polynomial associated with a GAC vector `Q` at `p`. -/
def conicEval (Q : Fin 8 → ℝ) (p : ℝ × ℝ) : ℝ :=
  gacInner (gacEmbed p) Q

/-- Definitional equation for `conicEval`. -/
theorem conicEval_def : conicEval = fun Q p ↦ gacInner (gacEmbed p) Q := by rfl

/-- Evaluation of `conicEval`. -/
@[simp]
theorem conicEval_apply (Q : Fin 8 → ℝ) (p : ℝ × ℝ) :
    conicEval Q p = gacInner (gacEmbed p) Q := by rfl

/-- Explicit quadratic polynomial expansion of `conicEval Q (x, y)`. -/
theorem conicEval_eq (Q : Fin 8 → ℝ) (x y : ℝ) :
    conicEval Q (x, y) =
      -(1 / 2) * (Q 2 + Q 1) * x ^ 2 - Q 0 * x * y -
        (1 / 2) * (Q 2 - Q 1) * y ^ 2 + Q 3 * x + Q 4 * y - Q 5 := by
  rw [conicEval_apply, gacInner_eq]
  simp only [gacEmbed_zero, gacEmbed_one, gacEmbed_two, gacEmbed_three, gacEmbed_four,
    gacEmbed_five, gacEmbed_six, gacEmbed_seven]
  ring

/-- The `x²` coefficient `𝒜` of the implicit conic equation. -/
def conicA (Q : Fin 8 → ℝ) : ℝ := -(1 / 2) * (Q 2 + Q 1)

/-- Definitional equation for `conicA`. -/
theorem conicA_def : conicA = fun Q : Fin 8 → ℝ ↦ -(1 / 2) * (Q 2 + Q 1) := by rfl

/-- Evaluation of `conicA`. -/
@[simp] theorem conicA_apply (Q : Fin 8 → ℝ) : conicA Q = -(1 / 2) * (Q 2 + Q 1) := by rfl

/-- The `x y` coefficient `ℬ` of the implicit conic equation. -/
def conicB (Q : Fin 8 → ℝ) : ℝ := -Q 0

/-- Definitional equation for `conicB`. -/
theorem conicB_def : conicB = fun Q : Fin 8 → ℝ ↦ -Q 0 := by rfl

/-- Evaluation of `conicB`. -/
@[simp] theorem conicB_apply (Q : Fin 8 → ℝ) : conicB Q = -Q 0 := by rfl

/-- The `y²` coefficient `𝒞` of the implicit conic equation. -/
def conicC (Q : Fin 8 → ℝ) : ℝ := -(1 / 2) * (Q 2 - Q 1)

/-- Definitional equation for `conicC`. -/
theorem conicC_def : conicC = fun Q : Fin 8 → ℝ ↦ -(1 / 2) * (Q 2 - Q 1) := by rfl

/-- Evaluation of `conicC`. -/
@[simp] theorem conicC_apply (Q : Fin 8 → ℝ) : conicC Q = -(1 / 2) * (Q 2 - Q 1) := by rfl

/-- The `x` coefficient `𝒟` of the implicit conic equation. -/
def conicD (Q : Fin 8 → ℝ) : ℝ := Q 3

/-- Definitional equation for `conicD`. -/
theorem conicD_def : conicD = fun Q : Fin 8 → ℝ ↦ Q 3 := by rfl

/-- Evaluation of `conicD`. -/
@[simp] theorem conicD_apply (Q : Fin 8 → ℝ) : conicD Q = Q 3 := by rfl

/-- The `y` coefficient `ℰ` of the implicit conic equation. -/
def conicE (Q : Fin 8 → ℝ) : ℝ := Q 4

/-- Definitional equation for `conicE`. -/
theorem conicE_def : conicE = fun Q : Fin 8 → ℝ ↦ Q 4 := by rfl

/-- Evaluation of `conicE`. -/
@[simp] theorem conicE_apply (Q : Fin 8 → ℝ) : conicE Q = Q 4 := by rfl

/-- The constant term `ℱ` of the implicit conic equation. -/
def conicF (Q : Fin 8 → ℝ) : ℝ := -Q 5

/-- Definitional equation for `conicF`. -/
theorem conicF_def : conicF = fun Q : Fin 8 → ℝ ↦ -Q 5 := by rfl

/-- Evaluation of `conicF`. -/
@[simp] theorem conicF_apply (Q : Fin 8 → ℝ) : conicF Q = -Q 5 := by rfl

/-- Implicit quadratic form of `conicEval` in terms of `conicA`–`conicF`. -/
theorem conicEval_eq_implicit (Q : Fin 8 → ℝ) (x y : ℝ) :
    conicEval Q (x, y) =
      conicA Q * x ^ 2 + conicB Q * x * y + conicC Q * y ^ 2 +
        conicD Q * x + conicE Q * y + conicF Q := by
  rw [conicEval_eq]
  simp only [conicA_apply, conicB_apply, conicC_apply, conicD_apply, conicE_apply, conicF_apply]
  ring

/-- The symmetric `3 × 3` homogeneous conic matrix associated with a GAC vector `Q`. -/
def conicMatrix (Q : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => conicA Q
    | 0, 1 | 1, 0 => conicB Q / 2
    | 0, 2 | 2, 0 => conicD Q / 2
    | 1, 1 => conicC Q
    | 1, 2 | 2, 1 => conicE Q / 2
    | 2, 2 => conicF Q
    | _, _ => 0

/-- Definitional equation for `conicMatrix`. -/
theorem conicMatrix_def :
    conicMatrix = fun Q : Fin 8 → ℝ ↦
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => conicA Q
        | 0, 1 | 1, 0 => conicB Q / 2
        | 0, 2 | 2, 0 => conicD Q / 2
        | 1, 1 => conicC Q
        | 1, 2 | 2, 1 => conicE Q / 2
        | 2, 2 => conicF Q
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `conicMatrix`. -/
theorem conicMatrix_apply (Q : Fin 8 → ℝ) (i j : Fin 3) :
    conicMatrix Q i j =
      match i.val, j.val with
      | 0, 0 => conicA Q
      | 0, 1 | 1, 0 => conicB Q / 2
      | 0, 2 | 2, 0 => conicD Q / 2
      | 1, 1 => conicC Q
      | 1, 2 | 2, 1 => conicE Q / 2
      | 2, 2 => conicF Q
      | _, _ => 0 := by rfl

/-- The homogeneous conic matrix is symmetric. -/
theorem conicMatrix_isSymm (Q : Fin 8 → ℝ) : (conicMatrix Q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conicMatrix_apply]

/-- Evaluating the quadratic form of `conicMatrix Q` on `(x, y, 1)` recovers `conicEval`. -/
theorem conicMatrix_quadForm (Q : Fin 8 → ℝ) (x y : ℝ) :
    ![x, y, 1] ⬝ᵥ (conicMatrix Q *ᵥ ![x, y, 1]) = conicEval Q (x, y) := by
  rw [conicEval_eq_implicit]
  simp [dotProduct, mulVec, Fin.sum_univ_three, conicMatrix_apply]
  ring

/-- Inner-product extraction of entry `(0, 0)` of `conicMatrix Q`:
`q_{11} = Q · (1/2) (n_+ + n_-)`. -/
theorem conicMatrix_zero_zero_eq_inner (Q : Fin 8 → ℝ) :
    conicMatrix Q 0 0 =
      gacInner Q ((1 / 2 : ℝ) • (Pi.single (5 : Fin 8) 1 + Pi.single (6 : Fin 8) 1)) := by
  rw [conicMatrix_apply, gacInner_eq]
  simp [conicA_apply]
  ring

/-- Inner-product extraction of entry `(1, 1)` of `conicMatrix Q`:
`q_{22} = Q · (1/2) (n_+ - n_-)`. -/
theorem conicMatrix_one_one_eq_inner (Q : Fin 8 → ℝ) :
    conicMatrix Q 1 1 =
      gacInner Q ((1 / 2 : ℝ) • (Pi.single (5 : Fin 8) 1 - Pi.single (6 : Fin 8) 1)) := by
  rw [conicMatrix_apply, gacInner_eq]
  simp [conicC_apply]
  ring

/-- Inner-product extraction of entry `(2, 2)` of `conicMatrix Q`: `q_{33} = Q · n̄_+`. -/
theorem conicMatrix_two_two_eq_inner (Q : Fin 8 → ℝ) :
    conicMatrix Q 2 2 = gacInner Q (Pi.single (2 : Fin 8) 1) := by
  rw [conicMatrix_apply, gacInner_eq]
  simp [conicF_apply]

/-- Inner-product extraction of entry `(0, 1)` of `conicMatrix Q`: `q_{12} = Q · (1/2) n_×`. -/
theorem conicMatrix_zero_one_eq_inner (Q : Fin 8 → ℝ) :
    conicMatrix Q 0 1 = gacInner Q ((1 / 2 : ℝ) • Pi.single (7 : Fin 8) 1) := by
  rw [conicMatrix_apply, gacInner_eq]
  simp [conicB_apply]
  ring

/-- Inner-product extraction of entry `(0, 2)` of `conicMatrix Q`: `q_{13} = Q · (1/2) e_1`. -/
theorem conicMatrix_zero_two_eq_inner (Q : Fin 8 → ℝ) :
    conicMatrix Q 0 2 = gacInner Q ((1 / 2 : ℝ) • Pi.single (3 : Fin 8) 1) := by
  rw [conicMatrix_apply, gacInner_eq]
  simp [conicD_apply]
  ring

/-- Inner-product extraction of entry `(1, 2)` of `conicMatrix Q`: `q_{23} = Q · (1/2) e_2`. -/
theorem conicMatrix_one_two_eq_inner (Q : Fin 8 → ℝ) :
    conicMatrix Q 1 2 = gacInner Q ((1 / 2 : ℝ) • Pi.single (4 : Fin 8) 1) := by
  rw [conicMatrix_apply, gacInner_eq]
  simp [conicE_apply]
  ring

/-- The leading `2 × 2` quadratic-part matrix of a conic. -/
def conicQuadMatrix (Q : Fin 8 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => conicA Q
    | 0, 1 | 1, 0 => conicB Q / 2
    | 1, 1 => conicC Q
    | _, _ => 0

/-- Definitional equation for `conicQuadMatrix`. -/
theorem conicQuadMatrix_def :
    conicQuadMatrix = fun Q : Fin 8 → ℝ ↦
      Matrix.of fun i j : Fin 2 ↦
        match i.val, j.val with
        | 0, 0 => conicA Q
        | 0, 1 | 1, 0 => conicB Q / 2
        | 1, 1 => conicC Q
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `conicQuadMatrix`. -/
theorem conicQuadMatrix_apply (Q : Fin 8 → ℝ) (i j : Fin 2) :
    conicQuadMatrix Q i j =
      match i.val, j.val with
      | 0, 0 => conicA Q
      | 0, 1 | 1, 0 => conicB Q / 2
      | 1, 1 => conicC Q
      | _, _ => 0 := by rfl

/-- The quadratic-part matrix `conicQuadMatrix Q` is symmetric. -/
theorem conicQuadMatrix_isSymm (Q : Fin 8 → ℝ) : (conicQuadMatrix Q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conicQuadMatrix_apply]

/-- Determinant of the `2 × 2` quadratic-part matrix. -/
theorem conicQuadMatrix_det (Q : Fin 8 → ℝ) :
    (conicQuadMatrix Q).det = conicA Q * conicC Q - (conicB Q / 2) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [conicQuadMatrix_apply]
  ring

/-! ## Section 5: Geometric Characterizations (Axes-Aligned and Origin-Centred Conics) -/

/-- A conic is axes-aligned when the coordinate basis vectors `(1, 0)` and `(0, 1)` are
eigenvectors (principal axes) of its quadratic-part matrix `conicQuadMatrix Q`. -/
def IsAxesAligned (Q : Fin 8 → ℝ) : Prop :=
  (conicQuadMatrix Q *ᵥ ![1, 0]) 1 = 0 ∧ (conicQuadMatrix Q *ᵥ ![0, 1]) 0 = 0

/-- Definitional equation for `IsAxesAligned`. -/
theorem isAxesAligned_def :
    IsAxesAligned = fun Q : Fin 8 → ℝ ↦
      (conicQuadMatrix Q *ᵥ ![1, 0]) 1 = 0 ∧ (conicQuadMatrix Q *ᵥ ![0, 1]) 0 = 0 := by rfl

/-- Characterization of `IsAxesAligned`. -/
@[simp]
theorem isAxesAligned_iff (Q : Fin 8 → ℝ) :
    IsAxesAligned Q ↔
      (conicQuadMatrix Q *ᵥ ![1, 0]) 1 = 0 ∧ (conicQuadMatrix Q *ᵥ ![0, 1]) 0 = 0 := by
  rfl

/-- A conic is axes-aligned iff its cross-term coefficient `ℬ` vanishes. -/
theorem isAxesAligned_iff_conicB_eq_zero (Q : Fin 8 → ℝ) :
    IsAxesAligned Q ↔ conicB Q = 0 := by
  rw [isAxesAligned_iff]
  simp [mulVec, dotProduct, Fin.sum_univ_two, conicQuadMatrix_apply]

/-- A GAC conic is axes-aligned iff its `n̄_×` coordinate `Q 0` vanishes. -/
theorem theorem_aligned (Q : Fin 8 → ℝ) : IsAxesAligned Q ↔ Q 0 = 0 := by
  rw [isAxesAligned_iff_conicB_eq_zero, conicB_apply, neg_eq_zero]

/-- A conic is central when the discriminant `4 𝒜 𝒞 - ℬ²` is nonzero. -/
def IsCentralConic (Q : Fin 8 → ℝ) : Prop :=
  4 * conicA Q * conicC Q - conicB Q ^ 2 ≠ 0

/-- Definitional equation for `IsCentralConic`. -/
theorem isCentralConic_def :
    IsCentralConic = fun Q : Fin 8 → ℝ ↦ 4 * conicA Q * conicC Q - conicB Q ^ 2 ≠ 0 := by rfl

/-- Characterization of `IsCentralConic`. -/
@[simp]
theorem isCentralConic_iff (Q : Fin 8 → ℝ) :
    IsCentralConic Q ↔ 4 * conicA Q * conicC Q - conicB Q ^ 2 ≠ 0 := by rfl

/-- A conic is central iff the determinant of its quadratic-part matrix is nonzero. -/
theorem isCentralConic_iff_det_ne_zero (Q : Fin 8 → ℝ) :
    IsCentralConic Q ↔ (conicQuadMatrix Q).det ≠ 0 := by
  rw [isCentralConic_iff, conicQuadMatrix_det]
  have h : 4 * conicA Q * conicC Q - conicB Q ^ 2 =
      4 * (conicA Q * conicC Q - (conicB Q / 2) ^ 2) := by ring
  rw [h, mul_ne_zero_iff]
  simp

/-- A point `c` is a centre of symmetry of the conic `Q` when `Q(c + v) = Q(c - v)` for all
displacements `v = (h, k)`. -/
def IsConicCentre (Q : Fin 8 → ℝ) (c : ℝ × ℝ) : Prop :=
  ∀ h k : ℝ, conicEval Q (c.1 + h, c.2 + k) = conicEval Q (c.1 - h, c.2 - k)

/-- Definitional equation for `IsConicCentre`. -/
theorem isConicCentre_def :
    IsConicCentre = fun Q c ↦
      ∀ h k : ℝ, conicEval Q (c.1 + h, c.2 + k) = conicEval Q (c.1 - h, c.2 - k) := by rfl

/-- Characterization of `IsConicCentre`. -/
@[simp]
theorem isConicCentre_iff (Q : Fin 8 → ℝ) (c : ℝ × ℝ) :
    IsConicCentre Q c ↔
      ∀ h k : ℝ, conicEval Q (c.1 + h, c.2 + k) = conicEval Q (c.1 - h, c.2 - k) := by
  rfl

/-- Cramer's formula for the centre `(x_c, y_c)` of a central conic. -/
def conicCentre (Q : Fin 8 → ℝ) : ℝ × ℝ :=
  ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
      (4 * conicA Q * conicC Q - conicB Q ^ 2),
   (conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
      (4 * conicA Q * conicC Q - conicB Q ^ 2))

/-- Definitional equation for `conicCentre`. -/
theorem conicCentre_def :
    conicCentre = fun Q : Fin 8 → ℝ ↦
      ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
          (4 * conicA Q * conicC Q - conicB Q ^ 2),
       (conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
          (4 * conicA Q * conicC Q - conicB Q ^ 2)) := by rfl

/-- Evaluation of `conicCentre`. -/
@[simp]
theorem conicCentre_apply (Q : Fin 8 → ℝ) :
    conicCentre Q =
      ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
          (4 * conicA Q * conicC Q - conicB Q ^ 2),
       (conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
          (4 * conicA Q * conicC Q - conicB Q ^ 2)) := by rfl

/-- A point `c` is a conic centre iff the gradient of `conicEval Q` vanishes at `c`. -/
theorem isConicCentre_iff_grad_zero (Q : Fin 8 → ℝ) (c : ℝ × ℝ) :
    IsConicCentre Q c ↔
      (2 * conicA Q * c.1 + conicB Q * c.2 + conicD Q = 0 ∧
        conicB Q * c.1 + 2 * conicC Q * c.2 + conicE Q = 0) := by
  rw [isConicCentre_iff]
  have hdiff : ∀ h k : ℝ,
      conicEval Q (c.1 + h, c.2 + k) - conicEval Q (c.1 - h, c.2 - k) =
        2 * (2 * conicA Q * c.1 + conicB Q * c.2 + conicD Q) * h +
          2 * (conicB Q * c.1 + 2 * conicC Q * c.2 + conicE Q) * k := by
    intro h k
    rw [conicEval_eq_implicit, conicEval_eq_implicit]
    ring
  constructor
  · intro hc
    have h1 := hdiff 1 0
    have h2 := hdiff 0 1
    rw [hc 1 0, sub_self] at h1
    rw [hc 0 1, sub_self] at h2
    constructor <;> linarith
  · rintro ⟨hx, hy⟩ h k
    have hd := hdiff h k
    rw [hx, hy] at hd
    linarith

/-- A central conic has a unique centre given by `conicCentre Q`. -/
theorem isConicCentre_iff_eq_conicCentre {Q : Fin 8 → ℝ} (hQ : IsCentralConic Q)
    (c : ℝ × ℝ) : IsConicCentre Q c ↔ c = conicCentre Q := by
  rw [isConicCentre_iff_grad_zero, Prod.ext_iff, conicCentre_apply]
  have hΔ : 4 * conicA Q * conicC Q - conicB Q ^ 2 ≠ 0 := hQ
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · dsimp only
      rw [eq_div_iff hΔ]
      have hcomb :
          (4 * conicA Q * conicC Q - conicB Q ^ 2) * c.1 -
              (conicB Q * conicE Q - 2 * conicC Q * conicD Q) =
            2 * conicC Q * (2 * conicA Q * c.1 + conicB Q * c.2 + conicD Q) -
              conicB Q * (conicB Q * c.1 + 2 * conicC Q * c.2 + conicE Q) := by ring
      rw [h1, h2] at hcomb
      linarith
    · dsimp only
      rw [eq_div_iff hΔ]
      have hcomb :
          (4 * conicA Q * conicC Q - conicB Q ^ 2) * c.2 -
              (conicB Q * conicD Q - 2 * conicA Q * conicE Q) =
            2 * conicA Q * (conicB Q * c.1 + 2 * conicC Q * c.2 + conicE Q) -
              conicB Q * (2 * conicA Q * c.1 + conicB Q * c.2 + conicD Q) := by ring
      rw [h1, h2] at hcomb
      linarith
  · rintro ⟨hc1, hc2⟩
    dsimp only at hc1 hc2
    rw [hc1, hc2]
    constructor
    · apply mul_left_cancel₀ hΔ
      rw [mul_zero]
      have h1 : (4 * conicA Q * conicC Q - conicB Q ^ 2) *
          ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
            (4 * conicA Q * conicC Q - conicB Q ^ 2)) =
          conicB Q * conicE Q - 2 * conicC Q * conicD Q := mul_div_cancel₀ _ hΔ
      have h2 : (4 * conicA Q * conicC Q - conicB Q ^ 2) *
          ((conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
            (4 * conicA Q * conicC Q - conicB Q ^ 2)) =
          conicB Q * conicD Q - 2 * conicA Q * conicE Q := mul_div_cancel₀ _ hΔ
      calc (4 * conicA Q * conicC Q - conicB Q ^ 2) *
            (2 * conicA Q * ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
              (4 * conicA Q * conicC Q - conicB Q ^ 2)) +
              conicB Q * ((conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
                (4 * conicA Q * conicC Q - conicB Q ^ 2)) + conicD Q)
          = 2 * conicA Q * ((4 * conicA Q * conicC Q - conicB Q ^ 2) *
              ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
                (4 * conicA Q * conicC Q - conicB Q ^ 2))) +
            conicB Q * ((4 * conicA Q * conicC Q - conicB Q ^ 2) *
              ((conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
                (4 * conicA Q * conicC Q - conicB Q ^ 2))) +
            (4 * conicA Q * conicC Q - conicB Q ^ 2) * conicD Q := by ring
        _ = 0 := by rw [h1, h2]; ring
    · apply mul_left_cancel₀ hΔ
      rw [mul_zero]
      have h1 : (4 * conicA Q * conicC Q - conicB Q ^ 2) *
          ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
            (4 * conicA Q * conicC Q - conicB Q ^ 2)) =
          conicB Q * conicE Q - 2 * conicC Q * conicD Q := mul_div_cancel₀ _ hΔ
      have h2 : (4 * conicA Q * conicC Q - conicB Q ^ 2) *
          ((conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
            (4 * conicA Q * conicC Q - conicB Q ^ 2)) =
          conicB Q * conicD Q - 2 * conicA Q * conicE Q := mul_div_cancel₀ _ hΔ
      calc (4 * conicA Q * conicC Q - conicB Q ^ 2) *
            (conicB Q * ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
              (4 * conicA Q * conicC Q - conicB Q ^ 2)) +
              2 * conicC Q * ((conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
                (4 * conicA Q * conicC Q - conicB Q ^ 2)) + conicE Q)
          = conicB Q * ((4 * conicA Q * conicC Q - conicB Q ^ 2) *
              ((conicB Q * conicE Q - 2 * conicC Q * conicD Q) /
                (4 * conicA Q * conicC Q - conicB Q ^ 2))) +
            2 * conicC Q * ((4 * conicA Q * conicC Q - conicB Q ^ 2) *
              ((conicB Q * conicD Q - 2 * conicA Q * conicE Q) /
                (4 * conicA Q * conicC Q - conicB Q ^ 2))) +
            (4 * conicA Q * conicC Q - conicB Q ^ 2) * conicE Q := by ring
        _ = 0 := by rw [h1, h2]; ring

/-- A central GAC conic has its centre at the origin iff `Q 3 = 0` and `Q 4 = 0`. -/
theorem theorem_centred {Q : Fin 8 → ℝ} (hQ : IsCentralConic Q) :
    IsConicCentre Q (0, 0) ↔ Q 3 = 0 ∧ Q 4 = 0 := by
  rw [isConicCentre_iff_eq_conicCentre hQ, Prod.ext_iff, conicCentre_apply]
  have hΔ : 4 * conicA Q * conicC Q - conicB Q ^ 2 ≠ 0 := hQ
  simp only [conicD_apply, conicE_apply]
  constructor
  · rintro ⟨hx, hy⟩
    have hx' : conicB Q * Q 4 - 2 * conicC Q * Q 3 = 0 :=
      (div_eq_zero_iff.mp hx.symm).resolve_right hΔ
    have hy' : conicB Q * Q 3 - 2 * conicA Q * Q 4 = 0 :=
      (div_eq_zero_iff.mp hy.symm).resolve_right hΔ
    have hD : (4 * conicA Q * conicC Q - conicB Q ^ 2) * Q 3 = 0 := by
      have hcomb :
          (4 * conicA Q * conicC Q - conicB Q ^ 2) * Q 3 =
            -(2 * conicA Q) * (conicB Q * Q 4 - 2 * conicC Q * Q 3) -
              conicB Q * (conicB Q * Q 3 - 2 * conicA Q * Q 4) := by ring
      rw [hcomb, hx', hy']
      ring
    have hE : (4 * conicA Q * conicC Q - conicB Q ^ 2) * Q 4 = 0 := by
      have hcomb :
          (4 * conicA Q * conicC Q - conicB Q ^ 2) * Q 4 =
            -(2 * conicC Q) * (conicB Q * Q 3 - 2 * conicA Q * Q 4) -
              conicB Q * (conicB Q * Q 4 - 2 * conicC Q * Q 3) := by ring
      rw [hcomb, hx', hy']
      ring
    exact ⟨(mul_eq_zero.mp hD).resolve_left hΔ, (mul_eq_zero.mp hE).resolve_left hΔ⟩
  · rintro ⟨h3, h4⟩
    rw [h3, h4]
    simp

/-- A central GAC conic is both origin-centred and axes-aligned iff `Q 0`, `Q 3`, and `Q 4` all
vanish. -/
theorem theorem_aligned_centred {Q : Fin 8 → ℝ} (hQ : IsCentralConic Q) :
    (IsConicCentre Q (0, 0) ∧ IsAxesAligned Q) ↔ Q 0 = 0 ∧ Q 3 = 0 ∧ Q 4 = 0 := by
  rw [theorem_centred hQ, theorem_aligned]
  tauto

/-- Concrete counterexample refuting the printed sign swap in the diagonal conic-matrix
inner-product extraction formulas (`q_{11} = Q · (1/2) (n_+ - n_-)` and
`q_{22} = Q · (1/2) (n_+ + n_-)`): the unit-norm axes-aligned origin-centred real ellipse
`Q = ipnsConic 0 (3 / 8) (1 / 2) 0 0 (-1)` (representing `7 x² + y² = 16`, passing through
`(0, 4)`) satisfies all IPNS, unit-norm, central, axes-aligned, and origin-centred hypotheses,
while both literal formulas fail (`-7 / 16 ≠ -1 / 16`). -/
theorem conicMatrix_diag_inner_counterexample :
    ∃ Q : Fin 8 → ℝ,
      IsIPNSConic Q ∧ gacInner Q Q = 1 ∧ IsCentralConic Q ∧ IsAxesAligned Q ∧
      IsConicCentre Q (0, 0) ∧ conicEval Q (0, 4) = 0 ∧
      conicMatrix Q 0 0 ≠
        gacInner Q ((1 / 2 : ℝ) • (Pi.single (5 : Fin 8) 1 - Pi.single (6 : Fin 8) 1)) ∧
      conicMatrix Q 1 1 ≠
        gacInner Q ((1 / 2 : ℝ) • (Pi.single (5 : Fin 8) 1 + Pi.single (6 : Fin 8) 1)) := by
  refine ⟨ipnsConic 0 (3 / 8) (1 / 2) 0 0 (-1), isIPNSConic_ipnsConic _ _ _ _ _ _, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [gacInner_eq]; simp; norm_num
  · rw [isCentralConic_iff]; simp; norm_num
  · rw [theorem_aligned]; simp
  · rw [theorem_centred (by rw [isCentralConic_iff]; simp; norm_num)]; simp
  · rw [conicEval_eq]; simp; norm_num
  · rw [conicMatrix_apply, gacInner_eq]; simp [conicA_apply]; norm_num
  · rw [conicMatrix_apply, gacInner_eq]; simp [conicC_apply]; norm_num

/-! ## Section 6: CRA Metric Submatrices `B_c`, `B_c^0` and GAC Data Matrix `P` -/

/-- The `4 × 4` CRA metric submatrix `B_c` occupying the middle block of `gacMetricMatrix`. -/
def craMetricMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 3 | 3, 0 => -1
    | 1, 1 | 2, 2 => 1
    | _, _ => 0

/-- Definitional equation for `craMetricMatrix`. -/
theorem craMetricMatrix_def :
    craMetricMatrix =
      Matrix.of fun i j : Fin 4 ↦
        match i.val, j.val with
        | 0, 3 | 3, 0 => (-1 : ℝ)
        | 1, 1 | 2, 2 => 1
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `craMetricMatrix`. -/
theorem craMetricMatrix_apply (i j : Fin 4) :
    craMetricMatrix i j =
      match i.val, j.val with
      | 0, 3 | 3, 0 => (-1 : ℝ)
      | 1, 1 | 2, 2 => 1
      | _, _ => 0 := by rfl

/-- `craMetricMatrix` is symmetric. -/
theorem craMetricMatrix_isSymm : craMetricMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [craMetricMatrix_apply]

/-- `craMetricMatrix` is Hermitian. -/
theorem craMetricMatrix_isHermitian : craMetricMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact craMetricMatrix_isSymm.eq

/-- `craMetricMatrix` is involutory: `B_c * B_c = 1`. -/
theorem craMetricMatrix_mul_self : craMetricMatrix * craMetricMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, craMetricMatrix_apply]

/-- The quadratic form of `craMetricMatrix` takes strictly positive values. -/
theorem craMetricMatrix_exists_pos :
    ∃ v : Fin 4 → ℝ, 0 < v ⬝ᵥ (craMetricMatrix *ᵥ v) := by
  refine ⟨![0, 1, 0, 0], ?_⟩
  simp [dotProduct, mulVec, Fin.sum_univ_four, craMetricMatrix_apply]

/-- The `2 × 2` reduced CRA metric submatrix `B_c^0` for origin-centred conics. -/
def craCentredMetricMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 | 1, 0 => -1
    | _, _ => 0

/-- Definitional equation for `craCentredMetricMatrix`. -/
theorem craCentredMetricMatrix_def :
    craCentredMetricMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i.val, j.val with
        | 0, 1 | 1, 0 => (-1 : ℝ)
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `craCentredMetricMatrix`. -/
theorem craCentredMetricMatrix_apply (i j : Fin 2) :
    craCentredMetricMatrix i j =
      match i.val, j.val with
      | 0, 1 | 1, 0 => (-1 : ℝ)
      | _, _ => 0 := by rfl

/-- `craCentredMetricMatrix` is symmetric. -/
theorem craCentredMetricMatrix_isSymm : craCentredMetricMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [craCentredMetricMatrix_apply]

/-- `craCentredMetricMatrix` is Hermitian. -/
theorem craCentredMetricMatrix_isHermitian : craCentredMetricMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact craCentredMetricMatrix_isSymm.eq

/-- `craCentredMetricMatrix` is involutory: `B_c^0 * B_c^0 = 1`. -/
theorem craCentredMetricMatrix_mul_self :
    craCentredMetricMatrix * craCentredMetricMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, craCentredMetricMatrix_apply]

/-- Explicit formula for the quadratic form of `craCentredMetricMatrix`. -/
theorem craCentredMetricMatrix_quadForm (v : Fin 2 → ℝ) :
    v ⬝ᵥ (craCentredMetricMatrix *ᵥ v) = -2 * v 0 * v 1 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two, craCentredMetricMatrix_apply]
  ring

/-- The quadratic form of `craCentredMetricMatrix` takes strictly positive values. -/
theorem craCentredMetricMatrix_exists_pos :
    ∃ v : Fin 2 → ℝ, 0 < v ⬝ᵥ (craCentredMetricMatrix *ᵥ v) := by
  refine ⟨![1, -1], ?_⟩
  rw [craCentredMetricMatrix_quadForm]
  norm_num

/-- Exact coordinate vector of `B *ᵥ C(p)` for an embedded point `p ∈ ℝ²`. -/
theorem gacMetricMatrix_mulVec_gacEmbed (p : ℝ × ℝ) :
    gacMetricMatrix *ᵥ gacEmbed p =
      ![-(p.1 * p.2), -((p.1 ^ 2 - p.2 ^ 2) / 2), -((p.1 ^ 2 + p.2 ^ 2) / 2),
        p.1, p.2, -1, 0, 0] := by
  rw [gacMetricMatrix_mulVec]
  ext i
  fin_cases i <;> simp

/-- The `8 × 8` GAC conic-fitting data matrix `P = ∑_i (B P_i)(B P_i)ᵀ`. -/
def gacDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  ∑ i : Fin N,
    Matrix.vecMulVec (gacMetricMatrix *ᵥ gacEmbed (pts i))
      (gacMetricMatrix *ᵥ gacEmbed (pts i))

/-- Definitional equation for `gacDataMatrix`. -/
theorem gacDataMatrix_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    gacDataMatrix pts =
      ∑ i : Fin N,
        Matrix.vecMulVec (gacMetricMatrix *ᵥ gacEmbed (pts i))
          (gacMetricMatrix *ᵥ gacEmbed (pts i)) := by rfl

/-- Entrywise evaluation of `gacDataMatrix`. -/
theorem gacDataMatrix_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (j k : Fin 8) :
    gacDataMatrix pts j k =
      ∑ i : Fin N,
        (gacMetricMatrix *ᵥ gacEmbed (pts i)) j *
          (gacMetricMatrix *ᵥ gacEmbed (pts i)) k := by
  simp [gacDataMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The conic fitting objective function `Q ↦ ∑_i (C(p_i) · Q)²`. -/
def gacCost {N : ℕ} (pts : Fin N → ℝ × ℝ) (Q : Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin N, (gacInner (gacEmbed (pts i)) Q) ^ 2

/-- Definitional equation for `gacCost`. -/
theorem gacCost_def {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    gacCost pts = fun Q ↦ ∑ i : Fin N, (gacInner (gacEmbed (pts i)) Q) ^ 2 := by rfl

/-- Evaluation of `gacCost`. -/
@[simp]
theorem gacCost_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (Q : Fin 8 → ℝ) :
    gacCost pts Q = ∑ i : Fin N, (gacInner (gacEmbed (pts i)) Q) ^ 2 := by rfl

/-- The GAC fitting cost equals the quadratic form `Qᵀ P Q`. -/
theorem gacCost_eq_quadForm {N : ℕ} (pts : Fin N → ℝ × ℝ) (Q : Fin 8 → ℝ) :
    gacCost pts Q = Q ⬝ᵥ (gacDataMatrix pts *ᵥ Q) := by
  rw [gacCost_apply, gacDataMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gacInner_comm, gacInner_apply, Matrix.vecMulVec_mulVec, dotProduct_smul,
    op_smul_eq_mul, dotProduct_comm]
  ring

/-- The GAC data matrix `P` is symmetric. -/
theorem gacDataMatrix_isSymm {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (gacDataMatrix pts).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, gacDataMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The GAC data matrix `P` is Hermitian. -/
theorem gacDataMatrix_isHermitian {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (gacDataMatrix pts).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (gacDataMatrix_isSymm pts).eq

/-- The GAC data matrix `P` is positive semidefinite. -/
theorem gacDataMatrix_posSemidef {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (gacDataMatrix pts).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gacDataMatrix_isHermitian pts) ?_
  intro Q
  simp only [star_trivial]
  rw [← gacCost_eq_quadForm, gacCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Row 6 of `gacDataMatrix` vanishes identically. -/
theorem gacDataMatrix_row_six_zero {N : ℕ} (pts : Fin N → ℝ × ℝ) (j : Fin 8) :
    gacDataMatrix pts 6 j = 0 := by
  rw [gacDataMatrix_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [gacMetricMatrix_mulVec_gacEmbed]
  simp

/-- Row 7 of `gacDataMatrix` vanishes identically. -/
theorem gacDataMatrix_row_seven_zero {N : ℕ} (pts : Fin N → ℝ × ℝ) (j : Fin 8) :
    gacDataMatrix pts 7 j = 0 := by
  rw [gacDataMatrix_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [gacMetricMatrix_mulVec_gacEmbed]
  simp

/-- Column 6 of `gacDataMatrix` vanishes identically. -/
theorem gacDataMatrix_col_six_zero {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin 8) :
    gacDataMatrix pts i 6 = 0 := by
  have h := congrFun (congrFun (gacDataMatrix_isSymm pts) 6) i
  simpa [Matrix.transpose_apply, gacDataMatrix_row_six_zero pts i] using h

/-- Column 7 of `gacDataMatrix` vanishes identically. -/
theorem gacDataMatrix_col_seven_zero {N : ℕ} (pts : Fin N → ℝ × ℝ) (i : Fin 8) :
    gacDataMatrix pts i 7 = 0 := by
  have h := congrFun (congrFun (gacDataMatrix_isSymm pts) 7) i
  simpa [Matrix.transpose_apply, gacDataMatrix_row_seven_zero pts i] using h

/-- For an IPNS conic `Q`, the GAC quadratic form `Q · Q` reduces to the `4 × 4` CRA quadratic
form on its middle four coordinates `(Q 2, Q 3, Q 4, Q 5)`. -/
theorem gacInner_ipns_eq_cra {Q : Fin 8 → ℝ} (hQ : IsIPNSConic Q) :
    gacInner Q Q =
      (fun i : Fin 4 ↦ Q ⟨i.val + 2, by omega⟩) ⬝ᵥ
        (craMetricMatrix *ᵥ fun i : Fin 4 ↦ Q ⟨i.val + 2, by omega⟩) := by
  rcases hQ with ⟨h6, h7⟩
  rw [gacInner_eq, h6, h7]
  simp [dotProduct, mulVec, Fin.sum_univ_four, craMetricMatrix_apply]
  ring

/-- For an origin-centred IPNS conic `Q` (`Q 3 = 0`, `Q 4 = 0`), `Q · Q` reduces to the `2 × 2`
quadratic form of `craCentredMetricMatrix` on `(Q 2, Q 5)`. -/
theorem gacInner_ipns_centred_eq_cra {Q : Fin 8 → ℝ} (hQ : IsIPNSConic Q)
    (h3 : Q 3 = 0) (h4 : Q 4 = 0) :
    gacInner Q Q = ![Q 2, Q 5] ⬝ᵥ (craCentredMetricMatrix *ᵥ ![Q 2, Q 5]) := by
  rcases hQ with ⟨h6, h7⟩
  rw [gacInner_eq, craCentredMetricMatrix_quadForm, h3, h4, h6, h7]
  simp
  ring

/-- Closed-form evaluation of `Q · Q` for an origin-centred IPNS conic. -/
theorem gacInner_ipns_centred_eq {Q : Fin 8 → ℝ} (hQ : IsIPNSConic Q)
    (h3 : Q 3 = 0) (h4 : Q 4 = 0) :
    gacInner Q Q = -2 * Q 2 * Q 5 := by
  rw [gacInner_ipns_centred_eq_cra hQ h3 h4, craCentredMetricMatrix_quadForm]
  simp

end

end

end Papers.arxiv_2103_14072
