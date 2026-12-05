module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Geth, James Foster, "Improving
   Optimal Power Flow Relaxations Using 3-Cycle Second-Order Cone Constraints",
   arXiv:2104.06695, https://arxiv.org/abs/2104.06695. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Conic.ComplexKimKojima
public import Papers.arxiv_2104_06695.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Complex Kim–Kojima–Yamashita SDP-to-SOC Relaxation (`arXiv:2104.06695`, Section 2)

Formalization of Section 2 (`UnbalancedSDPSOC.tex`, lines 355–397) of Geth and Foster
(`arXiv:2104.06695`), placed strictly inside `namespace Papers.arxiv_2104_06695`.

This module recalls the canonical complex Kim–Kojima–Yamashita relaxation from
`PaperLib.Optimization.Conic.ComplexKimKojima` (including `posSemidef_mul_conjTranspose_self`,
`exists_eq_mul_conjTranspose_of_posSemidef`, `kimKojima_ineq`, and `kimKojima_ineq_diag`) and
establishes the paper's Frobenius inner product identities, matrix-product inequality,
real/imaginary expanded formulations, and a non-degenerate complex witness under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2104_06695

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius

/-! ### Transparent recalls from `PaperLib.Optimization.Conic.ComplexKimKojima` -/

/-- Block-partitioned Hermitian matrix `[[α, aᴴ], [a, A]]` on `Unit ⊕ n`. -/
abbrev hermBlockPartition := @Matrix.hermBlockPartition

/-- Definitional formula for `hermBlockPartition`. -/
theorem hermBlockPartition_def {n : Type*} (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) :
    hermBlockPartition α a A =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (α : ℂ)) (Matrix.of fun _ j ↦ star (a j))
        (Matrix.of fun i _ ↦ a i) A :=
  Matrix.hermBlockPartition_def α a A

/-- Top-left scalar corner entry of `hermBlockPartition`. -/
@[simp, grind =] theorem hermBlockPartition_inl_inl {n : Type*} (α : ℝ) (a : n → ℂ)
    (A : Matrix n n ℂ) (u v : Unit) :
    hermBlockPartition α a A (Sum.inl u) (Sum.inl v) = (α : ℂ) :=
  Matrix.hermBlockPartition_inl_inl α a A u v

/-- Top-right row entry of `hermBlockPartition`. -/
@[simp, grind =] theorem hermBlockPartition_inl_inr {n : Type*} (α : ℝ) (a : n → ℂ)
    (A : Matrix n n ℂ) (u : Unit) (j : n) :
    hermBlockPartition α a A (Sum.inl u) (Sum.inr j) = star (a j) :=
  Matrix.hermBlockPartition_inl_inr α a A u j

/-- Bottom-left column entry of `hermBlockPartition`. -/
@[simp, grind =] theorem hermBlockPartition_inr_inl {n : Type*} (α : ℝ) (a : n → ℂ)
    (A : Matrix n n ℂ) (i : n) (v : Unit) :
    hermBlockPartition α a A (Sum.inr i) (Sum.inl v) = a i :=
  Matrix.hermBlockPartition_inr_inl α a A i v

/-- Bottom-right trailing block entry of `hermBlockPartition`. -/
@[simp, grind =] theorem hermBlockPartition_inr_inr {n : Type*} (α : ℝ) (a : n → ℂ)
    (A : Matrix n n ℂ) (i j : n) :
    hermBlockPartition α a A (Sum.inr i) (Sum.inr j) = A i j :=
  Matrix.hermBlockPartition_inr_inr α a A i j

/-- `hermBlockPartition α a A` is Hermitian if and only if `A` is Hermitian. -/
theorem isHermitian_hermBlockPartition_iff {n : Type*} (α : ℝ) (a : n → ℂ)
    (A : Matrix n n ℂ) :
    (hermBlockPartition α a A).IsHermitian ↔ A.IsHermitian :=
  Matrix.isHermitian_hermBlockPartition_iff α a A

/-- If `hermBlockPartition α a A` is positive semidefinite, then `0 ≤ α`. -/
theorem alpha_nonneg_of_posSemidef_hermBlockPartition {n : Type*}
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) : 0 ≤ α :=
  Matrix.alpha_nonneg_of_posSemidef_hermBlockPartition hM

/-- If `hermBlockPartition α a A` is positive semidefinite, then `A` is positive semidefinite. -/
theorem posSemidef_block_of_posSemidef_hermBlockPartition {n : Type*}
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) : A.PosSemidef :=
  Matrix.posSemidef_block_of_posSemidef_hermBlockPartition hM

/-- Quadratic form expansion of `hermBlockPartition α a A` on a block vector `(t, x)`. -/
theorem hermBlockPartition_quadForm {n : Type*} [Fintype n]
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (t : ℂ) (x : n → ℂ) :
    let v : Unit ⊕ n → ℂ := Sum.elim (fun _ ↦ t) x
    star v ⬝ᵥ (hermBlockPartition α a A *ᵥ v) =
      (α : ℂ) * (star t * t) + star t * (star a ⬝ᵥ x) + (star x ⬝ᵥ a) * t +
        star x ⬝ᵥ (A *ᵥ x) :=
  Matrix.hermBlockPartition_quadForm α a A t x

/-- Core one-column complex Schur inequality for `hermBlockPartition α a A`. -/
theorem normSq_dotProduct_le_of_posSemidef_hermBlockPartition {n : Type*} [Fintype n]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (x : n → ℂ) :
    Complex.normSq (star x ⬝ᵥ a) ≤ α * (star x ⬝ᵥ (A *ᵥ x)).re :=
  Matrix.normSq_dotProduct_le_of_posSemidef_hermBlockPartition hM x

/-- Every Gram product `c * cᴴ` of a complex matrix `c` is positive semidefinite. -/
theorem posSemidef_mul_conjTranspose_self {n : Type*} [Finite n] {q : Type*} [Fintype q]
    (c : Matrix n q ℂ) : (c * cᴴ).PosSemidef :=
  Matrix.posSemidef_mul_conjTranspose_self c

/-- Every complex positive semidefinite matrix `C` factors as `C = c * cᴴ`. -/
theorem exists_eq_mul_conjTranspose_of_posSemidef {n : Type*} [Fintype n] {C : Matrix n n ℂ}
    (hC : C.PosSemidef) : ∃ c : Matrix n n ℂ, C = c * cᴴ :=
  Matrix.exists_eq_mul_conjTranspose_of_posSemidef hC

/-- Complex Kim–Kojima–Yamashita inequality via `Matrix.hermTraceInner`. -/
theorem kimKojima_ineq {n : Type*} [Fintype n] {q : Type*} [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * Matrix.hermTraceInner (c * cᴴ) A :=
  Matrix.kimKojima_ineq hM c

/-- Frobenius inner product form of the complex Kim–Kojima–Yamashita inequality. -/
theorem kimKojima_ineq_inner {n : Type*} [Fintype n] {q : Type*} [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * (inner ℂ (c * cᴴ) A).re :=
  Matrix.kimKojima_ineq_inner hM c

/-- Matrix-parameter form of the complex Kim–Kojima–Yamashita inequality. -/
theorem kimKojima_ineq_of_posSemidef {n : Type*} [Fintype n]
    {α : ℝ} {a : n → ℂ} {A C : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (hC : C.PosSemidef) :
    (star a ⬝ᵥ (C *ᵥ a)).re ≤ α * Matrix.hermTraceInner C A :=
  Matrix.kimKojima_ineq_of_posSemidef hM hC

/-- Complex-ordered Kim–Kojima–Yamashita inequality in `ℂ`. -/
theorem kimKojima_ineq_complex {n : Type*} [Fintype n] {q : Type*} [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    star (cᴴ *ᵥ a) ⬝ᵥ (cᴴ *ᵥ a) ≤ (α : ℂ) * inner ℂ (c * cᴴ) A :=
  Matrix.kimKojima_ineq_complex hM c

/-- Embedding of the Kim–Kojima–Yamashita constraint into `ProperCone.rotatedSecondOrderCone`. -/
noncomputable abbrev kimKojimaRotatedVec := @Matrix.kimKojimaRotatedVec

/-- Definitional formula for `kimKojimaRotatedVec`. -/
theorem kimKojimaRotatedVec_def {n q : Type*} [Fintype n] [Fintype q]
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    kimKojimaRotatedVec α a A c =
      WithLp.toLp 2
        (WithLp.toLp 2 (α, Matrix.hermTraceInner (c * cᴴ) A / 2),
          WithLp.toLp 2 fun kb : q × Bool ↦
            if kb.2 then ((cᴴ *ᵥ a) kb.1).im else ((cᴴ *ᵥ a) kb.1).re) :=
  Matrix.kimKojimaRotatedVec_def α a A c

/-- First scalar coordinate of `kimKojimaRotatedVec`. -/
@[simp, grind =] theorem kimKojimaRotatedVec_fst_fst {n q : Type*} [Fintype n] [Fintype q]
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    (kimKojimaRotatedVec α a A c).fst.fst = α :=
  Matrix.kimKojimaRotatedVec_fst_fst α a A c

/-- Second scalar coordinate of `kimKojimaRotatedVec`. -/
@[simp, grind =] theorem kimKojimaRotatedVec_fst_snd {n q : Type*} [Fintype n] [Fintype q]
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    (kimKojimaRotatedVec α a A c).fst.snd = Matrix.hermTraceInner (c * cᴴ) A / 2 :=
  Matrix.kimKojimaRotatedVec_fst_snd α a A c

/-- Spatial coordinate evaluation of `kimKojimaRotatedVec`. -/
@[simp, grind =] theorem kimKojimaRotatedVec_snd_apply {n q : Type*} [Fintype n] [Fintype q]
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) (kb : q × Bool) :
    (kimKojimaRotatedVec α a A c).snd.ofLp kb =
      if kb.2 then ((cᴴ *ᵥ a) kb.1).im else ((cᴴ *ᵥ a) kb.1).re :=
  Matrix.kimKojimaRotatedVec_snd_apply α a A c kb

/-- Membership equivalence in `ProperCone.rotatedSecondOrderCone` for `kimKojimaRotatedVec`. -/
theorem mem_rotatedSecondOrderCone_kimKojimaRotatedVec_iff {n q : Type*} [Fintype n] [Fintype q]
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    kimKojimaRotatedVec α a A c ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (q × Bool)) ↔
      0 ≤ α ∧ 0 ≤ Matrix.hermTraceInner (c * cᴴ) A ∧
        ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * Matrix.hermTraceInner (c * cᴴ) A :=
  Matrix.mem_rotatedSecondOrderCone_kimKojimaRotatedVec_iff α a A c

/-- Positive semidefinite block partitions satisfy the rotated second-order cone constraint. -/
theorem kimKojima_mem_rotatedSecondOrderCone {n q : Type*} [Fintype n] [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    kimKojimaRotatedVec α a A c ∈
      ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (q × Bool)) :=
  Matrix.kimKojima_mem_rotatedSecondOrderCone hM c

/-- Positive semidefinite block partitions satisfy the Lorentz second-order cone constraint. -/
theorem kimKojima_mem_secondOrderCone {n q : Type*} [Fintype n] [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (q × Bool))
        (kimKojimaRotatedVec α a A c) ∈
      ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (q × Bool))) :=
  Matrix.kimKojima_mem_secondOrderCone hM c

/-- Permuting any diagonal pivot `k` of `M ⪰ 0` to the top-left preserves positive
semidefiniteness. -/
theorem posSemidef_hermBlockPartition_pivot {ι : Type*}
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (k : ι) :
    (hermBlockPartition (M k k).re (fun i : {i : ι // i ≠ k} ↦ M i.1 k)
      (M.submatrix Subtype.val Subtype.val)).PosSemidef :=
  Matrix.posSemidef_hermBlockPartition_pivot hM k

/-- Arbitrary-pivot Kim–Kojima–Yamashita inequality after permuting diagonal pivot `k`. -/
theorem kimKojima_ineq_diag {ι q : Type*} [Fintype ι] [DecidableEq ι] [Fintype q]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (k : ι) (c : Matrix {i : ι // i ≠ k} q ℂ) :
    ∑ l : q, Complex.normSq ((cᴴ *ᵥ fun i : {i : ι // i ≠ k} ↦ M i.1 k) l) ≤
      (M k k).re * Matrix.hermTraceInner (c * cᴴ) (M.submatrix Subtype.val Subtype.val) :=
  Matrix.kimKojima_ineq_diag hM k c

/-- Arbitrary-pivot Kim–Kojima–Yamashita inequality for `M ∈ ProperCone.hermPsdCone ι`. -/
theorem kimKojima_ineq_hermPsdCone_diag {ι q : Type*} [Fintype ι] [DecidableEq ι] [Fintype q]
    {M : Matrix.HermFrobenius ι} (hM : M ∈ ProperCone.hermPsdCone ι)
    (k : ι) (c : Matrix {i : ι // i ≠ k} q ℂ) :
    ∑ l : q, Complex.normSq ((cᴴ *ᵥ fun i : {i : ι // i ≠ k} ↦ M.toMatrix i.1 k) l) ≤
      (M.toMatrix k k).re *
        Matrix.hermTraceInner (c * cᴴ) (M.toMatrix.submatrix Subtype.val Subtype.val) :=
  Matrix.kimKojima_ineq_hermPsdCone_diag hM k c

/-- Exact equality in the Kim–Kojima–Yamashita inequality for rank-one outer products. -/
theorem kimKojima_eq_of_outer {n q : Type*} [Fintype n] [Fintype q]
    (u₀ : ℂ) (u : n → ℂ) (c : Matrix n q ℂ) :
    let α : ℝ := Complex.normSq u₀
    let a : n → ℂ := fun i ↦ u i * star u₀
    let A : Matrix n n ℂ := Matrix.vecMulVec u (star u)
    ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) = α * Matrix.hermTraceInner (c * cᴴ) A :=
  Matrix.kimKojima_eq_of_outer u₀ u c

/-! ### Section 2 Frobenius inner product and real-arithmetic identities -/

section Section2

/-- For Hermitian complex matrices `C` and `A`, the complex Frobenius inner product `inner ℂ C A`
equals the real trace pairing `Matrix.hermTraceInner C A` embedded in `ℂ`. -/
theorem inner_frob_eq_ofReal_hermTraceInner {n : Type*} [Fintype n] {C A : Matrix n n ℂ}
    (hC : C.IsHermitian) (hA : A.IsHermitian) :
    inner ℂ C A = ((Matrix.hermTraceInner C A : ℝ) : ℂ) := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hC.eq, Matrix.hermTraceInner_def]
  have him : ((C * A).trace).im = 0 := by
    have hconj : star (C * A).trace = (C * A).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hC.eq,
        Matrix.trace_mul_comm]
    have him' : -(C * A).trace.im = (C * A).trace.im := by
      simpa [RCLike.star_def, Complex.conj_im] using congrArg Complex.im hconj
    linarith
  exact Complex.ext rfl (by simp [him])

/-- For positive semidefinite Hermitian matrices `C` and `A`, the Frobenius inner product
`inner ℂ C A` is nonnegative in the complex partial order (`\eqref{eq_frob_def}`). -/
theorem inner_frob_nonneg_of_posSemidef {n : Type*} [Fintype n] {C A : Matrix n n ℂ}
    (hC : C.PosSemidef) (hA : A.PosSemidef) : 0 ≤ inner ℂ C A := by
  rw [inner_frob_eq_ofReal_hermTraceInner hC.isHermitian hA.isHermitian, Complex.zero_le_real]
  exact hC.hermTraceInner_nonneg hA

/-- Real part form of `inner_frob_nonneg_of_posSemidef`: `0 ≤ (inner ℂ C A).re`. -/
theorem inner_frob_re_nonneg_of_posSemidef {n : Type*} [Fintype n] {C A : Matrix n n ℂ}
    (hC : C.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (inner ℂ C A).re := by
  rw [inner_frob_eq_ofReal_hermTraceInner hC.isHermitian hA.isHermitian, Complex.ofReal_re]
  exact hC.hermTraceInner_nonneg hA

/-- Matrix-product form of the Kim–Kojima–Yamashita inequality (`\eqref{eq_kimkojima_result}`):
`((cᴴ a)ᴴ (cᴴ a))_{(), ()} ≤ α * inner ℂ (c * cᴴ) A`. -/
theorem kimKojima_ineq_matrix {n q : Type*} [Fintype n] [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    ((cᴴ * Matrix.of fun i _ ↦ a i)ᴴ * (cᴴ * Matrix.of fun i _ ↦ a i)) () () ≤
      (α : ℂ) * inner ℂ (c * cᴴ) A := by
  have hlhs : ((cᴴ * Matrix.of fun i _ ↦ a i)ᴴ * (cᴴ * Matrix.of fun i _ ↦ a i)) () () =
      star (cᴴ *ᵥ a) ⬝ᵥ (cᴴ *ᵥ a) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Pi.star_apply]
  rw [hlhs]
  exact kimKojima_ineq_complex hM c

/-- Decomposition of the complex Frobenius inner product of Hermitian matrices into real
Frobenius inner products of real and imaginary parts (`UnbalancedSDPSOC.tex`, line 391). -/
theorem inner_frob_eq_real_imag {n : Type*} [Fintype n] {C A : Matrix n n ℂ}
    (hC : C.IsHermitian) (hA : A.IsHermitian) :
    inner ℂ C A =
      ((inner ℝ (C.map Complex.re) (A.map Complex.re) +
        inner ℝ (C.map Complex.im) (A.map Complex.im) : ℝ) : ℂ) := by
  have hre : (inner ℂ C A).re =
      inner ℝ (C.map Complex.re) (A.map Complex.re) +
        inner ℝ (C.map Complex.im) (A.map Complex.im) := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_inner_eq_sum_conj_mul,
      Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_re, sub_eq_add_neg]
  rw [inner_frob_eq_ofReal_hermTraceInner hC hA]
  have htr : Matrix.hermTraceInner C A = (inner ℂ C A).re := by
    rw [inner_frob_eq_ofReal_hermTraceInner hC hA, Complex.ofReal_re]
  rw [htr, hre]

/-- Real part of `cᴴ *ᵥ a` expanded in terms of real and imaginary parts
(`UnbalancedSDPSOC.tex`, line 394). -/
theorem conjTranspose_mulVec_re_eq {n q : Type*} [Fintype n]
    (c : Matrix n q ℂ) (a : n → ℂ) (k : q) :
    ((cᴴ *ᵥ a) k).re =
      ((c.map Complex.re)ᵀ *ᵥ (fun i ↦ (a i).re) +
        (c.map Complex.im)ᵀ *ᵥ (fun i ↦ (a i).im)) k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.add_apply,
    Matrix.transpose_apply, Matrix.map_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]

/-- Imaginary part of `cᴴ *ᵥ a` expanded in terms of real and imaginary parts
(`UnbalancedSDPSOC.tex`, line 395). -/
theorem conjTranspose_mulVec_im_eq {n q : Type*} [Fintype n]
    (c : Matrix n q ℂ) (a : n → ℂ) (k : q) :
    ((cᴴ *ᵥ a) k).im =
      ((c.map Complex.re)ᵀ *ᵥ (fun i ↦ (a i).im) -
        (c.map Complex.im)ᵀ *ᵥ (fun i ↦ (a i).re)) k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.sub_apply,
    Matrix.transpose_apply, Matrix.map_apply, RCLike.star_def, Complex.im_sum, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

/-- Expanded real-arithmetic form of the Kim–Kojima–Yamashita inequality
(`\eqref{eq_kimkojima_result}`, `UnbalancedSDPSOC.tex`, lines 387–396). -/
theorem kimKojima_ineq_re_im {n q : Type*} [Fintype n] [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    ∑ k : q,
      (((c.map Complex.re)ᵀ *ᵥ (fun i ↦ (a i).re) +
          (c.map Complex.im)ᵀ *ᵥ (fun i ↦ (a i).im)) k ^ 2 +
        ((c.map Complex.re)ᵀ *ᵥ (fun i ↦ (a i).im) -
          (c.map Complex.im)ᵀ *ᵥ (fun i ↦ (a i).re)) k ^ 2) ≤
      α * (inner ℝ ((c * cᴴ).map Complex.re) (A.map Complex.re) +
        inner ℝ ((c * cᴴ).map Complex.im) (A.map Complex.im)) := by
  have hlhs : ∀ k : q,
      ((c.map Complex.re)ᵀ *ᵥ (fun i ↦ (a i).re) +
          (c.map Complex.im)ᵀ *ᵥ (fun i ↦ (a i).im)) k ^ 2 +
        ((c.map Complex.re)ᵀ *ᵥ (fun i ↦ (a i).im) -
          (c.map Complex.im)ᵀ *ᵥ (fun i ↦ (a i).re)) k ^ 2 =
      Complex.normSq ((cᴴ *ᵥ a) k) := by
    intro k
    rw [← conjTranspose_mulVec_re_eq, ← conjTranspose_mulVec_im_eq, Complex.normSq_apply, sq, sq]
  simp_rw [hlhs]
  have hA : A.IsHermitian := (posSemidef_block_of_posSemidef_hermBlockPartition hM).isHermitian
  have hC : (c * cᴴ).IsHermitian := (posSemidef_mul_conjTranspose_self c).isHermitian
  have hrhs : inner ℝ ((c * cᴴ).map Complex.re) (A.map Complex.re) +
      inner ℝ ((c * cᴴ).map Complex.im) (A.map Complex.im) =
      Matrix.hermTraceInner (c * cᴴ) A := by
    have h1 := inner_frob_eq_real_imag hC hA
    rw [inner_frob_eq_ofReal_hermTraceInner hC hA] at h1
    exact (Complex.ofReal_inj.mp h1).symm
  rw [hrhs]
  exact kimKojima_ineq hM c

end Section2

/-! ### Non-degenerate complex witness -/

/-- Non-degenerate complex witness (`n = Fin 2`, `q = Fin 2`, strictly non-real entries)
satisfying `hermBlockPartition`, `kimKojima_ineq`, `kimKojima_mem_rotatedSecondOrderCone`,
`kimKojima_mem_secondOrderCone`, and exact rank-one equality `kimKojima_eq_of_outer`. -/
theorem kimKojima_nondegenerate_witness :
    let u₀ : ℂ := ⟨1, 1⟩
    let u : Fin 2 → ℂ := ![⟨1, 2⟩, ⟨2, -1⟩]
    let α : ℝ := Complex.normSq u₀
    let a : Fin 2 → ℂ := fun i ↦ u i * star u₀
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec u (star u)
    let c : Matrix (Fin 2) (Fin 2) ℂ := !![⟨1, 1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨2, 0⟩]
    0 < α ∧ (a 0).im ≠ 0 ∧ (A 0 1).im ≠ 0 ∧ (c 0 0).im ≠ 0 ∧
      (hermBlockPartition α a A).PosSemidef ∧
      ∑ k : Fin 2, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * Matrix.hermTraceInner (c * cᴴ) A ∧
      kimKojimaRotatedVec α a A c ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2 × Bool)) ∧
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (Fin 2 × Bool))
          (kimKojimaRotatedVec α a A c) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2 × Bool))) ∧
      ∑ k : Fin 2, Complex.normSq ((cᴴ *ᵥ a) k) = α * Matrix.hermTraceInner (c * cᴴ) A := by
  intro u₀ u α a A c
  let uExt : Unit ⊕ Fin 2 → ℂ := Sum.elim (fun _ ↦ u₀) u
  have heq : hermBlockPartition α a A = Matrix.vecMulVec uExt (star uExt) := by
    ext x y
    cases x <;> cases y
    · change (α : ℂ) = u₀ * star u₀
      simp only [α, RCLike.star_def, Complex.mul_conj]
    · change star (a _) = u₀ * star (u _)
      simp only [a, star_mul', star_star, mul_comm]
    · rfl
    · rfl
  have hM : (hermBlockPartition α a A).PosSemidef := by
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star uExt
  have hα : 0 < α := by norm_num [α, u₀, Complex.normSq]
  have ha0 : (a 0).im ≠ 0 := by norm_num [a, u, u₀]
  have hA01 : (A 0 1).im ≠ 0 := by norm_num [A, u, Matrix.vecMulVec_apply]
  have hc00 : (c 0 0).im ≠ 0 := by norm_num [c]
  exact ⟨hα, ha0, hA01, hc00, hM, kimKojima_ineq hM c,
    kimKojima_mem_rotatedSecondOrderCone hM c,
    kimKojima_mem_secondOrderCone hM c,
    kimKojima_eq_of_outer u₀ u c⟩

end Papers.arxiv_2104_06695
