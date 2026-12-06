module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Muller, Elina Robeva, Konstantin
   Usevich, "Robust Eigenvectors of Symmetric Tensors", arXiv:2111.06880 (v3),
   https://arxiv.org/abs/2111.06880, DOI: https://doi.org/10.1137/21M1462052. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2111_06880.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Frobenius Best Rank-One Approximation, Tensor Power Method, and Odeco Tensors

This module formalizes the second half of Section 2 (*Background*) of Tommi Muller, Elina Robeva,
and Konstantin Usevich, *Robust Eigenvectors of Symmetric Tensors*, `arXiv:2111.06880v3`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_06880.tensorInner`, `Papers.arxiv_2111_06880.frobeniusNormSq`,
  `Papers.arxiv_2111_06880.frobeniusNorm`: entrywise Euclidean inner product and Frobenius norm on
  `CubicTensor d n ℝ`, Cauchy–Schwarz and triangle inequalities, and rank-one norm identities.
* `Papers.arxiv_2111_06880.rankOneApprox_criticalPoint_iff_isEuclidEigenpair`: nonzero-amplitude
  scalar-and-tangential critical points of $(c, \mathbf{w}) \mapsto
  \|\mathcal{T} - c \mathbf{w}^{\otimes d}\|_F^2$ on $\mathbb{R} \times S^{n-1}$ coincide with unit
  Euclidean eigenpairs $(c, \mathbf{v})$ with $c = \mathcal{T} \cdot \mathbf{v}^d \ne 0$.
* `Papers.arxiv_2111_06880.tensorPowerMap`, `Papers.arxiv_2111_06880.IsRobustEigenvector`,
  `Papers.arxiv_2111_06880.IsRobustEigenvectorUpToSign`: tensor power method map, smoothness away
  from the vanishing locus, fixed-point characterizations, and robust eigenvectors.
* `Papers.arxiv_2111_06880.IsOdecoDecomp`, `Papers.arxiv_2111_06880.IsOdecoTensor`: orthogonally
  decomposable tensors, `OrthonormalBasis` characterization, symmetric-rank bound
  $\mathrm{rk}_S(\mathcal{T}) \le n$, and concrete `Fin 2` witnesses on `identity 3 2`.

## Source correspondence

* `main_revision1.tex`, Section 2:
  - Best rank-one approximation Eq. (2.2) (`main_revision1.tex:221–225`) -> `tensorInner`,
    `frobeniusNormSq`, `frobeniusNorm`, `frobeniusNormSq_sub_smul_symmRankOne`,
    `deriv_frobeniusNormSq_sub_smul_symmRankOne`,
    `fderiv_frobeniusNormSq_sub_smul_symmRankOne_apply`,
    `rankOneApprox_criticalPoint_iff_isEuclidEigenpair`
  - Tensor power method and robust eigenvectors (`main_revision1.tex:218–230`) -> `tensorPowerMap`,
    `tensorPowerMap_eq_self_iff`, `tensorPowerMap_eq_self_or_neg_iff`, `IsRobustEigenvector`,
    `IsRobustEigenvectorUpToSign`
  - Orthogonally decomposable tensors Eq. (2.3) (`main_revision1.tex:231–235`) ->
    `IsOdecoDecomp`, `IsOdecoTensor`, `isOdecoTensor_iff_exists_orthonormalBasis`,
    `IsOdecoTensor.symmRank_le`, `isOdecoDecomp_diagonal`, `isOdecoTensor_identity`,
    `isRobustEigenvector_identity_three_two_e0`
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2111_06880

open CubicTensor Matrix

/-! ### Section 1: Frobenius norm and best rank-one approximation critical points -/

section FrobeniusRankOneApprox
variable {d n : ℕ}
private lemma dotProduct_ofLp_eq_inner (x y : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℝ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
/-- Entrywise Euclidean inner product `∑ idx, S idx * T idx` of real order-`d` cubic tensors. -/
@[expose] def tensorInner (S T : CubicTensor d n ℝ) : ℝ := ∑ idx : Fin d → Fin n, S idx * T idx
/-- Definitional unfolding of `tensorInner`. -/
theorem tensorInner_def (S T : CubicTensor d n ℝ) :
    tensorInner S T = ∑ idx : Fin d → Fin n, S idx * T idx := rfl
/-- Symmetry of the tensor inner product `tensorInner`. -/
theorem tensorInner_comm (S T : CubicTensor d n ℝ) : tensorInner S T = tensorInner T S :=
  Finset.sum_congr rfl fun idx _ ↦ mul_comm (S idx) (T idx)
/-- Identification of `tensorInner S T` with the `EuclideanSpace ℝ (Fin d → Fin n)` inner
product. -/
theorem tensorInner_eq_inner_toLp (S T : CubicTensor d n ℝ) :
    tensorInner S T = ⟪WithLp.toLp 2 S, WithLp.toLp 2 T⟫_ℝ := by
  simp [tensorInner, PiLp.inner_apply, mul_comm]
/-- Taking the Frobenius inner product of `T` against `symmRankOne d x` evaluates
`T.homogForm x`. -/
theorem tensorInner_symmRankOne_right (T : CubicTensor d n ℝ) (x : Fin n → ℝ) :
    tensorInner T (symmRankOne d x) = T.homogForm x := by
  simp [tensorInner, homogForm_def, symmRankOne_apply]
/-- Squared Frobenius norm `∑ idx, T idx ^ 2` of a real order-`d` cubic tensor `T`. -/
@[expose] def frobeniusNormSq (T : CubicTensor d n ℝ) : ℝ := ∑ idx : Fin d → Fin n, T idx ^ 2
/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def (T : CubicTensor d n ℝ) :
    frobeniusNormSq T = ∑ idx : Fin d → Fin n, T idx ^ 2 := rfl
/-- The self-inner-product `tensorInner T T` equals `frobeniusNormSq T`. -/
theorem tensorInner_self (T : CubicTensor d n ℝ) : tensorInner T T = frobeniusNormSq T := by
  simp [tensorInner, frobeniusNormSq, sq]
/-- Identification of `frobeniusNormSq T` with `‖WithLp.toLp 2 T‖ ^ 2`. -/
theorem frobeniusNormSq_eq_norm_toLp_sq (T : CubicTensor d n ℝ) :
    frobeniusNormSq T = ‖WithLp.toLp 2 T‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← tensorInner_eq_inner_toLp, tensorInner_self]
/-- Nonnegativity of `frobeniusNormSq T`. -/
theorem frobeniusNormSq_nonneg (T : CubicTensor d n ℝ) : 0 ≤ frobeniusNormSq T :=
  Finset.sum_nonneg fun idx _ ↦ sq_nonneg (T idx)
/-- The squared Frobenius norm of the zero tensor is zero. -/
@[simp] theorem frobeniusNormSq_zero : frobeniusNormSq (0 : CubicTensor d n ℝ) = 0 := by
  simp [frobeniusNormSq]
/-- `frobeniusNormSq T = 0` holds if and only if `T = 0`. -/
theorem frobeniusNormSq_eq_zero_iff (T : CubicTensor d n ℝ) : frobeniusNormSq T = 0 ↔ T = 0 := by
  rw [frobeniusNormSq_eq_norm_toLp_sq, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩
/-- Expansion of `frobeniusNormSq (S + T)` via `tensorInner S T`. -/
theorem frobeniusNormSq_add (S T : CubicTensor d n ℝ) :
    frobeniusNormSq (S + T) = frobeniusNormSq S + 2 * tensorInner S T + frobeniusNormSq T := by
  calc ∑ idx : Fin d → Fin n, (S idx + T idx) ^ 2
      = ∑ idx : Fin d → Fin n, (S idx ^ 2 + 2 * (S idx * T idx) + T idx ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = frobeniusNormSq S + 2 * tensorInner S T + frobeniusNormSq T := by
        simp [frobeniusNormSq, tensorInner, Finset.sum_add_distrib, Finset.mul_sum]
/-- Expansion of `frobeniusNormSq (S - T)` via `tensorInner S T`. -/
theorem frobeniusNormSq_sub (S T : CubicTensor d n ℝ) :
    frobeniusNormSq (S - T) = frobeniusNormSq S - 2 * tensorInner S T + frobeniusNormSq T := by
  calc ∑ idx : Fin d → Fin n, (S idx - T idx) ^ 2
      = ∑ idx : Fin d → Fin n, (S idx ^ 2 - 2 * (S idx * T idx) + T idx ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = frobeniusNormSq S - 2 * tensorInner S T + frobeniusNormSq T := by
        simp [frobeniusNormSq, tensorInner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum]
/-- Quadratic scaling of `frobeniusNormSq` under scalar multiplication. -/
theorem frobeniusNormSq_smul (c : ℝ) (T : CubicTensor d n ℝ) :
    frobeniusNormSq (c • T) = c ^ 2 * frobeniusNormSq T := by
  simp only [frobeniusNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
/-- The squared Frobenius norm of `symmRankOne d v.ofLp` equals `‖v‖ ^ (2 * d)`. -/
theorem frobeniusNormSq_symmRankOne (d : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    frobeniusNormSq (symmRankOne d v.ofLp) = ‖v‖ ^ (2 * d) := by
  rw [← tensorInner_self, tensorInner_symmRankOne_right, homogForm_symmRankOne,
    dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq, ← pow_mul]
/-- Exact polynomial expansion of `frobeniusNormSq (T - c • symmRankOne d w.ofLp)`. -/
theorem frobeniusNormSq_sub_smul_symmRankOne (T : CubicTensor d n ℝ) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    frobeniusNormSq (T - c • symmRankOne d w.ofLp) =
      frobeniusNormSq T - 2 * c * T.homogForm w.ofLp + c ^ 2 * ‖w‖ ^ (2 * d) := by
  have hinner : tensorInner T (c • symmRankOne d w.ofLp) = c * T.homogForm w.ofLp := by
    rw [← tensorInner_symmRankOne_right]
    simp only [tensorInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [frobeniusNormSq_sub, hinner, frobeniusNormSq_smul, frobeniusNormSq_symmRankOne]; ring
/-- Frobenius norm `√(frobeniusNormSq T)` of a real order-`d` cubic tensor `T`. -/
@[expose] noncomputable def frobeniusNorm (T : CubicTensor d n ℝ) : ℝ := √(frobeniusNormSq T)
/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def (T : CubicTensor d n ℝ) : frobeniusNorm T = √(frobeniusNormSq T) := rfl
/-- Identification of `frobeniusNorm T` with the Euclidean `ℓ²` norm `‖WithLp.toLp 2 T‖`. -/
theorem frobeniusNorm_eq_norm_toLp (T : CubicTensor d n ℝ) :
    frobeniusNorm T = ‖WithLp.toLp 2 T‖ := by
  rw [frobeniusNorm, frobeniusNormSq_eq_norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]
/-- Nonnegativity of `frobeniusNorm T`. -/
theorem frobeniusNorm_nonneg (T : CubicTensor d n ℝ) : 0 ≤ frobeniusNorm T := Real.sqrt_nonneg _
/-- Squaring `frobeniusNorm T` recovers `frobeniusNormSq T`. -/
@[simp] theorem frobeniusNorm_sq (T : CubicTensor d n ℝ) :
    frobeniusNorm T ^ 2 = frobeniusNormSq T := Real.sq_sqrt (frobeniusNormSq_nonneg T)
/-- `frobeniusNorm T = 0` holds if and only if `T = 0`. -/
@[simp] theorem frobeniusNorm_eq_zero_iff (T : CubicTensor d n ℝ) : frobeniusNorm T = 0 ↔ T = 0 :=
  by rw [frobeniusNorm_eq_norm_toLp, norm_eq_zero]; exact
    ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩
/-- The Frobenius norm of the zero tensor vanishes. -/
theorem frobeniusNorm_zero : frobeniusNorm (0 : CubicTensor d n ℝ) = 0 :=
  (frobeniusNorm_eq_zero_iff 0).mpr rfl
/-- Cauchy–Schwarz inequality for `tensorInner` and `frobeniusNorm`. -/
theorem abs_tensorInner_le_frobeniusNorm_mul (S T : CubicTensor d n ℝ) :
    |tensorInner S T| ≤ frobeniusNorm S * frobeniusNorm T := by
  rw [tensorInner_eq_inner_toLp, frobeniusNorm_eq_norm_toLp, frobeniusNorm_eq_norm_toLp]
  exact abs_real_inner_le_norm _ _
/-- Triangle inequality for the tensor Frobenius norm. -/
theorem frobeniusNorm_add_le (S T : CubicTensor d n ℝ) :
    frobeniusNorm (S + T) ≤ frobeniusNorm S + frobeniusNorm T := by
  rw [frobeniusNorm_eq_norm_toLp, frobeniusNorm_eq_norm_toLp, frobeniusNorm_eq_norm_toLp]
  exact norm_add_le (WithLp.toLp 2 S) (WithLp.toLp 2 T)
/-- Scalar derivative of `c' ↦ frobeniusNormSq (T - c' • symmRankOne d v.ofLp)` at `c`. -/
theorem deriv_frobeniusNormSq_sub_smul_symmRankOne (T : CubicTensor d n ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    deriv (fun c' : ℝ ↦ frobeniusNormSq (T - c' • symmRankOne d v.ofLp)) c =
      2 * (c * ‖v‖ ^ (2 * d) - T.homogForm v.ofLp) := by
  have hd0 := hasDerivAt_const c (frobeniusNormSq T)
  have hd1 := (hasDerivAt_id c).const_mul (2 * T.homogForm v.ofLp)
  have hd2 := (hasDerivAt_pow 2 c).const_mul (‖v‖ ^ (2 * d))
  have hd := ((hd0.sub hd1).add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun c' : ℝ ↦ by
      change frobeniusNormSq (T - c' • symmRankOne d v.ofLp) =
        (frobeniusNormSq T - 2 * T.homogForm v.ofLp * c') + ‖v‖ ^ (2 * d) * c' ^ 2
      rw [frobeniusNormSq_sub_smul_symmRankOne]; ring)
  rw [hd.deriv]; push_cast; ring
/-- Fréchet derivative of `w ↦ frobeniusNormSq (T - c • symmRankOne d w.ofLp)` at `v` in direction
`h` for a symmetric tensor `T` of order `1 ≤ d`. -/
theorem fderiv_frobeniusNormSq_sub_smul_symmRankOne_apply (hd : 1 ≤ d)
    {T : CubicTensor d n ℝ} (hT : T.IsSymmetric) (c : ℝ) (v h : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦
      frobeniusNormSq (T - c • symmRankOne d w.ofLp)) v h =
      -2 * c * (d : ℝ) * ⟪euclidVecContract T v, h⟫_ℝ +
        2 * c ^ 2 * (d : ℝ) * ‖v‖ ^ (2 * (d - 1)) * ⟪v, h⟫_ℝ := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hf0 := hasFDerivAt_const (𝕜 := ℝ) (frobeniusNormSq T) v
  have hf1 := ((hT.hasFDerivAt_homogForm hd v.ofLp).comp v
    e.toContinuousLinearMap.hasFDerivAt).const_smul (2 * c)
  have hf2 := (((hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)).pow d).const_smul (c ^ 2)
  have hf := ((hf0.sub hf1).add hf2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w : EuclideanSpace ℝ (Fin n) ↦ by
      change frobeniusNormSq (T - c • symmRankOne d w.ofLp) =
        (frobeniusNormSq T - (2 * c) * T.homogForm w.ofLp) + c ^ 2 * ⟪w, w⟫_ℝ ^ d
      rw [frobeniusNormSq_sub_smul_symmRankOne, real_inner_self_eq_norm_sq, ← pow_mul])
  rw [hf.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.zero_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, fderivInnerCLM_apply, homogFormFDeriv_apply, id_eq,
    nsmul_eq_mul, smul_eq_mul]
  have hdot : T.vecContract v.ofLp ⬝ᵥ e h = ⟪euclidVecContract T v, h⟫_ℝ := by
    rw [← ofLp_euclidVecContract, ← dotProduct_ofLp_eq_inner]; rfl
  have hvv : ⟪v, v⟫_ℝ ^ (d - 1) = ‖v‖ ^ (2 * (d - 1)) := by
    rw [real_inner_self_eq_norm_sq, ← pow_mul]
  rw [hdot, hvv, real_inner_comm h v]; ring

/-- Variational critical-point characterization of symmetric best rank-one approximation: for
symmetric `T` (`1 ≤ d`) and unit `v` (`‖v‖ = 1`), `(c, v)` satisfies scalar and tangential
stationarity of `(c, w) ↦ frobeniusNormSq (T - c • symmRankOne d w.ofLp)` on `ℝ × {w | ‖w‖ = 1}`
with `c ≠ 0` if and only if `c = T.homogForm v.ofLp`, `c ≠ 0`, and `IsEuclidEigenpair T c v`. -/
theorem rankOneApprox_criticalPoint_iff_isEuclidEigenpair (hd : 1 ≤ d)
    {T : CubicTensor d n ℝ} (hT : T.IsSymmetric) {c : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (deriv (fun c' : ℝ ↦ frobeniusNormSq (T - c' • symmRankOne d v.ofLp)) c = 0 ∧
      (∀ h : EuclideanSpace ℝ (Fin n), ⟪v, h⟫_ℝ = 0 →
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦
          frobeniusNormSq (T - c • symmRankOne d w.ofLp)) v h = 0) ∧
      c ≠ 0) ↔
      c = T.homogForm v.ofLp ∧ c ≠ 0 ∧ IsEuclidEigenpair T c v := by
  constructor
  · rintro ⟨hderiv, htan, hc_ne⟩
    rw [deriv_frobeniusNormSq_sub_smul_symmRankOne, hv, one_pow, mul_one] at hderiv
    have hc_eq : c = T.homogForm v.ofLp := by linarith
    let u : EuclideanSpace ℝ (Fin n) := euclidVecContract T v - c • v
    have hvu : ⟪v, u⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_euclidVecContract_self hd, inner_smul_right,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one, hc_eq, sub_self]
    have hfu := htan u hvu
    rw [fderiv_frobeniusNormSq_sub_smul_symmRankOne_apply hd hT c v u, hvu, mul_zero, add_zero]
      at hfu
    have hcoef_ne : -2 * c * (d : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc_ne) (Nat.cast_ne_zero.mpr (by omega))
    have hTu : ⟪euclidVecContract T v, u⟫_ℝ = 0 := (mul_eq_zero.mp hfu).resolve_left hcoef_ne
    have huu : ⟪u, u⟫_ℝ = 0 := by
      change ⟪euclidVecContract T v - c • v, u⟫_ℝ = 0
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hTu, hvu, mul_zero, sub_zero]
    have hu0 : euclidVecContract T v = c • v := sub_eq_zero.mp (inner_self_eq_zero.mp huu)
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
    exact ⟨hc_eq, hc_ne, ⟨hv_ne, hu0⟩⟩
  · rintro ⟨hc_eq, hc_ne, heig⟩
    refine ⟨?_, fun h hvh ↦ ?_, hc_ne⟩
    · rw [deriv_frobeniusNormSq_sub_smul_symmRankOne, hv, one_pow, mul_one, hc_eq, sub_self,
        mul_zero]
    · rw [fderiv_frobeniusNormSq_sub_smul_symmRankOne_apply hd hT c v h, heig.euclidVecContract_eq,
        inner_smul_left, RCLike.conj_to_real, hvh]; ring

end FrobeniusRankOneApprox

/-! ### Section 2: Tensor power method and robust eigenvectors -/

section TensorPowerMethod
variable {d n : ℕ}

/-- One iteration step `x ↦ ‖T · x^{d-1}‖⁻¹ • (T · x^{d-1})` of the tensor power method on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def tensorPowerMap (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖euclidVecContract T x‖⁻¹ • euclidVecContract T x
/-- Definitional unfolding of `tensorPowerMap`. -/
theorem tensorPowerMap_def (T : CubicTensor d n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tensorPowerMap T x = ‖euclidVecContract T x‖⁻¹ • euclidVecContract T x := rfl
/-- Whenever `euclidVecContract T x ≠ 0`, `tensorPowerMap T x` has unit Euclidean norm. -/
theorem norm_tensorPowerMap (T : CubicTensor d n ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : euclidVecContract T x ≠ 0) : ‖tensorPowerMap T x‖ = 1 := by
  rw [tensorPowerMap_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
/-- `tensorPowerMap T x` vanishes if and only if `euclidVecContract T x` vanishes. -/
@[simp] theorem tensorPowerMap_eq_zero_iff (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : tensorPowerMap T x = 0 ↔ euclidVecContract T x = 0 := by
  rw [tensorPowerMap_def, smul_eq_zero, inv_eq_zero, norm_eq_zero, or_self]

/-- Positive scalar invariance of `tensorPowerMap`: `tensorPowerMap T (c • x) = tensorPowerMap T x`
for `0 < c`. -/
theorem tensorPowerMap_smul_pos (T : CubicTensor d n ℝ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin n)) : tensorPowerMap T (c • x) = tensorPowerMap T x := by
  have hcpow : 0 < c ^ (d - 1) := pow_pos hc (d - 1)
  rw [tensorPowerMap_def, tensorPowerMap_def, euclidVecContract_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hcpow, mul_inv, mul_smul, smul_comm (c ^ (d - 1))⁻¹,
    inv_smul_smul₀ hcpow.ne']
/-- For odd order `d`, `tensorPowerMap T (-x) = tensorPowerMap T x`. -/
theorem tensorPowerMap_neg_of_odd (hodd : Odd d) (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : tensorPowerMap T (-x) = tensorPowerMap T x := by
  rw [tensorPowerMap_def, tensorPowerMap_def, euclidVecContract_neg_right_of_odd hodd]
/-- For even order `d`, `tensorPowerMap T (-x) = -tensorPowerMap T x`. -/
theorem tensorPowerMap_neg_of_even (heven : Even d) (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : tensorPowerMap T (-x) = -tensorPowerMap T x := by
  rw [tensorPowerMap_def, tensorPowerMap_def, euclidVecContract_neg_right_of_even heven,
    norm_neg, smul_neg]
/-- Negating the tensor negates `tensorPowerMap`. -/
@[simp] theorem tensorPowerMap_neg_tensor (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : tensorPowerMap (-T) x = -tensorPowerMap T x := by
  rw [tensorPowerMap_def, tensorPowerMap_def, euclidVecContract_neg, norm_neg, smul_neg]
/-- For even order `d`, iterating `tensorPowerMap (-T)` `k` times multiplies the `k`-th iterate of
`tensorPowerMap T` by `(-1 : ℝ) ^ k`. -/
theorem iterate_tensorPowerMap_neg_tensor_of_even (heven : Even d) (T : CubicTensor d n ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (tensorPowerMap (-T))^[k] x = ((-1 : ℝ) ^ k) • (tensorPowerMap T)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tensorPowerMap_neg_tensor]
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, one_smul, pow_succ, hk.neg_one_pow, one_mul, neg_one_smul]
    · rw [hk.neg_one_pow, neg_one_smul, tensorPowerMap_neg_of_even heven, neg_neg,
        pow_succ, hk.neg_one_pow]; norm_num
/-- A unit-norm eigenvector `v` with positive eigenvalue `0 < mu` is a fixed point of
`tensorPowerMap T`. -/
theorem IsEuclidEigenpair.tensorPowerMap_eq_self_of_pos {T : CubicTensor d n ℝ} {mu : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) (hv : ‖v‖ = 1)
    (hmu : 0 < mu) : tensorPowerMap T v = v := by
  rw [tensorPowerMap_def, h.euclidVecContract_eq, norm_smul, Real.norm_eq_abs,
    abs_of_pos hmu, hv, mul_one, inv_smul_smul₀ hmu.ne']
/-- A unit-norm eigenvector `v` with negative eigenvalue `mu < 0` satisfies
`tensorPowerMap T v = -v`. -/
theorem IsEuclidEigenpair.tensorPowerMap_eq_neg_of_neg {T : CubicTensor d n ℝ} {mu : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) (hv : ‖v‖ = 1)
    (hmu : mu < 0) : tensorPowerMap T v = -v := by
  rw [tensorPowerMap_def, h.euclidVecContract_eq, norm_smul, Real.norm_eq_abs,
    abs_of_neg hmu, hv, mul_one, smul_smul,
    show (-mu)⁻¹ * mu = -1 by field_simp [hmu.ne], neg_one_smul]
/-- The non-vanishing locus `{x | euclidVecContract T x ≠ 0}` of `euclidVecContract T` is open. -/
theorem isOpen_euclidVecContract_ne_zero (T : CubicTensor d n ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | euclidVecContract T x ≠ 0} :=
  isOpen_compl_singleton.preimage (continuous_euclidVecContract T)
/-- `tensorPowerMap T` is `ContDiffAt ℝ ⊤` at every `x` with `euclidVecContract T x ≠ 0`. -/
theorem contDiffAt_tensorPowerMap (T : CubicTensor d n ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : euclidVecContract T x ≠ 0) : ContDiffAt ℝ ⊤ (tensorPowerMap T) x :=
  (((contDiff_euclidVecContract T).contDiffAt.norm ℝ hx).inv
    (norm_ne_zero_iff.mpr hx)).smul (contDiff_euclidVecContract T).contDiffAt
/-- `tensorPowerMap T` is `ContDiffOn ℝ ⊤` on `{x | euclidVecContract T x ≠ 0}`. -/
theorem contDiffOn_tensorPowerMap (T : CubicTensor d n ℝ) :
    ContDiffOn ℝ ⊤ (tensorPowerMap T) {x | euclidVecContract T x ≠ 0} :=
  fun _ hx ↦ (contDiffAt_tensorPowerMap T hx).contDiffWithinAt
/-- `tensorPowerMap T` is continuous at every `x` with `euclidVecContract T x ≠ 0`. -/
theorem continuousAt_tensorPowerMap (T : CubicTensor d n ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : euclidVecContract T x ≠ 0) : ContinuousAt (tensorPowerMap T) x :=
  (contDiffAt_tensorPowerMap T hx).continuousAt
/-- Fixed-point characterization of `tensorPowerMap`: when `euclidVecContract T x ≠ 0`,
`tensorPowerMap T x = x` holds if and only if `‖x‖ = 1` and `x` is a Euclidean eigenvector of `T`
with positive eigenvalue. -/
theorem tensorPowerMap_eq_self_iff {T : CubicTensor d n ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : euclidVecContract T x ≠ 0) :
    tensorPowerMap T x = x ↔ ‖x‖ = 1 ∧ ∃ mu > 0, IsEuclidEigenpair T mu x := by
  constructor
  · intro hfp
    have hnorm : ‖x‖ = 1 := by rw [← hfp]; exact norm_tensorPowerMap T hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    have hpos : 0 < ‖euclidVecContract T x‖ := norm_pos_iff.mpr hx
    refine ⟨hnorm, ‖euclidVecContract T x‖, hpos, hx_ne, ?_⟩
    calc euclidVecContract T x
        = ‖euclidVecContract T x‖ • (‖euclidVecContract T x‖⁻¹ • euclidVecContract T x) := by
          rw [smul_inv_smul₀ hpos.ne']
      _ = ‖euclidVecContract T x‖ • x := by rw [← tensorPowerMap_def, hfp]
  · rintro ⟨hnorm, mu, hmu_pos, heig⟩
    exact heig.tensorPowerMap_eq_self_of_pos hnorm hmu_pos
/-- Fixed-point characterization up to sign: when `euclidVecContract T x ≠ 0`,
`tensorPowerMap T x = x ∨ tensorPowerMap T x = -x` holds if and only if `‖x‖ = 1` and `x` is a
Euclidean eigenvector of `T` with nonzero eigenvalue. -/
theorem tensorPowerMap_eq_self_or_neg_iff {T : CubicTensor d n ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : euclidVecContract T x ≠ 0) :
    tensorPowerMap T x = x ∨ tensorPowerMap T x = -x ↔
      ‖x‖ = 1 ∧ ∃ mu ≠ 0, IsEuclidEigenpair T mu x := by
  constructor
  · rintro (hfp | hnfp)
    · obtain ⟨hnorm, mu, hmu_pos, heig⟩ := (tensorPowerMap_eq_self_iff hx).mp hfp
      exact ⟨hnorm, mu, hmu_pos.ne', heig⟩
    · have hnorm : ‖x‖ = 1 := by rw [← norm_neg, ← hnfp]; exact norm_tensorPowerMap T hx
      have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
      have hpos : 0 < ‖euclidVecContract T x‖ := norm_pos_iff.mpr hx
      refine ⟨hnorm, -‖euclidVecContract T x‖, neg_ne_zero.mpr hpos.ne', hx_ne, ?_⟩
      calc euclidVecContract T x
          = ‖euclidVecContract T x‖ • (‖euclidVecContract T x‖⁻¹ • euclidVecContract T x) := by
            rw [smul_inv_smul₀ hpos.ne']
        _ = ‖euclidVecContract T x‖ • (-x) := by rw [← tensorPowerMap_def, hnfp]
        _ = (-‖euclidVecContract T x‖) • x := by rw [smul_neg, neg_smul]
  · rintro ⟨hnorm, mu, hmu_ne, heig⟩
    rcases lt_or_gt_of_ne hmu_ne with hneg | hpos
    · exact Or.inr (heig.tensorPowerMap_eq_neg_of_neg hnorm hneg)
    · exact Or.inl (heig.tensorPowerMap_eq_self_of_pos hnorm hpos)

/-- A vector `v : EuclideanSpace ℝ (Fin n)` is a robust eigenvector of `T : CubicTensor d n ℝ` if
`v` is an eigenvector of `T` with nonzero eigenvalue and is an attracting fixed point of
`tensorPowerMap T`, i.e., there exists `ε > 0` such that `(tensorPowerMap T)^[k] x₀ → v` as
`k → ∞` for every initializing vector `x₀ ∈ Metric.ball v ε`. -/
@[expose] def IsRobustEigenvector (T : CubicTensor d n ℝ) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ mu ≠ 0, IsEuclidEigenpair T mu v) ∧
    ∃ ε > 0, ∀ x₀ ∈ Metric.ball v ε,
      Filter.Tendsto (fun k : ℕ ↦ (tensorPowerMap T)^[k] x₀) Filter.atTop (nhds v)
/-- Definitional unfolding of `IsRobustEigenvector`. -/
theorem isRobustEigenvector_def (T : CubicTensor d n ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    IsRobustEigenvector T v = ((∃ mu ≠ 0, IsEuclidEigenpair T mu v) ∧
      ∃ ε > 0, ∀ x₀ ∈ Metric.ball v ε,
        Filter.Tendsto (fun k : ℕ ↦ (tensorPowerMap T)^[k] x₀) Filter.atTop (nhds v)) := rfl
/-- Characterization of `IsRobustEigenvector T v` by nonzero eigenpair and local attraction. -/
@[simp, grind =] theorem isRobustEigenvector_iff (T : CubicTensor d n ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsRobustEigenvector T v ↔ (∃ mu ≠ 0, IsEuclidEigenpair T mu v) ∧
      ∃ ε > 0, ∀ x₀ ∈ Metric.ball v ε,
        Filter.Tendsto (fun k : ℕ ↦ (tensorPowerMap T)^[k] x₀) Filter.atTop (nhds v) := Iff.rfl
/-- Every robust eigenvector is a Euclidean eigenvector. -/
theorem IsRobustEigenvector.isEuclidEigenvector {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T v) : IsEuclidEigenvector T v := by
  obtain ⟨⟨mu, _, hmu⟩, _⟩ := h; exact ⟨mu, hmu⟩
/-- Every robust eigenvector is nonzero. -/
theorem IsRobustEigenvector.ne_zero {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T v) : v ≠ 0 :=
  h.isEuclidEigenvector.ne_zero
/-- For any robust eigenvector `v` of `T`, `euclidVecContract T v ≠ 0`. -/
theorem IsRobustEigenvector.euclidVecContract_ne_zero {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T v) :
    euclidVecContract T v ≠ 0 := by
  obtain ⟨⟨mu, hmu_ne, heig⟩, _⟩ := h; exact heig.euclidVecContract_ne_zero hmu_ne
/-- Every robust eigenvector `v` of `T` is a fixed point of `tensorPowerMap T`. -/
theorem IsRobustEigenvector.tensorPowerMap_eq_self {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T v) : tensorPowerMap T v = v := by
  have hc : euclidVecContract T v ≠ 0 := h.euclidVecContract_ne_zero
  obtain ⟨_, ε, hε, hconv⟩ := h
  have ht := hconv v (Metric.mem_ball_self hε)
  have ht_map := (continuousAt_tensorPowerMap T hc).tendsto.comp ht
  have ht_shift : Filter.Tendsto (fun k : ℕ ↦ tensorPowerMap T ((tensorPowerMap T)^[k] v))
      Filter.atTop (nhds v) := by
    simpa only [Function.iterate_succ_apply'] using (Filter.tendsto_add_atTop_iff_nat 1).mpr ht
  exact tendsto_nhds_unique ht_map ht_shift
/-- Every robust eigenvector has unit Euclidean norm `‖v‖ = 1`. -/
theorem IsRobustEigenvector.norm_eq_one {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T v) : ‖v‖ = 1 := by
  rw [← h.tensorPowerMap_eq_self]; exact norm_tensorPowerMap T h.euclidVecContract_ne_zero
/-- Any robust eigenvector `v` of `T` has strictly positive eigenvalue `0 < mu`. -/
theorem IsRobustEigenvector.eigenvalue_pos {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T v) {mu : ℝ}
    (hmu : IsEuclidEigenpair T mu v) : 0 < mu := by
  obtain ⟨_, mu', hmu'_pos, hmu'⟩ :=
    (tensorPowerMap_eq_self_iff h.euclidVecContract_ne_zero).mp h.tensorPowerMap_eq_self
  rwa [hmu.eq_of_isEuclidEigenpair hmu']
/-- For `2 ≤ d`, if the tensor power method iterates `(tensorPowerMap T)^[k] x₀` converge to a
nonzero vector `v`, then `euclidVecContract T ((tensorPowerMap T)^[k] x₀) ≠ 0` at every step `k`. -/
theorem euclidVecContract_iterate_ne_zero_of_tendsto (hd : 2 ≤ d) {T : CubicTensor d n ℝ}
    {x₀ v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (ht : Filter.Tendsto (fun k : ℕ ↦ (tensorPowerMap T)^[k] x₀) Filter.atTop (nhds v))
    (k : ℕ) : euclidVecContract T ((tensorPowerMap T)^[k] x₀) ≠ 0 := by
  intro hk0
  have h0step : tensorPowerMap T 0 = 0 :=
    (tensorPowerMap_eq_zero_iff T 0).mpr (euclidVecContract_zero hd T)
  have hzero_all (m : ℕ) : (tensorPowerMap T)^[m + (k + 1)] x₀ = 0 := by
    induction m with
    | zero =>
      rw [zero_add, Function.iterate_succ_apply']
      exact (tensorPowerMap_eq_zero_iff T _).mpr hk0
    | succ m ih => rw [Nat.succ_add, Function.iterate_succ_apply', ih, h0step]
  have ht_shift := (Filter.tendsto_add_atTop_iff_nat (k + 1)).mpr ht
  have ht_zero : Filter.Tendsto (fun m : ℕ ↦ (tensorPowerMap T)^[m + (k + 1)] x₀)
      Filter.atTop (nhds 0) := by simp_rw [hzero_all]; exact tendsto_const_nhds
  exact hv (tendsto_nhds_unique ht_shift ht_zero)
/-- For `2 ≤ d`, any trajectory `(tensorPowerMap T)^[k] x₀` converging to a robust eigenvector `v`
avoids the vanishing locus of `euclidVecContract T` at every step `k`. -/
theorem IsRobustEigenvector.euclidVecContract_iterate_ne_zero (hd : 2 ≤ d) {T : CubicTensor d n ℝ}
    {v x₀ : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T v)
    (ht : Filter.Tendsto (fun k : ℕ ↦ (tensorPowerMap T)^[k] x₀) Filter.atTop (nhds v))
    (k : ℕ) : euclidVecContract T ((tensorPowerMap T)^[k] x₀) ≠ 0 :=
  euclidVecContract_iterate_ne_zero_of_tendsto hd h.ne_zero ht k

/-- A unit-norm eigenvector `v` of `T` with nonzero eigenvalue is robust up to sign if there exists
`ε > 0` such that for every initializing vector `x₀ ∈ Metric.ball v ε`, there exist unit signs
`s : ℕ → ℝ` (`|s k| = 1`) with `s k • (tensorPowerMap T)^[k] x₀ → v` as `k → ∞`. -/
@[expose] def IsRobustEigenvectorUpToSign (T : CubicTensor d n ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ mu ≠ 0, IsEuclidEigenpair T mu v) ∧ ‖v‖ = 1 ∧
    ∃ ε > 0, ∀ x₀ ∈ Metric.ball v ε, ∃ s : ℕ → ℝ,
      (∀ k : ℕ, |s k| = 1) ∧
        Filter.Tendsto (fun k : ℕ ↦ s k • (tensorPowerMap T)^[k] x₀) Filter.atTop (nhds v)
/-- Definitional unfolding of `IsRobustEigenvectorUpToSign`. -/
theorem isRobustEigenvectorUpToSign_def (T : CubicTensor d n ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsRobustEigenvectorUpToSign T v = ((∃ mu ≠ 0, IsEuclidEigenpair T mu v) ∧ ‖v‖ = 1 ∧
      ∃ ε > 0, ∀ x₀ ∈ Metric.ball v ε, ∃ s : ℕ → ℝ, (∀ k : ℕ, |s k| = 1) ∧
        Filter.Tendsto (fun k : ℕ ↦ s k • (tensorPowerMap T)^[k] x₀) Filter.atTop (nhds v)) := rfl
/-- Characterization of `IsRobustEigenvectorUpToSign T v`. -/
@[simp, grind =] theorem isRobustEigenvectorUpToSign_iff (T : CubicTensor d n ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsRobustEigenvectorUpToSign T v ↔ (∃ mu ≠ 0, IsEuclidEigenpair T mu v) ∧ ‖v‖ = 1 ∧
      ∃ ε > 0, ∀ x₀ ∈ Metric.ball v ε, ∃ s : ℕ → ℝ, (∀ k : ℕ, |s k| = 1) ∧
        Filter.Tendsto (fun k : ℕ ↦ s k • (tensorPowerMap T)^[k] x₀) Filter.atTop (nhds v) :=
  Iff.rfl
/-- Every strict robust eigenvector is also robust up to sign (with constant sign `s k = 1`). -/
theorem IsRobustEigenvector.isRobustEigenvectorUpToSign {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T v) :
    IsRobustEigenvectorUpToSign T v := by
  obtain ⟨ε, hε, hconv⟩ := h.2
  exact ⟨h.1, h.norm_eq_one, ε, hε, fun x₀ hx₀ ↦
    ⟨fun _ ↦ 1, fun _ ↦ by norm_num, by simpa using hconv x₀ hx₀⟩⟩
/-- For odd order `d`, if `-v` is a robust eigenvector of `T`, then `v` is a robust eigenvector of
`T` up to sign. -/
theorem IsRobustEigenvectorUpToSign.of_neg_vec_odd (hodd : Odd d) {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector T (-v)) :
    IsRobustEigenvectorUpToSign T v := by
  have hnorm : ‖v‖ = 1 := by simpa using h.norm_eq_one
  obtain ⟨⟨mu', hmu'_ne, heig'⟩, ε, hε, hconv⟩ := h
  have heig : IsEuclidEigenpair T (-mu') v := by simpa using heig'.neg_vec_of_odd hodd
  refine ⟨⟨-mu', neg_ne_zero.mpr hmu'_ne, heig⟩, hnorm, ε, hε, fun x₀ hx₀ ↦ ?_⟩
  have hnx₀ : -x₀ ∈ Metric.ball (-v) ε := by
    rw [Metric.mem_ball, dist_neg_neg]; exact Metric.mem_ball.mp hx₀
  have ht_neg := hconv (-x₀) hnx₀
  have hiter_eq : ∀ k : ℕ, 1 ≤ k →
      (tensorPowerMap T)^[k] x₀ = (tensorPowerMap T)^[k] (-x₀) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tensorPowerMap_neg_of_odd hodd]
  have ht_x₀ := ht_neg.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ (hiter_eq k hk).symm⟩)
  exact ⟨fun _ ↦ -1, fun _ ↦ by norm_num, by simpa [neg_one_smul] using ht_x₀.neg⟩
/-- For even order `d`, if `v` is a robust eigenvector of `-T`, then `v` is a robust eigenvector of
`T` up to sign (with alternating signs `s k = (-1) ^ k`). -/
theorem IsRobustEigenvectorUpToSign.of_neg_tensor_even (heven : Even d) {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector (-T) v) :
    IsRobustEigenvectorUpToSign T v := by
  have hnorm : ‖v‖ = 1 := h.norm_eq_one
  obtain ⟨⟨mu', hmu'_ne, heig'⟩, ε, hε, hconv⟩ := h
  have heig : IsEuclidEigenpair T (-mu') v := by simpa using heig'.neg_tensor
  refine ⟨⟨-mu', neg_ne_zero.mpr hmu'_ne, heig⟩, hnorm, ε, hε, fun x₀ hx₀ ↦
    ⟨fun k ↦ (-1 : ℝ) ^ k, fun k ↦ by simp, ?_⟩⟩
  simpa only [← iterate_tensorPowerMap_neg_tensor_of_even heven T _ x₀] using hconv x₀ hx₀

end TensorPowerMethod

/-! ### Section 3: Orthogonally decomposable (`odeco`) tensors and `Fin 2` witnesses -/

section OdecoTensors
variable {d n : ℕ}

/-- `(lam, v)` is an orthogonal decomposition (`odeco` decomposition) of `T : CubicTensor d n ℝ` if
`v : Fin n → EuclideanSpace ℝ (Fin n)` is an orthonormal family in `ℝ^n` and
`T = symmDecompTensor d lam v`. -/
@[expose] def IsOdecoDecomp (T : CubicTensor d n ℝ) (lam : Fin n → ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  Orthonormal ℝ v ∧ T = symmDecompTensor d lam v
/-- Definitional unfolding of `IsOdecoDecomp`. -/
theorem isOdecoDecomp_def (T : CubicTensor d n ℝ) (lam : Fin n → ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    IsOdecoDecomp T lam v = (Orthonormal ℝ v ∧ T = symmDecompTensor d lam v) := rfl
/-- Characterization of `IsOdecoDecomp T lam v` by orthonormality and decomposition. -/
@[simp, grind =] theorem isOdecoDecomp_iff (T : CubicTensor d n ℝ) (lam : Fin n → ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    IsOdecoDecomp T lam v ↔ Orthonormal ℝ v ∧ T = symmDecompTensor d lam v := Iff.rfl
/-- Orthonormality of the generators in an `odeco` decomposition. -/
theorem IsOdecoDecomp.orthonormal {T : CubicTensor d n ℝ} {lam : Fin n → ℝ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v) : Orthonormal ℝ v := h.1
/-- Decomposition equation `T = symmDecompTensor d lam v` of an `odeco` decomposition. -/
theorem IsOdecoDecomp.eq_symmDecompTensor {T : CubicTensor d n ℝ} {lam : Fin n → ℝ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v) :
    T = symmDecompTensor d lam v := h.2
/-- Every orthogonal decomposition is a symmetric decomposition. -/
theorem IsOdecoDecomp.isSymmetricDecomp {T : CubicTensor d n ℝ} {lam : Fin n → ℝ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v) :
    IsSymmetricDecomp T lam v := ⟨h.1.norm_eq_one, h.2⟩
/-- Any tensor admitting an `odeco` decomposition is symmetric. -/
theorem IsOdecoDecomp.isSymmetric {T : CubicTensor d n ℝ} {lam : Fin n → ℝ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v) : T.IsSymmetric :=
  h.isSymmetricDecomp.isSymmetric
/-- For `2 ≤ d` and an `odeco` decomposition `T = ∑ i, lam i • (v i)^{\otimes d}`, contracting `T`
against `v j` yields `lam j • v j`. -/
theorem IsOdecoDecomp.euclidVecContract_basis (hd : 2 ≤ d) {T : CubicTensor d n ℝ}
    {lam : Fin n → ℝ} {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v)
    (j : Fin n) : euclidVecContract T (v j) = lam j • v j := by
  rw [h.2, euclidVecContract_symmDecompTensor (by omega : 1 ≤ d), Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, h.1.norm_eq_one j, one_pow, one_pow, mul_one]
  · intro i _ hij; rw [h.1.inner_eq_zero hij, zero_pow (by omega : d - 1 ≠ 0), mul_zero, zero_smul]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj
/-- For `2 ≤ d`, every generator `v j` in an `odeco` decomposition of `T` is a Euclidean
eigenvector of `T` with eigenvalue `lam j`. -/
theorem IsOdecoDecomp.isEuclidEigenpair (hd : 2 ≤ d) {T : CubicTensor d n ℝ}
    {lam : Fin n → ℝ} {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v)
    (j : Fin n) : IsEuclidEigenpair T (lam j) (v j) :=
  ⟨h.1.ne_zero j, h.euclidVecContract_basis hd j⟩

/-- A real tensor `T : CubicTensor d n ℝ` is orthogonally decomposable (`odeco`) if there exist
scalars `lam : Fin n → ℝ` and an orthonormal family `v : Fin n → EuclideanSpace ℝ (Fin n)` such
that `T = symmDecompTensor d lam v`. -/
@[expose] def IsOdecoTensor (T : CubicTensor d n ℝ) : Prop :=
  ∃ (lam : Fin n → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin n)), IsOdecoDecomp T lam v
/-- Definitional unfolding of `IsOdecoTensor`. -/
theorem isOdecoTensor_def (T : CubicTensor d n ℝ) :
    IsOdecoTensor T =
      ∃ (lam : Fin n → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin n)), IsOdecoDecomp T lam v := rfl
/-- Characterization of `IsOdecoTensor T` by existence of an `IsOdecoDecomp`. -/
@[simp, grind =] theorem isOdecoTensor_iff (T : CubicTensor d n ℝ) :
    IsOdecoTensor T ↔
      ∃ (lam : Fin n → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin n)), IsOdecoDecomp T lam v := Iff.rfl
/-- Every `IsOdecoDecomp` witnesses `IsOdecoTensor`. -/
theorem IsOdecoDecomp.isOdecoTensor {T : CubicTensor d n ℝ} {lam : Fin n → ℝ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v) : IsOdecoTensor T :=
  ⟨lam, v, h⟩
/-- Every orthogonally decomposable tensor is symmetric. -/
theorem IsOdecoTensor.isSymmetric {T : CubicTensor d n ℝ} (h : IsOdecoTensor T) :
    T.IsSymmetric := by obtain ⟨_, _, hdec⟩ := h; exact hdec.isSymmetric
/-- `T : CubicTensor d n ℝ` is `odeco` if and only if it is generated by an
`OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))`. -/
theorem isOdecoTensor_iff_exists_orthonormalBasis (T : CubicTensor d n ℝ) :
    IsOdecoTensor T ↔
      ∃ (lam : Fin n → ℝ) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
        T = symmDecompTensor d lam b := by
  constructor
  · rintro ⟨lam, v, hon, hT⟩
    have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hon.linearIndependent).trans finrank_euclideanSpace.symm)
    exact ⟨lam, OrthonormalBasis.mk hon htop.ge, by simpa [OrthonormalBasis.coe_mk] using hT⟩
  · rintro ⟨lam, b, hT⟩; exact ⟨lam, b, b.orthonormal, hT⟩
/-- Every orthogonally decomposable tensor `T : CubicTensor d n ℝ` has symmetric rank `≤ n`. -/
theorem IsOdecoTensor.symmRank_le {T : CubicTensor d n ℝ} (h : IsOdecoTensor T) :
    symmRank T ≤ n := by obtain ⟨_, _, hdec⟩ := h; exact hdec.isSymmetricDecomp.symmRank_le
/-- For `1 ≤ d`, every real diagonal tensor `diagonal lam` admits an orthogonal decomposition along
the standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
theorem isOdecoDecomp_diagonal (hd : 1 ≤ d) (lam : Fin n → ℝ) :
    IsOdecoDecomp (diagonal (m := d) lam) lam (fun i ↦ EuclideanSpace.single i (1 : ℝ)) := by
  refine ⟨EuclideanSpace.orthonormal_single, ?_⟩
  funext idx; have hd0 : 0 < d := hd
  by_cases hall : ∀ k : Fin d, idx k = idx ⟨0, hd0⟩
  · rw [funext hall, diagonal_apply_const hd0 lam (idx ⟨0, hd0⟩), symmDecompTensor_apply,
      Finset.sum_eq_single (idx ⟨0, hd0⟩)]
    · rw [Finset.prod_eq_one fun _ _ ↦ by simp, mul_one]
    · intro i _ hne
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd0⟩) (by simp [hne.symm]), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · push Not at hall; rcases hall with ⟨k₁, hk₁⟩
    rw [diagonal_apply_of_ne lam hk₁, symmDecompTensor_apply]; symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : idx ⟨0, hd0⟩ = i
    · have hk₁i : idx k₁ ≠ i := fun e ↦ hk₁ (e.trans hi.symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ k₁) (by simp [hk₁i]), mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd0⟩) (by simp [hi]), mul_zero]
/-- For `1 ≤ d`, every real diagonal tensor `diagonal lam` is orthogonally decomposable. -/
theorem isOdecoTensor_diagonal (hd : 1 ≤ d) (lam : Fin n → ℝ) :
    IsOdecoTensor (diagonal (m := d) lam) := (isOdecoDecomp_diagonal hd lam).isOdecoTensor
/-- For `1 ≤ d`, the real identity tensor `identity d n` is orthogonally decomposable. -/
theorem isOdecoTensor_identity (hd : 1 ≤ d) (n : ℕ) :
    IsOdecoTensor (identity d n : CubicTensor d n ℝ) := by
  rw [identity_def]; exact isOdecoTensor_diagonal hd (fun _ ↦ (1 : ℝ))
/-- Concrete non-vacuity check: `identity 3 2` is an orthogonally decomposable order-3 real tensor
on `ℝ^2`. -/
theorem isOdecoTensor_identity_three_two : IsOdecoTensor (identity 3 2 : CubicTensor 3 2 ℝ) :=
  isOdecoTensor_identity (by decide) 2
/-- Negative witness on `Fin 2`: `nonSymmWitness` is not orthogonally decomposable. -/
theorem not_isOdecoTensor_nonSymmWitness : ¬ IsOdecoTensor nonSymmWitness :=
  fun h ↦ not_isSymmetric_nonSymmWitness h.isSymmetric

/-- Concrete `Fin 2` non-vacuity check for `IsRobustEigenvector`: the first standard basis vector
`EuclideanSpace.single 0 1` is a robust eigenvector of `identity 3 2`. -/
theorem isRobustEigenvector_identity_three_two_e0 :
    IsRobustEigenvector (identity 3 2 : CubicTensor 3 2 ℝ)
      (EuclideanSpace.single 0 (1 : ℝ)) := by
  let T : CubicTensor 3 2 ℝ := identity 3 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have heig : IsEuclidEigenpair T 1 e₀ := by
    simpa [T, e₀, identity_def] using
      (isOdecoDecomp_diagonal (d := 3) (n := 2) (by decide) (fun _ ↦ (1 : ℝ))).isEuclidEigenpair
        (by decide) 0
  refine ⟨⟨1, one_ne_zero, heig⟩, (1 / 3 : ℝ), by norm_num, fun x₀ hx₀ ↦ ?_⟩
  have hdist : ‖x₀ - e₀‖ < 1 / 3 := Metric.mem_ball.mp hx₀
  have hcoord (i : Fin 2) : |x₀ i - e₀ i| ≤ ‖x₀ - e₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₀ - e₀) i
  have hx₀0_diff : |x₀ 0 - 1| < 1 / 3 := by simpa [e₀] using (hcoord 0).trans_lt hdist
  have hx₀1_abs : |x₀ 1| < 1 / 3 := by simpa [e₀] using (hcoord 1).trans_lt hdist
  have hx₀0_gt : 2 / 3 < x₀ 0 := by linarith [(abs_lt.mp hx₀0_diff).1]
  have hx₀0_pos : 0 < x₀ 0 := by linarith
  have hstep_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      euclidVecContract T y i = y i ^ 2 := by
    rw [euclidVecContract_apply, vecContract_identity (by decide : 0 < 3), powVec_apply]
  have hstep_props {y : EuclideanSpace ℝ (Fin 2)} (hy0 : 0 < y 0) :
      ‖tensorPowerMap T y‖ = 1 ∧ 0 < (tensorPowerMap T y) 0 ∧ 0 ≤ (tensorPowerMap T y) 1 ∧
        0 < ‖euclidVecContract T y‖ := by
    have hcy_ne : euclidVecContract T y ≠ 0 := fun h0 ↦
      (sq_pos_of_pos hy0).ne' ((hstep_apply y 0).symm.trans (by rw [h0]; rfl))
    have hnpos : 0 < ‖euclidVecContract T y‖ := norm_pos_iff.mpr hcy_ne
    refine ⟨norm_tensorPowerMap T hcy_ne, ?_, ?_, hnpos⟩ <;>
      · simp only [tensorPowerMap_def, PiLp.smul_apply, smul_eq_mul, hstep_apply]; positivity
  have hiter_props : ∀ k : ℕ, 1 ≤ k →
      let y := (tensorPowerMap T)^[k] x₀
      ‖y‖ = 1 ∧ 0 < y 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ (1 / 2 : ℝ) ^ k * y 0 := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      simp only [zero_add, Function.iterate_one, pow_one]
      obtain ⟨h1, h2, h3, hnpos⟩ := hstep_props hx₀0_pos
      refine ⟨h1, h2, h3, ?_⟩
      simp only [tensorPowerMap_def, PiLp.smul_apply, smul_eq_mul, hstep_apply]
      have h1sq : x₀ 1 ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [hx₀1_abs.le, abs_nonneg (x₀ 1)]
      have h0sq : (2 / 3 : ℝ) ^ 2 ≤ x₀ 0 ^ 2 := by nlinarith
      nlinarith [inv_pos.mpr hnpos]
    | succ m ih =>
      obtain ⟨_, hy0_pos, hy1_nn, hy1_le⟩ := ih (by omega)
      set y := (tensorPowerMap T)^[m + 1] x₀
      rw [Function.iterate_succ_apply' (tensorPowerMap T) (m + 1) x₀]
      obtain ⟨h1, h2, h3, hnpos⟩ := hstep_props hy0_pos
      refine ⟨h1, h2, h3, ?_⟩
      simp only [tensorPowerMap_def, PiLp.smul_apply, smul_eq_mul, hstep_apply]
      have hpow_le : ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 ≤ (1 / 2 : ℝ) ^ (m + 1 + 1) := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hy1_sq : y 1 ^ 2 ≤ (1 / 2 : ℝ) ^ (m + 1 + 1) * y 0 ^ 2 := calc
        y 1 ^ 2 ≤ ((1 / 2 : ℝ) ^ (m + 1) * y 0) ^ 2 := pow_le_pow_left₀ hy1_nn hy1_le 2
        _ = ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 * y 0 ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) ^ (m + 1 + 1) * y 0 ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_le (sq_nonneg (y 0))
      nlinarith [inv_pos.mpr hnpos]
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (lt_min (half_pos hδ) zero_lt_one)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max K 1, fun k hk ↦ ?_⟩
  obtain ⟨hnorm_y, hy0_pos, hy1_nn, hy1_le⟩ := hiter_props k (le_of_max_le_right hk)
  set y := (tensorPowerMap T)^[k] x₀
  have hsum_sq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have hsq := EuclideanSpace.real_norm_sq_eq y
    rw [hnorm_y, one_pow, Fin.sum_univ_two] at hsq; exact hsq.symm
  have hy0_le_one : y 0 ≤ 1 := by nlinarith [sq_nonneg (y 1)]
  have hy1_lt : y 1 < min (δ / 2) 1 := calc
    y 1 ≤ (1 / 2 : ℝ) ^ k * y 0 := hy1_le
    _ ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hy0_le_one (by positivity)
    _ = (1 / 2 : ℝ) ^ k := mul_one _
    _ ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_left hk)
    _ < min (δ / 2) 1 := hK
  have hy1_lt_half : y 1 < δ / 2 := hy1_lt.trans_le (min_le_left _ _)
  have hy1_lt_one : y 1 < 1 := hy1_lt.trans_le (min_le_right _ _)
  have h1_sub_y0 : 1 - y 0 ≤ y 1 ^ 2 := by
    have hdiff : (1 - y 0) * (1 + y 0) = y 1 ^ 2 := by linarith [hsum_sq]
    nlinarith
  have hdist_sq : dist y e₀ ^ 2 = (y 0 - 1) ^ 2 + y 1 ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
  have hdist_lt : dist y e₀ ^ 2 < δ ^ 2 := by
    have h0bound : (y 0 - 1) ^ 2 ≤ y 1 ^ 2 := by nlinarith
    have h2sq : 2 * y 1 ^ 2 < δ ^ 2 := by nlinarith [hy1_lt_half, hy1_lt_one, hy1_nn]
    linarith
  nlinarith [dist_nonneg (x := y) (y := e₀)]

end OdecoTensors

end Papers.arxiv_2111_06880
