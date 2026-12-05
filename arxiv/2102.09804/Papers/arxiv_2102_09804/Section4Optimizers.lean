module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß, "Local
   Convergence of Adaptive Gradient Descent Optimizers", arXiv:2102.09804 (v1),
   https://arxiv.org/abs/2102.09804. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09804.GamsDefs
public import PaperLib.Dynamics.DiscreteStability.Linearization
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section IV: Local Convergence and Non-Convergence of SGD, RMSProp, AdaGrad, and AdaDelta

Formalization of the spectral and local convergence analysis of full-batch gradient descent (SGD),
RMSProp, AdaGrad, and AdaDelta from Section IV, Table II, and Section V.C of Bock and Weiß
(`arXiv:2102.09804v1`), proved strictly under standard Lean axioms:

1. **SGD (`sgdStep`)**: `C¹` regularity, Fréchet derivative `id - α • H`, spectrum `{1 - α μ_i}`,
   and local exponential stability under `0 < α` and `μ_i < 2 / α`.
2. **RMSProp (`rmsPropStep`)**: `C¹` regularity, derivative
   `diag(β • id, id - (α / |ε|) • H)`, spectrum `{β} ∪ {1 - (α / |ε|) μ_i}`, and local
   exponential stability under `0 < α`, `0 < ε`, `0 ≤ β < 1`, and `μ_i < 2 ε / α`.
3. **AdaGrad (`adaGradStep`)**: `C¹` regularity, derivative `diag(id, id - (α / |ε|) • H)`,
   eigenvalue `1` witnessing nonhyperbolicity and refuting `IsDiscreteAttractingPt`, and invariant
   `(v, w_*)` lines refuting `IsLocallyAttractivePt` whenever `n ≠ 0`.
4. **AdaDelta (`adaDeltaStep`)**: `C¹` regularity at `(0, 0, w_*)`, `ε`-independent derivative
   `diag(β • id, β • id, id - α • H)`, local exponential stability under `ε ≠ 0`, `0 < α`,
   `0 ≤ β < 1`, `μ_i < 2 / α`, and the Zeiler `α = 1` dichotomy on `quadObj c w = (c / 2) * (w 0)^2`
   (convergence for `c ∈ (0, 2)` incl. `19 / 10`; instability for `c > 2` incl. `21 / 10`).

## Source correspondence

Formalized from `arXiv:2102.09804v1`
(`Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex`):
- Section IV, Table II (``):
  `sgdStep`, `rmsPropStep`, `adaGradStep`, `adaDeltaStep` Jacobians, spectra, and bounds.
- Section V.C (``): `quadObj`,
  `adaDelta_zeiler_converges_of_c_lt_two`, `adaDelta_zeiler_unstable_of_c_gt_two`.

## Formalization Notes

None in the declarations of this module.
-/

public section

open Filter
open scoped Gradient Topology Matrix

namespace Papers.arxiv_2102_09804

/-! ### Block-diagonal continuous linear maps and spectral helpers -/

/-- Block-diagonal continuous linear map `(v, w) ↦ twoBlock (A v) (B w)` on `TwoBlockSpace n`. -/
noncomputable def twoBlockDiagCLM {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    TwoBlockSpace n →L[ℝ] TwoBlockSpace n :=
  (twoBlockInVCLM n).comp (A.comp (twoBlockVCLM n)) +
    (twoBlockInWCLM n).comp (B.comp (twoBlockWCLM n))

/-- Block-diagonal continuous linear map `(a, b, c) ↦ threeBlock (A a) (B b) (C c)` on
`ThreeBlockSpace n`. -/
noncomputable def threeBlockDiagCLM {n : ℕ}
    (A B C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ThreeBlockSpace n →L[ℝ] ThreeBlockSpace n :=
  (threeBlockIn1CLM n).comp (A.comp (block1CLM n)) +
    (threeBlockIn2CLM n).comp (B.comp (block2CLM n)) +
    (threeBlockIn3CLM n).comp (C.comp (block3CLM n))

section BlockDiagAPI

variable {n : ℕ}

theorem twoBlockDiagCLM_def (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    twoBlockDiagCLM A B =
      (twoBlockInVCLM n).comp (A.comp (twoBlockVCLM n)) +
        (twoBlockInWCLM n).comp (B.comp (twoBlockWCLM n)) := by rfl

@[simp, grind =]
theorem twoBlockDiagCLM_apply (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : TwoBlockSpace n) :
    twoBlockDiagCLM A B x = twoBlock (A (twoBlockV x)) (B (twoBlockW x)) := by
  ext (i | i) <;> simp [twoBlockDiagCLM_def]

theorem threeBlockDiagCLM_def
    (A B C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    threeBlockDiagCLM A B C =
      (threeBlockIn1CLM n).comp (A.comp (block1CLM n)) +
        (threeBlockIn2CLM n).comp (B.comp (block2CLM n)) +
        (threeBlockIn3CLM n).comp (C.comp (block3CLM n)) := by rfl

@[simp, grind =]
theorem threeBlockDiagCLM_apply
    (A B C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (x : ThreeBlockSpace n) :
    threeBlockDiagCLM A B C x = threeBlock (A (block1 x)) (B (block2 x)) (C (block3 x)) := by
  ext ((i | i) | i) <;> simp [threeBlockDiagCLM_def]

end BlockDiagAPI

section PrivateHelpers

private lemma complexifiedSpectrum_conj_equiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗ[ℝ] F) (L : E →ₗ[ℝ] E) :
    Dynamics.complexifiedSpectrum (e.conj L) = Dynamics.complexifiedSpectrum L := by
  ext z
  simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, LinearEquiv.charpoly_conj]

private lemma toMatrix_conj_toLp {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) (i : Fin n) :
    L (WithLp.toLp 2 u) i =
      (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).conj L.toLinearMap) *ᵥ u) i := by
  simp [LinearEquiv.conj_apply]

private lemma complexifiedSpectrum_smul_id {n : ℕ} (β : ℝ) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
      (β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap ↔
      n ≠ 0 ∧ z = (β : ℂ) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ β
  have hconj :
      e.conj (β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap =
        Matrix.toLin' D := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [e, D, LinearEquiv.conj_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [← complexifiedSpectrum_conj_equiv e, hconj,
    Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨Fin.pos i |>.ne', rfl⟩
  · rintro ⟨hn, rfl⟩; exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, rfl⟩

private lemma complexifiedSpectrum_id_sub_smul_hessianOperator {n : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f w_star).IsHermitian) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        c • TauCeti.hessianOperator f w_star).toLinearMap ↔
      ∃ i : Fin n, (1 - c * hH.eigenvalues i : ℂ) = z := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let H : Matrix (Fin n) (Fin n) ℝ := hessianMatrix f w_star
  have hconj :
      e.conj (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        c • TauCeti.hessianOperator f w_star).toLinearMap =
        Matrix.toLin' ((1 : Matrix (Fin n) (Fin n) ℝ) - c • H) := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    have hmv := hessianMatrix_mulVec f w_star (WithLp.toLp 2 v) i
    change v i - c * TauCeti.hessianOperator f w_star (WithLp.toLp 2 v) i = ((1 - c • H) *ᵥ v) i
    rw [← hmv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]; rfl
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul_t : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUt_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [H, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  let eU : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Uᵀ) (Matrix.toLin' U)
      (by rw [← Matrix.toLin'_mul, hUt_mul, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hU_mul_t, Matrix.toLin'_one])
  have hdiag :
      Uᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) - c • H) * U =
        Matrix.diagonal fun i ↦ 1 - c * hH.eigenvalues i := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUt_mul, hspec,
      Matrix.mul_smul, Matrix.smul_mul]
    have hmid : Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) * U =
        Matrix.diagonal hH.eigenvalues := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ, hUt_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hmid]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hconjU :
      eU.conj (Matrix.toLin' ((1 : Matrix (Fin n) (Fin n) ℝ) - c • H)) =
        Matrix.toLin' (Matrix.diagonal fun i ↦ 1 - c * hH.eigenvalues i) := by
    change Matrix.toLin' Uᵀ ∘ₗ Matrix.toLin' ((1 : Matrix (Fin n) (Fin n) ℝ) - c • H) ∘ₗ
      Matrix.toLin' U = _
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.mul_assoc, hdiag]
  rw [← complexifiedSpectrum_conj_equiv e, hconj, ← complexifiedSpectrum_conj_equiv eU, hconjU,
    Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff]
  simp

private lemma complexifiedSpectrum_twoBlockDiagCLM {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Dynamics.complexifiedSpectrum (twoBlockDiagCLM A B).toLinearMap =
      Dynamics.complexifiedSpectrum A.toLinearMap ∪
        Dynamics.complexifiedSpectrum B.toLinearMap := by
  let e₁ := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let e₂ := WithLp.linearEquiv 2 ℝ (Fin n ⊕ Fin n → ℝ)
  let MA := LinearMap.toMatrix' (e₁.conj A.toLinearMap)
  let MB := LinearMap.toMatrix' (e₁.conj B.toLinearMap)
  have hconj :
      e₂.conj (twoBlockDiagCLM A B).toLinearMap =
        Matrix.toLin' (Matrix.fromBlocks MA 0 0 MB) := by
    refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
    change (twoBlockDiagCLM A B (WithLp.toLp 2 v)) k = (Matrix.fromBlocks MA 0 0 MB *ᵥ v) k
    rw [twoBlockDiagCLM_apply]
    rcases k with i | i
    · rw [twoBlock_inl, show twoBlockV (WithLp.toLp 2 v) = WithLp.toLp 2 (v ∘ Sum.inl) by
        ext j; simp, toMatrix_conj_toLp A (v ∘ Sum.inl) i]
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]; rfl
    · rw [twoBlock_inr, show twoBlockW (WithLp.toLp 2 v) = WithLp.toLp 2 (v ∘ Sum.inr) by
        ext j; simp, toMatrix_conj_toLp B (v ∘ Sum.inr) i]
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]; rfl
  rw [← complexifiedSpectrum_conj_equiv e₂, hconj,
    Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₂₁,
    Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
    complexifiedSpectrum_conj_equiv, complexifiedSpectrum_conj_equiv]

private lemma complexifiedSpectrum_threeBlockDiagCLM {n : ℕ}
    (A B C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Dynamics.complexifiedSpectrum (threeBlockDiagCLM A B C).toLinearMap =
      Dynamics.complexifiedSpectrum A.toLinearMap ∪
        Dynamics.complexifiedSpectrum B.toLinearMap ∪
        Dynamics.complexifiedSpectrum C.toLinearMap := by
  let e₁ := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let e₃ := WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) ⊕ Fin n → ℝ)
  let MA := LinearMap.toMatrix' (e₁.conj A.toLinearMap)
  let MB := LinearMap.toMatrix' (e₁.conj B.toLinearMap)
  let MC := LinearMap.toMatrix' (e₁.conj C.toLinearMap)
  have hconj :
      e₃.conj (threeBlockDiagCLM A B C).toLinearMap =
        Matrix.toLin' (Matrix.fromBlocks (Matrix.fromBlocks MA 0 0 MB) 0 0 MC) := by
    refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
    change (threeBlockDiagCLM A B C (WithLp.toLp 2 v)) k =
      (Matrix.fromBlocks (Matrix.fromBlocks MA 0 0 MB) 0 0 MC *ᵥ v) k
    rw [threeBlockDiagCLM_apply]
    rcases k with (i | i) | i
    · rw [threeBlock_inl_inl, show block1 (WithLp.toLp 2 v) =
        WithLp.toLp 2 ((v ∘ Sum.inl) ∘ Sum.inl) by ext j; simp,
        toMatrix_conj_toLp A ((v ∘ Sum.inl) ∘ Sum.inl) i]
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]; rfl
    · rw [threeBlock_inl_inr, show block2 (WithLp.toLp 2 v) =
        WithLp.toLp 2 ((v ∘ Sum.inl) ∘ Sum.inr) by ext j; simp,
        toMatrix_conj_toLp B ((v ∘ Sum.inl) ∘ Sum.inr) i]
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]; rfl
    · rw [threeBlock_inr, show block3 (WithLp.toLp 2 v) = WithLp.toLp 2 (v ∘ Sum.inr) by
        ext j; simp, toMatrix_conj_toLp C (v ∘ Sum.inr) i]
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]; rfl
  rw [← complexifiedSpectrum_conj_equiv e₃, hconj,
    Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₂₁,
    Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₂₁,
    Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
    complexifiedSpectrum_conj_equiv, complexifiedSpectrum_conj_equiv,
    complexifiedSpectrum_conj_equiv]

private lemma twoBlockV_eq_clm (n : ℕ) :
    (twoBlockV : TwoBlockSpace n → EuclideanSpace ℝ (Fin n)) = twoBlockVCLM n :=
  funext fun x ↦ (twoBlockVCLM_apply x).symm

private lemma twoBlockW_eq_clm (n : ℕ) :
    (twoBlockW : TwoBlockSpace n → EuclideanSpace ℝ (Fin n)) = twoBlockWCLM n :=
  funext fun x ↦ (twoBlockWCLM_apply x).symm

private lemma block1_eq_clm (n : ℕ) :
    (block1 : ThreeBlockSpace n → EuclideanSpace ℝ (Fin n)) = block1CLM n :=
  funext fun x ↦ (block1CLM_apply x).symm

private lemma block2_eq_clm (n : ℕ) :
    (block2 : ThreeBlockSpace n → EuclideanSpace ℝ (Fin n)) = block2CLM n :=
  funext fun x ↦ (block2CLM_apply x).symm

private lemma block3_eq_clm (n : ℕ) :
    (block3 : ThreeBlockSpace n → EuclideanSpace ℝ (Fin n)) = block3CLM n :=
  funext fun x ↦ (block3CLM_apply x).symm

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hb0 : b x ≠ 0) : DifferentiableAt ℝ (fun y ↦ a y / b y) x := by
  simpa [div_eq_mul_inv] using ha.fun_mul (hb.fun_inv hb0)

private lemma hasFDerivAt_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : E → EuclideanSpace ℝ (Fin n)} {L : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x₀ : E}
    (hu : HasFDerivAt u L x₀) (i : Fin n) :
    HasFDerivAt (fun y ↦ u y i) ((EuclideanSpace.proj i).comp L) x₀ := by
  simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp x₀ hu

private lemma hasFDerivAt_euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : E → EuclideanSpace ℝ (Fin n)} {L : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x₀ : E}
    (h : ∀ i : Fin n, HasFDerivAt (fun x ↦ u x i) ((EuclideanSpace.proj i).comp L) x₀) :
    HasFDerivAt u L x₀ := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hpi : HasFDerivAt (fun x i ↦ u x i) (e.toContinuousLinearMap.comp L) x₀ :=
    hasFDerivAt_pi'.mpr fun i ↦ (h i).congr_fderiv (by ext dx; rfl)
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp x₀ hpi
  have hu : e.symm.toContinuousLinearMap ∘ (fun x i ↦ u x i) = u := by ext x i; rfl
  have hL : e.symm.toContinuousLinearMap.comp (e.toContinuousLinearMap.comp L) = L := by
    ext dx i; simp [e]
  rw [hu, hL] at hcomp; exact hcomp

private lemma hasFDerivAt_sq_zero_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {a' : E →L[ℝ] ℝ} {x₀ : E} (ha : HasFDerivAt a a' x₀) (ha0 : a x₀ = 0) :
    HasFDerivAt (fun x ↦ a x ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
  have h := ha.fun_mul ha
  rw [ha0, zero_smul, add_zero] at h
  simpa only [← pow_two] using h

private lemma hasFDerivAt_mul_vanishing_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' : E →L[ℝ] ℝ} {x₀ : E} (ha : HasFDerivAt a a' x₀) (ha0 : a x₀ = 0)
    (hb : DifferentiableAt ℝ b x₀) :
    HasFDerivAt (fun x ↦ a x * b x) (b x₀ • a') x₀ := by
  have hmul := ha.mul hb.hasFDerivAt
  rw [ha0, zero_smul, zero_add] at hmul; exact hmul

private lemma hasFDerivAt_smul_add_smul_vecSq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (b₁ b₂ : ℝ) (B : E →L[ℝ] EuclideanSpace ℝ (Fin n))
    {G : E → EuclideanSpace ℝ (Fin n)} {G' : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x₀ : E}
    (hG : HasFDerivAt G G' x₀) (hG0 : G x₀ = 0) :
    HasFDerivAt (fun y ↦ b₁ • B y + b₂ • vecSq (G y))
      ((b₁ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp B) x₀ := by
  refine hasFDerivAt_euclidean fun i ↦ ?_
  have hsq := hasFDerivAt_sq_zero_of_eq_zero (hasFDerivAt_coord hG i) (by simp [hG0])
  have hsum := ((hasFDerivAt_coord B.hasFDerivAt i).const_smul b₁).add (hsq.const_smul b₂)
  rw [smul_zero, add_zero] at hsum
  have hfun : ((b₁ • fun y ↦ B y i) + b₂ • fun y ↦ G y i ^ 2) =
      fun y ↦ (b₁ • B y + b₂ • vecSq (G y)) i := by ext y; simp [smul_eq_mul]
  rw [← hfun]; exact hsum.congr_fderiv (by ext dx; simp [smul_eq_mul])

private lemma norm_coe_one_sub_mul_lt_one {c μ : ℝ} (hc : 0 < c) (hμ0 : 0 < μ)
    (hμ1 : μ < 2 / c) : ‖(1 : ℂ) - (c : ℂ) * (μ : ℂ)‖ < 1 := by
  have := mul_pos hc hμ0
  have := (lt_div_iff₀' hc).mp hμ1
  rw [show (1 : ℂ) - (c : ℂ) * (μ : ℂ) = ((1 - c * μ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

private lemma gradient_eq_zero_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMin f w_star) :
    ∇ f w_star = 0 := by
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

private lemma contDiffAt_twoBlockAdaptive {n : ℕ} (α ε : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v' : TwoBlockSpace n → EuclideanSpace ℝ (Fin n)} {x : TwoBlockSpace n}
    (hf : ContDiffAt ℝ 2 f (twoBlockW x))
    (hv'i : ∀ i : Fin n, ContDiffAt ℝ 1 (fun y ↦ v' y i) x)
    (hpos : ∀ i : Fin n, 0 < v' x i + ε ^ 2) :
    ContDiffAt ℝ 1 (fun y ↦ twoBlock (v' y)
      (twoBlockW y - α • vecDiv (∇ f (twoBlockW y)) (vecSqrtAddSq (v' y) ε))) x := by
  have hw_in : ContDiffAt ℝ 1 (twoBlockW : TwoBlockSpace n → EuclideanSpace ℝ (Fin n)) x := by
    rw [twoBlockW_eq_clm]; exact (twoBlockWCLM n).contDiff.contDiffAt
  have hg := (hf.gradient_right (m := 1) le_rfl).comp x hw_in
  have hgi := fun i ↦ ((contDiffAt_piLp 2).mp hg) i
  have hv' : ContDiffAt ℝ 1 v' x := contDiffAt_piLp' 2 hv'i
  have hw' : ContDiffAt ℝ 1
      (fun y ↦ twoBlockW y - α • vecDiv (∇ f (twoBlockW y)) (vecSqrtAddSq (v' y) ε)) x := by
    refine hw_in.sub ((contDiffAt_piLp' 2 fun i ↦ ?_).const_smul α)
    have hden := ((hv'i i).add (contDiffAt_const (c := ε ^ 2))).sqrt (hpos i).ne'
    simpa [vecDiv_apply, vecSqrtAddSq_apply] using
      (hgi i).fun_div hden (Real.sqrt_pos.mpr (hpos i)).ne'
  rw [show (fun y ↦ twoBlock (v' y)
      (twoBlockW y - α • vecDiv (∇ f (twoBlockW y)) (vecSqrtAddSq (v' y) ε))) =
      fun y ↦ (twoBlockInVCLM n) (v' y) + (twoBlockInWCLM n)
        (twoBlockW y - α • vecDiv (∇ f (twoBlockW y)) (vecSqrtAddSq (v' y) ε)) from
    funext fun _ ↦ twoBlock_eq_add_inCLM _ _]
  exact ((twoBlockInVCLM n).contDiff.contDiffAt.comp x hv').add
    ((twoBlockInWCLM n).contDiff.contDiffAt.comp x hw')

private lemma hasFDerivAt_twoBlockAdaptive_smul_zero {n : ℕ} (α ε b₁ b₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    HasFDerivAt (fun y : TwoBlockSpace n ↦
        twoBlock (b₁ • twoBlockV y + b₂ • vecSq (∇ f (twoBlockW y)))
          (twoBlockW y - α • vecDiv (∇ f (twoBlockW y))
            (vecSqrtAddSq (b₁ • twoBlockV y + b₂ • vecSq (∇ f (twoBlockW y))) ε)))
      (twoBlockDiagCLM (b₁ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (α / |ε|) • TauCeti.hessianOperator f w_star)) (twoBlock 0 w_star) := by
  let x_star : TwoBlockSpace n := twoBlock 0 w_star
  let v' : TwoBlockSpace n → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ b₁ • twoBlockV y + b₂ • vecSq (∇ f (twoBlockW y))
  have hw_deriv : HasFDerivAt (twoBlockW : TwoBlockSpace n → EuclideanSpace ℝ (Fin n))
      (twoBlockWCLM n) x_star := by rw [twoBlockW_eq_clm]; exact (twoBlockWCLM n).hasFDerivAt
  have hgrad : HasFDerivAt (∇ f) (TauCeti.hessianOperator f w_star) (twoBlockW x_star) := by
    simpa [x_star] using hf.hasFDerivAt_gradient
  have hg_fderiv := hgrad.comp x_star hw_deriv
  have hv'_deriv : HasFDerivAt v'
      ((b₁ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp (twoBlockVCLM n))
      x_star := by
    have h := hasFDerivAt_smul_add_smul_vecSq b₁ b₂ (twoBlockVCLM n) hg_fderiv
      (by simp [x_star, hcrit])
    rw [show (fun y : TwoBlockSpace n ↦ b₁ • twoBlockVCLM n y +
        b₂ • vecSq ((∇ f ∘ twoBlockW) y)) = v' from funext fun y ↦ by simp [v']] at h
    exact h
  have hv'_diff := fun i ↦ (hasFDerivAt_coord hv'_deriv i).differentiableAt
  have hv'_zero : ∀ i : Fin n, v' x_star i = 0 := fun i ↦ by simp [v', x_star, hcrit]
  have hw'_deriv : HasFDerivAt
      (fun y : TwoBlockSpace n ↦
        twoBlockW y - α • vecDiv (∇ f (twoBlockW y)) (vecSqrtAddSq (v' y) ε))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        (α / |ε|) • TauCeti.hessianOperator f w_star).comp (twoBlockWCLM n)) x_star := by
    refine hasFDerivAt_euclidean fun i ↦ ?_
    have hden_pos : 0 < v' x_star i + ε ^ 2 := by
      rw [hv'_zero i, zero_add]; exact sq_pos_iff.mpr hε
    have hinv_diff : DifferentiableAt ℝ (fun y ↦ (Real.sqrt (v' y i + ε ^ 2))⁻¹) x_star :=
      (((hv'_diff i).add_const (ε ^ 2)).sqrt hden_pos.ne').fun_inv
        (Real.sqrt_pos.mpr hden_pos).ne'
    have hinv_val : (Real.sqrt (v' x_star i + ε ^ 2))⁻¹ = |ε|⁻¹ := by
      rw [hv'_zero i, zero_add, Real.sqrt_sq_eq_abs]
    have hdiv_i : HasFDerivAt
        (fun y ↦ ∇ f (twoBlockW y) i * (Real.sqrt (v' y i + ε ^ 2))⁻¹)
        (|ε|⁻¹ • ((EuclideanSpace.proj i).comp
          ((TauCeti.hessianOperator f w_star).comp (twoBlockWCLM n)))) x_star := by
      have hm := hasFDerivAt_mul_vanishing_left (hasFDerivAt_coord hg_fderiv i)
        (by simp [x_star, hcrit]) hinv_diff
      rwa [hinv_val] at hm
    have hsub := (hasFDerivAt_coord hw_deriv i).sub (hdiv_i.const_smul α)
    have hfun : (fun y ↦ twoBlockW y i - α * (∇ f (twoBlockW y) i *
        (Real.sqrt (v' y i + ε ^ 2))⁻¹)) =
        fun y ↦ (twoBlockW y - α • vecDiv (∇ f (twoBlockW y)) (vecSqrtAddSq (v' y) ε)) i := by
      ext y; simp [div_eq_mul_inv]
    rw [← hfun]; exact hsub.congr_fderiv (by ext dx; simp [div_eq_mul_inv, mul_assoc])
  rw [show (fun y ↦ twoBlock (v' y)
      (twoBlockW y - α • vecDiv (∇ f (twoBlockW y)) (vecSqrtAddSq (v' y) ε))) =
      fun y ↦ (twoBlockInVCLM n) (v' y) + (twoBlockInWCLM n)
        (twoBlockW y - α • vecDiv (∇ f (twoBlockW y)) (vecSqrtAddSq (v' y) ε)) from
    funext fun _ ↦ twoBlock_eq_add_inCLM _ _]
  exact (((twoBlockInVCLM n).hasFDerivAt.comp x_star hv'_deriv).add
    ((twoBlockInWCLM n).hasFDerivAt.comp x_star hw'_deriv)).congr_fderiv
    (by simp [twoBlockDiagCLM_def])

end PrivateHelpers

/-! ### Section IV.1: Full-batch gradient descent (`sgdStep`) -/

section SGD

/-- `sgdStep α f` is `C¹` at `w_star` whenever `f` is `C²` at `w_star`. -/
theorem contDiffAt_sgdStep {n : ℕ} (α : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star) :
    ContDiffAt ℝ 1 (sgdStep α f) w_star := by
  rw [show sgdStep α f = fun w ↦ w - α • ∇ f w from funext (sgdStep_def α f)]
  exact contDiffAt_id.sub ((hf.gradient_right (m := 1) le_rfl).const_smul α)

/-- Fréchet derivative of `sgdStep α f` at `w_star` for `C²` `f`: `id - α • H`. -/
theorem hasFDerivAt_sgdStep {n : ℕ} (α : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star) :
    HasFDerivAt (sgdStep α f)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - α • TauCeti.hessianOperator f w_star)
      w_star := by
  rw [show sgdStep α f = fun w ↦ w - α • ∇ f w from funext (sgdStep_def α f)]
  exact (hasFDerivAt_id w_star).sub (hf.hasFDerivAt_gradient.const_smul α)

/-- Complexified spectrum of the Jacobian of `sgdStep α f` at `w_star`. -/
theorem complexifiedSpectrum_sgdStep_eq {n : ℕ} (α : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hH : (hessianMatrix f w_star).IsHermitian) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (sgdStep α f) w_star).toLinearMap ↔
      ∃ i : Fin n, (1 - α * hH.eigenvalues i : ℂ) = z := by
  rw [(hasFDerivAt_sgdStep α hf).fderiv]
  exact complexifiedSpectrum_id_sub_smul_hessianOperator α hH z

/-- Spectral attraction at a critical point for `sgdStep α f` under `0 < α` and `μ_i < 2 / α`. -/
theorem isDiscreteAttractingPt_sgdStep {n : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 / α) :
    Dynamics.IsDiscreteAttractingPt (sgdStep α f) w_star := by
  refine ⟨critical_imp_fixedPt_sgdStep α f hcrit,
    (hasFDerivAt_sgdStep α hf).differentiableAt, fun z hz ↦ ?_⟩
  rw [complexifiedSpectrum_sgdStep_eq α hf hH.isHermitian z] at hz
  obtain ⟨i, rfl⟩ := hz
  exact norm_coe_one_sub_mul_lt_one hα (hH.eigenvalues_pos i) (hbound i)

/-- Local exponential stability of `sgdStep α f` under `0 < α` and `μ_i < 2 / α`. -/
theorem isLocallyExpStablePt_sgdStep {n : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 / α) :
    Dynamics.IsLocallyExpStablePt (sgdStep α f) w_star :=
  (isDiscreteAttractingPt_sgdStep hα hf hcrit hH hbound).isLocallyExpStablePt
    (contDiffAt_sgdStep α hf)

/-- Local convergence of `sgdStep α f` iterates to `w_star` under `0 < α` and `μ_i < 2 / α`. -/
theorem tendsto_sgdStep_of_near {n : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 / α) :
    ∃ δ > 0, ∀ w₀, ‖w₀ - w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ (sgdStep α f)^[t] w₀) atTop (𝓝 w_star) :=
  (isLocallyExpStablePt_sgdStep hα hf hcrit hH hbound).tendsto_atTop

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for `sgdStep` spectral attraction. -/
theorem isDiscreteAttractingPt_sgdStep_of_sup' {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α) :
    Dynamics.IsDiscreteAttractingPt (sgdStep α f) w_star :=
  isDiscreteAttractingPt_sgdStep hα hf hcrit hH fun i ↦
    (Finset.le_sup' hH.isHermitian.eigenvalues (Finset.mem_univ i)).trans_lt hsup

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for `sgdStep` local exp. stability. -/
theorem isLocallyExpStablePt_sgdStep_of_sup' {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α) :
    Dynamics.IsLocallyExpStablePt (sgdStep α f) w_star :=
  (isDiscreteAttractingPt_sgdStep_of_sup' hα hf hcrit hH hsup).isLocallyExpStablePt
    (contDiffAt_sgdStep α hf)

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for local convergence of `sgdStep`. -/
theorem tendsto_sgdStep_of_sup' {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α) :
    ∃ δ > 0, ∀ w₀, ‖w₀ - w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ (sgdStep α f)^[t] w₀) atTop (𝓝 w_star) :=
  (isLocallyExpStablePt_sgdStep_of_sup' hα hf hcrit hH hsup).tendsto_atTop

/-- `IsLocalMin` wrapper for local exponential stability of `sgdStep`. -/
theorem isLocallyExpStablePt_sgdStep_of_isLocalMin {n : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 / α) :
    Dynamics.IsLocallyExpStablePt (sgdStep α f) w_star :=
  isLocallyExpStablePt_sgdStep hα hf (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- `IsLocalMin` wrapper (`[NeZero n]` `sup'` form) for local exponential stability of `sgdStep`. -/
theorem isLocallyExpStablePt_sgdStep_of_isLocalMin_of_sup' {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α) :
    Dynamics.IsLocallyExpStablePt (sgdStep α f) w_star :=
  isLocallyExpStablePt_sgdStep_of_sup' hα hf (gradient_eq_zero_of_isLocalMin hmin) hH hsup

end SGD

/-! ### Section IV.2: RMSProp (`rmsPropStep`) -/

section RMSProp

/-- `rmsPropStep α ε β f` is `C¹` wherever `f` is `C²` at `twoBlockW x` and
`β * v_i + (1 - β) * (∇f(w)_i)^2 + ε^2 > 0` for all `i`. -/
theorem contDiffAt_rmsPropStep {n : ℕ} (α ε β : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : TwoBlockSpace n} (hf : ContDiffAt ℝ 2 f (twoBlockW x))
    (hpos : ∀ i : Fin n, 0 < β * twoBlockV x i + (1 - β) * (∇ f (twoBlockW x) i) ^ 2 + ε ^ 2) :
    ContDiffAt ℝ 1 (rmsPropStep α ε β f) x := by
  have hv_in : ContDiffAt ℝ 1 (twoBlockV : TwoBlockSpace n → EuclideanSpace ℝ (Fin n)) x := by
    rw [twoBlockV_eq_clm]; exact (twoBlockVCLM n).contDiff.contDiffAt
  have hw_in : ContDiffAt ℝ 1 (twoBlockW : TwoBlockSpace n → EuclideanSpace ℝ (Fin n)) x := by
    rw [twoBlockW_eq_clm]; exact (twoBlockWCLM n).contDiff.contDiffAt
  have hg : ContDiffAt ℝ 1 (fun y ↦ ∇ f (twoBlockW y)) x :=
    (hf.gradient_right (m := 1) le_rfl).comp x hw_in
  have hv'i : ∀ i : Fin n, ContDiffAt ℝ 1
      (fun y ↦ (β • twoBlockV y + (1 - β) • vecSq (∇ f (twoBlockW y))) i) x := fun i ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      ((((contDiffAt_piLp 2).mp hv_in) i).const_smul β).add
        (((((contDiffAt_piLp 2).mp hg) i).pow 2).const_smul (1 - β))
  rw [funext (rmsPropStep_def α ε β f)]
  exact contDiffAt_twoBlockAdaptive α ε hf hv'i fun i ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hpos i

/-- `rmsPropStep α ε β f` is `C¹` at `(0, w_star)` when `f` is `C²`, `∇f(w_star) = 0`, `ε ≠ 0`. -/
theorem contDiffAt_rmsPropStep_zero {n : ℕ} (α ε β : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    ContDiffAt ℝ 1 (rmsPropStep α ε β f) (twoBlock 0 w_star) :=
  contDiffAt_rmsPropStep α ε β (by simpa using hf) fun i ↦ by simp [hcrit, sq_pos_iff.mpr hε]

/-- Exact Fréchet derivative of `rmsPropStep α ε β f` at `(0, w_star)`:
`diag(β • id, id - (α / |ε|) • hessianOperator f w_star)`. -/
theorem hasFDerivAt_rmsPropStep_zero {n : ℕ} (α ε β : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    HasFDerivAt (rmsPropStep α ε β f)
      (twoBlockDiagCLM (β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (α / |ε|) • TauCeti.hessianOperator f w_star))
      (twoBlock 0 w_star) := by
  rw [funext (rmsPropStep_def α ε β f)]
  exact hasFDerivAt_twoBlockAdaptive_smul_zero α ε β (1 - β) hf hcrit hε

/-- Fréchet derivative of `rmsPropStep α ε β f` at `(0, w_star)` when `0 < ε`. -/
theorem hasFDerivAt_rmsPropStep_zero_of_pos {n : ℕ} (α ε β : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) (hε : 0 < ε) :
    HasFDerivAt (rmsPropStep α ε β f)
      (twoBlockDiagCLM (β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (α / ε) • TauCeti.hessianOperator f w_star))
      (twoBlock 0 w_star) := by
  simpa [abs_of_pos hε] using hasFDerivAt_rmsPropStep_zero α ε β hf hcrit hε.ne'

/-- Complexified spectrum of the Jacobian of `rmsPropStep α ε β f` at `(0, w_star)`. -/
theorem complexifiedSpectrum_rmsPropStep_zero_iff {n : ℕ} (α ε β : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0)
    (hH : (hessianMatrix f w_star).IsHermitian) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (rmsPropStep α ε β f) (twoBlock 0 w_star)).toLinearMap ↔
      (n ≠ 0 ∧ z = (β : ℂ)) ∨ ∃ i : Fin n, (1 - (α / |ε|) * hH.eigenvalues i : ℂ) = z := by
  rw [(hasFDerivAt_rmsPropStep_zero α ε β hf hcrit hε).fderiv,
    complexifiedSpectrum_twoBlockDiagCLM, Set.mem_union,
    complexifiedSpectrum_smul_id β z,
    complexifiedSpectrum_id_sub_smul_hessianOperator (α / |ε|) hH z]
  simp [Complex.ofReal_div]

/-- Complexified spectrum of the Jacobian of `rmsPropStep α ε β f` at `(0, w_star)` for `0 < ε`. -/
theorem complexifiedSpectrum_rmsPropStep_zero_iff_of_pos {n : ℕ} (α ε β : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : 0 < ε)
    (hH : (hessianMatrix f w_star).IsHermitian) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (rmsPropStep α ε β f) (twoBlock 0 w_star)).toLinearMap ↔
      (n ≠ 0 ∧ z = (β : ℂ)) ∨ ∃ i : Fin n, (1 - (α / ε) * hH.eigenvalues i : ℂ) = z := by
  simpa [abs_of_pos hε] using complexifiedSpectrum_rmsPropStep_zero_iff α ε β hf hcrit hε.ne' hH z

/-- Spectral attraction at `(0, w_star)` for `rmsPropStep` with `ε ≠ 0` and `μ_i < 2 * |ε| / α`. -/
theorem isDiscreteAttractingPt_rmsPropStep_of_ne_zero {n : ℕ} {α ε β : ℝ}
    (hα : 0 < α) (hε : ε ≠ 0) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 * |ε| / α) :
    Dynamics.IsDiscreteAttractingPt (rmsPropStep α ε β f) (twoBlock 0 w_star) := by
  refine ⟨critical_imp_fixedPt_rmsPropStep α ε β f hcrit,
    (hasFDerivAt_rmsPropStep_zero α ε β hf hcrit hε).differentiableAt, fun z hz ↦ ?_⟩
  rw [complexifiedSpectrum_rmsPropStep_zero_iff α ε β hf hcrit hε hH.isHermitian z] at hz
  rcases hz with ⟨_, rfl⟩ | ⟨i, rfl⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hβ0]; exact hβ1
  · rw [← Complex.ofReal_div]
    exact norm_coe_one_sub_mul_lt_one (div_pos hα (abs_pos.mpr hε)) (hH.eigenvalues_pos i)
      (by rw [div_div_eq_mul_div]; exact hbound i)

/-- Spectral attraction at `(0, w_star)` for `rmsPropStep` under Table II (`0 < ε`,
`μ_i < 2 * ε / α`). -/
theorem isDiscreteAttractingPt_rmsPropStep {n : ℕ} {α ε β : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 * ε / α) :
    Dynamics.IsDiscreteAttractingPt (rmsPropStep α ε β f) (twoBlock 0 w_star) :=
  isDiscreteAttractingPt_rmsPropStep_of_ne_zero hα hε.ne' hβ0 hβ1 hf hcrit hH
    (by simpa [abs_of_pos hε] using hbound)

/-- Local exponential stability of `rmsPropStep` at `(0, w_star)` for `ε ≠ 0`. -/
theorem isLocallyExpStablePt_rmsPropStep_of_ne_zero {n : ℕ} {α ε β : ℝ}
    (hα : 0 < α) (hε : ε ≠ 0) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 * |ε| / α) :
    Dynamics.IsLocallyExpStablePt (rmsPropStep α ε β f) (twoBlock 0 w_star) :=
  (isDiscreteAttractingPt_rmsPropStep_of_ne_zero hα hε hβ0 hβ1 hf hcrit hH
    hbound).isLocallyExpStablePt (contDiffAt_rmsPropStep_zero α ε β hf hcrit hε)

/-- Local exponential stability of `rmsPropStep` at `(0, w_star)` under Table II (`0 < ε`). -/
theorem isLocallyExpStablePt_rmsPropStep {n : ℕ} {α ε β : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 * ε / α) :
    Dynamics.IsLocallyExpStablePt (rmsPropStep α ε β f) (twoBlock 0 w_star) :=
  isLocallyExpStablePt_rmsPropStep_of_ne_zero hα hε.ne' hβ0 hβ1 hf hcrit hH
    (by simpa [abs_of_pos hε] using hbound)

/-- Local convergence of `rmsPropStep` orbits to `(0, w_star)` under Table II hypotheses. -/
theorem tendsto_rmsPropStep_of_near {n : ℕ} {α ε β : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 * ε / α) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - twoBlock 0 w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ (rmsPropStep α ε β f)^[t] x₀) atTop (𝓝 (twoBlock 0 w_star)) :=
  (isLocallyExpStablePt_rmsPropStep hα hε hβ0 hβ1 hf hcrit hH hbound).tendsto_atTop

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for `rmsPropStep` attraction. -/
theorem isDiscreteAttractingPt_rmsPropStep_of_sup' {n : ℕ} [NeZero n] {α ε β : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 * ε / α) :
    Dynamics.IsDiscreteAttractingPt (rmsPropStep α ε β f) (twoBlock 0 w_star) :=
  isDiscreteAttractingPt_rmsPropStep hα hε hβ0 hβ1 hf hcrit hH fun i ↦
    (Finset.le_sup' hH.isHermitian.eigenvalues (Finset.mem_univ i)).trans_lt hsup

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for `rmsPropStep` exp. stability. -/
theorem isLocallyExpStablePt_rmsPropStep_of_sup' {n : ℕ} [NeZero n] {α ε β : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 * ε / α) :
    Dynamics.IsLocallyExpStablePt (rmsPropStep α ε β f) (twoBlock 0 w_star) :=
  (isDiscreteAttractingPt_rmsPropStep_of_sup' hα hε hβ0 hβ1 hf hcrit hH hsup).isLocallyExpStablePt
    (contDiffAt_rmsPropStep_zero α ε β hf hcrit hε.ne')

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for `rmsPropStep` convergence. -/
theorem tendsto_rmsPropStep_of_sup' {n : ℕ} [NeZero n] {α ε β : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 * ε / α) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - twoBlock 0 w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ (rmsPropStep α ε β f)^[t] x₀) atTop (𝓝 (twoBlock 0 w_star)) :=
  (isLocallyExpStablePt_rmsPropStep_of_sup' hα hε hβ0 hβ1 hf hcrit hH hsup).tendsto_atTop

/-- `IsLocalMin` wrapper for local exponential stability of `rmsPropStep`. -/
theorem isLocallyExpStablePt_rmsPropStep_of_isLocalMin {n : ℕ} {α ε β : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 * ε / α) :
    Dynamics.IsLocallyExpStablePt (rmsPropStep α ε β f) (twoBlock 0 w_star) :=
  isLocallyExpStablePt_rmsPropStep hα hε hβ0 hβ1 hf (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- `IsLocalMin` wrapper (`[NeZero n]` `sup'` form) for `rmsPropStep` exp. stability. -/
theorem isLocallyExpStablePt_rmsPropStep_of_isLocalMin_of_sup' {n : ℕ} [NeZero n] {α ε β : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 * ε / α) :
    Dynamics.IsLocallyExpStablePt (rmsPropStep α ε β f) (twoBlock 0 w_star) :=
  isLocallyExpStablePt_rmsPropStep_of_sup' hα hε hβ0 hβ1 hf
    (gradient_eq_zero_of_isLocalMin hmin) hH hsup

end RMSProp

/-! ### Section IV.3: AdaGrad (`adaGradStep`) and non-attractivity obstruction -/

section AdaGrad

/-- `adaGradStep α ε f` is `C¹` wherever `f` is `C²` at `twoBlockW x` and
`v_i + (∇f(w)_i)^2 + ε^2 > 0` for all `i`. -/
theorem contDiffAt_adaGradStep {n : ℕ} (α ε : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : TwoBlockSpace n} (hf : ContDiffAt ℝ 2 f (twoBlockW x))
    (hpos : ∀ i : Fin n, 0 < twoBlockV x i + (∇ f (twoBlockW x) i) ^ 2 + ε ^ 2) :
    ContDiffAt ℝ 1 (adaGradStep α ε f) x := by
  have hv_in : ContDiffAt ℝ 1 (twoBlockV : TwoBlockSpace n → EuclideanSpace ℝ (Fin n)) x := by
    rw [twoBlockV_eq_clm]; exact (twoBlockVCLM n).contDiff.contDiffAt
  have hw_in : ContDiffAt ℝ 1 (twoBlockW : TwoBlockSpace n → EuclideanSpace ℝ (Fin n)) x := by
    rw [twoBlockW_eq_clm]; exact (twoBlockWCLM n).contDiff.contDiffAt
  have hg : ContDiffAt ℝ 1 (fun y ↦ ∇ f (twoBlockW y)) x :=
    (hf.gradient_right (m := 1) le_rfl).comp x hw_in
  have hv'i : ∀ i : Fin n,
      ContDiffAt ℝ 1 (fun y ↦ (twoBlockV y + vecSq (∇ f (twoBlockW y))) i) x := fun i ↦ by
    simpa [PiLp.add_apply] using
      (((contDiffAt_piLp 2).mp hv_in) i).add ((((contDiffAt_piLp 2).mp hg) i).pow 2)
  rw [funext (adaGradStep_def α ε f)]
  exact contDiffAt_twoBlockAdaptive α ε hf hv'i fun i ↦ by simpa [PiLp.add_apply] using hpos i

/-- `adaGradStep α ε f` is `C¹` at `(0, w_star)` when `f` is `C²`, `∇f(w_star) = 0`, `ε ≠ 0`. -/
theorem contDiffAt_adaGradStep_zero {n : ℕ} (α ε : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    ContDiffAt ℝ 1 (adaGradStep α ε f) (twoBlock 0 w_star) :=
  contDiffAt_adaGradStep α ε (by simpa using hf) fun i ↦ by simp [hcrit, sq_pos_iff.mpr hε]

/-- Exact Fréchet derivative of `adaGradStep α ε f` at `(0, w_star)`:
`diag(id, id - (α / |ε|) • hessianOperator f w_star)`. -/
theorem hasFDerivAt_adaGradStep_zero {n : ℕ} (α ε : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    HasFDerivAt (adaGradStep α ε f)
      (twoBlockDiagCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (α / |ε|) • TauCeti.hessianOperator f w_star))
      (twoBlock 0 w_star) := by
  have h := hasFDerivAt_twoBlockAdaptive_smul_zero α ε 1 1 hf hcrit hε
  rw [one_smul, show (fun y : TwoBlockSpace n ↦
      twoBlock ((1 : ℝ) • twoBlockV y + (1 : ℝ) • vecSq (∇ f (twoBlockW y)))
        (twoBlockW y - α • vecDiv (∇ f (twoBlockW y))
          (vecSqrtAddSq ((1 : ℝ) • twoBlockV y + (1 : ℝ) • vecSq (∇ f (twoBlockW y))) ε))) =
      adaGradStep α ε f from funext fun y ↦ by simp [adaGradStep_def]] at h
  exact h

/-- Exact Fréchet derivative of `adaGradStep α ε f` at `(0, w_star)` when `0 < ε`. -/
theorem hasFDerivAt_adaGradStep_zero_of_pos {n : ℕ} (α ε : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) (hε : 0 < ε) :
    HasFDerivAt (adaGradStep α ε f)
      (twoBlockDiagCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (α / ε) • TauCeti.hessianOperator f w_star))
      (twoBlock 0 w_star) := by
  simpa [abs_of_pos hε] using hasFDerivAt_adaGradStep_zero α ε hf hcrit hε.ne'

/-- Complexified spectrum of the Jacobian of `adaGradStep α ε f` at `(0, w_star)`. -/
theorem complexifiedSpectrum_adaGradStep_zero_iff {n : ℕ} (α ε : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0)
    (hH : (hessianMatrix f w_star).IsHermitian) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (adaGradStep α ε f) (twoBlock 0 w_star)).toLinearMap ↔
      (n ≠ 0 ∧ z = 1) ∨ ∃ i : Fin n, (1 - (α / |ε|) * hH.eigenvalues i : ℂ) = z := by
  rw [(hasFDerivAt_adaGradStep_zero α ε hf hcrit hε).fderiv,
    complexifiedSpectrum_twoBlockDiagCLM, Set.mem_union]
  have h1 :
      z ∈ Dynamics.complexifiedSpectrum
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap ↔
        n ≠ 0 ∧ z = 1 := by
    simpa using complexifiedSpectrum_smul_id (n := n) 1 z
  rw [h1, complexifiedSpectrum_id_sub_smul_hessianOperator (α / |ε|) hH z]
  simp [Complex.ofReal_div]

/-- In positive dimension `n ≠ 0`, `1` lies in the complexified spectrum of `adaGradStep`. -/
theorem one_mem_complexifiedSpectrum_adaGradStep_zero {n : ℕ} [NeZero n] (α ε : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    (1 : ℂ) ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (adaGradStep α ε f) (twoBlock 0 w_star)).toLinearMap := by
  rw [complexifiedSpectrum_adaGradStep_zero_iff α ε hf hcrit hε (isHermitian_hessianMatrix hf) 1]
  exact Or.inl ⟨NeZero.ne n, rfl⟩

/-- Whenever `n ≠ 0`, `(0, w_star)` is a nonhyperbolic fixed point of `adaGradStep α ε f`. -/
theorem isDiscreteNonhyperbolicPt_adaGradStep_zero {n : ℕ} [NeZero n] (α ε : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    Dynamics.IsDiscreteNonhyperbolicPt (adaGradStep α ε f) (twoBlock 0 w_star) :=
  ⟨critical_imp_fixedPt_adaGradStep α ε f hcrit,
    (hasFDerivAt_adaGradStep_zero α ε hf hcrit hε).differentiableAt,
    1, one_mem_complexifiedSpectrum_adaGradStep_zero α ε hf hcrit hε, norm_one⟩

/-- For every `v`, `(v, w_star)` is a fixed point of `adaGradStep α ε f` when `∇f(w_star) = 0`. -/
theorem adaGradStep_twoBlock_critical {n : ℕ} (α ε : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hcrit : ∇ f w_star = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    adaGradStep α ε f (twoBlock v w_star) = twoBlock v w_star := by
  apply twoBlock_ext <;> simp [hcrit]

/-- Whenever `n ≠ 0` and `∇f(w_star) = 0`, `(0, w_star)` is never discrete-time attracting for
`adaGradStep α ε f`. -/
theorem not_isDiscreteAttractingPt_adaGradStep_zero {n : ℕ} [NeZero n] (α ε : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hcrit : ∇ f w_star = 0) :
    ¬ Dynamics.IsDiscreteAttractingPt (adaGradStep α ε f) (twoBlock 0 w_star) := by
  intro hat
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 : ℝ)
  let d₀ : TwoBlockSpace n := twoBlock e₀ 0
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ by simpa [d₀, e₀] using congrArg (· (Sum.inl 0)) h0
  let γ : ℝ → TwoBlockSpace n := fun t ↦ twoBlock (t • e₀) w_star
  have hγ_deriv : HasDerivAt γ d₀ 0 := by
    rw [show γ = fun t ↦ twoBlock 0 w_star + t • d₀ by ext t (i | i) <;> simp [γ, d₀]]
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const d₀).const_add (twoBlock 0 w_star)
    rw [one_smul] at hd; exact hd
  have hdf : HasFDerivAt (adaGradStep α ε f)
      (fderiv ℝ (adaGradStep α ε f) (twoBlock 0 w_star)) (γ 0) := by
    simpa [γ] using hat.differentiableAt.hasFDerivAt
  have hcomp := hdf.comp_hasDerivAt 0 hγ_deriv
  rw [show adaGradStep α ε f ∘ γ = γ from
    funext fun t ↦ adaGradStep_twoBlock_critical α ε hcrit (t • e₀)] at hcomp
  have hfix_eig : (fderiv ℝ (adaGradStep α ε f) (twoBlock 0 w_star)).toLinearMap d₀ = d₀ :=
    hcomp.unique hγ_deriv
  have h1mem : (1 : ℂ) ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (adaGradStep α ε f) (twoBlock 0 w_star)).toLinearMap := by
    rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]
    have h0 : (1 : ℝ) ∈ spectrum ℝ
        (fderiv ℝ (adaGradStep α ε f) (twoBlock 0 w_star)).toLinearMap := by
      rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
        Submodule.ne_bot_iff]
      exact ⟨d₀, by simp [hfix_eig], hd₀_ne⟩
    rw [Module.End.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at h0
    have hcoe : Polynomial.aeval ((1 : ℝ) : ℂ)
        (fderiv ℝ (adaGradStep α ε f) (twoBlock 0 w_star)).toLinearMap.charpoly =
        ((Polynomial.eval (1 : ℝ)
          (fderiv ℝ (adaGradStep α ε f) (twoBlock 0 w_star)).toLinearMap.charpoly : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap,
        Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    change Polynomial.aeval ((1 : ℝ) : ℂ) _ = 0
    rw [hcoe, h0, Complex.ofReal_zero]
  have hlt := hat.isDiscreteAttracting 1 h1mem; rw [norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Whenever `n ≠ 0` and `∇f(w_star) = 0`, local attractivity fails for `adaGradStep α ε f`
at `(0, w_star)` because `{(v, w_star)}` consists of fixed points. -/
theorem not_isLocallyAttractivePt_adaGradStep_zero {n : ℕ} [NeZero n] (α ε : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hcrit : ∇ f w_star = 0) :
    ¬ Dynamics.IsLocallyAttractivePt (adaGradStep α ε f) (twoBlock 0 w_star) := by
  rintro ⟨_, δ, hδ, hconv⟩
  let v₀ : EuclideanSpace ℝ (Fin n) := (δ / 2) • PiLp.single 2 (0 : Fin n) (1 : ℝ)
  let x₀ : TwoBlockSpace n := twoBlock v₀ w_star
  have hv₀_norm : ‖v₀‖ = δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le, PiLp.norm_single, norm_one, mul_one]
  have hx₀_dist : ‖x₀ - twoBlock 0 w_star‖ = δ / 2 := by
    have hsq : ‖twoBlock v₀ (0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖v₀‖ ^ 2 := by
      rw [norm_twoBlock_sq, norm_zero]; ring
    have hnorm : ‖x₀ - twoBlock 0 w_star‖ = ‖v₀‖ := by
      rw [show x₀ - twoBlock 0 w_star = twoBlock v₀ 0 by simp [x₀]]
      nlinarith [norm_nonneg (twoBlock v₀ (0 : EuclideanSpace ℝ (Fin n))), norm_nonneg v₀]
    rw [hnorm, hv₀_norm]
  have hfix : adaGradStep α ε f x₀ = x₀ := adaGradStep_twoBlock_critical α ε hcrit v₀
  have hlim : Tendsto (fun _ : ℕ ↦ δ / 2) atTop (𝓝 0) :=
    (hconv x₀ (by rw [hx₀_dist]; exact half_lt_self hδ)).congr fun t ↦ by
      rw [Function.iterate_fixed hfix t, hx₀_dist]
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim]

/-- Whenever `n ≠ 0` and `∇f(w_star) = 0`, `adaGradStep` is not locally exponentially stable. -/
theorem not_isLocallyExpStablePt_adaGradStep_zero {n : ℕ} [NeZero n] (α ε : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hcrit : ∇ f w_star = 0) :
    ¬ Dynamics.IsLocallyExpStablePt (adaGradStep α ε f) (twoBlock 0 w_star) :=
  fun h ↦ not_isLocallyAttractivePt_adaGradStep_zero α ε hcrit h.isLocallyAttractivePt

/-- Whenever `n ≠ 0` and `∇f(w_star) = 0`, `adaGradStep` is not asymptotically stable. -/
theorem not_isAsymptoticallyStablePt_adaGradStep_zero {n : ℕ} [NeZero n] (α ε : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hcrit : ∇ f w_star = 0) :
    ¬ Dynamics.IsAsymptoticallyStablePt (adaGradStep α ε f) (twoBlock 0 w_star) :=
  fun h ↦ not_isLocallyAttractivePt_adaGradStep_zero α ε hcrit h.2

end AdaGrad

/-! ### Section IV.4: AdaDelta (`adaDeltaStep`) and Zeiler `α = 1` quadratic dichotomy -/

section AdaDelta

private lemma adaDeltaStep_eq_add_inCLM {n : ℕ} (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    adaDeltaStep α ε β f = fun y ↦
      (threeBlockIn1CLM n) (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) +
        (threeBlockIn2CLM n) (β • block2 y + (1 - β) • vecMul (vecSq (∇ f (block3 y)))
          (vecDiv (vecAddScalar (block2 y) (ε ^ 2))
            (vecAddScalar (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) (ε ^ 2)))) +
        (threeBlockIn3CLM n) (block3 y - α • vecMul
          (vecDiv (vecSqrtAddSq (block2 y) ε)
            (vecSqrtAddSq (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) ε))
          (∇ f (block3 y))) := by
  ext y k; simp only [adaDeltaStep_def, threeBlock_eq_add_inCLM, PiLp.add_apply]

/-- `adaDeltaStep α ε β f` is `C¹` wherever `f` is `C²` at `block3 x` and all denominator
arguments `m_i + ε^2` and `v'_i + ε^2` are strictly positive. -/
theorem contDiffAt_adaDeltaStep {n : ℕ} (α ε β : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ThreeBlockSpace n} (hf : ContDiffAt ℝ 2 f (block3 x))
    (hm : ∀ i : Fin n, 0 < block2 x i + ε ^ 2)
    (hv : ∀ i : Fin n, 0 < β * block1 x i + (1 - β) * (∇ f (block3 x) i) ^ 2 + ε ^ 2) :
    ContDiffAt ℝ 1 (adaDeltaStep α ε β f) x := by
  have hb1 : ContDiffAt ℝ 1 (block1 : ThreeBlockSpace n → EuclideanSpace ℝ (Fin n)) x := by
    rw [block1_eq_clm]; exact (block1CLM n).contDiff.contDiffAt
  have hb2 : ContDiffAt ℝ 1 (block2 : ThreeBlockSpace n → EuclideanSpace ℝ (Fin n)) x := by
    rw [block2_eq_clm]; exact (block2CLM n).contDiff.contDiffAt
  have hb3 : ContDiffAt ℝ 1 (block3 : ThreeBlockSpace n → EuclideanSpace ℝ (Fin n)) x := by
    rw [block3_eq_clm]; exact (block3CLM n).contDiff.contDiffAt
  have hg := (hf.gradient_right (m := 1) le_rfl).comp x hb3
  have hgi := fun i ↦ ((contDiffAt_piLp 2).mp hg) i
  have hb1i := fun i ↦ ((contDiffAt_piLp 2).mp hb1) i
  have hb2i := fun i ↦ ((contDiffAt_piLp 2).mp hb2) i
  have hv'i : ∀ i : Fin n,
      ContDiffAt ℝ 1 (fun y ↦ β * block1 y i + (1 - β) * (∇ f (block3 y) i) ^ 2) x := fun i ↦
    ((contDiffAt_const (c := β)).mul (hb1i i)).add
      ((contDiffAt_const (c := 1 - β)).mul ((hgi i).pow 2))
  have hv' : ContDiffAt ℝ 1 (fun y ↦ β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) x :=
    contDiffAt_piLp' 2 fun i ↦ by simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hv'i i
  have hm' : ContDiffAt ℝ 1 (fun y ↦ β • block2 y + (1 - β) • vecMul (vecSq (∇ f (block3 y)))
      (vecDiv (vecAddScalar (block2 y) (ε ^ 2))
        (vecAddScalar (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) (ε ^ 2)))) x :=
    contDiffAt_piLp' 2 fun i ↦ by
      have hratio := ((hb2i i).add (contDiffAt_const (c := ε ^ 2))).div
        ((hv'i i).add (contDiffAt_const (c := ε ^ 2))) (hv i).ne'
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        ((contDiffAt_const (c := β)).mul (hb2i i)).add
          ((contDiffAt_const (c := 1 - β)).mul (((hgi i).pow 2).mul hratio))
  have hw' : ContDiffAt ℝ 1 (fun y ↦ block3 y - α • vecMul
      (vecDiv (vecSqrtAddSq (block2 y) ε)
        (vecSqrtAddSq (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) ε))
      (∇ f (block3 y))) x :=
    hb3.sub ((contDiffAt_piLp' 2 fun i ↦ by
      have hnum := ((hb2i i).add (contDiffAt_const (c := ε ^ 2))).sqrt (hm i).ne'
      have hden := ((hv'i i).add (contDiffAt_const (c := ε ^ 2))).sqrt (hv i).ne'
      simpa [vecMul_apply, vecDiv_apply, vecSqrtAddSq_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] using (hnum.div hden (Real.sqrt_pos.mpr (hv i)).ne').mul (hgi i)).const_smul α)
  rw [adaDeltaStep_eq_add_inCLM]
  exact (((threeBlockIn1CLM n).contDiff.contDiffAt.comp x hv').add
    ((threeBlockIn2CLM n).contDiff.contDiffAt.comp x hm')).add
    ((threeBlockIn3CLM n).contDiff.contDiffAt.comp x hw')

/-- `adaDeltaStep α ε β f` is `C¹` at `(0, 0, w_star)` when `f` is `C²`, `∇f(w_star) = 0`,
and `ε ≠ 0`. -/
theorem contDiffAt_adaDeltaStep_zero_zero {n : ℕ} (α ε β : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    ContDiffAt ℝ 1 (adaDeltaStep α ε β f) (threeBlock 0 0 w_star) := by
  refine contDiffAt_adaDeltaStep α ε β (by simpa using hf) ?_ ?_ <;>
    intro i <;> simp [hcrit, sq_pos_iff.mpr hε]

/-- Exact Fréchet derivative of `adaDeltaStep α ε β f` at `(0, 0, w_star)`:
`diag(β • id, β • id, id - α • hessianOperator f w_star)` (independent of `ε ≠ 0`). -/
theorem hasFDerivAt_adaDeltaStep_zero_zero {n : ℕ} (α ε β : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    HasFDerivAt (adaDeltaStep α ε β f)
      (threeBlockDiagCLM (β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          α • TauCeti.hessianOperator f w_star))
      (threeBlock 0 0 w_star) := by
  let x_star : ThreeBlockSpace n := threeBlock 0 0 w_star
  have hb2_deriv : HasFDerivAt (block2 : ThreeBlockSpace n → EuclideanSpace ℝ (Fin n))
      (block2CLM n) x_star := by rw [block2_eq_clm]; exact (block2CLM n).hasFDerivAt
  have hb3_deriv : HasFDerivAt (block3 : ThreeBlockSpace n → EuclideanSpace ℝ (Fin n))
      (block3CLM n) x_star := by rw [block3_eq_clm]; exact (block3CLM n).hasFDerivAt
  have hgrad : HasFDerivAt (∇ f) (TauCeti.hessianOperator f w_star) (block3 x_star) := by
    simpa [x_star] using hf.hasFDerivAt_gradient
  have hg_fderiv := hgrad.comp x_star hb3_deriv
  have hgi_fderiv := fun i ↦ hasFDerivAt_coord hg_fderiv i
  have hgi_zero : ∀ i : Fin n, ∇ f (block3 x_star) i = 0 := fun i ↦ by simp [x_star, hcrit]
  have hsq_deriv := fun i ↦ hasFDerivAt_sq_zero_of_eq_zero (hgi_fderiv i) (hgi_zero i)
  have hb1_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun y : ThreeBlockSpace n ↦ block1 y i)
      x_star := fun i ↦ by
    rw [block1_eq_clm]; exact (hasFDerivAt_coord (block1CLM n).hasFDerivAt i).differentiableAt
  have hb2_diff := fun i ↦ (hasFDerivAt_coord hb2_deriv i).differentiableAt
  have hden_pos (i : Fin n) :
      0 < β * block1 x_star i + (1 - β) * (∇ f (block3 x_star) i) ^ 2 + ε ^ 2 := by
    simp [x_star, hcrit, sq_pos_iff.mpr hε]
  have hm_pos (i : Fin n) : 0 < block2 x_star i + ε ^ 2 := by simp [x_star, sq_pos_iff.mpr hε]
  have hv'i_diff : ∀ i : Fin n, DifferentiableAt ℝ
      (fun y : ThreeBlockSpace n ↦ β * block1 y i + (1 - β) * (∇ f (block3 y) i) ^ 2 + ε ^ 2)
      x_star := fun i ↦
    (((hb1_diff i).const_mul β).add
      ((hsq_deriv i).differentiableAt.const_mul (1 - β))).add_const (ε ^ 2)
  have hv'_deriv : HasFDerivAt
      (fun y : ThreeBlockSpace n ↦ β • block1 y + (1 - β) • vecSq (∇ f (block3 y)))
      ((β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp (block1CLM n))
      x_star := by
    have h := hasFDerivAt_smul_add_smul_vecSq β (1 - β) (block1CLM n)
      hg_fderiv (by simp [x_star, hcrit])
    rw [show (fun y : ThreeBlockSpace n ↦ β • block1CLM n y +
        (1 - β) • vecSq ((∇ f ∘ block3) y)) = fun y : ThreeBlockSpace n ↦
        β • block1 y + (1 - β) • vecSq (∇ f (block3 y)) from funext fun y ↦ by simp] at h
    exact h
  have hm'_deriv : HasFDerivAt
      (fun y : ThreeBlockSpace n ↦ β • block2 y + (1 - β) • vecMul (vecSq (∇ f (block3 y)))
        (vecDiv (vecAddScalar (block2 y) (ε ^ 2))
          (vecAddScalar (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) (ε ^ 2))))
      ((β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp (block2CLM n))
      x_star := by
    refine hasFDerivAt_euclidean fun i ↦ ?_
    have hratio_diff := differentiableAt_fun_div ((hb2_diff i).add_const (ε ^ 2))
      (hv'i_diff i) (hden_pos i).ne'
    have hmul_zero : HasFDerivAt
        (fun y : ThreeBlockSpace n ↦ (∇ f (block3 y) i) ^ 2 * ((block2 y i + ε ^ 2) /
          (β * block1 y i + (1 - β) * (∇ f (block3 y) i) ^ 2 + ε ^ 2)))
        (0 : ThreeBlockSpace n →L[ℝ] ℝ) x_star := by
      have hm := hasFDerivAt_mul_vanishing_left (hsq_deriv i) (by simp [hgi_zero i]) hratio_diff
      rwa [smul_zero] at hm
    have hsum := ((hasFDerivAt_coord hb2_deriv i).const_smul β).add (hmul_zero.const_smul (1 - β))
    rw [smul_zero, add_zero] at hsum
    rw [show (fun y : ThreeBlockSpace n ↦ (β • block2 y + (1 - β) • vecMul (vecSq (∇ f (block3 y)))
        (vecDiv (vecAddScalar (block2 y) (ε ^ 2))
          (vecAddScalar (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) (ε ^ 2)))) i) =
        ((β • fun y ↦ block2 y i) + (1 - β) • fun y ↦ (∇ f (block3 y) i) ^ 2 *
          ((block2 y i + ε ^ 2) /
            (β * block1 y i + (1 - β) * (∇ f (block3 y) i) ^ 2 + ε ^ 2))) from
      funext fun y ↦ by simp [smul_eq_mul]]
    exact hsum.congr_fderiv (by ext dx; simp [smul_eq_mul])
  have hw'_deriv : HasFDerivAt
      (fun y : ThreeBlockSpace n ↦ block3 y - α • vecMul
        (vecDiv (vecSqrtAddSq (block2 y) ε)
          (vecSqrtAddSq (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) ε))
        (∇ f (block3 y)))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        α • TauCeti.hessianOperator f w_star).comp (block3CLM n))
      x_star := by
    refine hasFDerivAt_euclidean fun i ↦ ?_
    have hratio_diff := differentiableAt_fun_div
      (((hb2_diff i).add_const (ε ^ 2)).sqrt (hm_pos i).ne')
      ((hv'i_diff i).sqrt (hden_pos i).ne') (Real.sqrt_pos.mpr (hden_pos i)).ne'
    have hratio_val : Real.sqrt (block2 x_star i + ε ^ 2) /
        Real.sqrt (β * block1 x_star i + (1 - β) * (∇ f (block3 x_star) i) ^ 2 + ε ^ 2) = 1 := by
      simp [x_star, hcrit, div_self (Real.sqrt_pos.mpr (sq_pos_iff.mpr hε)).ne']
    have hmul_deriv : HasFDerivAt
        (fun y : ThreeBlockSpace n ↦ ∇ f (block3 y) i * (Real.sqrt (block2 y i + ε ^ 2) /
          Real.sqrt (β * block1 y i + (1 - β) * (∇ f (block3 y) i) ^ 2 + ε ^ 2)))
        ((EuclideanSpace.proj i).comp ((TauCeti.hessianOperator f w_star).comp (block3CLM n)))
        x_star := by
      have hm := hasFDerivAt_mul_vanishing_left (hgi_fderiv i) (hgi_zero i) hratio_diff
      rwa [hratio_val, one_smul] at hm
    have hsub := (hasFDerivAt_coord hb3_deriv i).sub (hmul_deriv.const_smul α)
    rw [show (fun y : ThreeBlockSpace n ↦ (block3 y - α • vecMul
        (vecDiv (vecSqrtAddSq (block2 y) ε)
          (vecSqrtAddSq (β • block1 y + (1 - β) • vecSq (∇ f (block3 y))) ε))
        (∇ f (block3 y))) i) = fun y : ThreeBlockSpace n ↦ block3 y i - α *
        (∇ f (block3 y) i * (Real.sqrt (block2 y i + ε ^ 2) /
          Real.sqrt (β * block1 y i + (1 - β) * (∇ f (block3 y) i) ^ 2 + ε ^ 2))) from
      funext fun y ↦ by simp [smul_eq_mul, mul_comm]]
    exact hsub.congr_fderiv (by ext dx; simp [smul_eq_mul])
  rw [adaDeltaStep_eq_add_inCLM]
  exact ((((threeBlockIn1CLM n).hasFDerivAt.comp x_star hv'_deriv).add
    ((threeBlockIn2CLM n).hasFDerivAt.comp x_star hm'_deriv)).add
    ((threeBlockIn3CLM n).hasFDerivAt.comp x_star hw'_deriv)).congr_fderiv
    (by simp [threeBlockDiagCLM_def])

/-- The Jacobian of `adaDeltaStep α ε β f` at `(0, 0, w_star)` is independent of `ε ≠ 0`. -/
theorem fderiv_adaDeltaStep_zero_zero_eq_of_ne_zero {n : ℕ} (α ε₁ ε₂ β : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) :
    fderiv ℝ (adaDeltaStep α ε₁ β f) (threeBlock 0 0 w_star) =
      fderiv ℝ (adaDeltaStep α ε₂ β f) (threeBlock 0 0 w_star) := by
  rw [(hasFDerivAt_adaDeltaStep_zero_zero α ε₁ β hf hcrit hε₁).fderiv,
    (hasFDerivAt_adaDeltaStep_zero_zero α ε₂ β hf hcrit hε₂).fderiv]

/-- Complexified spectrum of the Jacobian of `adaDeltaStep α ε β f` at `(0, 0, w_star)`. -/
theorem complexifiedSpectrum_adaDeltaStep_zero_zero_iff {n : ℕ} (α ε β : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0)
    (hH : (hessianMatrix f w_star).IsHermitian) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (adaDeltaStep α ε β f) (threeBlock 0 0 w_star)).toLinearMap ↔
      (n ≠ 0 ∧ z = (β : ℂ)) ∨ ∃ i : Fin n, (1 - α * hH.eigenvalues i : ℂ) = z := by
  rw [(hasFDerivAt_adaDeltaStep_zero_zero α ε β hf hcrit hε).fderiv,
    complexifiedSpectrum_threeBlockDiagCLM, Set.mem_union, Set.mem_union,
    complexifiedSpectrum_smul_id β z,
    complexifiedSpectrum_id_sub_smul_hessianOperator α hH z]
  tauto

/-- Spectral attraction at `(0, 0, w_star)` for `adaDeltaStep` under `ε ≠ 0`, `0 < α`,
`0 ≤ β < 1`, and `μ_i < 2 / α`. -/
theorem isDiscreteAttractingPt_adaDeltaStep {n : ℕ} {α ε β : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 / α) :
    Dynamics.IsDiscreteAttractingPt (adaDeltaStep α ε β f) (threeBlock 0 0 w_star) := by
  refine ⟨critical_imp_fixedPt_adaDeltaStep α ε β f hcrit,
    (hasFDerivAt_adaDeltaStep_zero_zero α ε β hf hcrit hε).differentiableAt, fun z hz ↦ ?_⟩
  rw [complexifiedSpectrum_adaDeltaStep_zero_zero_iff α ε β hf hcrit hε hH.isHermitian z] at hz
  rcases hz with ⟨_, rfl⟩ | ⟨i, rfl⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hβ0]; exact hβ1
  · exact norm_coe_one_sub_mul_lt_one hα (hH.eigenvalues_pos i) (hbound i)

/-- Local exponential stability of `adaDeltaStep` at `(0, 0, w_star)` under Table II. -/
theorem isLocallyExpStablePt_adaDeltaStep {n : ℕ} {α ε β : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 / α) :
    Dynamics.IsLocallyExpStablePt (adaDeltaStep α ε β f) (threeBlock 0 0 w_star) :=
  (isDiscreteAttractingPt_adaDeltaStep hε hα hβ0 hβ1 hf hcrit hH hbound).isLocallyExpStablePt
    (contDiffAt_adaDeltaStep_zero_zero α ε β hf hcrit hε)

/-- Local convergence of `adaDeltaStep` orbits to `(0, 0, w_star)` under Table II hypotheses. -/
theorem tendsto_adaDeltaStep_of_near {n : ℕ} {α ε β : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 / α) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - threeBlock 0 0 w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ (adaDeltaStep α ε β f)^[t] x₀) atTop (𝓝 (threeBlock 0 0 w_star)) :=
  (isLocallyExpStablePt_adaDeltaStep hε hα hβ0 hβ1 hf hcrit hH hbound).tendsto_atTop

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for `adaDeltaStep` attraction. -/
theorem isDiscreteAttractingPt_adaDeltaStep_of_sup' {n : ℕ} [NeZero n] {α ε β : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α) :
    Dynamics.IsDiscreteAttractingPt (adaDeltaStep α ε β f) (threeBlock 0 0 w_star) :=
  isDiscreteAttractingPt_adaDeltaStep hε hα hβ0 hβ1 hf hcrit hH fun i ↦
    (Finset.le_sup' hH.isHermitian.eigenvalues (Finset.mem_univ i)).trans_lt hsup

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for `adaDeltaStep` exp. stability. -/
theorem isLocallyExpStablePt_adaDeltaStep_of_sup' {n : ℕ} [NeZero n] {α ε β : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α) :
    Dynamics.IsLocallyExpStablePt (adaDeltaStep α ε β f) (threeBlock 0 0 w_star) :=
  (isDiscreteAttractingPt_adaDeltaStep_of_sup' hε hα hβ0 hβ1 hf hcrit hH
    hsup).isLocallyExpStablePt (contDiffAt_adaDeltaStep_zero_zero α ε β hf hcrit hε)

/-- Table II hyperparameter bound (`[NeZero n]` `sup'` form) for `adaDeltaStep` convergence. -/
theorem tendsto_adaDeltaStep_of_sup' {n : ℕ} [NeZero n] {α ε β : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - threeBlock 0 0 w_star‖ < δ →
      Tendsto (fun t : ℕ ↦ (adaDeltaStep α ε β f)^[t] x₀) atTop (𝓝 (threeBlock 0 0 w_star)) :=
  (isLocallyExpStablePt_adaDeltaStep_of_sup' hε hα hβ0 hβ1 hf hcrit hH hsup).tendsto_atTop

/-- `IsLocalMin` wrapper for local exponential stability of `adaDeltaStep`. -/
theorem isLocallyExpStablePt_adaDeltaStep_of_isLocalMin {n : ℕ} {α ε β : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : ∀ i : Fin n, hH.isHermitian.eigenvalues i < 2 / α) :
    Dynamics.IsLocallyExpStablePt (adaDeltaStep α ε β f) (threeBlock 0 0 w_star) :=
  isLocallyExpStablePt_adaDeltaStep hε hα hβ0 hβ1 hf
    (gradient_eq_zero_of_isLocalMin hmin) hH hbound

/-- `IsLocalMin` wrapper (`[NeZero n]` `sup'` form) for `adaDeltaStep` exp. stability. -/
theorem isLocallyExpStablePt_adaDeltaStep_of_isLocalMin_of_sup' {n : ℕ} [NeZero n] {α ε β : ℝ}
    (hε : ε ≠ 0) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hsup : Finset.univ.sup' Finset.univ_nonempty hH.isHermitian.eigenvalues < 2 / α) :
    Dynamics.IsLocallyExpStablePt (adaDeltaStep α ε β f) (threeBlock 0 0 w_star) :=
  isLocallyExpStablePt_adaDeltaStep_of_sup' hε hα hβ0 hβ1 hf
    (gradient_eq_zero_of_isLocalMin hmin) hH hsup

/-! #### Zeiler `α = 1` quadratic dichotomy (`f(w) = (c / 2) w^2`) -/

/-- One-dimensional quadratic objective `w ↦ (c / 2) * (w 0)^2` from Section V.C. -/
noncomputable def quadObj (c : ℝ) (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (c / 2) * (w 0) ^ 2

theorem quadObj_def (c : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    quadObj c w = (c / 2) * (w 0) ^ 2 := by rfl

@[simp, grind =]
theorem quadObj_apply (c : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    quadObj c w = (c / 2) * (w 0) ^ 2 := by rfl

private lemma quadObj_eq_mul_norm_sq (c : ℝ) :
    quadObj c = fun w : EuclideanSpace ℝ (Fin 1) ↦ c / 2 * ‖w‖ ^ 2 + 0 := by
  ext w; rw [quadObj_apply, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]

/-- `quadObj c` is `C^2` everywhere on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_quadObj (c : ℝ) : ContDiff ℝ 2 (quadObj c) := by
  rw [show quadObj c = fun w : EuclideanSpace ℝ (Fin 1) ↦ (c / 2) * (w 0) ^ 2 from
    funext (quadObj_def c)]
  exact contDiff_const.mul ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))).pow 2)

/-- The gradient of `quadObj c` at `w` is `c • w`. -/
@[simp, grind =]
theorem gradient_quadObj (c : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    ∇ (quadObj c) w = c • w := by
  rw [quadObj_eq_mul_norm_sq c]; exact TauCeti.gradient_mul_norm_sq_add c 0 w

/-- The Hessian matrix of `quadObj c` at `0` is the `1 × 1` diagonal matrix `diag(c)`. -/
theorem hessianMatrix_quadObj_zero (c : ℝ) :
    hessianMatrix (quadObj c) 0 = Matrix.diagonal fun _ : Fin 1 ↦ c := by
  have hgrad : ∇ (quadObj c) = fun w : EuclideanSpace ℝ (Fin 1) ↦ c • w :=
    funext (gradient_quadObj c)
  have hhess : TauCeti.hessianOperator (quadObj c) 0 =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [← TauCeti.fderiv_gradient, hgrad]
    exact ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.const_smul c).fderiv
  ext i j; fin_cases i; fin_cases j; simp [hessianMatrix_apply, hhess]

/-- For `0 < c`, the Hessian matrix of `quadObj c` at `0` is positive definite. -/
theorem posDef_hessianMatrix_quadObj_zero {c : ℝ} (hc : 0 < c) :
    (hessianMatrix (quadObj c) 0).PosDef := by
  rw [hessianMatrix_quadObj_zero c, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_diagonal _, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec_diagonal]
  rw [show x 0 * (c * x 0) = c * (x 0) ^ 2 by ring]
  exact mul_pos hc (sq_pos_iff.mpr hx0)

private lemma eigenvalues_hessianMatrix_quadObj_zero {c : ℝ} (hc : 0 < c) (i : Fin 1) :
    (posDef_hessianMatrix_quadObj_zero hc).isHermitian.eigenvalues i = c := by
  let hH := (posDef_hessianMatrix_quadObj_zero hc).isHermitian
  let v := (hH.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
      simpa [v, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (hH.eigenvectorBasis i)
    rw [← hsq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hv_mul : hessianMatrix (quadObj c) 0 *ᵥ v = c • v := by
    rw [hessianMatrix_quadObj_zero c]; ext j; simp [Matrix.mulVec_diagonal]
  rw [hH.eigenvalues_eq i]
  simp only [RCLike.re_to_real, star_trivial]
  change v ⬝ᵥ (hessianMatrix (quadObj c) 0 *ᵥ v) = c
  rw [hv_mul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]

/-- **Zeiler (`α = 1`) quadratic convergence**: for ANY `c ∈ (0, 2)`, `ε ≠ 0`, and `β ∈ [0, 1)`,
AdaDelta with `α = 1` on `quadObj c` is locally exponentially stable at `(0, 0, 0)`. -/
theorem adaDelta_zeiler_converges_of_c_lt_two {c ε β : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 2) (hε : ε ≠ 0) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    Dynamics.IsDiscreteAttractingPt (adaDeltaStep 1 ε β (quadObj c)) (threeBlock 0 0 0) ∧
      Dynamics.IsLocallyExpStablePt (adaDeltaStep 1 ε β (quadObj c)) (threeBlock 0 0 0) ∧
      ∃ δ > 0, ∀ x₀, ‖x₀ - threeBlock 0 0 0‖ < δ →
        Tendsto (fun t : ℕ ↦ (adaDeltaStep 1 ε β (quadObj c))^[t] x₀) atTop
          (𝓝 (threeBlock 0 0 0)) := by
  have hf : ContDiffAt ℝ 2 (quadObj c) 0 := (contDiff_quadObj c).contDiffAt
  have hcrit : ∇ (quadObj c) 0 = 0 := by simp
  have hH := posDef_hessianMatrix_quadObj_zero hc.1
  have hatt := isDiscreteAttractingPt_adaDeltaStep hε one_pos hβ.1 hβ.2 hf hcrit hH fun i ↦ by
    rw [eigenvalues_hessianMatrix_quadObj_zero hc.1 i, div_one]; exact hc.2
  have hexp := hatt.isLocallyExpStablePt (contDiffAt_adaDeltaStep_zero_zero 1 ε β hf hcrit hε)
  exact ⟨hatt, hexp, hexp.tendsto_atTop⟩

/-- Section V.C convergence witness `c = 1.9` for AdaDelta (`α = 1`). -/
theorem adaDelta_zeiler_19_10_converges {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    Dynamics.IsDiscreteAttractingPt (adaDeltaStep 1 ε β (quadObj (19 / 10))) (threeBlock 0 0 0) ∧
      Dynamics.IsLocallyExpStablePt (adaDeltaStep 1 ε β (quadObj (19 / 10)))
        (threeBlock 0 0 0) ∧
      ∃ δ > 0, ∀ x₀, ‖x₀ - threeBlock 0 0 0‖ < δ →
        Tendsto (fun t : ℕ ↦ (adaDeltaStep 1 ε β (quadObj (19 / 10)))^[t] x₀) atTop
          (𝓝 (threeBlock 0 0 0)) :=
  adaDelta_zeiler_converges_of_c_lt_two ⟨by norm_num, by norm_num⟩ hε hβ

private lemma adaDelta_quadObj_orbit_nonneg {c ε β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : ThreeBlockSpace 1)
    (hv₀ : 0 ≤ block1 x₀ 0) (hm₀ : 0 ≤ block2 x₀ 0) (t : ℕ) :
    0 ≤ block1 ((adaDeltaStep 1 ε β (quadObj c))^[t] x₀) 0 ∧
      0 ≤ block2 ((adaDeltaStep 1 ε β (quadObj c))^[t] x₀) 0 := by
  let F := adaDeltaStep 1 ε β (quadObj c)
  induction t with
  | zero => exact ⟨hv₀, hm₀⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hv_next : 0 ≤ block1 (F (F^[t] x₀)) 0 := by
      simp only [F, block1_adaDeltaStep, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vecSq_apply, gradient_quadObj]
      exact add_nonneg (mul_nonneg hβ0 ih.1) (mul_nonneg (sub_nonneg.mpr hβ1.le) (sq_nonneg _))
    have hm_next : 0 ≤ block2 (F (F^[t] x₀)) 0 := by
      simp only [F, block2_adaDeltaStep, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vecMul_apply, vecSq_apply, vecDiv_apply, vecAddScalar_apply, gradient_quadObj]
      have hnum : 0 ≤ block2 (F^[t] x₀) 0 + ε ^ 2 := add_nonneg ih.2 (sq_nonneg _)
      have hv_sum : 0 ≤ β * block1 (F^[t] x₀) 0 + (1 - β) * (c * block3 (F^[t] x₀) 0) ^ 2 := by
        simpa [F, block1_adaDeltaStep, gradient_quadObj] using hv_next
      exact add_nonneg (mul_nonneg hβ0 ih.2) (mul_nonneg (sub_nonneg.mpr hβ1.le)
        (mul_nonneg (sq_nonneg _) (div_nonneg hnum (add_nonneg hv_sum (sq_nonneg _)))))
    exact ⟨hv_next, hm_next⟩

/-- **Zeiler (`α = 1`) quadratic instability**: for ANY `c > 2`, `ε ≠ 0`, and `β ∈ [0, 1)`,
AdaDelta with `α = 1` on `quadObj c` is neither discrete-time attracting nor Lyapunov stable. -/
theorem adaDelta_zeiler_unstable_of_c_gt_two {c ε β : ℝ}
    (hc : 2 < c) (hε : ε ≠ 0) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    ¬ Dynamics.IsDiscreteAttractingPt (adaDeltaStep 1 ε β (quadObj c)) (threeBlock 0 0 0) ∧
      ¬ Dynamics.IsLyapunovStablePt (adaDeltaStep 1 ε β (quadObj c)) (threeBlock 0 0 0) := by
  let F := adaDeltaStep 1 ε β (quadObj c)
  have hf : ContDiffAt ℝ 2 (quadObj c) 0 := (contDiff_quadObj c).contDiffAt
  have hcrit : ∇ (quadObj c) 0 = 0 := by simp
  have hc0 : 0 < c := by linarith
  have hH := posDef_hessianMatrix_quadObj_zero hc0
  have hnot_att : ¬ Dynamics.IsDiscreteAttractingPt F (threeBlock 0 0 0) := by
    intro hat
    have hmem : (1 - c : ℂ) ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ F (threeBlock 0 0 0)).toLinearMap := by
      rw [complexifiedSpectrum_adaDeltaStep_zero_zero_iff 1 ε β hf hcrit hε hH.isHermitian]
      refine Or.inr ⟨0, ?_⟩
      rw [eigenvalues_hessianMatrix_quadObj_zero hc0 0]; push_cast; ring
    have hlt := hat.isDiscreteAttracting ((1 - c : ℝ) : ℂ) (by simpa using hmem)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hlt; linarith
  have hnot_stab : ¬ Dynamics.IsLyapunovStablePt F (threeBlock 0 0 0) := by
    intro hstab
    let θ : ℝ := (c + 2) / (2 * c)
    have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ_lt : θ < 1 := by dsimp [θ]; rw [div_lt_one (by linarith)]; linarith
    let B : ℝ := ε ^ 2 * (1 / θ ^ 2 - 1)
    have hB_pos : 0 < B :=
      mul_pos (sq_pos_iff.mpr hε) (sub_pos.mpr ((one_lt_div (pow_pos hθ_pos 2)).mpr (by nlinarith)))
    let A : ℝ := β + (1 - β) * c ^ 2 + 1
    have hA_pos : 0 < A := by linarith [hβ.1, mul_nonneg (sub_nonneg.mpr hβ.2.le) (sq_nonneg c)]
    let δ₀ : ℝ := min 1 (B / A)
    have hδ₀_pos : 0 < δ₀ := lt_min one_pos (div_pos hB_pos hA_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab.2 δ₀ hδ₀_pos
    let w₀ : ℝ := δ / 2
    have hw₀_pos : 0 < w₀ := half_pos hδ_pos
    let w₀_vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![w₀]
    let x₀ : ThreeBlockSpace 1 := threeBlock 0 0 w₀_vec
    have hx₀_norm : ‖x₀ - threeBlock 0 0 0‖ < δ := by
      have hx₀_eq : ‖x₀ - threeBlock 0 0 0‖ = w₀ := by
        rw [show x₀ - threeBlock 0 0 0 = threeBlock 0 0 w₀_vec by simp [x₀],
          norm_threeBlock_zero_zero]
        have hsq : ‖w₀_vec‖ ^ 2 = w₀ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [w₀_vec, Real.norm_eq_abs]
        nlinarith [norm_nonneg w₀_vec, hw₀_pos]
      rw [hx₀_eq]; exact half_lt_self hδ_pos
    have horbit_norm : ∀ t : ℕ, ‖F^[t] x₀‖ < δ₀ := fun t ↦ by simpa using hδ x₀ hx₀_norm t
    have h_abs_le (z : EuclideanSpace ℝ (Fin 1)) : |z 0| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have horbit_grow : ∀ t : ℕ, (c / 2) ^ t * w₀ ≤ |block3 (F^[t] x₀) 0| := fun t ↦ by
      induction t with
      | zero => simp [x₀, w₀_vec, abs_of_pos hw₀_pos]
      | succ t ih =>
        let xt := F^[t] x₀
        have hnn := adaDelta_quadObj_orbit_nonneg (c := c) (ε := ε) hβ.1 hβ.2 x₀
          (by simp [x₀]) (by simp [x₀]) t
        have hxt_norm : ‖xt‖ < δ₀ := horbit_norm t
        have hv_lt : block1 xt 0 < δ₀ := (le_abs_self _).trans_lt
          ((h_abs_le (block1 xt)).trans_lt ((norm_block1_le xt).trans_lt hxt_norm))
        have hw_abs_lt : |block3 xt 0| < δ₀ :=
          (h_abs_le (block3 xt)).trans_lt ((norm_block3_le xt).trans_lt hxt_norm)
        have hw_sq_lt : (block3 xt 0) ^ 2 < δ₀ := by
          have hw_le1 : |block3 xt 0| ≤ 1 := hw_abs_lt.le.trans (min_le_left _ _)
          calc (block3 xt 0) ^ 2 = |block3 xt 0| * |block3 xt 0| := by rw [← sq_abs, sq]
            _ ≤ 1 * |block3 xt 0| := mul_le_mul_of_nonneg_right hw_le1 (abs_nonneg _)
            _ < δ₀ := by simpa using hw_abs_lt
        let v' : ℝ := β * block1 xt 0 + (1 - β) * (c * block3 xt 0) ^ 2
        have hv'_nonneg : 0 ≤ v' :=
          add_nonneg (mul_nonneg hβ.1 hnn.1) (mul_nonneg (sub_nonneg.mpr hβ.2.le) (sq_nonneg _))
        have hv'_le_B : v' ≤ B := by
          have hterm1 : β * block1 xt 0 ≤ β * δ₀ := mul_le_mul_of_nonneg_left hv_lt.le hβ.1
          have hterm2 : (1 - β) * (c * block3 xt 0) ^ 2 ≤ (1 - β) * c ^ 2 * δ₀ := by
            rw [mul_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left hw_sq_lt.le
              (mul_nonneg (sub_nonneg.mpr hβ.2.le) (sq_nonneg c))
          have h3 : v' ≤ A * δ₀ := by dsimp [v', A]; nlinarith [hδ₀_pos]
          exact h3.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hA_pos.le).trans_eq
            (mul_div_cancel₀ B hA_pos.ne'))
        have hv'_add_le : v' + ε ^ 2 ≤ ε ^ 2 / θ ^ 2 := by
          have hB_eq : B + ε ^ 2 = ε ^ 2 / θ ^ 2 := by dsimp [B]; ring
          linarith
        let q : ℝ := Real.sqrt (block2 xt 0 + ε ^ 2) / Real.sqrt (v' + ε ^ 2)
        have hv'_den_pos : 0 < v' + ε ^ 2 := add_pos_of_nonneg_of_pos hv'_nonneg (sq_pos_iff.mpr hε)
        have hq_sq : θ ^ 2 ≤ q ^ 2 := by
          dsimp [q]; rw [div_pow (Real.sqrt _), Real.sq_sqrt (by linarith [hnn.2, sq_nonneg ε]),
            Real.sq_sqrt hv'_den_pos.le]
          calc θ ^ 2 = ε ^ 2 / (ε ^ 2 / θ ^ 2) := by field_simp [hθ_pos.ne', hε]
            _ ≤ ε ^ 2 / (v' + ε ^ 2) :=
                div_le_div_of_nonneg_left (sq_nonneg ε) hv'_den_pos hv'_add_le
            _ ≤ (block2 xt 0 + ε ^ 2) / (v' + ε ^ 2) :=
                div_le_div_of_nonneg_right (by linarith [hnn.2]) hv'_den_pos.le
        have hq_nonneg : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hθ_le_q : θ ≤ q := by nlinarith
        have hqc_ge : (c + 2) / 2 ≤ q * c := by
          have h1 := mul_le_mul_of_nonneg_right hθ_le_q hc0.le
          rw [show θ * c = (c + 2) / 2 by dsimp [θ]; field_simp [hc0.ne']] at h1; linarith
        have hmult_ge : c / 2 ≤ |1 - q * c| := by rw [abs_of_neg (by linarith)]; linarith
        have hv'_eq : (β • block1 xt + (1 - β) • vecSq (c • block3 xt)) 0 = v' := by
          simp [v', mul_pow]
        have hstep_w : block3 (F xt) 0 = (1 - q * c) * block3 xt 0 := by
          simp only [F, block3_adaDeltaStep, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            one_mul, vecMul_apply, vecDiv_apply, vecSqrtAddSq_apply, gradient_quadObj]
          rw [hv'_eq]; simp only [q]; ring
        rw [Function.iterate_succ_apply']; change (c / 2) ^ (t + 1) * w₀ ≤ |block3 (F xt) 0|
        rw [hstep_w, abs_mul, pow_succ']
        calc (c / 2) * (c / 2) ^ t * w₀ = (c / 2) * ((c / 2) ^ t * w₀) := by ring
          _ ≤ (c / 2) * |block3 xt 0| := mul_le_mul_of_nonneg_left ih (by positivity)
          _ ≤ |1 - q * c| * |block3 xt 0| := mul_le_mul_of_nonneg_right hmult_ge (abs_nonneg _)
    have hupper : ∀ t : ℕ, |block3 (F^[t] x₀) 0| < δ₀ := fun t ↦
      (h_abs_le (block3 (F^[t] x₀))).trans_lt ((norm_block3_le _).trans_lt (horbit_norm t))
    obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by linarith : 1 < c / 2)).eventually_gt_atTop (δ₀ / w₀)).exists
    linarith [horbit_grow N, hupper N, (div_lt_iff₀ hw₀_pos).mp hN]
  exact ⟨hnot_att, hnot_stab⟩

/-- Section V.C non-convergence witness `c = 2.1` for AdaDelta (`α = 1`). -/
theorem adaDelta_zeiler_21_10_unstable {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    ¬ Dynamics.IsDiscreteAttractingPt (adaDeltaStep 1 ε β (quadObj (21 / 10)))
        (threeBlock 0 0 0) ∧
      ¬ Dynamics.IsLyapunovStablePt (adaDeltaStep 1 ε β (quadObj (21 / 10)))
        (threeBlock 0 0 0) :=
  adaDelta_zeiler_unstable_of_c_gt_two (by norm_num) hε hβ

end AdaDelta

end Papers.arxiv_2102_09804
