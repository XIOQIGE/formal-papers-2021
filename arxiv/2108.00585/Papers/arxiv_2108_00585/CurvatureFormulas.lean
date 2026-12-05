module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Papers.arxiv_2108_00585.Invariants

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-Complex Gauss Map Curvature Formulas, Surface Classification, and $O(2,2)$ Invariance

This module establishes the split-complex and null-curve curvature formulas of Section 4 of
`arXiv:2108.00585v1` under standard Lean axioms:

1. **Bivector pairings (`exteriorPower.wedge`, `exteriorPower.pairingDual`, `exteriorPower.map`)**:
   constructs `exteriorBilinForm`, `r42DoubleBilin`, `doubleWedge`, `doubleWedgeHermitianNormSq`,
   and `r42Wedge` on Mathlib's second exterior powers over `Double` and `ℝ`.
2. **Gauss map curvature identities `(4.1)`**: expresses `gaussCurvature`, `normalCurvature`, and
   `coeffE ^ 4 * (K ^ 2 - κ ^ 2)` in terms of `gaussPhi` and `gaussPhiDeriv` along any `C³`
   minimal Lorentz surface in isothermal coordinates.
3. **Null-curve curvature formulas `(4.2)`**: evaluates `gaussCurvature`, `normalCurvature`, and
   `K ^ 2 - κ ^ 2` for `isoSplitting α₁ α₂` in terms of `α₁', α₂', α₁'', α₂''`.
4. **Type classification & motion invariance**: proves Proposition 4.1
   (`isGeneralTypeAt_iff_curvatures`, `isFirstOrSecondTypeAt_iff_curvatures`,
   `isThirdTypeAt_iff_curvatures`), `O(2,2,ℝ)` / `SO(2,2,ℝ)` transformation laws
   (`gaussCurvature_r42Affine`, `normalCurvature_r42Affine`), and `C^∞` regularity of `K` and `κ`.

## Source correspondence

- `main.tex` (`arXiv:2108.00585v1`), §4 (lines 426–456):
  - `(4.1)` (``): `gaussCurvature_eq_gaussPhi`,
    `normalCurvature_eq_gaussPhi`, `doubleNormSq_gaussPhiDeriv_eq_curvatures`.
  - `(4.2)` (``): `gaussCurvature_isoSplitting`,
    `gaussCurvature_isoSplitting_inner`, `normalCurvature_isoSplitting`,
    `curvatures_sq_sub_isoSplitting`.
  - Proposition 4.1 (``): `isGeneralTypeAt_iff_curvatures`,
    `isFirstOrSecondTypeAt_iff_curvatures`, `isThirdTypeAt_iff_curvatures`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix
open Filter Set

namespace Papers.arxiv_2108_00585

/-! ### 1. Split-Complex and Real Bivector Pairings -/

section BivectorPairings

/-- Exterior-power bilinear form induced by a bilinear form `B : BilinForm R M` via
`exteriorPower.pairingDual ∘ exteriorPower.map n B`. -/
noncomputable def exteriorBilinForm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (n : ℕ) : LinearMap.BilinForm R (⋀[R]^n M) :=
  (exteriorPower.pairingDual R M n).comp (exteriorPower.map n B)

theorem exteriorBilinForm_def {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (n : ℕ) :
    exteriorBilinForm B n = (exteriorPower.pairingDual R M n).comp (exteriorPower.map n B) := rfl

private lemma exteriorBilinForm_ιMulti_ιMulti {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : LinearMap.BilinForm R M) (n : ℕ) (v w : Fin n → M) :
    exteriorBilinForm B n (exteriorPower.ιMulti R n v) (exteriorPower.ιMulti R n w) =
      (Matrix.of fun i j ↦ B (v j) (w i)).det := by
  simp [exteriorBilinForm]

/-- `Double`-bilinear neutral inner product form on `Fin 4 → Double` corresponding to
`r42DoubleInner`. -/
noncomputable def r42DoubleBilin : LinearMap.BilinForm Double (Fin 4 → Double) :=
  LinearMap.mk₂ Double r42DoubleInner
    (fun _ _ _ ↦ by
      simp only [r42DoubleInner_def, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [r42DoubleInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [r42DoubleInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [r42DoubleInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp] theorem r42DoubleBilin_apply (a b : Fin 4 → Double) :
    r42DoubleBilin a b = r42DoubleInner a b := rfl

/-- Exterior wedge product `a ∧ b` in `⋀[Double]^2 (Fin 4 → Double)`. -/
noncomputable def doubleWedge (a b : Fin 4 → Double) : ⋀[Double]^2 (Fin 4 → Double) :=
  exteriorPower.wedge Double (Fin 4 → Double) 1 1
    (exteriorPower.ιMulti Double 1 ![a]) (exteriorPower.ιMulti Double 1 ![b])

theorem doubleWedge_def (a b : Fin 4 → Double) :
    doubleWedge a b = exteriorPower.wedge Double (Fin 4 → Double) 1 1
      (exteriorPower.ιMulti Double 1 ![a]) (exteriorPower.ιMulti Double 1 ![b]) := rfl

theorem doubleWedge_eq_ιMulti (a b : Fin 4 → Double) :
    doubleWedge a b = exteriorPower.ιMulti Double 2 ![a, b] := by
  apply Subtype.ext
  rw [doubleWedge_def, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1; funext i; fin_cases i <;> rfl

/-- Real Hermitian norm squared `‖a ∧ b‖² = Re ⟨a ∧ b, ā ∧ b̄⟩` of a simple split-complex
bivector in `⋀[Double]^2 (Fin 4 → Double)`. -/
noncomputable def doubleWedgeHermitianNormSq (a b : Fin 4 → Double) : ℝ :=
  (exteriorBilinForm r42DoubleBilin 2 (doubleWedge a b)
    (doubleWedge (conjDoubleVec a) (conjDoubleVec b))).re

theorem doubleWedgeHermitianNormSq_def (a b : Fin 4 → Double) :
    doubleWedgeHermitianNormSq a b =
      (exteriorBilinForm r42DoubleBilin 2 (doubleWedge a b)
        (doubleWedge (conjDoubleVec a) (conjDoubleVec b))).re := rfl

/-- Exterior wedge product `u ∧ v` in `⋀[ℝ]^2 (Fin 4 → ℝ)`. -/
noncomputable def r42Wedge (u v : Fin 4 → ℝ) : ⋀[ℝ]^2 (Fin 4 → ℝ) :=
  exteriorPower.wedge ℝ (Fin 4 → ℝ) 1 1
    (exteriorPower.ιMulti ℝ 1 ![u]) (exteriorPower.ιMulti ℝ 1 ![v])

theorem r42Wedge_def (u v : Fin 4 → ℝ) :
    r42Wedge u v = exteriorPower.wedge ℝ (Fin 4 → ℝ) 1 1
      (exteriorPower.ιMulti ℝ 1 ![u]) (exteriorPower.ιMulti ℝ 1 ![v]) := rfl

theorem r42Wedge_eq_ιMulti (u v : Fin 4 → ℝ) :
    r42Wedge u v = exteriorPower.ιMulti ℝ 2 ![u, v] := by
  apply Subtype.ext
  rw [r42Wedge_def, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1; funext i; fin_cases i <;> rfl

theorem r42DoubleBilin_exteriorBilinForm_doubleWedge (a b c d : Fin 4 → Double) :
    exteriorBilinForm r42DoubleBilin 2 (doubleWedge a b) (doubleWedge c d) =
      r42DoubleInner a c * r42DoubleInner b d - r42DoubleInner a d * r42DoubleInner b c := by
  rw [doubleWedge_eq_ιMulti, doubleWedge_eq_ιMulti, exteriorBilinForm_ιMulti_ιMulti,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    r42DoubleBilin_apply]
  ring

theorem r42Bilin_exteriorBilinForm_r42Wedge (u₁ v₁ u₂ v₂ : Fin 4 → ℝ) :
    exteriorBilinForm (PseudoEuclidean.signedBilinForm r42Sign) 2
        (r42Wedge u₁ v₁) (r42Wedge u₂ v₂) =
      r42Inner u₁ u₂ * r42Inner v₁ v₂ - r42Inner u₁ v₂ * r42Inner v₁ u₂ := by
  rw [r42Wedge_eq_ιMulti, r42Wedge_eq_ιMulti, exteriorBilinForm_ιMulti_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  change r42Inner u₁ u₂ * r42Inner v₁ v₂ - r42Inner v₁ u₂ * r42Inner u₁ v₂ = _
  rw [r42Inner_comm v₁ u₂, r42Inner_comm u₁ v₂]
  ring

theorem doubleWedgeHermitianNormSq_eq (a b : Fin 4 → Double) :
    doubleWedgeHermitianNormSq a b =
      (r42DoubleInner a (conjDoubleVec a) * r42DoubleInner b (conjDoubleVec b) -
        r42DoubleInner a (conjDoubleVec b) * r42DoubleInner b (conjDoubleVec a)).re := by
  rw [doubleWedgeHermitianNormSq_def, r42DoubleBilin_exteriorBilinForm_doubleWedge]

private lemma r42DoubleInner_jVec_conj_gen (a b c d : Fin 4 → ℝ) :
    r42DoubleInner (jVec a b) (conjDoubleVec (jVec c d)) =
      ⟨r42Inner a c - r42Inner b d, r42Inner b c - r42Inner a d⟩ := by
  ext <;> simp only [r42DoubleInner_def, jVec_def, conjDoubleVec_def,
    SplitComplex.star_mk, r42Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_four,
    Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

private lemma doubleWedgeHermitianNormSq_jVec (u v w z : Fin 4 → ℝ) :
    doubleWedgeHermitianNormSq (jVec u v) (jVec w z) =
      (r42Quad u - r42Quad v) * (r42Quad w - r42Quad z) -
        ((r42Inner u w - r42Inner v z) ^ 2 - (r42Inner v w - r42Inner u z) ^ 2) := by
  rw [doubleWedgeHermitianNormSq_eq, r42DoubleInner_jVec_conj, r42DoubleInner_jVec_conj,
    r42DoubleInner_jVec_conj_gen, r42DoubleInner_jVec_conj_gen, r42Inner_comm w u,
    r42Inner_comm z v, r42Inner_comm z u, r42Inner_comm w v]
  simp only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, smul_eq_mul]
  ring

private lemma r42DoubleInner_nullVec_conj_gen (a₁ a₂ b₁ b₂ : Fin 4 → ℝ) :
    r42DoubleInner (nullVec a₁ a₂) (conjDoubleVec (nullVec b₁ b₂)) =
      r42Inner a₁ b₂ • qBarNull + r42Inner a₂ b₁ • qNull := by
  ext <;> simp only [r42DoubleInner_def, nullVec_def, conjDoubleVec_def,
    r42Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_four,
    Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    SplitComplex.re_ePlus, SplitComplex.im_ePlus, SplitComplex.re_eMinus, SplitComplex.im_eMinus,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, invOf_eq_inv] <;> ring

/-- Splitting formula `(4.2)` numerator:
`‖(α₁' q̄ + α₂' q) ∧ (α₁'' q̄ + α₂'' q)‖² = ⟨α₁' ∧ α₁'', α₂' ∧ α₂''⟩`. -/
theorem doubleWedgeHermitianNormSq_nullVec (a₁ a₂ b₁ b₂ : Fin 4 → ℝ) :
    doubleWedgeHermitianNormSq (nullVec a₁ a₂) (nullVec b₁ b₂) =
      exteriorBilinForm (PseudoEuclidean.signedBilinForm r42Sign) 2
        (r42Wedge a₁ b₁) (r42Wedge a₂ b₂) := by
  rw [doubleWedgeHermitianNormSq_eq, r42Bilin_exteriorBilinForm_r42Wedge,
    r42DoubleInner_nullVec_conj_gen, r42DoubleInner_nullVec_conj_gen,
    r42DoubleInner_nullVec_conj_gen, r42DoubleInner_nullVec_conj_gen,
    r42Inner_comm b₁ a₂, r42Inner_comm b₂ a₁, r42Inner_comm a₂ a₁, r42Inner_comm b₂ b₁]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.im_smul, SplitComplex.re_ePlus, SplitComplex.im_ePlus,
    SplitComplex.re_eMinus, SplitComplex.im_eMinus, invOf_eq_inv]
  ring

private lemma det_fin_four_comm {R : Type*} [CommRing R] (r₀ r₁ r₂ r₃ : Fin 4 → R) :
    Matrix.det ![r₀, r₁, r₂, r₃] =
      r₀ 0 * (r₁ 1 * (r₂ 2 * r₃ 3 - r₂ 3 * r₃ 2) - r₁ 2 * (r₂ 1 * r₃ 3 - r₂ 3 * r₃ 1) +
        r₁ 3 * (r₂ 1 * r₃ 2 - r₂ 2 * r₃ 1)) -
      r₀ 1 * (r₁ 0 * (r₂ 2 * r₃ 3 - r₂ 3 * r₃ 2) - r₁ 2 * (r₂ 0 * r₃ 3 - r₂ 3 * r₃ 0) +
        r₁ 3 * (r₂ 0 * r₃ 2 - r₂ 2 * r₃ 0)) +
      r₀ 2 * (r₁ 0 * (r₂ 1 * r₃ 3 - r₂ 3 * r₃ 1) - r₁ 1 * (r₂ 0 * r₃ 3 - r₂ 3 * r₃ 0) +
        r₁ 3 * (r₂ 0 * r₃ 1 - r₂ 1 * r₃ 0)) -
      r₀ 3 * (r₁ 0 * (r₂ 1 * r₃ 2 - r₂ 2 * r₃ 1) - r₁ 1 * (r₂ 0 * r₃ 2 - r₂ 2 * r₃ 0) +
        r₁ 2 * (r₂ 0 * r₃ 1 - r₂ 1 * r₃ 0)) := by
  change Matrix.det (Matrix.of ![r₀, r₁, r₂, r₃]) = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private def qBarCoeffHom : Double →+* ℝ where
  toFun := qBarCoeff
  map_one' := by simp [qBarCoeff_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp [qBarCoeff_def]
  map_add' x y := by simp [qBarCoeff_def]; ring
  map_mul' x y := by simp [qBarCoeff_def]; ring

private lemma qBarCoeffHom_apply (z : Double) : qBarCoeffHom z = qBarCoeff z := rfl

private def qCoeffHom : Double →+* ℝ where
  toFun := qCoeff
  map_one' := by simp [qCoeff_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp [qCoeff_def]
  map_add' x y := by simp [qCoeff_def]; ring
  map_mul' x y := by simp [qCoeff_def]; ring

private lemma qCoeffHom_apply (z : Double) : qCoeffHom z = qCoeff z := rfl

private lemma double_eq_algebraMap_iff (z : Double) (r : ℝ) :
    z = algebraMap ℝ Double r ↔ qBarCoeffHom z = r ∧ qCoeffHom z = r := by
  rw [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.ext_iff]
  simp only [qBarCoeffHom_apply, qCoeffHom_apply, qBarCoeff_def, qCoeff_def,
    QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, smul_eq_mul, mul_one, mul_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma det_nullVec_conj (a₁ a₂ b₁ b₂ : Fin 4 → ℝ) :
    Matrix.det ![nullVec a₁ a₂, conjDoubleVec (nullVec a₁ a₂),
        nullVec b₁ b₂, conjDoubleVec (nullVec b₁ b₂)] =
      algebraMap ℝ Double (Matrix.det ![a₁, a₂, b₁, b₂]) := by
  let M : Matrix (Fin 4) (Fin 4) Double :=
    Matrix.of ![nullVec a₁ a₂, conjDoubleVec (nullVec a₁ a₂),
      nullVec b₁ b₂, conjDoubleVec (nullVec b₁ b₂)]
  change M.det = algebraMap ℝ Double (Matrix.of ![a₁, a₂, b₁, b₂]).det
  rw [double_eq_algebraMap_iff]
  have h1 : M.map qBarCoeffHom = Matrix.of ![a₁, a₂, b₁, b₂] := by
    ext i j; fin_cases i <;>
      simp [M, qBarCoeffHom_apply, qBarCoeff_def, nullVec_def, conjDoubleVec_def,
        SplitComplex.re_ePlus, SplitComplex.im_ePlus,
        SplitComplex.re_eMinus, SplitComplex.im_eMinus, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star, invOf_eq_inv] <;> ring
  have h2 : M.map qCoeffHom = Matrix.of ![a₂, a₁, b₂, b₁] := by
    ext i j; fin_cases i <;>
      simp [M, qCoeffHom_apply, qCoeff_def, nullVec_def, conjDoubleVec_def,
        SplitComplex.re_ePlus, SplitComplex.im_ePlus,
        SplitComplex.re_eMinus, SplitComplex.im_eMinus, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star, invOf_eq_inv] <;> ring
  have hperm : (Matrix.of ![a₂, a₁, b₂, b₁]).det = (Matrix.of ![a₁, a₂, b₁, b₂]).det := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    have hsub : Matrix.of ![a₂, a₁, b₂, b₁] = (Matrix.of ![a₁, a₂, b₁, b₂]).submatrix σ id := by
      ext i j; fin_cases i <;> rfl
    have hsgn : σ.sign = 1 := by decide
    have hdet := Matrix.det_permute' σ (Matrix.of ![a₁, a₂, b₁, b₂])ᵀ
    rw [hsub, ← Matrix.det_transpose ((Matrix.of ![a₁, a₂, b₁, b₂]).submatrix σ id),
      Matrix.transpose_submatrix, hdet, Matrix.det_transpose, hsgn]
    simp
  have hm1 : (qBarCoeffHom.mapMatrix M).det = qBarCoeffHom M.det :=
    (RingHom.map_det qBarCoeffHom M).symm
  have hm2 : (qCoeffHom.mapMatrix M).det = qCoeffHom M.det :=
    (RingHom.map_det qCoeffHom M).symm
  exact ⟨by rw [← hm1]; change (M.map qBarCoeffHom).det = _; rw [h1],
    by rw [← hm2]; change (M.map qCoeffHom).det = _; rw [h2]; exact hperm⟩

private lemma det_jVec_conj (u v w z : Fin 4 → ℝ) :
    Matrix.det ![jVec u v, conjDoubleVec (jVec u v), jVec w z, conjDoubleVec (jVec w z)] =
      algebraMap ℝ Double (4 * Matrix.det ![u, v, w, z]) := by
  have hj : ∀ a b : Fin 4 → ℝ, jVec a b = nullVec (a + b) (a - b) := fun a b ↦ by
    funext i; ext <;> simp [jVec_def, nullVec_def, invOf_eq_inv] <;> ring
  rw [hj u v, hj w z, det_nullVec_conj]
  congr 1
  let C : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]
  have hmul : Matrix.of ![u + v, u - v, w + z, w - z] = C * Matrix.of ![u, v, w, z] := by
    ext i j; fin_cases i <;>
      simp [C, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hCdet : C.det = 4 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    norm_num [C, Matrix.det_fin_three, Fin.succAbove]
  change (Matrix.of ![u + v, u - v, w + z, w - z]).det = 4 * (Matrix.of ![u, v, w, z]).det
  rw [hmul, Matrix.det_mul, hCdet]

end BivectorPairings

/-! ### 2. Generalized Gauss Map Curvature Identities `(4.1)` -/

section GaussMapCurvature

private lemma normalProj_minimal_isothermal {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hmin : IsMinimalSurfaceOn x D) (hp : p ∈ D) :
    normalProj x p (partialVV x p) = normalProj x p (partialUU x p) := by
  have hharm := hmin.2 p hp
  rw [hypLaplacian_def, sub_eq_zero] at hharm
  rw [hharm]

private lemma normalProj_isothermal_decomp {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hiso : IsIsothermalAt x p) (w : Fin 4 → ℝ) :
    w = (r42Inner w (partialU x p) / coeffE x p) • partialU x p -
      (r42Inner w (partialV x p) / coeffE x p) • partialV x p + normalProj x p w := by
  rw [normalProj_def, tangentProj_eq_of_isIsothermalAt hiso w]; module

private lemma det4_tangent_cancel {x : ℝ × ℝ → Fin 4 → ℝ} {p : ℝ × ℝ}
    (hiso : IsIsothermalAt x p) (w₁ w₂ : Fin 4 → ℝ) :
    Matrix.det ![partialU x p, partialV x p, w₁, w₂] =
      Matrix.det ![partialU x p, partialV x p, normalProj x p w₁, normalProj x p w₂] := by
  conv_lhs => rw [normalProj_isothermal_decomp hiso w₁, normalProj_isothermal_decomp hiso w₂]
  simp only [det_fin_four_comm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma gaussCurvature_minimal_isothermal {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hmin : IsMinimalSurfaceOn x D)
    (hp : p ∈ D) :
    gaussCurvature x p =
      (r42Quad (normalProj x p (partialUV x p)) - r42Quad (normalProj x p (partialUU x p))) /
        coeffE x p ^ 2 := by
  have hiso := hmin.1.2.2 p hp
  have hlor := isLorentzianAt_of_isIsothermalAt hiso
  rw [gaussCurvature_eq_coord hD hx hp hlor, normalProj_minimal_isothermal hmin hp,
    ← r42Quad_def, show coeffG x p = -coeffE x p by linarith [hiso.1], hiso.2.1]
  have hE : coeffE x p ≠ 0 := hiso.2.2
  field_simp [hE]
  ring

private lemma normalCurvature_minimal_isothermal {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hmin : IsMinimalSurfaceOn x D)
    (hp : p ∈ D) :
    normalCurvature x p =
      -2 * Matrix.det ![partialU x p, partialV x p,
        normalProj x p (partialUU x p), normalProj x p (partialUV x p)] / coeffE x p ^ 3 := by
  have hiso := hmin.1.2.2 p hp
  have hlor := isLorentzianAt_of_isIsothermalAt hiso
  have hswap : Matrix.det ![partialU x p, partialV x p,
        normalProj x p (partialUV x p), normalProj x p (partialUU x p)] =
      -Matrix.det ![partialU x p, partialV x p,
        normalProj x p (partialUU x p), normalProj x p (partialUV x p)] := by
    simp only [det_fin_four_comm]; ring
  rw [normalCurvature_eq_coord hD hx hp hlor, normalProj_minimal_isothermal hmin hp, hswap,
    show coeffG x p = -coeffE x p by linarith [hiso.1], hiso.2.1]
  have hE : coeffE x p ≠ 0 := hiso.2.2
  field_simp [hE]
  ring

/-- Equation `(4.1)` for Gauss curvature:
`K = -4 ‖Φ ∧ Φ'‖² / ‖Φ‖⁶` for any `C³` minimal Lorentz surface in isothermal coordinates. -/
theorem gaussCurvature_eq_gaussPhi {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hmin : IsMinimalSurfaceOn x D) (hp : p ∈ D) :
    gaussCurvature x p =
      -4 * doubleWedgeHermitianNormSq (gaussPhi x p) (gaussPhiDeriv x p) /
        r42DoubleHermitianNorm (gaussPhi x p) ^ 3 := by
  have hiso := hmin.1.2.2 p hp
  have hE : coeffE x p ≠ 0 := hiso.2.2
  have hd := isIsothermalAt_derivs hD (hx.of_le (by norm_num)) (fun _ hq ↦ hmin.1.2.2 _ hq) hp
  have hdet := isLorentzianAt_det_ne_zero (isLorentzianAt_of_isIsothermalAt hiso)
  have huu_split : r42Quad (partialUU x p) =
      r42Quad (tangentProj x p (partialUU x p)) + r42Quad (normalProj x p (partialUU x p)) := by
    conv_lhs => rw [show partialUU x p =
      tangentProj x p (partialUU x p) + normalProj x p (partialUU x p) by
      rw [normalProj_def]; module]
    rw [r42Quad_add, r42Inner_tangentProj_normalProj hdet, mul_zero, add_zero]
  have huv_split : r42Quad (partialUV x p) =
      r42Quad (tangentProj x p (partialUV x p)) + r42Quad (normalProj x p (partialUV x p)) := by
    conv_lhs => rw [show partialUV x p =
      tangentProj x p (partialUV x p) + normalProj x p (partialUV x p) by
      rw [normalProj_def]; module]
    rw [r42Quad_add, r42Inner_tangentProj_normalProj hdet, mul_zero, add_zero]
  have htan_diff : r42Quad (tangentProj x p (partialUU x p)) -
      r42Quad (tangentProj x p (partialUV x p)) =
      2 * (r42Inner (partialUU x p) (partialU x p) ^ 2 -
        r42Inner (partialUU x p) (partialV x p) ^ 2) / coeffE x p := by
    rw [tangentProj_eq_of_isIsothermalAt hiso (partialUU x p),
      tangentProj_eq_of_isIsothermalAt hiso (partialUV x p),
      show r42Inner (partialUV x p) (partialU x p) = -r42Inner (partialUU x p) (partialV x p) by
        linarith [hd.2.1],
      show r42Inner (partialUV x p) (partialV x p) = -r42Inner (partialUU x p) (partialU x p) by
        linarith [hd.1]]
    simp only [r42Quad_def, r42Inner_sub_left, r42Inner_sub_right, r42Inner_smul_left,
      r42Inner_smul_right, r42Inner_comm (partialV x p) (partialU x p), ← coeffE_def, ← coeffF_def,
      ← coeffG_def, show coeffG x p = -coeffE x p by linarith [hiso.1], hiso.2.1]
    field_simp [hE]
    ring
  have hnum : doubleWedgeHermitianNormSq (gaussPhi x p) (gaussPhiDeriv x p) =
      2 * coeffE x p *
        (r42Quad (normalProj x p (partialUU x p)) - r42Quad (normalProj x p (partialUV x p))) := by
    rw [gaussPhi_def, gaussPhiDeriv_def, doubleWedgeHermitianNormSq_jVec,
      r42Quad_def (partialU x p), r42Quad_def (partialV x p), ← coeffE_def, ← coeffG_def,
      show coeffG x p = -coeffE x p by linarith [hiso.1], huu_split, huv_split,
      show r42Quad (tangentProj x p (partialUU x p)) + r42Quad (normalProj x p (partialUU x p)) -
          (r42Quad (tangentProj x p (partialUV x p)) + r42Quad (normalProj x p (partialUV x p))) =
        (r42Quad (tangentProj x p (partialUU x p)) - r42Quad (tangentProj x p (partialUV x p))) +
          (r42Quad (normalProj x p (partialUU x p)) -
            r42Quad (normalProj x p (partialUV x p))) by ring,
      htan_diff, r42Inner_comm (partialU x p) (partialUU x p),
      r42Inner_comm (partialV x p) (partialUV x p),
      r42Inner_comm (partialU x p) (partialUV x p),
      r42Inner_comm (partialV x p) (partialUU x p),
      show r42Inner (partialUV x p) (partialV x p) = -r42Inner (partialUU x p) (partialU x p) by
        linarith [hd.1],
      show r42Inner (partialUV x p) (partialU x p) = -r42Inner (partialUU x p) (partialV x p) by
        linarith [hd.2.1]]
    field_simp [hE]
    ring
  rw [gaussCurvature_minimal_isothermal hD hx hmin hp, hnum,
    r42DoubleHermitianNorm_gaussPhi_of_isIsothermalAt hiso]
  field_simp [hE]
  ring

/-- Equation `(4.1)` for normal curvature:
`κ = -4 Re(det(Φ, Φ̄, Φ', Φ̄')) / ‖Φ‖⁶` for any `C³` minimal Lorentz surface in isothermal
coordinates (and the determinant itself is real, equal to `4 det(x_u, x_v, x_{uu}, x_{uv})`). -/
theorem normalCurvature_eq_gaussPhi {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hmin : IsMinimalSurfaceOn x D) (hp : p ∈ D) :
    Matrix.det ![gaussPhi x p, conjDoubleVec (gaussPhi x p),
        gaussPhiDeriv x p, conjDoubleVec (gaussPhiDeriv x p)] =
      algebraMap ℝ Double (4 * Matrix.det ![partialU x p, partialV x p,
        partialUU x p, partialUV x p]) ∧
    normalCurvature x p =
      -4 * (Matrix.det ![gaussPhi x p, conjDoubleVec (gaussPhi x p),
          gaussPhiDeriv x p, conjDoubleVec (gaussPhiDeriv x p)]).re /
        r42DoubleHermitianNorm (gaussPhi x p) ^ 3 := by
  have hiso := hmin.1.2.2 p hp
  have hE : coeffE x p ≠ 0 := hiso.2.2
  have hdet_eq : Matrix.det ![gaussPhi x p, conjDoubleVec (gaussPhi x p),
        gaussPhiDeriv x p, conjDoubleVec (gaussPhiDeriv x p)] =
      algebraMap ℝ Double (4 * Matrix.det ![partialU x p, partialV x p,
        partialUU x p, partialUV x p]) := by
    rw [gaussPhi_def, gaussPhiDeriv_def, det_jVec_conj]
  refine ⟨hdet_eq, ?_⟩
  rw [hdet_eq, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
    smul_eq_mul, mul_one, det4_tangent_cancel hiso,
    r42DoubleHermitianNorm_gaussPhi_of_isIsothermalAt hiso,
    normalCurvature_minimal_isothermal hD hx hmin hp]
  field_simp [hE]
  ring

private lemma gram_det_r42_curv (u₁ u₂ u₃ u₄ : Fin 4 → ℝ) :
    Matrix.det ![u₁, u₂, u₃, u₄] ^ 2 =
      Matrix.det ![fun j ↦ r42Inner u₁ (![u₁, u₂, u₃, u₄] j),
        fun j ↦ r42Inner u₂ (![u₁, u₂, u₃, u₄] j),
        fun j ↦ r42Inner u₃ (![u₁, u₂, u₃, u₄] j),
        fun j ↦ r42Inner u₄ (![u₁, u₂, u₃, u₄] j)] := by
  let F : Matrix (Fin 4) (Fin 4) ℝ := ![u₁, u₂, u₃, u₄]
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal r42Sign
  let G : Matrix (Fin 4) (Fin 4) ℝ :=
    ![fun j ↦ r42Inner u₁ (![u₁, u₂, u₃, u₄] j),
      fun j ↦ r42Inner u₂ (![u₁, u₂, u₃, u₄] j),
      fun j ↦ r42Inner u₃ (![u₁, u₂, u₃, u₄] j),
      fun j ↦ r42Inner u₄ (![u₁, u₂, u₃, u₄] j)]
  have hFJ : F * J * Fᵀ = G := by
    ext i j
    have hi : F i = ![u₁, u₂, u₃, u₄] i := rfl
    have hG : G i j = r42Inner (F i) (F j) := by fin_cases i <;> rfl
    rw [hG]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.diagonal_apply,
      Fin.sum_univ_four, r42Inner_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      r42Sign_zero, r42Sign_one, r42Sign_two, r42Sign_three]
    ring
  have hdet := congrArg Matrix.det hFJ
  simp only [Matrix.det_mul, Matrix.det_transpose, J, Matrix.det_diagonal, Fin.prod_univ_four,
    r42Sign_zero, r42Sign_one, r42Sign_two, r42Sign_three] at hdet
  linarith [hdet]

/-- Equation `(4.1)` discriminant identity:
`|(Φ')²|² = E⁴ (K² - κ²)` for any `C³` minimal Lorentz surface in isothermal coordinates. -/
theorem doubleNormSq_gaussPhiDeriv_eq_curvatures {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hmin : IsMinimalSurfaceOn x D)
    (hp : p ∈ D) :
    doubleNormSq (r42DoubleQuad (gaussPhiDeriv x p)) =
      coeffE x p ^ 4 * (gaussCurvature x p ^ 2 - normalCurvature x p ^ 2) := by
  have hiso := hmin.1.2.2 p hp
  have hE : coeffE x p ≠ 0 := hiso.2.2
  have hdet := isLorentzianAt_det_ne_zero (isLorentzianAt_of_isIsothermalAt hiso)
  let A := normalProj x p (partialUU x p)
  let B := normalProj x p (partialUV x p)
  have hAu : r42Inner (partialU x p) A = 0 := r42Inner_partialU_normalProj hdet _
  have hAv : r42Inner (partialV x p) A = 0 := r42Inner_partialV_normalProj hdet _
  have hBu : r42Inner (partialU x p) B = 0 := r42Inner_partialU_normalProj hdet _
  have hBv : r42Inner (partialV x p) B = 0 := r42Inner_partialV_normalProj hdet _
  have hgram : Matrix.det ![partialU x p, partialV x p, A, B] ^ 2 =
      -coeffE x p ^ 2 * (r42Quad A * r42Quad B - r42Inner A B ^ 2) := by
    rw [gram_det_r42_curv, det_fin_four_comm]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      r42Inner_comm A (partialU x p), r42Inner_comm A (partialV x p),
      r42Inner_comm B (partialU x p), r42Inner_comm B (partialV x p),
      r42Inner_comm (partialV x p) (partialU x p), r42Inner_comm B A,
      hAu, hAv, hBu, hBv]
    rw [← coeffE_def, ← coeffF_def, ← coeffG_def,
      show coeffG x p = -coeffE x p by linarith [hiso.1], hiso.2.1,
      r42Quad_def A, r42Quad_def B]
    ring
  have hgpnd : gaussPhiNormalDeriv x p =
      jVec (secondFF x p (1, 0) (1, 0)) (secondFF x p (1, 0) (0, 1)) := rfl
  have hlhs : doubleNormSq (r42DoubleQuad (gaussPhiDeriv x p)) =
      (r42Quad A + r42Quad B) ^ 2 - 4 * r42Inner A B ^ 2 := by
    rw [r42DoubleQuad_gaussPhiDeriv_eq_normalProj hD (hx.of_le (by norm_num))
        (fun _ hq ↦ hmin.1.2.2 _ hq) hp,
      hgpnd, secondFF_uu, secondFF_uv, r42DoubleQuad_jVec, doubleNormSq_def]
    dsimp only [A, B]
    ring
  rw [hlhs, gaussCurvature_minimal_isothermal hD hx hmin hp,
    normalCurvature_minimal_isothermal hD hx hmin hp]
  change _ = coeffE x p ^ 4 * (((r42Quad B - r42Quad A) / coeffE x p ^ 2) ^ 2 -
    (-2 * Matrix.det ![partialU x p, partialV x p, A, B] / coeffE x p ^ 3) ^ 2)
  field_simp [hE]
  linear_combination 4 * hgram

end GaussMapCurvature

/-! ### 3. Null-Curve Curvature Formulas `(4.2)` and Proposition 4.1 -/

section NullCurveFormulas

private lemma isoSplitting_minimal_setup {α₁ α₂ : ℝ → Fin 4 → ℝ} {I₁ I₂ : Set ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hα₁ : ContDiffOn ℝ 3 α₁ I₁)
    (hα₂ : ContDiffOn ℝ 3 α₂ I₂) (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hnull₁ : ∀ t₁ ∈ I₁, r42Quad (deriv α₁ t₁) = 0)
    (hnull₂ : ∀ t₂ ∈ I₂, r42Quad (deriv α₂ t₂) = 0)
    (hinn : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0) :
    IsOpen (isotropDiamond I₁ I₂) ∧
      ContDiffOn ℝ 3 (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      ContDiffAt ℝ 2 α₁ (u + v) ∧ ContDiffAt ℝ 2 α₂ (u - v) ∧
      DifferentiableAt ℝ α₁ (u + v) ∧ DifferentiableAt ℝ α₂ (u - v) ∧
      (u, v) ∈ isotropDiamond I₁ I₂ := by
  have hn₁ : IsNullCurveOn α₁ I₁ := ⟨hI₁, hα₁.of_le (by norm_num), fun t₁ ht₁ ↦
    ⟨hnull₁ t₁ ht₁, fun h0 ↦ hinn t₁ ht₁ (u - v) hv (by rw [h0, r42Inner_zero_left])⟩⟩
  have hn₂ : IsNullCurveOn α₂ I₂ := ⟨hI₂, hα₂.of_le (by norm_num), fun t₂ ht₂ ↦
    ⟨hnull₂ t₂ ht₂, fun h0 ↦ hinn (u + v) hu t₂ ht₂ (by rw [h0, r42Inner_zero_right])⟩⟩
  have hc₁ : ContDiffAt ℝ 2 α₁ (u + v) := (hα₁.of_le (by norm_num)).contDiffAt (hI₁.mem_nhds hu)
  have hc₂ : ContDiffAt ℝ 2 α₂ (u - v) := (hα₂.of_le (by norm_num)).contDiffAt (hI₂.mem_nhds hv)
  exact ⟨isOpen_isotropDiamond hI₁ hI₂, contDiffOn_isoSplitting hα₁ hα₂,
    (isMinimalSurfaceOn_isoSplitting_iff hI₁ hI₂ ⟨u + v, hu⟩ ⟨u - v, hv⟩
      (hα₁.of_le (by norm_num)) (hα₂.of_le (by norm_num))).mpr ⟨hn₁, hn₂, hinn⟩,
    hc₁, hc₂, hc₁.differentiableAt two_ne_zero, hc₂.differentiableAt two_ne_zero,
    mem_isotropDiamond_iff.mpr ⟨hu, hv⟩⟩

/-- Formula `(4.2)` for Gauss curvature in terms of null curves `(α₁, α₂)` (exterior-power form):
`K = -4 ⟨α₁' ∧ α₁'', α₂' ∧ α₂''⟩ / ⟨α₁', α₂'⟩³`. -/
theorem gaussCurvature_isoSplitting {α₁ α₂ : ℝ → Fin 4 → ℝ} {I₁ I₂ : Set ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hα₁ : ContDiffOn ℝ 3 α₁ I₁)
    (hα₂ : ContDiffOn ℝ 3 α₂ I₂) (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hnull₁ : ∀ t₁ ∈ I₁, r42Quad (deriv α₁ t₁) = 0)
    (hnull₂ : ∀ t₂ ∈ I₂, r42Quad (deriv α₂ t₂) = 0)
    (hinn : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0) :
    gaussCurvature (isoSplitting α₁ α₂) (u, v) =
      -4 * (exteriorBilinForm (PseudoEuclidean.signedBilinForm r42Sign) 2
          (r42Wedge (deriv α₁ (u + v)) (deriv (deriv α₁) (u + v)))
          (r42Wedge (deriv α₂ (u - v)) (deriv (deriv α₂) (u - v)))) /
        r42Inner (deriv α₁ (u + v)) (deriv α₂ (u - v)) ^ 3 := by
  obtain ⟨hdiam_open, hx3, hmin, hc₁, hc₂, hd₁, hd₂, hp⟩ :=
    isoSplitting_minimal_setup hI₁ hI₂ hα₁ hα₂ hu hv hnull₁ hnull₂ hinn
  rw [gaussCurvature_eq_gaussPhi hdiam_open hx3 hmin hp,
    gaussPhi_isoSplitting hd₁ hd₂, gaussPhiDeriv_isoSplitting hc₁ hc₂,
    doubleWedgeHermitianNormSq_nullVec, ← gaussPhi_isoSplitting hd₁ hd₂,
    r42DoubleHermitianNorm_gaussPhi_isoSplitting hd₁ hd₂]

/-- Expanded inner-product form of `gaussCurvature_isoSplitting`:
`K = -4 (⟨α₁', α₂'⟩ ⟨α₁'', α₂''⟩ - ⟨α₁', α₂''⟩ ⟨α₁'', α₂'⟩) / ⟨α₁', α₂'⟩³`. -/
theorem gaussCurvature_isoSplitting_inner {α₁ α₂ : ℝ → Fin 4 → ℝ} {I₁ I₂ : Set ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hα₁ : ContDiffOn ℝ 3 α₁ I₁)
    (hα₂ : ContDiffOn ℝ 3 α₂ I₂) (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hnull₁ : ∀ t₁ ∈ I₁, r42Quad (deriv α₁ t₁) = 0)
    (hnull₂ : ∀ t₂ ∈ I₂, r42Quad (deriv α₂ t₂) = 0)
    (hinn : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0) :
    gaussCurvature (isoSplitting α₁ α₂) (u, v) =
      -4 * (r42Inner (deriv α₁ (u + v)) (deriv α₂ (u - v)) *
            r42Inner (deriv (deriv α₁) (u + v)) (deriv (deriv α₂) (u - v)) -
          r42Inner (deriv α₁ (u + v)) (deriv (deriv α₂) (u - v)) *
            r42Inner (deriv (deriv α₁) (u + v)) (deriv α₂ (u - v))) /
        r42Inner (deriv α₁ (u + v)) (deriv α₂ (u - v)) ^ 3 := by
  rw [gaussCurvature_isoSplitting hI₁ hI₂ hα₁ hα₂ hu hv hnull₁ hnull₂ hinn,
    r42Bilin_exteriorBilinForm_r42Wedge]

/-- Formula `(4.2)` for normal curvature in terms of null curves `(α₁, α₂)`:
`κ = -4 det(α₁', α₂', α₁'', α₂'') / ⟨α₁', α₂'⟩³`. -/
theorem normalCurvature_isoSplitting {α₁ α₂ : ℝ → Fin 4 → ℝ} {I₁ I₂ : Set ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hα₁ : ContDiffOn ℝ 3 α₁ I₁)
    (hα₂ : ContDiffOn ℝ 3 α₂ I₂) (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hnull₁ : ∀ t₁ ∈ I₁, r42Quad (deriv α₁ t₁) = 0)
    (hnull₂ : ∀ t₂ ∈ I₂, r42Quad (deriv α₂ t₂) = 0)
    (hinn : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0) :
    normalCurvature (isoSplitting α₁ α₂) (u, v) =
      -4 * Matrix.det ![deriv α₁ (u + v), deriv α₂ (u - v),
          deriv (deriv α₁) (u + v), deriv (deriv α₂) (u - v)] /
        r42Inner (deriv α₁ (u + v)) (deriv α₂ (u - v)) ^ 3 := by
  obtain ⟨hdiam_open, hx3, hmin, hc₁, hc₂, hd₁, hd₂, hp⟩ :=
    isoSplitting_minimal_setup hI₁ hI₂ hα₁ hα₂ hu hv hnull₁ hnull₂ hinn
  rw [(normalCurvature_eq_gaussPhi hdiam_open hx3 hmin hp).2,
    gaussPhi_isoSplitting hd₁ hd₂, gaussPhiDeriv_isoSplitting hc₁ hc₂, det_nullVec_conj,
    Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
    smul_eq_mul, mul_one, ← gaussPhi_isoSplitting hd₁ hd₂,
    r42DoubleHermitianNorm_gaussPhi_isoSplitting hd₁ hd₂]

/-- Null-curve formula for the discriminant `K² - κ²`:
`K² - κ² = 16 (α₁'')² (α₂'')² / ⟨α₁', α₂'⟩⁴`. -/
theorem curvatures_sq_sub_isoSplitting {α₁ α₂ : ℝ → Fin 4 → ℝ} {I₁ I₂ : Set ℝ} {u v : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hα₁ : ContDiffOn ℝ 3 α₁ I₁)
    (hα₂ : ContDiffOn ℝ 3 α₂ I₂) (hu : u + v ∈ I₁) (hv : u - v ∈ I₂)
    (hnull₁ : ∀ t₁ ∈ I₁, r42Quad (deriv α₁ t₁) = 0)
    (hnull₂ : ∀ t₂ ∈ I₂, r42Quad (deriv α₂ t₂) = 0)
    (hinn : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0) :
    gaussCurvature (isoSplitting α₁ α₂) (u, v) ^ 2 -
        normalCurvature (isoSplitting α₁ α₂) (u, v) ^ 2 =
      16 * r42Quad (deriv (deriv α₁) (u + v)) * r42Quad (deriv (deriv α₂) (u - v)) /
        r42Inner (deriv α₁ (u + v)) (deriv α₂ (u - v)) ^ 4 := by
  obtain ⟨hdiam_open, hx3, hmin, hc₁, hc₂, hd₁, hd₂, hp⟩ :=
    isoSplitting_minimal_setup hI₁ hI₂ hα₁ hα₂ hu hv hnull₁ hnull₂ hinn
  have hdisc := doubleNormSq_gaussPhiDeriv_eq_curvatures hdiam_open hx3 hmin hp
  rw [doubleNormSq_gaussPhiDeriv_isoSplitting hc₁ hc₂,
    coeffE_isoSplitting_of_null hd₁ hd₂ (hnull₁ _ hu) (hnull₂ _ hv)] at hdisc
  have hne := hinn _ hu _ hv
  rw [eq_div_iff (pow_ne_zero 4 hne)]
  linear_combination -16 * hdisc

/-- A `C³` minimal Lorentz surface in isothermal coordinates is of general type at `p` if and
only if `K(p)² - κ(p)² ≠ 0`. -/
theorem isGeneralTypeAt_iff_curvatures {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hmin : IsMinimalSurfaceOn x D) (hp : p ∈ D) :
    IsGeneralTypeAt x p ↔ gaussCurvature x p ^ 2 - normalCurvature x p ^ 2 ≠ 0 := by
  have hE : coeffE x p ≠ 0 := (hmin.1.2.2 p hp).2.2
  have hdisc := doubleNormSq_gaussPhiDeriv_eq_curvatures hD hx hmin hp
  have hmul : doubleNormSq (r42DoubleQuad (gaussPhiDeriv x p)) =
      qBarCoeff (r42DoubleQuad (gaussPhiDeriv x p)) *
        qCoeff (r42DoubleQuad (gaussPhiDeriv x p)) := by
    simp [doubleNormSq_def, qBarCoeff_def, qCoeff_def]; ring
  rw [isGeneralTypeAt_def, isUnit_double_iff, ← mul_ne_zero_iff, ← hmul, hdisc]
  exact mul_ne_zero_iff_left (pow_ne_zero 4 hE)

/-- A `C³` minimal Lorentz surface in isothermal coordinates is of first or second type at `p` if
and only if `0 < K(p)² - κ(p)²`. -/
theorem isFirstOrSecondTypeAt_iff_curvatures {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hmin : IsMinimalSurfaceOn x D)
    (hp : p ∈ D) :
    (IsFirstTypeAt x p ∨ IsSecondTypeAt x p) ↔
      0 < gaussCurvature x p ^ 2 - normalCurvature x p ^ 2 := by
  have hE4 : 0 < coeffE x p ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 (hmin.1.2.2 p hp).2.2)
  have hdisc := doubleNormSq_gaussPhiDeriv_eq_curvatures hD hx hmin hp
  have hmul : doubleNormSq (r42DoubleQuad (gaussPhiDeriv x p)) =
      qBarCoeff (r42DoubleQuad (gaussPhiDeriv x p)) *
        qCoeff (r42DoubleQuad (gaussPhiDeriv x p)) := by
    simp [doubleNormSq_def, qBarCoeff_def, qCoeff_def]; ring
  rw [isFirstTypeAt_def, isSecondTypeAt_def, ← mul_pos_iff, ← hmul, hdisc,
    mul_pos_iff_of_pos_left hE4]

/-- A `C³` minimal Lorentz surface in isothermal coordinates is of third type at `p` if and only if
`K(p)² - κ(p)² < 0`. -/
theorem isThirdTypeAt_iff_curvatures {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D) (hmin : IsMinimalSurfaceOn x D) (hp : p ∈ D) :
    IsThirdTypeAt x p ↔ gaussCurvature x p ^ 2 - normalCurvature x p ^ 2 < 0 := by
  have hE4 : 0 < coeffE x p ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 (hmin.1.2.2 p hp).2.2)
  have hdisc := doubleNormSq_gaussPhiDeriv_eq_curvatures hD hx hmin hp
  rw [isThirdTypeAt_def, hdisc, mul_neg_iff]
  exact ⟨fun h ↦ h.elim And.right (fun hc ↦ absurd hc.1 hE4.not_gt), fun h ↦ Or.inl ⟨hE4, h⟩⟩

end NullCurveFormulas

/-! ### 4. `O(2,2)` Affine Motion Invariance and Smoothness of `K` and `κ` -/

section InvarianceAndSmoothness

private lemma contDiffOn_r42Affine_local {A : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 4 → ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} {n : ℕ∞ω} (hx : ContDiffOn ℝ n x D) :
    ContDiffOn ℝ n (fun q ↦ r42Affine A b (x q)) D := by
  rw [contDiffOn_pi]; intro i
  simp only [r42Affine_def, Pi.add_apply, Matrix.mulVec, dotProduct]
  exact (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ((contDiffOn_pi.mp hx) j)).add
    contDiffOn_const

private lemma isLorentzianAt_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A)
    (b : Fin 4 → ℝ) {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hx : ContDiffOn ℝ 1 x D) {p : ℝ × ℝ} (hp : p ∈ D) :
    IsLorentzianAt (fun q ↦ r42Affine A b (x q)) p ↔ IsLorentzianAt x p := by
  have hd := (hx.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have du := partialU_r42Affine (A := A) (b := b)
    (hd.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))
  have dv := partialV_r42Affine (A := A) (b := b)
    (hd.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id))
  simp only [isLorentzianAt_def, coeffE_def, coeffF_def, coeffG_def, du, dv, hA _ _]

private lemma normalProj_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A)
    (b : Fin 4 → ℝ) {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hx : ContDiffOn ℝ 1 x D) {p : ℝ × ℝ} (hp : p ∈ D) (w : Fin 4 → ℝ) :
    normalProj (fun q ↦ r42Affine A b (x q)) p (A *ᵥ w) = A *ᵥ normalProj x p w := by
  have hd := (hx.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have du := partialU_r42Affine (A := A) (b := b)
    (hd.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))
  have dv := partialV_r42Affine (A := A) (b := b)
    (hd.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id))
  simp only [normalProj_def, tangentProj_def, coeffE_def, coeffF_def, coeffG_def, du, dv, hA _ _,
    Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]

private lemma det4_mulVec_rows (A : Matrix (Fin 4) (Fin 4) ℝ)
    (u₁ u₂ u₃ u₄ : Fin 4 → ℝ) :
    Matrix.det ![A *ᵥ u₁, A *ᵥ u₂, A *ᵥ u₃, A *ᵥ u₄] =
      A.det * Matrix.det ![u₁, u₂, u₃, u₄] := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![u₁, u₂, u₃, u₄]
  have hmul : Matrix.of ![A *ᵥ u₁, A *ᵥ u₂, A *ᵥ u₃, A *ᵥ u₄] = M * Aᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, mul_comm]
  change (Matrix.of ![A *ᵥ u₁, A *ᵥ u₂, A *ᵥ u₃, A *ᵥ u₄]).det = _
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  rfl

/-- `O(2,2,ℝ)` affine motion invariance of `gaussCurvature`. -/
theorem gaussCurvature_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) (b : Fin 4 → ℝ)
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hlor : IsLorentzianAt x p) :
    gaussCurvature (fun q ↦ r42Affine A b (x q)) p = gaussCurvature x p := by
  have hx1 : ContDiffOn ℝ 1 x D := hx.of_le (by norm_num)
  have hx2 : ContDiffOn ℝ 2 x D := hx.of_le (by norm_num)
  have hx3' : ContDiffOn ℝ 3 (fun q ↦ r42Affine A b (x q)) D := contDiffOn_r42Affine_local hx
  have hlor' := (isLorentzianAt_r42Affine hA b hD hx1 hp).mpr hlor
  rw [gaussCurvature_eq_coord hD hx3' hp hlor', gaussCurvature_eq_coord hD hx hp hlor]
  have hd := (hx.contDiffAt (hD.mem_nhds hp)).differentiableAt (by norm_num)
  have du := partialU_r42Affine (A := A) (b := b)
    (hd.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))
  have dv := partialV_r42Affine (A := A) (b := b)
    (hd.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id))
  rw [partialUU_r42Affine hD hx2 hp, partialUV_r42Affine hD hx2 hp,
    partialVV_r42Affine hD hx2 hp, normalProj_r42Affine hA b hD hx1 hp,
    normalProj_r42Affine hA b hD hx1 hp, normalProj_r42Affine hA b hD hx1 hp]
  simp only [coeffE_def, coeffF_def, coeffG_def, du, dv, r42Quad_def, hA _ _]

/-- `O(2,2,ℝ)` affine motion transformation law for `normalCurvature`:
`κ(A x + b) = (det A) * κ(x)` (in particular invariant under `SO(2,2,ℝ)`). -/
theorem normalCurvature_r42Affine {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) (b : Fin 4 → ℝ)
    {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : ContDiffOn ℝ 3 x D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hlor : IsLorentzianAt x p) :
    normalCurvature (fun q ↦ r42Affine A b (x q)) p = A.det * normalCurvature x p := by
  have hx1 : ContDiffOn ℝ 1 x D := hx.of_le (by norm_num)
  have hx2 : ContDiffOn ℝ 2 x D := hx.of_le (by norm_num)
  have hx3' : ContDiffOn ℝ 3 (fun q ↦ r42Affine A b (x q)) D := contDiffOn_r42Affine_local hx
  have hlor' := (isLorentzianAt_r42Affine hA b hD hx1 hp).mpr hlor
  rw [normalCurvature_eq_coord hD hx3' hp hlor', normalCurvature_eq_coord hD hx hp hlor]
  have hd := (hx.contDiffAt (hD.mem_nhds hp)).differentiableAt (by norm_num)
  have du := partialU_r42Affine (A := A) (b := b)
    (hd.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2)))
  have dv := partialV_r42Affine (A := A) (b := b)
    (hd.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id))
  rw [partialUU_r42Affine hD hx2 hp, partialUV_r42Affine hD hx2 hp,
    partialVV_r42Affine hD hx2 hp, normalProj_r42Affine hA b hD hx1 hp,
    normalProj_r42Affine hA b hD hx1 hp, normalProj_r42Affine hA b hD hx1 hp]
  simp only [coeffE_def, coeffF_def, coeffG_def, du, dv, hA _ _, det4_mulVec_rows]
  ring

private lemma contDiffOn_r42Inner_infty {f g : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun q ↦ r42Inner (f q) (g q)) D := by
  have hfi : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun q ↦ f q i) D := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i).contDiff.comp_contDiffOn hf
  have hgi : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun q ↦ g q i) D := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i).contDiff.comp_contDiffOn hg
  rw [show (fun q ↦ r42Inner (f q) (g q)) = fun q ↦
      -(f q 0 * g q 0) + f q 1 * g q 1 - f q 2 * g q 2 + f q 3 * g q 3 by
    ext q; simp [r42Inner_apply]]
  exact (((((hfi 0).mul (hgi 0)).neg.add ((hfi 1).mul (hgi 1))).sub
    ((hfi 2).mul (hgi 2))).add ((hfi 3).mul (hgi 3)))

private lemma contDiffOn_normalProj_infty {x F : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hx : ContDiffOn ℝ ∞ x D) (hlor : ∀ q ∈ D, IsLorentzianAt x q)
    (hF : ContDiffOn ℝ ∞ F D) : ContDiffOn ℝ ∞ (fun q ↦ normalProj x q (F q)) D := by
  have hxu : ContDiffOn ℝ ∞ (partialU x) D := contDiffOn_partialU hD hx le_rfl
  have hxv : ContDiffOn ℝ ∞ (partialV x) D := contDiffOn_partialV hD hx le_rfl
  have hE := contDiffOn_r42Inner_infty hxu hxu
  have hFv := contDiffOn_r42Inner_infty hxu hxv
  have hG := contDiffOn_r42Inner_infty hxv hxv
  have hdet := (hE.mul hG).sub (hFv.pow 2)
  have hne : ∀ q ∈ D, coeffE x q * coeffG x q - coeffF x q ^ 2 ≠ 0 :=
    fun q hq ↦ isLorentzianAt_det_ne_zero (hlor q hq)
  have hc1 := ((hG.mul (contDiffOn_r42Inner_infty hF hxu)).sub
    (hFv.mul (contDiffOn_r42Inner_infty hF hxv))).div hdet hne
  have hc2 := ((hE.mul (contDiffOn_r42Inner_infty hF hxv)).sub
    (hFv.mul (contDiffOn_r42Inner_infty hF hxu))).div hdet hne
  exact hF.sub ((hc1.smul hxu).add (hc2.smul hxv))

private lemma contDiffOn_det4_infty {u₁ u₂ u₃ u₄ : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (h₁ : ContDiffOn ℝ ∞ u₁ D) (h₂ : ContDiffOn ℝ ∞ u₂ D)
    (h₃ : ContDiffOn ℝ ∞ u₃ D) (h₄ : ContDiffOn ℝ ∞ u₄ D) :
    ContDiffOn ℝ ∞ (fun q ↦ Matrix.det ![u₁ q, u₂ q, u₃ q, u₄ q]) D := by
  have heq : (fun q ↦ Matrix.det ![u₁ q, u₂ q, u₃ q, u₄ q]) = fun q ↦
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ∏ c : Fin 4, ![u₁ q, u₂ q, u₃ q, u₄ q] (σ c) c := by
    ext q; change Matrix.det (Matrix.of ![u₁ q, u₂ q, u₃ q, u₄ q]) = _
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hrow : ∀ r c : Fin 4, ContDiffOn ℝ ∞ (fun q ↦ ![u₁ q, u₂ q, u₃ q, u₄ q] r c) D :=
    fun r c ↦ by fin_cases r <;>
      exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ)
        c).contDiff.comp_contDiffOn (by assumption)
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
  simp only [Fin.prod_univ_four]
  exact (((hrow (σ 0) 0).mul (hrow (σ 1) 1)).mul (hrow (σ 2) 2)).mul (hrow (σ 3) 3)

/-- Smoothness (`C^∞`) of `gaussCurvature` on an open Lorentzian `C^∞` surface domain. -/
theorem contDiffOn_gaussCurvature {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hx : ContDiffOn ℝ ∞ x D) (hlor : ∀ q ∈ D, IsLorentzianAt x q) :
    ContDiffOn ℝ ∞ (gaussCurvature x) D := by
  have hxu : ContDiffOn ℝ ∞ (partialU x) D := contDiffOn_partialU hD hx le_rfl
  have hxv : ContDiffOn ℝ ∞ (partialV x) D := contDiffOn_partialV hD hx le_rfl
  have hxuu : ContDiffOn ℝ ∞ (partialUU x) D := contDiffOn_partialU hD hxu le_rfl
  have hxuv : ContDiffOn ℝ ∞ (partialUV x) D := contDiffOn_partialU hD hxv le_rfl
  have hxvv : ContDiffOn ℝ ∞ (partialVV x) D := contDiffOn_partialV hD hxv le_rfl
  have hnuu := contDiffOn_normalProj_infty hD hx hlor hxuu
  have hnuv := contDiffOn_normalProj_infty hD hx hlor hxuv
  have hnvv := contDiffOn_normalProj_infty hD hx hlor hxvv
  have hE := contDiffOn_r42Inner_infty hxu hxu
  have hFv := contDiffOn_r42Inner_infty hxu hxv
  have hG := contDiffOn_r42Inner_infty hxv hxv
  have hdet := (hE.mul hG).sub (hFv.pow 2)
  have hne : ∀ q ∈ D, coeffE x q * coeffG x q - coeffF x q ^ 2 ≠ 0 :=
    fun q hq ↦ isLorentzianAt_det_ne_zero (hlor q hq)
  have hnum := (contDiffOn_r42Inner_infty hnuu hnvv).sub (contDiffOn_r42Inner_infty hnuv hnuv)
  exact (hnum.div hdet hne).congr fun q hq ↦ by
    rw [gaussCurvature_eq_coord hD (hx.of_le (by norm_num)) hq (hlor q hq), r42Quad_def]
    simp only [Pi.div_apply, coeffE_def, coeffF_def, coeffG_def]

/-- Smoothness (`C^∞`) of `normalCurvature` on an open Lorentzian `C^∞` surface domain. -/
theorem contDiffOn_normalCurvature {x : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hx : ContDiffOn ℝ ∞ x D) (hlor : ∀ q ∈ D, IsLorentzianAt x q) :
    ContDiffOn ℝ ∞ (normalCurvature x) D := by
  have hxu : ContDiffOn ℝ ∞ (partialU x) D := contDiffOn_partialU hD hx le_rfl
  have hxv : ContDiffOn ℝ ∞ (partialV x) D := contDiffOn_partialV hD hx le_rfl
  have hxuu : ContDiffOn ℝ ∞ (partialUU x) D := contDiffOn_partialU hD hxu le_rfl
  have hxuv : ContDiffOn ℝ ∞ (partialUV x) D := contDiffOn_partialU hD hxv le_rfl
  have hxvv : ContDiffOn ℝ ∞ (partialVV x) D := contDiffOn_partialV hD hxv le_rfl
  have hnuu := contDiffOn_normalProj_infty hD hx hlor hxuu
  have hnuv := contDiffOn_normalProj_infty hD hx hlor hxuv
  have hnvv := contDiffOn_normalProj_infty hD hx hlor hxvv
  have hE := contDiffOn_r42Inner_infty hxu hxu
  have hFv := contDiffOn_r42Inner_infty hxu hxv
  have hG := contDiffOn_r42Inner_infty hxv hxv
  have hdet2 := ((hE.mul hG).sub (hFv.pow 2)).pow 2
  have hne2 : ∀ q ∈ D, (coeffE x q * coeffG x q - coeffF x q ^ 2) ^ 2 ≠ 0 :=
    fun q hq ↦ pow_ne_zero 2 (isLorentzianAt_det_ne_zero (hlor q hq))
  have hD₁ := contDiffOn_det4_infty hxu hxv hnuu hnuv
  have hD₂ := contDiffOn_det4_infty hxu hxv hnuu hnvv
  have hD₃ := contDiffOn_det4_infty hxu hxv hnuv hnvv
  have hnum := ((hG.mul hD₁).sub (hFv.mul hD₂)).add (hE.mul hD₃)
  exact (hnum.div hdet2 hne2).congr fun q hq ↦ by
    rw [normalCurvature_eq_coord hD (hx.of_le (by norm_num)) hq (hlor q hq)]
    simp only [Pi.div_apply, coeffE_def, coeffF_def, coeffG_def]

end InvarianceAndSmoothness

end Papers.arxiv_2108_00585
