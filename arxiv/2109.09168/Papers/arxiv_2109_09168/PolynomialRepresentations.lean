/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalization Contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "Inner functions of matrix
   argument and conjugacy classes in unitary groups", arXiv:2109.09168,
   https://arxiv.org/abs/2109.09168, DOI: https://doi.org/10.4213/sm9673. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight

/-!
# Polynomial Unitary Representations and Semigroup Continuation

For a finite-dimensional polynomial representation `ρ` of `GL(α, ℂ)` whose restriction to `U(α)`
preserves a complex inner product, the matrix entries of `ρ` in any basis are uniquely determined
multivariate polynomials in the `α × α` matrix coordinates. Evaluating these entry polynomials on
arbitrary complex `α × α` matrices extends `ρ` uniquely to a continuous monoid homomorphism on
`Matrix (Fin α) (Fin α) ℂ` that commutes with `conjTranspose`, preserves `U(α)`, and maps
Euclidean operator-norm contractions to contractions in any orthonormal basis.

For `GL(n, ℂ)`, we construct the standard highest-weight vectors of `⋀^k ℂ^n`, compute their
matrix coefficients as leading principal minors `Δ_k(g)`, prove the exterior tensor-product
highest-weight matrix-element formula, and characterize polynomiality of `rationalWeylRep ℂ n l`
by `0 ≤ l.detShift` (equivalently `l.IsPolynomial`).

## Main declarations

* `IsUnitaryOnUnitaryGroup`, `eq_of_isPolynomialRep_of_eq_on_unitaryGroup`
* `dense_setOf_isUnit_det`, `denseRange_coe_gl`
* `polyRepEntryPoly`, `polyMatrixRepExt`, `polyMatrixRepExt_coe_gl`,
  `continuous_polyMatrixRepExt`, `eq_polyMatrixRepExt_of_continuous`,
  `polyMatrixRepExt_conjTranspose`, `polyMatrixRepExt_mem_unitaryGroup`,
  `l2_opNorm_polyMatrixRepExt_le_one`
* `stdExtHighestVec`, `extPowerForm`, `extTensorRep`, `extTensorHighestVec`, `extTensorForm`
* `isPolynomialRep_rationalWeylRep_iff`, `isPolynomialRep_rationalWeylRep_iff_isPolynomial`

## Source correspondence

* `arXiv:2109.09168v1`, Subsect. 1.5 (`main.tex`, lines 632–638): continuation from `U(n)` to
  `GL(n, ℂ)`, density of `GL(n, ℂ)` in `Mat^×(n)`, and continuous polynomial extension
  (`IsUnitaryOnUnitaryGroup`, `eq_of_isPolynomialRep_of_eq_on_unitaryGroup`,
  `dense_setOf_isUnit_det`, `polyMatrixRepExt`).
* `arXiv:2109.09168v1`, Subsect. 2.8 (`\label{ss:representation}`, `main.tex`, lines 1172–1208):
  fundamental exterior highest-weight vectors, principal minors, exterior tensor-product matrix
  elements, and the `0 ≤ mₙ` polynomiality criterion (`stdExtHighestVec`,
  `extPowerForm_stdExtHighestVec_apply`, `extTensorForm_extTensorHighestVec_apply`,
  `isPolynomialRep_rationalWeylRep_iff`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09168

open Matrix MvPolynomial TauCeti TauCeti.Matrix.GeneralLinearGroup
open scoped InnerProductSpace TensorProduct

/-! ### Part 1: Polynomial unitary representations and semigroup continuation -/

section UnitaryAndDensity

/-- A representation `ρ` of `GL (Fin α) ℂ` on a complex inner product space `W` is unitary on
`U(α)` if every unitary matrix acts by an inner-product-preserving operator. -/
def IsUnitaryOnUnitaryGroup {α : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (ρ : Representation ℂ (GL (Fin α) ℂ) W) : Prop :=
  ∀ (u : Matrix.unitaryGroup (Fin α) ℂ) (v w : W),
    ⟪ρ (Unitary.toUnits u) v, ρ (Unitary.toUnits u) w⟫_ℂ = ⟪v, w⟫_ℂ

/-- Explicit unfolding of `IsUnitaryOnUnitaryGroup`. -/
theorem isUnitaryOnUnitaryGroup_def {α : ℕ} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (ρ : Representation ℂ (GL (Fin α) ℂ) W) :
    IsUnitaryOnUnitaryGroup ρ = ∀ (u : Matrix.unitaryGroup (Fin α) ℂ) (v w : W),
      ⟪ρ (Unitary.toUnits u) v, ρ (Unitary.toUnits u) w⟫_ℂ = ⟪v, w⟫_ℂ := by rfl

@[simp, grind =]
theorem isUnitaryOnUnitaryGroup_iff {α : ℕ} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (ρ : Representation ℂ (GL (Fin α) ℂ) W) :
    IsUnitaryOnUnitaryGroup ρ ↔ ∀ (u : Matrix.unitaryGroup (Fin α) ℂ) (v w : W),
      ⟪ρ (Unitary.toUnits u) v, ρ (Unitary.toUnits u) w⟫_ℂ = ⟪v, w⟫_ℂ := Iff.rfl

/-- Two polynomial representations of `GL (Fin α) ℂ` whose restrictions to `U(α)` agree are equal
on all of `GL (Fin α) ℂ`. -/
theorem eq_of_isPolynomialRep_of_eq_on_unitaryGroup {α : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] {ρ₁ ρ₂ : Representation ℂ (GL (Fin α) ℂ) W}
    (hρ₁ : IsPolynomialRep ρ₁) (hρ₂ : IsPolynomialRep ρ₂)
    (h : ∀ u : Matrix.unitaryGroup (Fin α) ℂ,
      ρ₁ (Unitary.toUnits u) = ρ₂ (Unitary.toUnits u)) : ρ₁ = ρ₂ := by
  obtain ⟨b, P₁, hP₁⟩ := (isPolynomialRep_iff ρ₁).mp hρ₁
  have hb₂ := (isPolynomialRep_iff_forall_mem_polynomialFunctions b).mp hρ₂
  ext g : 1
  apply (LinearMap.toMatrix b b).injective
  ext i j
  obtain ⟨P₂, hP₂⟩ := mem_polynomialFunctions.mp (hb₂ i j)
  have hPeq : P₁ i j = P₂ := MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ by
    let u : Matrix.unitaryGroup (Fin α) ℂ := ⟨U, hU⟩
    rw [show U = (Unitary.toUnits u : Matrix (Fin α) (Fin α) ℂ) from rfl,
      ← hP₁ (Unitary.toUnits u) i j, ← hP₂ (Unitary.toUnits u), h u]
  rw [hP₁ g i j, hP₂ g, hPeq]

/-- The set of complex `α × α` matrices with invertible determinant is topologically dense in
`Matrix (Fin α) (Fin α) ℂ`. -/
theorem dense_setOf_isUnit_det (α : ℕ) :
    Dense {M : Matrix (Fin α) (Fin α) ℂ | IsUnit M.det} := by
  intro M
  let z : ℕ → ℂ := fun k ↦ Complex.ofReal (((k + 1 : ℕ) : ℝ)⁻¹)
  let seq : ℕ → Matrix (Fin α) (Fin α) ℂ := fun k ↦ M + z k • 1
  have htend : Filter.Tendsto seq Filter.atTop (nhds M) := by
    have hreal : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have hz : Filter.Tendsto z Filter.atTop (nhds 0) :=
      Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hlim := (tendsto_const_nhds (x := M)).add
      (hz.smul (tendsto_const_nhds (x := (1 : Matrix (Fin α) (Fin α) ℂ))))
    simpa [seq] using hlim
  have hne : (-M).charpoly ≠ 0 := (-M).charpoly_monic.ne_zero
  have hinj : Function.Injective z := fun a b hab ↦
    Nat.succ.inj (Nat.cast_injective (inv_injective (Complex.ofReal_injective hab)))
  have hcofin : (z ⁻¹' ((-M).charpoly.roots.toFinset : Set ℂ))ᶜ ∈ Filter.atTop :=
    Nat.cofinite_eq_atTop ▸
      ((-M).charpoly.roots.toFinset.finite_toSet.preimage hinj.injOn).compl_mem_cofinite
  refine mem_closure_of_tendsto htend (Filter.Eventually.mono hcofin fun k hk ↦ ?_)
  have hk' : (-M).charpoly.eval (z k) ≠ 0 := fun hroot ↦ hk <| by
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hroot
  rw [Matrix.eval_charpoly] at hk'
  have hdet : (seq k).det = (Matrix.scalar (Fin α) (z k) - -M).det := by
    congr 1; ext i j
    by_cases hij : i = j <;> simp [seq, Matrix.scalar_apply, hij, add_comm]
  exact isUnit_iff_ne_zero.mpr (hdet ▸ hk')

/-- The coercion from `GL (Fin α) ℂ` to `Matrix (Fin α) (Fin α) ℂ` has dense range. -/
theorem denseRange_coe_gl (α : ℕ) :
    DenseRange ((↑) : GL (Fin α) ℂ → Matrix (Fin α) (Fin α) ℂ) := by
  have hrange : Set.range ((↑) : GL (Fin α) ℂ → Matrix (Fin α) (Fin α) ℂ) =
      {M : Matrix (Fin α) (Fin α) ℂ | IsUnit M.det} :=
    Set.ext fun M ↦ ⟨fun ⟨g, hg⟩ ↦ hg ▸ Matrix.isUnits_det_units g,
      fun hM ↦ ⟨Matrix.GeneralLinearGroup.mk'' M hM, rfl⟩⟩
  rw [DenseRange, hrange]
  exact dense_setOf_isUnit_det α

end UnitaryAndDensity

section SemigroupExtension

variable {α : ℕ} {W : Type*} [AddCommMonoid W] [Module ℂ W]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Representation ℂ (GL (Fin α) ℂ) W}

/-- The unique multivariate polynomial in the `α × α` matrix entries giving the `(i, j)` matrix
entry of a polynomial representation `ρ` in the basis `b`. -/
noncomputable def polyRepEntryPoly (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ) (i j : ι) :
    MvPolynomial (Fin α × Fin α) ℂ :=
  (mem_polynomialFunctions.mp
    ((isPolynomialRep_iff_forall_mem_polynomialFunctions b).mp hρ i j)).choose

@[simp]
theorem eval_polyRepEntryPoly_gl (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ)
    (g : GL (Fin α) ℂ) (i j : ι) :
    MvPolynomial.eval (fun p ↦ (g : Matrix (Fin α) (Fin α) ℂ) p.1 p.2)
        (polyRepEntryPoly b hρ i j) = LinearMap.toMatrix b b (ρ g) i j :=
  ((mem_polynomialFunctions.mp
    ((isPolynomialRep_iff_forall_mem_polynomialFunctions b).mp hρ i j)).choose_spec g).symm

/-- Uniqueness of `polyRepEntryPoly` on `GL (Fin α) ℂ`. -/
theorem polyRepEntryPoly_unique (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ) (i j : ι)
    {Q : MvPolynomial (Fin α × Fin α) ℂ}
    (hQ : ∀ g : GL (Fin α) ℂ,
      MvPolynomial.eval (fun p ↦ (g : Matrix (Fin α) (Fin α) ℂ) p.1 p.2) Q =
        LinearMap.toMatrix b b (ρ g) i j) : Q = polyRepEntryPoly b hρ i j :=
  MvPolynomial.eq_of_eval_eq_on_gl fun g ↦ (hQ g).trans (eval_polyRepEntryPoly_gl b hρ g i j).symm

private theorem continuous_eval_matrix_poly (P : MvPolynomial (Fin α × Fin α) ℂ) :
    Continuous (fun Z : Matrix (Fin α) (Fin α) ℂ ↦ MvPolynomial.eval (fun p ↦ Z p.1 p.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p idx hp =>
    simp only [map_mul, eval_X]
    exact hp.mul ((continuous_apply idx.2).comp (continuous_apply idx.1))

/-- The multiplicative semigroup extension of a polynomial representation `ρ` of `GL (Fin α) ℂ`
to `Matrix (Fin α) (Fin α) ℂ` in a basis `b`, defined by evaluating `polyRepEntryPoly b hρ`. -/
noncomputable def polyMatrixRepExt (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ) :
    Matrix (Fin α) (Fin α) ℂ →* Matrix ι ι ℂ where
  toFun Z := Matrix.of fun i j ↦
    MvPolynomial.eval (fun p ↦ Z p.1 p.2) (polyRepEntryPoly b hρ i j)
  map_one' := Matrix.ext fun i j ↦ by
    simpa only [Matrix.of_apply, Units.val_one] using
      (eval_polyRepEntryPoly_gl b hρ 1 i j).trans (by simp [map_one, LinearMap.toMatrix_one])
  map_mul' X Y := by
    let raw : Matrix (Fin α) (Fin α) ℂ → Matrix ι ι ℂ := fun Z ↦
      Matrix.of fun i j ↦ MvPolynomial.eval (fun p ↦ Z p.1 p.2) (polyRepEntryPoly b hρ i j)
    have hcont : Continuous raw :=
      continuous_matrix fun i j ↦ continuous_eval_matrix_poly (polyRepEntryPoly b hρ i j)
    have hraw : ∀ g : GL (Fin α) ℂ, raw g = LinearMap.toMatrix b b (ρ g) := fun g ↦
      Matrix.ext fun i j ↦ eval_polyRepEntryPoly_gl b hρ g i j
    let coeGL : GL (Fin α) ℂ → Matrix (Fin α) (Fin α) ℂ := (↑)
    have heq := ((denseRange_coe_gl α).prodMap (denseRange_coe_gl α) :
        DenseRange (Prod.map coeGL coeGL)).equalizer
      (hcont.comp (continuous_fst.mul continuous_snd))
      ((hcont.comp continuous_fst).mul (hcont.comp continuous_snd))
      (funext fun ⟨g₁, g₂⟩ ↦ by
        change raw ↑(g₁ * g₂) = raw g₁ * raw g₂
        rw [hraw (g₁ * g₂), hraw g₁, hraw g₂, map_mul, LinearMap.toMatrix_mul])
    exact congrFun heq (X, Y)

/-- Explicit formula for `polyMatrixRepExt` as a matrix of polynomial evaluations. -/
theorem polyMatrixRepExt_def (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ)
    (Z : Matrix (Fin α) (Fin α) ℂ) :
    polyMatrixRepExt b hρ Z = Matrix.of fun i j ↦
      MvPolynomial.eval (fun p ↦ Z p.1 p.2) (polyRepEntryPoly b hρ i j) := by rfl

@[simp, grind =]
theorem polyMatrixRepExt_apply_apply (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ)
    (Z : Matrix (Fin α) (Fin α) ℂ) (i j : ι) :
    polyMatrixRepExt b hρ Z i j =
      MvPolynomial.eval (fun p ↦ Z p.1 p.2) (polyRepEntryPoly b hρ i j) := by rfl

/-- On invertible matrices `g : GL (Fin α) ℂ`, `polyMatrixRepExt` agrees with the matrix of `ρ g`
in the basis `b`. -/
@[simp]
theorem polyMatrixRepExt_coe_gl (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ)
    (g : GL (Fin α) ℂ) :
    polyMatrixRepExt b hρ (g : Matrix (Fin α) (Fin α) ℂ) = LinearMap.toMatrix b b (ρ g) :=
  Matrix.ext fun i j ↦ eval_polyRepEntryPoly_gl b hρ g i j

/-- The semigroup extension `polyMatrixRepExt b hρ` is continuous on `Matrix (Fin α) (Fin α) ℂ`. -/
theorem continuous_polyMatrixRepExt (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ) :
    Continuous (polyMatrixRepExt b hρ) :=
  continuous_matrix fun i j ↦ continuous_eval_matrix_poly (polyRepEntryPoly b hρ i j)

/-- Uniqueness of the continuous extension from `GL (Fin α) ℂ` to `Matrix (Fin α) (Fin α) ℂ`. -/
theorem eq_polyMatrixRepExt_of_continuous (b : Module.Basis ι ℂ W) (hρ : IsPolynomialRep ρ)
    {f : Matrix (Fin α) (Fin α) ℂ → Matrix ι ι ℂ} (hf : Continuous f)
    (hgl : ∀ g : GL (Fin α) ℂ,
      f (g : Matrix (Fin α) (Fin α) ℂ) = LinearMap.toMatrix b b (ρ g)) :
    f = polyMatrixRepExt b hρ :=
  (denseRange_coe_gl α).equalizer hf (continuous_polyMatrixRepExt b hρ)
    (funext fun g ↦ (hgl g).trans (polyMatrixRepExt_coe_gl b hρ g).symm)

end SemigroupExtension

section UnitaryExtension

variable {α : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Representation ℂ (GL (Fin α) ℂ) W}

/-- In an orthonormal basis, `polyMatrixRepExt` of a polynomial representation that is unitary on
`U(α)` maps every unitary `α × α` matrix to a unitary `ι × ι` matrix. -/
theorem polyMatrixRepExt_mem_unitaryGroup (b : OrthonormalBasis ι ℂ W) (hρ : IsPolynomialRep ρ)
    (hu : IsUnitaryOnUnitaryGroup ρ) {Z : Matrix (Fin α) (Fin α) ℂ}
    (hZ : Z ∈ Matrix.unitaryGroup (Fin α) ℂ) :
    polyMatrixRepExt b.toBasis hρ Z ∈ Matrix.unitaryGroup ι ℂ := by
  let u : Matrix.unitaryGroup (Fin α) ℂ := ⟨Z, hZ⟩
  rw [show Z = (Unitary.toUnits u : Matrix (Fin α) (Fin α) ℂ) from rfl, polyMatrixRepExt_coe_gl]
  let f : W ≃ₗᵢ[ℂ] W :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (ρ (Unitary.toUnits u)) (ρ (Unitary.toUnits u)⁻¹)
        (LinearMap.ext fun x ↦ Representation.self_inv_apply ρ (Unitary.toUnits u) x)
        (LinearMap.ext fun x ↦ Representation.inv_self_apply ρ (Unitary.toUnits u) x)
      norm_map' v := by
        have hinner := hu u v v
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hinner) }
  exact f.toMatrix_mem_unitaryGroup b b

private theorem star_eval_conjTranspose (P : MvPolynomial (Fin α × Fin α) ℂ)
    (A : Matrix (Fin α) (Fin α) ℂ) :
    star (MvPolynomial.eval (fun p ↦ Aᴴ p.1 p.2) P) =
      MvPolynomial.eval (fun p ↦ A p.1 p.2)
        (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) P)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, star_add, hp, hq, map_add, map_add, map_add]
  | mul_X p idx hp =>
    rw [map_mul, eval_X, star_mul', hp, Matrix.conjTranspose_apply, star_star]
    simp [mul_comm]

/-- In an orthonormal basis, `polyMatrixRepExt` of a polynomial representation that is unitary on
`U(α)` commutes with the conjugate transpose on all matrices `Z : Matrix (Fin α) (Fin α) ℂ`. -/
theorem polyMatrixRepExt_conjTranspose (b : OrthonormalBasis ι ℂ W) (hρ : IsPolynomialRep ρ)
    (hu : IsUnitaryOnUnitaryGroup ρ) (Z : Matrix (Fin α) (Fin α) ℂ) :
    polyMatrixRepExt b.toBasis hρ Zᴴ = (polyMatrixRepExt b.toBasis hρ Z)ᴴ := by
  have honU : ∀ U ∈ Matrix.unitaryGroup (Fin α) ℂ,
      polyMatrixRepExt b.toBasis hρ Uᴴ = (polyMatrixRepExt b.toBasis hρ U)ᴴ := fun U hU ↦ by
    have hM := polyMatrixRepExt_mem_unitaryGroup b hρ hu hU
    have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    have hMM : polyMatrixRepExt b.toBasis hρ U * (polyMatrixRepExt b.toBasis hρ U)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem hM
    have hmul : polyMatrixRepExt b.toBasis hρ Uᴴ * polyMatrixRepExt b.toBasis hρ U = 1 := by
      rw [← map_mul, hUU, map_one]
    calc polyMatrixRepExt b.toBasis hρ Uᴴ
        = polyMatrixRepExt b.toBasis hρ Uᴴ *
            (polyMatrixRepExt b.toBasis hρ U * (polyMatrixRepExt b.toBasis hρ U)ᴴ) := by
          rw [hMM, Matrix.mul_one]
      _ = (polyMatrixRepExt b.toBasis hρ Uᴴ * polyMatrixRepExt b.toBasis hρ U) *
            (polyMatrixRepExt b.toBasis hρ U)ᴴ := by rw [Matrix.mul_assoc]
      _ = (polyMatrixRepExt b.toBasis hρ U)ᴴ := by rw [hmul, Matrix.one_mul]
  ext i j
  apply star_injective
  rw [Matrix.conjTranspose_apply, star_star, polyMatrixRepExt_apply_apply,
    polyMatrixRepExt_apply_apply, star_eval_conjTranspose]
  have hpoly_eq : MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ)
      (polyRepEntryPoly b.toBasis hρ i j)) = polyRepEntryPoly b.toBasis hρ j i :=
    MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ by
      rw [← star_eval_conjTranspose, ← polyMatrixRepExt_apply_apply, honU U hU,
        Matrix.conjTranspose_apply, star_star, polyMatrixRepExt_apply_apply]
  rw [hpoly_eq]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_one_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have hmul : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_mul_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (Matrix.l2_opNorm_mul A B).trans ((mul_le_of_le_one_right (norm_nonneg A) hB).trans hA)

open scoped Matrix.Norms.L2Operator in
/-- In an orthonormal basis, `polyMatrixRepExt` of a polynomial representation that is unitary on
`U(α)` maps Euclidean operator-norm contractions (`‖Z‖ ≤ 1`) to contractions (`‖Φ(Z)‖ ≤ 1`). -/
theorem l2_opNorm_polyMatrixRepExt_le_one (b : OrthonormalBasis ι ℂ W) (hρ : IsPolynomialRep ρ)
    (hu : IsUnitaryOnUnitaryGroup ρ) {Z : Matrix (Fin α) (Fin α) ℂ} (hZ : ‖Z‖ ≤ 1) :
    ‖polyMatrixRepExt b.toBasis hρ Z‖ ≤ 1 := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Z
  let s : Fin α → ℝ := fun k ↦ (Matrix.toEuclideanLin Z).singularValues k
  let D : Matrix (Fin α) (Fin α) ℂ := Matrix.diagonal fun k ↦ (s k : ℂ)
  have hSVD' : Z = (U : Matrix (Fin α) (Fin α) ℂ) * D * V := hSVD
  have hD_eq : D = (U : Matrix (Fin α) (Fin α) ℂ)ᴴ * Z * (V : Matrix (Fin α) (Fin α) ℂ)ᴴ := by
    have hU' : (U : Matrix (Fin α) (Fin α) ℂ)ᴴ * U = 1 := Unitary.star_mul_self_of_mem U.2
    have hV' : (V : Matrix (Fin α) (Fin α) ℂ) * (V : Matrix (Fin α) (Fin α) ℂ)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem V.2
    rw [hSVD']
    calc D = 1 * D * 1 := by simp
      _ = ((U : Matrix (Fin α) (Fin α) ℂ)ᴴ * U) * D *
            ((V : Matrix (Fin α) (Fin α) ℂ) * (V : Matrix (Fin α) (Fin α) ℂ)ᴴ) := by
          rw [hU', hV']
      _ = _ := by simp only [Matrix.mul_assoc]
  have hD_norm : ‖D‖ ≤ 1 := by
    rw [hD_eq]
    have hUn : ‖(U : Matrix (Fin α) (Fin α) ℂ)ᴴ‖ ≤ 1 :=
      (Matrix.l2_opNorm_conjTranspose _).trans_le (l2_opNorm_le_one_of_mem_unitaryGroup U.2)
    have hVn : ‖(V : Matrix (Fin α) (Fin α) ℂ)ᴴ‖ ≤ 1 :=
      (Matrix.l2_opNorm_conjTranspose _).trans_le (l2_opNorm_le_one_of_mem_unitaryGroup V.2)
    exact l2_opNorm_mul_le_one (l2_opNorm_mul_le_one hUn hZ) hVn
  have hs_mem : ∀ k : Fin α, s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hnonneg : 0 ≤ s k := LinearMap.singularValues_nonneg _ k
    have hle : ‖(s k : ℂ)‖ ≤ ‖fun j : Fin α ↦ (s j : ℂ)‖ :=
      norm_le_pi_norm (fun j : Fin α ↦ (s j : ℂ)) k
    rw [← Matrix.l2_opNorm_diagonal, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hle
    exact ⟨hnonneg, hle.trans hD_norm⟩
  let Φ := polyMatrixRepExt b.toBasis hρ
  let H : Matrix ι ι ℂ := Φ D
  have hD_herm : Dᴴ = D := Matrix.ext fun p q ↦ by
    by_cases hpq : p = q <;> simp [D, hpq, eq_comm]
  have hH_herm : Hᴴ = H :=
    (polyMatrixRepExt_conjTranspose b hρ hu D).symm.trans (congrArg Φ hD_herm)
  have hpow_herm : ∀ m : ℕ, (H ^ m)ᴴ = H ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      nth_rw 1 [pow_succ]
      rw [Matrix.conjTranspose_mul, hH_herm, ih, ← pow_succ']
  have hH_pow_norm : ∀ r : ℕ, ‖H ^ (2 ^ r)‖ = ‖H‖ ^ (2 ^ r) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hsq : H ^ (2 ^ (r + 1)) = (H ^ (2 ^ r))ᴴ * (H ^ (2 ^ r)) := by
        rw [hpow_herm, pow_succ, mul_two, pow_add]
      rw [hsq, Matrix.l2_opNorm_conjTranspose_mul_self, ih, pow_succ, mul_two, pow_add]
  have hH_le_one : ‖H‖ ≤ 1 := by
    let g : (Fin α → ℝ) → ℝ := fun x ↦ ‖Φ (Matrix.diagonal fun k ↦ (x k : ℂ))‖
    have hg_cont : Continuous g := by
      refine continuous_norm.comp ((continuous_polyMatrixRepExt b.toBasis hρ).comp ?_)
      refine continuous_matrix fun p q ↦ ?_
      by_cases hpq : p = q
      · subst hpq
        simp only [Matrix.diagonal_apply, ↓reduceIte]
        exact Complex.continuous_ofReal.comp (continuous_apply p)
      · simp only [Matrix.diagonal_apply, hpq, ↓reduceIte]
        exact continuous_const
    obtain ⟨C, hC⟩ :=
      ((isCompact_univ_pi fun _ : Fin α ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
        hg_cont).bddAbove
    have hbound : ∀ r : ℕ, ‖H‖ ^ (2 ^ r) ≤ C := fun r ↦ by
      rw [← hH_pow_norm r, show H ^ (2 ^ r) = Φ (D ^ (2 ^ r)) from (map_pow Φ D _).symm,
        show D ^ (2 ^ r) = Matrix.diagonal (fun k ↦ ((s k ^ (2 ^ r) : ℝ) : ℂ)) by
          simp [D, Matrix.diagonal_pow]]
      exact hC ⟨fun k ↦ s k ^ (2 ^ r),
        fun k _ ↦ ⟨pow_nonneg (hs_mem k).1 _, pow_le_one₀ (hs_mem k).1 (hs_mem k).2⟩, rfl⟩
    by_contra! hgt
    obtain ⟨r, hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop C).exists
    exact not_le_of_gt hr ((pow_le_pow_right₀ hgt.le r.lt_two_pow_self.le).trans (hbound r))
  rw [hSVD', map_mul, map_mul]
  exact l2_opNorm_mul_le_one
    (l2_opNorm_mul_le_one
      (l2_opNorm_le_one_of_mem_unitaryGroup (polyMatrixRepExt_mem_unitaryGroup b hρ hu U.2))
      hH_le_one)
    (l2_opNorm_le_one_of_mem_unitaryGroup (polyMatrixRepExt_mem_unitaryGroup b hρ hu V.2))

end UnitaryExtension

/-! ### Part 2: Exterior highest-weight vectors, principal minors, and `GL(n, ℂ)` polynomiality -/

section ExteriorAndWeylPolynomiality

/-- The `k`-element subset `{0, …, k - 1}` of `Fin n` for `k ≤ n`. -/
def stdLeadingSubset {n k : ℕ} (hk : k ≤ n) : Set.powersetCard (Fin n) k :=
  Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hk)

@[simp]
theorem ofFinEmbEquiv_symm_stdLeadingSubset {n k : ℕ} (hk : k ≤ n) :
    Set.powersetCard.ofFinEmbEquiv.symm (stdLeadingSubset hk) = Fin.castLEOrderEmb hk :=
  Set.powersetCard.ofFinEmbEquiv.symm_apply_apply (Fin.castLEOrderEmb hk)

/-- The standard highest-weight vector `e₀ ∧ ⋯ ∧ e_{k-1}` of `⋀[ℂ]^k (Fin n → ℂ)` for `k ≤ n`. -/
noncomputable def stdExtHighestVec (n k : ℕ) (hk : k ≤ n) : ⋀[ℂ]^k (Fin n → ℂ) :=
  exteriorPower.ιMulti ℂ k (fun i : Fin k ↦ Pi.single (Fin.castLE hk i) 1)

/-- Explicit definition of `stdExtHighestVec`. -/
theorem stdExtHighestVec_def (n k : ℕ) (hk : k ≤ n) :
    stdExtHighestVec n k hk =
      exteriorPower.ιMulti ℂ k (fun i : Fin k ↦ Pi.single (Fin.castLE hk i) 1) := by rfl

/-- `stdExtHighestVec n k hk` coincides with the standard exterior-power basis element indexed by
`stdLeadingSubset hk`. -/
theorem stdExtHighestVec_eq_basis (n k : ℕ) (hk : k ≤ n) :
    stdExtHighestVec n k hk =
      (Pi.basisFun ℂ (Fin n)).exteriorPower k (stdLeadingSubset hk) := by
  rw [stdExtHighestVec_def, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    ofFinEmbEquiv_symm_stdLeadingSubset]
  congr 1; ext i j; simp [Pi.basisFun_apply]

/-- `stdExtHighestVec n k hk` belongs to the fundamental weight space of `extPowerRep ℂ n k`. -/
theorem stdExtHighestVec_mem_weightSpace (n k : ℕ) (hk : k ≤ n) :
    stdExtHighestVec n k hk ∈
      weightSpace (extPowerRep ℂ n k) (weightOfSubset (stdLeadingSubset hk : Finset (Fin n))) :=
  stdExtHighestVec_eq_basis n k hk ▸ basis_mem_weightSpace_extPowerRep (stdLeadingSubset hk)

/-- Dual-basis coordinate formula for `stdExtHighestVec`: the coordinate along `stdLeadingSubset hk`
of `extPowerRep ℂ n k g (stdExtHighestVec n k hk)` equals the leading `k × k` principal minor. -/
theorem coord_extPowerRep_stdExtHighestVec {n k : ℕ} (hk : k ≤ n) (g : GL (Fin n) ℂ) :
    ((Pi.basisFun ℂ (Fin n)).exteriorPower k).coord (stdLeadingSubset hk)
        (extPowerRep ℂ n k g (stdExtHighestVec n k hk)) =
      ((g : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  rw [stdExtHighestVec_eq_basis, Module.Basis.coord_apply, ← LinearMap.toMatrix_apply,
    Representation.exteriorPower_apply, Module.Basis.toMatrix_exteriorPower_map,
    ofFinEmbEquiv_symm_stdLeadingSubset]
  have hmat : (Matrix.of fun i j : Fin k ↦
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (stdRep ℂ n g)
        ((Fin.castLEOrderEmb hk) j) ((Fin.castLEOrderEmb hk) i)) =
      ((g : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hk) (Fin.castLE hk))ᵀ := by
    ext i j; simp [Matrix.mulVec_single]
  rw [hmat, Matrix.det_transpose]

/-- The standard Hermitian sesquilinear form on `⋀[ℂ]^k (Fin n → ℂ)` in which the standard wedge
basis `(Pi.basisFun ℂ (Fin n)).exteriorPower k` is orthonormal. -/
noncomputable def extPowerForm (n k : ℕ) :
    (⋀[ℂ]^k (Fin n → ℂ)) →ₗ⋆[ℂ] (⋀[ℂ]^k (Fin n → ℂ)) →ₗ[ℂ] ℂ :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) ((Pi.basisFun ℂ (Fin n)).exteriorPower k)
    ((Pi.basisFun ℂ (Fin n)).exteriorPower k) 1

/-- Coordinate expansion of `extPowerForm` in the standard exterior basis. -/
theorem extPowerForm_apply (n k : ℕ) (x y : ⋀[ℂ]^k (Fin n → ℂ)) :
    extPowerForm n k x y = ∑ s : Set.powersetCard (Fin n) k,
      star (((Pi.basisFun ℂ (Fin n)).exteriorPower k).repr x s) *
        ((Pi.basisFun ℂ (Fin n)).exteriorPower k).repr y s := by
  simp [extPowerForm, Matrix.one_apply]

@[simp]
theorem extPowerForm_stdExtHighestVec_self {n k : ℕ} (hk : k ≤ n) :
    extPowerForm n k (stdExtHighestVec n k hk) (stdExtHighestVec n k hk) = 1 := by
  let b := (Pi.basisFun ℂ (Fin n)).exteriorPower k
  rw [extPowerForm_apply]
  change ∑ s, star (b.repr (stdExtHighestVec n k hk) s) * b.repr (stdExtHighestVec n k hk) s = 1
  rw [stdExtHighestVec_eq_basis, Finset.sum_eq_single (stdLeadingSubset hk)]
  · simp [b]
  · intro s _ hs; simp [b, hs.symm]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- The matrix coefficient of `extPowerRep ℂ n k g` at `stdExtHighestVec n k hk` with respect to
`extPowerForm n k` equals the leading `k × k` principal minor `Δ_k(g)`. -/
theorem extPowerForm_stdExtHighestVec_apply {n k : ℕ} (hk : k ≤ n) (g : GL (Fin n) ℂ) :
    extPowerForm n k (stdExtHighestVec n k hk)
        (extPowerRep ℂ n k g (stdExtHighestVec n k hk)) =
      ((g : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  let b := (Pi.basisFun ℂ (Fin n)).exteriorPower k
  rw [extPowerForm_apply, ← coord_extPowerRep_stdExtHighestVec hk g, Module.Basis.coord_apply]
  change ∑ s, star (b.repr (stdExtHighestVec n k hk) s) *
      b.repr (extPowerRep ℂ n k g (stdExtHighestVec n k hk)) s =
    b.repr (extPowerRep ℂ n k g (stdExtHighestVec n k hk)) (stdLeadingSubset hk)
  rw [stdExtHighestVec_eq_basis, Finset.sum_eq_single (stdLeadingSubset hk)]
  · simp [b]
  · intro s _ hs; simp [b, hs.symm]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- In top degree `k = n`, the highest-weight matrix coefficient of `extPowerRep ℂ n n` is
`det g`. -/
theorem extPowerForm_stdExtHighestVec_top_apply (n : ℕ) (g : GL (Fin n) ℂ) :
    extPowerForm n n (stdExtHighestVec n n le_rfl)
        (extPowerRep ℂ n n g (stdExtHighestVec n n le_rfl)) =
      (g : Matrix (Fin n) (Fin n) ℂ).det := by
  rw [extPowerForm_stdExtHighestVec_apply, show Fin.castLE (le_rfl : n ≤ n) = id from rfl,
    Matrix.submatrix_id_id]

/-- Adjacent exponent difference `m_i - m_{i+1}` (`i : Fin (n - 1)`) of `l : DominantWeight n`. -/
def dominantWeightDiff {n : ℕ} (l : DominantWeight n) (i : Fin (n - 1)) : ℕ :=
  (l.1 ⟨i.1, by omega⟩ - l.1 ⟨i.1 + 1, by omega⟩).toNat

@[simp]
theorem natCast_dominantWeightDiff {n : ℕ} (l : DominantWeight n) (i : Fin (n - 1)) :
    (dominantWeightDiff l i : ℤ) = l.1 ⟨i.1, by omega⟩ - l.1 ⟨i.1 + 1, by omega⟩ := by
  have hle : l.1 ⟨i.1 + 1, by omega⟩ ≤ l.1 ⟨i.1, by omega⟩ :=
    l.antitone (Fin.mk_le_mk.mpr (Nat.le_succ i.1))
  rw [dominantWeightDiff]; omega

/-- Carrier space `(⨂_{i < n - 1} (⋀^{i + 1} ℂ^n)^{⊗ (l_i - l_{i+1})}) ⊗ ℂ` attached to `l`. -/
abbrev ExtTensorSpace (n : ℕ) (l : DominantWeight n) : Type :=
  (⨂[ℂ] i : Fin (n - 1), ⨂[ℂ]^(dominantWeightDiff l i) (⋀[ℂ]^(i.1 + 1) (Fin n → ℂ))) ⊗[ℂ] ℂ

/-- The exterior tensor-product representation
`⨂_{k=1}^{n-1} (⋀^k ℂ^n)^{⊗ (m_k - m_{k+1})} ⊗ det^{m_n}` of `GL (Fin n) ℂ`. -/
noncomputable def extTensorRep (n : ℕ) (l : DominantWeight n) :
    Representation ℂ (GL (Fin n) ℂ) (ExtTensorSpace n l) :=
  Representation.tprod
    (PiTensorProduct.mapMonoidHom.comp (MonoidHom.pi fun i : Fin (n - 1) ↦
      (extPowerRep ℂ n (i.1 + 1)).tensorPower (dominantWeightDiff l i)))
    (detPowerRep ℂ n l.detShift)

/-- The canonical highest-weight vector `ξ_l` in `ExtTensorSpace n l`. -/
noncomputable def extTensorHighestVec (n : ℕ) (l : DominantWeight n) : ExtTensorSpace n l :=
  (PiTensorProduct.tprod ℂ fun i : Fin (n - 1) ↦
    PiTensorProduct.tprod ℂ fun _ : Fin (dominantWeightDiff l i) ↦
      stdExtHighestVec n (i.1 + 1) (by omega)) ⊗ₜ[ℂ] (1 : ℂ)

/-- Product basis of `ExtTensorSpace n l` induced by the standard exterior bases on each factor. -/
noncomputable def extTensorBasis (n : ℕ) (l : DominantWeight n) :
    Module.Basis
      ((∀ i : Fin (n - 1), Fin (dominantWeightDiff l i) → Set.powersetCard (Fin n) (i.1 + 1)) ×
        Unit) ℂ (ExtTensorSpace n l) :=
  (Basis.piTensorProduct fun i : Fin (n - 1) ↦
    Basis.piTensorProduct fun _ : Fin (dominantWeightDiff l i) ↦
      (Pi.basisFun ℂ (Fin n)).exteriorPower (i.1 + 1)).tensorProduct
    (Module.Basis.singleton Unit ℂ)

/-- Standard Hermitian sesquilinear form on `ExtTensorSpace n l` in which `extTensorBasis n l`
is orthonormal. -/
noncomputable def extTensorForm (n : ℕ) (l : DominantWeight n) :
    ExtTensorSpace n l →ₗ⋆[ℂ] ExtTensorSpace n l →ₗ[ℂ] ℂ :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (extTensorBasis n l) (extTensorBasis n l) 1

/-- Highest-weight matrix-element formula on `ExtTensorSpace n l`: the matrix coefficient of
`extTensorRep n l g` at `extTensorHighestVec n l` equals
`(∏_{k=1}^{n-1} Δ_k(g)^{m_k - m_{k+1}}) · det(g)^{m_n}`. -/
theorem extTensorForm_extTensorHighestVec_apply (n : ℕ) (l : DominantWeight n)
    (g : GL (Fin n) ℂ) :
    extTensorForm n l (extTensorHighestVec n l)
        (extTensorRep n l g (extTensorHighestVec n l)) =
      (∏ i : Fin (n - 1),
        ((g : Matrix (Fin n) (Fin n) ℂ).submatrix
          (Fin.castLE (by omega : i.1 + 1 ≤ n))
          (Fin.castLE (by omega : i.1 + 1 ≤ n))).det ^ dominantWeightDiff l i) *
        (g : Matrix (Fin n) (Fin n) ℂ).det ^ l.detShift := by
  let idx₀ : (∀ i : Fin (n - 1),
      Fin (dominantWeightDiff l i) → Set.powersetCard (Fin n) (i.1 + 1)) × Unit :=
    (fun i _ ↦ stdLeadingSubset (by omega : i.1 + 1 ≤ n), ())
  have hvec : extTensorHighestVec n l = extTensorBasis n l idx₀ := by
    simp only [extTensorHighestVec, extTensorBasis, idx₀, Module.Basis.tensorProduct_apply,
      Basis.piTensorProduct_apply, Module.Basis.singleton_apply]
    congr 1; congr 1; funext i; congr 1; funext _
    exact stdExtHighestVec_eq_basis n (i.1 + 1) (by omega)
  have hform : ∀ y : ExtTensorSpace n l,
      extTensorForm n l (extTensorHighestVec n l) y = (extTensorBasis n l).repr y idx₀ := fun y ↦ by
    rw [extTensorForm, hvec]
    simp only [Matrix.toLinearMapₛₗ₂_apply, Matrix.one_apply, Module.Basis.repr_self]
    rw [Finset.sum_eq_single idx₀]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hform]
  simp only [extTensorRep, extTensorHighestVec, Representation.tprod_apply,
    TensorProduct.map_tmul, MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply,
    MonoidHom.pi_apply, Representation.tensorPower_apply, PiTensorProduct.map_tprod,
    detPowerRep_apply, mul_one]
  rw [extTensorBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    Basis.piTensorProduct_repr_tprod_apply, Module.Basis.singleton_repr, smul_eq_mul, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Basis.piTensorProduct_repr_tprod_apply]
    simp only [Finset.prod_const, Finset.card_fin]
    congr 1
    exact (Module.Basis.coord_apply _ _ _).symm.trans
      (coord_extPowerRep_stdExtHighestVec (by omega : i.1 + 1 ≤ n) g)
  · simp [Units.val_zpow_eq_zpow_val]

private theorem eval_eval₂_poly {σ : Type*} (F : σ → Polynomial ℂ) (P : MvPolynomial σ ℂ)
    (z : ℂ) : Polynomial.eval z (MvPolynomial.eval₂ Polynomial.C F P) =
      MvPolynomial.eval (fun p ↦ Polynomial.eval z (F p)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p idx hp => simp [hp]

private theorem nonneg_of_diag_last_zpow_mem_polynomialFunctions {m : ℕ} {d : ℤ} {c : ℂ}
    (hc : c ≠ 0) {f : GL (Fin (m + 1)) ℂ → ℂ} (hf : f ∈ polynomialFunctions ℂ (m + 1))
    (hval : ∀ t : ℂˣ,
      f (diagGL (Function.update (1 : Fin (m + 1) → ℂˣ) (Fin.last m) t)) =
        ((t ^ d : ℂˣ) : ℂ) * c) : 0 ≤ d := by
  by_contra! hlt
  obtain ⟨P, hP⟩ := mem_polynomialFunctions.mp hf
  let r : ℕ := (-d).toNat
  have hr_pos : r ≠ 0 := by omega
  have hd_eq : d = -(r : ℤ) := by omega
  let F : Fin (m + 1) × Fin (m + 1) → Polynomial ℂ := fun p ↦
    if p.1 = p.2 then (if p.1 = Fin.last m then Polynomial.X else 1) else 0
  let Q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C F P
  let R : Polynomial ℂ := Polynomial.X ^ r * Q - Polynomial.C c
  have hR_eval : ∀ k : ℕ, Polynomial.eval ((k : ℂ) + 1) R = 0 := fun k ↦ by
    let t : ℂˣ := Units.mk0 ((k : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero k)
    have ht_coe : (t : ℂ) = (k : ℂ) + 1 := rfl
    have hevalQ : Polynomial.eval (t : ℂ) Q =
        f (diagGL (Function.update (1 : Fin (m + 1) → ℂˣ) (Fin.last m) t)) := by
      rw [hP, eval_eval₂_poly]
      refine congrArg (fun x ↦ MvPolynomial.eval x P) (funext fun ⟨i, j⟩ ↦ ?_)
      rw [diagGL_coe]
      by_cases hij : i = j
      · subst hij
        by_cases hlast : i = Fin.last m <;> simp [F, hlast]
      · simp [F, hij]
    have hpow : (t : ℂ) ^ r * ((t ^ d : ℂˣ) : ℂ) = 1 := by
      rw [hd_eq, _root_.zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        mul_inv_cancel₀ (pow_ne_zero r t.ne_zero)]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, ← ht_coe, hevalQ, hval t, ← mul_assoc, hpow,
      one_mul, sub_self]
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℂ) + 1) := fun a b hab ↦
    Nat.cast_injective (add_right_cancel hab)
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hfin := R.roots.toFinset.finite_toSet.preimage hinj.injOn
    refine Set.infinite_univ (hfin.subset fun k _ ↦ ?_)
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    exact hR_eval k
  have h0 := congrArg (Polynomial.eval 0) hR_zero
  simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, zero_pow hr_pos,
    zero_mul, zero_sub, neg_eq_zero] at h0
  exact hc h0

private theorem leadingMinor_mem_polynomialFunctions {n k : ℕ} (hk : k ≤ n) :
    (fun g : GL (Fin n) ℂ ↦
      ((g : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det) ∈
      polynomialFunctions ℂ n :=
  mem_polynomialFunctions.mpr
    ⟨((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det,
      fun g ↦ by rw [RingHom.map_det]; congr 1; ext i j; simp⟩

/-- The highest-weight matrix coefficient of `extTensorRep n l` is a polynomial function on
`GL (Fin n) ℂ` if and only if `0 ≤ l.detShift`. -/
theorem extTensorHighestMatrixCoeff_mem_polynomialFunctions_iff (n : ℕ) (l : DominantWeight n) :
    (fun g : GL (Fin n) ℂ ↦
      extTensorForm n l (extTensorHighestVec n l)
        (extTensorRep n l g (extTensorHighestVec n l))) ∈
      polynomialFunctions ℂ n ↔ 0 ≤ l.detShift := by
  constructor
  · intro hf
    cases n with
    | zero => simp
    | succ m =>
      refine nonneg_of_diag_last_zpow_mem_polynomialFunctions one_ne_zero hf fun t ↦ ?_
      rw [extTensorForm_extTensorHighestVec_apply]
      have hprod : (∏ i : Fin (m + 1 - 1),
          ((diagGL (Function.update (1 : Fin (m + 1) → ℂˣ) (Fin.last m) t) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).submatrix
            (Fin.castLE (by omega : i.1 + 1 ≤ m + 1))
            (Fin.castLE (by omega : i.1 + 1 ≤ m + 1))).det ^ dominantWeightDiff l i) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hsub : (diagGL (Function.update (1 : Fin (m + 1) → ℂˣ) (Fin.last m) t) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).submatrix
            (Fin.castLE (by omega : i.1 + 1 ≤ m + 1))
            (Fin.castLE (by omega : i.1 + 1 ≤ m + 1)) = 1 := Matrix.ext fun a b ↦ by
          rw [Matrix.submatrix_apply, diagGL_coe]
          have ha_ne : Fin.castLE (by omega : i.1 + 1 ≤ m + 1) a ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          by_cases hab : a = b
          · subst hab; simp [ha_ne]
          · have hab' : Fin.castLE (by omega : i.1 + 1 ≤ m + 1) a ≠
                Fin.castLE (by omega : i.1 + 1 ≤ m + 1) b :=
              fun h ↦ hab ((Fin.castLE_injective _) h)
            simp [hab, hab']
        rw [hsub, Matrix.det_one, one_pow]
      have hdet : (diagGL (Function.update (1 : Fin (m + 1) → ℂˣ) (Fin.last m) t) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det = (t : ℂ) := by
        rw [diagGL_coe, Matrix.det_diagonal, Finset.prod_eq_single (Fin.last m)]
        · simp
        · intro j _ hj; simp [Function.update_of_ne hj]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hprod, one_mul, hdet, mul_one]
      simp [Units.val_zpow_eq_zpow_val]
  · intro hm
    have heq : (fun g : GL (Fin n) ℂ ↦
        extTensorForm n l (extTensorHighestVec n l)
          (extTensorRep n l g (extTensorHighestVec n l))) =
        (∏ i : Fin (n - 1),
          (fun g : GL (Fin n) ℂ ↦
            ((g : Matrix (Fin n) (Fin n) ℂ).submatrix
              (Fin.castLE (by omega : i.1 + 1 ≤ n))
              (Fin.castLE (by omega : i.1 + 1 ≤ n))).det) ^ dominantWeightDiff l i) *
          (fun g : GL (Fin n) ℂ ↦ (g : Matrix (Fin n) (Fin n) ℂ).det) ^ l.detShift.toNat := by
      funext g
      rw [extTensorForm_extTensorHighestVec_apply, Pi.mul_apply,
        Finset.prod_apply g Finset.univ]
      congr 1
      simp only [Pi.pow_apply]
      rw [← zpow_natCast, Int.toNat_of_nonneg hm]
    rw [heq]
    exact mul_mem
      (Subalgebra.prod_mem _ fun i _ ↦ pow_mem (leadingMinor_mem_polynomialFunctions _) _)
      (pow_mem det_mem_polynomialFunctions _)

/-- **Sharp polynomiality characterization for irreducible rational representations of
`GL(n, ℂ)`.** For any `n : ℕ` and `l : DominantWeight n`, `rationalWeylRep ℂ n l` is polynomial
if and only if `0 ≤ l.detShift`. -/
theorem isPolynomialRep_rationalWeylRep_iff (n : ℕ) (l : DominantWeight n) :
    IsPolynomialRep (rationalWeylRep ℂ n l) ↔ 0 ≤ l.detShift := by
  constructor
  · intro hpoly
    cases n with
    | zero => simp
    | succ m =>
      obtain ⟨v, hvl, hv0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_rationalWeylRep_self_ne_bot ℂ l)
      obtain ⟨b, P, hP⟩ := (isPolynomialRep_iff _).mp hpoly
      obtain ⟨idx, hidx⟩ : ∃ idx, b.repr v idx ≠ 0 := by
        by_contra! hall
        exact hv0 (b.ext_elem fun i ↦ by rw [map_zero, Finsupp.zero_apply]; exact hall i)
      let ρm := rationalWeylRep ℂ (m + 1) l
      have hf : (fun g : GL (Fin (m + 1)) ℂ ↦ b.repr (ρm g v) idx) ∈
          polynomialFunctions ℂ (m + 1) := by
        have heq : (fun g ↦ b.repr (ρm g v) idx) =
            ∑ j, b.repr v j • fun g ↦ LinearMap.toMatrix b b (ρm g) idx j := by
          funext g
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply]
          conv_lhs => rw [← Module.Basis.coord_apply, ← b.sum_repr v]
          simp only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul]
        rw [heq]
        exact Subalgebra.sum_mem _ fun j _ ↦
          Subalgebra.smul_mem _ (mem_polynomialFunctions.mpr ⟨P idx j, fun g ↦ hP g idx j⟩) _
      refine nonneg_of_diag_last_zpow_mem_polynomialFunctions hidx hf fun t ↦ ?_
      have hv_act := (mem_weightSpace_iff ρm l.1 v).mp hvl
        (Function.update (1 : Fin (m + 1) → ℂˣ) (Fin.last m) t)
      change b.repr (ρm _ v) idx = _
      rw [hv_act, map_smul, Finsupp.smul_apply, smul_eq_mul]
      congr 1
      rw [weightChar_apply, torusCharacter_def, Finset.prod_eq_single (Fin.last m)]
      · rw [Function.update_self, DominantWeight.detShift_succ]
      · intro j _ hj; rw [Function.update_of_ne hj, Pi.one_apply, _root_.one_zpow]
      · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro hm
    exact ((isPolynomialRep_detPowerRep_of_nonneg hm).tprod
      (isPolynomialRep_weylRepOfShape n l.detShiftShape)).of_surjective
      (tprodEquivRationalWeylRep ℂ n l).toIntertwiningMap
      (tprodEquivRationalWeylRep ℂ n l).surjective

/-- Equivalent form of `isPolynomialRep_rationalWeylRep_iff`: `rationalWeylRep ℂ n l` is
polynomial if and only if `l.IsPolynomial`. -/
theorem isPolynomialRep_rationalWeylRep_iff_isPolynomial (n : ℕ) (l : DominantWeight n) :
    IsPolynomialRep (rationalWeylRep ℂ n l) ↔ l.IsPolynomial :=
  (isPolynomialRep_rationalWeylRep_iff n l).trans l.isPolynomial_iff_zero_le_detShift.symm

end ExteriorAndWeylPolynomiality

end Papers.arxiv_2109_09168
