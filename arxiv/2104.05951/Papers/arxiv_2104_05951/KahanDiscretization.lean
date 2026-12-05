module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. R. W. Quispel, D. I. McLaren, C.
   Evripidou, "Deducing properties of ODEs from their discretization", arXiv:2104.05951 (v1),
   https://arxiv.org/abs/2104.05951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DarbouxPolynomial.Continuous
public import PaperLib.NumericalAnalysis.TimeIntegration.KahanDiscretization
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import TauCeti.Analysis.MvPolynomial.Jacobian

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Kahan's Discretization of Quadratic ODEs and Continuum Divergence Limit

Formalization under standard Lean axioms of polynomial and quadratic vector fields, Kahan's
discretization, first-order consistency and the continuum Jacobian divergence limit at `h = 0`,
and the 3D benchmark ODE from G. R. W. Quispel, D. I. McLaren, and C. Evripidou, *Deducing
properties of ODEs from their discretization* (`arXiv:2104.05951v1`).

## Main declarations

- **Polynomial vector fields**: `polyVectorField`, `hasFDerivAt_polyVectorField`,
  `analyticOnNhd_polyVectorField`, `contDiff_polyVectorField`, `differentiable_polyVectorField`,
  `differentiableAt_polyVectorField`, `continuous_polyVectorField`,
  `jacobianMatrix_polyVectorField_eq_jacobiMatrixAt`, `jacobianMatrix_polyVectorField_apply`,
  `jacobianMatrix_polyVectorField`.
- **Quadratic vector fields and Kahan steps**: `quadraticFieldOfCoeffs`,
  `quadraticFieldOfCoeffs_eval`, `quadraticFieldOfCoeffs_polarize`,
  `isKahanStep_quadraticFieldOfCoeffs_iff`, `isKahanStep_div_iff`,
  `jacobianMatrix_quadraticField_eq`, `injOn_kahanMap`.
- **General Kahan map and continuum divergence limit**: `vectorFieldKahanMatrix`,
  `vectorFieldKahanMap`, `vectorFieldKahanMatrix_quadratic_eq`, `vectorFieldKahanMap_quadratic_eq`,
  `tendsto_vectorFieldKahanMap_slope_zero`, `hasDerivAt_vectorFieldKahanMap_zero`,
  `tendsto_kahanMap_slope_zero`, `hasDerivAt_kahanMap_zero`, `hasDerivAt_det_one_add_mul`,
  `tendsto_det_jacobianMatrix_kahanMap_slope_zero`,
  `sum_contCofactors_eq_vectorFieldDiv_of_kahan_prod`.
- **Three-dimensional benchmark ODE**: `exampleA`, `exampleB`, `exampleC`,
  `exampleQuadraticField`, `exampleOde`, `examplePolyField`, `exampleOde_eq_polyVectorField`,
  `contDiff_exampleOde`, `differentiable_exampleOde`, `jacobianMatrix_exampleOde`,
  `exampleQuadraticField_jacobianMatrix_eq`.

## Source correspondence

- `main.tex` (`arXiv:2104.05951v1`):
  - Section 1 (Eq. 1, line 71): `polyVectorField`, `analyticOnNhd_polyVectorField`,
    `contDiff_polyVectorField`, `jacobianMatrix_polyVectorField`.
  - Section 2 (Eqs. 2–5, lines 88–106): `quadraticFieldOfCoeffs`, `isKahanStep_div_iff`,
    `isKahanStep_iff_eq_kahanMap`, `kahanMap_sub_div_eq`,
    `isKahanStep_iff_kahanMatrix_inv_mulVec`, `kahanMap_neg_kahanMap`, `injOn_kahanMap`,
    `vectorFieldKahanMatrix`, `vectorFieldKahanMap`, `tendsto_kahanMap_slope_zero`,
    `exampleQuadraticField`, `exampleOde`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2104_05951

noncomputable section

/-! ### 1. Polynomial Vector Fields and Formal Partial Derivatives -/

section PolyVectorField

/-- Polynomial vector field on `ι → ℝ` evaluating `F : ι → MvPolynomial ι ℝ` at `x : ι → ℝ`. -/
@[expose] def polyVectorField {ι : Type*} (F : ι → MvPolynomial ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ MvPolynomial.eval x (F i)
lemma polyVectorField_def {ι : Type*} (F : ι → MvPolynomial ι ℝ) (x : ι → ℝ) :
    polyVectorField F x = fun i ↦ MvPolynomial.eval x (F i) := rfl
@[simp, grind =] lemma polyVectorField_apply {ι : Type*} (F : ι → MvPolynomial ι ℝ) (x : ι → ℝ)
    (i : ι) : polyVectorField F x i = MvPolynomial.eval x (F i) := rfl

/-- Fréchet derivative of `polyVectorField F` at `x : ι → ℝ` via `MvPolynomial.hasFDerivAt_eval`.
-/
theorem hasFDerivAt_polyVectorField {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial ι ℝ) (x : ι → ℝ) :
    HasFDerivAt (polyVectorField F)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j (F i)) •
          (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) x :=
  hasFDerivAt_pi.mpr fun i ↦ MvPolynomial.hasFDerivAt_eval (F i) x

/-- Every polynomial vector field on `ι → ℝ` is real-analytic everywhere (`AnalyticOnNhd`). -/
theorem analyticOnNhd_polyVectorField {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ) :
    AnalyticOnNhd ℝ (polyVectorField F) Set.univ := TauCeti.analyticOnNhd_eval_family F

/-- Every polynomial vector field on a finite coordinate space `ι → ℝ` is smooth
(`ContDiff ℝ ⊤`). -/
theorem contDiff_polyVectorField {ι : Type*} [Fintype ι] (F : ι → MvPolynomial ι ℝ) :
    ContDiff ℝ ⊤ (polyVectorField F) := (TauCeti.analyticOnNhd_eval_family F).contDiff

/-- Every polynomial vector field on a finite coordinate space `ι → ℝ` is differentiable. -/
theorem differentiable_polyVectorField {ι : Type*} [Finite ι] (F : ι → MvPolynomial ι ℝ) :
    Differentiable ℝ (polyVectorField F) := by
  let _ := Fintype.ofFinite ι; exact fun x ↦ (hasFDerivAt_polyVectorField F x).differentiableAt

/-- Every polynomial vector field on a finite coordinate space `ι → ℝ` is differentiable at `x`. -/
theorem differentiableAt_polyVectorField {ι : Type*} [Finite ι] (F : ι → MvPolynomial ι ℝ)
    (x : ι → ℝ) : DifferentiableAt ℝ (polyVectorField F) x := differentiable_polyVectorField F x

/-- Every polynomial vector field on `ι → ℝ` is continuous. -/
theorem continuous_polyVectorField {ι : Type*} (F : ι → MvPolynomial ι ℝ) :
    Continuous (polyVectorField F) := continuous_pi fun i ↦ MvPolynomial.continuous_eval (F i)

/-- Identification of `NumericalAnalysis.jacobianMatrix (polyVectorField F) x` with
`TauCeti.jacobiMatrixAt F x`. -/
theorem jacobianMatrix_polyVectorField_eq_jacobiMatrixAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → MvPolynomial ι ℝ) (x : ι → ℝ) :
    NumericalAnalysis.jacobianMatrix (polyVectorField F) x = TauCeti.jacobiMatrixAt F x := by
  ext i j; rw [NumericalAnalysis.jacobianMatrix_apply, TauCeti.jacobiMatrixAt_apply]
  have hfun : polyVectorField F = fun y i ↦ MvPolynomial.eval y (F i) := rfl; rw [hfun]
  simpa using congr_fun (LinearMap.congr_fun (TauCeti.fderiv_eval_family F x) (Pi.single j 1)) i

/-- The `(i, j)`-entry of the analytic Jacobian matrix of `polyVectorField F` at `x` equals
`MvPolynomial.eval x (MvPolynomial.pderiv j (F i))`. -/
theorem jacobianMatrix_polyVectorField_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → MvPolynomial ι ℝ) (x : ι → ℝ) (i j : ι) :
    NumericalAnalysis.jacobianMatrix (polyVectorField F) x i j =
      MvPolynomial.eval x (MvPolynomial.pderiv j (F i)) := by
  rw [jacobianMatrix_polyVectorField_eq_jacobiMatrixAt, TauCeti.jacobiMatrixAt_apply]

/-- Matrix form of the Jacobian of a polynomial vector field in terms of `MvPolynomial.pderiv`. -/
theorem jacobianMatrix_polyVectorField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → MvPolynomial ι ℝ) (x : ι → ℝ) :
    NumericalAnalysis.jacobianMatrix (polyVectorField F) x =
      Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (F i)) := by
  ext i j; exact jacobianMatrix_polyVectorField_apply F x i j

end PolyVectorField

/-! ### 2. Quadratic Vector Fields from Coordinate Coefficients and Kahan Steps -/

section QuadraticAndKahan

private lemma sum2_eq (ι : Type*) [Fintype ι] {f g : ι → ι → ℝ} (h : ∀ j k, f j k = g j k) :
    (∑ j : ι, ∑ k : ι, f j k) = ∑ j : ι, ∑ k : ι, g j k :=
  Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ h j k

/-- Construct a canonical `QuadraticVectorField ℝ (ι → ℝ)` from coordinate coefficients `(a, b, c)`
by symmetrizing the quadratic tensor `a` in its last two indices. -/
@[expose] def quadraticFieldOfCoeffs {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) : QuadraticVectorField ℝ (ι → ℝ) where
  const := c
  lin := Matrix.mulVecLin (b : Matrix ι ι ℝ)
  quad :=
    { toFun := fun u ↦
        { toFun := fun v i ↦ ∑ j : ι, ∑ k : ι, ((a i j k + a i k j) / 2) * u j * v k
          map_add' := fun _ _ ↦ funext fun _ ↦ by
            simp only [Pi.add_apply, ← Finset.sum_add_distrib]; exact sum2_eq ι fun _ _ ↦ by ring
          map_smul' := fun _ _ ↦ funext fun _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact sum2_eq ι fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          ← Finset.sum_add_distrib]; exact sum2_eq ι fun _ _ ↦ by ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact sum2_eq ι fun _ _ ↦ by ring }
  quad_symm _ _ := funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.sum_comm]
    exact sum2_eq ι fun _ _ ↦ by ring
lemma quadraticFieldOfCoeffs_def {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) :
    quadraticFieldOfCoeffs a b c =
      ⟨c, Matrix.mulVecLin (b : Matrix ι ι ℝ), (quadraticFieldOfCoeffs a b c).quad,
        (quadraticFieldOfCoeffs a b c).quad_symm⟩ := rfl
@[simp, grind =] lemma quadraticFieldOfCoeffs_const {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) :
    (quadraticFieldOfCoeffs a b c).const = c := rfl
@[simp, grind =] lemma quadraticFieldOfCoeffs_lin {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) :
    (quadraticFieldOfCoeffs a b c).lin = Matrix.mulVecLin (b : Matrix ι ι ℝ) := rfl
@[simp, grind =] lemma quadraticFieldOfCoeffs_quad_apply {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) (u v : ι → ℝ) (i : ι) :
    (quadraticFieldOfCoeffs a b c).quad u v i =
      ∑ j : ι, ∑ k : ι, ((a i j k + a i k j) / 2) * u j * v k := rfl

private lemma sum_symm_bilinear {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (u v : ι → ℝ) :
    (∑ j : ι, ∑ k : ι, ((w j k + w k j) / 2) * u j * v k) =
      ∑ j : ι, ∑ k : ι, w j k * ((v j * u k + u j * v k) / 2) := by
  have h1 : (∑ j : ι, ∑ k : ι, ((w j k + w k j) / 2) * u j * v k) =
      (∑ j : ι, ∑ k : ι, w j k * (u j * v k / 2)) +
        ∑ j : ι, ∑ k : ι, w k j * (v k * u j / 2) := by
    simp_rw [← Finset.sum_add_distrib]; exact sum2_eq ι fun j k ↦ by ring
  rw [h1, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j k ↦ w k j * (v k * u j / 2))]
  simp_rw [← Finset.sum_add_distrib]; exact sum2_eq ι fun j k ↦ by ring

/-- Coordinate evaluation formula (Eq. 2) for `quadraticFieldOfCoeffs a b c`. -/
@[simp, grind =] theorem quadraticFieldOfCoeffs_eval {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) (x : ι → ℝ) (i : ι) :
    (quadraticFieldOfCoeffs a b c).eval x i =
      (∑ j : ι, ∑ k : ι, a i j k * x j * x k) + (∑ j : ι, b i j * x j) + c i := by
  simp only [QuadraticVectorField.eval_def, Pi.add_apply, quadraticFieldOfCoeffs_const,
    quadraticFieldOfCoeffs_lin, quadraticFieldOfCoeffs_quad_apply, sum_symm_bilinear]
  rw [Matrix.mulVecLin_apply (b : Matrix ι ι ℝ)]
  have hq : (∑ j : ι, ∑ k : ι, a i j k * ((x j * x k + x j * x k) / 2)) =
      ∑ j : ι, ∑ k : ι, a i j k * x j * x k := sum2_eq ι fun j k ↦ by ring
  simp only [Matrix.mulVec, dotProduct, hq]; ring

/-- Coordinate polarization formula (Eq. 3 right-hand side) for `quadraticFieldOfCoeffs a b c`. -/
@[simp, grind =] theorem quadraticFieldOfCoeffs_polarize {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) (x x' : ι → ℝ) (i : ι) :
    (quadraticFieldOfCoeffs a b c).polarize x x' i =
      (∑ j : ι, ∑ k : ι, a i j k * ((x' j * x k + x j * x' k) / 2)) +
        (∑ j : ι, b i j * ((x j + x' j) / 2)) + c i := by
  simp only [QuadraticVectorField.polarize_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    quadraticFieldOfCoeffs_const, quadraticFieldOfCoeffs_lin, quadraticFieldOfCoeffs_quad_apply,
    sum_symm_bilinear]
  rw [Matrix.mulVecLin_apply (b : Matrix ι ι ℝ)]
  have hl : (2 : ℝ)⁻¹ * (((b : Matrix ι ι ℝ) *ᵥ (x' + x)) i) =
      ∑ j : ι, b i j * ((x j + x' j) / 2) := by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hl]; ring

/-- Denominator-cleared coordinate characterization of `IsKahanStep` for `quadraticFieldOfCoeffs`.
-/
theorem isKahanStep_quadraticFieldOfCoeffs_iff {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) (h : ℝ) (x x' : ι → ℝ) :
    (quadraticFieldOfCoeffs a b c).IsKahanStep h x x' ↔
      ∀ i : ι, x' i - x i =
        h * ((∑ j : ι, ∑ k : ι, a i j k * ((x' j * x k + x j * x' k) / 2)) +
          (∑ j : ι, b i j * ((x j + x' j) / 2)) + c i) := by
  rw [(quadraticFieldOfCoeffs a b c).isKahanStep_iff_polarize two_ne_zero, funext_iff]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, quadraticFieldOfCoeffs_polarize]

/-- Divided-difference coordinate form (Eq. 3) of `IsKahanStep` when `h ≠ 0`. -/
theorem isKahanStep_div_iff {ι : Type*} [Fintype ι]
    (a : ι → ι → ι → ℝ) (b : ι → ι → ℝ) (c : ι → ℝ) {h : ℝ} (hh : h ≠ 0) (x x' : ι → ℝ) :
    (quadraticFieldOfCoeffs a b c).IsKahanStep h x x' ↔
      ∀ i : ι, (x' i - x i) / h =
        (∑ j : ι, ∑ k : ι, a i j k * ((x' j * x k + x j * x' k) / 2)) +
          (∑ j : ι, b i j * ((x j + x' j) / 2)) + c i := by
  rw [isKahanStep_quadraticFieldOfCoeffs_iff]
  exact forall_congr' fun i ↦ by rw [div_eq_iff hh, mul_comm]

/-- Exact implicit-explicit rearrangement equivalence (Eq. 5) for a `QuadraticVectorField`:
when `IsUnit (Q.kahanMatrix h x).det`, `x'` satisfies `Q.IsKahanStep h x x'` iff
`x' = Q.kahanMap h x`. -/
theorem isKahanStep_iff_eq_kahanMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) {h : ℝ} {x : ι → ℝ}
    (hdet : IsUnit (Q.kahanMatrix h x).det) (x' : ι → ℝ) :
    Q.IsKahanStep h x x' ↔ x' = Q.kahanMap h x :=
  Q.isKahanStep_iff_eq_kahanMap two_ne_zero hdet x'

/-- Divided-difference explicit resolvent formula (Eq. 5) for `Q.kahanMap` when `h ≠ 0`. -/
theorem kahanMap_sub_div_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) {h : ℝ} (hh : h ≠ 0) (x : ι → ℝ) (i : ι) :
    (Q.kahanMap h x i - x i) / h = ((Q.kahanMatrix h x)⁻¹ *ᵥ Q.eval x) i := by
  rw [← Pi.sub_apply, QuadraticVectorField.kahanMap_sub_self, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hh]

/-- Coordinate divided-difference equivalence for Eq. (5) when `h ≠ 0` and the Kahan matrix is
nonsingular. -/
theorem isKahanStep_iff_kahanMatrix_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) {h : ℝ} (hh : h ≠ 0) {x : ι → ℝ}
    (hdet : IsUnit (Q.kahanMatrix h x).det) (x' : ι → ℝ) :
    Q.IsKahanStep h x x' ↔
      ∀ i : ι, (x' i - x i) / h = ((Q.kahanMatrix h x)⁻¹ *ᵥ Q.eval x) i := by
  rw [Q.isKahanStep_iff_eq_kahanMap two_ne_zero hdet x', funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← kahanMap_sub_div_eq Q hh x i]
  exact ⟨fun hxi ↦ by rw [hxi], fun hdiv ↦ by
    have hmul := congrArg (· * h) hdiv
    rwa [div_mul_cancel₀ _ hh, div_mul_cancel₀ _ hh, sub_left_inj] at hmul⟩

/-- Time-reversal birationality of `Q.kahanMap` on the forward/backward regular locus. -/
theorem kahanMap_neg_kahanMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) {h : ℝ} {x : ι → ℝ}
    (hdet : IsUnit (Q.kahanMatrix h x).det)
    (hdet' : IsUnit (Q.kahanMatrix (-h) (Q.kahanMap h x)).det) :
    Q.kahanMap (-h) (Q.kahanMap h x) = x :=
  Q.kahanMap_neg_kahanMap two_ne_zero hdet hdet'

/-- Agreement of `NumericalAnalysis.jacobianMatrix Q.eval x` with `Q.jacobianMatrix x`. -/
@[simp, grind =] theorem jacobianMatrix_quadraticField_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) (x : ι → ℝ) :
    NumericalAnalysis.jacobianMatrix Q.eval x = Q.jacobianMatrix x := by
  rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt (Q.hasFDerivAt_eval x),
    QuadraticVectorField.jacobianMatrix_def]; rfl

/-- Injectivity of `Q.kahanMap h` on the birational regular locus where both forward and backward
Kahan matrices are nonsingular. -/
theorem injOn_kahanMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) (h : ℝ) :
    Set.InjOn (Q.kahanMap h)
      { x | IsUnit (Q.kahanMatrix h x).det ∧
        IsUnit (Q.kahanMatrix (-h) (Q.kahanMap h x)).det } := fun _ hx _ hy hxy ↦
  (Q.kahanMap_neg_kahanMap two_ne_zero hx.1 hx.2).symm.trans
    (hxy ▸ Q.kahanMap_neg_kahanMap two_ne_zero hy.1 hy.2)

end QuadraticAndKahan

/-! ### 3. General Vector Field Kahan Map and Continuum Divergence Limit -/

section GeneralKahanAndDivergence

/-- Linearly implicit Kahan resolvent matrix `I - (h / 2) f'(x)` for a general vector field `f`. -/
@[expose] def vectorFieldKahanMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  1 - (h / 2) • NumericalAnalysis.jacobianMatrix f x
lemma vectorFieldKahanMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (x : ι → ℝ) :
    vectorFieldKahanMatrix f h x = 1 - (h / 2) • NumericalAnalysis.jacobianMatrix f x := rfl
@[simp, grind =] lemma vectorFieldKahanMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (x : ι → ℝ) (i j : ι) :
    vectorFieldKahanMatrix f h x i j =
      (1 : Matrix ι ι ℝ) i j - (h / 2) * NumericalAnalysis.jacobianMatrix f x i j := by
  simp [vectorFieldKahanMatrix_def]
@[simp, grind =] theorem vectorFieldKahanMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    vectorFieldKahanMatrix f 0 x = 1 := by simp [vectorFieldKahanMatrix_def]

/-- Linearly implicit Kahan update map `x + h • (I - (h / 2) f'(x))⁻¹ f(x)` for `f`. -/
@[expose] def vectorFieldKahanMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (x : ι → ℝ) : ι → ℝ :=
  x + h • (vectorFieldKahanMatrix f h x)⁻¹ *ᵥ f x
lemma vectorFieldKahanMap_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (x : ι → ℝ) :
    vectorFieldKahanMap f h x = x + h • (vectorFieldKahanMatrix f h x)⁻¹ *ᵥ f x := rfl
@[simp, grind =] lemma vectorFieldKahanMap_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (x : ι → ℝ) (i : ι) :
    vectorFieldKahanMap f h x i =
      x i + h * ((vectorFieldKahanMatrix f h x)⁻¹ *ᵥ f x) i := by
  simp [vectorFieldKahanMap_def]
@[simp, grind =] theorem vectorFieldKahanMap_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    vectorFieldKahanMap f 0 x = x := by simp [vectorFieldKahanMap_def]

/-- Agreement of `vectorFieldKahanMatrix Q.eval` with `Q.kahanMatrix`. -/
@[simp, grind =] theorem vectorFieldKahanMatrix_quadratic_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Q : QuadraticVectorField ℝ (ι → ℝ)) (h : ℝ) (x : ι → ℝ) :
    vectorFieldKahanMatrix Q.eval h x = Q.kahanMatrix h x := by
  rw [vectorFieldKahanMatrix_def, QuadraticVectorField.kahanMatrix_def,
    jacobianMatrix_quadraticField_eq]

/-- Agreement of `vectorFieldKahanMap Q.eval` with `Q.kahanMap`. -/
@[simp, grind =] theorem vectorFieldKahanMap_quadratic_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) (h : ℝ) (x : ι → ℝ) :
    vectorFieldKahanMap Q.eval h x = Q.kahanMap h x := by
  rw [vectorFieldKahanMap_def, QuadraticVectorField.kahanMap_def,
    vectorFieldKahanMatrix_quadratic_eq]

private theorem continuousAt_vectorFieldKahanMatrix_inv_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    ContinuousAt (fun h : ℝ ↦ (vectorFieldKahanMatrix f h x)⁻¹) 0 := by
  have hcontR : Continuous (fun h : ℝ ↦ vectorFieldKahanMatrix f h x) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [vectorFieldKahanMatrix_apply]
      exact continuous_const.sub ((continuous_id.div_const 2).mul continuous_const)
  have hring : (Ring.inverse : ℝ → ℝ) = Inv.inv := Ring.inverse_eq_inv'
  have hinvR : ContinuousAt Inv.inv (vectorFieldKahanMatrix f 0 x) := by
    rw [vectorFieldKahanMatrix_zero]
    exact continuousAt_matrix_inv (1 : Matrix ι ι ℝ) (hring ▸ continuousAt_inv₀ (by simp))
  exact ContinuousAt.comp (f := fun h : ℝ ↦ vectorFieldKahanMatrix f h x) hinvR hcontR.continuousAt

/-- First-order consistency limit of `vectorFieldKahanMap f` at `h = 0` for any vector field
`f : (ι → ℝ) → (ι → ℝ)`. -/
theorem tendsto_vectorFieldKahanMap_slope_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (vectorFieldKahanMap f h x - x))
      (nhdsWithin 0 {0}ᶜ) (nhds (f x)) := by
  have hcont : ContinuousAt (fun h : ℝ ↦ (vectorFieldKahanMatrix f h x)⁻¹ *ᵥ f x) 0 :=
    (continuous_id.matrix_mulVec continuous_const).continuousAt.comp
      (continuousAt_vectorFieldKahanMatrix_inv_zero f x)
  have hval : (vectorFieldKahanMatrix f 0 x)⁻¹ *ᵥ f x = f x := by simp
  refine ((hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [vectorFieldKahanMap_def, add_sub_cancel_left, inv_smul_smul₀ hh]

/-- Derivative of `h ↦ vectorFieldKahanMap f h x` at `h = 0` equals `f x`. -/
theorem hasDerivAt_vectorFieldKahanMap_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    HasDerivAt (fun h : ℝ ↦ vectorFieldKahanMap f h x) (f x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, vectorFieldKahanMap_zero] using tendsto_vectorFieldKahanMap_slope_zero f x

/-- First-order consistency limit of `Q.kahanMap` at `h = 0` for a quadratic vector field `Q`. -/
theorem tendsto_kahanMap_slope_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) (x : ι → ℝ) :
    Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (Q.kahanMap h x - x))
      (nhdsWithin 0 {0}ᶜ) (nhds (Q.eval x)) := by
  simpa only [vectorFieldKahanMap_quadratic_eq] using
    tendsto_vectorFieldKahanMap_slope_zero Q.eval x

/-- Derivative of `h ↦ Q.kahanMap h x` at `h = 0` equals `Q.eval x`. -/
theorem hasDerivAt_kahanMap_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) (x : ι → ℝ) :
    HasDerivAt (fun h : ℝ ↦ Q.kahanMap h x) (Q.eval x) 0 := by
  simpa only [vectorFieldKahanMap_quadratic_eq] using
    hasDerivAt_vectorFieldKahanMap_zero Q.eval x

private lemma hasDerivAt_id_mul_of_continuousAt {c : ℝ → ℝ} (hc : ContinuousAt c 0) :
    HasDerivAt (fun h : ℝ ↦ h * c h) (c 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); simp [hh]

private lemma hasDerivAt_finset_prod {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℝ → ℝ} {f' : α → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun y ↦ ∏ i ∈ s, f i y) (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    · ext y; rw [Finset.prod_insert ha]; rfl
    · rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1; · ring
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.erase_insert_of_ne (fun (h : a = i) ↦ ha (h ▸ hi)),
        Finset.prod_insert (fun h ↦ ha (Finset.erase_subset i s h))]; ring

/-- First-order determinant expansion: for any matrix family `B : ℝ → Matrix ι ι ℝ` continuous at
`0`, the map `h ↦ (1 + h • B h).det` has derivative `(B 0).trace` at `h = 0`. -/
theorem hasDerivAt_det_one_add_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ℝ → Matrix ι ι ℝ} (hB : ContinuousAt B 0) :
    HasDerivAt (fun h : ℝ ↦ (1 + h • B h).det) (B 0).trace 0 := by
  have hB_entry : ∀ r c : ι, ContinuousAt (fun h : ℝ ↦ B h r c) 0 := fun r c ↦
    (continuous_apply c).continuousAt.comp ((continuous_apply r).continuousAt.comp hB)
  have hperm : ∀ σ : Equiv.Perm ι,
      HasDerivAt (fun h : ℝ ↦ ∏ i : ι, ((1 : Matrix ι ι ℝ) (σ i) i + h * B h (σ i) i))
        (if σ = 1 then (B 0).trace else 0) 0 := fun σ ↦ by
    convert hasDerivAt_finset_prod (s := Finset.univ) (fun i _ ↦
      (hasDerivAt_id_mul_of_continuousAt (hB_entry (σ i) i)).const_add
        ((1 : Matrix ι ι ℝ) (σ i) i)) using 1
    split_ifs with hσ
    · subst hσ; have h1 : (1 : Equiv.Perm ι) = Equiv.refl ι := rfl
      rw [h1]; simp [Matrix.one_apply, Matrix.trace]
    · symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have ⟨j, hj, hne⟩ : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
        by_contra! hall; refine hσ (Equiv.ext fun k ↦ ?_)
        by_cases hki : k = i
        · subst hki; by_contra hsi
          exact hsi (σ.injective (hall (σ k) (Finset.mem_erase.mpr ⟨hsi, Finset.mem_univ _⟩)))
        · exact hall k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
      exact mul_eq_zero_of_left (Finset.prod_eq_zero hj (by simp [Matrix.one_apply_ne hne])) _
  convert HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦
      (hperm σ).const_mul (Equiv.Perm.sign σ : ℝ) using 1
  · ext h; rw [Matrix.det_apply']; exact Finset.sum_congr rfl fun σ _ ↦ by congr 1
  · simp

private lemma continuous_quadraticField_jacobianMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) : Continuous Q.jacobianMatrix := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (Q.quad.flip (Pi.single j 1))
  have h_eq : (fun y ↦ Q.jacobianMatrix y i j) = fun y ↦ Q.lin (Pi.single j 1) i + 2 * L y := by
    ext y; simp [L, QuadraticVectorField.jacobianMatrix_def, LinearMap.toMatrix'_apply]
  rw [h_eq]; exact continuous_const.add (continuous_const.mul L.continuous_of_finiteDimensional)

/-- **General Kahan Divergence Limit**: for any quadratic vector field `Q` on `ι → ℝ` and any
state `x : ι → ℝ`, `(det(∂Φ_h(x) / ∂x) - 1) / h → tr(Q'(x))` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_det_jacobianMatrix_kahanMap_slope_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) (x : ι → ℝ) :
    Filter.Tendsto
      (fun h : ℝ ↦ ((NumericalAnalysis.jacobianMatrix (Q.kahanMap h) x).det - 1) / h)
      (nhdsWithin 0 {0}ᶜ) (nhds (Q.jacobianMatrix x).trace) := by
  have hm : HasDerivAt (fun h : ℝ ↦ (Q.kahanMatrix h x).det)
      (-(1 / 2 : ℝ) * (Q.jacobianMatrix x).trace) 0 := by
    convert hasDerivAt_det_one_add_mul
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ -(1 / 2 : ℝ) • Q.jacobianMatrix x) 0) using 1
    · ext h; congr 1; ext i j; simp [QuadraticVectorField.kahanMatrix_def]; ring
    · rw [Matrix.trace_smul, smul_eq_mul]
  have hn : HasDerivAt (fun h : ℝ ↦ (Q.kahanMatrix (-h) (Q.kahanMap h x)).det)
      ((1 / 2 : ℝ) * (Q.jacobianMatrix x).trace) 0 := by
    convert hasDerivAt_det_one_add_mul
      (((continuous_quadraticField_jacobianMatrix Q).continuousAt.comp
        (hasDerivAt_kahanMap_zero Q x).continuousAt).const_smul (1 / 2 : ℝ)) using 1
    · ext h; congr 1; ext i j; simp [QuadraticVectorField.kahanMatrix_def]; ring
    · simp [Matrix.trace_smul, smul_eq_mul]
  have hm0 : (Q.kahanMatrix 0 x).det ≠ 0 := by simp
  have hq : HasDerivAt
      (fun h : ℝ ↦ (Q.kahanMatrix (-h) (Q.kahanMap h x)).det / (Q.kahanMatrix h x).det)
      (Q.jacobianMatrix x).trace 0 := by
    convert hn.div hm hm0 using 1
    simp only [QuadraticVectorField.kahanMatrix_zero, QuadraticVectorField.kahanMap_zero,
      neg_zero, Matrix.det_one]; ring
  refine (hasDerivAt_iff_tendsto_slope_zero.mp hq).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hm.continuousAt.eventually_ne hm0)] with h hne
  have hdet : IsUnit (Q.kahanMatrix h x).det := Ne.isUnit hne
  have hjac : NumericalAnalysis.jacobianMatrix (Q.kahanMap h) x = Q.kahanMapJacobian h x := by
    rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt (Q.hasFDerivAt_kahanMap h hdet)]
    exact LinearMap.toMatrix'_toLin' (Q.kahanMapJacobian h x)
  have hdet_eq : (NumericalAnalysis.jacobianMatrix (Q.kahanMap h) x).det =
      (Q.kahanMatrix (-h) (Q.kahanMap h x)).det / (Q.kahanMatrix h x).det := by
    rw [hjac, eq_div_iff hne, mul_comm, Q.det_kahanMatrix_mul_det_kahanMapJacobian h hdet]
  simp only [zero_add, QuadraticVectorField.kahanMatrix_zero, QuadraticVectorField.kahanMap_zero,
    neg_zero, Matrix.det_one, div_one, smul_eq_mul, inv_mul_eq_div, hdet_eq]

/-- If the Kahan Jacobian determinant `det(∂Φ_h(x) / ∂x)` factors for small `h ≠ 0` as
`∏ r ∈ s, C r h x` where each cofactor `C r` has infinitesimal slope
`(C r h x - 1) / h → cbar r x` as `h → 0`, then
`∑ r ∈ s, cbar r x = ODE.vectorFieldDiv Q.eval x`. -/
theorem sum_contCofactors_eq_vectorFieldDiv_of_kahan_prod
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticVectorField ℝ (ι → ℝ)) (x : ι → ℝ)
    (s : Finset κ) (C : κ → ℝ → (ι → ℝ) → ℝ) (cbar : κ → (ι → ℝ) → ℝ)
    (hJ_eq : ∀ᶠ h in nhdsWithin 0 {0}ᶜ,
      (NumericalAnalysis.jacobianMatrix (Q.kahanMap h) x).det = ∏ r ∈ s, C r h x)
    (hC : ∀ r ∈ s, Filter.Tendsto (fun h : ℝ ↦ (C r h x - 1) / h)
      (nhdsWithin 0 {0}ᶜ) (nhds (cbar r x))) :
    ∑ r ∈ s, cbar r x = ODE.vectorFieldDiv Q.eval x :=
  ODE.sum_contCofactors_eq_of_prod_tendsto s
    (fun h ↦ (NumericalAnalysis.jacobianMatrix (Q.kahanMap h) x).det)
    (fun r h ↦ C r h x) (fun r ↦ cbar r x) (ODE.vectorFieldDiv Q.eval x)
    hJ_eq (by
      rw [ODE.vectorFieldDiv_apply, jacobianMatrix_quadraticField_eq]
      exact tendsto_det_jacobianMatrix_kahanMap_slope_zero Q x) hC

end GeneralKahanAndDivergence

/-! ### 4. Canonical 3D Benchmark Quadratic Vector Field -/

section ExampleOde

/-- Symmetric quadratic coefficient tensor `a : Fin 3 → Fin 3 → Fin 3 → ℝ` for the 3D benchmark
ODE. -/
@[expose] def exampleA (i j k : Fin 3) : ℝ :=
  match i.1, j.1, k.1 with
  | 0, 0, 2 | 0, 2, 0 | 1, 1, 2 | 1, 2, 1 => 1 / 2 | 2, 2, 2 => 1 | _, _, _ => 0
lemma exampleA_def (i j k : Fin 3) : exampleA i j k = match i.1, j.1, k.1 with
    | 0, 0, 2 | 0, 2, 0 | 1, 1, 2 | 1, 2, 1 => 1 / 2 | 2, 2, 2 => 1 | _, _, _ => 0 := rfl
@[simp, grind =] lemma exampleA_apply (i j k : Fin 3) : exampleA i j k = match i.1, j.1, k.1 with
    | 0, 0, 2 | 0, 2, 0 | 1, 1, 2 | 1, 2, 1 => 1 / 2 | 2, 2, 2 => 1 | _, _, _ => 0 := rfl

/-- Symmetry of `exampleA` in its last two indices. -/
theorem exampleA_symm (i j k : Fin 3) : exampleA i j k = exampleA i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Linear coefficient matrix `b : Fin 3 → Fin 3 → ℝ` for the 3D benchmark ODE. -/
@[expose] def exampleB (i j : Fin 3) : ℝ :=
  match i.1, j.1 with | 0, 0 => -2 | 1, 1 => -1 | 2, 1 => -1 | 2, 2 => -3 | _, _ => 0
lemma exampleB_def (i j : Fin 3) : exampleB i j =
    match i.1, j.1 with | 0, 0 => -2 | 1, 1 => -1 | 2, 1 => -1 | 2, 2 => -3 | _, _ => 0 := rfl
@[simp, grind =] lemma exampleB_apply (i j : Fin 3) : exampleB i j =
    match i.1, j.1 with | 0, 0 => -2 | 1, 1 => -1 | 2, 1 => -1 | 2, 2 => -3 | _, _ => 0 := rfl

/-- Constant drift vector `c : Fin 3 → ℝ` for the 3D benchmark ODE. -/
@[expose] def exampleC (i : Fin 3) : ℝ := match i.1 with | 0 => 2 | _ => 0
lemma exampleC_def (i : Fin 3) : exampleC i = match i.1 with | 0 => 2 | _ => 0 := rfl
@[simp, grind =] lemma exampleC_apply (i : Fin 3) :
    exampleC i = match i.1 with | 0 => 2 | _ => 0 := rfl

/-- Canonical `QuadraticVectorField ℝ (Fin 3 → ℝ)` for the 3D benchmark ODE
`ẋ = 2 - 2x + xz`, `ẏ = -y + yz`, `ż = -y - 3z + z²`. -/
@[expose] def exampleQuadraticField : QuadraticVectorField ℝ (Fin 3 → ℝ) :=
  quadraticFieldOfCoeffs exampleA exampleB exampleC
lemma exampleQuadraticField_def :
    exampleQuadraticField = quadraticFieldOfCoeffs exampleA exampleB exampleC := rfl
@[simp, grind =] lemma exampleQuadraticField_const :
    exampleQuadraticField.const = exampleC := rfl
@[simp, grind =] lemma exampleQuadraticField_lin :
    exampleQuadraticField.lin = Matrix.mulVecLin (exampleB : Matrix (Fin 3) (Fin 3) ℝ) := rfl
@[simp, grind =] lemma exampleQuadraticField_quad_apply (u v : Fin 3 → ℝ) (i : Fin 3) :
    exampleQuadraticField.quad u v i =
      ∑ j : Fin 3, ∑ k : Fin 3, ((exampleA i j k + exampleA i k j) / 2) * u j * v k := rfl

/-- Three-dimensional benchmark quadratic ODE vector field on `Fin 3 → ℝ`:
`ẋ = 2 - 2x + xz`, `ẏ = -y + yz`, `ż = -y - 3z + z²`. -/
@[expose] def exampleOde (u : Fin 3 → ℝ) : Fin 3 → ℝ := exampleQuadraticField.eval u
lemma exampleOde_def (u : Fin 3 → ℝ) : exampleOde u = exampleQuadraticField.eval u := rfl
@[simp, grind =] theorem exampleOde_zero (u : Fin 3 → ℝ) :
    exampleOde u 0 = 2 - 2 * u 0 + u 0 * u 2 := by
  rw [exampleOde_def, exampleQuadraticField_def, quadraticFieldOfCoeffs_eval]
  simp [Fin.sum_univ_three]; ring
@[simp, grind =] theorem exampleOde_one (u : Fin 3 → ℝ) :
    exampleOde u 1 = -u 1 + u 1 * u 2 := by
  rw [exampleOde_def, exampleQuadraticField_def, quadraticFieldOfCoeffs_eval]
  simp [Fin.sum_univ_three]; ring
@[simp, grind =] theorem exampleOde_two (u : Fin 3 → ℝ) :
    exampleOde u 2 = -u 1 - 3 * u 2 + u 2 ^ 2 := by
  rw [exampleOde_def, exampleQuadraticField_def, quadraticFieldOfCoeffs_eval]
  simp [Fin.sum_univ_three]; ring

/-- Polynomial tuple on `Fin 3` representing the 3D benchmark ODE. -/
@[expose] def examplePolyField : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![2 - 2 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 2,
    -MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2,
    -MvPolynomial.X 1 - 3 * MvPolynomial.X 2 + MvPolynomial.X 2 ^ 2]
lemma examplePolyField_def : examplePolyField =
    ![2 - 2 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 2,
      -MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2,
      -MvPolynomial.X 1 - 3 * MvPolynomial.X 2 + MvPolynomial.X 2 ^ 2] := rfl
@[simp, grind =] lemma examplePolyField_zero :
    examplePolyField 0 = 2 - 2 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 2 := rfl
@[simp, grind =] lemma examplePolyField_one :
    examplePolyField 1 = -MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 := rfl
@[simp, grind =] lemma examplePolyField_two :
    examplePolyField 2 = -MvPolynomial.X 1 - 3 * MvPolynomial.X 2 + MvPolynomial.X 2 ^ 2 := rfl

/-- Agreement of `exampleOde` with `polyVectorField examplePolyField`. -/
theorem exampleOde_eq_polyVectorField : exampleOde = polyVectorField examplePolyField := by
  ext u i; fin_cases i <;> simp

/-- Smoothness (`ContDiff ℝ ⊤`) of `exampleOde`. -/
theorem contDiff_exampleOde : ContDiff ℝ ⊤ exampleOde :=
  exampleOde_eq_polyVectorField ▸ contDiff_polyVectorField examplePolyField

/-- Global differentiability of `exampleOde`. -/
theorem differentiable_exampleOde : Differentiable ℝ exampleOde :=
  exampleOde_eq_polyVectorField ▸ differentiable_polyVectorField examplePolyField

/-- Explicit `3 × 3` coordinate Jacobian matrix of `exampleOde` at `u : Fin 3 → ℝ`. -/
theorem jacobianMatrix_exampleOde (u : Fin 3 → ℝ) :
    NumericalAnalysis.jacobianMatrix exampleOde u =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => -2 + u 2 | 0, 2 => u 0
        | 1, 1 => -1 + u 2 | 1, 2 => u 1
        | 2, 1 => -1 | 2, 2 => -3 + 2 * u 2 | _, _ => 0 := by
  rw [exampleOde_eq_polyVectorField]; ext i j; rw [jacobianMatrix_polyVectorField_apply]
  have h2 : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := rfl
  have h3 : (3 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 3 := rfl
  fin_cases i <;> fin_cases j <;>
    simp [examplePolyField_zero, examplePolyField_one, examplePolyField_two, h2, h3]

/-- Explicit `3 × 3` coordinate Jacobian matrix of `exampleQuadraticField` at `u : Fin 3 → ℝ`. -/
theorem exampleQuadraticField_jacobianMatrix_eq (u : Fin 3 → ℝ) :
    exampleQuadraticField.jacobianMatrix u =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => -2 + u 2 | 0, 2 => u 0
        | 1, 1 => -1 + u 2 | 1, 2 => u 1
        | 2, 1 => -1 | 2, 2 => -3 + 2 * u 2 | _, _ => 0 := by
  rw [← jacobianMatrix_quadraticField_eq exampleQuadraticField u]; exact jacobianMatrix_exampleOde u

end ExampleOde

end

end Papers.arxiv_2104_05951
