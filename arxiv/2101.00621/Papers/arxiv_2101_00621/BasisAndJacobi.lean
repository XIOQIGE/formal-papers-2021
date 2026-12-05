module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sikun Xu, Ruoyi Ma, Daniel K. Molzahn,
   Hassan Hijazi, Cédric Josz, "Verifying Global Optimality of Candidate Solutions to Polynomial
   Optimization Problems using a Determinant Relaxation Hierarchy", arXiv:2101.00621,
   https://arxiv.org/abs/2101.00621. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Papers.arxiv_2101_00621.Defs
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Basis Expansions, Principal Comatrices, and Jacobi Derivative Formulas

This module formalizes the basis expansions and Jacobi determinant differentiation formulas in
Section II of Xu, Ma, Molzahn, Hijazi, and Josz, *Verifying Global Optimality of Candidate
Solutions to Polynomial Optimization Problems using a Determinant Relaxation Hierarchy*
(`arXiv:2101.00621v1`) under standard Lean axioms:

1. **Linear basis expansions**: `momentBasisMatrix` (`B_α`), `localizingBasisMatrix` (`C_{i, α}`),
   `lasserreMomentMatrix_eq_sum_basis`, `lasserreLocalizingMatrix_eq_sum_basis`, and the
   univariate truncation counterexample `not_exists_localizing_basis_truncated_univariate`.
2. **Principal submatrices, comatrices, and Jacobi derivatives**: `principalSubmatrix`,
   `principalComatrix`, `trace_principalComatrix_mul_self_of_isSymm`,
   `fderiv_principalMinor_lasserreMomentMatrix_single`, and
   `fderiv_principalMinor_lasserreLocalizingMatrix_single`.

## Main declarations

- `Papers.«arxiv-2101.00621».momentBasisMatrix`,
  `Papers.«arxiv-2101.00621».lasserreMomentMatrix_eq_sum_basis`,
  `Papers.«arxiv-2101.00621».localizingBasisMatrix`,
  `Papers.«arxiv-2101.00621».lasserreLocalizingMatrix_eq_sum_basis`,
  `Papers.«arxiv-2101.00621».not_exists_localizing_basis_truncated_univariate`.
- `Papers.«arxiv-2101.00621».principalSubmatrix`,
  `Papers.«arxiv-2101.00621».principalComatrix`,
  `Papers.«arxiv-2101.00621».trace_principalComatrix_mul_self_of_isSymm`,
  `Papers.«arxiv-2101.00621».fderiv_principalMinor_lasserreMomentMatrix_single`,
  `Papers.«arxiv-2101.00621».fderiv_principalMinor_lasserreLocalizingMatrix_single`.

## Source correspondence

- Section II (`\nabla \det(M) = \mathrm{co}(M)`, eqs. (7)–(8), Footnote 2):
  `momentBasisMatrix`, `lasserreMomentMatrix_eq_sum_basis`, `localizingBasisMatrix`,
  `lasserreLocalizingMatrix_eq_sum_basis`, `principalSubmatrix`, `principalComatrix`,
  `fderiv_principalMinor_lasserreMomentMatrix_apply`,
  `fderiv_principalMinor_lasserreMomentMatrix_single`,
  `fderiv_principalMinor_lasserreLocalizingMatrix_apply`,
  `fderiv_principalMinor_lasserreLocalizingMatrix_single`.

## Formalization Notes

- In Section II, equation (8) writes `M_{d - k_i}(g_i y) = ∑_{|α| ≤ 2(d - k_i)} C_{i,α} y_α`,
  whereas the entries `∑_γ g_{i,γ} y_{α + β + γ}` (`|α|, |β| ≤ d - k_i`) depend on moments up to
  degree `2(d - k_i) + deg(g_i) ≤ 2d`. Theorem `lasserreLocalizingMatrix_eq_sum_basis` proves the
  exact expansion over `|α| ≤ 2d`, and `not_exists_localizing_basis_truncated_univariate` exhibits
  a counterexample to the `|α| ≤ 2(d - k_i)` bound on the Section III-A univariate benchmark.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2101_00621

section BasisAndJacobi

variable {n m d : ℕ}

/-- Symmetric moment basis matrix `B_α` of order `d`, with `(β, γ)`-entry `[β + γ = α]`. -/
noncomputable def momentBasisMatrix (n d : ℕ) (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℝ :=
  Matrix.of fun β γ ↦ if β.1 + γ.1 = α.1 then 1 else 0

theorem momentBasisMatrix_def (n d : ℕ) (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    momentBasisMatrix n d α = Matrix.of fun β γ ↦ if β.1 + γ.1 = α.1 then 1 else 0 := rfl

@[simp, grind =]
theorem momentBasisMatrix_apply (n d : ℕ) (α : BoundedDegreeIndex (Fin n) (2 * d))
    (β γ : BoundedDegreeIndex (Fin n) d) :
    momentBasisMatrix n d α β γ = if β.1 + γ.1 = α.1 then 1 else 0 := rfl

theorem momentBasisMatrix_isSymm (n d : ℕ) (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    (momentBasisMatrix n d α).IsSymm := by
  ext β γ; simp only [Matrix.transpose_apply, momentBasisMatrix_apply, add_comm γ.1 β.1]

/-- Exact linear basis expansion `M_d(y) = ∑_{|α| ≤ 2d} y_α B_α`. -/
theorem lasserreMomentMatrix_eq_sum_basis (y : MomentVec n d) :
    lasserreMomentMatrix y =
      ∑ α : BoundedDegreeIndex (Fin n) (2 * d), y α • momentBasisMatrix n d α := by
  ext β γ
  rw [lasserreMomentMatrix_def, momentMatrix_apply, truncatedRieszMap_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [coeff_monomial, Matrix.smul_apply, momentBasisMatrix_apply, smul_eq_mul, mul_comm]

/-- Symmetric localizing basis matrix `C_{i, α}` of order `d`. -/
noncomputable def localizingBasisMatrix (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    Matrix (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))
      (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) ℝ :=
  Matrix.of fun β γ ↦ if β.1 + γ.1 ≤ α.1 then (P.con i).coeff (α.1 - (β.1 + γ.1)) else 0

theorem localizingBasisMatrix_def (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    localizingBasisMatrix P d i α =
      Matrix.of fun β γ ↦
        if β.1 + γ.1 ≤ α.1 then (P.con i).coeff (α.1 - (β.1 + γ.1)) else 0 := rfl

@[simp, grind =]
theorem localizingBasisMatrix_apply (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (α : BoundedDegreeIndex (Fin n) (2 * d))
    (β γ : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) :
    localizingBasisMatrix P d i α β γ =
      if β.1 + γ.1 ≤ α.1 then (P.con i).coeff (α.1 - (β.1 + γ.1)) else 0 := rfl

theorem localizingBasisMatrix_isSymm (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    (localizingBasisMatrix P d i α).IsSymm := by
  ext β γ; simp only [Matrix.transpose_apply, localizingBasisMatrix_apply, add_comm γ.1 β.1]

/-- Exact linear basis expansion `M_{d - k_i}(g_i y) = ∑_{|α| ≤ 2d} y_α C_{i, α}`. -/
theorem lasserreLocalizingMatrix_eq_sum_basis (P : PolyOptProblem n m) (d : ℕ) (i : Fin m)
    (y : MomentVec n d) :
    lasserreLocalizingMatrix P d i y =
      ∑ α : BoundedDegreeIndex (Fin n) (2 * d), y α • localizingBasisMatrix P d i α := by
  ext β γ
  rw [lasserreLocalizingMatrix_apply, truncatedRieszMap_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [coeff_mul_monomial', mul_one, Matrix.smul_apply, localizingBasisMatrix_apply, smul_eq_mul,
      mul_comm]

private lemma totalDegree_sub_le_aux {σ : Type*} {p q : MvPolynomial σ ℝ} {D : ℕ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) : (p - q).totalDegree ≤ D := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
  exact (show (-q).totalDegree ≤ q.totalDegree by
    rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q).trans hq

/-- **Counterexample to Degree-`2(d - k_i)` Truncation in Equation (8)**: on the Section III-A
univariate constraint `g_1(x) = -x^2 + 5` at order `d = 2` (`k_1 = 1`, `2(d - k_1) = 2`),
`M_{d - k_1}(g_1 y)` is not a linear combination of moments `(y_α)_{|α| ≤ 2(d - k_1)}` alone. -/
theorem not_exists_localizing_basis_truncated_univariate :
    let P : PolyOptProblem 1 1 := ⟨0, fun _ ↦ -(X 0 ^ 2) + C 5⟩
    let k₁ := polyHalfDegree (P.con 0)
    ¬ ∃ Cmat : BoundedDegreeIndex (Fin 1) (2 * (2 - k₁)) →
          Matrix (BoundedDegreeIndex (Fin 1) (2 - k₁)) (BoundedDegreeIndex (Fin 1) (2 - k₁)) ℝ,
        ∀ y : MomentVec 1 2,
          lasserreLocalizingMatrix P 2 0 y =
            ∑ α : BoundedDegreeIndex (Fin 1) (2 * (2 - k₁)),
              y ⟨α.1, α.2.trans (by omega)⟩ • Cmat α := by
  intro P k₁ ⟨Cmat, hC⟩
  have hcon : P.con 0 = C 5 - X 0 ^ 2 := by dsimp only [P]; ring
  have hcoeff : (P.con 0).coeff (Finsupp.single 0 2) = -1 := by
    rw [hcon, coeff_sub, coeff_C, X_pow_eq_monomial, coeff_monomial]
    have h0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
      simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
    simp [h0]
  have hk₁ : k₁ = 1 := by
    have hle : (P.con 0).totalDegree ≤ 2 := by
      rw [hcon]
      exact totalDegree_sub_le_aux (by simp) ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))
    have hge : 2 ≤ (P.con 0).totalDegree := by
      simpa using MvPolynomial.le_totalDegree
        (mem_support_iff.mpr (by rw [hcoeff]; norm_num) : Finsupp.single 0 2 ∈ (P.con 0).support)
    dsimp only [k₁]; rw [polyHalfDegree_def, le_antisymm hle hge]
  let α₄ : BoundedDegreeIndex (Fin 1) (2 * 2) := ⟨Finsupp.single 0 4, by simp⟩
  let y : MomentVec 1 2 := Pi.single α₄ 1
  have hy_rhs : (∑ α : BoundedDegreeIndex (Fin 1) (2 * (2 - k₁)),
      y ⟨α.1, α.2.trans (by omega)⟩ • Cmat α) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by
      have hne : (⟨α.1, α.2.trans (by omega)⟩ : BoundedDegreeIndex (Fin 1) 4) ≠ α₄ := fun heq ↦ by
        have hdeg := α.2
        have hval : α.1.degree = 4 := by
          simpa [α₄] using congrArg (fun z : BoundedDegreeIndex (Fin 1) 4 ↦ z.1.degree) heq
        omega
      simp [y, Pi.single_eq_of_ne hne]
  let β₁ : BoundedDegreeIndex (Fin 1) (2 - k₁) := ⟨Finsupp.single 0 1, by simp [hk₁]⟩
  have hlhs : lasserreLocalizingMatrix P 2 0 y β₁ β₁ = -1 := by
    rw [lasserreLocalizingMatrix_eq_sum_basis, Matrix.sum_apply, Finset.sum_eq_single α₄]
    · simp only [y, Pi.single_eq_same, Matrix.smul_apply, one_smul, localizingBasisMatrix_apply]
      have hle : β₁.1 + β₁.1 ≤ α₄.1 := fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp [β₁, α₄]
      have hsub : α₄.1 - (β₁.1 + β₁.1) = Finsupp.single 0 2 := Finsupp.ext fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp [β₁, α₄]
      rw [ite_eq_left hle, hsub, hcoeff]
    · intro α _ hne; simp [y, Pi.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ α₄))
  have hEq := congrFun (congrFun (hC y) β₁) β₁
  rw [hy_rhs, Matrix.zero_apply, hlhs] at hEq; norm_num at hEq

/-- Principal submatrix `M_I` restricting rows and columns of `M` to `I : Finset ι`. -/
def principalSubmatrix {ι R : Type*} (M : Matrix ι ι R) (I : Finset ι) : Matrix I I R :=
  M.submatrix Subtype.val Subtype.val

theorem principalSubmatrix_def {ι R : Type*} (M : Matrix ι ι R) (I : Finset ι) :
    principalSubmatrix M I = M.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem principalSubmatrix_apply {ι R : Type*} (M : Matrix ι ι R) (I : Finset ι) (a b : I) :
    principalSubmatrix M I a b = M a.1 b.1 := rfl

@[simp, grind =]
theorem det_principalSubmatrix_eq_principalMinor {ι R : Type*} [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (I : Finset ι) :
    (principalSubmatrix M I).det = M.principalMinor I :=
  (Matrix.principalMinor_def M I).symm

theorem principalSubmatrix_sum {κ ι R : Type*} [AddCommMonoid R] (s : Finset κ)
    (A : κ → Matrix ι ι R) (I : Finset ι) :
    principalSubmatrix (∑ k ∈ s, A k) I = ∑ k ∈ s, principalSubmatrix (A k) I := by
  ext a b; simp [Matrix.sum_apply]

/-- Principal comatrix `\mathrm{co}_I(M) := (M_I).cofactor` of `M` on `I`. -/
def principalComatrix {ι R : Type*} [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (I : Finset ι) : Matrix I I R :=
  (principalSubmatrix M I).cofactor

theorem principalComatrix_def {ι R : Type*} [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (I : Finset ι) :
    principalComatrix M I = (principalSubmatrix M I).cofactor := rfl

/-- For symmetric `M`, `principalComatrix M I = (principalSubmatrix M I).adjugate`. -/
theorem principalComatrix_eq_adjugate_of_isSymm {ι R : Type*} [DecidableEq ι] [CommRing R]
    {M : Matrix ι ι R} (hM : M.IsSymm) (I : Finset ι) :
    principalComatrix M I = (principalSubmatrix M I).adjugate :=
  Matrix.cofactor_eq_adjugate_of_isSymm (hM.submatrix Subtype.val)

/-- Euler homogeneity trace identity `trace(co_I(M) M_I) = |I| det_I(M)` for symmetric `M`. -/
theorem trace_principalComatrix_mul_self_of_isSymm {ι R : Type*} [DecidableEq ι] [CommRing R]
    {M : Matrix ι ι R} (hM : M.IsSymm) (I : Finset ι) :
    (principalComatrix M I * principalSubmatrix M I).trace = I.card * M.principalMinor I := by
  rw [principalComatrix_eq_adjugate_of_isSymm hM, Matrix.adjugate_mul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_coe, smul_eq_mul, mul_comm,
    det_principalSubmatrix_eq_principalMinor]

private lemma differentiable_principalMinor_of_basis {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (M : (ι → ℝ) → Matrix κ κ ℝ) (B : ι → Matrix κ κ ℝ)
    (hsum : ∀ z : ι → ℝ, M z = ∑ α : ι, z α • B α) (I : Finset κ) :
    Differentiable ℝ (fun z : ι → ℝ ↦ (M z).principalMinor I) := by
  let Φ : (ι → ℝ) →L[ℝ] Matrix I I ℝ :=
    ∑ α : ι, ((ContinuousLinearMap.id ℝ ℝ).smulRight (principalSubmatrix (B α) I)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) α)
  have hfun : (fun z : ι → ℝ ↦ (M z).principalMinor I) = fun z ↦ (Φ z).det := by
    funext z; rw [← det_principalSubmatrix_eq_principalMinor, hsum z, principalSubmatrix_sum]
    simp [Φ]; rfl
  rw [hfun]; exact fun y ↦ (Matrix.differentiable_det (Φ y)).comp y Φ.differentiableAt

private lemma fderiv_principalMinor_of_basis {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {M : (ι → ℝ) → Matrix κ κ ℝ} (hM : ∀ z, (M z).IsSymm) (B : ι → Matrix κ κ ℝ)
    (hsum : ∀ z : ι → ℝ, M z = ∑ α : ι, z α • B α) (I : Finset κ) (y h : ι → ℝ) :
    fderiv ℝ (fun z : ι → ℝ ↦ (M z).principalMinor I) y h =
      ∑ α : ι, (principalComatrix (M y) I * principalSubmatrix (B α) I).trace * h α := by
  let Φ : (ι → ℝ) →L[ℝ] Matrix I I ℝ :=
    ∑ α : ι, ((ContinuousLinearMap.id ℝ ℝ).smulRight (principalSubmatrix (B α) I)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) α)
  have hΦ : ∀ z : ι → ℝ, Φ z = ∑ α : ι, z α • principalSubmatrix (B α) I := fun z ↦ by simp [Φ]
  have hfun : (fun z : ι → ℝ ↦ (M z).principalMinor I) = Matrix.det ∘ Φ := by
    funext z; simp only [Function.comp_apply, ← det_principalSubmatrix_eq_principalMinor, hsum z,
      principalSubmatrix_sum, hΦ]; rfl
  have hcomp := ((Matrix.differentiable_det (Φ y)).hasFDerivAt.comp y Φ.hasFDerivAt).fderiv
  rw [hfun, hcomp]; change (fderiv ℝ Matrix.det (Φ y)) (Φ h) = _
  have hMy : Φ y = principalSubmatrix (M y) I := by rw [hΦ y, hsum y, principalSubmatrix_sum]; rfl
  rw [hMy, hΦ h, Matrix.fderiv_det_apply_adjugate,
    ← principalComatrix_eq_adjugate_of_isSymm (hM y) I, Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Differentiability of `y ↦ (lasserreMomentMatrix y).principalMinor I`. -/
theorem differentiable_principalMinor_lasserreMomentMatrix
    (I : Finset (BoundedDegreeIndex (Fin n) d)) :
    Differentiable ℝ (fun y : MomentVec n d ↦ (lasserreMomentMatrix y).principalMinor I) :=
  differentiable_principalMinor_of_basis lasserreMomentMatrix (momentBasisMatrix n d)
    lasserreMomentMatrix_eq_sum_basis I

/-- **Jacobi Directional Derivative of Moment Principal Minors** (Footnote 2). -/
theorem fderiv_principalMinor_lasserreMomentMatrix_apply
    (I : Finset (BoundedDegreeIndex (Fin n) d)) (y h : MomentVec n d) :
    fderiv ℝ (fun z : MomentVec n d ↦ (lasserreMomentMatrix z).principalMinor I) y h =
      ∑ α : BoundedDegreeIndex (Fin n) (2 * d),
        (principalComatrix (lasserreMomentMatrix y) I *
          principalSubmatrix (momentBasisMatrix n d α) I).trace * h α :=
  fderiv_principalMinor_of_basis lasserreMomentMatrix_isSymm (momentBasisMatrix n d)
    lasserreMomentMatrix_eq_sum_basis I y h

/-- **Jacobi Coordinate Derivative of Moment Principal Minors**. -/
theorem fderiv_principalMinor_lasserreMomentMatrix_single
    (I : Finset (BoundedDegreeIndex (Fin n) d)) (y : MomentVec n d)
    (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    fderiv ℝ (fun z : MomentVec n d ↦ (lasserreMomentMatrix z).principalMinor I) y
        (Pi.single α 1) =
      (principalComatrix (lasserreMomentMatrix y) I *
        principalSubmatrix (momentBasisMatrix n d α) I).trace := by
  classical rw [fderiv_principalMinor_lasserreMomentMatrix_apply]; simp [Pi.single_apply]

/-- Differentiability of `y ↦ (lasserreLocalizingMatrix P d i y).principalMinor J`. -/
theorem differentiable_principalMinor_lasserreLocalizingMatrix (P : PolyOptProblem n m) (d : ℕ)
    (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))) :
    Differentiable ℝ (fun y : MomentVec n d ↦ (lasserreLocalizingMatrix P d i y).principalMinor J)
    :=
  differentiable_principalMinor_of_basis (lasserreLocalizingMatrix P d i)
    (localizingBasisMatrix P d i) (lasserreLocalizingMatrix_eq_sum_basis P d i) J

/-- **Jacobi Directional Derivative of Localizing Principal Minors**. -/
theorem fderiv_principalMinor_lasserreLocalizingMatrix_apply (P : PolyOptProblem n m) (d : ℕ)
    (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))))
    (y h : MomentVec n d) :
    fderiv ℝ (fun z : MomentVec n d ↦ (lasserreLocalizingMatrix P d i z).principalMinor J) y h =
      ∑ α : BoundedDegreeIndex (Fin n) (2 * d),
        (principalComatrix (lasserreLocalizingMatrix P d i y) J *
          principalSubmatrix (localizingBasisMatrix P d i α) J).trace * h α :=
  fderiv_principalMinor_of_basis (lasserreLocalizingMatrix_isSymm P d i)
    (localizingBasisMatrix P d i) (lasserreLocalizingMatrix_eq_sum_basis P d i) J y h

/-- **Jacobi Coordinate Derivative of Localizing Principal Minors**. -/
theorem fderiv_principalMinor_lasserreLocalizingMatrix_single (P : PolyOptProblem n m) (d : ℕ)
    (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))))
    (y : MomentVec n d) (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    fderiv ℝ (fun z : MomentVec n d ↦ (lasserreLocalizingMatrix P d i z).principalMinor J) y
        (Pi.single α 1) =
      (principalComatrix (lasserreLocalizingMatrix P d i y) J *
        principalSubmatrix (localizingBasisMatrix P d i α) J).trace := by
  classical rw [fderiv_principalMinor_lasserreLocalizingMatrix_apply]; simp [Pi.single_apply]

end BasisAndJacobi

end Papers.arxiv_2101_00621
