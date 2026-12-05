module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2107_08081.HilbertSchmidt
public import TauCeti.RepresentationTheory.SymmetricAlgebra.ProductOfDegrees
import PaperLib.Analysis.MvPolynomial.FischerInner.Discriminant
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RepresentationTheory.Dual

/-!
# Gradients, Jacobian Determinants, Root Divisibility, and Weyl Group Degrees (§2.7–§2.8)

This file formalizes §2.7 (*L'héritage d'Ilyushechkin*) and §2.8 (*Compléments*) of Mustapha Raïs,
*Discriminants et Sommes de carrés* (arXiv:2107.08081v1). All proofs use only standard Lean axioms.

Given a finite-dimensional real inner product space `P` with an orthogonal `K`-representation `ρ`
and homogeneous `K`-invariant polynomials `p₁, …, pₗ : P → ℝ` of degrees `m₁ + 1, …, mₗ + 1`, we
show that the gradients `∇pⱼ` are homogeneous `K`-covariants of degree `mⱼ`, form the exterior
covariant `F(x) = ∇p₁(x) ∧ ⋯ ∧ ∇pₗ(x) ∈ ⋀[ℝ]^l P` and the `K`-invariant sum-of-squares polynomial
`φ(x) = ‖F(x)‖²`, and prove that `φ(x) = det (⟨∇pᵢ(x), ∇pⱼ(x)⟩)` everywhere on `P`.

Restricting to a subspace `A ≤ P` (a Cartan subspace `𝔞`), we define the normalizer subgroup
`normalizerSubgroup ρ A`, the Weyl group `weylGroup ρ A ≤ (A ≃ₗᵢ[ℝ] A)` and its linear
representation `weylRep ρ A`, prove gradient tangency `∇pⱼ(x) ∈ A` and `∇qⱼ(x) = ∇pⱼ(x)` from
dense orthogonality to `Aᗮ`, express `F(x) = J(x) • (e₁ ∧ ⋯ ∧ eₗ)` and `φ(x) = J(x)²` via the
Jacobian determinant `J = jacDet e q`, establish `W`-semi-invariance `J(w x) = (det w) J(x)`,
vanishing along reflection hyperplanes, polynomial divisibility of `jacPoly e Q` by every root
linear form `L_λ` and by their product `∏_{λ ∈ Δ₊} L_λ`, and equality up to a nonzero scalar when
`∑ (dⱼ - 1) = |Δ₊|`. Using `TauCeti.RepresentationTheory.SymmetricAlgebra.ProductOfDegrees`, we
also establish `|W| = ∏ dⱼ` and `#{reflections in W} = ∑ (dⱼ - 1)`, together with a concrete
two-dimensional `S₂` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `hasGradientAt_comp_linearIsometryEquiv`, `gradient_comp_linearIsometryEquiv`,
  `hasGradientAt_mvPolynomial_eval`, `gradient_mvPolynomial_eval`,
  `isHomogeneousPolynomialMap_gradient`, `isHomogeneousCovariant_gradient`: gradients of orthogonal
  invariants and homogeneous polynomials.
* `gradWedge`, `gradWedgeNormSq`, `gradGramMatrix`, `gradWedgeNormSq_eq_det_gradGramMatrix`,
  `isHomogeneousCovariant_gradWedge`, `gradWedgeNormSq_invariant`,
  `exists_sum_sq_homogeneous_mvPolynomial_gradWedgeNormSq`, `gradWedge_ne_zero_iff`: the wedge
  covariant `F = ∇p₁ ∧ ⋯ ∧ ∇pₗ`, its squared norm `φ = ‖F‖²`, and Gram-determinant identity.
* `normalizerSubgroup`, `weylAction`, `weylGroup`, `weylRep`, `gradient_mem_of_dense_orth`,
  `gradient_restrict_eq_of_dense_orth`, `gradWedge_eq_map_subtype_of_mem`,
  `gradWedgeNormSq_restrict_eq_of_mem`: Cartan-subspace restriction, normalizer, Weyl group, and
  gradient tangency.
* `jacMatrix`, `jacDet`, `gradWedge_eq_jacDet_smul`, `gradWedgeNormSq_eq_jacDet_sq`,
  `jacDet_ne_zero_iff`, `jacDet_comp_linearIsometryEquiv`, `jacDet_eq_zero_of_reflection`:
  Jacobian determinant, semi-invariance, and vanishing on reflection mirrors.
* `jacPoly`, `linearFormPoly`, `eval_jacPoly`, `isHomogeneous_jacPoly`,
  `linearFormPoly_dvd_jacPoly`, `prod_linearFormPoly_dvd_jacPoly`,
  `exists_const_mul_prod_of_card_eq_deg`: polynomial Jacobian, homogeneity, root divisibility,
  and factorization up to a nonzero constant.
* `weylGroup_card_eq_prod_degrees`, `weylGroup_card_reflections_eq_sum_degrees_sub_one`: Weyl
  group order and reflection count from basic invariant degrees.
* `swapIsometry`, `s2WeylGroup`, `s2BasicInvariants`, `s2WeylGroup_card`,
  `s2WeylGroup_card_reflections`, `s2_jacDet_eq`, `s2_gradWedgeNormSq_eq`: concrete `S₂` witness
  on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `\subsection{L'héritage d'Ilyushechkin}` (lines 1325–1422):
  `gradient_comp_linearIsometryEquiv`, `isHomogeneousCovariant_gradient`, `gradWedge`,
  `isHomogeneousCovariant_gradWedge`, `gradWedgeNormSq`, `gradWedgeNormSq_invariant`,
  `exists_sum_sq_homogeneous_mvPolynomial_gradWedgeNormSq`, `normalizerSubgroup`, `weylGroup`,
  `gradient_mem_of_dense_orth`, `gradWedge_eq_map_subtype_of_mem`, `jacMatrix`, `jacDet`,
  `gradWedge_eq_jacDet_smul`, `gradWedgeNormSq_eq_jacDet_sq`,
  `gradWedgeNormSq_eq_det_gradGramMatrix`.
* `\subsection{Compléments}` (lines 1423–1458):
  `weylGroup_card_eq_prod_degrees`, `weylGroup_card_reflections_eq_sum_degrees_sub_one`,
  `jacDet_comp_linearIsometryEquiv`, `gradWedge_ne_zero_iff`, `jacDet_ne_zero_iff`,
  `jacDet_eq_zero_of_reflection`, `linearFormPoly_dvd_jacPoly`, `prod_linearFormPoly_dvd_jacPoly`,
  `exists_const_mul_prod_of_card_eq_deg`.
-/

public section

namespace Papers.arxiv_2107_08081

open Matrix Module Set
open scoped RealInnerProductSpace Finset

/-! ### Gradients of polynomial and `K`-invariant functions (§2.7) -/

section Gradients

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- Chain rule for gradients under a linear isometry equivalence: if `f` has gradient `v` at
`g x`, then `f ∘ g` has gradient `g.symm v` at `x`. -/
theorem hasGradientAt_comp_linearIsometryEquiv (g : P ≃ₗᵢ[ℝ] P) {f : P → ℝ} {v x : P}
    (hf : HasGradientAt f v (g x)) :
    HasGradientAt (fun y ↦ f (g y)) (g.symm v) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have hcomp := hf.comp x g.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  dsimp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  change ⟪v, g y⟫ = ⟪g.symm v, y⟫
  rw [← g.inner_map_map (g.symm v) y, g.apply_symm_apply]

/-- Gradient equivariance for an invariant differentiable function: if `f (g y) = f y` for all
`y`, then `gradient f (g x) = g (gradient f x)`. -/
theorem gradient_comp_linearIsometryEquiv (g : P ≃ₗᵢ[ℝ] P) {f : P → ℝ} {x : P}
    (hdiff : DifferentiableAt ℝ f (g x)) (hinv : ∀ y, f (g y) = f y) :
    gradient f (g x) = g (gradient f x) := by
  have hg : HasGradientAt (fun y ↦ f (g y)) (g.symm (gradient f (g x))) x :=
    hasGradientAt_comp_linearIsometryEquiv g hdiff.hasGradientAt
  have hfeq : (fun y ↦ f (g y)) = f := funext hinv
  rw [hfeq] at hg
  have hgrad := hg.gradient
  calc gradient f (g x) = g (g.symm (gradient f (g x))) := (g.apply_symm_apply _).symm
    _ = g (gradient f x) := by rw [← hgrad]

/-- The gradient of a multivariate polynomial evaluated in an orthonormal basis `b` is the sum of
its evaluated partial derivatives times the basis vectors. -/
theorem hasGradientAt_mvPolynomial_eval {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ P) (Q : MvPolynomial ι ℝ) (x : P) :
    HasGradientAt (fun y : P ↦ MvPolynomial.eval (b.repr y) Q)
      (∑ i : ι, MvPolynomial.eval (b.repr x) (MvPolynomial.pderiv i Q) • b i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : P →L[ℝ] (ι → ℝ) :=
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap.comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp := (Q.hasFDerivAt_eval (L x)).comp x L.hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, sum_inner, real_inner_smul_left, L,
    ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.repr_apply_apply]

/-- Explicit formula for the gradient of a multivariate polynomial in an orthonormal basis `b`. -/
theorem gradient_mvPolynomial_eval {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ P) (Q : MvPolynomial ι ℝ) (x : P) :
    gradient (fun y : P ↦ MvPolynomial.eval (b.repr y) Q) x =
      ∑ i : ι, MvPolynomial.eval (b.repr x) (MvPolynomial.pderiv i Q) • b i :=
  (hasGradientAt_mvPolynomial_eval b Q x).gradient

/-- Evaluation of a multivariate polynomial in an orthonormal basis is differentiable everywhere. -/
theorem differentiable_mvPolynomial_eval {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ P) (Q : MvPolynomial ι ℝ) :
    Differentiable ℝ (fun y : P ↦ MvPolynomial.eval (b.repr y) Q) :=
  fun x ↦ (hasGradientAt_mvPolynomial_eval b Q x).differentiableAt

/-- The gradient of a homogeneous polynomial function of degree `m + 1` is a homogeneous polynomial
map of degree `m`. -/
theorem isHomogeneousPolynomialMap_gradient {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ P) {m : ℕ} {f : P → ℝ} (Q : MvPolynomial ι ℝ)
    (hQ : Q.IsHomogeneous (m + 1)) (hf : ∀ x, f x = MvPolynomial.eval (b.repr x) Q) :
    IsHomogeneousPolynomialMap P P m (gradient f) := by
  have hfeq : f = fun x ↦ MvPolynomial.eval (b.repr x) Q := funext hf
  refine isHomogeneousPolynomialMap_of_basis b.toBasis b.toBasis fun i ↦ ?_
  refine ⟨MvPolynomial.pderiv i Q, ?_, fun x ↦ ?_⟩
  · simpa using hQ.pderiv (i := i)
  · classical
    have hcoord_eq : ⇑(b.toBasis.repr x) = (b.repr x).ofLp := by
      ext k; exact OrthonormalBasis.coe_toBasis_repr_apply b x k
    rw [hcoord_eq, hfeq, gradient_mvPolynomial_eval b Q x,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply, inner_sum]
    simp [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]

/-- The gradient of a `K`-invariant homogeneous polynomial of degree `m + 1` is a homogeneous
polynomial `K`-covariant of degree `m`. -/
theorem isHomogeneousCovariant_gradient {K ι : Type*} [Group K] [Fintype ι]
    (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (b : OrthonormalBasis ι ℝ P) {m : ℕ} {f : P → ℝ}
    (Q : MvPolynomial ι ℝ) (hQ : Q.IsHomogeneous (m + 1))
    (hf : ∀ x, f x = MvPolynomial.eval (b.repr x) Q)
    (hinv : ∀ g x, f (ρ g x) = f x) :
    IsHomogeneousCovariant ρ ρ m (gradient f) := by
  have hfeq : f = fun x ↦ MvPolynomial.eval (b.repr x) Q := funext hf
  rw [isHomogeneousCovariant_iff]
  refine ⟨isHomogeneousPolynomialMap_gradient b Q hQ hf, fun g x ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ f (ρ g x) := by
    rw [hfeq]
    exact differentiable_mvPolynomial_eval b Q (ρ g x)
  exact gradient_comp_linearIsometryEquiv (ρ g) hdiff (hinv g)

end Gradients

/-! ### Gradient wedge covariant `F = ∇p₁ ∧ ⋯ ∧ ∇pₗ` and `φ = ‖F‖²` (§2.7) -/

section GradWedge

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- The exterior wedge product of the gradients of `l` real-valued functions on `P`:
`F(x) = ∇p₁(x) ∧ ⋯ ∧ ∇pₗ(x) ∈ ⋀[ℝ]^l P`. -/
noncomputable def gradWedge {l : ℕ} (p : Fin l → P → ℝ) (x : P) : ⋀[ℝ]^l P :=
  exteriorPower.ιMulti ℝ l (fun j ↦ gradient (p j) x)

@[grind =]
theorem gradWedge_apply {l : ℕ} (p : Fin l → P → ℝ) (x : P) :
    gradWedge p x = exteriorPower.ιMulti ℝ l (fun j ↦ gradient (p j) x) := by
  rfl

/-- The squared norm `φ(x) = ‖∇p₁(x) ∧ ⋯ ∧ ∇pₗ(x)‖²` of the gradient wedge covariant. -/
noncomputable def gradWedgeNormSq {l : ℕ} (p : Fin l → P → ℝ) (x : P) : ℝ :=
  ‖gradWedge p x‖ ^ 2

@[grind =]
theorem gradWedgeNormSq_apply {l : ℕ} (p : Fin l → P → ℝ) (x : P) :
    gradWedgeNormSq p x = ‖gradWedge p x‖ ^ 2 := by
  rfl

/-- The `l × l` Gram matrix `(⟪∇pᵢ(x), ∇pⱼ(x)⟫)_{i, j}` of the gradients at `x`. -/
noncomputable def gradGramMatrix {l : ℕ} (p : Fin l → P → ℝ) (x : P) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ ⟪gradient (p i) x, gradient (p j) x⟫

@[grind =]
theorem gradGramMatrix_apply {l : ℕ} (p : Fin l → P → ℝ) (x : P) (i j : Fin l) :
    gradGramMatrix p x i j = ⟪gradient (p i) x, gradient (p j) x⟫ := by
  rfl

/-- The Gram matrix of gradients equals `Matrix.gram ℝ (fun j ↦ gradient (p j) x)`. -/
theorem gradGramMatrix_eq_gram {l : ℕ} (p : Fin l → P → ℝ) (x : P) :
    gradGramMatrix p x = Matrix.gram ℝ (fun j ↦ gradient (p j) x) := by
  ext i j
  simp [gradGramMatrix_apply, Matrix.gram_apply]

/-- For every `x : P`, `‖∇p₁(x) ∧ ⋯ ∧ ∇pₗ(x)‖² = det (⟪∇pᵢ(x), ∇pⱼ(x)⟫)`. -/
theorem gradWedgeNormSq_eq_det_gradGramMatrix {l : ℕ} (p : Fin l → P → ℝ) (x : P) :
    gradWedgeNormSq p x = (gradGramMatrix p x).det := by
  rw [gradWedgeNormSq_apply, gradWedge_apply, gradGramMatrix_eq_gram]
  exact exteriorPower.norm_ιMulti_sq (fun j ↦ gradient (p j) x)

/-- The wedge `∇p₁(x) ∧ ⋯ ∧ ∇pₗ(x)` is nonzero if and only if the gradients `∇p₁(x), …, ∇pₗ(x)`
are linearly independent over `ℝ`. -/
theorem gradWedge_ne_zero_iff {l : ℕ} (p : Fin l → P → ℝ) (x : P) :
    gradWedge p x ≠ 0 ↔ LinearIndependent ℝ (fun j ↦ gradient (p j) x) :=
  exteriorPower.ιMulti_ne_zero_iff (fun j ↦ gradient (p j) x)

/-- The determinant of a matrix of homogeneous multivariate polynomials whose `j`-th row has
degree `m j` is homogeneous of degree `∑ j, m j`. -/
private lemma isHomogeneous_det_rows {l : ℕ} {ι : Type*}
    (M : Matrix (Fin l) (Fin l) (MvPolynomial ι ℝ)) (m : Fin l → ℕ)
    (hM : ∀ i j, (M i j).IsHomogeneous (m i)) :
    M.det.IsHomogeneous (∑ i, m i) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hprod : (∏ i : Fin l, M (σ i) i).IsHomogeneous (∑ i : Fin l, m (σ i)) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ hM (σ i) i
  have hsum : ∑ i : Fin l, m (σ i) = ∑ i : Fin l, m i :=
    Equiv.sum_comp σ m
  rw [hsum] at hprod
  rw [Units.smul_def, zsmul_eq_mul]
  simpa using (MvPolynomial.isHomogeneous_C ι ((σ.sign : ℤ) : ℝ)).mul hprod

/-- If each `p j` is a `K`-invariant homogeneous polynomial of degree `m j + 1`, then
`gradWedge p` is a homogeneous polynomial `K`-covariant of degree `∑ j, m j` for
`exteriorPowerHom l ρ`. -/
theorem isHomogeneousCovariant_gradWedge {K ι : Type*} [Group K] [Fintype ι] [LinearOrder ι]
    {l : ℕ} (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (b : OrthonormalBasis ι ℝ P)
    (m : Fin l → ℕ) (p : Fin l → P → ℝ) (Q : Fin l → MvPolynomial ι ℝ)
    (hQ : ∀ j, (Q j).IsHomogeneous (m j + 1))
    (hp : ∀ j x, p j x = MvPolynomial.eval (b.repr x) (Q j))
    (hinv : ∀ j g x, p j (ρ g x) = p j x) :
    IsHomogeneousCovariant ρ (exteriorPowerHom l ρ) (∑ j, m j) (gradWedge p) := by
  have hgrad_cov : ∀ j, IsHomogeneousCovariant ρ ρ (m j) (gradient (p j)) :=
    fun j ↦ isHomogeneousCovariant_gradient ρ b (Q j) (hQ j) (hp j) (hinv j)
  rw [isHomogeneousCovariant_iff]
  constructor
  · refine isHomogeneousPolynomialMap_of_basis b.toBasis (b.toBasis.exteriorPower l) fun s ↦ ?_
    let M : Matrix (Fin l) (Fin l) (MvPolynomial ι ℝ) :=
      Matrix.of fun i j ↦ MvPolynomial.pderiv (Set.powersetCard.ofFinEmbEquiv.symm s j) (Q i)
    refine ⟨M.det, isHomogeneous_det_rows M m fun i j ↦ by
        simpa [M] using (hQ i).pderiv (i := Set.powersetCard.ofFinEmbEquiv.symm s j), fun x ↦ ?_⟩
    classical
    rw [gradWedge_apply, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      RingHom.map_det]
    congr 1
    ext i j
    have hpeq : p i = fun y ↦ MvPolynomial.eval (b.repr y) (Q i) := funext (hp i)
    have hcoord_eq : ⇑(b.toBasis.repr x) = (b.repr x).ofLp := by
      ext k; exact OrthonormalBasis.coe_toBasis_repr_apply b x k
    simp only [RingHom.mapMatrix_apply, M, Matrix.map_apply, Matrix.of_apply, Basis.coord_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply, hcoord_eq]
    rw [hpeq, gradient_mvPolynomial_eval b (Q i) x, inner_sum]
    simp [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  · intro g x
    rw [gradWedge_apply, exteriorPowerHom_apply, gradWedge_apply]
    have hmap : exteriorPower.map l (ρ g).toLinearMap
        (exteriorPower.ιMulti ℝ l (fun j ↦ gradient (p j) x)) =
        exteriorPower.ιMulti ℝ l ((ρ g).toLinearMap ∘ fun j ↦ gradient (p j) x) :=
      exteriorPower.map_apply_ιMulti (ρ g).toLinearMap _
    rw [hmap]
    congr 1
    ext j
    exact (hgrad_cov j).isCovariant.map_action g x

/-- The squared norm `φ(x) = ‖∇p₁(x) ∧ ⋯ ∧ ∇pₗ(x)‖²` is `K`-invariant. -/
theorem gradWedgeNormSq_invariant {K ι : Type*} [Group K] [Fintype ι] [LinearOrder ι]
    {l : ℕ} (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (b : OrthonormalBasis ι ℝ P)
    (m : Fin l → ℕ) (p : Fin l → P → ℝ) (Q : Fin l → MvPolynomial ι ℝ)
    (hQ : ∀ j, (Q j).IsHomogeneous (m j + 1))
    (hp : ∀ j x, p j x = MvPolynomial.eval (b.repr x) (Q j))
    (hinv : ∀ j g x, p j (ρ g x) = p j x) (g : K) (x : P) :
    gradWedgeNormSq p (ρ g x) = gradWedgeNormSq p x :=
  (isHomogeneousCovariant_gradWedge ρ b m p Q hQ hp hinv).isCovariant.norm_sq_invariant g x

/-- `φ(x) = ‖∇p₁(x) ∧ ⋯ ∧ ∇pₗ(x)‖²` is a `K`-invariant sum of `(dim P).choose l` squares of
homogeneous polynomials of degree `∑ j, m j`, hence homogeneous of degree `2 * ∑ j, m j`. -/
theorem exists_sum_sq_homogeneous_mvPolynomial_gradWedgeNormSq
    {K ι : Type*} [Group K] [Fintype ι] [LinearOrder ι] {l : ℕ}
    (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (b : OrthonormalBasis ι ℝ P)
    (m : Fin l → ℕ) (p : Fin l → P → ℝ) (Q : Fin l → MvPolynomial ι ℝ)
    (hQ : ∀ j, (Q j).IsHomogeneous (m j + 1))
    (hp : ∀ j x, p j x = MvPolynomial.eval (b.repr x) (Q j))
    (hinv : ∀ j g x, p j (ρ g x) = p j x) :
    ∃ R : Fin ((Module.finrank ℝ P).choose l) → MvPolynomial ι ℝ,
      (∀ k, (R k).IsHomogeneous (∑ j, m j)) ∧
      (∑ k, R k ^ 2).IsHomogeneous (2 * ∑ j, m j) ∧
      (∀ x : P, gradWedgeNormSq p x = MvPolynomial.eval (b.repr x) (∑ k, R k ^ 2)) ∧
      (∀ g x, MvPolynomial.eval (b.repr (ρ g x)) (∑ k, R k ^ 2) =
        MvPolynomial.eval (b.repr x) (∑ k, R k ^ 2)) := by
  have hcov := isHomogeneousCovariant_gradWedge ρ b m p Q hQ hp hinv
  let eExt : OrthonormalBasis (Set.powersetCard ι l) ℝ (⋀[ℝ]^l P) := b.exteriorPower l
  have hcard : Fintype.card (Set.powersetCard ι l) = (Module.finrank ℝ P).choose l := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Module.finrank_eq_card_basis b.toBasis]
  let eIdx : Fin ((Module.finrank ℝ P).choose l) ≃ Set.powersetCard ι l :=
    (Fintype.equivFinOfCardEq hcard).symm
  let eFin : OrthonormalBasis (Fin ((Module.finrank ℝ P).choose l)) ℝ (⋀[ℝ]^l P) :=
    eExt.reindex eIdx.symm
  have hrepr_eq (y : P) : (b.toBasis.repr y : ι → ℝ) = b.repr y := by
    ext i; exact OrthonormalBasis.coe_toBasis_repr_apply b y i
  simpa only [gradWedgeNormSq_apply, hrepr_eq] using
    hcov.exists_homogeneous_sum_sq_norm_sq b.toBasis eFin

end GradWedge

/-! ### Restriction to a Cartan subspace `A ≤ P`, normalizer, and Weyl group (§2.7) -/

section SubspaceRestriction

variable {K P : Type*} [Group K]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- A linear isometry of `P` preserving a finite-dimensional subspace `A` maps `A` bijectively
onto `A`. -/
private lemma image_eq_of_mapsTo (g : P ≃ₗᵢ[ℝ] P) (A : Submodule ℝ P)
    (hg : ∀ x ∈ A, g x ∈ A) : ∀ x, x ∈ A ↔ g x ∈ A := by
  have hle : A.map g.toLinearMap ≤ A := Submodule.map_le_iff_le_comap.mpr hg
  have hfin : Module.finrank ℝ (A.map g.toLinearMap) = Module.finrank ℝ A :=
    (A.equivMapOfInjective g.toLinearMap g.injective).finrank_eq.symm
  have heq : A.map g.toLinearMap = A := Submodule.eq_of_le_of_finrank_eq hle hfin
  intro x
  constructor
  · exact hg x
  · intro hgx
    rw [← heq] at hgx
    obtain ⟨y, hy, hyx⟩ := hgx
    exact (g.injective hyx) ▸ hy

/-- The normalizer subgroup `Norm_K(A) = {g ∈ K | ∀ x ∈ A, ρ g x ∈ A}` of a subspace `A ≤ P`. -/
noncomputable def normalizerSubgroup (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (A : Submodule ℝ P) : Subgroup K where
  carrier := {g : K | ∀ x ∈ A, ρ g x ∈ A}
  one_mem' x hx := by simpa using hx
  mul_mem' {g h} hg hh x hx := by
    rw [map_mul]
    exact hg _ (hh x hx)
  inv_mem' {g} hg x hx := by
    have hiff := image_eq_of_mapsTo (ρ g) A hg
    refine (hiff (ρ g⁻¹ x)).mpr ?_
    simpa [← map_mul] using hx

@[grind =]
theorem mem_normalizerSubgroup_iff (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (A : Submodule ℝ P) (g : K) :
    g ∈ normalizerSubgroup ρ A ↔ ∀ x ∈ A, ρ g x ∈ A :=
  Iff.rfl

/-- Restriction of a normalizing isometry `g ∈ Norm_K(A)` to an orthogonal transformation of `A`. -/
noncomputable def weylAction (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (A : Submodule ℝ P) :
    normalizerSubgroup ρ A →* (A ≃ₗᵢ[ℝ] A) where
  toFun g :=
    { toFun := fun x ↦ ⟨ρ g.1 x.1, g.2 x.1 x.2⟩
      invFun := fun x ↦ ⟨ρ g.1⁻¹ x.1, (normalizerSubgroup ρ A).inv_mem g.2 x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        have h : ρ g.1⁻¹ * ρ g.1 = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        exact congrFun (congrArg DFunLike.coe h) x.1)
      right_inv := fun x ↦ Subtype.ext (by
        have h : ρ g.1 * ρ g.1⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact congrFun (congrArg DFunLike.coe h) x.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (ρ g.1) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (ρ g.1) c x.1)
      norm_map' := fun x ↦ (ρ g.1).norm_map x.1 }
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp [map_mul]

@[simp, grind =]
theorem coe_weylAction_apply (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (A : Submodule ℝ P)
    (g : normalizerSubgroup ρ A) (x : A) :
    ((weylAction ρ A g x : A) : P) = ρ g.1 x.1 := by
  rfl

/-- The Weyl group `W = im(Norm_K(A) → O(A))` as a subgroup of `A ≃ₗᵢ[ℝ] A`. -/
noncomputable def weylGroup (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (A : Submodule ℝ P) :
    Subgroup (A ≃ₗᵢ[ℝ] A) :=
  (weylAction ρ A).range

/-- The faithful linear representation of any subgroup `W ≤ (A ≃ₗᵢ[ℝ] A)` on `A`. -/
noncomputable def orthogonalSubgroupRep {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (W : Subgroup (A ≃ₗᵢ[ℝ] A)) : Representation ℝ W A where
  toFun w := w.1.toLinearMap
  map_one' := by
    ext x
    rfl
  map_mul' w₁ w₂ := by
    ext x
    rfl

@[simp, grind =]
theorem orthogonalSubgroupRep_apply {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (W : Subgroup (A ≃ₗᵢ[ℝ] A)) (w : W) (x : A) :
    orthogonalSubgroupRep W w x = w.1 x := by
  rfl

theorem orthogonalSubgroupRep_injective {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (W : Subgroup (A ≃ₗᵢ[ℝ] A)) : Function.Injective (orthogonalSubgroupRep W) := by
  intro w₁ w₂ h
  apply Subtype.ext
  ext x
  exact LinearMap.congr_fun h x

/-- The linear representation of `weylGroup ρ A` on `A`. -/
noncomputable def weylRep (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (A : Submodule ℝ P) :
    Representation ℝ (weylGroup ρ A) A :=
  orthogonalSubgroupRep (weylGroup ρ A)

@[simp, grind =]
theorem weylRep_apply (ρ : K →* (P ≃ₗᵢ[ℝ] P)) (A : Submodule ℝ P)
    (w : weylGroup ρ A) (x : A) :
    weylRep ρ A w x = w.1 x := by
  rfl

/-- **Gradient tangency to `A`**: if `gradient f` is continuous on `P` and orthogonal to `Aᗮ` on
a dense subset `S ⊆ A`, then `gradient f x ∈ A` for every `x : A`. -/
theorem gradient_mem_of_dense_orth (A : Submodule ℝ P) {f : P → ℝ}
    (hcont : Continuous (gradient f)) {S : Set A} (hS : Dense S)
    (horth : ∀ x ∈ S, ∀ v ∈ Aᗮ, ⟪gradient f (x : P), v⟫ = 0) (x : A) :
    gradient f (x : P) ∈ A := by
  suffices h : gradient f (x : P) ∈ Aᗮᗮ by rwa [A.orthogonal_orthogonal] at h
  rw [Submodule.mem_orthogonal']
  intro v hv
  have hcont_inner : Continuous (fun y : A ↦ ⟪gradient f (y : P), v⟫) :=
    (hcont.comp continuous_subtype_val).inner continuous_const
  have hcl : IsClosed {y : A | ⟪gradient f (y : P), v⟫ = 0} :=
    isClosed_eq hcont_inner continuous_const
  have hsub : S ⊆ {y : A | ⟪gradient f (y : P), v⟫ = 0} := fun y hy ↦ horth y hy v hv
  have hall : closure S ⊆ {y : A | ⟪gradient f (y : P), v⟫ = 0} := hcl.closure_subset_iff.mpr hsub
  rw [hS.closure_eq] at hall
  exact hall (Set.mem_univ x)

/-- When `gradient f x ∈ A` and `f` is differentiable at `x : A`, the gradient of the restriction
`f|_A` coincides with `gradient f x` viewed inside `A`. -/
theorem gradient_restrict_eq_of_mem (A : Submodule ℝ P) {f : P → ℝ} (x : A)
    (hdiff : DifferentiableAt ℝ f (x : P)) (hmem : gradient f (x : P) ∈ A) :
    gradient (fun a : A ↦ f a) x = ⟨gradient f (x : P), hmem⟩ := by
  have hgrad : HasGradientAt (fun a : A ↦ f a) ⟨gradient f (x : P), hmem⟩ x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).comp x
      A.subtypeL.hasFDerivAt
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact hgrad.gradient

/-- Combined gradient tangency and restriction identity (`∇qⱼ(x) = ∇pⱼ(x)` for all `x ∈ A`). -/
theorem gradient_restrict_eq_of_dense_orth (A : Submodule ℝ P) {f : P → ℝ}
    (hdiff : Differentiable ℝ f) (hcont : Continuous (gradient f)) {S : Set A} (hS : Dense S)
    (horth : ∀ x ∈ S, ∀ v ∈ Aᗮ, ⟪gradient f (x : P), v⟫ = 0) (x : A) :
    ((gradient (fun a : A ↦ f a) x : A) : P) = gradient f (x : P) := by
  have hmem := gradient_mem_of_dense_orth A hcont hS horth x
  rw [gradient_restrict_eq_of_mem A x (hdiff x) hmem]

/-- When all gradients `∇pⱼ(x)` lie in `A`, the wedge `F(x) = ∇p₁(x) ∧ ⋯ ∧ ∇pₗ(x)` lies in the
image of `⋀[ℝ]^l A → ⋀[ℝ]^l P` and equals the image of `gradWedge (p|_A) x`. -/
theorem gradWedge_eq_map_subtype_of_mem (A : Submodule ℝ P) {l : ℕ}
    (p : Fin l → P → ℝ) (x : A)
    (hdiff : ∀ j, DifferentiableAt ℝ (p j) (x : P))
    (hmem : ∀ j, gradient (p j) (x : P) ∈ A) :
    gradWedge p (x : P) =
      exteriorPower.map l A.subtype (gradWedge (fun j (a : A) ↦ p j a) x) := by
  rw [gradWedge_apply, gradWedge_apply, exteriorPower.map_apply_ιMulti]
  congr 1
  ext j
  change gradient (p j) (x : P) = ((gradient (fun a : A ↦ p j a) x : A) : P)
  rw [gradient_restrict_eq_of_mem A x (hdiff j) (hmem j)]

/-- When all gradients `∇pⱼ(x)` lie in `A`, `φ(x) = ‖F(x)‖²` equals `‖F₀(x)‖²` computed on `A`. -/
theorem gradWedgeNormSq_restrict_eq_of_mem (A : Submodule ℝ P) {l : ℕ}
    (p : Fin l → P → ℝ) (x : A)
    (hdiff : ∀ j, DifferentiableAt ℝ (p j) (x : P))
    (hmem : ∀ j, gradient (p j) (x : P) ∈ A) :
    gradWedgeNormSq p (x : P) = gradWedgeNormSq (fun j (a : A) ↦ p j a) x := by
  rw [gradWedgeNormSq_apply, gradWedgeNormSq_apply,
    gradWedge_eq_map_subtype_of_mem A p x hdiff hmem, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact exteriorPower.inner_map_map A.subtypeₗᵢ _ _

end SubspaceRestriction

/-! ### Jacobian matrix, determinant, semi-invariance, and root divisibility (§2.7–§2.8) -/

section Jacobian

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- The `l × l` Jacobian matrix `(∂_i q_j(x))_{i, j} = (⟪∇q_j(x), e_i⟫)_{i, j}` of `l` functions
`q : Fin l → A → ℝ` in an orthonormal basis `e : OrthonormalBasis (Fin l) ℝ A`. -/
noncomputable def jacMatrix {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (q : Fin l → A → ℝ) (x : A) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ ⟪gradient (q j) x, e i⟫

@[grind =]
theorem jacMatrix_apply {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (q : Fin l → A → ℝ) (x : A) (i j : Fin l) :
    jacMatrix e q x i j = ⟪gradient (q j) x, e i⟫ := by
  rfl

/-- The Jacobian determinant `J(x) = det(∂_i q_j(x))` on `A`. -/
noncomputable def jacDet {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (q : Fin l → A → ℝ) (x : A) : ℝ :=
  (jacMatrix e q x).det

theorem jacDet_def {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (q : Fin l → A → ℝ) (x : A) :
    jacDet e q x = (jacMatrix e q x).det := by
  rfl

/-- Top-degree exterior-power identity:
`∇q₁(x) ∧ ⋯ ∧ ∇qₗ(x) = J(x) • (e₁ ∧ ⋯ ∧ eₗ)`. -/
theorem gradWedge_eq_jacDet_smul {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (q : Fin l → A → ℝ) (x : A) :
    gradWedge q x = jacDet e q x • exteriorPower.ιMulti ℝ l (fun i ↦ e i) := by
  rw [gradWedge_apply, e.toBasis.exteriorPower_ιMulti_eq_det_smul, jacDet_def,
    Module.Basis.det_apply]
  congr 2
  ext i j
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    e.repr_apply_apply, real_inner_comm, jacMatrix_apply]

/-- Squared-norm identity on `A`: `‖∇q₁(x) ∧ ⋯ ∧ ∇qₗ(x)‖² = J(x)²`. -/
theorem gradWedgeNormSq_eq_jacDet_sq {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (q : Fin l → A → ℝ) (x : A) :
    gradWedgeNormSq q x = (jacDet e q x) ^ 2 := by
  rw [gradWedgeNormSq_apply, gradWedge_eq_jacDet_smul e q x, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hnorm : ‖exteriorPower.ιMulti ℝ l (fun i ↦ e i)‖ ^ 2 = 1 := by
    rw [exteriorPower.norm_ιMulti_sq]
    have hgram : Matrix.gram ℝ (fun i ↦ e i) = 1 :=
      Matrix.gram_eq_one_iff_orthonormal.mpr e.orthonormal
    rw [hgram, Matrix.det_one]
  rw [hnorm, mul_one]

/-- Combined identity `gradWedgeNormSq q x = (jacDet e q x) ^ 2 = (gradGramMatrix q x).det`. -/
theorem jacDet_sq_eq_det_gradGramMatrix {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (q : Fin l → A → ℝ) (x : A) :
    (jacDet e q x) ^ 2 = (gradGramMatrix q x).det := by
  rw [← gradWedgeNormSq_eq_jacDet_sq e q x, gradWedgeNormSq_eq_det_gradGramMatrix]

/-- Non-vanishing criterion: `J(x) ≠ 0` if and only if the gradients `∇q₁(x), …, ∇qₗ(x)` are
linearly independent over `ℝ`. -/
theorem jacDet_ne_zero_iff {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (q : Fin l → A → ℝ) (x : A) :
    jacDet e q x ≠ 0 ↔ LinearIndependent ℝ (fun j ↦ gradient (q j) x) := by
  rw [← gradWedge_ne_zero_iff q x, gradWedge_eq_jacDet_smul e q x]
  have hω : exteriorPower.ιMulti ℝ l (fun i ↦ e i) ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff (fun i ↦ e i)).mpr e.toBasis.linearIndependent
  exact not_iff_not.mpr ((smul_eq_zero.trans (or_iff_left hω)).symm)

/-- **Semi-invariance of the Jacobian determinant**: if each `q j` is differentiable and invariant
under an orthogonal transformation `w : A ≃ₗᵢ[ℝ] A`, then `J(w x) = (det w) · J(x)`. -/
theorem jacDet_comp_linearIsometryEquiv {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (w : A ≃ₗᵢ[ℝ] A) {q : Fin l → A → ℝ} {x : A}
    (hdiff : ∀ j, DifferentiableAt ℝ (q j) (w x))
    (hinv : ∀ j y, q j (w y) = q j y) :
    jacDet e q (w x) = LinearMap.det w.toLinearMap * jacDet e q x := by
  have hω : exteriorPower.ιMulti ℝ l (fun i ↦ e i) ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff (fun i ↦ e i)).mpr e.toBasis.linearIndependent
  have hstep : jacDet e q (w x) • exteriorPower.ιMulti ℝ l (fun i ↦ e i) =
      (LinearMap.det w.toLinearMap * jacDet e q x) • exteriorPower.ιMulti ℝ l (fun i ↦ e i) := by
    calc
      jacDet e q (w x) • exteriorPower.ιMulti ℝ l (fun i ↦ e i)
          = gradWedge q (w x) := (gradWedge_eq_jacDet_smul e q (w x)).symm
      _ = exteriorPower.ιMulti ℝ l (w.toLinearMap ∘ fun j ↦ gradient (q j) x) := by
            rw [gradWedge_apply]
            congr 1
            ext j
            exact gradient_comp_linearIsometryEquiv w (hdiff j) (hinv j)
      _ = exteriorPower.map l w.toLinearMap (gradWedge q x) :=
            (exteriorPower.map_apply_ιMulti w.toLinearMap _).symm
      _ = LinearMap.det w.toLinearMap • gradWedge q x := by
            rw [e.toBasis.map_exteriorPower_top_eq_det_smul w.toLinearMap]
            rfl
      _ = (LinearMap.det w.toLinearMap * jacDet e q x) •
            exteriorPower.ιMulti ℝ l (fun i ↦ e i) := by
            rw [gradWedge_eq_jacDet_smul e q x, smul_smul]
  exact smul_left_injective ℝ hω hstep

/-- **Vanishing on a reflection mirror**: if an orthogonal reflection `s : A ≃ₗᵢ[ℝ] A` with
`det s = -1` leaves every `q j` invariant and fixes `x`, then `J(x) = 0`. -/
theorem jacDet_eq_zero_of_reflection {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (s : A ≃ₗᵢ[ℝ] A) {q : Fin l → A → ℝ} {x : A}
    (hdiff : ∀ j, DifferentiableAt ℝ (q j) x)
    (hinv : ∀ j y, q j (s y) = q j y)
    (hdet : LinearMap.det s.toLinearMap = -1)
    (hfix : s x = x) :
    jacDet e q x = 0 := by
  have hsemi := jacDet_comp_linearIsometryEquiv e s (fun j ↦ hfix.symm ▸ hdiff j) hinv
  rw [hfix, hdet] at hsemi
  linarith

/-- The polynomial Jacobian determinant `det (∂_i Q_j)` in `MvPolynomial (Fin l) ℝ`. -/
noncomputable def jacPoly {l : ℕ} (Q : Fin l → MvPolynomial (Fin l) ℝ) :
    MvPolynomial (Fin l) ℝ :=
  (Matrix.of fun i j : Fin l ↦ MvPolynomial.pderiv i (Q j)).det

theorem jacPoly_def {l : ℕ} (Q : Fin l → MvPolynomial (Fin l) ℝ) :
    jacPoly Q = (Matrix.of fun i j : Fin l ↦ MvPolynomial.pderiv i (Q j)).det := by
  rfl

/-- Evaluating `jacPoly Q` at the coordinates `e.repr x` recovers the analytic Jacobian
determinant `jacDet e q x` of the polynomial functions `q j a = eval (e.repr a) (Q j)`. -/
theorem eval_jacPoly {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (Q : Fin l → MvPolynomial (Fin l) ℝ) (x : A) :
    MvPolynomial.eval (e.repr x) (jacPoly Q) =
      jacDet e (fun j a ↦ MvPolynomial.eval (e.repr a) (Q j)) x := by
  rw [jacPoly_def, RingHom.map_det, jacDet_def]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, jacMatrix_apply]
  rw [gradient_mvPolynomial_eval e (Q j) x, sum_inner]
  simp [real_inner_smul_left, orthonormal_iff_ite.mp e.orthonormal]

/-- If each `Q j` is homogeneous of degree `d j`, then `jacPoly Q` is homogeneous of degree
`∑ j, (d j - 1)`. -/
theorem isHomogeneous_jacPoly {l : ℕ} (Q : Fin l → MvPolynomial (Fin l) ℝ) (d : Fin l → ℕ)
    (hQ : ∀ j, (Q j).IsHomogeneous (d j)) :
    (jacPoly Q).IsHomogeneous (∑ j, (d j - 1)) := by
  rw [jacPoly_def, ← Matrix.det_transpose]
  refine isHomogeneous_det_rows _ (fun j ↦ d j - 1) fun i j ↦ ?_
  simpa using (hQ i).pderiv (i := j)

/-- The linear polynomial `L_λ = ∑ i, C (λ (e i)) * X i` representing a linear form
`λ : Module.Dual ℝ A` in the orthonormal basis `e`. -/
noncomputable def linearFormPoly {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (lam : Module.Dual ℝ A) : MvPolynomial (Fin l) ℝ :=
  MvPolynomial.dotLinearForm (fun i ↦ lam (e i))

omit [FiniteDimensional ℝ A] in
theorem linearFormPoly_def {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (lam : Module.Dual ℝ A) :
    linearFormPoly e lam = ∑ i : Fin l, MvPolynomial.C (lam (e i)) * MvPolynomial.X i :=
  MvPolynomial.dotLinearForm_def (fun i ↦ lam (e i))

omit [FiniteDimensional ℝ A] in
@[simp, grind =]
theorem eval_linearFormPoly {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (lam : Module.Dual ℝ A) (x : A) :
    MvPolynomial.eval (e.repr x) (linearFormPoly e lam) = lam x := by
  rw [linearFormPoly, MvPolynomial.eval_dotLinearForm]
  have hx := congrArg lam (e.sum_repr' x).symm
  rw [map_sum] at hx
  rw [hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, e.repr_apply_apply, mul_comm]

omit [FiniteDimensional ℝ A] in
theorem isHomogeneous_linearFormPoly {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (lam : Module.Dual ℝ A) :
    (linearFormPoly e lam).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_dotLinearForm _

omit [FiniteDimensional ℝ A] in
private lemma linearFormPoly_coord_ne_zero {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    {lam : Module.Dual ℝ A} (hlam : lam ≠ 0) : (fun i ↦ lam (e i)) ≠ 0 := by
  intro h
  apply hlam
  apply e.toBasis.ext
  intro i
  simpa using congrFun h i

/-- **Root divisibility**: if a nonzero linear form `λ : Module.Dual ℝ A` admits an orthogonal
reflection `s : A ≃ₗᵢ[ℝ] A` with `det s = -1` fixing `ker λ` and preserving each `Q j`, then
`linearFormPoly e λ` divides `jacPoly Q` in `MvPolynomial (Fin l) ℝ`. -/
theorem linearFormPoly_dvd_jacPoly {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (Q : Fin l → MvPolynomial (Fin l) ℝ) {lam : Module.Dual ℝ A} (hlam : lam ≠ 0)
    (s : A ≃ₗᵢ[ℝ] A) (hdet : LinearMap.det s.toLinearMap = -1)
    (hfix : ∀ x : A, lam x = 0 → s x = x)
    (hinv : ∀ j (x : A), MvPolynomial.eval (e.repr (s x)) (Q j) =
      MvPolynomial.eval (e.repr x) (Q j)) :
    linearFormPoly e lam ∣ jacPoly Q := by
  refine MvPolynomial.dotLinearForm_dvd_of_eval_eq_zero (linearFormPoly_coord_ne_zero e hlam) ?_
  intro v hv
  let x : A := e.repr.symm (WithLp.toLp 2 v)
  have hrepr : (e.repr x : Fin l → ℝ) = v := by
    ext i
    simp [x]
  have hlamx : lam x = 0 := by
    have hev := eval_linearFormPoly e lam x
    rw [linearFormPoly, MvPolynomial.eval_dotLinearForm, hrepr] at hev
    rw [← hev, hv]
  rw [← hrepr, eval_jacPoly e Q x]
  exact jacDet_eq_zero_of_reflection e s (fun j ↦ differentiable_mvPolynomial_eval e (Q j) x)
    hinv hdet (hfix x hlamx)

/-- **Product divisibility by positive roots**: if `DeltaPos : Finset (Module.Dual ℝ A)` consists of
nonzero pairwise non-proportional linear forms each admitting a reflection preserving all `Q j`,
then `∏ λ ∈ DeltaPos, linearFormPoly e λ` divides `jacPoly Q`. -/
theorem prod_linearFormPoly_dvd_jacPoly {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (Q : Fin l → MvPolynomial (Fin l) ℝ) (DeltaPos : Finset (Module.Dual ℝ A))
    (hΔ₀ : ∀ lam ∈ DeltaPos, lam ≠ 0)
    (hΔ_indep : ∀ lam ∈ DeltaPos, ∀ mu ∈ DeltaPos, lam ≠ mu → ∀ c : ℝ, mu ≠ c • lam)
    (hrefl : ∀ lam ∈ DeltaPos, ∃ s : A ≃ₗᵢ[ℝ] A,
      LinearMap.det s.toLinearMap = -1 ∧
      (∀ x : A, lam x = 0 → s x = x) ∧
      (∀ j (x : A), MvPolynomial.eval (e.repr (s x)) (Q j) =
        MvPolynomial.eval (e.repr x) (Q j))) :
    (∏ lam ∈ DeltaPos, linearFormPoly e lam) ∣ jacPoly Q := by
  classical
  have hdvd : ∀ lam ∈ DeltaPos, linearFormPoly e lam ∣ jacPoly Q := fun lam hlam ↦ by
    obtain ⟨s, hdet, hfix, hinv⟩ := hrefl lam hlam
    exact linearFormPoly_dvd_jacPoly e Q (hΔ₀ lam hlam) s hdet hfix hinv
  clear hrefl
  induction DeltaPos using Finset.induction_on with
  | empty => simp
  | insert lam S hlam ih =>
    obtain ⟨q, hq⟩ := ih (fun mu hmu ↦ hΔ₀ mu (Finset.mem_insert_of_mem hmu))
      (fun mu hmu nu hnu hne c ↦
        hΔ_indep mu (Finset.mem_insert_of_mem hmu) nu (Finset.mem_insert_of_mem hnu) hne c)
      (fun mu hmu ↦ hdvd mu (Finset.mem_insert_of_mem hmu))
    have hlam_ne : lam ≠ 0 := hΔ₀ lam (Finset.mem_insert_self lam S)
    have hprime : Prime (linearFormPoly e lam) :=
      MvPolynomial.prime_dotLinearForm (linearFormPoly_coord_ne_zero e hlam_ne)
    have hdvd_prod : ∀ T : Finset (Module.Dual ℝ A),
        linearFormPoly e lam ∣ (∏ mu ∈ T, linearFormPoly e mu) →
        ∃ mu ∈ T, linearFormPoly e lam ∣ linearFormPoly e mu := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro h1
        exact absurd (isUnit_of_dvd_one h1) hprime.not_isUnit
      | insert nu U hnu ihU =>
        rw [Finset.prod_insert hnu]
        intro hmul
        rcases hprime.dvd_or_dvd hmul with h1 | h2
        · exact ⟨nu, Finset.mem_insert_self nu U, h1⟩
        · obtain ⟨mu, hmu, hdiv⟩ := ihU h2
          exact ⟨mu, Finset.mem_insert_of_mem hmu, hdiv⟩
    rcases hprime.dvd_or_dvd (hq ▸ hdvd lam (Finset.mem_insert_self lam S)) with hdiv | ⟨r, hr⟩
    · obtain ⟨mu, hmu, hlam_mu⟩ := hdvd_prod S hdiv
      have hnp : ∀ c : ℝ, (fun i ↦ mu (e i)) ≠ c • (fun i ↦ lam (e i)) := fun c hc ↦ by
        apply hΔ_indep lam (Finset.mem_insert_self lam S) mu (Finset.mem_insert_of_mem hmu)
          (fun h ↦ hlam (h ▸ hmu)) c
        apply e.toBasis.ext
        intro i
        simpa using congrFun hc i
      exact (MvPolynomial.not_dotLinearForm_dvd_of_not_proportional
        (linearFormPoly_coord_ne_zero e hlam_ne) hnp hlam_mu).elim
    · refine ⟨r, ?_⟩
      rw [Finset.prod_insert hlam, hq, hr]
      ring

/-- **Factorization of the Jacobian up to a nonzero constant**: if the sum of exponents
`∑ j, (d j - 1)` equals `#DeltaPos` and `jacPoly Q ≠ 0`, then `jacPoly Q` is a nonzero constant
multiple of `∏ λ ∈ DeltaPos, linearFormPoly e λ`, and therefore
`gradWedgeNormSq q x = c² ∏ λ ∈ DeltaPos, (λ x)²` for all `x : A`. -/
theorem exists_const_mul_prod_of_card_eq_deg {l : ℕ} (e : OrthonormalBasis (Fin l) ℝ A)
    (Q : Fin l → MvPolynomial (Fin l) ℝ) (d : Fin l → ℕ)
    (hQ : ∀ j, (Q j).IsHomogeneous (d j))
    (DeltaPos : Finset (Module.Dual ℝ A))
    (hΔ₀ : ∀ lam ∈ DeltaPos, lam ≠ 0)
    (hΔ_indep : ∀ lam ∈ DeltaPos, ∀ mu ∈ DeltaPos, lam ≠ mu → ∀ c : ℝ, mu ≠ c • lam)
    (hrefl : ∀ lam ∈ DeltaPos, ∃ s : A ≃ₗᵢ[ℝ] A,
      LinearMap.det s.toLinearMap = -1 ∧
      (∀ x : A, lam x = 0 → s x = x) ∧
      (∀ j (x : A), MvPolynomial.eval (e.repr (s x)) (Q j) =
        MvPolynomial.eval (e.repr x) (Q j)))
    (hdeg : ∑ j, (d j - 1) = DeltaPos.card)
    (hne : jacPoly Q ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      jacPoly Q = MvPolynomial.C c * ∏ lam ∈ DeltaPos, linearFormPoly e lam ∧
      ∀ x : A, gradWedgeNormSq (fun j a ↦ MvPolynomial.eval (e.repr a) (Q j)) x =
        c ^ 2 * ∏ lam ∈ DeltaPos, (lam x) ^ 2 := by
  classical
  obtain ⟨r, hr⟩ := prod_linearFormPoly_dvd_jacPoly e Q DeltaPos hΔ₀ hΔ_indep hrefl
  set P := ∏ lam ∈ DeltaPos, linearFormPoly e lam
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun lam hlam ↦
      mt MvPolynomial.dotLinearForm_eq_zero_iff.mp (linearFormPoly_coord_ne_zero e (hΔ₀ lam hlam))
  have hr_ne : r ≠ 0 := fun h ↦ hne (by simp [hr, h])
  have hP_hom : P.IsHomogeneous DeltaPos.card := by
    simpa [P] using MvPolynomial.IsHomogeneous.prod DeltaPos (fun lam ↦ linearFormPoly e lam)
      (fun _ ↦ 1) (fun lam _ ↦ isHomogeneous_linearFormPoly e lam)
  have hr_deg : r.totalDegree = 0 := by
    by_contra hD_ne
    set D := r.totalDegree
    let r_top : MvPolynomial (Fin l) ℝ :=
      ∑ m ∈ r.support.filter (fun m ↦ (m.sum fun _ k ↦ k) = D),
        MvPolynomial.monomial m (r.coeff m)
    let r_low : MvPolynomial (Fin l) ℝ := r - r_top
    have hr_decomp : r = r_top + r_low := (add_sub_cancel r_top r).symm
    have hr_supp_ne : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr_ne
    obtain ⟨m₀, hm₀, hm₀_deg⟩ :=
      Finset.exists_mem_eq_sup r.support hr_supp_ne (fun m ↦ m.sum fun _ k ↦ k)
    have hr_top_coeff : ∀ m, r_top.coeff m =
        if (m.sum fun _ k ↦ k) = D then r.coeff m else 0 := fun m ↦ by
      simp only [r_top, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hm : m ∈ r.support ∧ (m.sum fun _ k ↦ k) = D
      · rw [Finset.sum_eq_single m
          (fun _ _ hne' ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq hne')
          (fun hnot ↦ absurd (Finset.mem_filter.mpr hm) hnot),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hm.2 h).symm
      · rw [Finset.sum_eq_zero fun u hu ↦ ite_eq_right_iff.mpr fun heq ↦ ?_]
        · by_cases hdeg_m : (m.sum fun _ k ↦ k) = D
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdeg_m h]
            have hnot_supp : m ∉ r.support := fun hs ↦ hm ⟨hs, hdeg_m⟩
            exact (MvPolynomial.notMem_support_iff.mp hnot_supp).symm
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg_m]
        · subst heq
          exact absurd (Finset.mem_filter.mp hu) hm
    have hr_top_ne : r_top ≠ 0 := by
      intro h0
      have hc0 : r_top.coeff m₀ = 0 := by rw [h0]; rfl
      have hm₀_D : (m₀.sum fun _ k ↦ k) = D := hm₀_deg.symm
      rw [hr_top_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hm₀_D h] at hc0
      exact (MvPolynomial.mem_support_iff.mp hm₀) hc0
    have hr_top_hom : r_top.IsHomogeneous D := by
      rw [MvPolynomial.IsHomogeneous]
      intro m hm
      rw [hr_top_coeff] at hm
      by_cases h : (m.sum fun _ k ↦ k) = D
      · simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using h
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hm; exact absurd rfl hm
    have hPr_top_ne : P * r_top ≠ 0 := mul_ne_zero hP_ne hr_top_ne
    have hPr_top_deg : (P * r_top).totalDegree = DeltaPos.card + D :=
      (hP_hom.mul hr_top_hom).totalDegree hPr_top_ne
    have hr_low_deg : r_low.totalDegree ≤ D - 1 := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm ↦ ?_
      have hcoeff_ne : r_low.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hcoeff_eq : r_low.coeff m = r.coeff m - r_top.coeff m := by
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      rw [hcoeff_eq, hr_top_coeff] at hcoeff_ne
      have hne_D : (m.sum fun _ k ↦ k) ≠ D := fun h ↦ by
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', sub_self] at hcoeff_ne
        exact hcoeff_ne rfl
      have hm_r : r.coeff m ≠ 0 := fun h0 ↦ by
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne_D, h0, sub_zero] at hcoeff_ne
        exact hcoeff_ne rfl
      have hle_D : (m.sum fun _ k ↦ k) ≤ D :=
        MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm_r)
      omega
    have hPr_low_lt : (P * r_low).totalDegree < (P * r_top).totalDegree := by
      calc (P * r_low).totalDegree ≤ P.totalDegree + r_low.totalDegree :=
            MvPolynomial.totalDegree_mul P r_low
        _ ≤ DeltaPos.card + (D - 1) := by
            rw [hP_hom.totalDegree hP_ne]; exact Nat.add_le_add_left hr_low_deg _
        _ < DeltaPos.card + D := by omega
        _ = (P * r_top).totalDegree := hPr_top_deg.symm
    have htot : (jacPoly Q).totalDegree = DeltaPos.card + D := by
      rw [hr, hr_decomp, mul_add, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hPr_low_lt,
        hPr_top_deg]
    rw [(isHomogeneous_jacPoly Q d hQ).totalDegree hne, hdeg] at htot
    omega
  set c : ℝ := r.coeff 0
  have hr_eq : r = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hr_deg
  have hc_ne : c ≠ 0 := fun h ↦ hr_ne (hr_eq.trans (by rw [h, map_zero]))
  refine ⟨c, hc_ne, ?_, fun x ↦ ?_⟩
  · rw [hr, hr_eq, mul_comm]
  · rw [gradWedgeNormSq_eq_jacDet_sq e, ← eval_jacPoly e Q x, hr, hr_eq, map_mul,
      MvPolynomial.eval_C, map_prod, mul_pow, mul_comm _ (c ^ 2), ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun lam _ ↦ ?_
    rw [eval_linearFormPoly]

end Jacobian

/-! ### Weyl group order and reflection count (§2.8 (i)–(ii)) -/

section WeylGroupDegrees

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- **§2.8 (i) Order of the Weyl group**: if a finite subgroup `W ≤ (A ≃ₗᵢ[ℝ] A)` has algebraically
independent homogeneous generating invariants
`f : Fin l → (orthogonalSubgroupRep W).dual.symmetricAlgebraInvariants` of degrees `d : Fin l → ℕ`,
then `|W| = ∏ j, d j`. -/
theorem weylGroup_card_eq_prod_degrees {l : ℕ}
    (W : Subgroup (A ≃ₗᵢ[ℝ] A)) [Fintype W] {d : Fin l → ℕ}
    {f : Fin l → (orthogonalSubgroupRep W).dual.symmetricAlgebraInvariants}
    (hf : ∀ j, (f j : SymmetricAlgebra ℝ (Module.Dual ℝ A)) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ (Module.Dual ℝ A) (d j))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := ℝ) f)) :
    Fintype.card W = ∏ j, d j := by
  have hinj : Function.Injective (orthogonalSubgroupRep W).dual :=
    (orthogonalSubgroupRep W).dual_injective_iff.mpr (orthogonalSubgroupRep_injective W)
  exact ((orthogonalSubgroupRep W).dual.prod_eq_card_of_bijective_aeval_symmetricAlgebraInvariants
    hinj hf hbij).symm

/-- **§2.8 (ii) Reflection count in the Weyl group**: under the same hypotheses, the number of
reflections in `W` (elements whose fixed subspace has codimension `1` in `A`) equals
`∑ j, (d j - 1)`. -/
theorem weylGroup_card_reflections_eq_sum_degrees_sub_one {l : ℕ}
    (W : Subgroup (A ≃ₗᵢ[ℝ] A)) [Fintype W] {d : Fin l → ℕ}
    {f : Fin l → (orthogonalSubgroupRep W).dual.symmetricAlgebraInvariants}
    (hf : ∀ j, (f j : SymmetricAlgebra ℝ (Module.Dual ℝ A)) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ (Module.Dual ℝ A) (d j))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := ℝ) f)) :
    #{w : W | Module.finrank ℝ (A ⧸ (w.1.toLinearMap).fixedSubmodule) = 1} =
      ∑ j, (d j - 1) := by
  let ρ := orthogonalSubgroupRep W
  have hinj := orthogonalSubgroupRep_injective W
  exact (ρ.sum_sub_one_eq_card_of_bijective_aeval_symmetricAlgebraInvariants_dual
    hinj hf hbij).symm

end WeylGroupDegrees

/-! ### Non-vacuity witness: `S₂` acting on `EuclideanSpace ℝ (Fin 2)` -/

section WitnessS2

/-- Coordinate-swap linear isometry `(x₀, x₁) ↦ (x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def swapIsometry :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

@[simp, grind =]
theorem swapIsometry_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    swapIsometry x i = x (Equiv.swap (0 : Fin 2) 1 i) := by
  rfl

theorem swapIsometry_involutive : swapIsometry * swapIsometry = 1 := by
  ext x i
  simp [swapIsometry, LinearIsometryEquiv.mul_def]

theorem swapIsometry_ne_one : swapIsometry ≠ 1 := by
  intro h
  have h0 := congrFun (congrArg DFunLike.coe h) (EuclideanSpace.single 0 (1 : ℝ))
  have h1 := congrFun (congrArg WithLp.ofLp h0) 1
  simp [swapIsometry] at h1

theorem det_swapIsometry : LinearMap.det swapIsometry.toLinearMap = -1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix e.toBasis]
  have hM : LinearMap.toMatrix e.toBasis e.toBasis swapIsometry.toLinearMap =
      !![(0 : ℝ), 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, LinearMap.toMatrix_apply, swapIsometry]
  rw [hM, Matrix.det_fin_two_of]
  norm_num

/-- The Weyl group `S₂ = {1, swap}` as a subgroup of
`EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def s2WeylGroup :
    Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) where
  carrier := {1, swapIsometry}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul swapIsometry)
    · exact Or.inr (mul_one swapIsometry)
    · exact Or.inl swapIsometry_involutive
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · refine Or.inr ?_
      exact inv_eq_of_mul_eq_one_right swapIsometry_involutive

/-- Equivalence between the two-element Weyl group `s2WeylGroup` and `Bool`. -/
noncomputable def s2WeylGroupEquivBool : s2WeylGroup ≃ Bool := by
  classical
  exact
    { toFun := fun w ↦ decide (w.1 = swapIsometry)
      invFun := fun b ↦ if b then ⟨swapIsometry, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
      left_inv := fun w ↦ by
        rcases w with ⟨g, hg⟩
        rcases hg with rfl | rfl
        · simp [Ne.symm swapIsometry_ne_one]
        · simp
      right_inv := fun b ↦ by
        cases b
        · simp [Ne.symm swapIsometry_ne_one]
        · simp }

/-- Scoped `Fintype` instance on `s2WeylGroup`. -/
noncomputable scoped instance instFintypeS2WeylGroup : Fintype s2WeylGroup :=
  Fintype.ofEquiv Bool s2WeylGroupEquivBool.symm

/-- The two fundamental `S₂`-invariant polynomials `Q₀ = X₀ + X₁` and `Q₁ = (X₀² + X₁²)/2`. -/
noncomputable def s2Poly (j : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  match j with
  | 0 => MvPolynomial.X 0 + MvPolynomial.X 1
  | 1 => MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)

/-- The corresponding `S₂`-invariant functions `q₀(x) = x₀ + x₁` and `q₁(x) = (x₀² + x₁²)/2`. -/
noncomputable def s2Fun (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  MvPolynomial.eval ((EuclideanSpace.basisFun (Fin 2) ℝ).repr x) (s2Poly j)

theorem s2Poly_isHomogeneous (j : Fin 2) :
    (s2Poly j).IsHomogeneous (j.1 + 1) := by
  fin_cases j
  · exact (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))
  · exact ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2).add
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2)).C_mul (1 / 2 : ℝ)

theorem s2_jacPoly_eq : jacPoly s2Poly = MvPolynomial.X 1 - MvPolynomial.X 0 := by
  rw [jacPoly_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, s2Poly, sq, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    zero_mul, zero_add, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, one_mul, add_zero]
  have hhalf : MvPolynomial.C (1 / 2 : ℝ) * (2 : MvPolynomial (Fin 2) ℝ) = 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm,
      ← map_mul]
    norm_num
  linear_combination (MvPolynomial.X 1 - MvPolynomial.X 0) * hhalf

/-- The Jacobian determinant of `(x₀ + x₁, (x₀² + x₁²)/2)` is `x₁ - x₀`. -/
theorem s2_jacDet_eq (x : EuclideanSpace ℝ (Fin 2)) :
    jacDet (EuclideanSpace.basisFun (Fin 2) ℝ) s2Fun x = x 1 - x 0 := by
  have hs2 : s2Fun = fun j a ↦
      MvPolynomial.eval ((EuclideanSpace.basisFun (Fin 2) ℝ).repr a) (s2Poly j) := rfl
  rw [hs2, ← eval_jacPoly (EuclideanSpace.basisFun (Fin 2) ℝ) s2Poly x, s2_jacPoly_eq]
  simp

/-- The squared norm of the gradient wedge is `(x₀ - x₁)²`. -/
theorem s2_gradWedgeNormSq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradWedgeNormSq s2Fun x = (x 0 - x 1) ^ 2 := by
  rw [gradWedgeNormSq_eq_jacDet_sq (EuclideanSpace.basisFun (Fin 2) ℝ) s2Fun x, s2_jacDet_eq]
  ring

private noncomputable def s2CoordIso :
    SymmetricAlgebra ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) ≃ₐ[ℝ]
      MvPolynomial (Fin 2) ℝ :=
  SymmetricAlgebra.equivMvPolynomial (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.dualBasis

private lemma s2CoordIso_action
    [DecidableEq (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))]
    (w : s2WeylGroup)
    (p : SymmetricAlgebra ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))) :
    s2CoordIso ((orthogonalSubgroupRep s2WeylGroup).dual.symmetricAlgebra w p) =
      if w.1 = 1 then s2CoordIso p
      else MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (s2CoordIso p) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hact : ∀ i : Fin 2, (orthogonalSubgroupRep s2WeylGroup).dual w (b.dualBasis i) =
      b.dualBasis (if w.1 = 1 then i else Equiv.swap (0 : Fin 2) 1 i) := by
    intro i
    apply b.ext
    intro j
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      orthogonalSubgroupRep_apply, Module.Basis.dualBasis_apply_self]
    have hw_inv : (w⁻¹ : s2WeylGroup).1 = w.1⁻¹ := rfl
    rw [hw_inv]
    rcases w with ⟨g, hw | hw⟩
    · subst hw
      simp only [↓reduceIte, inv_one]
      change (b.dualBasis i) (b j) = _
      exact Module.Basis.dualBasis_apply_self b i j
    · subst hw
      simp only [swapIsometry_ne_one, ↓reduceIte]
      have hinv : swapIsometry⁻¹ = swapIsometry :=
        inv_eq_of_mul_eq_one_right swapIsometry_involutive
      have hswap_b : swapIsometry (b j) = b (Equiv.swap (0 : Fin 2) 1 j) := by
        ext k
        fin_cases j <;> fin_cases k <;>
          simp [b, swapIsometry]
      rw [hinv, hswap_b, Module.Basis.dualBasis_apply_self]
      fin_cases i <;> fin_cases j <;> simp
  rw [Representation.symmetricAlgebra_apply]
  split_ifs with hw
  · have h := SymmetricAlgebra.equivMvPolynomial_map b.dualBasis b.dualBasis
      ((orthogonalSubgroupRep s2WeylGroup).dual w) id
      (fun i ↦ by simpa [hw] using hact i) p
    simpa [s2CoordIso] using h
  · have h := SymmetricAlgebra.equivMvPolynomial_map b.dualBasis b.dualBasis
      ((orthogonalSubgroupRep s2WeylGroup).dual w) (Equiv.swap (0 : Fin 2) 1)
      (fun i ↦ by simpa [hw] using hact i) p
    simpa [s2CoordIso] using h

private lemma s2Poly_mem_invariants (j : Fin 2) :
    s2CoordIso.symm (s2Poly j) ∈
      (orthogonalSubgroupRep s2WeylGroup).dual.symmetricAlgebraInvariants := by
  classical
  rw [Representation.mem_symmetricAlgebraInvariants]
  intro w
  apply s2CoordIso.injective
  rw [s2CoordIso_action, AlgEquiv.apply_symm_apply]
  split_ifs
  · rfl
  · fin_cases j
    · simp [s2Poly, add_comm]
    · simp [s2Poly, add_comm]

/-- The fundamental `S₂`-invariants viewed inside `Sym(A*)^{S₂}`. -/
noncomputable def s2BasicInvariants (j : Fin 2) :
    (orthogonalSubgroupRep s2WeylGroup).dual.symmetricAlgebraInvariants :=
  ⟨s2CoordIso.symm (s2Poly j), s2Poly_mem_invariants j⟩

private lemma s2BasicInvariants_bijective :
    Function.Bijective (MvPolynomial.aeval (R := ℝ) s2BasicInvariants) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmem : ∀ p : MvPolynomial (Fin 2) ℝ,
      s2CoordIso.symm p ∈ (orthogonalSubgroupRep s2WeylGroup).dual.symmetricAlgebraInvariants ↔
        p.IsSymmetric := by
    intro p
    rw [Representation.mem_symmetricAlgebraInvariants]
    constructor
    · intro hp σ
      have hswap : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p = p := by
        have h1 := congrArg s2CoordIso (hp ⟨swapIsometry, Or.inr rfl⟩)
        rw [s2CoordIso_action, AlgEquiv.apply_symm_apply] at h1
        simpa [swapIsometry_ne_one] using h1
      have hσ : σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
        fin_cases σ
        · exact Or.inl (by ext i; fin_cases i <;> decide)
        · exact Or.inr (by ext i; fin_cases i <;> decide)
      rcases hσ with rfl | rfl
      · simp
      · exact hswap
    · intro hp w
      apply s2CoordIso.injective
      rw [s2CoordIso_action, AlgEquiv.apply_symm_apply]
      split_ifs
      · rfl
      · exact hp (Equiv.swap (0 : Fin 2) 1)
  let Φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0,
      MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1]
  let Ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0,
      MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1]
  have hΦΨ : Φ.comp Ψ = AlgHom.id ℝ _ := MvPolynomial.algHom_ext fun i ↦ by
    fin_cases i
    · simp [Φ, Ψ]
    · simp [Φ, Ψ]
  have hΦ_bij : Function.Bijective Φ :=
    Function.bijective_iff_has_inverse.mpr ⟨Ψ, fun x ↦ AlgHom.congr_fun hΦΨ x,
      fun x ↦ AlgHom.congr_fun hΦΨ x⟩
  let invEquiv : (orthogonalSubgroupRep s2WeylGroup).dual.symmetricAlgebraInvariants ≃ₐ[ℝ]
      MvPolynomial.symmetricSubalgebra (Fin 2) ℝ :=
    { toFun := fun x ↦ ⟨s2CoordIso x.1, (hmem (s2CoordIso x.1)).mp (by simp)⟩
      invFun := fun y ↦ ⟨s2CoordIso.symm y.1, (hmem y.1).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (s2CoordIso.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (s2CoordIso.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul s2CoordIso x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add s2CoordIso x.1 y.1)
      commutes' := fun r ↦ Subtype.ext (s2CoordIso.commutes r) }
  let esymmEquiv := MvPolynomial.esymmAlgEquiv (Fin 2) ℝ (Fintype.card_fin 2)
  have he1 : MvPolynomial.esymm (Fin 2) ℝ 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [MvPolynomial.esymm_eq_sum_monomial]
    have hp1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [hp1, Finset.sum_pair (by decide)]
    have hm0 : (∑ i ∈ ({0} : Finset (Fin 2)), Finsupp.single i 1) = Finsupp.single 0 1 := by
      simp
    have hm1 : (∑ i ∈ ({1} : Finset (Fin 2)), Finsupp.single i 1) = Finsupp.single 1 1 := by
      simp
    rw [hm0, hm1, ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial,
      pow_one, pow_one]
  have he2 : MvPolynomial.esymm (Fin 2) ℝ 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [MvPolynomial.esymm_eq_sum_monomial]
    have hp2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
    rw [hp2, Finset.sum_singleton, Fin.sum_univ_two, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hcomp : (esymmEquiv.symm.toAlgHom.comp
      invEquiv.toAlgHom).comp (MvPolynomial.aeval (R := ℝ) s2BasicInvariants) = Φ := by
    apply MvPolynomial.algHom_ext
    intro j
    apply esymmEquiv.injective
    apply Subtype.ext
    have hlhs : (esymmEquiv
        ((esymmEquiv.symm.toAlgHom.comp invEquiv.toAlgHom)
          ((MvPolynomial.aeval (R := ℝ) s2BasicInvariants) (MvPolynomial.X j))) :
        MvPolynomial (Fin 2) ℝ) = s2Poly j := by
      simp [esymmEquiv, invEquiv, s2BasicInvariants]
    rw [AlgHom.comp_apply, hlhs]
    change s2Poly j = (MvPolynomial.esymmAlgHom (Fin 2) ℝ 2 (Φ (MvPolynomial.X j))).val
    rw [MvPolynomial.esymmAlgHom_apply]
    fin_cases j
    · simp only [s2Poly, Φ, Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      exact he1.symm
    · simp only [s2Poly, Φ, Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_sub, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) =
        MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.esymm (Fin 2) ℝ 1 ^ 2 -
          MvPolynomial.esymm (Fin 2) ℝ 2
      rw [he1, he2]
      have htwo : MvPolynomial.C (1 / 2 : ℝ) * (2 : MvPolynomial (Fin 2) ℝ) = 1 := by
        rw [show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from
          (map_ofNat MvPolynomial.C 2).symm, ← map_mul]
        norm_num
      linear_combination -(MvPolynomial.X 0 * MvPolynomial.X 1) * htwo
  have hbijs : Function.Bijective
      ((esymmEquiv.symm.toAlgHom.comp invEquiv.toAlgHom) ∘
        MvPolynomial.aeval (R := ℝ) s2BasicInvariants) := by
    change Function.Bijective (((esymmEquiv.symm.toAlgHom.comp
      invEquiv.toAlgHom).comp (MvPolynomial.aeval (R := ℝ) s2BasicInvariants)))
    rw [hcomp]
    exact hΦ_bij
  exact (Function.Bijective.of_comp_iff'
    (esymmEquiv.symm.bijective.comp invEquiv.bijective) _).mp hbijs

/-- Witness verification of §2.8 (i) on `S₂`: `|S₂| = d₀ · d₁ = 1 · 2 = 2`. -/
theorem s2WeylGroup_card : Fintype.card s2WeylGroup = 2 := by
  have h := weylGroup_card_eq_prod_degrees s2WeylGroup (d := fun j : Fin 2 ↦ j.1 + 1)
    (f := s2BasicInvariants) (fun j ↦ by
      rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℝ
        (Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.dualBasis]
      simpa [s2BasicInvariants, s2CoordIso] using s2Poly_isHomogeneous j)
    s2BasicInvariants_bijective
  simpa [Fin.prod_univ_two] using h

/-- Witness verification of §2.8 (ii) on `S₂`: `#{reflections in S₂} = (1 - 1) + (2 - 1) = 1`. -/
theorem s2WeylGroup_card_reflections :
    #{w : s2WeylGroup |
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) ⧸ (w.1.toLinearMap).fixedSubmodule) = 1} = 1 := by
  have h := weylGroup_card_reflections_eq_sum_degrees_sub_one s2WeylGroup
    (d := fun j : Fin 2 ↦ j.1 + 1) (f := s2BasicInvariants) (fun j ↦ by
      rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℝ
        (Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.dualBasis]
      simpa [s2BasicInvariants, s2CoordIso] using s2Poly_isHomogeneous j)
    s2BasicInvariants_bijective
  simpa [Fin.sum_univ_two] using h

end WitnessS2

end Papers.arxiv_2107_08081
