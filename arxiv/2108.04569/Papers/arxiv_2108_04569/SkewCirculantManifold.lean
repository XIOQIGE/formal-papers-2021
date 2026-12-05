module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Dokuzova, "Curvature properties of
   Riemannian manifolds with skew-circulant structures", arXiv:2108.04569,
   https://arxiv.org/abs/2108.04569. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2108_04569.SBasisAngles
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth Skew-Circulant Structures and Curvature Invariance

This module formalizes smooth right skew-circulant `(1, 1)` tensor structures `(M, g, S)`,
their associated almost complex structures `J = S²`, and the curvature invariance hierarchy
`\nabla S = 0 \implies \eqref{R1} \implies \eqref{R} \implies J \in \mathcal{L}_3` from
Section 2 (``) of Iva Dokuzova, *Curvature properties of Riemannian manifolds with
skew-circulant structures* (`arXiv:2108.04569v1`).

## Main declarations

* `Papers.arxiv_2108_04569.SmoothSkewCirculantStructure`: smooth section `S` of the tangent
  endomorphism bundle admitting a right skew-circulant frame on every tangent space and acting
  fiberwise as an isometry with respect to the Riemannian metric `g`.
* `Papers.arxiv_2108_04569.SmoothSkewCirculantStructure.associatedAlmostComplex`: the associated
  smooth almost complex structure `J = S²` (`TauCeti.SmoothAlmostComplexStructure`).
* `Papers.arxiv_2108_04569.SmoothSkewCirculantStructure.const` and `euclideanFour`: constant
  and flat `ℝ⁴` realizations of `SmoothSkewCirculantStructure`.
* `Papers.arxiv_2108_04569.IsParallelSkewCirculant`, `HasPartialCurvatureInvariance`,
  `HasCurvatureInvariance`, and `HasGrayL3Identity`: the parallelism condition `\nabla S = 0`,
  partial curvature invariance `\eqref{R1}`, full curvature invariance `\eqref{R}`, and Gray's
  `\mathcal{L}_3` identity for `J = S²` (Remark 2.1).

## Source correspondence

* Section `sec:1` (`\eqref{S}`, `\eqref{q4}`, `\eqref{2.1}`, `\eqref{R1}`, `\eqref{R}`, and the
  remark on `J = S²` and Gray's class `\mathcal{L}_3`).

## Formalization Notes

None.
-/

public section

open Bundle FiberBundle InnerProductGeometry Matrix
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_04569

/-! ### Smooth skew-circulant structures on Riemannian manifolds -/

section SmoothStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A smooth skew-circulant structure on a Riemannian manifold `M` is a smooth section `S` of the
tangent endomorphism bundle admitting a right skew-circulant frame on every tangent fiber and
acting fiberwise as a linear isometry with respect to the Riemannian metric. -/
structure SmoothSkewCirculantStructure (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)] where
  /-- The underlying smooth section of the tangent endomorphism bundle. -/
  toEndomorphism :
    ContMDiffSection I (E →L[ℝ] E) ∞ (fun p : M ↦ TangentSpace I p →L[ℝ] TangentSpace I p)
  /-- Existence at each point of a tangent-space basis in which the endomorphism has the canonical
  right skew-circulant matrix. -/
  exists_isSkewCirculantFrame :
    ∀ p : M, ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I p),
      IsSkewCirculantFrame (toEndomorphism p) b
  /-- Fiberwise isometric compatibility with the Riemannian inner product on each tangent space. -/
  inner_map_eq :
    ∀ (p : M) (u v : TangentSpace I p), ⟪toEndomorphism p u, toEndomorphism p v⟫_ℝ = ⟪u, v⟫_ℝ

namespace SmoothSkewCirculantStructure

variable {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- Coercion to the fiberwise continuous linear endomorphism `S p`. -/
instance : CoeFun (SmoothSkewCirculantStructure I M)
    (fun _ ↦ (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p) := ⟨fun S p ↦ S.toEndomorphism p⟩

/-- Evaluating `toEndomorphism` at `p` agrees with the `CoeFun` application `S p`. -/
theorem toEndomorphism_apply (S : SmoothSkewCirculantStructure I M) (p : M) :
    S.toEndomorphism p = S p := by rfl

/-- `toEndomorphism` determines a `SmoothSkewCirculantStructure`. -/
theorem toEndomorphism_injective :
    Function.Injective
      (toEndomorphism : SmoothSkewCirculantStructure I M →
        ContMDiffSection I (E →L[ℝ] E) ∞
          (fun p : M ↦ TangentSpace I p →L[ℝ] TangentSpace I p)) := by
  rintro ⟨S₁, _, _⟩ ⟨S₂, _, _⟩ h; subst h; rfl

/-- Two smooth skew-circulant structures agreeing on every tangent vector are equal. -/
@[ext]
theorem ext {S₁ S₂ : SmoothSkewCirculantStructure I M}
    (h : ∀ (p : M) (v : TangentSpace I p), S₁ p v = S₂ p v) : S₁ = S₂ := by
  apply toEndomorphism_injective; ext p v; exact h p v

/-- Every tangent space admits a right skew-circulant frame for `S p`. -/
theorem exists_frame (S : SmoothSkewCirculantStructure I M) (p : M) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I p), IsSkewCirculantFrame (S p) b :=
  S.exists_isSkewCirculantFrame p

/-- Every tangent space of `(M, g, S)` has real dimension `4`. -/
theorem finrank_tangentSpace_eq_four (S : SmoothSkewCirculantStructure I M) (p : M) :
    Module.finrank ℝ (TangentSpace I p) = 4 :=
  finrank_eq_four_of_exists_isSkewCirculantFrame (S.exists_frame p)

/-- Every tangent space of `(M, g, S)` is finite-dimensional. -/
theorem finiteDimensional_tangentSpace (S : SmoothSkewCirculantStructure I M) (p : M) :
    FiniteDimensional ℝ (TangentSpace I p) :=
  finiteDimensional_of_exists_isSkewCirculantFrame (S.exists_frame p)

/-- Pointwise fourth-power identity `S⁴ = -id` on each tangent space. -/
@[simp] theorem pow_four_eq_neg_id (S : SmoothSkewCirculantStructure I M) (p : M) :
    ((S p).comp (S p)).comp ((S p).comp (S p)) = -ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  obtain ⟨b, hb⟩ := S.exists_frame p; exact hb.comp_four_eq_neg_id

/-- Applying `S p` four times to any tangent vector yields its negation. -/
@[simp] theorem apply_four (S : SmoothSkewCirculantStructure I M) (p : M) (v : TangentSpace I p) :
    S p (S p (S p (S p v))) = -v := by obtain ⟨b, hb⟩ := S.exists_frame p; exact hb.apply_four v

/-- `S p` preserves the Riemannian inner product on each tangent space. -/
@[simp] theorem inner_apply_eq (S : SmoothSkewCirculantStructure I M) (p : M)
    (u v : TangentSpace I p) : ⟪S p u, S p v⟫_ℝ = ⟪u, v⟫_ℝ := S.inner_map_eq p u v

/-- `S p` preserves the Riemannian norm on each tangent space. -/
@[simp] theorem norm_apply_eq (S : SmoothSkewCirculantStructure I M) (p : M)
    (v : TangentSpace I p) : ‖S p v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, S.inner_apply_eq]

section Regularity

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Applying a smooth skew-circulant structure along a `C^n` map `b` preserves `C^n` regularity. -/
theorem contMDiff_apply {n : ℕ∞ω} [ENat.LEInfty n] (S : SmoothSkewCirculantStructure I M)
    {b : N → M} {V : ∀ y : N, TangentSpace I (b y)}
    (hV : ContMDiff I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (V y))) :
    ContMDiff I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (S (b y) (V y))) :=
  ((S.toEndomorphism.contMDiff.of_le ENat.LEInfty.out).comp
    ((contMDiff_proj (TangentSpace I)).comp hV)).clm_bundle_apply hV

/-- Applying a smooth skew-circulant structure preserves differentiability at a point. -/
theorem mdifferentiableAt_apply (S : SmoothSkewCirculantStructure I M) {b : N → M} {y₀ : N}
    {V : ∀ y : N, TangentSpace I (b y)}
    (hV : MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (V y)) y₀) :
    MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (S (b y) (V y))) y₀ :=
  ((S.toEndomorphism.contMDiff.mdifferentiableAt (by simp)).comp y₀
    ((mdifferentiableAt_totalSpace _ _).1 hV).1).clm_bundle_apply hV

end Regularity

/-- The associated smooth almost complex structure `J = S²` of `S`. -/
def associatedAlmostComplex (S : SmoothSkewCirculantStructure I M) :
    TauCeti.SmoothAlmostComplexStructure I M where
  toEndomorphism := S.toEndomorphism.clmComp S.toEndomorphism
  square_neg p := by rw [ContMDiffSection.clmComp_apply]; exact S.pow_four_eq_neg_id p

@[simp]
theorem associatedAlmostComplex_toEndomorphism_apply (S : SmoothSkewCirculantStructure I M)
    (p : M) : S.associatedAlmostComplex.toEndomorphism p = (S p).comp (S p) := by
  rw [associatedAlmostComplex, ContMDiffSection.clmComp_apply]

/-- Evaluating `S.associatedAlmostComplex` applies `S p` twice. -/
theorem associatedAlmostComplex_apply (S : SmoothSkewCirculantStructure I M) (p : M)
    (v : TangentSpace I p) : S.associatedAlmostComplex p v = S p (S p v) := by
  change (S.associatedAlmostComplex.toEndomorphism p) v = _
  rw [associatedAlmostComplex_toEndomorphism_apply]; rfl

/-- The associated almost complex structure `J = S²` is fiberwise isometric. -/
theorem inner_associatedAlmostComplex_eq (S : SmoothSkewCirculantStructure I M) (p : M)
    (u v : TangentSpace I p) :
    ⟪S.associatedAlmostComplex p u, S.associatedAlmostComplex p v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [associatedAlmostComplex_apply, associatedAlmostComplex_apply, S.inner_apply_eq,
    S.inner_apply_eq]

/-- Every tangent space of `(M, g, S)` admits an orthonormal `S`-basis. -/
theorem exists_orthonormal_sBasis_at (S : SmoothSkewCirculantStructure I M) (p : M) :
    ∃ x : TangentSpace I p,
      InducesSBasis (S p) x ∧ Orthonormal ℝ ![S p (S p (S p x)), S p (S p x), S p x, x] :=
  exists_orthonormal_sBasis (S.exists_frame p) (S.inner_apply_eq p)

/-- Constant `SmoothSkewCirculantStructure` on a self-modelled real inner product space `W`. -/
def const {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Sc : W →L[ℝ] W) (hb : ∃ b : Module.Basis (Fin 4) ℝ W, IsSkewCirculantFrame Sc b)
    (hiso : ∀ u v : W, ⟪Sc u, Sc v⟫_ℝ = ⟪u, v⟫_ℝ) :
    SmoothSkewCirculantStructure (modelWithCornersSelf ℝ W) W where
  toEndomorphism :=
    ⟨fun _ ↦ Sc, fun p ↦ by
      rw [contMDiffAt_hom_bundle]
      exact ⟨contMDiffAt_id, by simpa [inCoordinates_tangent_bundle_core_model_space] using
        (contMDiffAt_const (x := p) (c := Sc))⟩⟩
  exists_isSkewCirculantFrame p := by
    obtain ⟨b, h⟩ := hb
    exact ⟨b, (isSkewCirculantFrame_iff (W := TangentSpace 𝓘(ℝ, W) p) _ b).mpr
      ((isSkewCirculantFrame_iff Sc b).mp h)⟩
  inner_map_eq _ u v := hiso u v

@[simp]
theorem const_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Sc : W →L[ℝ] W) (hb : ∃ b : Module.Basis (Fin 4) ℝ W, IsSkewCirculantFrame Sc b)
    (hiso : ∀ u v : W, ⟪Sc u, Sc v⟫_ℝ = ⟪u, v⟫_ℝ) (p : W) :
    const Sc hb hiso p = Sc := by rfl

/-- Canonical right skew-circulant linear operator on `EuclideanSpace ℝ (Fin 4)`. -/
def euclideanSkewCirculantCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis skewCirculantMatrix)

/-- The standard basis of `EuclideanSpace ℝ (Fin 4)` is a right skew-circulant frame for
`euclideanSkewCirculantCLM`. -/
theorem isSkewCirculantFrame_euclidean :
    IsSkewCirculantFrame euclideanSkewCirculantCLM
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  rw [isSkewCirculantFrame_iff_toMatrix]; simp [euclideanSkewCirculantCLM]

/-- `euclideanSkewCirculantCLM` preserves the Euclidean inner product on `ℝ⁴`. -/
theorem inner_euclideanSkewCirculantCLM (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪euclideanSkewCirculantCLM u, euclideanSkewCirculantCLM v⟫_ℝ = ⟪u, v⟫_ℝ := by
  refine (isSkewCirculantFrame_euclidean.forall_inner_map_iff_gram.mpr ?_) u v
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have horth : Orthonormal ℝ ⇑e := by simp [e]
  have hpair := orthonormal_iff_ite.mp horth
  have h00 : ⟪e 0, e 0⟫_ℝ = 1 := by rw [hpair 0 0]; simp
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := by rw [hpair 0 1]; simp
  change Matrix.gram ℝ e = skewCirculantGram ⟪e 0, e 0⟫_ℝ ⟪e 0, e 1⟫_ℝ
  rw [h00, h01]
  ext i j
  rw [Matrix.gram_apply, hpair i j]
  fin_cases i <;> fin_cases j <;> simp

/-- Canonical smooth skew-circulant Riemannian structure on `EuclideanSpace ℝ (Fin 4)`. -/
def euclideanFour :
    SmoothSkewCirculantStructure
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) (EuclideanSpace ℝ (Fin 4)) :=
  const euclideanSkewCirculantCLM
    ⟨(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, isSkewCirculantFrame_euclidean⟩
    inner_euclideanSkewCirculantCLM

end SmoothSkewCirculantStructure

end SmoothStructure

/-! ### Curvature invariance under skew-circulant structures -/

section CurvatureInvariance

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- A smooth skew-circulant structure `S` is parallel with respect to `cov` (`∇ S = 0`) when
covariant differentiation commutes with `S` on all smooth vector fields. -/
def IsParallelSkewCirculant (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (S : SmoothSkewCirculantStructure I M) : Prop :=
  ∀ (X : Π q : M, TangentSpace I q), CMDiff ∞ (T% X) →
    ∀ (p : M) (v : TangentSpace I p), cov (fun q ↦ S q (X q)) p v = S p (cov X p v)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unfolded definition of `IsParallelSkewCirculant`. -/
theorem isParallelSkewCirculant_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (S : SmoothSkewCirculantStructure I M) :
    IsParallelSkewCirculant cov S = ∀ (X : Π q : M, TangentSpace I q), CMDiff ∞ (T% X) →
      ∀ (p : M) (v : TangentSpace I p), cov (fun q ↦ S q (X q)) p v = S p (cov X p v) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =]
theorem isParallelSkewCirculant_iff (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (S : SmoothSkewCirculantStructure I M) :
    IsParallelSkewCirculant cov S ↔ ∀ (X : Π q : M, TangentSpace I q), CMDiff ∞ (T% X) →
      ∀ (p : M) (v : TangentSpace I p), cov (fun q ↦ S q (X q)) p v = S p (cov X p v) := by rfl

section Defs

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Partial `S`-invariance of the `(0, 4)` Riemann curvature tensor at `p` (`\eqref{R1}`). -/
def HasPartialCurvatureInvarianceAt (S : SmoothSkewCirculantStructure I M) (p : M) : Prop :=
  ∀ x y z u : TangentSpace I p,
    cov.riemannCurvatureTensor p x y (S p z) (S p u) = cov.riemannCurvatureTensor p x y z u

/-- Unfolded definition of `HasPartialCurvatureInvarianceAt`. -/
theorem hasPartialCurvatureInvarianceAt_def (S : SmoothSkewCirculantStructure I M) (p : M) :
    HasPartialCurvatureInvarianceAt cov S p = ∀ x y z u : TangentSpace I p,
      cov.riemannCurvatureTensor p x y (S p z) (S p u) = cov.riemannCurvatureTensor p x y z u := by
  rfl

@[simp, grind =] theorem hasPartialCurvatureInvarianceAt_iff
    (S : SmoothSkewCirculantStructure I M) (p : M) : HasPartialCurvatureInvarianceAt cov S p ↔
      ∀ x y z u : TangentSpace I p, cov.riemannCurvatureTensor p x y (S p z) (S p u) =
        cov.riemannCurvatureTensor p x y z u := by rfl

/-- Global partial `S`-invariance of the `(0, 4)` Riemann curvature tensor across `M`. -/
def HasPartialCurvatureInvariance (S : SmoothSkewCirculantStructure I M) : Prop :=
  ∀ p : M, HasPartialCurvatureInvarianceAt cov S p

/-- Unfolded definition of `HasPartialCurvatureInvariance`. -/
theorem hasPartialCurvatureInvariance_def (S : SmoothSkewCirculantStructure I M) :
    HasPartialCurvatureInvariance cov S = ∀ p : M, HasPartialCurvatureInvarianceAt cov S p := by
  rfl

@[simp, grind =] theorem hasPartialCurvatureInvariance_iff
    (S : SmoothSkewCirculantStructure I M) :
    HasPartialCurvatureInvariance cov S ↔ ∀ p : M, HasPartialCurvatureInvarianceAt cov S p := by rfl

/-- Full `S`-invariance of the `(0, 4)` Riemann curvature tensor at `p` (`\eqref{R}`). -/
def HasCurvatureInvarianceAt (S : SmoothSkewCirculantStructure I M) (p : M) : Prop :=
  ∀ x y z u : TangentSpace I p,
    cov.riemannCurvatureTensor p (S p x) (S p y) (S p z) (S p u) =
      cov.riemannCurvatureTensor p x y z u

/-- Unfolded definition of `HasCurvatureInvarianceAt`. -/
theorem hasCurvatureInvarianceAt_def (S : SmoothSkewCirculantStructure I M) (p : M) :
    HasCurvatureInvarianceAt cov S p = ∀ x y z u : TangentSpace I p,
      cov.riemannCurvatureTensor p (S p x) (S p y) (S p z) (S p u) =
        cov.riemannCurvatureTensor p x y z u := by rfl

@[simp, grind =] theorem hasCurvatureInvarianceAt_iff
    (S : SmoothSkewCirculantStructure I M) (p : M) : HasCurvatureInvarianceAt cov S p ↔
      ∀ x y z u : TangentSpace I p, cov.riemannCurvatureTensor p (S p x) (S p y) (S p z) (S p u) =
        cov.riemannCurvatureTensor p x y z u := by rfl

/-- Global full `S`-invariance of the `(0, 4)` Riemann curvature tensor across `M`. -/
def HasCurvatureInvariance (S : SmoothSkewCirculantStructure I M) : Prop :=
  ∀ p : M, HasCurvatureInvarianceAt cov S p

/-- Unfolded definition of `HasCurvatureInvariance`. -/
theorem hasCurvatureInvariance_def (S : SmoothSkewCirculantStructure I M) :
    HasCurvatureInvariance cov S = ∀ p : M, HasCurvatureInvarianceAt cov S p := by rfl

@[simp, grind =] theorem hasCurvatureInvariance_iff
    (S : SmoothSkewCirculantStructure I M) :
    HasCurvatureInvariance cov S ↔ ∀ p : M, HasCurvatureInvarianceAt cov S p := by rfl

/-- Gray's `𝓛₃` curvature identity at `p` for a smooth almost complex structure `J`. -/
def HasGrayL3IdentityAt (J : TauCeti.SmoothAlmostComplexStructure I M) (p : M) : Prop :=
  ∀ x y z u : TangentSpace I p,
    cov.riemannCurvatureTensor p (J p x) (J p y) (J p z) (J p u) =
      cov.riemannCurvatureTensor p x y z u

/-- Unfolded definition of `HasGrayL3IdentityAt`. -/
theorem hasGrayL3IdentityAt_def (J : TauCeti.SmoothAlmostComplexStructure I M) (p : M) :
    HasGrayL3IdentityAt cov J p = ∀ x y z u : TangentSpace I p,
      cov.riemannCurvatureTensor p (J p x) (J p y) (J p z) (J p u) =
        cov.riemannCurvatureTensor p x y z u := by rfl

@[simp, grind =] theorem hasGrayL3IdentityAt_iff
    (J : TauCeti.SmoothAlmostComplexStructure I M) (p : M) : HasGrayL3IdentityAt cov J p ↔
      ∀ x y z u : TangentSpace I p, cov.riemannCurvatureTensor p (J p x) (J p y) (J p z) (J p u) =
        cov.riemannCurvatureTensor p x y z u := by rfl

/-- Global Gray `𝓛₃` curvature identity for a smooth almost complex structure `J` across `M`. -/
def HasGrayL3Identity (J : TauCeti.SmoothAlmostComplexStructure I M) : Prop :=
  ∀ p : M, HasGrayL3IdentityAt cov J p

/-- Unfolded definition of `HasGrayL3Identity`. -/
theorem hasGrayL3Identity_def (J : TauCeti.SmoothAlmostComplexStructure I M) :
    HasGrayL3Identity cov J = ∀ p : M, HasGrayL3IdentityAt cov J p := by rfl

@[simp, grind =] theorem hasGrayL3Identity_iff (J : TauCeti.SmoothAlmostComplexStructure I M) :
    HasGrayL3Identity cov J ↔ ∀ p : M, HasGrayL3IdentityAt cov J p := by rfl

end Defs

section Theorems

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Iterated `S²`-invariance of the Riemann curvature tensor from `HasCurvatureInvarianceAt`. -/
theorem HasCurvatureInvarianceAt.apply_sq {S : SmoothSkewCirculantStructure I M} {p : M}
    (h : HasCurvatureInvarianceAt cov S p) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p (S p (S p x)) (S p (S p y)) (S p (S p z)) (S p (S p u)) =
      cov.riemannCurvatureTensor p x y z u := by
  rw [h (S p x) (S p y) (S p z) (S p u), h x y z u]

/-- Iterated `S³`-invariance of the Riemann curvature tensor from `HasCurvatureInvarianceAt`. -/
theorem HasCurvatureInvarianceAt.apply_cube {S : SmoothSkewCirculantStructure I M} {p : M}
    (h : HasCurvatureInvarianceAt cov S p) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p (S p (S p (S p x))) (S p (S p (S p y)))
        (S p (S p (S p z))) (S p (S p (S p u))) =
      cov.riemannCurvatureTensor p x y z u := by
  rw [h (S p (S p x)) (S p (S p y)) (S p (S p z)) (S p (S p u)), h.apply_sq x y z u]

/-- If `S` is parallel with respect to `cov`, the `(1, 3)` curvature tensor commutes with `S` in
its third argument. -/
theorem IsParallelSkewCirculant.curvatureTensor_apply_eq {S : SmoothSkewCirculantStructure I M}
    (hpar : IsParallelSkewCirculant cov S) (p : M) (x y z : TangentSpace I p) :
    cov.curvatureTensor p x y (S p z) = S p (cov.curvatureTensor p x y z) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ x
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  let SZ : Π q : M, TangentSpace I q := fun q ↦ S q (Z q)
  have hSZ : CMDiff ∞ (T% SZ) := S.contMDiff_apply (b := id) hZ
  have hYZ : CMDiff ∞ (T% (fun q ↦ cov Z q (Y q))) := cov.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% (fun q ↦ cov Z q (X q))) := cov.contMDiff_apply hX hZ
  have hfunY : (fun q ↦ cov SZ q (Y q)) = fun q ↦ S q (cov Z q (Y q)) :=
    funext fun q ↦ hpar Z hZ q (Y q)
  have hfunX : (fun q ↦ cov SZ q (X q)) = fun q ↦ S q (cov Z q (X q)) :=
    funext fun q ↦ hpar Z hZ q (X q)
  change cov.curvatureTensor p (X p) (Y p) (SZ p) = S p (cov.curvatureTensor p (X p) (Y p) (Z p))
  rw [cov.curvatureTensor_apply p hX hY hSZ, cov.curvatureTensor_apply p hX hY hZ,
    cov.curvatureOperator_apply, cov.curvatureOperator_apply, hfunY, hfunX,
    hpar _ hYZ p (X p), hpar _ hXZ p (Y p), hpar Z hZ p (VectorField.mlieBracket I X Y p),
    ← map_sub, ← map_sub]

/-- Every parallel smooth skew-circulant structure (`∇ S = 0`) satisfies partial curvature
invariance `R(x, y, S z, S u) = R(x, y, z, u)`. -/
theorem IsParallelSkewCirculant.hasPartialCurvatureInvariance
    {S : SmoothSkewCirculantStructure I M} (hpar : IsParallelSkewCirculant cov S) :
    HasPartialCurvatureInvariance cov S := by
  intro p x y z u
  rw [cov.riemannCurvatureTensor_apply, cov.riemannCurvatureTensor_apply,
    hpar.curvatureTensor_apply_eq p x y z, S.inner_apply_eq]

/-- For a metric-compatible torsion-free connection on a `C²` Riemannian bundle, partial curvature
invariance at `p` implies full curvature invariance at `p`. -/
theorem HasPartialCurvatureInvarianceAt.hasCurvatureInvarianceAt
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR1 : HasPartialCurvatureInvarianceAt cov S p) :
    HasCurvatureInvarianceAt cov S p := by
  intro x y z u
  calc
    cov.riemannCurvatureTensor p (S p x) (S p y) (S p z) (S p u)
      = cov.riemannCurvatureTensor p (S p x) (S p y) z u := hR1 (S p x) (S p y) z u
    _ = cov.riemannCurvatureTensor p z u (S p x) (S p y) :=
        CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs
          cov hcov ht p (S p x) (S p y) z u
    _ = cov.riemannCurvatureTensor p z u x y := hR1 z u x y
    _ = cov.riemannCurvatureTensor p x y z u :=
        CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs
          cov hcov ht p z u x y

/-- For a metric-compatible torsion-free connection on a `C²` Riemannian bundle, global partial
curvature invariance implies global full curvature invariance. -/
theorem HasPartialCurvatureInvariance.hasCurvatureInvariance
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M}
    (hR1 : HasPartialCurvatureInvariance cov S) :
    HasCurvatureInvariance cov S :=
  fun p ↦ (hR1 p).hasCurvatureInvarianceAt hcov ht

/-- If `(M, g, S)` satisfies full curvature invariance at `p`, then the associated almost Hermitian
structure `J = S²` satisfies Gray's `𝓛₃` curvature identity at `p`. -/
theorem HasCurvatureInvarianceAt.hasGrayL3IdentityAt_associatedAlmostComplex
    {S : SmoothSkewCirculantStructure I M} {p : M} (hR : HasCurvatureInvarianceAt cov S p) :
    HasGrayL3IdentityAt cov S.associatedAlmostComplex p := by
  intro x y z u
  simp only [SmoothSkewCirculantStructure.associatedAlmostComplex_apply]
  exact hR.apply_sq x y z u

/-- If `(M, g, S)` satisfies full curvature invariance on `M`, then the associated almost Hermitian
structure `J = S²` belongs to Gray's class `𝓛₃` across `M`. -/
theorem HasCurvatureInvariance.hasGrayL3Identity_associatedAlmostComplex
    {S : SmoothSkewCirculantStructure I M} (hR : HasCurvatureInvariance cov S) :
    HasGrayL3Identity cov S.associatedAlmostComplex :=
  fun p ↦ (hR p).hasGrayL3IdentityAt_associatedAlmostComplex

end Theorems

end CurvatureInvariance

end Papers.arxiv_2108_04569

end
