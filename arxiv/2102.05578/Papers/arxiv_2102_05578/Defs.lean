module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.PointwiseG2
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Manifold $G_2$-Structures, Smooth Form Decompositions, and Flat $\mathbb{R}^7$ Model

Builds manifold-level $G_2$-structure predicates, smooth $G_2$ exterior-form decompositions
(`main.tex` L926–941), and the flat Euclidean $G_2$-manifold model on `EuclideanSpace ℝ (Fin 7)`
over `TauCeti`'s smooth differential form, Hodge star, and Levi-Civita APIs and
`Papers.«arxiv-2102.05578».PointwiseG2`.

## Main declarations

- Manifold $G_2$-structures on oriented Riemannian $7$-manifolds:
  `IsG2Form`, `IsG2Structure`, `IsClosedG2Structure`, `IsTorsionFreeG2`,
  `covariantDerivForm3`, `IsParallelG2`, `isParallelG2_implies_isClosedG2Structure`.
- Smooth $G_2$ decompositions and projectors (`main.tex` L926–941, L983–984):
  `wedgeStarTwo`, `wedgeStarTwo_sq`, `lambdaTwo1`, `lambdaTwo2`, `projTwo1`, `projTwo2`,
  `isCompl_lambdaTwo1_lambdaTwo2`, `mem_lambdaTwo2_iff_wedge_dual`,
  `lambdaThree1`, `lambdaThree2`, `lambdaThree3`,
  `lambdaFour1`, `lambdaFour2`, `lambdaFour3`.
- Flat Euclidean $G_2$ model:
  `stdFlatOrientation7`, `stdFlatG2Form`, `isG2Structure_stdFlatG2Form`,
  `isParallelG2_stdFlatG2Form`, `isClosedG2Structure_stdFlatG2Form`,
  `isTorsionFreeG2_stdFlatG2Form`.

## Source correspondence

- `main.tex` L279–281, L404–408: `IsG2Form`, `IsG2Structure`, `IsTorsionFreeG2`, `IsParallelG2`,
  `stdFlatOrientation7`, `stdFlatG2Form`.
- `main.tex` L926–941, L983–984: `wedgeStarTwo`, `lambdaTwo1`, `lambdaTwo2`, `projTwo1`,
  `projTwo2`, `lambdaThree1`, `lambdaThree2`, `lambdaThree3`, `lambdaFour1`, `lambdaFour2`,
  `lambdaFour3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti SpecialHolonomy Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Smooth $3$-form covariant derivative and `Λ³_{(1)}(M)` -/

section CovariantDerivForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Covariant derivative `(∇_X φ)(Y, Z, W)` of a smooth $3$-form with respect to a tangent
connection `cov`. -/
def covariantDerivForm3 (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (φ : SmoothForm I M ℝ 3) (X Y Z W : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ φ.1 y ![Y y, Z y, W y]) x (X x) -
    φ.1 x ![cov Y x (X x), Z x, W x] -
    φ.1 x ![Y x, cov Z x (X x), W x] -
    φ.1 x ![Y x, Z x, cov W x (X x)]

theorem covariantDerivForm3_def (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (φ : SmoothForm I M ℝ 3) (X Y Z W : Π y : M, TangentSpace I y) (x : M) :
    covariantDerivForm3 cov φ X Y Z W x =
      mvfderiv I (fun y ↦ φ.1 y ![Y y, Z y, W y]) x (X x) -
        φ.1 x ![cov Y x (X x), Z x, W x] -
        φ.1 x ![Y x, cov Z x (X x), W x] -
        φ.1 x ![Y x, Z x, cov W x (X x)] :=
  covariantDerivForm3.eq_def cov φ X Y Z W x

/-- Smooth $3$-form subspace `Λ³_{(1)}(M) = {f φ | f ∈ C^∞(M)}` (`main.tex` L935). -/
def lambdaThree1 (φ : SmoothForm I M ℝ 3) : Submodule ℝ (SmoothForm I M ℝ 3) where
  carrier := {γ | ∃ f : C^∞⟮I, M; ℝ⟯, SmoothForm.funSMulₗ f φ = γ}
  zero_mem' := ⟨ContMDiffMap.const (0 : ℝ), by
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.coe_funSMulₗ]
    change (0 : ℝ) * φ.1 x v = 0; ring⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    let fg : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ f x + g x, f.contMDiff.add g.contMDiff⟩
    refine ⟨fg, ?_⟩
    apply Subtype.ext; funext x; ext v
    change (SmoothForm.funSMulₗ fg φ).1 x v =
      (SmoothForm.funSMulₗ f φ).1 x v + (SmoothForm.funSMulₗ g φ).1 x v
    rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
    change (f x + g x) * φ.1 x v = f x * φ.1 x v + g x * φ.1 x v
    ring
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    let cf : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ c * f x, contMDiff_const.mul f.contMDiff⟩
    refine ⟨cf, ?_⟩
    apply Subtype.ext; funext x; ext v
    change (SmoothForm.funSMulₗ cf φ).1 x v = c * (SmoothForm.funSMulₗ f φ).1 x v
    rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
    change (c * f x) * φ.1 x v = c * (f x * φ.1 x v)
    ring

@[simp]
theorem mem_lambdaThree1_iff (φ γ : SmoothForm I M ℝ 3) :
    γ ∈ lambdaThree1 φ ↔ ∃ f : C^∞⟮I, M; ℝ⟯, SmoothForm.funSMulₗ f φ = γ :=
  Iff.rfl

end CovariantDerivForm

/-! ### Metric-independent $4$-form subspace `Λ⁴_{(2)}(M)` -/

section SmoothFormWedge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth $4$-form subspace `Λ⁴_{(2)}(M) = {α ∧ φ | α ∈ Λ¹(M)}` (`main.tex` L939). -/
def lambdaFour2 (φ : SmoothForm I M ℝ 3) : Submodule ℝ (SmoothForm I M ℝ 4) :=
  LinearMap.range (SmoothForm.wedge.flip φ)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem mem_lambdaFour2_iff (φ : SmoothForm I M ℝ 3) (ξ : SmoothForm I M ℝ 4) :
    ξ ∈ lambdaFour2 φ ↔ ∃ α : SmoothForm I M ℝ 1, SmoothForm.wedge α φ = ξ := by
  simp only [lambdaFour2, LinearMap.mem_range, LinearMap.flip_apply]

end SmoothFormWedge

/-! ### Manifold $G_2$-structures and pointwise/closed predicates -/

section ManifoldG2Basic

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A $3$-form `η` on `TangentSpace I x` is a $G_2$-form compatible with the metric and
orientation `o` if there is an orientation-preserving linear isometry equivalence
`TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7)` pulling back `paperStdG2Form` to `η`. -/
def IsG2Form (o : Manifold.Orientation I M (Fin 7)) (x : M)
    (η : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) : Prop :=
  ∃ e : TangentSpace I x ≃ₗᵢ[ℝ] V₇,
    let _ := o.fact_finrank_tangentSpace x
    _root_.Orientation.map (Fin 7) e.toLinearEquiv (o.orientationAt x) = stdOrientation7 ∧
      η = paperStdG2Form.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap

theorem isG2Form_def (o : Manifold.Orientation I M (Fin 7)) (x : M)
    (η : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ) :
    IsG2Form o x η ↔
      ∃ e : TangentSpace I x ≃ₗᵢ[ℝ] V₇,
        let _ := o.fact_finrank_tangentSpace x
        _root_.Orientation.map (Fin 7) e.toLinearEquiv (o.orientationAt x) = stdOrientation7 ∧
          η = paperStdG2Form.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap :=
  Iff.rfl

/-- A smooth $G_2$-structure on an oriented Riemannian $7$-manifold `(M, g, o)`. -/
def IsG2Structure (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) : Prop :=
  ∀ x : M, IsG2Form o x (φ.1 x)

theorem isG2Structure_def (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsG2Structure o φ ↔ ∀ x : M, IsG2Form o x (φ.1 x) :=
  Iff.rfl

/-- A closed $G_2$-structure: `IsG2Structure o φ` with `dφ = 0`. -/
def IsClosedG2Structure (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) : Prop :=
  IsG2Structure o φ ∧ mextDerivₗ I 3 φ = 0

theorem isClosedG2Structure_def (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) :
    IsClosedG2Structure o φ ↔ IsG2Structure o φ ∧ mextDerivₗ I 3 φ = 0 :=
  Iff.rfl

end ManifoldG2Basic

/-! ### Smooth $G_2$-structures, torsion-freeness, parallelism, and form decompositions -/

section ManifoldG2Smooth

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A torsion-free $G_2$-structure: `dφ = 0` and `d(⋆φ) = 0`. -/
def IsTorsionFreeG2 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) : Prop :=
  IsG2Structure o φ ∧ mextDerivₗ I 3 φ = 0 ∧
    mextDerivₗ I 4 (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ) = 0

theorem isTorsionFreeG2_def (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsTorsionFreeG2 o φ ↔
      IsG2Structure o φ ∧ mextDerivₗ I 3 φ = 0 ∧
        mextDerivₗ I 4 (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ) = 0 :=
  Iff.rfl

/-- Every torsion-free $G_2$-structure is closed. -/
theorem IsTorsionFreeG2.toIsClosedG2Structure {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (h : IsTorsionFreeG2 o φ) : IsClosedG2Structure o φ :=
  ⟨h.1, h.2.1⟩

/-- A parallel $G_2$-structure (`∇φ = 0` for the Levi-Civita connection). -/
def IsParallelG2 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) : Prop :=
  IsG2Structure o φ ∧
    ∀ (x : M) (X Y Z W : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
        covariantDerivForm3 (CovariantDerivative.leviCivitaConnection I M) φ X Y Z W x = 0

theorem isParallelG2_def (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsParallelG2 o φ ↔
      IsG2Structure o φ ∧
        ∀ (x : M) (X Y Z W : Π y : M, TangentSpace I y),
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
            covariantDerivForm3 (CovariantDerivative.leviCivitaConnection I M) φ X Y Z W x = 0 :=
  Iff.rfl

/-- The smooth $G_2$ operator `T(β) = ⋆(φ ∧ β)` on smooth $2$-forms. -/
def wedgeStarTwo (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    SmoothForm I M ℝ 2 →ₗ[ℝ] SmoothForm I M ℝ 2 :=
  (SmoothForm.hodgeStar o (by norm_num : 5 + 2 = 7)).comp (SmoothForm.wedge φ)

@[simp]
theorem wedgeStarTwo_apply (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (β : SmoothForm I M ℝ 2) :
    wedgeStarTwo o φ β =
      SmoothForm.hodgeStar o (by norm_num : 5 + 2 = 7) (SmoothForm.wedge φ β) := by
  rw [wedgeStarTwo]; rfl

/-- Pointwise evaluation of `wedgeStarTwo` via a $G_2$-frame at `x`. -/
theorem wedgeStarTwo_apply_at_g2Frame {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} {x : M} (e : TangentSpace I x ≃ₗᵢ[ℝ] V₇)
    (he : let _ := o.fact_finrank_tangentSpace x
      _root_.Orientation.map (Fin 7) e.toLinearEquiv (o.orientationAt x) = stdOrientation7)
    (hφ : φ.1 x = paperStdG2Form.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap)
    (β : SmoothForm I M ℝ 2) :
    (wedgeStarTwo o φ β).1 x =
      ContinuousAlternatingMap.compContinuousLinearMap
        (paperWedgeStarTwo
          ((β.1 x).compContinuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap))
        e.toLinearIsometry.toContinuousLinearMap := by
  let _ := o.fact_finrank_tangentSpace x
  let eL := e.toLinearIsometry.toContinuousLinearMap
  let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
  rw [wedgeStarTwo_apply, SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, SmoothForm.coe_wedge,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def, hφ]
  have hβ : β.1 x = ((β.1 x).compContinuousLinearMap eSL).compContinuousLinearMap eL :=
    (compCLM_symm_comp e (β.1 x)).symm
  conv_lhs =>
    arg 2; arg 2; rw [hβ]
  rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    formHodgeStar_compLinearIsometryEquiv (o.orientationAt x) stdOrientation7 e he
      (by rw [o.finrank_tangentSpace_eq]; norm_num) (by simp : 5 + 2 = finrank ℝ V₇),
    ← paperWedgeStarTwo_apply]

/-- Minimal polynomial `T(T(β)) = -T(β) + 2 • β` on any manifold with a $G_2$-structure. -/
theorem wedgeStarTwo_sq {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2Structure o φ) (β : SmoothForm I M ℝ 2) :
    wedgeStarTwo o φ (wedgeStarTwo o φ β) = -wedgeStarTwo o φ β + (2 : ℝ) • β := by
  apply Subtype.ext; funext x
  obtain ⟨e, he, hfx⟩ := hφ x
  rw [wedgeStarTwo_apply_at_g2Frame e he hfx, wedgeStarTwo_apply_at_g2Frame e he hfx]
  simp only [compCLM_comp_symm e, paperWedgeStarTwo_sq, compCLM_add, compCLM_neg, compCLM_smul]
  rw [← wedgeStarTwo_apply_at_g2Frame e he hfx, compCLM_symm_comp e]
  rfl

/-- The smooth $7$-dimensional eigenspace `Λ²_{(1)}(M) = {β | ⋆(φ ∧ β) = -2 β}`
(`main.tex` L933). -/
def lambdaTwo1 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Submodule ℝ (SmoothForm I M ℝ 2) :=
  Module.End.eigenspace (wedgeStarTwo o φ) (-2)

/-- The smooth $14$-dimensional eigenspace `Λ²_{(2)}(M) = {β | ⋆(φ ∧ β) = β}`
(`main.tex` L934). -/
def lambdaTwo2 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Submodule ℝ (SmoothForm I M ℝ 2) :=
  Module.End.eigenspace (wedgeStarTwo o φ) 1

@[simp]
theorem mem_lambdaTwo1_iff (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (β : SmoothForm I M ℝ 2) :
    β ∈ lambdaTwo1 o φ ↔ wedgeStarTwo o φ β = (-2 : ℝ) • β :=
  Module.End.mem_eigenspace_iff

@[simp]
theorem mem_lambdaTwo2_iff (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (β : SmoothForm I M ℝ 2) :
    β ∈ lambdaTwo2 o φ ↔ wedgeStarTwo o φ β = β := by
  rw [lambdaTwo2, Module.End.mem_eigenspace_iff, one_smul]

/-- Projector `β ↦ (1/3)(β - ⋆(φ ∧ β))` onto `Λ²_{(1)}(M)` (`main.tex` L983). -/
def projTwo1 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    SmoothForm I M ℝ 2 →ₗ[ℝ] SmoothForm I M ℝ 2 :=
  (1 / 3 : ℝ) • (LinearMap.id - wedgeStarTwo o φ)

/-- Projector `β ↦ (1/3)(2β + ⋆(φ ∧ β))` onto `Λ²_{(2)}(M)` (`main.tex` L984). -/
def projTwo2 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    SmoothForm I M ℝ 2 →ₗ[ℝ] SmoothForm I M ℝ 2 :=
  (1 / 3 : ℝ) • ((2 : ℝ) • LinearMap.id + wedgeStarTwo o φ)

theorem projTwo1_apply (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (β : SmoothForm I M ℝ 2) :
    projTwo1 o φ β = (1 / 3 : ℝ) • (β - wedgeStarTwo o φ β) := by
  rw [projTwo1.eq_def]; rfl

theorem projTwo2_apply (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (β : SmoothForm I M ℝ 2) :
    projTwo2 o φ β = (1 / 3 : ℝ) • ((2 : ℝ) • β + wedgeStarTwo o φ β) := by
  rw [projTwo2.eq_def]; rfl

/-- The two $G_2$ projectors sum to the identity on smooth $2$-forms. -/
theorem projTwo1_add_projTwo2 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (β : SmoothForm I M ℝ 2) :
    projTwo1 o φ β + projTwo2 o φ β = β := by
  rw [projTwo1_apply, projTwo2_apply]; module

/-- `projTwo1` lands in `lambdaTwo1`. -/
theorem projTwo1_mem {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2Structure o φ) (β : SmoothForm I M ℝ 2) :
    projTwo1 o φ β ∈ lambdaTwo1 o φ := by
  rw [mem_lambdaTwo1_iff, projTwo1_apply, map_smul, map_sub, wedgeStarTwo_sq hφ]
  module

/-- `projTwo2` lands in `lambdaTwo2`. -/
theorem projTwo2_mem {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2Structure o φ) (β : SmoothForm I M ℝ 2) :
    projTwo2 o φ β ∈ lambdaTwo2 o φ := by
  rw [mem_lambdaTwo2_iff, projTwo2_apply, map_smul, map_add, map_smul, wedgeStarTwo_sq hφ]
  module

/-- Direct-sum decomposition `Ω²(M) = Λ²_{(1)}(M) ⊕ Λ²_{(2)}(M)` (`main.tex` L927). -/
theorem isCompl_lambdaTwo1_lambdaTwo2 {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) :
    IsCompl (lambdaTwo1 o φ) (lambdaTwo2 o φ) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro β ⟨h1, h2⟩
    have e1 := (mem_lambdaTwo1_iff o φ β).1 h1
    have e2 := (mem_lambdaTwo2_iff o φ β).1 h2
    apply Subtype.ext; funext x; ext v
    have hv := congrArg (fun η : SmoothForm I M ℝ 2 ↦ η.1 x v) (e1.symm.trans e2)
    change (-2 : ℝ) * β.1 x v = β.1 x v at hv
    change β.1 x v = 0; linarith
  · rw [codisjoint_iff, eq_top_iff]; intro β _
    rw [← projTwo1_add_projTwo2 o φ β]
    exact Submodule.add_mem_sup (projTwo1_mem hφ β) (projTwo2_mem hφ β)

/-- Characterization `β ∈ Λ²_{(2)}(M) ↔ β ∧ ⋆φ = 0` on any $G_2$-manifold. -/
theorem mem_lambdaTwo2_iff_wedge_dual {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (β : SmoothForm I M ℝ 2) :
    β ∈ lambdaTwo2 o φ ↔
      SmoothForm.wedge β (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ) = 0 := by
  rw [mem_lambdaTwo2_iff]
  constructor
  · intro h
    apply Subtype.ext; funext x
    obtain ⟨e, he, hfx⟩ := hφ x
    let eL := e.toLinearIsometry.toContinuousLinearMap
    let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
    have hpt : (wedgeStarTwo o φ β).1 x = β.1 x :=
      congrArg (fun η : SmoothForm I M ℝ 2 ↦ η.1 x) h
    rw [wedgeStarTwo_apply_at_g2Frame e he hfx] at hpt
    have hmem : (β.1 x).compContinuousLinearMap eSL ∈ paperLambdaTwo2 := by
      rw [mem_paperLambdaTwo2_iff]
      have hc := congrArg (fun η ↦ η.compContinuousLinearMap eSL) hpt
      rw [compCLM_comp_symm e] at hc
      exact hc
    have hw := mem_paperLambdaTwo2_iff_wedge_dual.1 hmem
    have hdual : (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ).1 x =
        paperStdG2DualForm.compContinuousLinearMap eL := by
      let _ := o.fact_finrank_tangentSpace x
      rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, hfx,
        formHodgeStar_compLinearIsometryEquiv (o.orientationAt x) stdOrientation7 e he
          (by rw [o.finrank_tangentSpace_eq]; norm_num) (by simp : 3 + 4 = finrank ℝ V₇),
        paperStdG2DualForm_def]
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedge_def, hdual]
    have hβ : β.1 x = ((β.1 x).compContinuousLinearMap eSL).compContinuousLinearMap eL :=
      (compCLM_symm_comp e (β.1 x)).symm
    rw [hβ, ContinuousAlternatingMap.wedge_compContinuousLinearMap, hw]
    ext v; rfl
  · intro h
    apply Subtype.ext; funext x
    obtain ⟨e, he, hfx⟩ := hφ x
    let eL := e.toLinearIsometry.toContinuousLinearMap
    let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
    have h0 : (SmoothForm.wedge β (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ)).1 x = 0 :=
      congrArg (fun η : SmoothForm I M ℝ 6 ↦ η.1 x) h
    have hdual : (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ).1 x =
        paperStdG2DualForm.compContinuousLinearMap eL := by
      let _ := o.fact_finrank_tangentSpace x
      rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, hfx,
        formHodgeStar_compLinearIsometryEquiv (o.orientationAt x) stdOrientation7 e he
          (by rw [o.finrank_tangentSpace_eq]; norm_num) (by simp : 3 + 4 = finrank ℝ V₇),
        paperStdG2DualForm_def]
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedge_def, hdual] at h0
    have hβ : β.1 x = ((β.1 x).compContinuousLinearMap eSL).compContinuousLinearMap eL :=
      (compCLM_symm_comp e (β.1 x)).symm
    rw [hβ, ContinuousAlternatingMap.wedge_compContinuousLinearMap] at h0
    have hw : ((β.1 x).compContinuousLinearMap eSL).wedge paperStdG2DualForm = 0 := by
      have hc := congrArg (fun η ↦ η.compContinuousLinearMap eSL) h0
      rw [compCLM_comp_symm e] at hc
      rw [hc]; ext v; rfl
    have hmem := mem_paperLambdaTwo2_iff_wedge_dual.2 hw
    rw [wedgeStarTwo_apply_at_g2Frame e he hfx, mem_paperLambdaTwo2_iff.1 hmem, compCLM_symm_comp e]

/-- Smooth $3$-form subspace `Λ³_{(2)}(M) = {X ⌟ ⋆φ | X smooth vector field}` (`main.tex` L936). -/
def lambdaThree2 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Submodule ℝ (SmoothForm I M ℝ 3) where
  carrier := {γ | ∃ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) ∧
    RoughForm.interior X (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ).1 = γ.1}
  zero_mem' := ⟨0, contMDiff_zeroSection ℝ (fun x : M ↦ TangentSpace I x),
    RoughForm.interior_zero_field _⟩
  add_mem' {γ₁ γ₂} h₁ h₂ := by
    obtain ⟨X₁, hX₁, e₁⟩ := h₁
    obtain ⟨X₂, hX₂, e₂⟩ := h₂
    refine ⟨X₁ + X₂, hX₁.add_section hX₂, ?_⟩
    rw [RoughForm.interior_add_field, e₁, e₂]; rfl
  smul_mem' c {γ} h := by
    obtain ⟨X, hX, e⟩ := h
    refine ⟨c • X, contMDiff_const.smul_section hX, ?_⟩
    have hcX : (c • X : Π x : M, TangentSpace I x) = fun x ↦ c • X x := rfl
    rw [hcX, RoughForm.interior_smul_field, e]
    funext x; ext v; simp

/-- Smooth $3$-form subspace `Λ³_{(3)}(M) = {γ | φ ∧ γ = 0 ∧ ⋆φ ∧ γ = 0}` (`main.tex` L937). -/
def lambdaThree3 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Submodule ℝ (SmoothForm I M ℝ 3) where
  carrier := {γ | SmoothForm.wedge φ γ = 0 ∧
    SmoothForm.wedge (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ) γ = 0}
  zero_mem' := ⟨map_zero (SmoothForm.wedge φ),
    map_zero (SmoothForm.wedge (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ))⟩
  add_mem' {γ₁ γ₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, map_add, h₁.1, h₂.1, h₁.2, h₂.2, add_zero, and_self]
  smul_mem' c {γ} h := by
    simp only [Set.mem_ofPred_eq, map_smul, h.1, h.2, smul_zero, and_self]

/-- Smooth $4$-form subspace `Λ⁴_{(1)}(M) = {f ⋆φ | f ∈ C^∞(M)}` (`main.tex` L938). -/
def lambdaFour1 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Submodule ℝ (SmoothForm I M ℝ 4) where
  carrier := {ξ | ∃ f : C^∞⟮I, M; ℝ⟯,
    SmoothForm.funSMulₗ f (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ) = ξ}
  zero_mem' := ⟨ContMDiffMap.const (0 : ℝ), by
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.coe_funSMulₗ]
    change (0 : ℝ) * _ = 0; ring⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    let fg : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ f x + g x, f.contMDiff.add g.contMDiff⟩
    refine ⟨fg, ?_⟩
    let ψ := SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ
    apply Subtype.ext; funext x; ext v
    change (SmoothForm.funSMulₗ fg ψ).1 x v =
      (SmoothForm.funSMulₗ f ψ).1 x v + (SmoothForm.funSMulₗ g ψ).1 x v
    rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
    change (f x + g x) * ψ.1 x v = f x * ψ.1 x v + g x * ψ.1 x v
    ring
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    let cf : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ c * f x, contMDiff_const.mul f.contMDiff⟩
    refine ⟨cf, ?_⟩
    let ψ := SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ
    apply Subtype.ext; funext x; ext v
    change (SmoothForm.funSMulₗ cf ψ).1 x v = c * (SmoothForm.funSMulₗ f ψ).1 x v
    rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
    change (c * f x) * ψ.1 x v = c * (f x * ψ.1 x v)
    ring

/-- Smooth $4$-form subspace `Λ⁴_{(3)}(M) = {η | φ ∧ η = 0 ∧ φ ∧ ⋆η = 0}` (`main.tex` L940). -/
def lambdaFour3 (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Submodule ℝ (SmoothForm I M ℝ 4) where
  carrier := {η | SmoothForm.wedge φ η = 0 ∧
    SmoothForm.wedge φ (SmoothForm.hodgeStar o (by norm_num : 4 + 3 = 7) η) = 0}
  zero_mem' := ⟨map_zero (SmoothForm.wedge φ), by rw [map_zero, map_zero]⟩
  add_mem' {η₁ η₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, map_add, h₁.1, h₂.1, h₁.2, h₂.2, add_zero, and_self]
  smul_mem' c {η} h := by
    simp only [Set.mem_ofPred_eq, map_smul, h.1, h.2, smul_zero, and_self]

@[simp]
theorem mem_lambdaThree2_iff (o : Manifold.Orientation I M (Fin 7)) (φ γ : SmoothForm I M ℝ 3) :
    γ ∈ lambdaThree2 o φ ↔ ∃ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) ∧
      RoughForm.interior X (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ).1 = γ.1 :=
  Iff.rfl

@[simp]
theorem mem_lambdaThree3_iff (o : Manifold.Orientation I M (Fin 7)) (φ γ : SmoothForm I M ℝ 3) :
    γ ∈ lambdaThree3 o φ ↔ SmoothForm.wedge φ γ = 0 ∧
      SmoothForm.wedge (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ) γ = 0 :=
  Iff.rfl

@[simp]
theorem mem_lambdaFour1_iff (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (ξ : SmoothForm I M ℝ 4) :
    ξ ∈ lambdaFour1 o φ ↔ ∃ f : C^∞⟮I, M; ℝ⟯,
      SmoothForm.funSMulₗ f (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ) = ξ :=
  Iff.rfl

@[simp]
theorem mem_lambdaFour3_iff (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (ξ : SmoothForm I M ℝ 4) :
    ξ ∈ lambdaFour3 o φ ↔ SmoothForm.wedge φ ξ = 0 ∧
      SmoothForm.wedge φ (SmoothForm.hodgeStar o (by norm_num : 4 + 3 = 7) ξ) = 0 :=
  Iff.rfl

end ManifoldG2Smooth

/-! ### Parallel $G_2$-structures imply closed $G_2$-structures (`∇φ = 0 → dφ = 0`) -/

section ParallelG2Closed

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma alt3_swap01 {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) : η ![a, b, c] = -η ![b, a, c] := by
  have hs := η.map_swap ![a, b, c] (by decide : (0 : Fin 3) ≠ 1)
  have hfn : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    funext r; fin_cases r <;> rfl
  rw [hfn] at hs
  change η ![b, a, c] = -η ![a, b, c] at hs
  linarith

private lemma alt3_cyc {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V [⋀^Fin 3]→L[ℝ] ℝ) (a b c : V) : η ![a, b, c] = η ![b, c, a] := by
  have h1 := alt3_swap01 η a b c
  have h2 := η.map_swap ![b, a, c] (by decide : (1 : Fin 3) ≠ 2)
  have hfn : ![b, a, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![b, c, a] := by
    funext r; fin_cases r <;> rfl
  rw [hfn] at h2
  change η ![b, c, a] = -η ![b, a, c] at h2
  linarith

private lemma alt3_sub_first {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V [⋀^Fin 3]→L[ℝ] ℝ) (a a' b c : V) :
    η ![a - a', b, c] = η ![a, b, c] - η ![a', b, c] := by
  have hadd := η.toAlternatingMap.map_vecCons_add ![b, c] a (-a')
  have hsmul := η.toAlternatingMap.map_vecCons_smul ![b, c] (-1 : ℝ) a'
  have heq : Matrix.vecCons (a - a') ![b, c] = ![a - a', b, c] := rfl
  have heq1 : Matrix.vecCons a ![b, c] = ![a, b, c] := rfl
  have heq2 : Matrix.vecCons (-a') ![b, c] = Matrix.vecCons ((-1 : ℝ) • a') ![b, c] := by
    rw [neg_one_smul]
  have heq3 : Matrix.vecCons a' ![b, c] = ![a', b, c] := rfl
  rw [← heq, sub_eq_add_neg]
  change η.toAlternatingMap (Matrix.vecCons (a + -a') ![b, c]) =
    η.toAlternatingMap ![a, b, c] - η.toAlternatingMap ![a', b, c]
  rw [hadd, heq1, heq2, hsmul, heq3]
  ring

/-- A parallel $G_2$-structure is closed (`∇φ = 0 → dφ = 0`), proved coordinate-free from
`TauCeti.SmoothForm.mextDeriv_apply_vectorField` and Levi-Civita torsion-freeness. -/
theorem isParallelG2_implies_isClosedG2Structure {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (h : IsParallelG2 o φ) : IsClosedG2Structure o φ := by
  refine ⟨h.1, ?_⟩
  apply Subtype.ext
  funext x
  ext v
  rw [mextDerivₗ_apply]
  change mextDeriv φ.1 x v = 0
  obtain ⟨X₀, hX₀, hv0⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ (v 0)
  obtain ⟨X₁, hX₁, hv1⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ (v 1)
  obtain ⟨X₂, hX₂, hv2⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ (v 2)
  obtain ⟨X₃, hX₃, hv3⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ (v 3)
  let V : Fin 4 → (y : M) → TangentSpace I y := ![X₀, X₁, X₂, X₃]
  have hV_cmd (i : Fin 4) : CMDiff ∞ (T% (V i)) := by
    fin_cases i <;> assumption
  have hV_md (i : Fin 4) : MDiffAt (T% (V i)) x :=
    ((hV_cmd i).contMDiffAt).mdifferentiableAt (by simp)
  have hv_eq : (fun i : Fin 4 ↦ V i x) = v := by
    funext i; fin_cases i <;> simp [V, hv0, hv1, hv2, hv3]
  have hd := SmoothForm.mextDeriv_apply_vectorField (n := 2) (φ := φ) (x := x) (V := V) hV_md
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hbr {A B : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      VectorField.mlieBracket I A B x = cov B x (A x) - cov A x (B x) := by
    have ht := CovariantDerivative.torsion_apply (cov := cov) (x := x)
      ((hA.contMDiffAt (x := x)).mdifferentiableAt (by simp))
      ((hB.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    have hz : cov.torsion x (A x) (B x) = 0 := by
      rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero]
      rfl
    rw [hz] at ht
    exact (sub_eq_zero.mp ht.symm).symm
  have hd0 := h.2 x X₀ X₁ X₂ X₃ hX₀ hX₁ hX₂ hX₃
  have hd1 := h.2 x X₁ X₀ X₂ X₃ hX₁ hX₀ hX₂ hX₃
  have hd2 := h.2 x X₂ X₀ X₁ X₃ hX₂ hX₀ hX₁ hX₃
  have hd3 := h.2 x X₃ X₀ X₁ X₂ hX₃ hX₀ hX₁ hX₂
  simp only [covariantDerivForm3] at hd0 hd1 hd2 hd3
  have hs0 : (fun y ↦ φ.1 y ((0 : Fin 4).removeNth (V · y))) =
      fun y ↦ φ.1 y ![X₁ y, X₂ y, X₃ y] := by
    funext y; congr 1; funext i; fin_cases i <;> rfl
  have hs1 : (fun y ↦ φ.1 y ((1 : Fin 4).removeNth (V · y))) =
      fun y ↦ φ.1 y ![X₀ y, X₂ y, X₃ y] := by
    funext y; congr 1; funext i; fin_cases i <;> rfl
  have hs2 : (fun y ↦ φ.1 y ((2 : Fin 4).removeNth (V · y))) =
      fun y ↦ φ.1 y ![X₀ y, X₁ y, X₃ y] := by
    funext y; congr 1; funext i; fin_cases i <;> rfl
  have hs3 : (fun y ↦ φ.1 y ((3 : Fin 4).removeNth (V · y))) =
      fun y ↦ φ.1 y ![X₀ y, X₁ y, X₂ y] := by
    funext y; congr 1; funext i; fin_cases i <;> rfl
  have hV0 : V 0 = X₀ := rfl
  have hV1 : V 1 = X₁ := rfl
  have hV2 : V 2 = X₂ := rfl
  have hV3 : V 3 = X₃ := rfl
  have hsum_ici (i : Fin 3) (f : Fin 3 → ℝ) :
      ∑ j ∈ Finset.Ici i, f j = ∑ j : Fin 3, if i ≤ j then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have ht00 : (0 : Fin 3).removeNth ((0 : Fin 4).removeNth (V · x)) = ![X₂ x, X₃ x] := by
    funext r; fin_cases r <;> rfl
  have ht01 : (1 : Fin 3).removeNth ((0 : Fin 4).removeNth (V · x)) = ![X₁ x, X₃ x] := by
    funext r; fin_cases r <;> rfl
  have ht02 : (2 : Fin 3).removeNth ((0 : Fin 4).removeNth (V · x)) = ![X₁ x, X₂ x] := by
    funext r; fin_cases r <;> rfl
  have ht11 : (1 : Fin 3).removeNth ((1 : Fin 4).removeNth (V · x)) = ![X₀ x, X₃ x] := by
    funext r; fin_cases r <;> rfl
  have ht12 : (2 : Fin 3).removeNth ((1 : Fin 4).removeNth (V · x)) = ![X₀ x, X₂ x] := by
    funext r; fin_cases r <;> rfl
  have ht22 : (2 : Fin 3).removeNth ((2 : Fin 4).removeNth (V · x)) = ![X₀ x, X₁ x] := by
    funext r; fin_cases r <;> rfl
  rw [← hv_eq, hd, Fin.sum_univ_four, hs0, hs1, hs2, hs3]
  simp_rw [hsum_ici, Fin.sum_univ_three]
  rw [Fin.sum_univ_three]
  simp only [show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
    show (2 : Fin 3).castSucc = 2 from rfl, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    ht00, ht01, ht02, ht11, ht12, ht22, hV0, hV1, hV2, hV3,
    Fin.le_iff_val_le_val, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, le_refl, zero_le,
    show (1 : ℕ) ≤ 2 by decide, show ¬((1 : ℕ) ≤ 0) by decide,
    show ¬((2 : ℕ) ≤ 0) by decide, show ¬((2 : ℕ) ≤ 1) by decide,
    ite_true, ite_false, pow_zero, pow_one, one_zsmul, neg_zsmul,
    Even.neg_pow (by decide : Even 2), Odd.neg_pow (by decide : Odd 3),
    show (1 + 1 : ℕ) = 2 from rfl, show (1 + 2 : ℕ) = 3 from rfl,
    show (2 + 2 : ℕ) = 4 from rfl, Even.neg_pow (by decide : Even 4),
    one_pow, add_zero, zero_add]
  rw [hbr hX₀ hX₁, hbr hX₀ hX₂, hbr hX₀ hX₃, hbr hX₁ hX₂, hbr hX₁ hX₃, hbr hX₂ hX₃]
  rw [alt3_sub_first, alt3_sub_first, alt3_sub_first,
    alt3_sub_first, alt3_sub_first, alt3_sub_first]
  have s02 := alt3_swap01 (φ.1 x) (cov X₂ x (X₀ x)) (X₁ x) (X₃ x)
  have s03 := alt3_cyc (φ.1 x) (cov X₃ x (X₀ x)) (X₁ x) (X₂ x)
  have s12 := alt3_swap01 (φ.1 x) (cov X₂ x (X₁ x)) (X₀ x) (X₃ x)
  have s12' := alt3_swap01 (φ.1 x) (cov X₁ x (X₂ x)) (X₀ x) (X₃ x)
  have s13 := alt3_cyc (φ.1 x) (cov X₃ x (X₁ x)) (X₀ x) (X₂ x)
  have s13' := alt3_swap01 (φ.1 x) (cov X₁ x (X₃ x)) (X₀ x) (X₂ x)
  have s23 := alt3_cyc (φ.1 x) (cov X₃ x (X₂ x)) (X₀ x) (X₁ x)
  have s23' := alt3_cyc (φ.1 x) (cov X₂ x (X₃ x)) (X₀ x) (X₁ x)
  linarith

end ParallelG2Closed

/-! ### Flat Euclidean $\mathbb{R}^7$ $G_2$-manifold model -/

section FlatG2

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

/-- The standard orientation on `EuclideanSpace ℝ (Fin 7)` as a smooth manifold. -/
def stdFlatOrientation7 : Manifold.Orientation 𝓘(ℝ, V₇) V₇ (Fin 7) :=
  Manifold.Orientation.model stdOrientation7 (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])

/-- Unfolding formula for `stdFlatOrientation7`. -/
theorem stdFlatOrientation7_def :
    stdFlatOrientation7 =
      Manifold.Orientation.model stdOrientation7
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) :=
  stdFlatOrientation7.eq_def

/-- The standard constant Hu–Zong $G_2$ $3$-form `φ₀` on `EuclideanSpace ℝ (Fin 7)`. -/
def stdFlatG2Form : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ 3 := SmoothForm.const paperStdG2Form

/-- Unfolding formula for `stdFlatG2Form`. -/
theorem stdFlatG2Form_def :
    stdFlatG2Form = SmoothForm.const paperStdG2Form :=
  stdFlatG2Form.eq_def

private def fromTangentSpaceIso (x : V₇) : TangentSpace 𝓘(ℝ, V₇) x ≃ₗᵢ[ℝ] V₇ where
  toLinearEquiv := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := V₇) x).toLinearEquiv
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    rfl

private lemma fromTangentSpaceIso_map_orientation (x : V₇) :
    let _ := stdFlatOrientation7.fact_finrank_tangentSpace x
    _root_.Orientation.map (Fin 7) (fromTangentSpaceIso x).toLinearEquiv
      (stdFlatOrientation7.orientationAt x) = stdOrientation7 := by
  let _ := stdFlatOrientation7.fact_finrank_tangentSpace x
  rw [stdFlatOrientation7, Manifold.Orientation.orientationAt_model]
  change _root_.Orientation.map (Fin 7) (LinearEquiv.refl ℝ V₇) stdOrientation7 = stdOrientation7
  simp only [_root_.Orientation.map_refl, Equiv.refl_apply]

/-- `stdFlatG2Form` defines a smooth $G_2$-structure on Euclidean $\mathbb{R}^7$. -/
theorem isG2Structure_stdFlatG2Form : IsG2Structure stdFlatOrientation7 stdFlatG2Form := by
  intro x
  refine ⟨fromTangentSpaceIso x, fromTangentSpaceIso_map_orientation x, ?_⟩
  rw [stdFlatG2Form, SmoothForm.const_toRoughForm]
  ext v
  rfl

private lemma leviCivita_vectorSpace_eq_fderiv {Y : Π y : V₇, TangentSpace 𝓘(ℝ, V₇) y}
    {x : V₇} (hY : CMDiff ∞ (T% Y)) (v : TangentSpace 𝓘(ℝ, V₇) x) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) V₇ Y x v =
      fderiv ℝ (fun y : V₇ ↦ (Y y : V₇)) x v := by
  have hY' : DifferentiableAt ℝ (fun y : V₇ ↦ (Y y : V₇)) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1
      ((hY.contMDiffAt (x := x)).mdifferentiableAt (by simp))
  exact TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space hY' v

/-- The standard $G_2$ $3$-form `stdFlatG2Form` on `EuclideanSpace ℝ (Fin 7)` is parallel. -/
theorem isParallelG2_stdFlatG2Form : IsParallelG2 stdFlatOrientation7 stdFlatG2Form := by
  refine ⟨isG2Structure_stdFlatG2Form, fun x X Y Z W hX hY hZ hW ↦ ?_⟩
  rw [covariantDerivForm3_def]
  let Y' : V₇ → V₇ := fun y ↦ NormedSpace.fromTangentSpace y (Y y)
  let Z' : V₇ → V₇ := fun y ↦ NormedSpace.fromTangentSpace y (Z y)
  let W' : V₇ → V₇ := fun y ↦ NormedSpace.fromTangentSpace y (W y)
  have hY' : DifferentiableAt ℝ Y' x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1
      ((hY.contMDiffAt (x := x)).mdifferentiableAt (by simp))
  have hZ' : DifferentiableAt ℝ Z' x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1
      ((hZ.contMDiffAt (x := x)).mdifferentiableAt (by simp))
  have hW' : DifferentiableAt ℝ W' x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1
      ((hW.contMDiffAt (x := x)).mdifferentiableAt (by simp))
  let F : V₇ → Fin 3 → V₇ := fun y ↦ ![Y' y, Z' y, W' y]
  let dF : V₇ →L[ℝ] Fin 3 → V₇ :=
    ContinuousLinearMap.pi ![fderiv ℝ Y' x, fderiv ℝ Z' x, fderiv ℝ W' x]
  have hpi : HasFDerivAt F dF x :=
    hasFDerivAt_pi.2 fun i ↦ by fin_cases i <;> exact DifferentiableAt.hasFDerivAt (by assumption)
  have hderiv : HasFDerivAt (fun y : V₇ ↦ paperStdG2Form (F y))
      ((paperStdG2Form.toContinuousMultilinearMap.linearDeriv (F x)).comp dF) x :=
    (paperStdG2Form.toContinuousMultilinearMap.hasFDerivAt (F x)).comp x hpi
  have hval : (fun y : V₇ ↦ stdFlatG2Form.1 y ![Y y, Z y, W y]) =
      fun y : V₇ ↦ paperStdG2Form (F y) := by
    funext y; rw [stdFlatG2Form, SmoothForm.const_apply]
    exact congrArg paperStdG2Form (funext fun r ↦ by fin_cases r <;> rfl)
  rw [hval, mvfderiv_eq_fderiv, hderiv.fderiv,
    leviCivita_vectorSpace_eq_fderiv hY (X x),
    leviCivita_vectorSpace_eq_fderiv hZ (X x),
    leviCivita_vectorSpace_eq_fderiv hW (X x)]
  simp only [stdFlatG2Form, SmoothForm.const_apply, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace_apply]
  change (paperStdG2Form.toContinuousMultilinearMap.linearDeriv (F x)) (dF (X x)) -
      paperStdG2Form ![fderiv ℝ Y' x (X x), Z' x, W' x] -
      paperStdG2Form ![Y' x, fderiv ℝ Z' x (X x), W' x] -
      paperStdG2Form ![Y' x, Z' x, fderiv ℝ W' x (X x)] = 0
  rw [ContinuousMultilinearMap.linearDeriv_apply, Fin.sum_univ_three]
  have hu0 : Function.update (F x) 0 (dF (X x) 0) = ![fderiv ℝ Y' x (X x), Z' x, W' x] := by
    funext r; fin_cases r <;> rfl
  have hu1 : Function.update (F x) 1 (dF (X x) 1) = ![Y' x, fderiv ℝ Z' x (X x), W' x] := by
    funext r; fin_cases r <;> rfl
  have hu2 : Function.update (F x) 2 (dF (X x) 2) = ![Y' x, Z' x, fderiv ℝ W' x (X x)] := by
    funext r; fin_cases r <;> rfl
  rw [hu0, hu1, hu2]
  change (paperStdG2Form ![fderiv ℝ Y' x (X x), Z' x, W' x] +
      paperStdG2Form ![Y' x, fderiv ℝ Z' x (X x), W' x] +
      paperStdG2Form ![Y' x, Z' x, fderiv ℝ W' x (X x)]) -
      paperStdG2Form ![fderiv ℝ Y' x (X x), Z' x, W' x] -
      paperStdG2Form ![Y' x, fderiv ℝ Z' x (X x), W' x] -
      paperStdG2Form ![Y' x, Z' x, fderiv ℝ W' x (X x)] = 0
  ring

/-- The standard $G_2$ $3$-form `stdFlatG2Form` on `EuclideanSpace ℝ (Fin 7)` is closed. -/
theorem isClosedG2Structure_stdFlatG2Form : IsClosedG2Structure stdFlatOrientation7 stdFlatG2Form :=
  isParallelG2_implies_isClosedG2Structure isParallelG2_stdFlatG2Form

/-- The standard $G_2$ $3$-form `stdFlatG2Form` on `EuclideanSpace ℝ (Fin 7)` is torsion-free. -/
theorem isTorsionFreeG2_stdFlatG2Form : IsTorsionFreeG2 stdFlatOrientation7 stdFlatG2Form := by
  refine ⟨isG2Structure_stdFlatG2Form, isClosedG2Structure_stdFlatG2Form.2, ?_⟩
  have hconst : SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 3 + 4 = 7)
      stdFlatG2Form = SmoothForm.const paperStdG2DualForm := by
    apply Subtype.ext; funext y
    let _ := stdFlatOrientation7.fact_finrank_tangentSpace y
    rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, stdFlatG2Form,
      SmoothForm.const_toRoughForm, SmoothForm.const_toRoughForm]
    have hm := fromTangentSpaceIso_map_orientation y
    have hh := formHodgeStar_compLinearIsometryEquiv (stdFlatOrientation7.orientationAt y)
      stdOrientation7 (fromTangentSpaceIso y) hm (by simp : 3 + 4 = finrank ℝ _)
      (by simp : 3 + 4 = finrank ℝ V₇) paperStdG2Form
    have heq : (fromTangentSpaceIso y).toLinearIsometry.toContinuousLinearMap =
        (NormedSpace.fromTangentSpace y).toContinuousLinearMap := by
      ext v; rfl
    rw [heq] at hh
    simpa [paperStdG2DualForm_def] using hh
  rw [hconst]
  exact (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1
    (SmoothForm.isClosed_const paperStdG2DualForm)

end FlatG2

end Papers.arxiv_2102_05578
end
end
