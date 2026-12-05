module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punam Gupta, "On Cosymplectic Conformal
   Connections", arXiv:2105.09231 (v1), https://arxiv.org/abs/2105.09231. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.Sasakian
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Core Definitions for Cosymplectic Conformal Connections

Foundational definitions and evaluation APIs for `arXiv:2105.09231v1` (*On Cosymplectic Conformal
Connections* by Punam Gupta), built on canonical Riemannian and almost contact metric /
cosymplectic manifold structures.

## Main declarations

- `Papers.arxiv_2105_09231.IsConformalMappingWith`, `IsConformalMapping`, `IsHomotheticMapping`:
  conformal and homothetic diffeomorphisms between Riemannian manifolds (`Definition 1.1`).
- `Papers.arxiv_2105_09231.conformalAffineConnection`, `rescaledMetricCLM`: Riemannian conformal
  connection (`Equation (1.2)`) and conformally rescaled metric tensor.
- `Papers.arxiv_2105_09231.mkBilinCLM`: continuous bilinear bundle-map builder on
  finite-dimensional inner product spaces.
- `Papers.arxiv_2105_09231.phiForm`, `horizInner`, `horizProj`, `cosymplecticBochnerScalarL`,
  `cosymplecticBochnerL`, `cosymplecticBochnerLOp`, `cosymplecticBochnerM`,
  `cosymplecticBochnerMOp`, `cosymplecticBochnerTensor`, `cosymplecticBochnerCov`: cosymplectic
  structure tensors and Eum's cosymplectic Bochner curvature tensor (`Section 2`).
- `Papers.arxiv_2105_09231.cosymplecticAffineOneForm`, `cosymplecticAffineConnection`,
  `cosymplecticGradQ`, `cosymplecticConformalConnection`, `IsCosymplecticConformalConnection`,
  `SatisfiesContactConformalConditions`, `rescaledHorizMetricCLM`: cosymplectic conformal
  connections and their characterizing conditions (`Section 3`).
- `Papers.arxiv_2105_09231.conformalLambda`, `conformalP2`, `conformalQ2`, `conformalPOp`,
  `conformalQOp`, `conformalAlpha`, `conformalBeta`, `conformalBetaOp`: auxiliary curvature
  tensors of a cosymplectic conformal connection (`Section 4`).

## Source correspondence

- `main.tex` (`arXiv:2105.09231v1`), Sections 1–4:
  `Definition 1.1` (lines 83–91), Equations `\label{eq-con}`,
  `\label{eq-wh-1}`–`\label{eq-cur}`, and `\label{eq-R}`–`\label{eq-p2}`.

## Formalization notes

See `Papers/arxiv_2105_09231/README.md` (`## Formalization Notes`) for dimension hypotheses in
`Theorem 1.3`, `Theorem 1.5`, and `Proposition 3.1`, and the Schouten coefficient formula in
`Theorem 1.2`.
-/

public section

open Bundle CovariantDerivative TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

/-! ### Section 1.1: Conformal and Homothetic Mappings -/

section ConformalMappings

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I₁ x)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I₂ y)]

/-- A smooth diffeomorphism `f : M ≃ₘ^∞⟮I₁, I₂⟯ N` between Riemannian manifolds is a **conformal
mapping with scale factor `p : M → ℝ`** (`f^* g_N = e^{2p} g_M`) if `p` is smooth and
`⟪df_x u, df_x v⟫ = e^{2 p(x)} ⟪u, v⟫` for all `x : M` and `u, v ∈ T_x M`. -/
def IsConformalMappingWith (f : M ≃ₘ^∞⟮I₁, I₂⟯ N) (p : M → ℝ) : Prop :=
  ContMDiff I₁ 𝓘(ℝ) ∞ p ∧
    ∀ (x : M) (u v : TangentSpace I₁ x),
      ⟪mfderiv I₁ I₂ f x u, mfderiv I₁ I₂ f x v⟫ = Real.exp (2 * p x) * ⟪u, v⟫

@[simp]
theorem isConformalMappingWith_iff {f : M ≃ₘ^∞⟮I₁, I₂⟯ N} {p : M → ℝ} :
    IsConformalMappingWith f p ↔
      ContMDiff I₁ 𝓘(ℝ) ∞ p ∧
        ∀ (x : M) (u v : TangentSpace I₁ x),
          ⟪mfderiv I₁ I₂ f x u, mfderiv I₁ I₂ f x v⟫ = Real.exp (2 * p x) * ⟪u, v⟫ := by rfl

/-- A smooth diffeomorphism `f : M ≃ₘ^∞⟮I₁, I₂⟯ N` is a **conformal mapping** (`Definition 1.1`)
if there exists a smooth scalar function `p : M → ℝ` such that `f^* g_N = e^{2p} g_M`. -/
def IsConformalMapping (f : M ≃ₘ^∞⟮I₁, I₂⟯ N) : Prop :=
  ∃ p : M → ℝ, IsConformalMappingWith f p

@[simp]
theorem isConformalMapping_iff {f : M ≃ₘ^∞⟮I₁, I₂⟯ N} :
    IsConformalMapping f ↔ ∃ p : M → ℝ, IsConformalMappingWith f p := by rfl

/-- A smooth diffeomorphism `f : M ≃ₘ^∞⟮I₁, I₂⟯ N` is a **homothetic mapping** (`Definition 1.1`)
if `f^* g_N = e^{2c} g_M` for a constant scalar `c : ℝ`. -/
def IsHomotheticMapping (f : M ≃ₘ^∞⟮I₁, I₂⟯ N) : Prop :=
  ∃ c : ℝ, IsConformalMappingWith f (fun _ ↦ c)

@[simp]
theorem isHomotheticMapping_iff {f : M ≃ₘ^∞⟮I₁, I₂⟯ N} :
    IsHomotheticMapping f ↔ ∃ c : ℝ, IsConformalMappingWith f (fun _ ↦ c) := by rfl

end ConformalMappings

/-! ### Continuous Bilinear Builder & Rescaled Metric Tensor -/

section BilinearBuilder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Package an `ℝ`-bilinear operation `F : V → V → V` on a finite-dimensional real inner product
space as a continuous bilinear map `V →L[ℝ] V →L[ℝ] V`. -/
def mkBilinCLM (F : V → V → V)
    (hadd₁ : ∀ y₁ y₂ x, F (y₁ + y₂) x = F y₁ x + F y₂ x)
    (hsmul₁ : ∀ (c : ℝ) y x, F (c • y) x = c • F y x)
    (hadd₂ : ∀ y x₁ x₂, F y (x₁ + x₂) = F y x₁ + F y x₂)
    (hsmul₂ : ∀ (c : ℝ) y x, F y (c • x) = c • F y x) :
    V →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ F y x
          map_add' := hadd₂ y
          map_smul' := fun c x ↦ hsmul₂ c y x }
      map_add' := fun y₁ y₂ ↦ by ext x; exact hadd₁ y₁ y₂ x
      map_smul' := fun c y ↦ by ext x; exact hsmul₁ c y x }

@[simp]
theorem mkBilinCLM_apply (F : V → V → V)
    (hadd₁ : ∀ y₁ y₂ x, F (y₁ + y₂) x = F y₁ x + F y₂ x)
    (hsmul₁ : ∀ (c : ℝ) y x, F (c • y) x = c • F y x)
    (hadd₂ : ∀ y x₁ x₂, F y (x₁ + x₂) = F y x₁ + F y x₂)
    (hsmul₂ : ∀ (c : ℝ) y x, F y (c • x) = c • F y x) (y x : V) :
    mkBilinCLM F hadd₁ hsmul₁ hadd₂ hsmul₂ y x = F y x := by rfl

end BilinearBuilder

section RescaledMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The conformally rescaled metric `e^{2p(x)} g_x` as a continuous bilinear form on `T_x M`. -/
def rescaledMetricCLM (p : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  Real.exp (2 * p x) •
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ ⟪u, v⟫
            map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
            map_smul' := fun c v ↦ by simp [real_inner_smul_right] }
        map_add' := fun u₁ u₂ ↦ by ext v; simp [inner_add_left]
        map_smul' := fun c u ↦ by ext v; simp [real_inner_smul_left] }

@[simp]
theorem rescaledMetricCLM_apply (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    rescaledMetricCLM p x u v = Real.exp (2 * p x) * ⟪u, v⟫ := by
  simp [rescaledMetricCLM]

end RescaledMetric

section ConformalAffineConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **Riemannian conformal connection** (`Equation (1.2)`) associated with `g̃ = e^{2p} g`:
`D_X Y = ∇_X Y + dp(Y) X + dp(X) Y - ⟪X, Y⟫ ∇p`. -/
def conformalAffineConnection (p : M → ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm
    (conformalConnectionTensor I (fun x ↦ Real.exp (2 * p x)))

theorem conformalAffineConnection_def (p : M → ℝ) :
    conformalAffineConnection I M p =
      (leviCivitaConnection I M).addOneForm
        (conformalConnectionTensor I (fun x ↦ Real.exp (2 * p x))) := by rfl

end ConformalAffineConnection

/-! ### Sections 2–3: Almost Contact Metric and Cosymplectic Tensors & Connections -/

section PointwiseAlmostContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The skew-symmetric `2`-form `φ_{ji} = φ_j^t g_{ti} = ⟪φ u, v⟫` (`Section 2.1`, line 330). -/
def phiForm (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) : ℝ :=
  ⟪S.φ x u, v⟫

@[simp]
theorem phiForm_apply (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    phiForm S x u v = ⟪S.φ x u, v⟫ := by rfl

/-- The horizontal bilinear form `g_{ji} - η_j η_i = ⟪u, v⟫ - η(u) η(v)`. -/
def horizInner (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) : ℝ :=
  ⟪u, v⟫ - S.η x u * S.η x v

@[simp]
theorem horizInner_apply (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    horizInner S x u v = ⟪u, v⟫ - S.η x u * S.η x v := by rfl

/-- The horizontal projection `(δ_j^h - η_j ξ^h) u^j = u - η(u) • ξ`. -/
def horizProj (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    TangentSpace I x :=
  u - S.η x u • S.ξ x

@[simp]
theorem horizProj_apply (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    horizProj S x u = u - S.η x u • S.ξ x := by rfl

/-- The conformally rescaled horizontal metric `e^{2p(x)}(g_{ji} - η_j η_i)` as a continuous
bilinear form on `T_x M` (`Proposition 3.2`). -/
def rescaledHorizMetricCLM [FiniteDimensional ℝ E] (S : AlmostContactMetricStructure I M)
    (p : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  Real.exp (2 * p x) •
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ horizInner S x u v
            map_add' := fun v₁ v₂ ↦ by simp [horizInner, inner_add_right, mul_add]; ring
            map_smul' := fun c v ↦ by simp [horizInner, real_inner_smul_right]; ring }
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp [horizInner, inner_add_left, add_mul]; ring
        map_smul' := fun c u ↦ by
          ext v; simp [horizInner, real_inner_smul_left]; ring }

@[simp]
theorem rescaledHorizMetricCLM_apply [FiniteDimensional ℝ E]
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    rescaledHorizMetricCLM S p x u v = Real.exp (2 * p x) * horizInner S x u v := by
  simp [rescaledHorizMetricCLM]

/-- Covariant derivative `(D_X φ) Y = D_X (φ Y) - φ (D_X Y)` of `(1, 1)`-tensor `φ` with respect to
an arbitrary affine connection `cov`. -/
def covDerivPhiOf (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (S : AlmostContactMetricStructure I M) (X Y : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x :=
  cov (fun y ↦ S.φ y (Y y)) x (X x) - S.φ x (cov Y x (X x))

@[simp]
theorem covDerivPhiOf_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (S : AlmostContactMetricStructure I M) (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivPhiOf cov S X Y x = cov (fun y ↦ S.φ y (Y y)) x (X x) - S.φ x (cov Y x (X x)) := by rfl

end PointwiseAlmostContact

section CosymplecticConnections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Axiomatic conditions defining a **contact conformal connection** (`Theorem 1.5`) and a
**cosymplectic conformal connection** (`Proposition 3.1`):
`D_k(e^{2p} g_{ji}) = 2 e^{2p} p_k η_j η_i`, `D_j φ_i^h = 0`, `D_j η^h = 0`, and
`T(u, v) = -2 φ_{ji} U^h`. -/
def SatisfiesContactConformalConditions
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (U : Π x : M, TangentSpace I x)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  (∀ (x : M) (u v w : TangentSpace I x),
      cov.derivBilinearTensor (rescaledMetricCLM p) x u v w =
        2 * Real.exp (2 * p x) * mvfderiv I p x w * S.η x u * S.η x v) ∧
    (∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, covDerivPhiOf cov S X Y x = 0) ∧
    (∀ (x : M) (u : TangentSpace I x), cov S.ξ x u = 0) ∧
    ∀ (x : M) (u v : TangentSpace I x), cov.torsion x u v = -(2 * phiForm S x u v) • U x

@[simp]
theorem satisfiesContactConformalConditions_iff
    {S : AlmostContactMetricStructure I M} {p : M → ℝ} {U : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    SatisfiesContactConformalConditions S p U cov ↔
      (∀ (x : M) (u v w : TangentSpace I x),
          cov.derivBilinearTensor (rescaledMetricCLM p) x u v w =
            2 * Real.exp (2 * p x) * mvfderiv I p x w * S.η x u * S.η x v) ∧
        (∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, covDerivPhiOf cov S X Y x = 0) ∧
        (∀ (x : M) (u : TangentSpace I x), cov S.ξ x u = 0) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          cov.torsion x u v = -(2 * phiForm S x u v) • U x := by rfl

/-- Difference one-form `A_{ji}^h` (`Equation (3.3)` / `(3.15)` and `Theorem 1.5`) on
`(M, φ, ξ, η, g)` parameterized by vector fields `P` and `Q`. -/
def cosymplecticAffineOneForm
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  mkBilinCLM
    (fun y₀ x₀ ↦
      ⟪P x, y₀⟫ • horizProj S x x₀ + ⟪P x, x₀⟫ • horizProj S x y₀ -
        horizInner S x x₀ y₀ • P x +
        ⟪Q x, y₀⟫ • S.φ x x₀ + ⟪Q x, x₀⟫ • S.φ x y₀ -
        phiForm S x x₀ y₀ • Q x)
    (fun y₁ y₂ x₀ ↦ by
      simp only [horizProj_apply, horizInner_apply, phiForm_apply, inner_add_right, map_add,
        mul_add, sub_eq_add_neg, add_smul, smul_add, neg_add_rev, neg_smul]
      module)
    (fun c y₀ x₀ ↦ by
      simp only [horizProj_apply, horizInner_apply, phiForm_apply, real_inner_smul_right, map_smul,
        smul_eq_mul, mul_left_comm, smul_sub, sub_smul, smul_smul]
      module)
    (fun y₀ x₁ x₂ ↦ by
      simp only [horizProj_apply, horizInner_apply, phiForm_apply, inner_add_left, inner_add_right,
        map_add, add_mul, sub_eq_add_neg, add_smul, smul_add, neg_add_rev, neg_smul]
      module)
    (fun c y₀ x₀ ↦ by
      simp only [horizProj_apply, horizInner_apply, phiForm_apply, real_inner_smul_left,
        real_inner_smul_right, map_smul, smul_eq_mul, mul_assoc, smul_sub, sub_smul, smul_smul]
      module)

@[simp]
theorem cosymplecticAffineOneForm_apply
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x) (x : M)
    (y₀ x₀ : TangentSpace I x) :
    cosymplecticAffineOneForm S P Q x y₀ x₀ =
      ⟪P x, y₀⟫ • horizProj S x x₀ + ⟪P x, x₀⟫ • horizProj S x y₀ -
        horizInner S x x₀ y₀ • P x +
        ⟪Q x, y₀⟫ • S.φ x x₀ + ⟪Q x, x₀⟫ • S.φ x y₀ -
        phiForm S x x₀ y₀ • Q x := by
  simp [cosymplecticAffineOneForm]

/-- The horizontal `φ`-rotated gradient vector field `q^h = φ_t^h p^t`, dual to `q_i = -p_t φ_i^t`
(`Section 1` line 181, `Section 3` lines 449 & 465). -/
def cosymplecticGradQ
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) : TangentSpace I x :=
  S.φ x (mgradient I p x)

@[simp]
theorem cosymplecticGradQ_apply
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) :
    cosymplecticGradQ S p x = S.φ x (mgradient I p x) := by rfl

end CosymplecticConnections

section BochnerScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Scalar `L = -K / (4(m + 1))` of Eum's cosymplectic Bochner curvature tensor on a
`(2m + 1)`-dimensional cosymplectic manifold (`Section 2.2`, line 363). -/
def cosymplecticBochnerScalarL [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (m : ℕ) (x : M) : ℝ :=
  -(leviCivitaConnection I M).scalarCurvature x / (4 * ((m : ℝ) + 1))

theorem cosymplecticBochnerScalarL_def [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (m : ℕ) (x : M) :
    cosymplecticBochnerScalarL I M m x =
      -(leviCivitaConnection I M).scalarCurvature x / (4 * ((m : ℝ) + 1)) := by rfl

end BochnerScalar

section CosymplecticConnections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Symmetric bilinear tensor `L_{ji} = -(K_{ji} + L(g_{ji} - η_j η_i)) / (2(m + 2))` of the
cosymplectic Bochner curvature tensor (`Section 2.2`, line 358). -/
def cosymplecticBochnerL [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v : TangentSpace I x) : ℝ :=
  -(1 / (2 * ((m : ℝ) + 2))) *
    ((leviCivitaConnection I M).ricciTensor x u v +
      cosymplecticBochnerScalarL I M m x * horizInner S x u v)

theorem cosymplecticBochnerL_def [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v : TangentSpace I x) :
    cosymplecticBochnerL S m x u v =
      -(1 / (2 * ((m : ℝ) + 2))) *
        ((leviCivitaConnection I M).ricciTensor x u v +
          cosymplecticBochnerScalarL I M m x * horizInner S x u v) := by rfl

/-- Metric-raised endomorphism `L_k^h = L_{kt} g^{th}` of `cosymplecticBochnerL` (`line 362`). -/
def cosymplecticBochnerLOp [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u : TangentSpace I x) :
    TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  Riemannian.Tensor.rieszDual (I := I) x (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ cosymplecticBochnerL S m x u v
      map_add' := fun v₁ v₂ ↦ by simp [cosymplecticBochnerL, horizInner, inner_add_right]; ring
      map_smul' := fun c v ↦ by
        simp [cosymplecticBochnerL, horizInner, real_inner_smul_right]; ring })

theorem cosymplecticBochnerLOp_def [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u : TangentSpace I x) :
    cosymplecticBochnerLOp S m x u =
      let _ : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      Riemannian.Tensor.rieszDual (I := I) x (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ cosymplecticBochnerL S m x u v
          map_add' := fun v₁ v₂ ↦ by simp [cosymplecticBochnerL, horizInner, inner_add_right]; ring
          map_smul' := fun c v ↦ by
            simp [cosymplecticBochnerL, horizInner, real_inner_smul_right]; ring }) := by rfl

@[simp]
theorem inner_cosymplecticBochnerLOp_left [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v : TangentSpace I x) :
    ⟪cosymplecticBochnerLOp S m x u, v⟫ = cosymplecticBochnerL S m x u v := by
  simp [cosymplecticBochnerLOp]

/-- Skew-symmetric tensor `M_{ji} = -L_{jt} φ_i^t` of the cosymplectic Bochner curvature tensor
(`Section 2.2`, line 359). -/
def cosymplecticBochnerM [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v : TangentSpace I x) : ℝ :=
  -cosymplecticBochnerL S m x u (S.φ x v)

@[simp]
theorem cosymplecticBochnerM_apply [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v : TangentSpace I x) :
    cosymplecticBochnerM S m x u v = -cosymplecticBochnerL S m x u (S.φ x v) := by rfl

/-- Metric-raised endomorphism `M_k^h = M_{kt} g^{th}` of `cosymplecticBochnerM` (`line 362`). -/
def cosymplecticBochnerMOp [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u : TangentSpace I x) :
    TangentSpace I x :=
  S.φ x (cosymplecticBochnerLOp S m x u)

theorem cosymplecticBochnerMOp_def [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u : TangentSpace I x) :
    cosymplecticBochnerMOp S m x u = S.φ x (cosymplecticBochnerLOp S m x u) := by rfl

@[simp]
theorem inner_cosymplecticBochnerMOp_left [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v : TangentSpace I x) :
    ⟪cosymplecticBochnerMOp S m x u, v⟫ = cosymplecticBochnerM S m x u v := by
  rw [cosymplecticBochnerMOp, S.inner_φ_left, inner_cosymplecticBochnerLOp_left,
    cosymplecticBochnerM_apply]

/-- The `(1, 3)` **cosymplectic Bochner curvature tensor** `B_{kji}^h` (`Equation (2.4)`). -/
def cosymplecticBochnerTensor [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v w : TangentSpace I x) :
    TangentSpace I x :=
  (leviCivitaConnection I M).curvatureTensor x u v w +
    cosymplecticBochnerL S m x v w • horizProj S x u -
    cosymplecticBochnerL S m x u w • horizProj S x v +
    horizInner S x v w • cosymplecticBochnerLOp S m x u -
    horizInner S x u w • cosymplecticBochnerLOp S m x v +
    cosymplecticBochnerM S m x v w • S.φ x u -
    cosymplecticBochnerM S m x u w • S.φ x v +
    phiForm S x v w • cosymplecticBochnerMOp S m x u -
    phiForm S x u w • cosymplecticBochnerMOp S m x v -
    2 • (cosymplecticBochnerM S m x u v • S.φ x w +
      phiForm S x u v • cosymplecticBochnerMOp S m x w)

theorem cosymplecticBochnerTensor_def [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v w : TangentSpace I x) :
    cosymplecticBochnerTensor S m x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        cosymplecticBochnerL S m x v w • horizProj S x u -
        cosymplecticBochnerL S m x u w • horizProj S x v +
        horizInner S x v w • cosymplecticBochnerLOp S m x u -
        horizInner S x u w • cosymplecticBochnerLOp S m x v +
        cosymplecticBochnerM S m x v w • S.φ x u -
        cosymplecticBochnerM S m x u w • S.φ x v +
        phiForm S x v w • cosymplecticBochnerMOp S m x u -
        phiForm S x u w • cosymplecticBochnerMOp S m x v -
        2 • (cosymplecticBochnerM S m x u v • S.φ x w +
          phiForm S x u v • cosymplecticBochnerMOp S m x w) := by rfl

/-- The `(0, 4)` covariant **cosymplectic Bochner curvature tensor**
`B_{hkji} = B_{hkj}^t g_{ti} = ⟪B(u, v) w, z⟫` (`Section 2.2`, line 394). -/
def cosymplecticBochnerCov [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v w z : TangentSpace I x) : ℝ :=
  ⟪cosymplecticBochnerTensor S m x u v w, z⟫

@[simp]
theorem cosymplecticBochnerCov_apply [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M) (u v w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x u v w z =
      ⟪cosymplecticBochnerTensor S m x u v w, z⟫ := by rfl

/-- General affine connection (`Equation (3.3)`) solving `D_k(e^{2p} g_{ji}) = 2 e^{2p} p_k η_j η_i`
and `T(u, v) = -2 φ_{ji} q^h` for a scalar function `p` and an arbitrary vector field `q`. -/
def cosymplecticAffineConnection [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (q : Π x : M, TangentSpace I x) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm (cosymplecticAffineOneForm S (mgradient I p) q)

theorem cosymplecticAffineConnection_def
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (q : Π x : M, TangentSpace I x) :
    cosymplecticAffineConnection S p q =
      (leviCivitaConnection I M).addOneForm
        (cosymplecticAffineOneForm S (mgradient I p) q) := by rfl

@[simp]
theorem cosymplecticAffineConnection_apply
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (q Y : Π x : M, TangentSpace I x)
    (x : M) (v : TangentSpace I x) :
    cosymplecticAffineConnection S p q Y x v =
      leviCivitaConnection I M Y x v +
        cosymplecticAffineOneForm S (mgradient I p) q x (Y x) v := by
  simp [cosymplecticAffineConnection, addOneForm_apply]

/-- The **cosymplectic conformal connection** (`Proposition 3.1`, `Equation (3.15)`) associated to
a scalar function `p : M → ℝ` on `(M, φ, ξ, η, g)`, with `q = φ(∇p)`. -/
def cosymplecticConformalConnection
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cosymplecticAffineConnection S p (cosymplecticGradQ S p)

theorem cosymplecticConformalConnection_def
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) :
    cosymplecticConformalConnection S p =
      cosymplecticAffineConnection S p (cosymplecticGradQ S p) := by rfl

@[simp]
theorem cosymplecticConformalConnection_apply
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (Y : Π x : M, TangentSpace I x)
    (x : M) (v : TangentSpace I x) :
    cosymplecticConformalConnection S p Y x v =
      leviCivitaConnection I M Y x v +
        cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p) x (Y x) v := by
  simp [cosymplecticConformalConnection]

/-- A covariant derivative `cov` on a cosymplectic manifold `(M, φ, ξ, η, g)` is a **cosymplectic
conformal connection** (`Section 3`, line 502) if there exists a scalar function `p : M → ℝ` with
`ContMDiff I 𝓘(ℝ) ∞ p` and `η(∇p) = 0` such that `cov = cosymplecticConformalConnection S p`. -/
def IsCosymplecticConformalConnection
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∃ p : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ p ∧ (∀ x : M, S.η x (mgradient I p x) = 0) ∧
    cov = cosymplecticConformalConnection S p

@[simp]
theorem isCosymplecticConformalConnection_iff
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} :
    IsCosymplecticConformalConnection S cov ↔
      ∃ p : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ p ∧ (∀ x : M, S.η x (mgradient I p x) = 0) ∧
        cov = cosymplecticConformalConnection S p := by rfl

end CosymplecticConnections

/-! ### Section 4 Auxiliary Curvature Tensors (`Equations (4.2)–(4.9)`) -/

section Section4Tensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Squared gradient norm `λ = p_i p^i = ‖∇p‖²` (`Section 4`, line 545). -/
def conformalLambda (p : M → ℝ) (x : M) : ℝ :=
  ⟪mgradient I p x, mgradient I p x⟫

@[simp]
theorem conformalLambda_apply (p : M → ℝ) (x : M) :
    conformalLambda I p x = ⟪mgradient I p x, mgradient I p x⟫ := by rfl

variable {I}

/-- Skew-symmetric `2`-form `β_{ji} = 2(p_j q_i - p_i q_j)` (`Section 4`, line 552). -/
def conformalBeta (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  2 * (⟪mgradient I p x, u⟫ * ⟪cosymplecticGradQ S p x, v⟫ -
    ⟪mgradient I p x, v⟫ * ⟪cosymplecticGradQ S p x, u⟫)

@[simp]
theorem conformalBeta_apply (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    conformalBeta S p x u v =
      2 * (⟪mgradient I p x, u⟫ * ⟪cosymplecticGradQ S p x, v⟫ -
        ⟪mgradient I p x, v⟫ * ⟪cosymplecticGradQ S p x, u⟫) := by rfl

/-- Metric-raised vector `β_k^h = β_{kt} g^{th} = 2(p_k q^h - q_k p^h)` (`Section 4`, line 541). -/
def conformalBetaOp (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  2 • (⟪mgradient I p x, u⟫ • cosymplecticGradQ S p x -
    ⟪cosymplecticGradQ S p x, u⟫ • mgradient I p x)

@[simp]
theorem conformalBetaOp_apply (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    conformalBetaOp S p x u =
      2 • (⟪mgradient I p x, u⟫ • cosymplecticGradQ S p x -
        ⟪cosymplecticGradQ S p x, u⟫ • mgradient I p x) := by rfl

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Symmetric bilinear tensor `p_{ji} = ∇_j p_i - p_j p_i + q_j q_i + (1/2) λ (g_{ji} - η_j η_i)`
(`Equation (4.2)`). -/
def conformalP2 (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  hessian I p x u v - ⟪mgradient I p x, u⟫ * ⟪mgradient I p x, v⟫ +
    ⟪cosymplecticGradQ S p x, u⟫ * ⟪cosymplecticGradQ S p x, v⟫ +
    (1 / 2 : ℝ) * conformalLambda I p x * horizInner S x u v

theorem conformalP2_def (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    conformalP2 S p x u v =
      hessian I p x u v - ⟪mgradient I p x, u⟫ * ⟪mgradient I p x, v⟫ +
        ⟪cosymplecticGradQ S p x, u⟫ * ⟪cosymplecticGradQ S p x, v⟫ +
        (1 / 2 : ℝ) * conformalLambda I p x * horizInner S x u v := by rfl

/-- Bilinear tensor `q_{ji} = ∇_j q_i - p_j q_i - p_i q_j + (1/2) λ φ_{ji}` (`Equation (4.3)`),
where `∇_j q_i = ⟪∇_u q, v⟫`. -/
def conformalQ2 (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  ⟪leviCivitaConnection I M (cosymplecticGradQ S p) x u, v⟫ -
    ⟪mgradient I p x, u⟫ * ⟪cosymplecticGradQ S p x, v⟫ -
    ⟪mgradient I p x, v⟫ * ⟪cosymplecticGradQ S p x, u⟫ +
    (1 / 2 : ℝ) * conformalLambda I p x * phiForm S x u v

theorem conformalQ2_def (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    conformalQ2 S p x u v =
      ⟪leviCivitaConnection I M (cosymplecticGradQ S p) x u, v⟫ -
        ⟪mgradient I p x, u⟫ * ⟪cosymplecticGradQ S p x, v⟫ -
        ⟪mgradient I p x, v⟫ * ⟪cosymplecticGradQ S p x, u⟫ +
        (1 / 2 : ℝ) * conformalLambda I p x * phiForm S x u v := by rfl

/-- Metric-raised vector `p_k^h = p_{kt} g^{th}` (`Section 4`, line 540). -/
def conformalPOp (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  leviCivitaConnection I M (mgradient I p) x u -
    ⟪mgradient I p x, u⟫ • mgradient I p x +
    ⟪cosymplecticGradQ S p x, u⟫ • cosymplecticGradQ S p x +
    ((1 / 2 : ℝ) * conformalLambda I p x) • horizProj S x u

theorem conformalPOp_def (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    conformalPOp S p x u =
      leviCivitaConnection I M (mgradient I p) x u -
        ⟪mgradient I p x, u⟫ • mgradient I p x +
        ⟪cosymplecticGradQ S p x, u⟫ • cosymplecticGradQ S p x +
        ((1 / 2 : ℝ) * conformalLambda I p x) • horizProj S x u := by rfl

/-- Metric-raised vector `q_k^h = q_{kt} g^{th}` (`Section 4`, line 540). -/
def conformalQOp (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  leviCivitaConnection I M (cosymplecticGradQ S p) x u -
    ⟪mgradient I p x, u⟫ • cosymplecticGradQ S p x -
    ⟪cosymplecticGradQ S p x, u⟫ • mgradient I p x +
    ((1 / 2 : ℝ) * conformalLambda I p x) • S.φ x u

theorem conformalQOp_def (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    conformalQOp S p x u =
      leviCivitaConnection I M (cosymplecticGradQ S p) x u -
        ⟪mgradient I p x, u⟫ • cosymplecticGradQ S p x -
        ⟪cosymplecticGradQ S p x, u⟫ • mgradient I p x +
        ((1 / 2 : ℝ) * conformalLambda I p x) • S.φ x u := by rfl

/-- Skew-symmetric `2`-form `α_{ji} = -(∇_j q_i - ∇_i q_j)` (`Section 4`, line 549). -/
def conformalAlpha (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  -(⟪leviCivitaConnection I M (cosymplecticGradQ S p) x u, v⟫ -
    ⟪leviCivitaConnection I M (cosymplecticGradQ S p) x v, u⟫)

@[simp]
theorem conformalAlpha_apply (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    conformalAlpha S p x u v =
      -(⟪leviCivitaConnection I M (cosymplecticGradQ S p) x u, v⟫ -
        ⟪leviCivitaConnection I M (cosymplecticGradQ S p) x v, u⟫) := by rfl

end Section4Tensors

end Papers.arxiv_2105_09231
