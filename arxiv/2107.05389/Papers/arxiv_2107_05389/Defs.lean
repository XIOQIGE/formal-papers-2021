module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tee-How Loo, Avik De, "A classification of
   conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds", arXiv:2107.05389
   (v1), https://arxiv.org/abs/2107.05389, DOI: https://doi.org/10.1142/S0219887822500232.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu
import TauCeti.LinearAlgebra.Multilinear.SectionalPolarization
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Generalized Ricci Recurrent Pseudo-Riemannian Manifolds and Constant-Curvature Spaces

Core geometric definitions, differential 1-form regularity helpers, indefinite sectional-curvature
polarization, and constant-curvature Einstein reductions for the classification of conformally flat
generalized Ricci recurrent pseudo-Riemannian manifolds and Lorentzian spacetimes.

## Main declarations

- `Papers.arxiv_2107_05389.diffOneForm`, `contMDiff_sharp_oneForm`, `contMDiff_oneForm_apply`:
  smooth differential 1-forms `df`, smoothness of metric index-raising `α♯`, and smoothness of
  evaluating a smooth 1-form on a smooth vector field.
- `Papers.arxiv_2107_05389.IsRicciRecurrentEq`, `IsRicciRecurrentWith`, `IsRicciRecurrent`,
  `IsGeneralizedRicciRecurrentEq`, `IsGeneralizedRicciRecurrentWith`,
  `IsGeneralizedRicciRecurrent`, `isGeneralizedRicciRecurrentEq_zero_right`: Patterson's Ricci
  recurrent `(R)_n` structure and De--Guha--Kamilya's generalized Ricci recurrent `(GR)_n`
  structure on non-flat pseudo-Riemannian manifolds.
- `Papers.arxiv_2107_05389.IsEinsteinWith`, `IsEinstein`, `HasConstantSectionalCurvature`:
  Einstein pseudo-Riemannian manifolds and pseudo-Riemannian manifolds of constant sectional
  curvature on all non-degenerate tangent 2-planes.
- `Papers.arxiv_2107_05389.forall_sectionalCurvature_eq_iff_curvatureTensor_eq`,
  `hasConstantSectionalCurvature_iff_curvatureTensor_eq`,
  `ricciTensor_eq_of_hasConstantSectionalCurvature`,
  `scalarCurvature_eq_of_hasConstantSectionalCurvature`,
  `isEinsteinWith_of_hasConstantSectionalCurvature`,
  `curvatureTensor_ne_zero_of_isEinsteinWith`,
  `isGeneralizedRicciRecurrentWith_of_isEinsteinWith`: signature-independent polarization of
  constant sectional curvature (extending from non-degenerate planes across null planes) and
  Einstein / `(GR)_n` consequences.
- `Papers.arxiv_2107_05389.IsLocallyDeSitterSpacetime`, `IsLocallyAntiDeSitterSpacetime`,
  `not_isLocallyDeSitter_and_isLocallyAntiDeSitter`: locally de Sitter (`κ > 0`) and locally
  anti-de Sitter (`κ < 0`) Lorentzian spacetimes and their mutual exclusivity.

## Source correspondence

- `main.tex` (`arXiv:2107.05389v1`):
  - Introduction, lines 73--76, Eq. (1): `IsRicciRecurrentEq`, `IsRicciRecurrentWith`,
    `IsRicciRecurrent`, `IsGeneralizedRicciRecurrentEq`, `IsGeneralizedRicciRecurrentWith`,
    `IsGeneralizedRicciRecurrent`, and `isGeneralizedRicciRecurrentEq_zero_right`.
  - Introduction, lines 80--90, Theorem 1.1 and Corollary 1.1: `IsEinsteinWith`, `IsEinstein`,
    `HasConstantSectionalCurvature`, `IsLocallyDeSitterSpacetime`, and
    `IsLocallyAntiDeSitterSpacetime`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2107_05389

/-! ### 1. Smooth 1-Forms and Levi-Civita Regularity Helpers -/

section SmoothOneForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The smooth differential 1-form `df` associated with a smooth function `f : M → ℝ`, realized as
a smooth section of the cotangent bundle `x ↦ (TangentSpace I x →L[ℝ] ℝ)`. -/
def diffOneForm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ :=
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  ⟨fun x ↦ mvfderiv I f x,
    ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using hf)⟩

theorem diffOneForm_def (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    (diffOneForm f hf : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) = fun x ↦ mvfderiv I f x := by rfl

@[simp, grind =]
theorem diffOneForm_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    diffOneForm f hf x = mvfderiv I f x := by rfl

/-- Evaluating a smooth differential 1-form `α` on a smooth vector field `X` yields a smooth scalar
function `x ↦ α x (X x)`. -/
theorem contMDiff_oneForm_apply
    (α : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ α x (X x)) := fun x ↦ by
  simpa using (contMDiffAt_totalSpace_iff.mp ((α.contMDiff x).clm_bundle_apply (hX x))).2

variable [FiniteDimensional ℝ E]

/-- Raising the index of a smooth differential 1-form `α` via a smooth nondegenerate metric `g`
produces a smooth vector field `x ↦ g.sharp x (α x)`. -/
theorem contMDiff_sharp_oneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    CMDiff ∞ (T% (fun x ↦ g.sharp x (α x))) :=
  g.contMDiff_sharp le_rfl α.contMDiff

/-- Smoothness of the Levi-Civita connection of a smooth nondegenerate metric `g`. -/
scoped instance instContMDiffCovariantDerivativeLeviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

end SmoothOneForms

/-! ### 2. Ricci Recurrent `(R)_n` and Generalized Ricci Recurrent `(GR)_n` Manifolds -/

section RicciRecurrent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The covariant derivative of the Ricci tensor of `g.leviCivitaConnection` is symmetric in its
two Ricci arguments: `(∇_w Ric)(u, v) = (∇_w Ric)(v, u)`. -/
theorem derivRicciTensor_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x u v =
      g.leviCivitaConnection.derivRicciTensor x v u := by
  rw [CovariantDerivative.derivRicciTensor_def]
  exact g.leviCivitaConnection.derivBilinearTensor_apply_comm
    (fun y a b ↦ g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm y a b) u v

/-- The tensorial **Ricci recurrence equation** `(∇_u Ric)(v, w) = A_x(u) Ric_x(v, w)` for a
smooth nondegenerate metric `g` and smooth 1-form `A`. -/
def IsRicciRecurrentEq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    g.leviCivitaConnection.derivRicciTensor x v w u =
      A x u * g.leviCivitaConnection.ricciTensor x v w

theorem isRicciRecurrentEq_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsRicciRecurrentEq g A ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x v w u =
          A x u * g.leviCivitaConnection.ricciTensor x v w := by rfl

@[simp, grind =]
theorem isRicciRecurrentEq_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsRicciRecurrentEq g A ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x v w u =
          A x u * g.leviCivitaConnection.ricciTensor x v w := by rfl

/-- A pseudo-Riemannian metric `g` is **Ricci recurrent with recurrence 1-form `A`** if `(M, g)` is
non-flat, `A` is non-zero, and `∇ Ric = A ⊗ Ric`. -/
def IsRicciRecurrentWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) : Prop :=
  (∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0) ∧ A ≠ 0 ∧ IsRicciRecurrentEq g A

theorem isRicciRecurrentWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsRicciRecurrentWith g A ↔
      (∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0) ∧
        A ≠ 0 ∧ IsRicciRecurrentEq g A := by rfl

@[simp, grind =]
theorem isRicciRecurrentWith_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsRicciRecurrentWith g A ↔
      (∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0) ∧
        A ≠ 0 ∧ IsRicciRecurrentEq g A := by rfl

/-- A pseudo-Riemannian metric `g` is **Ricci recurrent** (`(R)_n`, in the sense of Patterson) if
it is Ricci recurrent with respect to some non-zero smooth 1-form `A`. -/
def IsRicciRecurrent (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯, IsRicciRecurrentWith g A

theorem isRicciRecurrent_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsRicciRecurrent g ↔
      ∃ A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯,
        IsRicciRecurrentWith g A := by rfl

@[simp, grind =]
theorem isRicciRecurrent_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsRicciRecurrent g ↔
      ∃ A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯,
        IsRicciRecurrentWith g A := by rfl

/-- The tensorial **generalized Ricci recurrence equation**
`(∇_u Ric)(v, w) = A_x(u) Ric_x(v, w) + B_x(u) g_x(v, w)` for a smooth nondegenerate metric `g` and
smooth 1-forms `A`, `B`. -/
def IsGeneralizedRicciRecurrentEq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    g.leviCivitaConnection.derivRicciTensor x v w u =
      A x u * g.leviCivitaConnection.ricciTensor x v w + B x u * g x v w

theorem isGeneralizedRicciRecurrentEq_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsGeneralizedRicciRecurrentEq g A B ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x v w u =
          A x u * g.leviCivitaConnection.ricciTensor x v w + B x u * g x v w := by rfl

@[simp, grind =]
theorem isGeneralizedRicciRecurrentEq_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsGeneralizedRicciRecurrentEq g A B ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x v w u =
          A x u * g.leviCivitaConnection.ricciTensor x v w + B x u * g x v w := by rfl

/-- A pseudo-Riemannian metric `g` is **generalized Ricci recurrent with 1-forms `A` and `B`** if
`(M, g)` is non-flat, both `A` and `B` are non-zero smooth 1-forms, and
`∇ Ric = A ⊗ Ric + B ⊗ g`. -/
def IsGeneralizedRicciRecurrentWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) : Prop :=
  (∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0) ∧
    A ≠ 0 ∧ B ≠ 0 ∧ IsGeneralizedRicciRecurrentEq g A B

theorem isGeneralizedRicciRecurrentWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsGeneralizedRicciRecurrentWith g A B ↔
      (∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0) ∧
        A ≠ 0 ∧ B ≠ 0 ∧ IsGeneralizedRicciRecurrentEq g A B := by rfl

@[simp, grind =]
theorem isGeneralizedRicciRecurrentWith_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsGeneralizedRicciRecurrentWith g A B ↔
      (∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0) ∧
        A ≠ 0 ∧ B ≠ 0 ∧ IsGeneralizedRicciRecurrentEq g A B := by rfl

/-- A pseudo-Riemannian metric `g` is **generalized Ricci recurrent** (`(GR)_n`, in the sense of
De--Guha--Kamilya) if it is generalized Ricci recurrent with respect to some pair of non-zero
smooth 1-forms `A` and `B`. -/
def IsGeneralizedRicciRecurrent (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯,
    IsGeneralizedRicciRecurrentWith g A B

theorem isGeneralizedRicciRecurrent_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsGeneralizedRicciRecurrent g ↔
      ∃ A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯,
        IsGeneralizedRicciRecurrentWith g A B := by rfl

@[simp, grind =]
theorem isGeneralizedRicciRecurrent_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsGeneralizedRicciRecurrent g ↔
      ∃ A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯,
        IsGeneralizedRicciRecurrentWith g A B := by rfl

/-- When the second 1-form vanishes, the generalized Ricci recurrence equation reduces to the
classical Ricci recurrence equation. -/
theorem isGeneralizedRicciRecurrentEq_zero_right
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsGeneralizedRicciRecurrentEq g A 0 ↔ IsRicciRecurrentEq g A := by
  simp [isGeneralizedRicciRecurrentEq_iff, isRicciRecurrentEq_iff]

end RicciRecurrent

/-! ### 3. Einstein and Constant Sectional Curvature Pseudo-Riemannian Manifolds -/

section AlgebraicPolarization

/-- A real quadratic polynomial `a₀ + a₁ t + a₂ t²` vanishing at three pairwise distinct real
points has vanishing constant term `a₀ = 0`. -/
private theorem const_eq_zero_of_quad_eq_zero_three {a₀ a₁ a₂ t₁ t₂ t₃ : ℝ}
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃)
    (r₁ : a₀ + a₁ * t₁ + a₂ * t₁ ^ 2 = 0)
    (r₂ : a₀ + a₁ * t₂ + a₂ * t₂ ^ 2 = 0)
    (r₃ : a₀ + a₁ * t₃ + a₂ * t₃ ^ 2 = 0) : a₀ = 0 := by
  have d₁₂ : (t₁ - t₂) * (a₁ + a₂ * (t₁ + t₂)) = 0 := by linarith
  have d₁₃ : (t₁ - t₃) * (a₁ + a₂ * (t₁ + t₃)) = 0 := by linarith
  have s₁₂ : a₁ + a₂ * (t₁ + t₂) = 0 := (mul_eq_zero.mp d₁₂).resolve_left (sub_ne_zero.mpr h₁₂)
  have s₁₃ : a₁ + a₂ * (t₁ + t₃) = 0 := (mul_eq_zero.mp d₁₃).resolve_left (sub_ne_zero.mpr h₁₃)
  have d₂₃ : (t₂ - t₃) * a₂ = 0 := by linarith
  have ha₂ : a₂ = 0 := (mul_eq_zero.mp d₂₃).resolve_left (sub_ne_zero.mpr h₂₃)
  have ha₁ : a₁ = 0 := by rw [ha₂] at s₁₂; linarith
  rw [ha₁, ha₂] at r₁; linarith

/-- On a real vector space `V` of dimension at least `2` with a symmetric nondegenerate bilinear
form `b`, every non-zero vector `u : V` belongs to some non-degenerate 2-plane `(u, z)`. -/
private theorem exists_planeDisc_ne_zero_of_two_le_finrank
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {b : LinearMap.BilinForm ℝ V} (hbsym : b.IsSymm) (hbnd : b.Nondegenerate)
    (hdim : 2 ≤ Module.finrank ℝ V) {u : V} (hu : u ≠ 0) :
    ∃ z : V, b u u * b z z - b u z ^ 2 ≠ 0 := by
  by_cases huu : b u u = 0
  · have hex : ∃ z : V, b u z ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (hbnd.1 u hall)
    obtain ⟨z, huz⟩ := hex
    refine ⟨z, ?_⟩
    rw [huu, zero_mul, zero_sub, neg_ne_zero]
    exact pow_ne_zero 2 huz
  · have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (b u)) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (b u)
      have hrg : Module.finrank ℝ (LinearMap.range (b u)) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (b u))
      omega
    have hker_nt : Nontrivial (LinearMap.ker (b u)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) hker_pos
    obtain ⟨⟨w₁, hw₁_mem⟩, hw₁_ne⟩ := exists_ne (0 : LinearMap.ker (b u))
    have hw₁ : w₁ ≠ 0 := Subtype.coe_ne_coe.mpr hw₁_ne
    have huw₁ : b u w₁ = 0 := hw₁_mem
    by_cases hw₁₁ : b w₁ w₁ ≠ 0
    · refine ⟨w₁, ?_⟩
      rw [huw₁, sq, mul_zero, sub_zero]
      exact mul_ne_zero huu hw₁₁
    · push Not at hw₁₁
      have hex : ∃ y : V, b w₁ y ≠ 0 := by
        by_contra hall; push Not at hall; exact hw₁ (hbnd.1 w₁ hall)
      obtain ⟨y, hw₁y⟩ := hex
      let w₂ : V := y - (b u y / b u u) • u
      have huw₂ : b u w₂ = 0 := by
        simp only [w₂, map_sub, map_smul, smul_eq_mul]; field_simp [huu]; ring
      have hw₁w₂ : b w₁ w₂ ≠ 0 := by
        have hw₁u : b w₁ u = 0 := by rw [hbsym.eq]; exact huw₁
        simpa only [w₂, map_sub, map_smul, smul_eq_mul, hw₁u, mul_zero, sub_zero] using hw₁y
      by_cases hw₂₂ : b w₂ w₂ ≠ 0
      · refine ⟨w₂, ?_⟩
        rw [huw₂, sq, mul_zero, sub_zero]
        exact mul_ne_zero huu hw₂₂
      · push Not at hw₂₂
        refine ⟨w₁ + w₂, ?_⟩
        have hu_sum : b u (w₁ + w₂) = 0 := by rw [map_add, huw₁, huw₂, add_zero]
        have hsum_sq : b (w₁ + w₂) (w₁ + w₂) = 2 * b w₁ w₂ := by
          simp only [map_add, LinearMap.add_apply, hw₁₁, hw₂₂, hbsym.eq w₂ w₁]; ring
        rw [hu_sum, hsum_sq, sq, mul_zero, sub_zero]
        exact mul_ne_zero huu (mul_ne_zero two_ne_zero hw₁w₂)

/-- Indefinite sectional-curvature polarization: any curvature-type quadrilinear form `T` agreeing
with `(κ / 2) • (b ⊙ b)` on all `b`-nondegenerate planes `(u, v)` equals `(κ / 2) • (b ⊙ b)`
identically, including on degenerate null planes. -/
private theorem eq_kulkarniNomizu_of_nondegenerate_planes
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {b : LinearMap.BilinForm ℝ V} (hbsym : b.IsSymm) (hbnd : b.Nondegenerate)
    {T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h₁ : ∀ x y z w, T x y z w = -T y x z w)
    (h₂ : ∀ x y z w, T x y z w = -T x y w z)
    (h₃ : ∀ x y z w, T x y z w + T y z x w + T z x y w = 0)
    {κ : ℝ}
    (hsec : ∀ u v : V, b u u * b v v - b u v ^ 2 ≠ 0 →
      T u v v u = κ * (b u u * b v v - b u v ^ 2)) :
    T = LinearMap.BilinForm.kulkarniNomizu ((κ / 2) • b) b := by
  let K := LinearMap.BilinForm.kulkarniNomizu ((κ / 2) • b) b
  have hKsym : ((κ / 2) • b).IsSymm := ⟨fun x y ↦ by simp [hbsym.eq x y]⟩
  have hK₁ : ∀ x y z w, K x y z w = -K y x z w :=
    LinearMap.BilinForm.kulkarniNomizu_antisymm_first ((κ / 2) • b) b
  have hK₂ := LinearMap.BilinForm.kulkarniNomizu_antisymm_last ((κ / 2) • b) b
  have hK₃ := hKsym.kulkarniNomizu_cyclic_eq_zero hbsym
  have hK_diag (u v : V) : K u v v u = κ * (b u u * b v v - b u v ^ 2) := by
    simp only [K, LinearMap.BilinForm.kulkarniNomizu_apply, LinearMap.smul_apply, smul_eq_mul,
      hbsym.eq v u]; ring
  refine LinearMap.eq_of_cyclic_eq_zero
    (IsRegular.of_ne_zero' (by norm_num : (6 : ℝ) ≠ 0)).left h₁ h₂ h₃ hK₁ hK₂ hK₃ fun u v ↦ ?_
  by_cases hdisc : b u u * b v v - b u v ^ 2 ≠ 0
  · rw [hsec u v hdisc, hK_diag]
  push Not at hdisc
  let D := T - K
  suffices hD0 : D u v v u = 0 by simpa only [D, LinearMap.sub_apply, sub_eq_zero] using hD0
  have hD₁ : ∀ x y z w, D x y z w = -D y x z w := fun x y z w ↦ by
    simp only [D, LinearMap.sub_apply, h₁ x y z w, hK₁ x y z w]; ring
  by_cases hdim : Module.finrank ℝ V ≤ 1
  · have hdep : ¬ LinearIndependent ℝ ![u, v] := fun hli ↦ by
      have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega
    exact LinearMap.apply_apply_apply_apply_eq_zero_of_not_linearIndependent two_ne_zero hD₁ hdep
  · push Not at hdim
    by_cases hu : u = 0
    · subst hu; simp [D]
    obtain ⟨z, hd₂⟩ := exists_planeDisc_ne_zero_of_two_le_finrank hbsym hbnd hdim hu
    let d₁ : ℝ := 2 * (b u u * b v z - b u v * b u z)
    let d₂ : ℝ := b u u * b z z - b u z ^ 2
    have hdisc_t (t : ℝ) :
        b u u * b (v + t • z) (v + t • z) - b u (v + t • z) ^ 2 = t * (d₁ + d₂ * t) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hbsym.eq z v, d₁, d₂]; linear_combination hdisc
    let a₀ : ℝ := D u v v u
    let a₁ : ℝ := D u v z u + D u z v u
    let a₂ : ℝ := D u z z u
    have hpoly (t : ℝ) : D u (v + t • z) (v + t • z) u = a₀ + a₁ * t + a₂ * t ^ 2 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        a₀, a₁, a₂]; ring
    have hroot {t : ℝ} (ht0 : t ≠ 0) (htlin : d₁ + d₂ * t ≠ 0) :
        a₀ + a₁ * t + a₂ * t ^ 2 = 0 := by
      rw [← hpoly t]
      have hnd_t : b u u * b (v + t • z) (v + t • z) - b u (v + t • z) ^ 2 ≠ 0 := by
        rw [hdisc_t t]; exact mul_ne_zero ht0 htlin
      simp only [D, LinearMap.sub_apply, hsec u (v + t • z) hnd_t, hK_diag]; ring
    have huniq {s t : ℝ} (hs : d₁ + d₂ * s = 0) (ht : s ≠ t) : d₁ + d₂ * t ≠ 0 := fun ht' ↦
      sub_ne_zero.mpr ht ((mul_eq_zero.mp (by linarith : d₂ * (s - t) = 0)).resolve_left hd₂)
    by_cases h1 : d₁ + d₂ * 1 = 0
    · exact const_eq_zero_of_quad_eq_zero_three (by norm_num : (-1 : ℝ) ≠ 2)
        (by norm_num : (-1 : ℝ) ≠ -2) (by norm_num : (2 : ℝ) ≠ -2)
        (hroot (by norm_num) (huniq h1 (by norm_num)))
        (hroot (by norm_num) (huniq h1 (by norm_num)))
        (hroot (by norm_num) (huniq h1 (by norm_num)))
    · by_cases hm1 : d₁ + d₂ * (-1) = 0
      · exact const_eq_zero_of_quad_eq_zero_three (by norm_num : (1 : ℝ) ≠ 2)
          (by norm_num : (1 : ℝ) ≠ -2) (by norm_num : (2 : ℝ) ≠ -2) (hroot (by norm_num) h1)
          (hroot (by norm_num) (huniq hm1 (by norm_num)))
          (hroot (by norm_num) (huniq hm1 (by norm_num)))
      · by_cases h2 : d₁ + d₂ * 2 = 0
        · exact const_eq_zero_of_quad_eq_zero_three (by norm_num : (1 : ℝ) ≠ -1)
            (by norm_num : (1 : ℝ) ≠ -2) (by norm_num : (-1 : ℝ) ≠ -2)
            (hroot (by norm_num) h1) (hroot (by norm_num) hm1)
            (hroot (by norm_num) (huniq h2 (by norm_num)))
        · exact const_eq_zero_of_quad_eq_zero_three (by norm_num : (1 : ℝ) ≠ -1)
            (by norm_num : (1 : ℝ) ≠ 2) (by norm_num : (-1 : ℝ) ≠ 2)
            (hroot (by norm_num) h1) (hroot (by norm_num) hm1) (hroot (by norm_num) h2)

end AlgebraicPolarization

section EinsteinAndConstantCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A smooth nondegenerate metric `g` is **Einstein with proportionality constant `c`** if its
Levi-Civita Ricci tensor satisfies `Ric_x(u, v) = c * g_x(u, v)` everywhere on `M`. -/
def IsEinsteinWith (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    g.leviCivitaConnection.ricciTensor x u v = c * g x u v

theorem isEinsteinWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ) :
    IsEinsteinWith g c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v = c * g x u v := by rfl

@[simp, grind =]
theorem isEinsteinWith_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ) :
    IsEinsteinWith g c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v = c * g x u v := by rfl

/-- A smooth nondegenerate metric `g` is **Einstein** if its Ricci tensor is a global constant
multiple of `g`. -/
def IsEinstein (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ c : ℝ, IsEinsteinWith g c

theorem isEinstein_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsEinstein g ↔ ∃ c : ℝ, IsEinsteinWith g c := by rfl

@[simp, grind =]
theorem isEinstein_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsEinstein g ↔ ∃ c : ℝ, IsEinsteinWith g c := by rfl

/-- A smooth nondegenerate metric `g` has **constant sectional curvature `κ`** if every
non-degenerate tangent 2-plane `(u, v)` at every point `x : M` has Levi-Civita sectional curvature
equal to `κ`. -/
def HasConstantSectionalCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    g.IsNonDegeneratePlane x u v → g.sectionalCurvature g.leviCivitaConnection x u v = κ

theorem hasConstantSectionalCurvature_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) :
    HasConstantSectionalCurvature g κ ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.IsNonDegeneratePlane x u v →
          g.sectionalCurvature g.leviCivitaConnection x u v = κ := by rfl

@[simp, grind =]
theorem hasConstantSectionalCurvature_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) :
    HasConstantSectionalCurvature g κ ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.IsNonDegeneratePlane x u v →
          g.sectionalCurvature g.leviCivitaConnection x u v = κ := by rfl

/-- **Pointwise indefinite constant-sectional-curvature polarization**: at any point `x : M` of a
smooth pseudo-Riemannian manifold `(M, g)` (with no definiteness assumption), every non-degenerate
2-plane at `x` has sectional curvature `κ` if and only if the Levi-Civita curvature tensor at `x`
has the constant-curvature form `R(w, u)v = κ • (g(u, v) • w - g(w, v) • u)`. -/
theorem forall_sectionalCurvature_eq_iff_curvatureTensor_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (κ : ℝ) :
    (∀ u v : TangentSpace I x,
        g.IsNonDegeneratePlane x u v →
          g.sectionalCurvature g.leviCivitaConnection x u v = κ) ↔
      ∀ w u v : TangentSpace I x,
        g.leviCivitaConnection.curvatureTensor x w u v =
          κ • (g x u v • w - g x w v • u) := by
  refine ⟨fun hsec w u v ↦ ?_, fun hR u v hnd ↦
    g.sectionalCurvature_eq_of_curvatureTensor g.leviCivitaConnection x κ hR hnd⟩
  let hlc := g.isLeviCivitaConnection_leviCivitaConnection
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun a₁ a₂ ↦ LinearMap.mk₂ ℝ
        (fun a₃ a₄ ↦ g x (g.leviCivitaConnection.curvatureTensor x a₁ a₂ a₃) a₄)
        (fun _ _ _ ↦ by simp only [map_add, add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul])
        (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]))
      (fun _ _ _ ↦ by
        ext; simp only [map_add, LinearMap.add_apply, LinearMap.mk₂_apply, add_apply])
      (fun _ _ _ ↦ by
        ext; simp only [map_smul, LinearMap.smul_apply, LinearMap.mk₂_apply, smul_apply,
          smul_eq_mul])
      (fun _ _ _ ↦ by
        ext; simp only [map_add, LinearMap.add_apply, LinearMap.mk₂_apply, add_apply])
      (fun _ _ _ ↦ by
        ext; simp only [map_smul, LinearMap.smul_apply, LinearMap.mk₂_apply, smul_apply,
          smul_eq_mul])
  have hT_apply (a₁ a₂ a₃ a₄ : TangentSpace I x) :
      T a₁ a₂ a₃ a₄ = g x (g.leviCivitaConnection.curvatureTensor x a₁ a₂ a₃) a₄ := rfl
  have h₁ (a₁ a₂ a₃ a₄ : TangentSpace I x) : T a₁ a₂ a₃ a₄ = -T a₂ a₁ a₃ a₄ := by
    simp only [hT_apply, g.leviCivitaConnection.curvatureTensor_antisymm x a₁ a₂,
      LinearMap.neg_apply, map_neg, neg_apply]
  have h₂ (a₁ a₂ a₃ a₄ : TangentSpace I x) : T a₁ a₂ a₃ a₄ = -T a₁ a₂ a₄ a₃ := by
    simpa only [hT_apply, g.apply_comm x a₃] using hlc.apply_curvatureTensor_eq_neg x a₁ a₂ a₃ a₄
  have h₃ (a₁ a₂ a₃ a₄ : TangentSpace I x) :
      T a₁ a₂ a₃ a₄ + T a₂ a₃ a₁ a₄ + T a₃ a₁ a₂ a₄ = 0 := by
    simpa only [hT_apply, map_add, add_apply, map_zero, zero_apply] using
      congrArg (fun q ↦ g x q a₄)
        (g.leviCivitaConnection.curvatureTensor_cyclic_eq_zero hlc.torsion x a₁ a₂ a₃)
  have hT_sec (p q : TangentSpace I x)
      (hpq : (g x).toBilinForm p p * (g x).toBilinForm q q - (g x).toBilinForm p q ^ 2 ≠ 0) :
      T p q q p =
        κ * ((g x).toBilinForm p p * (g x).toBilinForm q q - (g x).toBilinForm p q ^ 2) := by
    have hdisc_ne : g.planeDisc x p q ≠ 0 := by
      simpa only [ContMDiffNondegenerateMetric.planeDisc_def,
        ContinuousLinearMap.toBilinForm_apply] using hpq
    have hval := hsec p q ((g.isNonDegeneratePlane_iff x p q).mpr hdisc_ne)
    rw [ContMDiffNondegenerateMetric.sectionalCurvature_def, div_eq_iff hdisc_ne,
      ContMDiffNondegenerateMetric.planeDisc_def] at hval
    exact hval
  have hTK := eq_kulkarniNomizu_of_nondegenerate_planes (g.symm x) (g.nondegenerate x)
    h₁ h₂ h₃ hT_sec
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun z ↦ ?_)
  have hz := congrArg (fun L ↦ L w u v z) hTK
  simp only [hT_apply, LinearMap.BilinForm.kulkarniNomizu_apply, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] at hz
  rw [ContinuousLinearMap.toBilinForm_apply]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hz]
  ring

/-- Global equivalence between constant sectional curvature `κ` on all non-degenerate 2-planes and
the algebraic constant-curvature identity for the Levi-Civita curvature tensor. -/
theorem hasConstantSectionalCurvature_iff_curvatureTensor_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) :
    HasConstantSectionalCurvature g κ ↔
      ∀ (x : M) (w u v : TangentSpace I x),
        g.leviCivitaConnection.curvatureTensor x w u v =
          κ • (g x u v • w - g x w v • u) := by
  simp only [hasConstantSectionalCurvature_iff,
    forall_sectionalCurvature_eq_iff_curvatureTensor_eq]

/-- In a pseudo-Riemannian manifold `(M, g)` of constant sectional curvature `κ` and model
dimension `n = Module.finrank ℝ E`, the Ricci tensor equals `(n - 1) κ g`. -/
theorem ricciTensor_eq_of_hasConstantSectionalCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {κ : ℝ}
    (h : HasConstantSectionalCurvature g κ) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      ((Module.finrank ℝ E : ℝ) - 1) * κ * g x u v := by
  have hR := (hasConstantSectionalCurvature_iff_curvatureTensor_eq g κ).mp h x
  have hRic := g.leviCivitaConnection.ricciTensor_eq_of_curvatureTensor_eq_smul_sub x
    (κ • (g x).toBilinForm) fun w a b ↦ by
      rw [hR w a b]
      simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_sub,
        smul_smul, smul_eq_mul]
  have hval := congrArg (fun L ↦ L u v) hRic
  simp only [TauCeti.finrank_tangentSpace, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] at hval
  linarith

/-- Every pseudo-Riemannian manifold of constant sectional curvature `κ` is Einstein with constant
`((Module.finrank ℝ E : ℝ) - 1) * κ`. -/
theorem isEinsteinWith_of_hasConstantSectionalCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {κ : ℝ}
    (h : HasConstantSectionalCurvature g κ) :
    IsEinsteinWith g (((Module.finrank ℝ E : ℝ) - 1) * κ) :=
  ricciTensor_eq_of_hasConstantSectionalCurvature h

/-- Every pseudo-Riemannian manifold of constant sectional curvature is Einstein. -/
theorem isEinstein_of_hasConstantSectionalCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {κ : ℝ}
    (h : HasConstantSectionalCurvature g κ) :
    IsEinstein g :=
  ⟨((Module.finrank ℝ E : ℝ) - 1) * κ, isEinsteinWith_of_hasConstantSectionalCurvature h⟩

/-- The scalar curvature of an Einstein pseudo-Riemannian manifold with `Ric = c g` equals
`(Module.finrank ℝ E : ℝ) * c`. -/
theorem scalarCurvature_eq_of_isEinsteinWith
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {c : ℝ}
    (hg : IsEinsteinWith g c) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x = (Module.finrank ℝ E : ℝ) * c := by
  have hRic : g.leviCivitaConnection.ricciTensor x = c • (g x).toBilinForm := by
    ext u v; exact hg x u v
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def, hRic,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    TauCeti.finrank_tangentSpace, mul_comm]

/-- In a pseudo-Riemannian manifold `(M, g)` of constant sectional curvature `κ` and model
dimension `n = Module.finrank ℝ E`, the scalar curvature equals `n (n - 1) κ`. -/
theorem scalarCurvature_eq_of_hasConstantSectionalCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {κ : ℝ}
    (h : HasConstantSectionalCurvature g κ) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ := by
  rw [scalarCurvature_eq_of_isEinsteinWith (isEinsteinWith_of_hasConstantSectionalCurvature h) x]
  ring

/-- On an Einstein pseudo-Riemannian manifold (`Ric = c g`), the Ricci tensor is parallel with
respect to the Levi-Civita connection: `∇ Ric = 0`. -/
theorem derivRicciTensor_eq_zero_of_isEinsteinWith
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {c : ℝ}
    (hg : IsEinsteinWith g c) (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x v w u = 0 := by
  let σ := extend E v
  let τ := extend E w
  have hσ : MDiffAt (T% σ) x := mdifferentiableAt_extend I E v
  have hτ : MDiffAt (T% τ) x := mdifferentiableAt_extend I E w
  have hfun : (fun y ↦ g.leviCivitaConnection.ricciTensor y (σ y) (τ y)) =
      c • fun y ↦ g y (σ y) (τ y) :=
    funext fun y ↦ hg y (σ y) (τ y)
  have hval := g.leviCivitaConnection.derivRicciTensor_apply hσ hτ u
  simp only [σ, τ, extend_apply_self] at hval
  rw [hval, hfun, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hσ hτ u,
    hg x, hg x]
  dsimp only [σ, τ]
  rw [extend_apply_self, extend_apply_self]
  ring

/-- A nonempty Einstein pseudo-Riemannian manifold of dimension `≥ 1` with non-zero Einstein
constant `c ≠ 0` is non-flat. -/
theorem curvatureTensor_ne_zero_of_isEinsteinWith [Nonempty M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {c : ℝ}
    (hdim : 1 ≤ Module.finrank ℝ E) (hg : IsEinsteinWith g c) (hc : c ≠ 0) :
    ∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine ⟨x, fun hR0 ↦ ?_⟩
  have hsc0 : g.scalarCurvature g.leviCivitaConnection x = 0 :=
    g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero g.leviCivitaConnection x hR0
  rw [scalarCurvature_eq_of_isEinsteinWith hg x] at hsc0
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc hsc0

/-- Every nonempty Einstein pseudo-Riemannian manifold of dimension `≥ 1` with non-zero Einstein
constant `c ≠ 0` satisfies the generalized Ricci recurrence structure with `(A, -c • A)` for any
non-zero smooth 1-form `A`. -/
theorem isGeneralizedRicciRecurrentWith_of_isEinsteinWith [Nonempty M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {c : ℝ}
    (hdim : 1 ≤ Module.finrank ℝ E) (hg : IsEinsteinWith g c) (hc : c ≠ 0)
    {A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯} (hA : A ≠ 0) :
    IsGeneralizedRicciRecurrentWith g A (-c • A) := by
  refine ⟨curvatureTensor_ne_zero_of_isEinsteinWith hdim hg hc, hA,
    smul_ne_zero (neg_ne_zero.mpr hc) hA, fun x u v w ↦ ?_⟩
  rw [derivRicciTensor_eq_zero_of_isEinsteinWith hg x u v w, hg x v w]
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- On a pseudo-Riemannian manifold of dimension `≥ 1` satisfying both `Ric = c g` and the
generalized Ricci recurrence equation for `(A, B)`, the 1-forms satisfy `B = -c • A`. -/
theorem eq_neg_smul_of_isGeneralizedRicciRecurrentEq_of_isEinsteinWith
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {c : ℝ}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hdim : 1 ≤ Module.finrank ℝ E) (hgr : IsGeneralizedRicciRecurrentEq g A B)
    (hg : IsEinsteinWith g c) : B = -c • A := by
  apply ContMDiffSection.ext; intro x; ext u
  have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
    rw [TauCeti.finrank_tangentSpace]; omega
  have hnt : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  have hex : ∃ w : TangentSpace I x, g x v w ≠ 0 := by
    by_contra hall; push Not at hall; exact hv ((g.nondegenerate x).1 v hall)
  obtain ⟨w, hvw⟩ := hex
  have heq := hgr x u v w
  rw [derivRicciTensor_eq_zero_of_isEinsteinWith hg x u v w, hg x v w] at heq
  have hsum : c * A x u + B x u = 0 :=
    (mul_eq_zero.mp (by linarith : (c * A x u + B x u) * g x v w = 0)).resolve_right hvw
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
  linarith

/-- On a generalized Ricci recurrent pseudo-Riemannian manifold of dimension `≥ 1` that is Einstein
with constant `c`, the Einstein constant is non-zero (`c ≠ 0`). -/
theorem ne_zero_of_isGeneralizedRicciRecurrentWith_of_isEinsteinWith
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {c : ℝ}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hdim : 1 ≤ Module.finrank ℝ E) (hgr : IsGeneralizedRicciRecurrentWith g A B)
    (hg : IsEinsteinWith g c) : c ≠ 0 := by
  rintro rfl
  have hB := eq_neg_smul_of_isGeneralizedRicciRecurrentEq_of_isEinsteinWith hdim
    ((isGeneralizedRicciRecurrentWith_iff g A B).mp hgr).2.2.2 hg
  simp only [neg_zero, zero_smul] at hB
  exact ((isGeneralizedRicciRecurrentWith_iff g A B).mp hgr).2.2.1 hB

/-- On a non-flat pseudo-Riemannian manifold of constant sectional curvature `κ`, the sectional
curvature constant is non-zero (`κ ≠ 0`). -/
theorem ne_zero_of_hasConstantSectionalCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {κ : ℝ}
    (hR : ∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0)
    (hsec : HasConstantSectionalCurvature g κ) : κ ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := hR
  refine hx ?_
  ext w u v
  simpa using (hasConstantSectionalCurvature_iff_curvatureTensor_eq g 0).mp hsec x w u v

end EinsteinAndConstantCurvature

/-! ### 4. Locally de Sitter and Locally anti-de Sitter Spacetimes -/

section Spacetimes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A smooth nondegenerate metric `g` on `M` is a **locally de Sitter spacetime** of spatial
dimension `m` (signature `(m, 1)`) if `g` is Lorentzian of signature `(m, 1)` and has constant
strictly positive sectional curvature `κ > 0`. -/
def IsLocallyDeSitterSpacetime (m : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  TauCeti.Manifold.IsLorentzianMetric m g ∧ ∃ κ : ℝ, 0 < κ ∧ HasConstantSectionalCurvature g κ

theorem isLocallyDeSitterSpacetime_def (m : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsLocallyDeSitterSpacetime m g ↔
      TauCeti.Manifold.IsLorentzianMetric m g ∧
        ∃ κ : ℝ, 0 < κ ∧ HasConstantSectionalCurvature g κ := by rfl

@[simp, grind =]
theorem isLocallyDeSitterSpacetime_iff (m : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsLocallyDeSitterSpacetime m g ↔
      TauCeti.Manifold.IsLorentzianMetric m g ∧
        ∃ κ : ℝ, 0 < κ ∧ HasConstantSectionalCurvature g κ := by rfl

/-- A smooth nondegenerate metric `g` on `M` is a **locally anti-de Sitter spacetime** of spatial
dimension `m` (signature `(m, 1)`) if `g` is Lorentzian of signature `(m, 1)` and has constant
strictly negative sectional curvature `κ < 0`. -/
def IsLocallyAntiDeSitterSpacetime (m : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  TauCeti.Manifold.IsLorentzianMetric m g ∧ ∃ κ : ℝ, κ < 0 ∧ HasConstantSectionalCurvature g κ

theorem isLocallyAntiDeSitterSpacetime_def (m : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsLocallyAntiDeSitterSpacetime m g ↔
      TauCeti.Manifold.IsLorentzianMetric m g ∧
        ∃ κ : ℝ, κ < 0 ∧ HasConstantSectionalCurvature g κ := by rfl

@[simp, grind =]
theorem isLocallyAntiDeSitterSpacetime_iff (m : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsLocallyAntiDeSitterSpacetime m g ↔
      TauCeti.Manifold.IsLorentzianMetric m g ∧
        ∃ κ : ℝ, κ < 0 ∧ HasConstantSectionalCurvature g κ := by rfl

omit [T2Space M] in
/-- At every point `x` of a Lorentzian manifold of spatial dimension `m ≥ 1` (signature `(m, 1)`),
there exists a non-degenerate timelike--spacelike tangent 2-plane. -/
theorem exists_isNonDegeneratePlane_of_isLorentzianMetric
    {m : ℕ} (hm : 1 ≤ m) {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : TauCeti.Manifold.IsLorentzianMetric m g) (x : M) :
    ∃ u v : TangentSpace I x, g.IsNonDegeneratePlane x u v := by
  let Q := (g x).toBilinForm.toQuadraticMap
  have hsig := (isLorentzianMetric_iff m g).mp hg x
  have hsigPos : sigPos Q = m := by rw [← g.signature_fst x, hsig]
  have hsigNeg : sigNeg Q = 1 := by rw [← g.signature_snd x, hsig]
  have hneg : ¬ ∀ u : TangentSpace I x, 0 ≤ Q u := by
    rw [QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero, hsigNeg]; exact one_ne_zero
  have hpos : ¬ ∀ v : TangentSpace I x, Q v ≤ 0 := by
    rw [QuadraticForm.forall_nonpos_iff_sigPos_eq_zero, hsigPos]; omega
  push Not at hneg hpos
  obtain ⟨u, hu⟩ := hneg
  obtain ⟨v, hv⟩ := hpos
  change g x u u < 0 at hu
  change 0 < g x v v at hv
  refine ⟨u, v, ?_⟩
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    ContMDiffNondegenerateMetric.planeDisc_def]
  have hprod : g x u u * g x v v < 0 := mul_neg_of_neg_of_pos hu hv
  have hsq : 0 ≤ (g x u v) ^ 2 := sq_nonneg (g x u v)
  linarith

/-- Mutual exclusivity of locally de Sitter and locally anti-de Sitter spacetimes on any nonempty
manifold of spatial dimension `m ≥ 1`. -/
theorem not_isLocallyDeSitter_and_isLocallyAntiDeSitter [Nonempty M]
    {m : ℕ} (hm : 1 ≤ m) (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ¬ (IsLocallyDeSitterSpacetime m g ∧ IsLocallyAntiDeSitterSpacetime m g) := by
  rintro ⟨⟨hg, κ₁, hκ₁, hsec₁⟩, ⟨_, κ₂, hκ₂, hsec₂⟩⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, v, hnd⟩ := exists_isNonDegeneratePlane_of_isLorentzianMetric hm hg x
  have heq₁ := hsec₁ x u v hnd
  have heq₂ := hsec₂ x u v hnd
  linarith

/-- Any non-flat Lorentzian manifold of constant sectional curvature `κ` is either a locally de
Sitter spacetime or a locally anti-de Sitter spacetime. -/
theorem isLocallyDeSitter_or_antiDeSitter_of_hasConstantSectionalCurvature
    {m : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : TauCeti.Manifold.IsLorentzianMetric m g)
    (hR : ∃ x : M, g.leviCivitaConnection.curvatureTensor x ≠ 0)
    {κ : ℝ} (hsec : HasConstantSectionalCurvature g κ) :
    IsLocallyDeSitterSpacetime m g ∨ IsLocallyAntiDeSitterSpacetime m g := by
  rcases lt_or_gt_of_ne (ne_zero_of_hasConstantSectionalCurvature hR hsec) with hneg | hpos
  · exact Or.inr ⟨hg, κ, hneg, hsec⟩
  · exact Or.inl ⟨hg, κ, hpos, hsec⟩

end Spacetimes

/-! ### 5. Non-Vacuity and Benchmark Sanity Checks -/

section Benchmarks

/-- Any smooth Levi-Civita connection of `g` has the same curvature tensor as
`g.leviCivitaConnection`. -/
private theorem curvatureTensor_eq_of_isLeviCivitaConnection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (x : M) :
    g.leviCivitaConnection.curvatureTensor x = cov.curvatureTensor x := by
  have hcov_eq {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (y : M) :
      g.leviCivitaConnection Y y = cov Y y := by
    ext v
    exact g.isLeviCivitaConnection_leviCivitaConnection.uniqueness hcov
      (hY.mdifferentiable (by simp) y) v
  ext w u v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hVU : (fun y ↦ g.leviCivitaConnection V y (U y)) = fun y ↦ cov V y (U y) :=
    funext fun y ↦ by rw [hcov_eq hV y]
  have hVW : (fun y ↦ g.leviCivitaConnection V y (W y)) = fun y ↦ cov V y (W y) :=
    funext fun y ↦ by rw [hcov_eq hV y]
  rw [g.leviCivitaConnection.curvatureTensor_apply x hW hU hV, curvatureOperator_apply,
    hVU, hVW, hcov_eq (cov.contMDiff_apply hU hV) x, hcov_eq (cov.contMDiff_apply hW hV) x,
    hcov_eq hV x, ← curvatureOperator_apply, ← cov.curvatureTensor_apply x hW hU hV]

/-- Flat 3-dimensional Minkowski space (`minkowskiMetric3`) has constant sectional curvature `0`
and is Einstein with constant `0`, and is neither Ricci recurrent nor generalized Ricci recurrent
because flat manifolds are excluded from `(R)_n` and `(GR)_n`. -/
theorem minkowskiMetric3_constantCurvature_and_not_recurrent :
    HasConstantSectionalCurvature minkowskiMetric3 0 ∧
      IsEinsteinWith minkowskiMetric3 0 ∧
      ¬ IsRicciRecurrent minkowskiMetric3 ∧
      ¬ IsGeneralizedRicciRecurrent minkowskiMetric3 := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have hcompat : minkowskiMetric3.IsMetricCompatible cov0 :=
    ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mpr
      ((isParallelBilin_iff_derivBilinearTensor_eq_zero cov0 minkowskiMetric3).mp
        minkowskiMetric3_parallelBilin_witnesses.1)
  have hlc0 : minkowskiMetric3.IsLeviCivitaConnection cov0 :=
    ⟨hcompat, torsion_leviCivitaConnection_eq_zero _⟩
  have hcurv0 (x : EuclideanSpace ℝ (Fin 3)) :
      minkowskiMetric3.leviCivitaConnection.curvatureTensor x = 0 := by
    rw [curvatureTensor_eq_of_isLeviCivitaConnection hlc0 x,
      curvatureTensor_leviCivitaConnection_model_space x]
  have hsec0 : HasConstantSectionalCurvature minkowskiMetric3 0 := by
    rw [hasConstantSectionalCurvature_iff_curvatureTensor_eq]; intro x w u v; simp [hcurv0 x]
  refine ⟨hsec0, ?_, ?_, ?_⟩
  · simpa using isEinsteinWith_of_hasConstantSectionalCurvature hsec0
  · rintro ⟨A, ⟨⟨x, hx⟩, -, -⟩⟩; exact hx (hcurv0 x)
  · rintro ⟨A, B, ⟨⟨x, hx⟩, -, -, -⟩⟩; exact hx (hcurv0 x)

/-- Non-degenerate 3-dimensional positive witness: the round unit 3-sphere `S³ ⊂ ℝ⁴` carries a
smooth nondegenerate metric of constant sectional curvature `1`, Einstein constant `2`, and
generalized Ricci recurrent `(GR)_3` structure. -/
theorem exists_roundSphere3_generalizedRicciRecurrent :
    ∃ g : ContMDiffNondegenerateMetric (I := 𝓡 3)
        (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      HasConstantSectionalCurvature g 1 ∧
        IsEinsteinWith g 2 ∧
        IsGeneralizedRicciRecurrent g := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨by simp [finrank_euclideanSpace]⟩
  let gS3 := ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 1
  have hp0 : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [e0]
  let p0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨e0, hp0⟩
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨p0⟩
  have hlcS3 :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      (E := EuclideanSpace ℝ (Fin 3)) (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hR (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w u v : TangentSpace (𝓡 3) p) :
      gS3.leviCivitaConnection.curvatureTensor p w u v =
        (1 : ℝ) • (gS3 p u v • w - gS3 p w v • u) := by
    rw [curvatureTensor_eq_of_isLeviCivitaConnection hlcS3 p,
      TauCeti.curvatureTensor_sphere, one_smul,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
  have hsec1 : HasConstantSectionalCurvature gS3 1 :=
    (hasConstantSectionalCurvature_iff_curvatureTensor_eq gS3 1).mpr hR
  have heinst : IsEinsteinWith gS3 2 := by
    have h := isEinsteinWith_of_hasConstantSectionalCurvature hsec1
    have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * 1 = 2 := by
      norm_num [finrank_euclideanSpace]
    rwa [hdim] at h
  let hfun : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun q ↦ EuclideanSpace.proj 1 (q : EuclideanSpace ℝ (Fin 4))
  have hhfun : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ hfun :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 3))).of_le le_top
  let A := diffOneForm hfun hhfun
  have hA_ne : A ≠ 0 := by
    intro hA0
    have he1_ortho : e1 ∈ (ℝ ∙ (p0 : EuclideanSpace ℝ (Fin 4)))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
      simp [p0, e0, e1]
    let v0 : TangentSpace (𝓡 3) p0 :=
      (TauCeti.sphereTangentEquiv (n := 3) p0).symm ⟨e1, he1_ortho⟩
    have hv := congrArg (fun η ↦ η p0 v0) hA0
    simp only [A, diffOneForm_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
      zero_apply] at hv
    have hcoe_mdiff : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p0 :=
      (contMDiff_coe_sphere (n := 3) (m := 1) p0).mdifferentiableAt one_ne_zero
    have hmv : mvfderiv (𝓡 3) hfun p0 v0 =
        EuclideanSpace.proj 1 (mvfderiv (𝓡 3) Subtype.val p0 v0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).mvfderiv_comp_apply hcoe_mdiff v0
    have htan : mvfderiv (𝓡 3) Subtype.val p0 v0 = e1 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hmv, htan] at hv
    simp [e1] at hv
  have hdim3 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [finrank_euclideanSpace]
  exact ⟨gS3, hsec1, heinst, ⟨A, -(2 : ℝ) • A,
    isGeneralizedRicciRecurrentWith_of_isEinsteinWith hdim3 heinst two_ne_zero hA_ne⟩⟩

end Benchmarks

end Papers.arxiv_2107_05389

end
