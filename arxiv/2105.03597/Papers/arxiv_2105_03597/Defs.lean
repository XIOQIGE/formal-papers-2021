/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peibiao Zhao, Uday Chand De, Bülent Ünal,
   Krishnendu De, "Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid
   spacetime", arXiv:2105.03597 (v1), https://arxiv.org/abs/2105.03597, DOI:
   https://doi.org/10.1142/S0219887821502170. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import PaperLib.Geometry.RobertsonWalker.Concircular
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

import PaperLib.Geometry.PseudoRiemannian.Curvature
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Definitions and Upstream Curvature Identities for `arXiv:2105.03597v1`

Formalizes all compiled mathematical definitions and sound upstream differential-geometric
identities from Peibiao Zhao, Uday Chand De, Bülent Ünal, and Krishnendu De,
*Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid spacetime*
(`arXiv:2105.03597v1`, `manuscript.tex`).

## Main declarations

* `Papers.arxiv_2105_03597.IsChakiPseudosymmetricFor`,
  `Papers.arxiv_2105_03597.IsChakiPseudosymmetricCovector`,
  `Papers.arxiv_2105_03597.IsChakiPseudosymmetric`: Chaki pseudosymmetry (`(PS)_n`, eq. `(1)`).
* `Papers.arxiv_2105_03597.IsPerfectFluidSpacetime`: perfect fluid spacetimes (eq. `(1.1)`).
* `Papers.arxiv_2105_03597.IsGRWSpacetime`,
  `Papers.arxiv_2105_03597.AdmitsTorseFormingRicciEigenvector`: generalized Robertson--Walker
  spacetimes (warped products `-I ×_f M` and Theorem B characterization).
* `Papers.arxiv_2105_03597.IsConformallyFlat`: Weyl conformal flatness (`W = 0`).
* `Papers.arxiv_2105_03597.SatisfiesEinsteinEq`,
  `Papers.arxiv_2105_03597.IsViscousFluidStressEnergy`,
  `Papers.arxiv_2105_03597.IsDustFluidStressEnergy`: Einstein field equations without cosmological
  constant (eq. `(3a)`), viscous fluid (eq. `(4.1)`), and dust fluid (eq. `(4.6)`).
* `Papers.arxiv_2105_03597.derivRicciTensor_of_isChakiPseudosymmetric`,
  `Papers.arxiv_2105_03597.mvfderiv_scalarCurvature_of_isChakiPseudosymmetric`,
  `Papers.arxiv_2105_03597.ricciTensor_sharp_eq_of_isChakiPseudosymmetric_const_scalarCurvature`:
  contracted Chaki `(PS)_n` Ricci eigenvalue identity (`manuscript.tex:367-369`).
* `Papers.arxiv_2105_03597.curvature_torseForming_eq`,
  `Papers.arxiv_2105_03597.ricciTensor_torseForming_eq`: torse-forming curvature and Ricci
  identities (`manuscript.tex:213, 217`).
* Naturality of curvature and covariant derivative of curvature under `IsLocalIsometry`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2105_03597

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The algebraic **Chaki pseudosymmetry equation** `(PS)_n` (Sen--Chaki 1967, Chaki 1987;
`manuscript.tex:150`, eq. `(1)`) for a covector assignment `η`:
`(∇_l Rm)(h, i, j, k) = 2 η_l Rm(h, i, j, k) + η_h Rm(l, i, j, k) + η_i Rm(h, l, j, k)
  + η_j Rm(h, i, l, k) + η_k Rm(h, i, j, l)`. -/
def IsChakiPseudosymmetricFor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (l h i j k : TangentSpace I x),
    g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x l h i j) k =
      2 * η x l * g.riemannTensor g.leviCivitaConnection x h i j k +
        η x h * g.riemannTensor g.leviCivitaConnection x l i j k +
        η x i * g.riemannTensor g.leviCivitaConnection x h l j k +
        η x j * g.riemannTensor g.leviCivitaConnection x h i l k +
        η x k * g.riemannTensor g.leviCivitaConnection x h i j l

theorem isChakiPseudosymmetricFor_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsChakiPseudosymmetricFor g η ↔
      ∀ (x : M) (l h i j k : TangentSpace I x),
        g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x l h i j) k =
          2 * η x l * g.riemannTensor g.leviCivitaConnection x h i j k +
            η x h * g.riemannTensor g.leviCivitaConnection x l i j k +
            η x i * g.riemannTensor g.leviCivitaConnection x h l j k +
            η x j * g.riemannTensor g.leviCivitaConnection x h i l k +
            η x k * g.riemannTensor g.leviCivitaConnection x h i j l := Iff.rfl

@[simp, grind =]
theorem isChakiPseudosymmetricFor_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsChakiPseudosymmetricFor g η ↔
      ∀ (x : M) (l h i j k : TangentSpace I x),
        g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x l h i j) k =
          2 * η x l * g.riemannTensor g.leviCivitaConnection x h i j k +
            η x h * g.riemannTensor g.leviCivitaConnection x l i j k +
            η x i * g.riemannTensor g.leviCivitaConnection x h l j k +
            η x j * g.riemannTensor g.leviCivitaConnection x h i l k +
            η x k * g.riemannTensor g.leviCivitaConnection x h i j l := Iff.rfl

/-- Smooth nonzero Chaki pseudosymmetry `1`-form `η` for `(M, g)`. -/
def IsChakiPseudosymmetricCovector
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (η x)) ∧
    (∃ x : M, η x ≠ 0) ∧
    IsChakiPseudosymmetricFor g η

theorem isChakiPseudosymmetricCovector_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsChakiPseudosymmetricCovector g η ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (η x)) ∧
        (∃ x : M, η x ≠ 0) ∧
        IsChakiPseudosymmetricFor g η := Iff.rfl

@[simp, grind =]
theorem isChakiPseudosymmetricCovector_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsChakiPseudosymmetricCovector g η ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (η x)) ∧
        (∃ x : M, η x ≠ 0) ∧
        IsChakiPseudosymmetricFor g η := Iff.rfl

/-- `(M, g)` is a **Chaki pseudosymmetric manifold `(PS)_n`** (`manuscript.tex:147-154`, eq. `(1)`)
if there exists a smooth nonzero `1`-form `η` satisfying `IsChakiPseudosymmetricCovector g η`. -/
def IsChakiPseudosymmetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ η : (x : M) → TangentSpace I x →L[ℝ] ℝ, IsChakiPseudosymmetricCovector g η

theorem isChakiPseudosymmetric_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsChakiPseudosymmetric g ↔
      ∃ η : (x : M) → TangentSpace I x →L[ℝ] ℝ, IsChakiPseudosymmetricCovector g η := Iff.rfl

@[simp, grind =]
theorem isChakiPseudosymmetric_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsChakiPseudosymmetric g ↔
      ∃ η : (x : M) → TangentSpace I x →L[ℝ] ℝ, IsChakiPseudosymmetricCovector g η := Iff.rfl

/-- `(M, g)` is a **perfect fluid spacetime** (`manuscript.tex:138-143`, eq. `(1.1)`) if its Ricci
tensor is non-vanishing and satisfies `Ric = α g + β (A♭ ⊗ A♭)` for smooth functions `α, β : M → ℝ`
and a smooth unit timelike vector field `A` (`g(A, A) = -1`). -/
def IsPerfectFluidSpacetime
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  (∃ x : M, g.leviCivitaConnection.ricciTensor x ≠ 0) ∧
    ∃ (α β : M → ℝ) (A : Π x : M, TangentSpace I x),
      ContMDiff I 𝓘(ℝ) ∞ α ∧
      ContMDiff I 𝓘(ℝ) ∞ β ∧
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, A x⟩ : TangentBundle I M)) ∧
      (∀ x : M, g x (A x) (A x) = -1) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v =
          α x * g x u v + β x * g x (A x) u * g x (A x) v

theorem isPerfectFluidSpacetime_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsPerfectFluidSpacetime g ↔
      (∃ x : M, g.leviCivitaConnection.ricciTensor x ≠ 0) ∧
        ∃ (α β : M → ℝ) (A : Π x : M, TangentSpace I x),
          ContMDiff I 𝓘(ℝ) ∞ α ∧
          ContMDiff I 𝓘(ℝ) ∞ β ∧
          ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, A x⟩ : TangentBundle I M)) ∧
          (∀ x : M, g x (A x) (A x) = -1) ∧
          ∀ (x : M) (u v : TangentSpace I x),
            g.leviCivitaConnection.ricciTensor x u v =
              α x * g x u v + β x * g x (A x) u * g x (A x) v := Iff.rfl

@[simp, grind =]
theorem isPerfectFluidSpacetime_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsPerfectFluidSpacetime g ↔
      (∃ x : M, g.leviCivitaConnection.ricciTensor x ≠ 0) ∧
        ∃ (α β : M → ℝ) (A : Π x : M, TangentSpace I x),
          ContMDiff I 𝓘(ℝ) ∞ α ∧
          ContMDiff I 𝓘(ℝ) ∞ β ∧
          ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, A x⟩ : TangentBundle I M)) ∧
          (∀ x : M, g x (A x) (A x) = -1) ∧
          ∀ (x : M) (u v : TangentSpace I x),
            g.leviCivitaConnection.ricciTensor x u v =
              α x * g x u v + β x * g x (A x) u * g x (A x) v := Iff.rfl

/-- `(M, g)` is **conformally flat** (`manuscript.tex:185, 344`) in the Weyl sense (`W = 0`). -/
def IsConformallyFlat
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, g.weylTensor g.leviCivitaConnection x = 0

theorem isConformallyFlat_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsConformallyFlat g ↔ ∀ x : M, g.weylTensor g.leviCivitaConnection x = 0 := Iff.rfl

@[simp, grind =]
theorem isConformallyFlat_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsConformallyFlat g ↔ ∀ x : M, g.weylTensor g.leviCivitaConnection x = 0 := Iff.rfl

/-- `(M, g)` admits a **unit timelike torse-forming Ricci eigenvector** (`manuscript.tex:136`,
Theorem B; `manuscript.tex:200`, eq. `(4)`): a smooth unit timelike vector field `u` satisfying
`∇_w u = φ (w + g(w, u) u)` and `Ric(w, u) = μ * g(w, u)`. -/
def AdmitsTorseFormingRicciEigenvector
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ (u : Π x : M, TangentSpace I x) (φ μ : M → ℝ),
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)) ∧
    ContMDiff I 𝓘(ℝ) ∞ φ ∧
    (∀ x : M, g x (u x) (u x) = -1) ∧
    (∀ (x : M) (w : TangentSpace I x),
      g.leviCivitaConnection u x w = φ x • (w + g x w (u x) • u x)) ∧
    ∀ (x : M) (w : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x w (u x) = μ x * g x w (u x)

theorem admitsTorseFormingRicciEigenvector_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    AdmitsTorseFormingRicciEigenvector g ↔
      ∃ (u : Π x : M, TangentSpace I x) (φ μ : M → ℝ),
        ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)) ∧
        ContMDiff I 𝓘(ℝ) ∞ φ ∧
        (∀ x : M, g x (u x) (u x) = -1) ∧
        (∀ (x : M) (w : TangentSpace I x),
          g.leviCivitaConnection u x w = φ x • (w + g x w (u x) • u x)) ∧
        ∀ (x : M) (w : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x w (u x) = μ x * g x w (u x) := Iff.rfl

@[simp, grind =]
theorem admitsTorseFormingRicciEigenvector_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    AdmitsTorseFormingRicciEigenvector g ↔
      ∃ (u : Π x : M, TangentSpace I x) (φ μ : M → ℝ),
        ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)) ∧
        ContMDiff I 𝓘(ℝ) ∞ φ ∧
        (∀ x : M, g x (u x) (u x) = -1) ∧
        (∀ (x : M) (w : TangentSpace I x),
          g.leviCivitaConnection u x w = φ x • (w + g x w (u x) • u x)) ∧
        ∀ (x : M) (w : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x w (u x) = μ x * g x w (u x) := Iff.rfl

/-- **Einstein's field equations without cosmological constant** (`manuscript.tex:166-170`,
eq. `(3a)`): `Ric - (R / 2) g = κ T`. -/
def SatisfiesEinsteinEq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (κ : ℝ) (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    g.leviCivitaConnection.ricciTensor x u v -
      (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = κ * T x u v

theorem satisfiesEinsteinEq_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (κ : ℝ) (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    SatisfiesEinsteinEq g κ T ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v -
          (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = κ * T x u v := Iff.rfl

@[simp, grind =]
theorem satisfiesEinsteinEq_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (κ : ℝ) (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    SatisfiesEinsteinEq g κ T ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v -
          (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = κ * T x u v := Iff.rfl

end CoreDefinitions

section StressEnergyDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Perfect fluid stress-energy tensor** (`manuscript.tex:159-163`, eq. `(2)`):
`T = (σ + p) A ⊗ A + p g`, where `A` is a smooth unit timelike `1`-form. -/
def IsPerfectFluidStressEnergy
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p σ : M → ℝ) (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (A x)) ∧
    (∀ x : M, g x (g.sharp x (A x)) (g.sharp x (A x)) = -1) ∧
    ∀ (x : M) (u w : TangentSpace I x),
      T x u w = (σ x + p x) * A x u * A x w + p x * g x u w

theorem isPerfectFluidStressEnergy_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p σ : M → ℝ) (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsPerfectFluidStressEnergy g T p σ A ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (A x)) ∧
        (∀ x : M, g x (g.sharp x (A x)) (g.sharp x (A x)) = -1) ∧
        ∀ (x : M) (u w : TangentSpace I x),
          T x u w = (σ x + p x) * A x u * A x w + p x * g x u w := Iff.rfl

@[simp, grind =]
theorem isPerfectFluidStressEnergy_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p σ : M → ℝ) (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsPerfectFluidStressEnergy g T p σ A ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (A x)) ∧
        (∀ x : M, g x (g.sharp x (A x)) (g.sharp x (A x)) = -1) ∧
        ∀ (x : M) (u w : TangentSpace I x),
          T x u w = (σ x + p x) * A x u * A x w + p x * g x u w := Iff.rfl

/-- **Viscous fluid stress-energy tensor** (`manuscript.tex:372-376`, eq. `(4.1)`):
`T = (p + σ) v ⊗ v + p g + D`, where `v` is a smooth unit timelike `1`-form and `D` is a
symmetric traceless `(0, 2)` anisotropic pressure tensor satisfying `D(·, v♯) = 0`. -/
def IsViscousFluidStressEnergy
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p σ : M → ℝ) (v : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (v x)) ∧
    (∀ x : M, g x (g.sharp x (v x)) (g.sharp x (v x)) = -1) ∧
    (∀ (x : M) (u w : TangentSpace I x), D x u w = D x w u) ∧
    (∀ (x : M) (u : TangentSpace I x), D x u (g.sharp x (v x)) = 0) ∧
    (∀ x : M, (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x).toBilinForm = 0) ∧
    ∀ (x : M) (u w : TangentSpace I x),
      T x u w = (p x + σ x) * v x u * v x w + p x * g x u w + D x u w

theorem isViscousFluidStressEnergy_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p σ : M → ℝ) (v : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsViscousFluidStressEnergy g T p σ v D ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (v x)) ∧
        (∀ x : M, g x (g.sharp x (v x)) (g.sharp x (v x)) = -1) ∧
        (∀ (x : M) (u w : TangentSpace I x), D x u w = D x w u) ∧
        (∀ (x : M) (u : TangentSpace I x), D x u (g.sharp x (v x)) = 0) ∧
        (∀ x : M, (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x).toBilinForm = 0) ∧
        ∀ (x : M) (u w : TangentSpace I x),
          T x u w = (p x + σ x) * v x u * v x w + p x * g x u w + D x u w := Iff.rfl

@[simp, grind =]
theorem isViscousFluidStressEnergy_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p σ : M → ℝ) (v : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsViscousFluidStressEnergy g T p σ v D ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (v x)) ∧
        (∀ x : M, g x (g.sharp x (v x)) (g.sharp x (v x)) = -1) ∧
        (∀ (x : M) (u w : TangentSpace I x), D x u w = D x w u) ∧
        (∀ (x : M) (u : TangentSpace I x), D x u (g.sharp x (v x)) = 0) ∧
        (∀ x : M, (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x).toBilinForm = 0) ∧
        ∀ (x : M) (u w : TangentSpace I x),
          T x u w = (p x + σ x) * v x u * v x w + p x * g x u w + D x u w := Iff.rfl

/-- **Dust (pressureless) fluid stress-energy tensor** (`manuscript.tex:406-410`, eq. `(4.6)`):
`T = σ u ⊗ u` for a smooth unit timelike `1`-form `u`. -/
def IsDustFluidStressEnergy
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (σ : M → ℝ) (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (u x)) ∧
    (∀ x : M, g x (g.sharp x (u x)) (g.sharp x (u x)) = -1) ∧
    ∀ (x : M) (w z : TangentSpace I x), T x w z = σ x * u x w * u x z

theorem isDustFluidStressEnergy_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (σ : M → ℝ) (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsDustFluidStressEnergy g T σ u ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (u x)) ∧
        (∀ x : M, g x (g.sharp x (u x)) (g.sharp x (u x)) = -1) ∧
        ∀ (x : M) (w z : TangentSpace I x), T x w z = σ x * u x w * u x z := Iff.rfl

@[simp, grind =]
theorem isDustFluidStressEnergy_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (σ : M → ℝ) (u : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsDustFluidStressEnergy g T σ u ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (u x)) ∧
        (∀ x : M, g x (g.sharp x (u x)) (g.sharp x (u x)) = -1) ∧
        ∀ (x : M) (w z : TangentSpace I x), T x w z = σ x * u x w * u x z := Iff.rfl

end StressEnergyDefinitions

section GRWDefinition

universe u

/-- `(M, g)` is a **generalized Robertson--Walker (`GRW`) spacetime** (`manuscript.tex:124`) if it
is globally isometric to a warped product `-I ×_f F` (`grwWarpedMetric U f hf hf_pos gF`) for a
nonempty connected open interval `U : Opens ℝ`, a smooth positive warping function `f : U → ℝ`, and
a Hausdorff smooth Riemannian manifold `(F, gF)` with `dim F + 1 = dim M`. -/
def IsGRWSpacetime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ (U : Opens ℝ), U.1.Nonempty ∧ IsPreconnected (U : Set ℝ) ∧
    ∃ (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
      (EF : Type u) (_ : NormedAddCommGroup EF) (_ : NormedSpace ℝ EF) (_ : FiniteDimensional ℝ EF)
      (HF : Type u) (_ : TopologicalSpace HF) (JF : ModelWithCorners ℝ EF HF)
      (F : Type u) (_ : TopologicalSpace F) (_ : ChartedSpace HF F)
      (_ : IsManifold JF ∞ F) (_ : T2Space F)
      (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
      (φ : M ≃ₘ^∞⟮I, 𝓘(ℝ, ℝ).prod JF⟯ (U × F)),
      g.IsLocalIsometry (grwWarpedMetric U f hf hf_pos gF) φ

theorem isGRWSpacetime_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsGRWSpacetime g ↔
      ∃ (U : Opens ℝ), U.1.Nonempty ∧ IsPreconnected (U : Set ℝ) ∧
        ∃ (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
          (EF : Type u) (_ : NormedAddCommGroup EF) (_ : NormedSpace ℝ EF)
          (_ : FiniteDimensional ℝ EF)
          (HF : Type u) (_ : TopologicalSpace HF) (JF : ModelWithCorners ℝ EF HF)
          (F : Type u) (_ : TopologicalSpace F) (_ : ChartedSpace HF F)
          (_ : IsManifold JF ∞ F) (_ : T2Space F)
          (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
          (φ : M ≃ₘ^∞⟮I, 𝓘(ℝ, ℝ).prod JF⟯ (U × F)),
          g.IsLocalIsometry (grwWarpedMetric U f hf hf_pos gF) φ := Iff.rfl

end GRWDefinition

section ContractedChakiIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_apply_basis_smul_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (z : TangentSpace I x) :
    ∑ i, g x z (b i) • (g x).toBilinForm.dualBasis (g.nondegenerate x) b i = z := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  conv_rhs => rw [← d.sum_repr z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.BilinForm.dualBasis_repr_apply]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_apply_dualBasis_smul_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (z : TangentSpace I x) :
    ∑ i, g x z ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) • b i = z := by
  have hb' : (g x).toBilinForm.dualBasis (g.nondegenerate x)
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) b) = b :=
    (g x).toBilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
  conv_rhs => rw [← b.sum_repr z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := congrArg (fun bas : Module.Basis ι ℝ (TangentSpace I x) ↦ bas.repr z i) hb'.symm
  rw [LinearMap.BilinForm.dualBasis_repr_apply] at hd
  rw [hd]
  rfl

omit [T2Space M] in
private lemma sharp_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (η : TangentSpace I x →L[ℝ] ℝ) :
    g.sharp x η = ∑ i, η ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) • b i := by
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun w ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero, g.apply_sharp_apply]
  have hrep := sum_apply_basis_smul_dualBasis g x b w
  conv_lhs => rw [← hrep]
  simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, g.apply_comm]
  rfl

private lemma sum_dualBasis_smul_riemann_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (η : TangentSpace I x →L[ℝ] ℝ)
    (l u w : TangentSpace I x) :
    ∑ i, η ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) *
        g.riemannTensor g.leviCivitaConnection x l u w (b i) =
      g.riemannTensor g.leviCivitaConnection x l u w (g.sharp x η) := by
  have h : (∑ i, η ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) • b i) = g.sharp x η :=
    (sharp_eq_sum_dualBasis g x b η).symm
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma sum_dualBasis_smul_riemann_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (η : TangentSpace I x →L[ℝ] ℝ)
    (u w l : TangentSpace I x) :
    ∑ i, η (b i) *
        g.riemannTensor g.leviCivitaConnection x
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) u w l =
      g.riemannTensor g.leviCivitaConnection x (g.sharp x η) u w l := by
  have hrep : (∑ i, η (b i) • (g x).toBilinForm.dualBasis (g.nondegenerate x) b i) =
      g.sharp x η := by
    rw [← sub_eq_zero]
    refine (g.nondegenerate x).1 _ fun z ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero,
      g.apply_sharp_apply]
    have hw := sum_apply_dualBasis_smul_basis g x b z
    conv_rhs => rw [← hw]
    simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, g.apply_comm]
    rfl
  rw [← hrep]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- **First contraction of Chaki `(PS)_n`**: covariant derivative of the Ricci tensor
(`manuscript.tex:367`). -/
theorem derivRicciTensor_of_isChakiPseudosymmetric
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : IsChakiPseudosymmetricFor g η) (x : M) (u w l : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x u w l =
      2 * η x l * g.leviCivitaConnection.ricciTensor x u w +
        η x u * g.leviCivitaConnection.ricciTensor x l w +
        η x w * g.leviCivitaConnection.ricciTensor x u l +
        g.riemannTensor g.leviCivitaConnection x l u w (g.sharp x (η x)) +
        g.riemannTensor g.leviCivitaConnection x (g.sharp x (η x)) u w l := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hlhs : g.leviCivitaConnection.derivRicciTensor x u w l =
      ∑ i, g x (g.leviCivitaConnection.derivCurvatureTensor
        g.leviCivitaConnection x l (d i) u w) (b i) := by
    rw [g.leviCivitaConnection.derivRicciTensor_eq_trace x u w l,
      ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
    rfl
  rw [hlhs]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :=
    (isChakiPseudosymmetricFor_iff g η).mp hη x l (d i) u w (b i)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, g.riemannTensor g.leviCivitaConnection x (d i) u w (b i) =
      g.leviCivitaConnection.ricciTensor x u w :=
    (g.ricciTensor_eq_sum_riemannTensor_dualBasis g.leviCivitaConnection x b u w).symm
  have h2 : ∑ i, η x (d i) * g.riemannTensor g.leviCivitaConnection x l u w (b i) =
      g.riemannTensor g.leviCivitaConnection x l u w (g.sharp x (η x)) :=
    sum_dualBasis_smul_riemann_left g x b (η x) l u w
  have h3 : ∑ i, g.riemannTensor g.leviCivitaConnection x (d i) l w (b i) =
      g.leviCivitaConnection.ricciTensor x l w :=
    (g.ricciTensor_eq_sum_riemannTensor_dualBasis g.leviCivitaConnection x b l w).symm
  have h4 : ∑ i, g.riemannTensor g.leviCivitaConnection x (d i) u l (b i) =
      g.leviCivitaConnection.ricciTensor x u l :=
    (g.ricciTensor_eq_sum_riemannTensor_dualBasis g.leviCivitaConnection x b u l).symm
  have h5 : ∑ i, η x (b i) * g.riemannTensor g.leviCivitaConnection x (d i) u w l =
      g.riemannTensor g.leviCivitaConnection x (g.sharp x (η x)) u w l :=
    sum_dualBasis_smul_riemann_right g x b (η x) u w l
  rw [h1, h2, h3, h4, h5]
  ring

private lemma sum_dualBasis_riemann_first_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ∑ i, g.riemannTensor g.leviCivitaConnection x u (b i)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) v =
      g.leviCivitaConnection.ricciTensor x u v := by
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hb' : (g x).toBilinForm.dualBasis (g.nondegenerate x) d = b :=
    (g x).toBilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
  have hsymm (i : ι) :
      g.riemannTensor g.leviCivitaConnection x u (b i) (d i) v =
        g.riemannTensor g.leviCivitaConnection x (b i) u v (d i) := by
    rw [g.riemannTensor_antisymm_first g.leviCivitaConnection x u (b i) (d i) v,
      hLC.isMetricCompatible.riemannTensor_antisymm_last x (b i) u (d i) v, neg_neg]
  have hsum : ∑ i, g.riemannTensor g.leviCivitaConnection x u (b i) (d i) v =
      ∑ i, g.riemannTensor g.leviCivitaConnection x (b i) u v (d i) :=
    Finset.sum_congr rfl fun i _ ↦ hsymm i
  change ∑ i, g.riemannTensor g.leviCivitaConnection x u (b i) (d i) v = _
  rw [hsum, ← hb']
  exact (g.ricciTensor_eq_sum_riemannTensor_dualBasis g.leviCivitaConnection x d u v).symm

/-- **Twice-contracted Chaki `(PS)_n` scalar-curvature identity** (`manuscript.tex:369`):
`dR_x(l) = 2 η_x(l) R(x) + 4 Ric_x(l, η♯(x))`. -/
theorem mvfderiv_scalarCurvature_of_isChakiPseudosymmetric
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : IsChakiPseudosymmetricFor g η) (x : M) (l : TangentSpace I x) :
    mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x l =
      2 * η x l * g.scalarCurvature g.leviCivitaConnection x +
        4 * g.leviCivitaConnection.ricciTensor x l (g.sharp x (η x)) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  rw [← hLC.isMetricCompatible.sum_derivRicciTensor_dualBasis_eq_mvfderiv_scalarCurvature x b l]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :=
    derivRicciTensor_of_isChakiPseudosymmetric hη x (b i) (d i) l
  have hsum :
      ∑ i, g.leviCivitaConnection.derivRicciTensor x (b i) (d i) l =
        ∑ i, (2 * η x l * g.leviCivitaConnection.ricciTensor x (b i) (d i) +
          η x (b i) * g.leviCivitaConnection.ricciTensor x l (d i) +
          η x (d i) * g.leviCivitaConnection.ricciTensor x (b i) l +
          g.riemannTensor g.leviCivitaConnection x l (b i) (d i) (g.sharp x (η x)) +
          g.riemannTensor g.leviCivitaConnection x (g.sharp x (η x)) (b i) (d i) l) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  change ∑ i, g.leviCivitaConnection.derivRicciTensor x (b i) (d i) l = _
  rw [hsum]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsc : ∑ i, g.leviCivitaConnection.ricciTensor x (b i) (d i) =
      g.scalarCurvature g.leviCivitaConnection x := by
    rw [g.scalarCurvature_def,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
  have hη_sharp_1 :
      ∑ i, η x (b i) * g.leviCivitaConnection.ricciTensor x l (d i) =
        g.leviCivitaConnection.ricciTensor x l (g.sharp x (η x)) := by
    have hrep : (∑ i, η x (b i) • d i) = g.sharp x (η x) := by
      rw [← sub_eq_zero]
      refine (g.nondegenerate x).1 _ fun z ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero,
        g.apply_sharp_apply]
      have hw := sum_apply_dualBasis_smul_basis g x b z
      conv_rhs => rw [← hw]
      simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [d]
      rw [mul_comm, g.apply_comm]
      rfl
    rw [← hrep]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hη_sharp_2 :
      ∑ i, η x (d i) * g.leviCivitaConnection.ricciTensor x (b i) l =
        g.leviCivitaConnection.ricciTensor x l (g.sharp x (η x)) := by
    have hsharp : (∑ i, η x (d i) • b i) = g.sharp x (η x) := by
      dsimp only [d]
      exact (sharp_eq_sum_dualBasis g x b (η x)).symm
    have hlhs :
        ∑ i, η x (d i) * g.leviCivitaConnection.ricciTensor x (b i) l =
          g.leviCivitaConnection.ricciTensor x (∑ i, η x (d i) • b i) l := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hlhs, hsharp, hLC.ricciTensor_comm]
  have hrm_1 :
      ∑ i, g.riemannTensor g.leviCivitaConnection x l (b i) (d i) (g.sharp x (η x)) =
        g.leviCivitaConnection.ricciTensor x l (g.sharp x (η x)) :=
    sum_dualBasis_riemann_first_four g x b l (g.sharp x (η x))
  have hrm_2 :
      ∑ i, g.riemannTensor g.leviCivitaConnection x (g.sharp x (η x)) (b i) (d i) l =
        g.leviCivitaConnection.ricciTensor x l (g.sharp x (η x)) := by
    rw [sum_dualBasis_riemann_first_four g x b (g.sharp x (η x)) l]
    exact hLC.ricciTensor_comm x _ l
  rw [hsc, hη_sharp_1, hη_sharp_2, hrm_1, hrm_2]
  ring

/-- **Constant-scalar-curvature Ricci eigenvalue lemma for `(PS)_n`** (`manuscript.tex:369`):
if `g.scalarCurvature = const R₀` and `g` satisfies `IsChakiPseudosymmetricFor g η`, then
`Ric_x(u, η♯(x)) = -(R(x) / 2) * η_x(u)`. -/
theorem ricciTensor_sharp_eq_of_isChakiPseudosymmetric_const_scalarCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {η : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hη : IsChakiPseudosymmetricFor g η)
    {R₀ : ℝ} (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u (g.sharp x (η x)) =
      -(g.scalarCurvature g.leviCivitaConnection x / 2) * η x u := by
  have hconst : g.scalarCurvature g.leviCivitaConnection = fun _ ↦ R₀ := funext hR
  have hdiff := mvfderiv_scalarCurvature_of_isChakiPseudosymmetric hη x u
  rw [hconst, mvfderiv_const, _root_.zero_apply] at hdiff
  rw [← hconst] at hdiff
  linarith

end ContractedChakiIdentities

section TorseFormingIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Curvature identity for torse-forming vector fields** (`manuscript.tex:213`, eq. `(6)`):
if `∇_w v = φ (w + g(w, v) v)`, then for `w_x(u) = dφ_x(u) - φ(x)^2 g_x(u, v_x)` we have
`R(j, k) v = w(j) (k + g(k, v) v) - w(k) (j + g(j, v) v)`. -/
theorem curvature_torseForming_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {φ : M → ℝ}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (htf : ∀ (x : M) (w : TangentSpace I x),
      g.leviCivitaConnection v x w = φ x • (w + g x w (v x) • v x))
    (x : M) (j k : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x j k (v x) =
      (mvfderiv I φ x j - φ x ^ 2 * g x j (v x)) • (k + g x k (v x) • v x) -
        (mvfderiv I φ x k - φ x ^ 2 * g x k (v x)) • (j + g x j (v x) • v x) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨J, hJ, rfl⟩ := exists_contMDiff_section_eq I E ∞ j
  obtain ⟨K, hK, rfl⟩ := exists_contMDiff_section_eq I E ∞ k
  have htor := (g.leviCivitaConnection.torsion_eq_zero_iff.mp hLC.torsion)
    ((hJ x).mdifferentiableAt (by simp)) ((hK x).mdifferentiableAt (by simp))
  have hmc := (g.isMetricCompatible_def.mp hLC.isMetricCompatible)
  let α : Π y : M, ℝ := fun y ↦ φ y * g y (K y) (v y)
  let β : Π y : M, ℝ := fun y ↦ φ y * g y (J y) (v y)
  have hKvd : MDiffAt (fun y ↦ g y (K y) (v y)) x :=
    g.mdifferentiableAt_apply ((hK x).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp))
  have hJvd : MDiffAt (fun y ↦ g y (J y) (v y)) x :=
    g.mdifferentiableAt_apply ((hJ x).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp))
  have hφd : MDiffAt φ x := (hφ x).mdifferentiableAt (by simp)
  have hα : MDiffAt α x := hφd.mul hKvd
  have hβ : MDiffAt β x := hφd.mul hJvd
  have hKV : (fun y ↦ g.leviCivitaConnection v y (K y)) = φ • K + α • v := by
    funext y; simp only [Pi.add_apply, Pi.smul_apply', htf y (K y), smul_add, smul_smul, α]
  have hJV : (fun y ↦ g.leviCivitaConnection v y (J y)) = φ • J + β • v := by
    funext y; simp only [Pi.add_apply, Pi.smul_apply', htf y (J y), smul_add, smul_smul, β]
  rw [curvatureTensor_apply _ x hJ hK hv, curvatureOperator_apply, hKV, hJV]
  have h1 : g.leviCivitaConnection (φ • K + α • v) x (J x) =
      g.leviCivitaConnection (φ • K) x (J x) + g.leviCivitaConnection (α • v) x (J x) := by
    have hadd := g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (((hφ.smul_section hK) x).mdifferentiableAt (by simp))
      ((((hφ.mul (contMDiff_metric_apply g hK hv)).smul_section hv) x).mdifferentiableAt (by simp))
    exact congrArg (fun L ↦ L (J x)) hadd
  have h2 : g.leviCivitaConnection (φ • J + β • v) x (K x) =
      g.leviCivitaConnection (φ • J) x (K x) + g.leviCivitaConnection (β • v) x (K x) := by
    have hadd := g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (((hφ.smul_section hJ) x).mdifferentiableAt (by simp))
      ((((hφ.mul (contMDiff_metric_apply g hJ hv)).smul_section hv) x).mdifferentiableAt (by simp))
    exact congrArg (fun L ↦ L (K x)) hadd
  rw [h1, h2,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hK x).mdifferentiableAt (by simp)) hφd trivial,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hJ x).mdifferentiableAt (by simp)) hφd trivial,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hv x).mdifferentiableAt (by simp)) hα trivial,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hv x).mdifferentiableAt (by simp)) hβ trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hdα : mvfderiv I α x (J x) =
      mvfderiv I φ x (J x) * g x (K x) (v x) +
        φ x * (g x (g.leviCivitaConnection K x (J x)) (v x) +
          g x (K x) (g.leviCivitaConnection v x (J x))) := by
    have hm := congrArg (fun L ↦ L (J x)) (mvfderiv_fun_mul hφd hKvd)
    simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul] at hm
    rw [hm, hmc ((hK x).mdifferentiableAt (by simp)) ((hv x).mdifferentiableAt (by simp)) (J x)]
    ring
  have hdβ : mvfderiv I β x (K x) =
      mvfderiv I φ x (K x) * g x (J x) (v x) +
        φ x * (g x (g.leviCivitaConnection J x (K x)) (v x) +
          g x (J x) (g.leviCivitaConnection v x (K x))) := by
    have hm := congrArg (fun L ↦ L (K x)) (mvfderiv_fun_mul hφd hJvd)
    simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul] at hm
    rw [hm, hmc ((hJ x).mdifferentiableAt (by simp)) ((hv x).mdifferentiableAt (by simp)) (K x)]
    ring
  have hsym_JK : g x (K x) (g.leviCivitaConnection v x (J x)) =
      g x (J x) (g.leviCivitaConnection v x (K x)) := by
    rw [htf x (J x), htf x (K x)]
    simp only [map_smul, smul_eq_mul, map_add, add_apply, smul_apply, g.apply_comm x (K x)]
    ring
  rw [hdα, hdβ, hsym_JK, htf x (J x), htf x (K x), htf x (mlieBracket I J K x)]
  have hbr : g.leviCivitaConnection K x (J x) - g.leviCivitaConnection J x (K x) =
      mlieBracket I J K x := htor
  have hbr_g : g x (g.leviCivitaConnection K x (J x)) (v x) -
      g x (g.leviCivitaConnection J x (K x)) (v x) =
      g x (mlieBracket I J K x) (v x) := by
    rw [← hbr, map_sub, sub_apply]
  dsimp only [α, β]
  have h1_lhs :
      φ x • g.leviCivitaConnection K x (J x) - φ x • g.leviCivitaConnection J x (K x) -
        φ x • mlieBracket I J K x = 0 := by
    rw [← smul_sub, ← smul_sub, hbr, sub_self, smul_zero]
  have h2_lhs :
      (φ x * (g x (g.leviCivitaConnection K x (J x)) (v x) -
        g x (g.leviCivitaConnection J x (K x)) (v x))) • v x -
        (φ x * g x (mlieBracket I J K x) (v x)) • v x = 0 := by
    rw [hbr_g, sub_self]
  have h3_lhs :
      (φ x * g x (K x) (v x)) • (φ x • (J x + g x (J x) (v x) • v x)) -
        (φ x * g x (J x) (v x)) • (φ x • (K x + g x (K x) (v x) • v x)) =
      (φ x ^ 2 * g x (K x) (v x)) • J x - (φ x ^ 2 * g x (J x) (v x)) • K x := by
    module
  have hzero :
      (φ x • g.leviCivitaConnection K x (J x) - φ x • g.leviCivitaConnection J x (K x) -
        φ x • mlieBracket I J K x) +
      ((φ x * (g x (g.leviCivitaConnection K x (J x)) (v x) -
        g x (g.leviCivitaConnection J x (K x)) (v x))) • v x -
        (φ x * g x (mlieBracket I J K x) (v x)) • v x) +
      ((φ x * g x (K x) (v x)) • (φ x • (J x + g x (J x) (v x) • v x)) -
        (φ x * g x (J x) (v x)) • (φ x • (K x + g x (K x) (v x) • v x)) -
        ((φ x ^ 2 * g x (K x) (v x)) • J x - (φ x ^ 2 * g x (J x) (v x)) • K x)) = 0 := by
    rw [h1_lhs, h2_lhs, h3_lhs, sub_self, zero_add, zero_add]
  rw [← sub_eq_zero, ← hzero]
  module

/-- **Ricci contraction for unit timelike torse-forming vector fields** (`manuscript.tex:217`,
eq. `(7)`): `Ric(v, k) = -((n - 2) w_k - w(v) g(v, k))` where `n = finrank ℝ E` and
`w(u) = dφ(u) - φ^2 g(u, v)` (in `TauCeti`'s Ricci sign convention). -/
theorem ricciTensor_torseForming_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {v : Π x : M, TangentSpace I x} {φ : M → ℝ}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hunit : ∀ x : M, g x (v x) (v x) = -1)
    (htf : ∀ (x : M) (w : TangentSpace I x),
      g.leviCivitaConnection v x w = φ x • (w + g x w (v x) • v x))
    (x : M) (k : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x (v x) k =
      -(((Module.finrank ℝ E : ℝ) - 2) * (mvfderiv I φ x k - φ x ^ 2 * g x k (v x)) -
        (mvfderiv I φ x (v x) - φ x ^ 2 * g x (v x) (v x)) * g x (v x) k) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  rw [hLC.ricciTensor_comm x (v x) k, g.ricciTensor_eq_metricTrace,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      g.leviCivitaConnection.curvatureTensor x (d i) k (v x) =
        (mvfderiv I φ x (d i) - φ x ^ 2 * g x (d i) (v x)) • (k + g x k (v x) • v x) -
          (mvfderiv I φ x k - φ x ^ 2 * g x k (v x)) • (d i + g x (d i) (v x) • v x) :=
    curvature_torseForming_eq hv hφ htf x (d i) k
  have hR (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      g x (g.leviCivitaConnection.curvatureTensor x (d i) k (v x)) (b i) =
        (mvfderiv I φ x (d i) - φ x ^ 2 * g x (d i) (v x)) *
            (g x k (b i) + g x k (v x) * g x (v x) (b i)) -
          (mvfderiv I φ x k - φ x ^ 2 * g x k (v x)) *
            (g x (d i) (b i) + g x (d i) (v x) * g x (v x) (b i)) := by
    rw [hterm i, map_sub, sub_apply, map_smul, map_smul, smul_apply, smul_apply,
      map_add, map_add, map_smul, map_smul, add_apply, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  change ∑ i, g x (g.leviCivitaConnection.curvatureTensor x (d i) k (v x)) (b i) = _
  simp_rw [hR, Finset.sum_sub_distrib]
  have hrepr_k : ∑ i, g x k (b i) • d i = k := sum_apply_basis_smul_dualBasis g x b k
  have hrepr_v : ∑ i, g x (v x) (b i) • d i = v x :=
    sum_apply_basis_smul_dualBasis g x b (v x)
  have hdi_bi : ∑ i, g x (d i) (b i) = (Module.finrank ℝ E : ℝ) := by
    have hsum1 : ∀ i : Fin (Module.finrank ℝ (TangentSpace I x)), g x (d i) (b i) = 1 :=
      fun i ↦ by
        change (g x).toBilinForm (d i) (b i) = 1
        rw [LinearMap.BilinForm.apply_dualBasis_left]
        simp
    simp only [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  let w : TangentSpace I x →L[ℝ] ℝ :=
    mvfderiv I φ x - (φ x ^ 2) • (g x (v x))
  have hw_apply (z : TangentSpace I x) :
      w z = mvfderiv I φ x z - φ x ^ 2 * g x z (v x) := by
    simp only [w, sub_apply, smul_apply, smul_eq_mul, g.apply_comm x (v x) z]
  have hsum1 :
      ∑ i, (mvfderiv I φ x (d i) - φ x ^ 2 * g x (d i) (v x)) * g x k (b i) = w k := by
    simp_rw [← hw_apply, mul_comm (w _), ← smul_eq_mul, ← map_smul, ← map_sum, hrepr_k]
  have hsum2 :
      ∑ i, (mvfderiv I φ x (d i) - φ x ^ 2 * g x (d i) (v x)) * (g x k (v x) * g x (v x) (b i)) =
        g x k (v x) * w (v x) := by
    have hstep :
        (∑ i, (mvfderiv I φ x (d i) - φ x ^ 2 * g x (d i) (v x)) *
          (g x k (v x) * g x (v x) (b i))) =
        g x k (v x) * ∑ i, w (g x (v x) (b i) • d i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hw_apply, map_smul, smul_eq_mul]; ring
    rw [hstep, ← map_sum, hrepr_v]
  have hsum3 :
      ∑ i, (mvfderiv I φ x k - φ x ^ 2 * g x k (v x)) *
          (g x (d i) (b i) + g x (d i) (v x) * g x (v x) (b i)) =
        (mvfderiv I φ x k - φ x ^ 2 * g x k (v x)) * ((Module.finrank ℝ E : ℝ) - 1) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hdi_bi]
    have hsum_vv : ∑ i, g x (d i) (v x) * g x (v x) (b i) = -1 := by
      have hv_eq : ∑ i, g x (v x) (b i) • g x (d i) (v x) = g x (v x) (v x) := by
        have hstep := congrArg (fun z ↦ g x z (v x)) hrepr_v
        simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using hstep
      simp_rw [mul_comm (g x (d _) (v x))]
      rw [← hunit x]
      exact hv_eq
    rw [hsum_vv]
    ring
  have hA :
      ∑ i, (mvfderiv I φ x (d i) - φ x ^ 2 * g x (d i) (v x)) *
          (g x k (b i) + g x k (v x) * g x (v x) (b i)) =
        w k + g x k (v x) * w (v x) := by
    simp_rw [mul_add, Finset.sum_add_distrib, hsum1, hsum2]
  rw [hA, hsum3, hw_apply k, hw_apply (v x), g.apply_comm x (v x) k]
  ring

end TorseFormingIdentities

section LocalIsometryNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [T2Space M] [T2Space N] in
/-- Naturality of the curvature operator under a local isometry of nondegenerate metrics. -/
theorem curvatureOperator_mpullback_of_isLocalIsometry
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {φ : M → N} (hφ : g.IsLocalIsometry g' φ)
    {X Y Z : Π y : N, TangentSpace J y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mfderiv I J φ x (g.leviCivitaConnection.curvatureOperator
        (VectorField.mpullback I J φ X) (VectorField.mpullback I J φ Y)
        (VectorField.mpullback I J φ Z) x) =
      g'.leviCivitaConnection.curvatureOperator X Y Z (φ x) := by
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have hLC' := g'.isLeviCivitaConnection_leviCivitaConnection
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hpull (W : Π y : N, TangentSpace J y) :
      (fun y ↦ g.leviCivitaConnection (VectorField.mpullback I J φ Z) y
          (VectorField.mpullback I J φ W y)) =
        VectorField.mpullback I J φ (fun y ↦ g'.leviCivitaConnection Z y (W y)) :=
    funext fun y ↦ hφ.mpullback_apply_mpullback_of_isLeviCivitaConnection hLC hLC' (hZd (φ y))
  have hsmooth {W : Π y : N, TangentSpace J y} (hW : CMDiff ∞ (T% W)) :
      MDiff (T% (fun y ↦ g'.leviCivitaConnection Z y (W y))) :=
    (g'.leviCivitaConnection.contMDiff_apply hW hZ).mdifferentiable (by simp)
  have hbracket : mlieBracket I (VectorField.mpullback I J φ X)
      (VectorField.mpullback I J φ Y) x =
      VectorField.mpullback I J φ (mlieBracket J X Y) x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold J (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    exact (VectorField.mpullback_mlieBracket
      (hX.mdifferentiable (by simp) (φ x)) (hY.mdifferentiable (by simp) (φ x))
      hφ.contMDiff.contMDiffAt (by simp)).symm
  rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    hpull Y, hpull X, hbracket, map_sub, map_sub,
    hφ.mfderiv_apply_mpullback_of_isLeviCivitaConnection hLC hLC' (hsmooth hY (φ x)),
    hφ.mfderiv_apply_mpullback_of_isLeviCivitaConnection hLC hLC' (hsmooth hX (φ x)),
    hφ.mfderiv_apply_mpullback_of_isLeviCivitaConnection hLC hLC' (hZd (φ x)),
    hφ.mfderiv_apply_mpullback, hφ.mfderiv_apply_mpullback, hφ.mfderiv_apply_mpullback]

/-- Naturality of `curvatureTensor` under a local isometry of nondegenerate metrics. -/
theorem mfderiv_curvatureTensor_of_isLocalIsometry
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {φ : M → N} (hφ : g.IsLocalIsometry g' φ) (x : M) (u v w : TangentSpace I x) :
    mfderiv I J φ x (g.leviCivitaConnection.curvatureTensor x u v w) =
      g'.leviCivitaConnection.curvatureTensor (φ x)
        (mfderiv I J φ x u) (mfderiv I J φ x v) (mfderiv I J φ x w) := by
  obtain ⟨U, hU, hUu⟩ := exists_contMDiff_section_eq J F ∞ (mfderiv I J φ x u)
  obtain ⟨V, hV, hVv⟩ := exists_contMDiff_section_eq J F ∞ (mfderiv I J φ x v)
  obtain ⟨W, hW, hWw⟩ := exists_contMDiff_section_eq J F ∞ (mfderiv I J φ x w)
  have hu_eq : VectorField.mpullback I J φ U x = u := by
    apply (hφ.isInvertible_mfderiv x).injective
    rw [hφ.mfderiv_apply_mpullback, hUu]
  have hv_eq : VectorField.mpullback I J φ V x = v := by
    apply (hφ.isInvertible_mfderiv x).injective
    rw [hφ.mfderiv_apply_mpullback, hVv]
  have hw_eq : VectorField.mpullback I J φ W x = w := by
    apply (hφ.isInvertible_mfderiv x).injective
    rw [hφ.mfderiv_apply_mpullback, hWw]
  have hPU := hU.mpullback_vectorField hφ.contMDiff hφ.isInvertible_mfderiv le_rfl
  have hPV := hV.mpullback_vectorField hφ.contMDiff hφ.isInvertible_mfderiv le_rfl
  have hPW := hW.mpullback_vectorField hφ.contMDiff hφ.isInvertible_mfderiv le_rfl
  rw [← hu_eq, ← hv_eq, ← hw_eq,
    g.leviCivitaConnection.curvatureTensor_apply x hPU hPV hPW,
    curvatureOperator_mpullback_of_isLocalIsometry hφ hU hV hW x]
  simp only [hφ.mfderiv_apply_mpullback,
    g'.leviCivitaConnection.curvatureTensor_apply (φ x) hU hV hW]

/-- Preservation of `riemannTensor` under a local isometry of nondegenerate metrics. -/
theorem riemannTensor_mfderiv_of_isLocalIsometry
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {φ : M → N} (hφ : g.IsLocalIsometry g' φ) (x : M) (u v w z : TangentSpace I x) :
    g'.riemannTensor g'.leviCivitaConnection (φ x)
        (mfderiv I J φ x u) (mfderiv I J φ x v) (mfderiv I J φ x w) (mfderiv I J φ x z) =
      g.riemannTensor g.leviCivitaConnection x u v w z := by
  rw [ContMDiffNondegenerateMetric.riemannTensor_apply,
    ContMDiffNondegenerateMetric.riemannTensor_apply,
    ← mfderiv_curvatureTensor_of_isLocalIsometry hφ x u v w, hφ.apply_mfderiv]

/-- Preservation of `ricciTensor` under a local isometry of nondegenerate metrics. -/
theorem ricciTensor_mfderiv_of_isLocalIsometry
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {φ : M → N} (hφ : g.IsLocalIsometry g' φ) (x : M) (u v : TangentSpace I x) :
    g'.leviCivitaConnection.ricciTensor (φ x) (mfderiv I J φ x u) (mfderiv I J φ x v) =
      g.leviCivitaConnection.ricciTensor x u v := by
  obtain ⟨e, he⟩ := hφ.isInvertible_mfderiv x
  let dφ : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (φ x) := e.toLinearEquiv
  have hdφ (w : TangentSpace I x) : dφ w = mfderiv I J φ x w := by
    rw [← he]; rfl
  rw [CovariantDerivative.ricciTensor_apply, CovariantDerivative.ricciTensor_apply]
  have hconj :
      ((g'.leviCivitaConnection.curvatureTensor (φ x)).flip (mfderiv I J φ x u)).flip
          (mfderiv I J φ x v) =
        dφ.conj (((g.leviCivitaConnection.curvatureTensor x).flip u).flip v) := by
    ext w'
    obtain ⟨w, rfl⟩ : ∃ w : TangentSpace I x, dφ w = w' := ⟨dφ.symm w', dφ.apply_symm_apply w'⟩
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.flip_apply]
    rw [LinearEquiv.symm_apply_apply, hdφ, hdφ]
    exact (mfderiv_curvatureTensor_of_isLocalIsometry hφ x w u v).symm
  rw [hconj, LinearMap.trace_conj']

/-- Naturality of `derivCurvatureTensor` under a local isometry of nondegenerate metrics. -/
theorem mfderiv_derivCurvatureTensor_of_isLocalIsometry
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {φ : M → N} (hφ : g.IsLocalIsometry g' φ) (x : M) (l u v w : TangentSpace I x) :
    mfderiv I J φ x
        (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x l u v w) =
      g'.leviCivitaConnection.derivCurvatureTensor g'.leviCivitaConnection (φ x)
        (mfderiv I J φ x l) (mfderiv I J φ x u) (mfderiv I J φ x v) (mfderiv I J φ x w) := by
  obtain ⟨U, hU, hUu⟩ := exists_contMDiff_section_eq J F ∞ (mfderiv I J φ x u)
  obtain ⟨V, hV, hVv⟩ := exists_contMDiff_section_eq J F ∞ (mfderiv I J φ x v)
  obtain ⟨W, hW, hWw⟩ := exists_contMDiff_section_eq J F ∞ (mfderiv I J φ x w)
  have hu : VectorField.mpullback I J φ U x = u := by
    apply (hφ.isInvertible_mfderiv x).injective
    rw [hφ.mfderiv_apply_mpullback, hUu]
  have hv : VectorField.mpullback I J φ V x = v := by
    apply (hφ.isInvertible_mfderiv x).injective
    rw [hφ.mfderiv_apply_mpullback, hVv]
  have hw : VectorField.mpullback I J φ W x = w := by
    apply (hφ.isInvertible_mfderiv x).injective
    rw [hφ.mfderiv_apply_mpullback, hWw]
  have hPU := hU.mpullback_vectorField hφ.contMDiff hφ.isInvertible_mfderiv le_rfl
  have hPV := hV.mpullback_vectorField hφ.contMDiff hφ.isInvertible_mfderiv le_rfl
  have hPW := hW.mpullback_vectorField hφ.contMDiff hφ.isInvertible_mfderiv le_rfl
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have hLC' := g'.isLeviCivitaConnection_leviCivitaConnection
  have hR' := g'.leviCivitaConnection.contMDiff_curvatureOperator hU hV hW
  have hop_eq :
      g.leviCivitaConnection.curvatureOperator
          (VectorField.mpullback I J φ U) (VectorField.mpullback I J φ V)
          (VectorField.mpullback I J φ W) =
        VectorField.mpullback I J φ (g'.leviCivitaConnection.curvatureOperator U V W) := by
    funext y
    apply (hφ.isInvertible_mfderiv y).injective
    rw [curvatureOperator_mpullback_of_isLocalIsometry hφ hU hV hW y, hφ.mfderiv_apply_mpullback]
  rw [← hu, ← hv, ← hw,
    g.leviCivitaConnection.derivCurvatureTensor_apply g.leviCivitaConnection x l hPU hPV hPW,
    hop_eq]
  simp only [map_sub, hφ.mfderiv_apply_mpullback,
    hφ.mfderiv_apply_mpullback_of_isLeviCivitaConnection hLC hLC'
      ((hR' (φ x)).mdifferentiableAt (by simp)),
    hφ.mfderiv_apply_mpullback_of_isLeviCivitaConnection hLC hLC'
      ((hU (φ x)).mdifferentiableAt (by simp)),
    hφ.mfderiv_apply_mpullback_of_isLeviCivitaConnection hLC hLC'
      ((hV (φ x)).mdifferentiableAt (by simp)),
    hφ.mfderiv_apply_mpullback_of_isLeviCivitaConnection hLC hLC'
      ((hW (φ x)).mdifferentiableAt (by simp)),
    mfderiv_curvatureTensor_of_isLocalIsometry hφ x]
  simp only [g'.leviCivitaConnection.derivCurvatureTensor_apply g'.leviCivitaConnection (φ x)
      (mfderiv I J φ x l) hU hV hW]

/-- Pullback of a smooth `1`-form along a smooth map `φ : M → N`. -/
def pullbackOneForm (φ : M → N) (η : (y : N) → TangentSpace J y →L[ℝ] ℝ)
    (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (η (φ x)).comp (mfderiv I J φ x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N] in
theorem pullbackOneForm_def (φ : M → N) (η : (y : N) → TangentSpace J y →L[ℝ] ℝ)
    (x : M) : pullbackOneForm φ η x = (η (φ x)).comp (mfderiv I J φ x) := by rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N] in
@[simp, grind =]
theorem pullbackOneForm_apply (φ : M → N) (η : (y : N) → TangentSpace J y →L[ℝ] ℝ)
    (x : M) (v : TangentSpace I x) :
    pullbackOneForm φ η x v = η (φ x) (mfderiv I J φ x v) := by
  rw [pullbackOneForm_def]; rfl

omit [FiniteDimensional ℝ F] [T2Space N] in
/-- Smoothness of `pullbackOneForm`. -/
theorem contMDiff_pullbackOneForm
    {φ : M → N} (hφ : ContMDiff I J ∞ φ)
    {η : (y : N) → TangentSpace J y →L[ℝ] ℝ}
    (hη : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun z : N ↦ TangentSpace J z →L[ℝ] ℝ) y (η y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x
        (pullbackOneForm φ η x)) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace I) (W := Bundle.Trivial M ℝ) (pullbackOneForm φ η)).2 fun X hX x ↦ ?_
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hY : ContMDiffAt I J.tangent ∞ (fun y ↦ (⟨φ y, mfderiv I J φ y (X y)⟩ : TangentBundle J N))
      x := by
    have hcomp := (hφ.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
    exact (hcomp x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)
  have hηφ : ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun z : N ↦ TangentSpace J z →L[ℝ] Bundle.Trivial N ℝ z) (φ y) (η (φ y))) x :=
    (hη (φ x)).comp x hφ.contMDiffAt
  have hclm := ContMDiffAt.clm_bundle_apply (F₂ := ℝ) (E₂ := fun _ : N ↦ ℝ) hηφ hY
  exact ((contMDiffAt_totalSpace_iff.mp hclm).2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ rfl)

/-- A diffeomorphism that is a local isometry pulls `IsChakiPseudosymmetric` back from target to
source. -/
theorem isChakiPseudosymmetric_of_isLocalIsometry_diffeomorph
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    (φ : M ≃ₘ^∞⟮I, J⟯ N) (hφ : g.IsLocalIsometry g' φ)
    (hps : IsChakiPseudosymmetric g') :
    IsChakiPseudosymmetric g := by
  obtain ⟨η, hηs, ⟨y₀, hy₀⟩, hηeq⟩ := hps
  obtain ⟨x₀, rfl⟩ : ∃ x₀ : M, φ x₀ = y₀ := ⟨φ.symm y₀, φ.apply_symm_apply y₀⟩
  refine ⟨pullbackOneForm φ η, contMDiff_pullbackOneForm φ.contMDiff hηs, ?_, ?_⟩
  · refine ⟨x₀, fun hzero ↦ hy₀ ?_⟩
    ext v
    obtain ⟨e, he⟩ := hφ.isInvertible_mfderiv x₀
    have hsurj : Function.Surjective (mfderiv I J φ x₀) := by
      rw [← he]; exact e.surjective
    obtain ⟨u, hu⟩ := hsurj v
    have hz := congrArg (fun L : TangentSpace I x₀ →L[ℝ] ℝ ↦ L u) hzero
    simpa only [pullbackOneForm_apply, hu, zero_apply] using hz
  · intro x l h i j k
    have hx := (isChakiPseudosymmetricFor_iff g' η).mp hηeq (φ x)
      (mfderiv I J φ x l) (mfderiv I J φ x h) (mfderiv I J φ x i)
      (mfderiv I J φ x j) (mfderiv I J φ x k)
    rw [← mfderiv_derivCurvatureTensor_of_isLocalIsometry hφ x l h i j, hφ.apply_mfderiv] at hx
    simp only [riemannTensor_mfderiv_of_isLocalIsometry hφ] at hx
    simpa only [pullbackOneForm_apply] using hx

/-- A surjective local isometry transfers `¬ IsPerfectFluidSpacetime g` from source to target. -/
theorem not_isPerfectFluidSpacetime_of_isLocalIsometry_diffeomorph
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    (φ : M ≃ₘ^∞⟮I, J⟯ N) (hφ : g.IsLocalIsometry g' φ)
    (hnpf : ¬ IsPerfectFluidSpacetime g) :
    ¬ IsPerfectFluidSpacetime g' := by
  intro ⟨⟨y₀, hy₀⟩, α, β, A, hα, hβ, hA, hAunit, hRic⟩
  obtain ⟨x₀, rfl⟩ : ∃ x₀ : M, φ x₀ = y₀ := ⟨φ.symm y₀, φ.apply_symm_apply y₀⟩
  apply hnpf
  refine ⟨⟨x₀, fun h0 ↦ hy₀ ?_⟩, α ∘ φ, β ∘ φ, VectorField.mpullback I J φ A,
    hα.comp φ.contMDiff, hβ.comp φ.contMDiff,
    hA.mpullback_vectorField φ.contMDiff hφ.isInvertible_mfderiv le_rfl, ?_, ?_⟩
  · ext u' v'
    obtain ⟨e, he⟩ := hφ.isInvertible_mfderiv x₀
    have hsurj : Function.Surjective (mfderiv I J φ x₀) := by
      rw [← he]; exact e.surjective
    obtain ⟨u, rfl⟩ := hsurj u'
    obtain ⟨v, rfl⟩ := hsurj v'
    have hz := congrArg (fun B : TangentSpace I x₀ →ₗ[ℝ] TangentSpace I x₀ →ₗ[ℝ] ℝ ↦ B u v) h0
    rw [← ricciTensor_mfderiv_of_isLocalIsometry hφ] at hz
    exact hz
  · intro x
    rw [hφ.apply_mpullback]
    exact hAunit (φ x)
  · intro x u v
    rw [← ricciTensor_mfderiv_of_isLocalIsometry hφ, hRic (φ x), hφ.apply_mfderiv,
      ← hφ.mfderiv_apply_mpullback A x, hφ.apply_mfderiv, hφ.apply_mfderiv]
    rfl

end LocalIsometryNaturality

end Papers.arxiv_2105_03597
