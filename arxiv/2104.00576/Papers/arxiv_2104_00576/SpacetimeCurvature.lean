module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Nirabhra Basu, Arindam
   Bhattacharyya, "Characteristics of conformal Ricci soliton on warped product spaces",
   arXiv:2104.00576, https://arxiv.org/abs/2104.00576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.WickMetric
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.RobertsonWalker.Concircular
public import Papers.arxiv_2104_00576.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Pseudo-Riemannian Soliton Foundations and GRW Spacetime Curvature

This module provides the pseudo-Riemannian soliton definitions and the generalized
Robertson–Walker (GRW) connection and Ricci curvature decomposition supporting Section 5 of Dipen
Ganguly, Nirabhra Basu, and Arindam Bhattacharyya, *Characteristics of conformal Ricci soliton on
warped product spaces* (`arXiv:2104.00576v1`):

1. Pseudo-Riemannian Ricci tensor `nondegenerateRicci`, Ricci-flat and Einstein predicates
   (`IsPseudoRicciFlat`, `IsPseudoEinsteinWith`, `IsPseudoEinstein`), the pseudo-Riemannian
   Hessian `lorentzHessian`, its symmetry `lorentzHessian_symm`, the gradient Lie-derivative
   bridge `lieDerivMetric_lorentzGrad_eq_two_mul_lorentzHessian`, and conformal (gradient) Ricci
   soliton structures for smooth nondegenerate metrics.
2. Complete Levi-Civita connection, curvature tensor, and Ricci tensor block decomposition of a
   generalized Robertson–Walker spacetime `(U ×_f F, -dt² ⊕ f² g_F)` (`grwWarpedMetric`).

## Main declarations

- `Papers.arxiv_2104_00576.nondegenerateRicci`,
  `Papers.arxiv_2104_00576.IsPseudoRicciFlat`,
  `Papers.arxiv_2104_00576.IsPseudoEinsteinWith`,
  `Papers.arxiv_2104_00576.IsPseudoEinstein`,
  `Papers.arxiv_2104_00576.lorentzHessian`,
  `Papers.arxiv_2104_00576.lorentzHessian_symm`,
  `Papers.arxiv_2104_00576.lieDerivMetric_lorentzGrad_eq_two_mul_lorentzHessian`.
- `Papers.arxiv_2104_00576.IsPseudoConformalRicciSolitonWithFactor`,
  `Papers.arxiv_2104_00576.IsPseudoConformalRicciSoliton`,
  `Papers.arxiv_2104_00576.IsPseudoConformalGradientRicciSolitonWithFactor`,
  `Papers.arxiv_2104_00576.IsPseudoConformalGradientRicciSoliton`.
- `Papers.arxiv_2104_00576.ricciTensor_grwWarpedMetric_unitTime`,
  `Papers.arxiv_2104_00576.ricciTensor_grwWarpedMetric_horizontal`,
  `Papers.arxiv_2104_00576.ricciTensor_grwWarpedMetric_horizontal_vertical`,
  `Papers.arxiv_2104_00576.ricciTensor_grwWarpedMetric_vertical_horizontal`,
  `Papers.arxiv_2104_00576.leviCivitaConnection_grwWarpedMetric_vertical`,
  `Papers.arxiv_2104_00576.curvatureTensor_grwWarpedMetric_vertical`,
  `Papers.arxiv_2104_00576.ricciTensor_grwWarpedMetric_vertical`,
  `Papers.arxiv_2104_00576.ricciTensor_grwWarpedMetric_eq`.

## Source correspondence

- Definition 5.1, eq. (5.1): `TauCeti.Manifold.grwWarpedMetric`,
  `TauCeti.Manifold.isLorentzianMetric_grwWarpedMetric`,
  `ricciTensor_grwWarpedMetric_unitTime`, `ricciTensor_grwWarpedMetric_horizontal`,
  `ricciTensor_grwWarpedMetric_horizontal_vertical`,
  `ricciTensor_grwWarpedMetric_vertical`, `ricciTensor_grwWarpedMetric_eq`.
- Eq. (5.2)–(5.3): `lorentzHessian`, `lorentzHessian_symm`,
  `lieDerivMetric_lorentzGrad_eq_two_mul_lorentzHessian`,
  `IsPseudoConformalRicciSolitonWithFactor`, `IsPseudoConformalRicciSoliton`,
  `IsPseudoConformalGradientRicciSolitonWithFactor`,
  `IsPseudoConformalGradientRicciSoliton`.

## Formalization Notes

None in this module; see `Papers.arxiv_2104_00576.Spacetime` and `README.md#formalization-notes`
for Section 5
gradient-sign and dimension notes.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_00576

/-! ### 1. Pseudo-Riemannian Ricci Tensor, Hessian, and Conformal Solitons -/

section PseudoSolitons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **Ricci tensor** of the Levi-Civita connection of a smooth nondegenerate metric `g`. -/
def nondegenerateRicci [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  g.leviCivitaConnection.ricciTensor x

/-- Propositional unfolding of `nondegenerateRicci`. -/
theorem nondegenerateRicci_def [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞] (x : M) (u v : TangentSpace I x) :
    nondegenerateRicci g x u v = g.leviCivitaConnection.ricciTensor x u v := rfl

/-- Symmetry of `nondegenerateRicci` for any smooth nondegenerate metric. -/
theorem nondegenerateRicci_comm [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u v : TangentSpace I x) :
    nondegenerateRicci g x u v = nondegenerateRicci g x v u := by
  let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  exact g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u v

/-- A smooth nondegenerate metric `g` is **Ricci flat** if its Ricci tensor vanishes everywhere. -/
def IsPseudoRicciFlat [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), nondegenerateRicci g x u v = 0

/-- Propositional unfolding of `IsPseudoRicciFlat`. -/
theorem isPseudoRicciFlat_def [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsPseudoRicciFlat g =
      (∀ (x : M) (u v : TangentSpace I x), nondegenerateRicci g x u v = 0) := rfl

/-- Pointwise characterization of `IsPseudoRicciFlat`. -/
@[simp, grind =]
theorem isPseudoRicciFlat_iff [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsPseudoRicciFlat g ↔
      ∀ (x : M) (u v : TangentSpace I x), nondegenerateRicci g x u v = 0 := Iff.rfl

/-- A smooth nondegenerate metric `g` is **Einstein with constant `κ`** if `Ric = κ g`. -/
def IsPseudoEinsteinWith [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), nondegenerateRicci g x u v = κ * g x u v

/-- Propositional unfolding of `IsPseudoEinsteinWith`. -/
theorem isPseudoEinsteinWith_def [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) :
    IsPseudoEinsteinWith g κ =
      (∀ (x : M) (u v : TangentSpace I x), nondegenerateRicci g x u v = κ * g x u v) := rfl

/-- Pointwise characterization of `IsPseudoEinsteinWith`. -/
@[simp, grind =]
theorem isPseudoEinsteinWith_iff [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) :
    IsPseudoEinsteinWith g κ ↔
      ∀ (x : M) (u v : TangentSpace I x), nondegenerateRicci g x u v = κ * g x u v := Iff.rfl

/-- A smooth nondegenerate metric `g` is an **Einstein manifold** if `Ric = κ g` for some constant
`κ : ℝ`. -/
def IsPseudoEinstein [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ κ : ℝ, IsPseudoEinsteinWith g κ

/-- Propositional unfolding of `IsPseudoEinstein`. -/
theorem isPseudoEinstein_def [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsPseudoEinstein g = (∃ κ : ℝ, IsPseudoEinsteinWith g κ) := rfl

/-- Pointwise characterization of `IsPseudoEinstein`. -/
@[simp, grind =]
theorem isPseudoEinstein_iff [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsPseudoEinstein g ↔ ∃ κ : ℝ, ∀ (x : M) (u v : TangentSpace I x),
      nondegenerateRicci g x u v = κ * g x u v := Iff.rfl

/-- Every `IsPseudoEinsteinWith` metric is `IsPseudoEinstein`. -/
theorem IsPseudoEinsteinWith.isPseudoEinstein [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {κ : ℝ}
    (h : IsPseudoEinsteinWith g κ) : IsPseudoEinstein g := ⟨κ, h⟩

/-- Every Ricci-flat nondegenerate metric is Einstein with constant `0`. -/
theorem IsPseudoRicciFlat.isPseudoEinstein [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (h : IsPseudoRicciFlat g) :
    IsPseudoEinstein g := ⟨0, fun x u v ↦ by rw [h x u v, zero_mul]⟩

/-- The **pseudo-Riemannian Hessian** of `φ : M → ℝ` with respect to a smooth nondegenerate
metric `g`: `H^φ(u, v) = g(∇_u (grad_g φ), v)`. -/
def lorentzHessian (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  g x (g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g φ) x u) v

/-- Propositional unfolding of `lorentzHessian`. -/
theorem lorentzHessian_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    lorentzHessian g φ x u v =
      g x (g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g φ) x u) v :=
  rfl

/-- Directional-derivative formula for `lorentzHessian` on a `C²` function `φ` and differentiable
vector field `W`: `H^φ(V, W) = V(W φ) - (∇_V W) φ`. -/
theorem lorentzHessian_apply_eq_mvfderiv_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ} (x : M)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (V W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
    lorentzHessian g φ x (V x) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I φ y (W y)) x (V x) -
        mvfderiv I φ x (g.leviCivitaConnection W x (V x)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hdφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y
        (mvfderiv I φ y)) :=
    (show ContMDiff I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) φ by simpa [one_add_one_eq_two] using hφ)
      |>.contMDiff_totalSpaceMk_mvfderiv
  have hG : ContMDiff I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (lorentzGrad g φ y)) :=
    g.contMDiff_sharp (by simp) hdφ
  have hG' : MDiffAt (T% (lorentzGrad g φ)) x := (hG x).mdifferentiableAt (by simp)
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hG' hW (V x)
  have hpair : (fun y ↦ g y (lorentzGrad g φ y) (W y)) = (fun y ↦ mvfderiv I φ y (W y)) :=
    funext fun y ↦ apply_lorentzGrad_apply g φ y (W y)
  rw [hpair] at hmc
  have hgrad := apply_lorentzGrad_apply g φ x (g.leviCivitaConnection W x (V x))
  rw [lorentzHessian_def]; linarith

/-- Symmetry of `lorentzHessian` for any `C²` scalar function `φ`. -/
theorem lorentzHessian_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (x : M) (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (u v : TangentSpace I x) :
    lorentzHessian g φ x u v = lorentzHessian g φ x v u := by
  let V : Π y : M, TangentSpace I y := extend E u
  let W : Π y : M, TangentSpace I y := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E u
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E v
  have hVW := lorentzHessian_apply_eq_mvfderiv_sub g x hφ V W hW
  have hWV := lorentzHessian_apply_eq_mvfderiv_sub g x hφ W V hV
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hbracket := mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ) (n := (2 : ℕ∞ω))
    (hφ x) (by simp) hV hW
  have htf := (g.leviCivitaConnection.torsion_eq_zero_iff.mp
    g.isLeviCivitaConnection_leviCivitaConnection.torsion) hV hW
  have htw : g.leviCivitaConnection W x (V x) - g.leviCivitaConnection V x (W x) =
      mlieBracket I V W x := by simpa [sub_eq_zero] using htf
  dsimp [V, W] at hVW hWV htw hbracket
  simp only [extend_apply_self] at hVW hWV htw hbracket
  have htw_mv := congrArg (mvfderiv I φ x) htw
  simp only [map_sub] at htw_mv
  rw [hVW, hWV]; linarith [hbracket, htw_mv]

/-- **Gradient Lie derivative equals twice the pseudo-Riemannian Hessian**:
`(𝓛_{grad_g φ} g)_x(u, v) = 2 H^φ_x(u, v)` for any smooth `φ`. -/
theorem lieDerivMetric_lorentzGrad_eq_two_mul_lorentzHessian
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection (lorentzGrad g φ) x u v =
      2 * lorentzHessian g φ x u v := by
  have hφ2 : ContMDiff I 𝓘(ℝ) 2 φ := hφ.of_le (by simp)
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, ← lorentzHessian_def,
    g.apply_comm x u (g.leviCivitaConnection (lorentzGrad g φ) x v),
    ← lorentzHessian_def, lorentzHessian_symm g x hφ2 v u]
  ring

section Solitons

variable [T2Space M]

/-- A **conformal Ricci soliton** with explicit scalar factor `μ : M → ℝ` on a smooth
nondegenerate metric `g`: a smooth vector field `ξ` satisfying `𝓛_ξ g + 2 Ric = μ g`. -/
structure IsPseudoConformalRicciSolitonWithFactor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (μ : M → ℝ) : Prop where
  /-- The potential vector field `ξ` is smooth. -/
  contMDiff : CMDiff ∞ (T% ξ)
  /-- Pointwise conformal Ricci soliton equation `𝓛_ξ g + 2 Ric = μ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric g.leviCivitaConnection ξ x u v + 2 * nondegenerateRicci g x u v = μ x * g x u v

/-- Unpacked characterization of `IsPseudoConformalRicciSolitonWithFactor`. -/
@[simp, grind =]
theorem isPseudoConformalRicciSolitonWithFactor_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {ξ : Π x : M, TangentSpace I x} {μ : M → ℝ} :
    IsPseudoConformalRicciSolitonWithFactor g ξ μ ↔
      CMDiff ∞ (T% ξ) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection ξ x u v +
          2 * nondegenerateRicci g x u v = μ x * g x u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Congruence of `IsPseudoConformalRicciSolitonWithFactor` under pointwise equal factors. -/
theorem IsPseudoConformalRicciSolitonWithFactor.congr
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {ξ : Π x : M, TangentSpace I x} {μ μ' : M → ℝ}
    (h : IsPseudoConformalRicciSolitonWithFactor g ξ μ) (hμ : ∀ x, μ x = μ' x) :
    IsPseudoConformalRicciSolitonWithFactor g ξ μ' where
  contMDiff := h.contMDiff
  soliton_eq x u v := by rw [← hμ x]; exact h.soliton_eq x u v

/-- A **conformal Ricci soliton** with soliton constant `λ : ℝ`, conformal pressure `p : M → ℝ`,
and manifold dimension `dim M`: `𝓛_ξ g + 2 Ric = [2 λ - (p + 2 / dim M)] g`. -/
def IsPseudoConformalRicciSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) : Prop :=
  IsPseudoConformalRicciSolitonWithFactor g ξ (conformalSolitonFactor (Module.finrank ℝ E) lam p)

/-- Propositional unfolding of `IsPseudoConformalRicciSoliton`. -/
theorem isPseudoConformalRicciSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) :
    IsPseudoConformalRicciSoliton g ξ lam p =
      IsPseudoConformalRicciSolitonWithFactor g ξ
        (conformalSolitonFactor (Module.finrank ℝ E) lam p) := rfl

/-- Unpacked characterization of `IsPseudoConformalRicciSoliton`. -/
@[simp, grind =]
theorem isPseudoConformalRicciSoliton_iff {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {ξ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsPseudoConformalRicciSoliton g ξ lam p ↔
      CMDiff ∞ (T% ξ) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection ξ x u v + 2 * nondegenerateRicci g x u v =
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * g x u v :=
  isPseudoConformalRicciSolitonWithFactor_iff

/-- A **conformal gradient Ricci soliton** with explicit scalar factor `μ : M → ℝ` on `(M, g)`:
a smooth potential `φ : M → ℝ` satisfying `2 H^φ + 2 Ric = μ g`. -/
structure IsPseudoConformalGradientRicciSolitonWithFactor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (μ : M → ℝ) : Prop where
  /-- The potential function `φ` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ φ
  /-- Pointwise conformal gradient Ricci soliton equation `2 H^φ + 2 Ric = μ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    2 * lorentzHessian g φ x u v + 2 * nondegenerateRicci g x u v = μ x * g x u v

/-- Unpacked characterization of `IsPseudoConformalGradientRicciSolitonWithFactor`. -/
@[simp, grind =]
theorem isPseudoConformalGradientRicciSolitonWithFactor_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {φ : M → ℝ} {μ : M → ℝ} :
    IsPseudoConformalGradientRicciSolitonWithFactor g φ μ ↔
      ContMDiff I 𝓘(ℝ) ∞ φ ∧ ∀ (x : M) (u v : TangentSpace I x),
        2 * lorentzHessian g φ x u v + 2 * nondegenerateRicci g x u v = μ x * g x u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Congruence of `IsPseudoConformalGradientRicciSolitonWithFactor` under pointwise equal
factors. -/
theorem IsPseudoConformalGradientRicciSolitonWithFactor.congr
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {φ : M → ℝ} {μ μ' : M → ℝ}
    (h : IsPseudoConformalGradientRicciSolitonWithFactor g φ μ) (hμ : ∀ x, μ x = μ' x) :
    IsPseudoConformalGradientRicciSolitonWithFactor g φ μ' where
  contMDiff := h.contMDiff
  soliton_eq x u v := by rw [← hμ x]; exact h.soliton_eq x u v

/-- Bridge between conformal gradient Ricci solitons and conformal Ricci solitons along
`lorentzGrad g φ`. -/
theorem isPseudoConformalGradientRicciSolitonWithFactor_iff_lorentzGrad
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {μ : M → ℝ} :
    IsPseudoConformalGradientRicciSolitonWithFactor g φ μ ↔
      IsPseudoConformalRicciSolitonWithFactor g (lorentzGrad g φ) μ := by
  have hG : CMDiff ∞ (T% (lorentzGrad g φ)) := contMDiff_lorentzGrad g hφ
  rw [isPseudoConformalGradientRicciSolitonWithFactor_iff,
    isPseudoConformalRicciSolitonWithFactor_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hG, fun x u v ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hφ, fun x u v ↦ ?_⟩⟩
  · rw [lieDerivMetric_lorentzGrad_eq_two_mul_lorentzHessian g hφ x u v]; exact h x u v
  · rw [← lieDerivMetric_lorentzGrad_eq_two_mul_lorentzHessian g hφ x u v]; exact h x u v

/-- A **conformal gradient Ricci soliton** with soliton constant `λ : ℝ` and conformal pressure
`p : M → ℝ` with respect to `dim M`: `2 H^φ + 2 Ric = [2 λ - (p + 2 / dim M)] g`. -/
def IsPseudoConformalGradientRicciSoliton
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (lam : ℝ) (p : M → ℝ) :
    Prop :=
  IsPseudoConformalGradientRicciSolitonWithFactor g φ
    (conformalSolitonFactor (Module.finrank ℝ E) lam p)

/-- Propositional unfolding of `IsPseudoConformalGradientRicciSoliton`. -/
theorem isPseudoConformalGradientRicciSoliton_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (lam : ℝ) (p : M → ℝ) :
    IsPseudoConformalGradientRicciSoliton g φ lam p =
      IsPseudoConformalGradientRicciSolitonWithFactor g φ
        (conformalSolitonFactor (Module.finrank ℝ E) lam p) := rfl

/-- Unpacked characterization of `IsPseudoConformalGradientRicciSoliton`. -/
@[simp, grind =]
theorem isPseudoConformalGradientRicciSoliton_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {φ : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsPseudoConformalGradientRicciSoliton g φ lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ φ ∧ ∀ (x : M) (u v : TangentSpace I x),
        2 * lorentzHessian g φ x u v + 2 * nondegenerateRicci g x u v =
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * g x u v :=
  isPseudoConformalGradientRicciSolitonWithFactor_iff

/-- Bridge between `IsPseudoConformalGradientRicciSoliton` and `IsPseudoConformalRicciSoliton`
along `lorentzGrad g φ`. -/
theorem isPseudoConformalGradientRicciSoliton_iff_lorentzGrad
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {lam : ℝ} {p : M → ℝ} :
    IsPseudoConformalGradientRicciSoliton g φ lam p ↔
      IsPseudoConformalRicciSoliton g (lorentzGrad g φ) lam p :=
  isPseudoConformalGradientRicciSolitonWithFactor_iff_lorentzGrad hφ

end Solitons

end PseudoSolitons

/-! ### 2. GRW Ricci Tensor Decomposition -/

section GRWRicci

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]

private def grwPseudoBasis (U : TopologicalSpace.Opens ℝ) (f : U → ℝ) (hf_pos : ∀ t : U, 0 < f t)
    (p : U × F) [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    (c : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace JF p.2))) ℝ
      (TangentSpace JF p.2)) :
    Module.Basis (Unit ⊕ Fin (Module.finrank ℝ (TangentSpace JF p.2))) ℝ
      (TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :=
  let b₁ : Module.Basis Unit ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) :=
    (Module.Basis.singleton Unit ℝ).map
      ((NormedSpace.fromTangentSpace p.1.1).symm.toLinearEquiv.trans
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1).symm.toLinearEquiv)
  let b₂ := c.toBasis.map (LinearEquiv.smulOfNeZero ℝ (TangentSpace JF p.2) (f p.1)⁻¹
    (inv_ne_zero (hf_pos p.1).ne'))
  (b₁.prod b₂).map
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm.toLinearEquiv

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F] [T2Space F] in
private lemma grwPseudoBasis_inl (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf_pos : ∀ t : U, 0 < f t) (p : U × F) [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    (c : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace JF p.2))) ℝ
      (TangentSpace JF p.2)) (u : Unit) :
    grwPseudoBasis U f hf_pos p c (Sum.inl u) = grwUnitTimeField (JF := JF) U F p := by
  cases u
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_grwUnitTimeField]
  simp only [grwPseudoBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply, Module.Basis.prod_apply, Sum.elim_inl,
    Function.comp_apply, LinearMap.inl_apply]
  refine Prod.ext ?_ rfl
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1).injective
  apply (NormedSpace.fromTangentSpace p.1.1).injective
  rw [fromTangentSpace_openRealUnitField]
  simp only [Module.Basis.singleton_apply, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F] [T2Space F] in
private lemma grwPseudoBasis_inr (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf_pos : ∀ t : U, 0 < f t) (p : U × F) [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    (c : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace JF p.2))) ℝ
      (TangentSpace JF p.2)) (i : Fin (Module.finrank ℝ (TangentSpace JF p.2))) :
    grwPseudoBasis U f hf_pos p c (Sum.inr i) =
      (tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • c i) := by
  simp only [grwPseudoBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
    OrthonormalBasis.coe_toBasis, LinearEquiv.smulOfNeZero_apply]

omit [FiniteDimensional ℝ EF] [T2Space F] in
private lemma grwWarpedMetric_grwPseudoBasis (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F)
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    (hgF : ∀ v w : TangentSpace JF p.2, gF.inner p.2 v w = inner ℝ v w)
    (c : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace JF p.2))) ℝ
      (TangentSpace JF p.2)) (k l : Unit ⊕ Fin (Module.finrank ℝ (TangentSpace JF p.2))) :
    grwWarpedMetric U f hf hf_pos gF p
        (grwPseudoBasis U f hf_pos p c k) (grwPseudoBasis U f hf_pos p c l) =
      if k = l then Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) k else 0 := by
  rcases k with u₁ | i <;> rcases l with u₂ | j
  · cases u₁; cases u₂
    rw [grwPseudoBasis_inl, grwWarpedMetric_grwUnitTimeField_self]; simp
  · rw [grwPseudoBasis_inl, grwPseudoBasis_inr, grwWarpedMetric_apply,
      tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply]
    simp only [reduceCtorEq, ↓reduceIte, map_zero, zero_apply,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) p.1.1).map_zero, mul_zero, neg_zero,
      add_zero]
  · rw [grwPseudoBasis_inl, grwPseudoBasis_inr, grwWarpedMetric_apply,
      tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply]
    simp only [reduceCtorEq, ↓reduceIte, map_zero,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) p.1.1).map_zero, zero_mul, mul_zero,
      neg_zero, add_zero]
  · rw [grwPseudoBasis_inr, grwPseudoBasis_inr, grwWarpedMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [Sum.inr.injEq, Sum.elim_inr, map_zero, zero_mul, neg_zero, zero_add, hgF]
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp c.orthonormal i j]
    simp only [starRingEnd_apply, star_trivial]
    have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
    split_ifs <;> field_simp [hf0]

private lemma contMDiff_zeroSection_openReal (U : TopologicalSpace.Opens ℝ) :
    CMDiff ∞ (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) :=
  contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F] [T2Space F] in
private lemma grw_symm_zero_smul {U : TopologicalSpace.Opens ℝ} (p : U × F) (r : ℝ)
    (v : TangentSpace JF p.2) :
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, r • v) =
      r • (tangentSpaceProdEquiv p).symm (0, v) := by
  apply (tangentSpaceProdEquiv p).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    Prod.smul_mk, smul_zero]

private lemma grw_ricci_eq_sum (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F)
    [ContMDiffCovariantDerivative (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection ∞]
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    (hgF : ∀ v w : TangentSpace JF p.2, gF.inner p.2 v w = inner ℝ v w)
    (c : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace JF p.2))) ℝ
      (TangentSpace JF p.2))
    (x y : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    let g := grwWarpedMetric U f hf hf_pos gF
    nondegenerateRicci g p x y =
      -g p (g.leviCivitaConnection.curvatureTensor p
          (grwUnitTimeField (JF := JF) U F p) x y) (grwUnitTimeField (JF := JF) U F p) +
        ∑ i : Fin (Module.finrank ℝ (TangentSpace JF p.2)),
          g p (g.leviCivitaConnection.curvatureTensor p
              ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • c i)) x y)
            ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • c i)) := by
  set g := grwWarpedMetric U f hf hf_pos gF
  let b := grwPseudoBasis U f hf_pos p c
  let ε : Unit ⊕ Fin (Module.finrank ℝ (TangentSpace JF p.2)) → ℝ :=
    Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hε : ∀ k, ε k ^ 2 = 1 := fun k ↦ by rcases k with ⟨⟩ | i <;> norm_num [ε]
  dsimp only
  rw [nondegenerateRicci_def,
    ContMDiffNondegenerateMetric.ricciTensor_eq_sum_pseudoOrthonormal g g.leviCivitaConnection p
      b ε hε (grwWarpedMetric_grwPseudoBasis U f hf hf_pos gF p hgF c),
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  dsimp only [g, b]
  simp only [ε, Sum.elim_inl, Sum.elim_inr, neg_mul, one_mul, grwPseudoBasis_inl,
    grwPseudoBasis_inr]

private lemma curvatureTensor_grw_time_vert (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    [ContMDiffCovariantDerivative (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection ∞]
    (p : U × F) (u : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        (grwUnitTimeField (JF := JF) U F p) ((tangentSpaceProdEquiv p).symm (0, u))
        (grwUnitTimeField (JF := JF) U F p) =
      (timeDeriv U (timeDeriv U f) p.1 / f p.1) • ((tangentSpaceProdEquiv p).symm (0, u)) := by
  set gw := grwWarpedMetric U f hf hf_pos gF
  set E₁ := grwUnitTimeField (JF := JF) U F
  obtain ⟨U_s, hU_s, hUp⟩ := FiberBundle.exists_contMDiff_section_eq JF EF ∞ u
  let YU := prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) U_s
  have hYU_s : CMDiff ∞ (T% YU) :=
    contMDiff_prodVectorField (contMDiff_zeroSection_openReal U) hU_s
  have hE₁_s := contMDiff_grwUnitTimeField (JF := JF) U (F := F)
  have hYUp : YU p = (tangentSpaceProdEquiv p).symm (0, u) := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply, hUp]; rfl
  have hvcan : E₁ p = (f p.1)⁻¹ • grwCanonicalField (JF := JF) U F f p := by
    rw [grwCanonicalField_eq_smul_grwUnitTimeField, smul_smul, inv_mul_cancel₀ (hf_pos p.1).ne',
      one_smul]
  have hcon := (isTimelikeConcircularVectorField_iff _ _ _).mp
    (isTimelikeConcircularVectorField_grwCanonicalField (JF := JF) U f hf hf_pos gF)
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ, ℝ) ∞ (Prod.fst : U × F → U) := contMDiff_fst
  have hμd : MDiffAt (fun q : U × F ↦ timeDeriv U f q.1) p :=
    (((contMDiff_timeDeriv hf).comp hfst) p).mdifferentiableAt (by simp)
  have hcurv_can := curvatureOperator_concircular hcon.2 hμd
    ((hE₁_s p).mdifferentiableAt (by simp)) ((hYU_s p).mdifferentiableAt (by simp))
  have hmv_E₁ : mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ timeDeriv U f q.1) p (E₁ p) =
      timeDeriv U (timeDeriv U f) p.1 := by
    have hE₁p : E₁ p = prodVectorField (openRealUnitField U) 0 p := by
      apply (tangentSpaceProdEquiv p).injective
      rw [tangentSpaceProdEquiv_grwUnitTimeField, tangentSpaceProdEquiv_prodVectorField]; rfl
    rw [hE₁p]
    change mvfderiv (𝓘(ℝ, ℝ).prod JF) (timeDeriv U f ∘ Prod.fst) p _ = _
    rw [TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, timeDeriv_def]
  have hmv_YU : mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ timeDeriv U f q.1) p (YU p) = 0 := by
    change mvfderiv (𝓘(ℝ, ℝ).prod JF) (timeDeriv U f ∘ Prod.fst) p (prodVectorField 0 U_s p) = 0
    rw [TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, Pi.zero_apply, map_zero]
  rw [hmv_E₁, hmv_YU, zero_smul, sub_zero] at hcurv_can
  nth_rw 2 [hvcan]
  rw [map_smul, ← hYUp, gw.leviCivitaConnection.curvatureTensor_apply p hE₁_s hYU_s
      (contMDiff_grwCanonicalField U hf), hcurv_can, smul_smul, div_eq_inv_mul]

/-- **Temporal Ricci curvature of a GRW spacetime**:
`Ric(∂_t, ∂_t) = -n * (f''(t) / f(t))`, where `n = dim F`. -/
theorem ricciTensor_grwWarpedMetric_unitTime (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F) :
    nondegenerateRicci (grwWarpedMetric U f hf hf_pos gF) p
        (grwUnitTimeField (JF := JF) U F p) (grwUnitTimeField (JF := JF) U F p) =
      -(Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) := by
  set g := grwWarpedMetric U f hf hf_pos gF
  set E₁ := grwUnitTimeField (JF := JF) U F
  let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace JF y) := ⟨gF.toRiemannianMetric⟩
  let c := stdOrthonormalBasis ℝ (TangentSpace JF p.2)
  rw [grw_ricci_eq_sum U f hf hf_pos gF p (fun _ _ ↦ rfl) c,
    g.leviCivitaConnection.curvatureTensor_self, LinearMap.zero_apply, map_zero, zero_apply,
    neg_zero, zero_add]
  have hterm : ∀ i : Fin (Module.finrank ℝ (TangentSpace JF p.2)),
      g p (g.leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • c i)) (E₁ p) (E₁ p))
        ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • c i)) =
        -(timeDeriv U (timeDeriv U f) p.1 / f p.1) := fun i ↦ by
    rw [grw_symm_zero_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
    rw [g.leviCivitaConnection.curvatureTensor_antisymm p _ (E₁ p), LinearMap.neg_apply, map_neg,
      neg_apply, curvatureTensor_grw_time_vert]
    dsimp only [g]
    simp only [map_smul, smul_apply, smul_eq_mul, grwWarpedMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_mul, neg_zero, zero_add]
    have hci : gF.inner p.2 (c i) (c i) = 1 := c.inner_eq_one i
    have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
    rw [hci]; field_simp [hf0]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change (Module.finrank ℝ EF : ℝ) * _ = _; ring

/-- **Horizontal Ricci curvature of a GRW spacetime**:
`Ric((u₁, 0), (v₁, 0)) = (n * f''(t) / f(t)) * g((u₁, 0), (v₁, 0))`. -/
theorem ricciTensor_grwWarpedMetric_horizontal (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F)
    (u₁ v₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
    nondegenerateRicci (grwWarpedMetric U f hf hf_pos gF) p
        ((tangentSpaceProdEquiv p).symm (u₁, 0)) ((tangentSpaceProdEquiv p).symm (v₁, 0)) =
      (Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) *
        grwWarpedMetric U f hf hf_pos gF p
          ((tangentSpaceProdEquiv p).symm (u₁, 0)) ((tangentSpaceProdEquiv p).symm (v₁, 0)) := by
  have hmk : ∀ w : TangentSpace 𝓘(ℝ, ℝ) p.1,
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (w, 0) =
        NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 w) •
          grwUnitTimeField (JF := JF) U F p := fun w ↦ by
    apply (tangentSpaceProdEquiv p).injective
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_grwUnitTimeField]
    simp only [Prod.smul_mk, smul_zero]
    exact Prod.ext (eq_smul_openRealUnitField U p.1 w) rfl
  rw [hmk u₁, hmk v₁]
  simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul,
    ricciTensor_grwWarpedMetric_unitTime, grwWarpedMetric_grwUnitTimeField_self]
  ring

/-- **Mixed horizontal-vertical Ricci block vanishes on a GRW spacetime**:
`Ric((u₁, 0), (0, v₂)) = 0`. -/
theorem ricciTensor_grwWarpedMetric_horizontal_vertical (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F)
    (u₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) (v₂ : TangentSpace JF p.2) :
    nondegenerateRicci (grwWarpedMetric U f hf hf_pos gF) p
        ((tangentSpaceProdEquiv p).symm (u₁, 0)) ((tangentSpaceProdEquiv p).symm (0, v₂)) = 0 := by
  set g := grwWarpedMetric U f hf hf_pos gF
  set E₁ := grwUnitTimeField (JF := JF) U F
  have hu : (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (u₁, 0) =
      NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 u₁) • E₁ p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_grwUnitTimeField]
    simp only [Prod.smul_mk, smul_zero]
    exact Prod.ext (eq_smul_openRealUnitField U p.1 u₁) rfl
  rw [hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
  suffices h0 : nondegenerateRicci g p (E₁ p) ((tangentSpaceProdEquiv p).symm (0, v₂)) = 0 by
    rw [h0, mul_zero]
  let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace JF y) := ⟨gF.toRiemannianMetric⟩
  let c := stdOrthonormalBasis ℝ (TangentSpace JF p.2)
  rw [grw_ricci_eq_sum U f hf hf_pos gF p (fun _ _ ↦ rfl) c,
    g.leviCivitaConnection.curvatureTensor_self, LinearMap.zero_apply, map_zero, zero_apply,
    neg_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq JF EF ∞ (c i)
  obtain ⟨V, hV, hVp⟩ := FiberBundle.exists_contMDiff_section_eq JF EF ∞ v₂
  let YW := prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W
  let YV := prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) V
  have hYW_s := contMDiff_prodVectorField (contMDiff_zeroSection_openReal U) hW
  have hYV_s := contMDiff_prodVectorField (contMDiff_zeroSection_openReal U) hV
  have hYWp : YW p = (tangentSpaceProdEquiv p).symm (0, c i) := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply, hWp]; rfl
  have hYVp : YV p = (tangentSpaceProdEquiv p).symm (0, v₂) := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply, hVp]; rfl
  have hvcan : E₁ p = (f p.1)⁻¹ • grwCanonicalField (JF := JF) U F f p := by
    rw [grwCanonicalField_eq_smul_grwUnitTimeField, smul_smul, inv_mul_cancel₀ (hf_pos p.1).ne',
      one_smul]
  have hcon := (isTimelikeConcircularVectorField_iff _ _ _).mp
    (isTimelikeConcircularVectorField_grwCanonicalField (JF := JF) U f hf hf_pos gF)
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ, ℝ) ∞ (Prod.fst : U × F → U) := contMDiff_fst
  have hμd : MDiffAt (fun q : U × F ↦ timeDeriv U f q.1) p :=
    (((contMDiff_timeDeriv hf).comp hfst) p).mdifferentiableAt (by simp)
  have hcurv_can := curvatureOperator_concircular hcon.2 hμd
    ((hYV_s p).mdifferentiableAt (by simp)) ((hYW_s p).mdifferentiableAt (by simp))
  have hmv0 : ∀ X : Π y : F, TangentSpace JF y,
      mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ timeDeriv U f q.1) p
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) X p) = 0 := fun X ↦ by
    change mvfderiv (𝓘(ℝ, ℝ).prod JF) (timeDeriv U f ∘ Prod.fst) p _ = 0
    rw [TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, Pi.zero_apply, map_zero]
  have hcurv0 : g.leviCivitaConnection.curvatureOperator YV YW
      (grwCanonicalField (JF := JF) U F f) p = 0 := by
    rw [hcurv_can, hmv0 V, hmv0 W, zero_smul, zero_smul, sub_self]
  rw [grw_symm_zero_smul, ← hYWp, ← hYVp]
  simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
  rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_swap_pairs, hvcan,
    map_smul, smul_eq_mul,
    g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg,
    g.leviCivitaConnection.curvatureTensor_apply p hYV_s hYW_s (contMDiff_grwCanonicalField U hf),
    hcurv0, map_zero, neg_zero, mul_zero, mul_zero, mul_zero]

/-- **Vertical–horizontal Ricci block vanishes on a GRW spacetime**:
`Ric((0, u₂), (v₁, 0)) = 0`. -/
theorem ricciTensor_grwWarpedMetric_vertical_horizontal (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F)
    (u₂ : TangentSpace JF p.2) (v₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
    nondegenerateRicci (grwWarpedMetric U f hf hf_pos gF) p
        ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (v₁, 0)) = 0 := by
  rw [nondegenerateRicci_comm]
  exact ricciTensor_grwWarpedMetric_horizontal_vertical U f hf hf_pos gF p v₁ u₂

omit [T2Space F] in
/-- **Vertical Levi-Civita connection formula on a GRW spacetime**:
for `V` differentiable at `p.2`,
`∇_{(u₁, u₂)} (0, V) = (f f' g_F(V, u₂) ∂_t, (f'/f) u₁ V + ∇^F_{u₂} V)`. -/
theorem leviCivitaConnection_grwWarpedMetric_vertical (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {V : Π y : F, TangentSpace JF y} {p : U × F} (hV : MDiffAt (T% V) p.2)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
          (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) V) p u) =
      ((f p.1 * timeDeriv U f p.1 * gF.inner p.2 (V p.2) (tangentSpaceProdEquiv p u).2) •
          openRealUnitField U p.1,
        (timeDeriv U f p.1 / f p.1 * NormedSpace.fromTangentSpace p.1.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1)) • V p.2 +
          gF.toNondegenerateMetric.leviCivitaConnection V p.2 (tangentSpaceProdEquiv p u).2) := by
  set gw := grwWarpedMetric U f hf hf_pos gF
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  have h0₁ : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  have hX₁ := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) (e u).1
  have hX₂ := mdifferentiableAt_extend JF EF (V := TangentSpace JF) (e u).2
  have hXp : prodVectorField (extend ℝ (e u).1 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)
      (extend EF (e u).2 : Π y : F, TangentSpace JF y) p = u := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self]
  apply e.symm.injective
  apply gw.injective_apply_mdifferentiableAt_vectorField p
  ext Z hZ
  have hZ₁ := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) (e (Z p)).1
  have hZ₂ := mdifferentiableAt_extend JF EF (V := TangentSpace JF) (e (Z p)).2
  have hZp : prodVectorField (extend ℝ (e (Z p)).1 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)
      (extend EF (e (Z p)).2 : Π y : F, TangentSpace JF y) p = Z p := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self]
  have hkoszul := gw.two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField h0₁ hV)
    (mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  have hkos₁ : (negTimeMetric U).koszul (extend ℝ (e u).1) 0 (extend ℝ (e (Z p)).1) p.1 = 0 := by
    rw [← (negTimeMetric U).two_apply_leviCivitaConnection_eq_koszul hX₁ h0₁ hZ₁,
      (negTimeMetric U).leviCivitaConnection.isCovariantDerivativeOnUniv.zero]; simp
  have hkos_w : gw.koszul (prodVectorField (extend ℝ (e u).1) (extend EF (e u).2))
      (prodVectorField 0 V) (prodVectorField (extend ℝ (e (Z p)).1) (extend EF (e (Z p)).2)) p =
      (negTimeMetric U).koszul (extend ℝ (e u).1) 0 (extend ℝ (e (Z p)).1) p.1 +
        f p.1 ^ 2 * gF.toNondegenerateMetric.koszul (extend EF (e u).2) V
          (extend EF (e (Z p)).2) p.2 +
        2 * f p.1 * (mvfderiv 𝓘(ℝ, ℝ) f p.1 (extend ℝ (e u).1 p.1) *
            gF.toNondegenerateMetric p.2 (V p.2) (extend EF (e (Z p)).2 p.2) +
          mvfderiv 𝓘(ℝ, ℝ) f p.1 ((0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t) p.1) *
            gF.toNondegenerateMetric p.2 (extend EF (e (Z p)).2 p.2) (extend EF (e u).2 p.2) -
          mvfderiv 𝓘(ℝ, ℝ) f p.1 (extend ℝ (e (Z p)).1 p.1) *
            gF.toNondegenerateMetric p.2 (extend EF (e u).2 p.2) (V p.2)) := by
    dsimp only [gw]; rw [grwWarpedMetric_def]
    exact koszul_warpedNondegenerateMetric_prodVectorField (negTimeMetric U) hf
      (fun t ↦ (hf_pos t).ne') gF.toNondegenerateMetric hX₁ h0₁ hZ₁ hX₂ hV hZ₂
  rw [hkos_w, hkos₁, ← gF.toNondegenerateMetric.two_apply_leviCivitaConnection_eq_koszul hX₂ hV hZ₂,
    hXp, hZp, extend_apply_self, extend_apply_self, extend_apply_self, extend_apply_self,
    Pi.zero_apply, map_zero, zero_mul, add_zero, zero_add] at hkoszul
  rw [mvfderiv_openReal_eq_mul_timeDeriv, mvfderiv_openReal_eq_mul_timeDeriv] at hkoszul
  rw [e.symm_apply_apply]
  change gw p (gw.leviCivitaConnection (prodVectorField 0 V) p u) (Z p) = gw p (e.symm _) (Z p)
  simp only [gw, e, grwWarpedMetric_apply, ContinuousLinearEquiv.apply_symm_apply, map_smul,
    map_add, add_apply, smul_apply, smul_eq_mul, fromTangentSpace_openRealUnitField, mul_one,
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at hkoszul ⊢
  have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
  have hcomm1 : gF.inner p.2 (e u).2 (V p.2) = gF.inner p.2 (V p.2) (e u).2 := gF.symm p.2 _ _
  have hcomm2 : gF.inner p.2 (V p.2) (e (Z p)).2 = gF.inner p.2 (e (Z p)).2 (V p.2) :=
    gF.symm p.2 _ _
  have hmul : f p.1 ^ 2 * (timeDeriv U f p.1 / f p.1 * NormedSpace.fromTangentSpace p.1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (e u).1) * gF.inner p.2 (e (Z p)).2 (V p.2)) =
      f p.1 * (NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (e u).1) * timeDeriv U f p.1 *
        gF.inner p.2 (e (Z p)).2 (V p.2)) := by
    field_simp [hf0]
  dsimp only [e] at hcomm1 hcomm2 hkoszul hmul ⊢
  rw [← hcomm2] at hmul; rw [hcomm1] at hkoszul; linarith [hkoszul, hmul]

omit [T2Space F] in
private lemma grw_leviCivitaConnection_vertical_eq (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {V W : Π y : F, TangentSpace JF y} (hW : CMDiff ∞ (T% W)) :
    (fun p : U × F ↦ (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (prodVectorField 0 W) p (prodVectorField 0 V p)) =
      prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
          (fun y ↦ gF.toNondegenerateMetric.leviCivitaConnection W y (V y)) +
        (fun p : U × F ↦ f p.1 * timeDeriv U f p.1 * gF.inner p.2 (W p.2) (V p.2)) •
          grwUnitTimeField (JF := JF) U F := by
  funext p
  apply (tangentSpaceProdEquiv p).injective
  rw [leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF
      ((hW p.2).mdifferentiableAt (by simp))]
  dsimp only [Pi.add_apply, Pi.smul_apply']
  rw [map_add, map_smul, tangentSpaceProdEquiv_prodVectorField,
    tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_grwUnitTimeField]
  dsimp only [Pi.zero_apply]
  rw [ContinuousLinearEquiv.map_zero, ContinuousLinearEquiv.map_zero]; simp

omit [T2Space F] in
private lemma grw_leviCivitaConnection_vertical_add (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F)
    {U_s Z_s : Π y : F, TangentSpace JF y} {b : F → ℝ} (hZ : CMDiff ∞ (T% Z_s))
    (hb : ContMDiff JF 𝓘(ℝ) ∞ b) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
          (prodVectorField 0 Z_s +
            (fun q : U × F ↦ f q.1 * timeDeriv U f q.1 * b q.2) • grwUnitTimeField (JF := JF) U F)
          p (prodVectorField 0 U_s p)) =
      ((f p.1 * timeDeriv U f p.1 *
          (gF.inner p.2 (Z_s p.2) (U_s p.2) + mvfderiv JF b p.2 (U_s p.2))) •
          openRealUnitField U p.1,
        gF.toNondegenerateMetric.leviCivitaConnection Z_s p.2 (U_s p.2) +
          (timeDeriv U f p.1 ^ 2 * b p.2) • U_s p.2) := by
  set gw := grwWarpedMetric U f hf hf_pos gF
  have hz : MDiffAt (T% (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) Z_s)) p :=
    (contMDiff_prodVectorField (contMDiff_zeroSection_openReal U) hZ p).mdifferentiableAt (by simp)
  have hE₁ := ((contMDiff_grwUnitTimeField (JF := JF) U (F := F)) p).mdifferentiableAt (by simp)
  let c_fn : U × F → ℝ := fun q ↦ f q.1 * timeDeriv U f q.1 * b q.2
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ, ℝ) ∞ (Prod.fst : U × F → U) := contMDiff_fst
  have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod JF) JF ∞ (Prod.snd : U × F → F) := contMDiff_snd
  have hfst_smooth : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞
      (fun q : U × F ↦ f q.1 * timeDeriv U f q.1) :=
    (hf.comp hfst).mul ((contMDiff_timeDeriv hf).comp hfst)
  have hsnd_smooth : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ (fun q : U × F ↦ b q.2) := hb.comp hsnd
  have hc_d : MDiffAt c_fn p := ((hfst_smooth.mul hsnd_smooth) p).mdifferentiableAt (by simp)
  have hdc : mvfderiv (𝓘(ℝ, ℝ).prod JF) c_fn p (prodVectorField 0 U_s p) =
      f p.1 * timeDeriv U f p.1 * mvfderiv JF b p.2 (U_s p.2) := by
    have hfst_d := (hfst_smooth p).mdifferentiableAt (by simp)
    have hsnd_d := (hsnd_smooth p).mdifferentiableAt (by simp)
    dsimp only [c_fn]
    rw [mvfderiv_fun_mul hfst_d hsnd_d]; simp only [add_apply, smul_apply, smul_eq_mul]
    have hf1 : mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ f q.1 * timeDeriv U f q.1) p
        (prodVectorField 0 U_s p) = 0 := by
      change mvfderiv (𝓘(ℝ, ℝ).prod JF) ((fun t : U ↦ f t * timeDeriv U f t) ∘ Prod.fst) p _ = 0
      rw [TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, Pi.zero_apply, map_zero]
    have hf2 : mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ b q.2) p (prodVectorField 0 U_s p) =
        mvfderiv JF b p.2 (U_s p.2) := by
      change mvfderiv (𝓘(ℝ, ℝ).prod JF) (b ∘ Prod.snd) p _ = _
      rw [TauCeti.mvfderiv_comp_snd_apply, prodVectorField_snd]
    rw [hf1, hf2, mul_zero, add_zero]
  rw [gw.leviCivitaConnection.isCovariantDerivativeOnUniv.add hz (hc_d.smul_section hE₁),
    gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hE₁ hc_d]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, hdc]
  rw [leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF
      ((hZ p.2).mdifferentiableAt (by simp)),
    leviCivitaConnection_grwUnitTimeField, tangentSpaceProdEquiv_grwUnitTimeField,
    tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, map_zero, mul_zero, zero_smul, zero_add, Prod.mk_add_mk, Prod.smul_mk,
    smul_zero, add_zero, smul_smul]
  have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
  ext
  · dsimp only [c_fn]; rw [← add_smul]; congr 1; ring
  · dsimp only [c_fn]; congr 1; congr 1; field_simp [hf0]

/-- **Vertical curvature tensor of a GRW spacetime**:
`R((0, u), (0, v)) (0, w) = (0, R_F(u, v) w + f'(t)² (g_F(v, w) u - g_F(u, w) v))`. -/
theorem curvatureTensor_grwWarpedMetric_vertical (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    [ContMDiffCovariantDerivative (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection ∞]
    [ContMDiffCovariantDerivative gF.toNondegenerateMetric.leviCivitaConnection ∞]
    (p : U × F) (u v w : TangentSpace JF p.2) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, u)) ((tangentSpaceProdEquiv p).symm (0, v))
          ((tangentSpaceProdEquiv p).symm (0, w))) =
      (0, gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 u v w +
        timeDeriv U f p.1 ^ 2 • (gF.inner p.2 v w • u - gF.inner p.2 u w • v)) := by
  set gw := grwWarpedMetric U f hf hf_pos gF
  obtain ⟨U_s, hU_s, rfl⟩ := FiberBundle.exists_contMDiff_section_eq JF EF ∞ u
  obtain ⟨V_s, hV_s, rfl⟩ := FiberBundle.exists_contMDiff_section_eq JF EF ∞ v
  obtain ⟨W_s, hW_s, rfl⟩ := FiberBundle.exists_contMDiff_section_eq JF EF ∞ w
  have hzero := contMDiff_zeroSection_openReal U
  have hp : ∀ (Y : Π y : F, TangentSpace JF y),
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, Y p.2) =
        prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) Y p := fun Y ↦ by
    apply (tangentSpaceProdEquiv p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]; rfl
  rw [hp U_s, hp V_s, hp W_s,
    gw.leviCivitaConnection.curvatureTensor_apply p (contMDiff_prodVectorField hzero hU_s)
      (contMDiff_prodVectorField hzero hV_s) (contMDiff_prodVectorField hzero hW_s),
    gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor_apply p.2 hU_s hV_s hW_s,
    curvatureOperator_apply, grw_leviCivitaConnection_vertical_eq U f hf hf_pos gF hW_s,
    grw_leviCivitaConnection_vertical_eq U f hf hf_pos gF hW_s]
  have hVW := gF.toNondegenerateMetric.leviCivitaConnection.contMDiff_apply hV_s hW_s
  have hUW := gF.toNondegenerateMetric.leviCivitaConnection.contMDiff_apply hU_s hW_s
  have hiVW : ContMDiff JF 𝓘(ℝ) ∞ (fun y ↦ gF.inner y (W_s y) (V_s y)) := by
    simpa [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
      contMDiff_metric_apply gF.toNondegenerateMetric hW_s hV_s
  have hiUW : ContMDiff JF 𝓘(ℝ) ∞ (fun y ↦ gF.inner y (W_s y) (U_s y)) := by
    simpa [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
      contMDiff_metric_apply gF.toNondegenerateMetric hW_s hU_s
  have hdU := (hU_s p.2).mdifferentiableAt (by simp)
  have hdV := (hV_s p.2).mdifferentiableAt (by simp)
  have hdW := (hW_s p.2).mdifferentiableAt (by simp)
  have hm := gF.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have h₁ := hm.mvfderiv_eq hdW hdV (U_s p.2)
  have h₂ := hm.mvfderiv_eq hdW hdU (V_s p.2)
  have ht := (gF.toNondegenerateMetric.leviCivitaConnection.torsion_eq_zero_iff.mp
    gF.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection.torsion) hdU hdV
  have hbr : mlieBracket (𝓘(ℝ, ℝ).prod JF)
      (prodVectorField 0 U_s) (prodVectorField 0 V_s) p =
      prodVectorField 0 (mlieBracket JF U_s V_s) p := by
    have : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) U := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold JF (minSmoothness ℝ 2) F := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    rw [mlieBracket_prodVectorField ((hzero p.1).mdifferentiableAt (by simp))
      ((hzero p.1).mdifferentiableAt (by simp)) hdU hdV, mlieBracket_self]
  rw [hbr]
  simp only [map_sub]
  rw [grw_leviCivitaConnection_vertical_add U f hf hf_pos gF p hVW hiVW,
    grw_leviCivitaConnection_vertical_add U f hf hf_pos gF p hUW hiUW,
    leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF hdW,
    tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, map_zero, mul_zero, zero_smul, zero_add]
  apply Prod.ext
  · simp only [Prod.fst_sub,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, ← ht, map_sub]; module
  · simp only [Prod.snd_sub, curvatureOperator_apply, gF.symm p.2 (W_s p.2)]; module

/-- **Vertical Ricci curvature of a GRW spacetime**:
`Ric((0, u), (0, v)) = Ric_F(u, v) + (f(t) f''(t) + (n - 1) f'(t)²) g_F(u, v)`. -/
theorem ricciTensor_grwWarpedMetric_vertical (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F)
    (u v : TangentSpace JF p.2) :
    nondegenerateRicci (grwWarpedMetric U f hf hf_pos gF) p
        ((tangentSpaceProdEquiv p).symm (0, u)) ((tangentSpaceProdEquiv p).symm (0, v)) =
      nondegenerateRicci gF.toNondegenerateMetric p.2 u v +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((Module.finrank ℝ EF : ℝ) - 1) * timeDeriv U f p.1 ^ 2) * gF.inner p.2 u v := by
  set gw := grwWarpedMetric U f hf hf_pos gF
  let _ : ContMDiffCovariantDerivative gw.leviCivitaConnection ∞ :=
    gw.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hLCF := gF.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
  let _ : ContMDiffCovariantDerivative gF.toNondegenerateMetric.leviCivitaConnection ∞ :=
    hLCF.contMDiffCovariantDerivative le_rfl
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace JF y) := ⟨gF.toRiemannianMetric⟩
  let c := stdOrthonormalBasis ℝ (TangentSpace JF p.2)
  rw [grw_ricci_eq_sum U f hf hf_pos gF p (fun _ _ ↦ rfl) c]
  have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
  have h_time : -gw p (gw.leviCivitaConnection.curvatureTensor p (grwUnitTimeField (JF := JF) U F p)
      ((tangentSpaceProdEquiv p).symm (0, u)) ((tangentSpaceProdEquiv p).symm (0, v)))
      (grwUnitTimeField (JF := JF) U F p) =
      f p.1 * timeDeriv U (timeDeriv U f) p.1 * gF.inner p.2 u v := by
    rw [gw.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg,
      curvatureTensor_grw_time_vert]
    dsimp only [gw]
    simp only [map_smul, smul_eq_mul, grwWarpedMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
      map_zero, zero_mul, neg_zero, zero_add]
    rw [gF.symm p.2 v u]; field_simp [hf0]
  have hcb : ∀ i : Fin (Module.finrank ℝ (TangentSpace JF p.2)),
      gw p (gw.leviCivitaConnection.curvatureTensor p ((tangentSpaceProdEquiv p).symm
          (0, (f p.1)⁻¹ • c i)) ((tangentSpaceProdEquiv p).symm (0, u))
          ((tangentSpaceProdEquiv p).symm (0, v)))
        ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • c i)) =
        inner ℝ (c i)
          (gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 (c i) u v) +
          timeDeriv U f p.1 ^ 2 * (gF.inner p.2 u v * 1 - inner ℝ u (c i) * inner ℝ (c i) v) := by
    intro i
    rw [grw_symm_zero_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
    rw [grwWarpedMetric_apply,
      curvatureTensor_grwWarpedMetric_vertical U f hf hf_pos gF p (c i) u v,
      ContinuousLinearEquiv.apply_symm_apply]
    simp only [map_zero, zero_mul, neg_zero, zero_add, map_add, map_smul, map_sub, add_apply,
      sub_apply, smul_apply, smul_eq_mul]
    have h1 : gF.inner p.2 (c i) (c i) = 1 := c.inner_eq_one i
    have h2 : gF.inner p.2
        (gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 (c i) u v) (c i) =
        inner ℝ (c i)
          (gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 (c i) u v) :=
      gF.symm p.2 _ (c i)
    rw [h2, h1]
    have h3 : gF.inner p.2 u (c i) = inner ℝ u (c i) := rfl
    have h4 : gF.inner p.2 (c i) v = inner ℝ (c i) v := rfl
    rw [h3, h4]; field_simp [hf0]
  have hsum_curv : ∑ i : Fin (Module.finrank ℝ (TangentSpace JF p.2)), inner ℝ (c i)
      (gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 (c i) u v) =
      nondegenerateRicci gF.toNondegenerateMetric p.2 u v :=
    (ricciTensor_eq_sum_inner gF.toNondegenerateMetric.leviCivitaConnection p.2 c u v).symm
  have hsum_proj : ∑ i : Fin (Module.finrank ℝ (TangentSpace JF p.2)),
      inner ℝ u (c i) * inner ℝ (c i) v = gF.inner p.2 u v := c.sum_inner_mul_inner u v
  dsimp only [gw] at h_time hcb
  simp_rw [hcb, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_curv,
    hsum_proj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h_time]
  have hfr : Module.finrank ℝ (TangentSpace JF p.2) = Module.finrank ℝ EF := rfl
  rw [hfr]; ring

/-- **Full Ricci tensor decomposition of a GRW spacetime** `U ×_f F`:
for arbitrary tangent vectors `u = (u₁, u₂)` and `v = (v₁, v₂)` at `p`,
`Ric(u, v) = (n f''/f) g(u₁, v₁) + Ric_F(u₂, v₂) + (f f'' + (n - 1) f'²) g_F(u₂, v₂)`. -/
theorem ricciTensor_grwWarpedMetric_eq (U : TopologicalSpace.Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    nondegenerateRicci (grwWarpedMetric U f hf hf_pos gF) p u v =
      (Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) *
          grwWarpedMetric U f hf hf_pos gF p
            ((tangentSpaceProdEquiv p).symm ((tangentSpaceProdEquiv p u).1, 0))
            ((tangentSpaceProdEquiv p).symm ((tangentSpaceProdEquiv p v).1, 0)) +
        nondegenerateRicci gF.toNondegenerateMetric p.2 (tangentSpaceProdEquiv p u).2
          (tangentSpaceProdEquiv p v).2 +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((Module.finrank ℝ EF : ℝ) - 1) * timeDeriv U f p.1 ^ 2) *
          gF.inner p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  have hsplit : ∀ w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p,
      w = e.symm ((e w).1, 0) + e.symm (0, (e w).2) := fun w ↦ by
    apply e.injective
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (by simp) (by simp)
  conv_lhs => rw [hsplit u, hsplit v]
  simp only [map_add, LinearMap.add_apply]
  rw [ricciTensor_grwWarpedMetric_horizontal, ricciTensor_grwWarpedMetric_horizontal_vertical,
    ricciTensor_grwWarpedMetric_vertical_horizontal, ricciTensor_grwWarpedMetric_vertical]
  ring

end GRWRicci

end Papers.arxiv_2104_00576
