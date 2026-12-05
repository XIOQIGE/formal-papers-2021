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

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.WarpedLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.ModelChart

/-!
# Conformal Ricci Solitons on Riemannian Warped Products (Preliminaries and Base/Fiber Reductions)

This module formalizes Sections 1–2 of Dipen Ganguly, Nirabhra Basu, and Arindam Bhattacharyya,
*Characteristics of conformal Ricci soliton on warped product spaces* (`arXiv:2104.00576v1`):

1. Conformal Ricci soliton equations (`𝓛_X g + 2 Ric = μ g` with
   `μ = 2 λ - (p + 2 / n)`) and conformal gradient Ricci solitons (`2 Hess φ + 2 Ric = μ g`),
   together with equivalences to `TauCeti.Manifold.IsRicciSoliton` and
   `TauCeti.Manifold.IsConformalRicciSoliton`.
2. Basic warped-product connection and Ricci formulas (Bishop–O'Neill) together with the Lie
   derivative splitting `warped_lieDerivMetric_prodVectorField` and the Ricci decomposition
   `warped_ricciTensor_eq_tilde`.
3. Base and fiber conformal (gradient) Ricci soliton reductions, together with sharp repaired
   forms accounting for the logarithmic Hessian remainder `2 n f⁻² df ⊗ df` and explicit
   hyperbolic counterexamples via `TauCeti.Manifold.horosphericalWarpedMetric 2`.

## Main declarations

- `Papers.arxiv_2104_00576.hessian_log`: logarithmic Hessian chain rule.
- `Papers.arxiv_2104_00576.conformalSolitonFactor`,
  `Papers.arxiv_2104_00576.IsConformalRicciSolitonWithFactor`,
  `Papers.arxiv_2104_00576.IsConformalRicciSoliton`,
  `Papers.arxiv_2104_00576.isConformalRicciSoliton_iff_tauCeti`,
  `Papers.arxiv_2104_00576.isConformalRicciSoliton_neg_two_div_finrank_iff_isRicciSoliton`,
  `Papers.arxiv_2104_00576.IsConformalGradientRicciSolitonWithFactor`,
  `Papers.arxiv_2104_00576.IsConformalGradientRicciSoliton`.
- `Papers.arxiv_2104_00576.warped_leviCivitaConnection_horizontal_vertical`,
  `Papers.arxiv_2104_00576.warped_leviCivitaConnection_vertical_horizontal`,
  `Papers.arxiv_2104_00576.warped_ricciTensor_horizontal_vertical`,
  `Papers.arxiv_2104_00576.warped_ricciTensor_horizontal`,
  `Papers.arxiv_2104_00576.warped_ricciTensor_vertical`.
- `Papers.arxiv_2104_00576.warped_lieDerivMetric_prodVectorField`,
  `Papers.arxiv_2104_00576.warpedRicciAux`,
  `Papers.arxiv_2104_00576.warped_ricciTensor_eq_tilde`.
- `Papers.arxiv_2104_00576.lieDerivMetric_sub_n_mgradient_log`,
  `Papers.arxiv_2104_00576.theorem_2_1_base_repaired`,
  `Papers.arxiv_2104_00576.theorem_2_1_base_of_const`,
  `Papers.arxiv_2104_00576.theorem_2_1_fiber`,
  `Papers.arxiv_2104_00576.theorem_2_1_counterexample`,
  `Papers.arxiv_2104_00576.theorem_2_2_base_repaired`,
  `Papers.arxiv_2104_00576.theorem_2_2_base_of_const`,
  `Papers.arxiv_2104_00576.theorem_2_2_base_counterexample`,
  `Papers.arxiv_2104_00576.theorem_2_2_fiber`.

## Source correspondence

- Eq. (1.1), eq. (2.1), eq. (2.9): `conformalSolitonFactor`,
  `IsConformalRicciSolitonWithFactor`, `IsConformalRicciSoliton`,
  `IsConformalGradientRicciSolitonWithFactor`, `IsConformalGradientRicciSoliton`.
- Lemma 1.1: `warped_leviCivitaConnection_horizontal_vertical`,
  `warped_leviCivitaConnection_vertical_horizontal`, `warped_ricciTensor_horizontal_vertical`,
  `warped_ricciTensor_horizontal`, `warped_ricciTensor_vertical`.
- Eq. (2.2), eq. (2.3): `warped_lieDerivMetric_prodVectorField`, `warpedRicciAux`,
  `warped_ricciTensor_eq_tilde`.
- Eq. (2.7), Theorem 2.1: `lieDerivMetric_sub_n_mgradient_log`, `theorem_2_1_base_repaired`,
  `theorem_2_1_base_of_const`, `theorem_2_1_fiber`, `theorem_2_1_counterexample`.
- Theorem 2.2: `theorem_2_2_base_repaired`, `theorem_2_2_base_of_const`,
  `theorem_2_2_base_counterexample`, `theorem_2_2_fiber`.

## Formalization Notes

- Theorem 2.1 (base conclusion) and Theorem 2.2(1) omit `-2 n f⁻² df ⊗ df` when substituting
  `-(2 n / f) Hess f` by `-2 n Hess(ln f)`; see `theorem_2_1_counterexample`,
  `theorem_2_2_base_counterexample`, and the repaired statements `theorem_2_1_base_repaired` and
  `theorem_2_2_base_repaired`.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_00576

/-! ### 1. Logarithmic Hessian and Conformal Ricci Soliton Definitions -/

/-- The conformal Ricci soliton factor `μ(x) = 2 λ - (p(x) + 2 / d)` for soliton constant `λ`,
conformal pressure `p`, and dimension parameter `d`. -/
def conformalSolitonFactor {M : Type*} (d : ℕ) (lam : ℝ) (p : M → ℝ) (x : M) : ℝ :=
  2 * lam - (p x + 2 / (d : ℝ))

/-- Propositional unfolding of `conformalSolitonFactor`. -/
theorem conformalSolitonFactor_def {M : Type*} (d : ℕ) (lam : ℝ) (p : M → ℝ) (x : M) :
    conformalSolitonFactor d lam p x = 2 * lam - (p x + 2 / (d : ℝ)) :=
  rfl

section SolitonDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Logarithmic Hessian chain rule**: at a point `x` where `f` is `C²` and positive,
`Hess(ln f)(v, w) = f(x)⁻¹ Hess f(v, w) - f(x)⁻¹ ^ 2 df_x(v) df_x(w)`. -/
theorem hessian_log {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfx : 0 < f x)
    (v w : TangentSpace I x) :
    TauCeti.Manifold.hessian I (fun y ↦ Real.log (f y)) x v w =
      (f x)⁻¹ * TauCeti.Manifold.hessian I f x v w -
        (f x)⁻¹ ^ 2 * mvfderiv I f x v * mvfderiv I f x w := by
  have hcomp := TauCeti.Manifold.hessian_comp (I := I) (h := Real.log) (f := f) (x := x)
    (Real.contDiffAt_log.mpr hfx.ne') hf v w
  have hd2 : deriv (deriv Real.log) (f x) = -((f x)⁻¹ ^ 2) := by
    have hev : deriv Real.log =ᶠ[𝓝 (f x)] fun t : ℝ ↦ t⁻¹ :=
      Filter.Eventually.of_forall Real.deriv_log
    rw [hev.deriv_eq, (hasDerivAt_inv hfx.ne').deriv, inv_pow]
  rw [Real.deriv_log, hd2] at hcomp
  change TauCeti.Manifold.hessian I (Real.log ∘ f) x v w = _
  rw [hcomp]
  ring

variable [T2Space M]

variable (I) in
/-- A **conformal Ricci soliton** with explicit scalar factor `μ : M → ℝ`: a smooth vector field
`ξ` satisfying `𝓛_ξ g + 2 Ric = μ g` everywhere on `M`. -/
structure IsConformalRicciSolitonWithFactor
    (ξ : Π x : M, TangentSpace I x) (μ : M → ℝ) : Prop where
  /-- The potential vector field `ξ` is smooth. -/
  contMDiff : CMDiff ∞ (T% ξ)
  /-- Pointwise conformal Ricci soliton equation `𝓛_ξ g + 2 Ric = μ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    TauCeti.Manifold.lieDerivMetric I ξ x u v +
      2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = μ x * inner ℝ u v

/-- Unpacked characterization of `IsConformalRicciSolitonWithFactor`. -/
@[simp, grind =]
theorem isConformalRicciSolitonWithFactor_iff {ξ : Π x : M, TangentSpace I x} {μ : M → ℝ} :
    IsConformalRicciSolitonWithFactor I ξ μ ↔
      CMDiff ∞ (T% ξ) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I ξ x u v +
          2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          μ x * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Congruence of `IsConformalRicciSolitonWithFactor` under pointwise equal factors. -/
theorem IsConformalRicciSolitonWithFactor.congr {ξ : Π x : M, TangentSpace I x} {μ μ' : M → ℝ}
    (h : IsConformalRicciSolitonWithFactor I ξ μ) (hμ : ∀ x, μ x = μ' x) :
    IsConformalRicciSolitonWithFactor I ξ μ' where
  contMDiff := h.contMDiff
  soliton_eq x u v := by rw [← hμ x]; exact h.soliton_eq x u v

variable (I) in
/-- A **conformal Ricci soliton** with soliton constant `λ : ℝ` and conformal pressure `p : M → ℝ`
with respect to the manifold dimension `n = dim M`, in the Hamilton–Perelman right-hand-side
sign convention (`λ > 0` shrinking, `λ = 0` steady, `λ < 0` expanding):
`𝓛_ξ g + 2 Ric = [2 λ - (p + 2 / n)] g`. -/
def IsConformalRicciSoliton (ξ : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) : Prop :=
  IsConformalRicciSolitonWithFactor I ξ (conformalSolitonFactor (Module.finrank ℝ E) lam p)

/-- Propositional unfolding of `IsConformalRicciSoliton`. -/
theorem isConformalRicciSoliton_def (ξ : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) :
    IsConformalRicciSoliton I ξ lam p =
      IsConformalRicciSolitonWithFactor I ξ
        (conformalSolitonFactor (Module.finrank ℝ E) lam p) :=
  rfl

/-- Unpacked characterization of `IsConformalRicciSoliton`. -/
@[simp, grind =]
theorem isConformalRicciSoliton_iff {ξ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I ξ lam p ↔
      CMDiff ∞ (T% ξ) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I ξ x u v +
          2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  isConformalRicciSolitonWithFactor_iff

/-- Sign-convention bridge between the right-hand-side equation
`𝓛_ξ g + 2 Ric = [2 λ - (p + 2 / n)] g` (`IsConformalRicciSoliton`) and the plus-convention
equation `𝓛_ξ g + 2 Ric + [2 λ' - (p' + 2 / n)] g = 0` (`TauCeti.Manifold.IsConformalRicciSoliton`).
-/
theorem isConformalRicciSoliton_iff_tauCeti
    {ξ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I ξ lam p ↔
      TauCeti.Manifold.IsConformalRicciSoliton I ξ (-lam)
        (fun x ↦ -p x - 4 / (Module.finrank ℝ E : ℝ)) := by
  rw [isConformalRicciSoliton_iff, TauCeti.Manifold.isConformalRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  have hfac :
      (2 * -lam - (-p x - 4 / (Module.finrank ℝ E : ℝ) + 2 / (Module.finrank ℝ E : ℝ))) *
          inner ℝ u v =
        -((2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v) := by
    ring
  rw [hfac]
  constructor <;> intro h <;> linarith

/-- Specialization of `IsConformalRicciSoliton` at `p = -2 / n` recovers the standard
Hamilton–Perelman Ricci soliton predicate `TauCeti.Manifold.IsRicciSoliton`. -/
theorem isConformalRicciSoliton_neg_two_div_finrank_iff_isRicciSoliton
    {ξ : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsConformalRicciSoliton I ξ lam (fun _ ↦ -(2 / (Module.finrank ℝ E : ℝ))) ↔
      TauCeti.Manifold.IsRicciSoliton I ξ lam := by
  rw [isConformalRicciSoliton_iff, TauCeti.Manifold.isRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  have hfac :
      (2 * lam - (-(2 / (Module.finrank ℝ E : ℝ)) + 2 / (Module.finrank ℝ E : ℝ))) *
          inner ℝ u v =
        2 * (lam * inner ℝ u v) := by
    ring
  rw [hfac]
  constructor <;> intro h <;> linarith

variable (I) in
/-- A **conformal gradient Ricci soliton** with explicit scalar factor `μ : M → ℝ`: a smooth
potential function `φ : M → ℝ` satisfying `2 Hess φ + 2 Ric = μ g` everywhere on `M`. -/
structure IsConformalGradientRicciSolitonWithFactor (φ : M → ℝ) (μ : M → ℝ) : Prop where
  /-- The potential function `φ` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ φ
  /-- Pointwise conformal gradient Ricci soliton equation `2 Hess φ + 2 Ric = μ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    2 * TauCeti.Manifold.hessian I φ x u v +
      2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = μ x * inner ℝ u v

/-- Unpacked characterization of `IsConformalGradientRicciSolitonWithFactor`. -/
@[simp, grind =]
theorem isConformalGradientRicciSolitonWithFactor_iff {φ : M → ℝ} {μ : M → ℝ} :
    IsConformalGradientRicciSolitonWithFactor I φ μ ↔
      ContMDiff I 𝓘(ℝ) ∞ φ ∧ ∀ (x : M) (u v : TangentSpace I x),
        2 * TauCeti.Manifold.hessian I φ x u v +
          2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          μ x * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Bridge between conformal gradient Ricci solitons and conformal Ricci solitons along
`grad φ`. -/
theorem isConformalGradientRicciSolitonWithFactor_iff_mgradient {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {μ : M → ℝ} :
    IsConformalGradientRicciSolitonWithFactor I φ μ ↔
      IsConformalRicciSolitonWithFactor I (TauCeti.Manifold.mgradient I φ) μ := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I φ)) :=
    TauCeti.Manifold.contMDiff_mgradient hφ
  rw [isConformalGradientRicciSolitonWithFactor_iff, isConformalRicciSolitonWithFactor_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hG, fun x u v ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hφ, fun x u v ↦ ?_⟩⟩
  · rw [TauCeti.Manifold.lieDerivMetric_mgradient_eq_two_mul_hessian hφ x u v]
    exact h x u v
  · rw [← TauCeti.Manifold.lieDerivMetric_mgradient_eq_two_mul_hessian hφ x u v]
    exact h x u v

variable (I) in
/-- A **conformal gradient Ricci soliton** with soliton constant `λ : ℝ` and conformal pressure
`p : M → ℝ` with respect to the manifold dimension `n = dim M`:
`2 Hess φ + 2 Ric = [2 λ - (p + 2 / n)] g`. -/
def IsConformalGradientRicciSoliton (φ : M → ℝ) (lam : ℝ) (p : M → ℝ) : Prop :=
  IsConformalGradientRicciSolitonWithFactor I φ (conformalSolitonFactor (Module.finrank ℝ E) lam p)

/-- Propositional unfolding of `IsConformalGradientRicciSoliton`. -/
theorem isConformalGradientRicciSoliton_def (φ : M → ℝ) (lam : ℝ) (p : M → ℝ) :
    IsConformalGradientRicciSoliton I φ lam p =
      IsConformalGradientRicciSolitonWithFactor I φ
        (conformalSolitonFactor (Module.finrank ℝ E) lam p) :=
  rfl

/-- Unpacked characterization of `IsConformalGradientRicciSoliton`. -/
@[simp, grind =]
theorem isConformalGradientRicciSoliton_iff {φ : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I φ lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ φ ∧ ∀ (x : M) (u v : TangentSpace I x),
        2 * TauCeti.Manifold.hessian I φ x u v +
          2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  isConformalGradientRicciSolitonWithFactor_iff

/-- Bridge between `IsConformalGradientRicciSoliton` and `IsConformalRicciSoliton` along
`grad φ`. -/
theorem isConformalGradientRicciSoliton_iff_mgradient {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I φ lam p ↔
      IsConformalRicciSoliton I (TauCeti.Manifold.mgradient I φ) lam p :=
  isConformalGradientRicciSolitonWithFactor_iff_mgradient hφ

end SolitonDefinitions

/-- Auxiliary scalar function `f̃(x) = f(x) Δ_B f(x) + (dim F - 1) ‖∇^B f(x)‖²` appearing in
the vertical block of the warped-product Ricci tensor. -/
def warpedRicciAux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
    [RiemannianBundle (fun x : B ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : B ↦ TangentSpace I x)]
    (f : B → ℝ) (x : B) : ℝ :=
  f x * TauCeti.Manifold.laplaceBeltrami I f x +
    ((Module.finrank ℝ F : ℝ) - 1) * ‖TauCeti.Manifold.mgradient I f x‖ ^ 2

/-- Propositional unfolding of `warpedRicciAux`. -/
theorem warpedRicciAux_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
    [RiemannianBundle (fun x : B ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : B ↦ TangentSpace I x)]
    (f : B → ℝ) (x : B) :
    warpedRicciAux I F f x =
      f x * TauCeti.Manifold.laplaceBeltrami I f x +
        ((Module.finrank ℝ F : ℝ) - 1) * ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 :=
  rfl

/-! ### 2. Warped Product Connection, Lie Derivative, and Ricci Formulas -/

section WarpedCalculus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : B ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  {f : B → ℝ}

/-- **Warped-product connection on mixed horizontal-vertical directions (part 1)**: for a
horizontal vector `u₁` and a differentiable vertical section `ξ_F`,
`D_{(u₁, 0)} (0, ξ_F) = (0, (df(u₁) / f) • ξ_F)`. -/
theorem warped_leviCivitaConnection_horizontal_vertical
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {p : B × N} (hf : MDiffAt f p.1)
    {ξ_F : Π y : N, TangentSpace J y} (hξ_F : MDiffAt (T% ξ_F) p.2) (u₁ : TangentSpace I p.1) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)
          (TauCeti.Manifold.prodVectorField (0 : Π x : B, TangentSpace I x) ξ_F) p
          ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (u₁, 0))) =
      (0, (mvfderiv I f p.1 u₁ / f p.1) • ξ_F p.2) := by
  have h0B : MDiffAt (T% (0 : Π x : B, TangentSpace I x)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero
  rw [h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hf h0B hξ_F]
  simp only [ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply, map_zero,
    inner_zero_left, mul_zero, zero_smul, sub_zero, zero_add]
  ext
  · simp [(CovariantDerivative.leviCivitaConnection I B).isCovariantDerivativeOnUniv.zero trivial]
  · simp

/-- **Warped-product connection on mixed vertical-horizontal directions (part 2)**: for a
differentiable horizontal section `ξ_B` and a vertical vector `u₂`,
`D_{(0, u₂)} (ξ_B, 0) = (0, (df(ξ_B) / f) • u₂)`. -/
theorem warped_leviCivitaConnection_vertical_horizontal
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {p : B × N} (hf : MDiffAt f p.1)
    {ξ_B : Π x : B, TangentSpace I x} (hξ_B : MDiffAt (T% ξ_B) p.1) (u₂ : TangentSpace J p.2) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)
          (TauCeti.Manifold.prodVectorField ξ_B (0 : Π y : N, TangentSpace J y)) p
          ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0, u₂))) =
      (0, (mvfderiv I f p.1 (ξ_B p.1) / f p.1) • u₂) := by
  rw [h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hf hξ_B]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero]

/-- **Vanishing of the mixed horizontal-vertical Ricci block** on a warped product. -/
theorem warped_ricciTensor_horizontal_vertical [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (p : B × N)
    (u : TangentSpace I p.1) (v : TangentSpace J p.2) :
    (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p
        ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (u, 0))
        ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0, v)) = 0 :=
  h.ricciTensor_horizontal_vertical hf p u v

/-- **Horizontal Ricci formula** on a warped product:
`Ric((u, 0), (v, 0)) = Ric_B(u, v) - (dim F / f) Hess_B f(u, v)`. -/
theorem warped_ricciTensor_horizontal [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (p : B × N)
    (u v : TangentSpace I p.1) :
    (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p
        ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (u, 0))
        ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (v, 0)) =
      (CovariantDerivative.leviCivitaConnection I B).ricciTensor p.1 u v -
        (Module.finrank ℝ F : ℝ) / f p.1 * TauCeti.Manifold.hessian I f p.1 u v :=
  h.ricciTensor_horizontal hf p u v

/-- **Vertical Ricci formula** on a warped product, expressed in the warped metric on vertical
vectors:
`Ric((0, u), (0, v)) = Ric_N(u, v) - (Δf / f + (n - 1) ‖∇f‖² / f²) g((0, u), (0, v))`. -/
theorem warped_ricciTensor_vertical [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (p : B × N)
    (u v : TangentSpace J p.2) :
    (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p
        ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, u))
        ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, v)) =
      (CovariantDerivative.leviCivitaConnection J N).ricciTensor p.2 u v -
        (TauCeti.Manifold.laplaceBeltrami I f p.1 / f p.1 +
          ((Module.finrank ℝ F : ℝ) - 1) *
            ‖TauCeti.Manifold.mgradient I f p.1‖ ^ 2 / f p.1 ^ 2) *
          inner ℝ ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, u))
            ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, v)) := by
  rcases eq_or_ne (f p.1) 0 with hf₀ | hf₀
  · obtain rfl := h.eq_zero_of_warping_eq_zero hf₀ u
    simp only [Prod.mk_zero_zero, map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero,
      sub_zero]
  · rw [h.ricciTensor_vertical hf p u v, h.inner_eq, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add]
    have hf2 :
        (TauCeti.Manifold.laplaceBeltrami I f p.1 / f p.1 +
            ((Module.finrank ℝ F : ℝ) - 1) *
              ‖TauCeti.Manifold.mgradient I f p.1‖ ^ 2 / f p.1 ^ 2) *
          (f p.1 ^ 2 * inner ℝ u v) =
        (f p.1 * TauCeti.Manifold.laplaceBeltrami I f p.1 +
          ((Module.finrank ℝ F : ℝ) - 1) *
            ‖TauCeti.Manifold.mgradient I f p.1‖ ^ 2) * inner ℝ u v := by
      field_simp [hf₀]
    rw [hf2]

/-- **Warped-product Lie derivative splitting**: for `ξ = (ξ_B, ξ_F)` differentiable at `p`,
`(𝓛_ξ g)_p(u, v) = (𝓛^B_{ξ_B} g_B)(u₁, v₁) + f(p.1)² (𝓛^F_{ξ_F} g_F)(u₂, v₂)`
`+ 2 f(p.1) df(ξ_B) ⟪u₂, v₂⟫_F`. -/
theorem warped_lieDerivMetric_prodVectorField
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {p : B × N} (hf : MDiffAt f p.1)
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y}
    (hξ_B : MDiffAt (T% ξ_B) p.1) (hξ_F : MDiffAt (T% ξ_F) p.2)
    (u v : TangentSpace (I.prod J) p) :
    TauCeti.Manifold.lieDerivMetric (I.prod J) (TauCeti.Manifold.prodVectorField ξ_B ξ_F) p u v =
      TauCeti.Manifold.lieDerivMetric I ξ_B p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 +
        f p.1 ^ 2 * TauCeti.Manifold.lieDerivMetric J ξ_F p.2
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 +
        2 * f p.1 * mvfderiv I f p.1 (ξ_B p.1) *
          inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 := by
  rw [TauCeti.Manifold.lieDerivMetric_apply, h.inner_eq, h.inner_eq,
    h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hf hξ_B hξ_F u,
    h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hf hξ_B hξ_F v,
    TauCeti.Manifold.lieDerivMetric_apply, TauCeti.Manifold.lieDerivMetric_apply]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient_right,
    RCLike.conj_to_real, mul_add]
  have hdiv (a b : ℝ) : f p.1 ^ 2 * (a / f p.1 * b) = f p.1 * a * b := by
    rcases eq_or_ne (f p.1) 0 with h0 | h0
    · simp [h0]
    · field_simp [h0]
  simp only [hdiv]
  rw [real_inner_comm (ξ_F p.2) (TauCeti.Manifold.tangentSpaceProdEquiv p v).2]
  ring

/-- **Full warped-product Ricci tensor decomposition** using `warpedRicciAux`:
`Ric(u, v) = Ric^B(u₁, v₁) - (n / f) Hess^B f(u₁, v₁) + Ric^F(u₂, v₂) - f̃ ⟪u₂, v₂⟫_F`. -/
theorem warped_ricciTensor_eq_tilde [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (p : B × N)
    (u v : TangentSpace (I.prod J) p) :
    (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p u v =
      (CovariantDerivative.leviCivitaConnection I B).ricciTensor p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 -
        (Module.finrank ℝ F : ℝ) / f p.1 *
          TauCeti.Manifold.hessian I f p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 +
        (CovariantDerivative.leviCivitaConnection J N).ricciTensor p.2
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 -
        warpedRicciAux I F f p.1 *
          inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 :=
  h.ricciTensor_eq hf p u v

end WarpedCalculus

/-! ### 3. Base and Fiber Reductions, Repaired Statements, and Counterexamples -/

section BaseAndFiberReductions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : B ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  {f : B → ℝ}

/-- Helper: smoothness of `-(c • mgradient I (Real.log ∘ f))` on `B`. -/
private theorem contMDiff_sub_const_smul_mgradient_log {ξ_B : Π x : B, TangentSpace I x}
    (hξ_B : CMDiff ∞ (T% ξ_B)) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x : B, 0 < f x)
    (c : ℝ) :
    CMDiff ∞ (T% (fun x : B ↦ ξ_B x - c • TauCeti.Manifold.mgradient I (Real.log ∘ f) x)) := by
  let _ : IsManifold I (∞ + 1) B := by simpa using (inferInstance : IsManifold I ∞ B)
  have hlog : ContMDiff I 𝓘(ℝ) ∞ (Real.log ∘ f) := fun x ↦
    (Real.contDiffAt_log.mpr (hf_pos x).ne').contMDiffAt.comp x (hf x)
  have hgrad : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I (Real.log ∘ f))) :=
    TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hlog)
  exact hξ_B.sub_section (contMDiff_const.smul_section hgrad)

/-- **Exact logarithmic Hessian identity for the base Lie derivative**: for smooth `ξ_B` and
smooth positive `f` on `B`,
`(𝓛^B_{ξ_B - n ∇^B ln f} g_B)(u, v) = (𝓛^B_{ξ_B} g_B)(u, v) - (2 n / f) Hess^B f(u, v)`
`+ (2 n / f²) df(u) df(v)`. -/
theorem lieDerivMetric_sub_n_mgradient_log (n : ℝ) {ξ_B : Π x : B, TangentSpace I x}
    (hξ_B : CMDiff ∞ (T% ξ_B)) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x : B, 0 < f x)
    (x : B) (u v : TangentSpace I x) :
    TauCeti.Manifold.lieDerivMetric I
        (fun y ↦ ξ_B y - n • TauCeti.Manifold.mgradient I (Real.log ∘ f) y) x u v =
      TauCeti.Manifold.lieDerivMetric I ξ_B x u v -
        2 * n / f x * TauCeti.Manifold.hessian I f x u v +
        2 * n / f x ^ 2 * mvfderiv I f x u * mvfderiv I f x v := by
  let _ : IsManifold I (∞ + 1) B := by simpa using (inferInstance : IsManifold I ∞ B)
  have hlog : ContMDiff I 𝓘(ℝ) ∞ (Real.log ∘ f) := fun y ↦
    (Real.contDiffAt_log.mpr (hf_pos y).ne').contMDiffAt.comp y (hf y)
  have hgrad_sm : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I (Real.log ∘ f))) :=
    TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hlog)
  have hG : MDiffAt (T% (TauCeti.Manifold.mgradient I (Real.log ∘ f))) x :=
    (hgrad_sm x).mdifferentiableAt (by simp)
  have hξ_d : MDiffAt (T% ξ_B) x := (hξ_B x).mdifferentiableAt (by simp)
  have hcov := (CovariantDerivative.leviCivitaConnection I B).isCovariantDerivativeOnUniv
  have hsub : CovariantDerivative.leviCivitaConnection I B
      (fun y ↦ ξ_B y - n • TauCeti.Manifold.mgradient I (Real.log ∘ f) y) x =
      CovariantDerivative.leviCivitaConnection I B ξ_B x -
        n • CovariantDerivative.leviCivitaConnection I B
          (TauCeti.Manifold.mgradient I (Real.log ∘ f)) x := by
    have hsm : CovariantDerivative.leviCivitaConnection I B
        (fun y ↦ n • TauCeti.Manifold.mgradient I (Real.log ∘ f) y) x =
        n • CovariantDerivative.leviCivitaConnection I B
          (TauCeti.Manifold.mgradient I (Real.log ∘ f)) x := by
      ext w
      have hl :=
        (CovariantDerivative.leviCivitaConnection I B).covariantDerivative_smul_section_apply
          (f := fun _ : B ↦ n) (σ := TauCeti.Manifold.mgradient I (Real.log ∘ f))
          mdifferentiableAt_const hG w
      change CovariantDerivative.leviCivitaConnection I B
          ((fun _ : B ↦ n) • TauCeti.Manifold.mgradient I (Real.log ∘ f)) x w = _
      rw [hl]
      simp [mvfderiv_const]
    rw [← hsm]
    exact hcov.sub hξ_d ((contMDiff_const.smul_section hgrad_sm x).mdifferentiableAt (by simp))
  rw [TauCeti.Manifold.lieDerivMetric_apply, hsub]
  simp only [sub_apply, smul_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← TauCeti.Manifold.hessian_def,
    real_inner_comm (CovariantDerivative.leviCivitaConnection I B
      (TauCeti.Manifold.mgradient I (Real.log ∘ f)) x v) u,
    ← TauCeti.Manifold.hessian_def,
    TauCeti.Manifold.hessian_symm x ((hlog x).of_le (by simp)) v u,
    TauCeti.Manifold.lieDerivMetric_apply (V := ξ_B)]
  have hhess := hessian_log (I := I) ((hf x).of_le (by simp)) (hf_pos x) u v
  change TauCeti.Manifold.hessian I (fun y ↦ Real.log (f y)) x u v = _ at hhess
  change inner ℝ (CovariantDerivative.leviCivitaConnection I B ξ_B x u) v -
      n * TauCeti.Manifold.hessian I (fun y ↦ Real.log (f y)) x u v +
      (inner ℝ u (CovariantDerivative.leviCivitaConnection I B ξ_B x v) -
        n * TauCeti.Manifold.hessian I (fun y ↦ Real.log (f y)) x u v) = _
  rw [hhess]
  have hfx0 : f x ≠ 0 := (hf_pos x).ne'
  field_simp [hfx0]
  ring

end BaseAndFiberReductions

section ProdComponentHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

private theorem contMDiff_prod_fst_component {ξ_B : Π x : B, TangentSpace I x}
    {ξ_F : Π y : N, TangentSpace J y} (y₀ : N)
    (hp : CMDiff ∞ (T% (TauCeti.Manifold.prodVectorField ξ_B ξ_F))) :
    CMDiff ∞ (T% ξ_B) := by
  have heq : ContMDiff (I.prod J) I.tangent ∞
      (fun q : B × N ↦ (equivTangentBundleProd I B J N ⟨q,
        TauCeti.Manifold.prodVectorField ξ_B ξ_F q⟩).1) :=
    contMDiff_fst.comp (contMDiff_equivTangentBundleProd.comp hp)
  have hcomp : (fun x : B ↦ (⟨x, ξ_B x⟩ : TangentBundle I B)) =
      (fun q : B × N ↦ (equivTangentBundleProd I B J N ⟨q,
        TauCeti.Manifold.prodVectorField ξ_B ξ_F q⟩).1) ∘ (fun x : B ↦ (x, y₀)) := by
    funext x
    exact TotalSpace.ext rfl
      (heq_of_eq (TauCeti.Manifold.prodVectorField_fst ξ_B ξ_F (x, y₀)).symm)
  rw [hcomp]
  exact heq.comp (contMDiff_id.prodMk contMDiff_const)

private theorem contMDiff_prod_snd_component {ξ_B : Π x : B, TangentSpace I x}
    {ξ_F : Π y : N, TangentSpace J y} (x₀ : B)
    (hp : CMDiff ∞ (T% (TauCeti.Manifold.prodVectorField ξ_B ξ_F))) :
    CMDiff ∞ (T% ξ_F) := by
  have heq : ContMDiff (I.prod J) J.tangent ∞
      (fun q : B × N ↦ (equivTangentBundleProd I B J N ⟨q,
        TauCeti.Manifold.prodVectorField ξ_B ξ_F q⟩).2) :=
    contMDiff_snd.comp (contMDiff_equivTangentBundleProd.comp hp)
  have hcomp : (fun y : N ↦ (⟨y, ξ_F y⟩ : TangentBundle J N)) =
      (fun q : B × N ↦ (equivTangentBundleProd I B J N ⟨q,
        TauCeti.Manifold.prodVectorField ξ_B ξ_F q⟩).2) ∘ (fun y : N ↦ (x₀, y)) := by
    funext y
    exact TotalSpace.ext rfl
      (heq_of_eq (TauCeti.Manifold.prodVectorField_snd ξ_B ξ_F (x₀, y)).symm)
  rw [hcomp]
  exact heq.comp (contMDiff_const.prodMk contMDiff_id)

end ProdComponentHelpers

section BaseAndFiberReductions2

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : B ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  {f : B → ℝ}

/-- **Repaired base reduction for conformal Ricci solitons on warped products**: if
`(B ×_f N, g, μ, (ξ_B, ξ_F))` is a conformal Ricci soliton with `f > 0` and `N` nonempty, then at
each fixed fiber point `y₀ : N` the base vector field `ξ_B - (dim F) ∇^B ln f` satisfies the
conformal Ricci soliton equation with the logarithmic remainder `2 (dim F) f⁻² df ⊗ df`:
`(𝓛^B_{ξ_B - n ∇^B ln f} g_B + 2 Ric^B)(u, v) = μ(x, y₀) ⟪u, v⟫ + (2 n / f(x)²) df(u) df(v)`. -/
theorem theorem_2_1_base_repaired [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x : B, 0 < f x) {ξ_B : Π x : B, TangentSpace I x}
    {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (y₀ : N) (x : B) (u v : TangentSpace I x) :
    TauCeti.Manifold.lieDerivMetric I
        (fun z ↦ ξ_B z - (Module.finrank ℝ F : ℝ) •
          TauCeti.Manifold.mgradient I (Real.log ∘ f) z) x u v +
      2 * (CovariantDerivative.leviCivitaConnection I B).ricciTensor x u v =
      μ (x, y₀) * inner ℝ u v +
        2 * (Module.finrank ℝ F : ℝ) / f x ^ 2 * mvfderiv I f x u * mvfderiv I f x v := by
  have hξ_B : CMDiff ∞ (T% ξ_B) := contMDiff_prod_fst_component y₀ hsol.contMDiff
  have hξ_F : MDiffAt (T% ξ_F) y₀ :=
    (contMDiff_prod_snd_component x hsol.contMDiff y₀).mdifferentiableAt (by simp)
  have heq := hsol.soliton_eq (x, y₀)
    ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (u, 0))
    ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (v, 0))
  rw [warped_lieDerivMetric_prodVectorField I h ((hf x).mdifferentiableAt (by simp))
      ((hξ_B x).mdifferentiableAt (by simp)) hξ_F,
    h.inner_eq, warped_ricciTensor_horizontal I h hf (x, y₀) u v] at heq
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero,
    add_zero, map_zero] at heq
  rw [lieDerivMetric_sub_n_mgradient_log (Module.finrank ℝ F : ℝ) hξ_B hf hf_pos x u v]
  have hrew : 2 * (Module.finrank ℝ F : ℝ) / f x * TauCeti.Manifold.hessian I f x u v =
      2 * ((Module.finrank ℝ F : ℝ) / f x * TauCeti.Manifold.hessian I f x u v) := by ring
  rw [hrew]
  linarith

/-- When the warping function `f` is constant, the base manifold `(B, g_B)` genuinely inherits a
conformal Ricci soliton with potential `ξ_B` (equivalently `ξ_B - (dim F) ∇^B ln f`) and factor
`fun x ↦ μ (x, y₀)` at any fixed `y₀ : N`. -/
theorem theorem_2_1_base_of_const [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {c : ℝ} (hc : 0 < c)
    (hf_const : f = fun _ ↦ c) {ξ_B : Π x : B, TangentSpace I x}
    {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (y₀ : N) :
    IsConformalRicciSolitonWithFactor I
      (fun z ↦ ξ_B z - (Module.finrank ℝ F : ℝ) •
        TauCeti.Manifold.mgradient I (Real.log ∘ f) z)
      (fun x ↦ μ (x, y₀)) := by
  have hξ_B : CMDiff ∞ (T% ξ_B) := contMDiff_prod_fst_component y₀ hsol.contMDiff
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hf_const ▸ contMDiff_const
  have hf_pos : ∀ x : B, 0 < f x := fun x ↦ by simp [hf_const, hc]
  refine ⟨contMDiff_sub_const_smul_mgradient_log hξ_B hf hf_pos _, fun x u v ↦ ?_⟩
  have hrep := theorem_2_1_base_repaired I h hf hf_pos hsol y₀ x u v
  have hdf : mvfderiv I f x u = 0 := by
    rw [hf_const, mvfderiv_const, zero_apply]
  rw [hdf, mul_zero, zero_mul, add_zero] at hrep
  exact hrep

/-- **Fiber reduction for conformal Ricci solitons on warped products**: if
`(B ×_f N, g, μ, (ξ_B, ξ_F))` is a conformal Ricci soliton, then at each fixed base point `x₀ : B`
the fiber `(N, g_N)` admits a conformal Ricci soliton with vector field `f(x₀)² • ξ_F` and factor
`fun y ↦ μ(x₀, y) f(x₀)² - 2 f(x₀) df(ξ_B(x₀)) + 2 f̃(x₀)`. -/
theorem theorem_2_1_fiber [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y}
    {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (x₀ : B) :
    IsConformalRicciSolitonWithFactor J (fun y ↦ (f x₀ ^ 2) • ξ_F y)
      (fun y ↦ μ (x₀, y) * f x₀ ^ 2 - 2 * f x₀ * mvfderiv I f x₀ (ξ_B x₀) +
        2 * warpedRicciAux I F f x₀) where
  contMDiff := contMDiff_const.smul_section (contMDiff_prod_snd_component x₀ hsol.contMDiff)
  soliton_eq y u v := by
    have hξ_F : CMDiff ∞ (T% ξ_F) := contMDiff_prod_snd_component x₀ hsol.contMDiff
    have hξ_B_d : MDiffAt (T% ξ_B) x₀ :=
      (contMDiff_prod_fst_component y hsol.contMDiff x₀).mdifferentiableAt (by simp)
    have hsm : CovariantDerivative.leviCivitaConnection J N
        (fun z ↦ (f x₀ ^ 2) • ξ_F z) y =
        (f x₀ ^ 2) • CovariantDerivative.leviCivitaConnection J N ξ_F y := by
      ext w
      have hl :=
        (CovariantDerivative.leviCivitaConnection J N).covariantDerivative_smul_section_apply
          (f := fun _ : N ↦ f x₀ ^ 2) (σ := ξ_F)
          mdifferentiableAt_const ((hξ_F y).mdifferentiableAt (by simp)) w
      change CovariantDerivative.leviCivitaConnection J N
          ((fun _ : N ↦ f x₀ ^ 2) • ξ_F) y w = _
      rw [hl]
      simp [mvfderiv_const]
    have hlie : TauCeti.Manifold.lieDerivMetric J (fun z ↦ (f x₀ ^ 2) • ξ_F z) y u v =
        f x₀ ^ 2 * TauCeti.Manifold.lieDerivMetric J ξ_F y u v := by
      rw [TauCeti.Manifold.lieDerivMetric_apply, hsm]
      simp only [smul_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, TauCeti.Manifold.lieDerivMetric_apply]
      ring
    have heq := hsol.soliton_eq (x₀, y)
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, u))
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, v))
    rw [warped_lieDerivMetric_prodVectorField I h ((hf x₀).mdifferentiableAt (by simp))
        hξ_B_d ((hξ_F y).mdifferentiableAt (by simp)),
      h.inner_eq, warped_ricciTensor_eq_tilde I h hf (x₀, y)] at heq
    have hH0 : TauCeti.Manifold.hessian I f x₀ 0 0 = 0 := by
      simp [TauCeti.Manifold.hessian_def]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero,
      inner_zero_left, zero_add, hH0, mul_zero, sub_zero] at heq
    rw [hlie]
    linarith

/-- **Counterexample to the unguarded base reduction**: on the 3-dimensional hyperbolic warped
product `M = ℝ ×_{exp} ℝ²` (`horosphericalWarpedMetric 2`), `ξ = 0` gives a conformal Ricci
soliton with factor `μ = -4` (e.g. `λ = 0`, `p = 10 / 3`), yet the base vector field
`-2 ∇^ℝ ln(exp t) = -2 ∂_t` is Killing on `(ℝ, dt²)` and `Ric^ℝ = 0`, so
`(ℝ, dt², -4, -2 ∇^ℝ ln(exp t))` is not a conformal Ricci soliton (`0 ≠ -4`). -/
theorem theorem_2_1_counterexample :
    let _ : RiemannianBundle (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      ⟨(TauCeti.Manifold.horosphericalWarpedMetric 2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.Manifold.horosphericalWarpedMetric 2)
    IsConformalRicciSolitonWithFactor
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (TauCeti.Manifold.prodVectorField
          (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t)
          (0 : Π y : EuclideanSpace ℝ (Fin 2),
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
        (fun _ ↦ (-4 : ℝ)) ∧
      IsConformalRicciSoliton
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (TauCeti.Manifold.prodVectorField
          (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t)
          (0 : Π y : EuclideanSpace ℝ (Fin 2),
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
        0 (fun _ ↦ (10 / 3 : ℝ)) ∧
      ¬ IsConformalRicciSolitonWithFactor 𝓘(ℝ, ℝ)
          (fun t : ℝ ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) t) -
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) •
              TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (Real.log ∘ Real.exp) t)
          (fun _ ↦ (-4 : ℝ)) := by
  intro _ _
  have hw : TauCeti.Manifold.IsWarpedProduct 𝓘(ℝ, ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) Real.exp :=
    TauCeti.Manifold.isWarpedProduct_horosphericalWarpedMetric 2
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ Real.exp :=
    (Real.contDiff_exp (n := ∞)).contMDiff
  have hlap_exp : ∀ t : ℝ, TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, ℝ) Real.exp t = Real.exp t := by
    intro t
    rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian (Real.contDiff_exp (n := 2)) t]
    simp [iteratedDeriv_succ, Real.deriv_exp]
  have hhess_exp : ∀ (t : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) t),
      TauCeti.Manifold.hessian 𝓘(ℝ, ℝ) Real.exp t u v = Real.exp t * inner ℝ u v := by
    intro t u v
    rw [TauCeti.Manifold.hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one
      (Module.finrank_self ℝ), hlap_exp]
  have hgrad_exp : ∀ t : ℝ, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) Real.exp t‖ = Real.exp t := by
    intro t
    have hgrad : gradient Real.exp t = Real.exp t := by
      rw [gradient_eq_deriv, Real.deriv_exp]; exact conj_trivial (Real.exp t)
    rw [norm_eq_sqrt_real_inner, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    have hg : NormedSpace.fromTangentSpace t (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) Real.exp t) =
        Real.exp t := by
      change TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) Real.exp t = (Real.exp t : ℝ)
      rw [TauCeti.Manifold.mgradient_eq_gradient, hgrad]
    rw [hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (Real.exp_pos t).le]
  have hric_M : ∀ (p : ℝ × EuclideanSpace ℝ (Fin 2))
      (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p),
      (CovariantDerivative.leviCivitaConnection
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (ℝ × EuclideanSpace ℝ (Fin 2))).ricciTensor p u v = -2 * inner ℝ u v := by
    intro p u v
    rw [hw.ricciTensor_eq hexp p u v, hw.inner_eq]
    have hric_R : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor p.1
        (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 = 0 := by
      rw [CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ p.1
        (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space p.1)]
      simp
    have hric_E : (CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).ricciTensor p.2
        (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 = 0 := by
      rw [CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ p.2
        (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space p.2)]
      simp
    rw [hric_R, hric_E, hhess_exp, hlap_exp, hgrad_exp, finrank_euclideanSpace_fin]
    have he0 : Real.exp p.1 ≠ 0 := Real.exp_ne_zero p.1
    field_simp [he0]
    ring
  have hsol_fact : IsConformalRicciSolitonWithFactor
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (TauCeti.Manifold.prodVectorField
        (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t)
        (0 : Π y : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
      (fun _ ↦ (-4 : ℝ)) := by
    refine ⟨TauCeti.Manifold.contMDiff_prodVectorField
        (contMDiff_zeroSection ℝ _) (contMDiff_zeroSection ℝ _), fun p u v ↦ ?_⟩
    have hprod0 : TauCeti.Manifold.prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t)
        (0 : Π y : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) = 0 := by
      funext q
      exact (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
        (by rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]; simp; rfl)
    rw [hprod0, TauCeti.Manifold.lieDerivMetric_zero, zero_apply, zero_apply, zero_add,
      hric_M p u v]
    ring
  have hsol_std : IsConformalRicciSoliton
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (TauCeti.Manifold.prodVectorField
        (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t)
        (0 : Π y : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
      0 (fun _ ↦ (10 / 3 : ℝ)) := by
    rw [isConformalRicciSoliton_def]
    refine hsol_fact.congr fun q ↦ ?_
    rw [conformalSolitonFactor_def, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
    norm_num
  refine ⟨hsol_fact, hsol_std, fun hbase ↦ ?_⟩
  · have hlog_id : (Real.log ∘ Real.exp : ℝ → ℝ) = id := funext Real.log_exp
    let c_neg2 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun _ ↦ (-2 : ℝ)
    have hconst : ∀ t : ℝ, (0 : TangentSpace 𝓘(ℝ, ℝ) t) -
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) •
          TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (Real.log ∘ Real.exp) t =
        c_neg2 t := by
      intro t
      rw [hlog_id, finrank_euclideanSpace_fin, zero_sub]
      have hgrad_id : TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t =
          (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
        apply ext_inner_right ℝ
        intro w
        rw [TauCeti.Manifold.inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, mfderiv_id,
          ContinuousLinearMap.id_apply, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
        change (NormedSpace.fromTangentSpace t w : ℝ) =
          inner ℝ (1 : ℝ) (NormedSpace.fromTangentSpace t w)
        rw [RCLike.inner_apply, conj_trivial, mul_one]
      rw [hgrad_id]
      change -(2 * (1 : ℝ)) = (-2 : ℝ)
      ring
    let e₁0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    have hlie0 : TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, ℝ)
        (fun t : ℝ ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) t) -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) •
            TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (Real.log ∘ Real.exp) t) (0 : ℝ) e₁0 e₁0 = 0 := by
      have hfun : (fun t : ℝ ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) t) -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) •
            TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (Real.log ∘ Real.exp) t) =
          c_neg2 := funext hconst
      have hc0 : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ c_neg2 (0 : ℝ) = 0 :=
        TauCeti.Manifold.leviCivitaConnection_const_model_space (-2 : ℝ) (0 : ℝ)
      rw [hfun, TauCeti.Manifold.lieDerivMetric_apply, hc0]
      simp
    have hric0 :
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor (0 : ℝ) e₁0 e₁0 = 0 := by
      rw [CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ (0 : ℝ)
        (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space (0 : ℝ))]
      simp
    have heq := hbase.soliton_eq (0 : ℝ) e₁0 e₁0
    rw [hlie0, hric0] at heq
    have hin : inner ℝ e₁0 e₁0 = 1 := by
      rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
      change inner ℝ (1 : ℝ) (1 : ℝ) = 1
      simp
    rw [hin] at heq
    linarith

/-- **Repaired base reduction for conformal gradient Ricci solitons on warped products**: if
`(B ×_f N, g, μ, φ)` is a conformal gradient Ricci soliton with `f > 0`, then at any fixed fiber
point `y₀ : N`, the function `φ(·, y₀) - (dim F) ln f` satisfies the conformal gradient Ricci
soliton equation on `B` with logarithmic remainder `2 (dim F) f⁻² df ⊗ df`:
`2 Hess^B(φ_B - n ln f)(u, v) + 2 Ric^B(u, v) = μ(x, y₀) ⟪u, v⟫ + (2 n / f(x)²) df(u) df(v)`. -/
theorem theorem_2_2_base_repaired [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x : B, 0 < f x) {φ : B × N → ℝ} {μ : B × N → ℝ}
    (hsol : IsConformalGradientRicciSolitonWithFactor (I.prod J) φ μ) (y₀ : N)
    (x : B) (u v : TangentSpace I x) :
    2 * TauCeti.Manifold.hessian I
        (fun z ↦ φ (z, y₀) - (Module.finrank ℝ F : ℝ) * Real.log (f z)) x u v +
      2 * (CovariantDerivative.leviCivitaConnection I B).ricciTensor x u v =
      μ (x, y₀) * inner ℝ u v +
        2 * (Module.finrank ℝ F : ℝ) / f x ^ 2 * mvfderiv I f x u * mvfderiv I f x v := by
  let _ : IsManifold I (∞ + 1) B := by simpa using (inferInstance : IsManifold I ∞ B)
  have hφ_B : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ φ (z, y₀)) :=
    hsol.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hlog : ContMDiff I 𝓘(ℝ) ∞ (Real.log ∘ f) := fun z ↦
    (Real.contDiffAt_log.mpr (hf_pos z).ne').contMDiffAt.comp z (hf z)
  have h_sub :
      TauCeti.Manifold.hessian I
          (fun z ↦ φ (z, y₀) - (Module.finrank ℝ F : ℝ) * Real.log (f z)) x u v =
        TauCeti.Manifold.hessian I (fun z ↦ φ (z, y₀)) x u v -
          (Module.finrank ℝ F : ℝ) *
            TauCeti.Manifold.hessian I (fun z ↦ Real.log (f z)) x u v := by
    have hgrad_sub :
        (fun z ↦ TauCeti.Manifold.mgradient I
          (fun w ↦ φ (w, y₀) - (Module.finrank ℝ F : ℝ) * Real.log (f w)) z) =
        (fun z ↦ TauCeti.Manifold.mgradient I (fun w ↦ φ (w, y₀)) z -
          (Module.finrank ℝ F : ℝ) • TauCeti.Manifold.mgradient I (Real.log ∘ f) z) := by
      funext z
      apply ext_inner_right ℝ
      intro w
      rw [inner_sub_left, real_inner_smul_left, TauCeti.Manifold.inner_mgradient,
        TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
      have h1 : MDiffAt (fun w ↦ φ (w, y₀)) z := (hφ_B z).mdifferentiableAt (by simp)
      have h2 : MDiffAt (fun w ↦ (Module.finrank ℝ F : ℝ) * Real.log (f w)) z :=
        (mdifferentiableAt_const.mul ((hlog z).mdifferentiableAt (by simp)))
      have hm : mvfderiv I (fun w ↦ φ (w, y₀) - (Module.finrank ℝ F : ℝ) * Real.log (f w)) z w =
          mvfderiv I (fun w ↦ φ (w, y₀)) z w -
            mvfderiv I (fun w ↦ (Module.finrank ℝ F : ℝ) * Real.log (f w)) z w :=
        congrArg (fun L : TangentSpace I z →L[ℝ] ℝ ↦ L w) (mvfderiv_sub h1 h2)
      have hms : mvfderiv I (fun w ↦ (Module.finrank ℝ F : ℝ) * Real.log (f w)) z w =
          (Module.finrank ℝ F : ℝ) * mvfderiv I (Real.log ∘ f) z w := by
        rw [show (fun w ↦ (Module.finrank ℝ F : ℝ) * Real.log (f w)) =
              (fun _ : B ↦ (Module.finrank ℝ F : ℝ)) * (Real.log ∘ f) from rfl,
          mvfderiv_mul mdifferentiableAt_const ((hlog z).mdifferentiableAt (by simp))]
        simp [mvfderiv_const]
        rfl
      rw [hm, hms]
    have hgrad1_sm : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I (fun w ↦ φ (w, y₀)))) :=
      TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hφ_B)
    have hgradlog_sm : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I (Real.log ∘ f))) :=
      TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hlog)
    have hG1 : MDiffAt (T% (TauCeti.Manifold.mgradient I (fun w ↦ φ (w, y₀)))) x :=
      (hgrad1_sm x).mdifferentiableAt (by simp)
    have hG2 : MDiffAt (T% (fun z ↦ (Module.finrank ℝ F : ℝ) •
        TauCeti.Manifold.mgradient I (Real.log ∘ f) z)) x :=
      ((contMDiff_const.smul_section hgradlog_sm) x).mdifferentiableAt (by simp)
    have hcov := (CovariantDerivative.leviCivitaConnection I B).isCovariantDerivativeOnUniv
    have hsm : CovariantDerivative.leviCivitaConnection I B
        (fun z ↦ (Module.finrank ℝ F : ℝ) •
          TauCeti.Manifold.mgradient I (Real.log ∘ f) z) x =
        (Module.finrank ℝ F : ℝ) • CovariantDerivative.leviCivitaConnection I B
          (TauCeti.Manifold.mgradient I (Real.log ∘ f)) x := by
      ext w
      have hl :=
        (CovariantDerivative.leviCivitaConnection I B).covariantDerivative_smul_section_apply
          (f := fun _ : B ↦ (Module.finrank ℝ F : ℝ))
          (σ := TauCeti.Manifold.mgradient I (Real.log ∘ f))
          mdifferentiableAt_const ((hgradlog_sm x).mdifferentiableAt (by simp)) w
      change CovariantDerivative.leviCivitaConnection I B
          ((fun _ : B ↦ (Module.finrank ℝ F : ℝ)) •
            TauCeti.Manifold.mgradient I (Real.log ∘ f)) x w = _
      rw [hl]
      simp [mvfderiv_const]
    have hgrad_eta : TauCeti.Manifold.mgradient I
        (fun z ↦ φ (z, y₀) - (Module.finrank ℝ F : ℝ) * Real.log (f z)) =
        (fun z ↦ TauCeti.Manifold.mgradient I
          (fun w ↦ φ (w, y₀) - (Module.finrank ℝ F : ℝ) * Real.log (f w)) z) := rfl
    have hsub_fun :
        (fun z ↦ TauCeti.Manifold.mgradient I (fun w ↦ φ (w, y₀)) z -
          (Module.finrank ℝ F : ℝ) • TauCeti.Manifold.mgradient I (Real.log ∘ f) z) =
        TauCeti.Manifold.mgradient I (fun w ↦ φ (w, y₀)) -
          fun z ↦ (Module.finrank ℝ F : ℝ) • TauCeti.Manifold.mgradient I (Real.log ∘ f) z :=
      rfl
    rw [TauCeti.Manifold.hessian_def, hgrad_eta, hgrad_sub, hsub_fun, hcov.sub hG1 hG2, hsm]
    simp only [sub_apply, smul_apply, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, ← TauCeti.Manifold.hessian_def]
    rfl
  have hhess_M :
      TauCeti.Manifold.hessian (I.prod J) φ (x, y₀)
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (u, 0))
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (v, 0)) =
        TauCeti.Manifold.hessian I (fun z ↦ φ (z, y₀)) x u v := by
    obtain ⟨U_s, hU_s, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨W_s, hW_s, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    let V : Π p : B × N, TangentSpace (I.prod J) p :=
      TauCeti.Manifold.prodVectorField U_s (0 : Π y : N, TangentSpace J y)
    let W : Π p : B × N, TangentSpace (I.prod J) p :=
      TauCeti.Manifold.prodVectorField W_s (0 : Π y : N, TangentSpace J y)
    have hWd : MDiffAt (T% W) (x, y₀) :=
      TauCeti.Manifold.mdifferentiableAt_prodVectorField
        ((hW_s x).mdifferentiableAt (by simp))
        ((contMDiff_zeroSection ℝ (TangentSpace J)).mdifferentiableAt one_ne_zero)
    have hap := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := I.prod J) (x, y₀)
      ((hsol.contMDiff (x, y₀)).of_le (by simp)) V W hWd
    have hapB := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := I) x
      ((hφ_B x).of_le (by simp)) U_s W_s ((hW_s x).mdifferentiableAt (by simp))
    have hVx : V (x, y₀) = (TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (u, 0) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).injective
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
        ContinuousLinearEquiv.apply_symm_apply, hUx, Pi.zero_apply]
    have hWxy : W (x, y₀) = (TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (v, 0) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).injective
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
        ContinuousLinearEquiv.apply_symm_apply, hWx, Pi.zero_apply]
    rw [hVx, hWxy] at hap
    rw [hUx, hWx] at hapB
    rw [hap, hapB]
    have hmvf_prod : ∀ {ψ : B × N → ℝ} {z : B} (hψ : MDiffAt ψ (z, y₀)) (w : TangentSpace I z),
        mvfderiv (I.prod J) ψ (z, y₀)
          ((TauCeti.Manifold.tangentSpaceProdEquiv (z, y₀)).symm (w, 0)) =
          mvfderiv I (fun t ↦ ψ (t, y₀)) z w := by
      intro ψ z hψ w
      have hprod : mfderiv I (I.prod J) (fun t : B ↦ (t, y₀)) z w =
          (TauCeti.Manifold.tangentSpaceProdEquiv (z, y₀)).symm (w, 0) := by
        apply (TauCeti.Manifold.tangentSpaceProdEquiv (z, y₀)).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        have hp := congrArg (fun L : TangentSpace I z →L[ℝ]
            TangentSpace (I.prod J) (z, y₀) ↦ L w)
          (mfderiv_prodMk (I := I) (I' := I) (I'' := J) (x := z)
            (f := (id : B → B)) (g := fun _ : B ↦ y₀)
            mdifferentiableAt_id mdifferentiableAt_const)
        change TauCeti.Manifold.tangentSpaceProdEquiv (z, y₀)
            (mfderiv I (I.prod J) (fun t : B ↦ (t, y₀)) z w) = (w, 0)
        change mfderiv I (I.prod J) (fun t : B ↦ (t, y₀)) z w = _ at hp
        rw [hp, mfderiv_id, mfderiv_const, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
        rfl
      have hmf := DFunLike.congr_fun
        (mfderiv_comp (I := I) (I' := I.prod J) (I'' := 𝓘(ℝ)) z
          hψ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)) w
      change mfderiv I 𝓘(ℝ) (fun t : B ↦ ψ (t, y₀)) z w =
          mfderiv (I.prod J) 𝓘(ℝ) ψ (z, y₀) (mfderiv I (I.prod J) (fun t : B ↦ (t, y₀)) z w)
        at hmf
      rw [hprod] at hmf
      exact congrArg (NormedSpace.fromTangentSpace (ψ (z, y₀))) hmf.symm
    have hcov_W :
        CovariantDerivative.leviCivitaConnection (I.prod J) (B × N) W (x, y₀)
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (u, 0)) =
          (TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm
            (CovariantDerivative.leviCivitaConnection I B W_s x u, 0) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).injective
      rw [h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
          ((hf x).mdifferentiableAt (by simp)) ((hW_s x).mdifferentiableAt (by simp))]
      simp
    have hterm2 :
        mvfderiv (I.prod J) φ (x, y₀)
          (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N) W (x, y₀)
            ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (u, 0))) =
          mvfderiv I (fun w ↦ φ (w, y₀)) x
            (CovariantDerivative.leviCivitaConnection I B W_s x u) := by
      rw [hcov_W]
      exact hmvf_prod ((hsol.contMDiff (x, y₀)).mdifferentiableAt (by simp)) _
    have hslice_eq :
        (fun z : B ↦ mvfderiv (I.prod J) φ (z, y₀) (W (z, y₀))) =
          fun z : B ↦ mvfderiv I (fun w ↦ φ (w, y₀)) z (W_s z) := by
      funext z
      have hWz : W (z, y₀) =
          (TauCeti.Manifold.tangentSpaceProdEquiv (z, y₀)).symm (W_s z, 0) := by
        apply (TauCeti.Manifold.tangentSpaceProdEquiv (z, y₀)).injective
        dsimp only [W]
        rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
          ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply]
      rw [hWz]
      exact hmvf_prod ((hsol.contMDiff (z, y₀)).mdifferentiableAt (by simp)) _
    have hdiff_dW :
        MDiffAt (fun q : B × N ↦ mvfderiv (I.prod J) φ q (W q)) (x, y₀) := by
      let _ : IsManifold (I.prod J) (∞ + 1) (B × N) := by
        simpa using (inferInstance : IsManifold (I.prod J) ∞ (B × N))
      have hWs : CMDiff ∞ (T% W) :=
        TauCeti.Manifold.contMDiff_prodVectorField
          hW_s (contMDiff_zeroSection ℝ (TangentSpace J))
      have hG : CMDiff ∞ (T% (TauCeti.Manifold.mgradient (I.prod J) φ)) :=
        TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hsol.contMDiff)
      have hfun : (fun q : B × N ↦ mvfderiv (I.prod J) φ q (W q)) =
          fun q ↦ inner ℝ (TauCeti.Manifold.mgradient (I.prod J) φ q) (W q) := by
        funext q
        exact (TauCeti.Manifold.inner_mgradient (v := W q)).symm
      rw [hfun]
      exact TauCeti.Manifold.mdifferentiableAt_inner
        ((hG (x, y₀)).mdifferentiableAt (by simp))
        ((hWs (x, y₀)).mdifferentiableAt (by simp))
    have hterm1 :
        mvfderiv (I.prod J) (fun q ↦ mvfderiv (I.prod J) φ q (W q)) (x, y₀)
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (u, 0)) =
          mvfderiv I (fun z ↦ mvfderiv I (fun w ↦ φ (w, y₀)) z (W_s z)) x u := by
      rw [hmvf_prod hdiff_dW u, hslice_eq]
    rw [hterm1, hterm2]
  have heq := hsol.soliton_eq (x, y₀)
    ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (u, 0))
    ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (v, 0))
  rw [hhess_M, h.inner_eq, warped_ricciTensor_horizontal I h hf (x, y₀) u v] at heq
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, mul_zero, add_zero] at heq
  rw [h_sub, hessian_log ((hf x).of_le (by simp)) (hf_pos x) u v]
  have hfx0 : f x ≠ 0 := (hf_pos x).ne'
  field_simp [hfx0]
  have hmul := congrArg (fun r : ℝ ↦ f x * r) heq
  field_simp [hfx0] at hmul
  linear_combination f x * hmul

/-- When the warping function `f` is constant, the base manifold `(B, g_B)` genuinely inherits a
conformal gradient Ricci soliton with potential `fun x ↦ φ (x, y₀) - (dim F) ln (f x)` and
factor `fun x ↦ μ (x, y₀)` at any fixed `y₀ : N`. -/
theorem theorem_2_2_base_of_const [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {c : ℝ} (hc : 0 < c)
    (hf_const : f = fun _ ↦ c) {φ : B × N → ℝ} {μ : B × N → ℝ}
    (hsol : IsConformalGradientRicciSolitonWithFactor (I.prod J) φ μ) (y₀ : N) :
    IsConformalGradientRicciSolitonWithFactor I
      (fun z ↦ φ (z, y₀) - (Module.finrank ℝ F : ℝ) * Real.log (f z))
      (fun x ↦ μ (x, y₀)) := by
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hf_const ▸ contMDiff_const
  have hf_pos : ∀ x : B, 0 < f x := fun x ↦ by simp [hf_const, hc]
  have hφ_B : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ φ (z, y₀)) :=
    hsol.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hlog : ContMDiff I 𝓘(ℝ) ∞ (Real.log ∘ f) := fun z ↦
    (Real.contDiffAt_log.mpr (hf_pos z).ne').contMDiffAt.comp z (hf z)
  refine ⟨hφ_B.sub (contMDiff_const.mul hlog), fun x u v ↦ ?_⟩
  have hrep := theorem_2_2_base_repaired I h hf hf_pos hsol y₀ x u v
  have hdf : mvfderiv I f x u = 0 := by
    rw [hf_const, mvfderiv_const, zero_apply]
  rw [hdf, mul_zero, zero_mul, add_zero] at hrep
  exact hrep

/-- **Counterexample to the unguarded base gradient reduction**: on `M = ℝ ×_{exp} ℝ²`
(`horosphericalWarpedMetric 2`), `φ = 0` gives a conformal gradient Ricci soliton with factor
`μ = -4`, yet `0 - 2 ln(exp t) = -2 t` has vanishing Hessian on `(ℝ, dt²)` and `Ric^ℝ = 0`, so
`(ℝ, dt², -4, -2 ln(exp t))` is not a conformal gradient Ricci soliton (`0 ≠ -4`). -/
theorem theorem_2_2_base_counterexample :
    let _ : RiemannianBundle (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      ⟨(TauCeti.Manifold.horosphericalWarpedMetric 2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.Manifold.horosphericalWarpedMetric 2)
    IsConformalGradientRicciSolitonWithFactor
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
        (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (-4 : ℝ)) ∧
      ¬ IsConformalGradientRicciSolitonWithFactor 𝓘(ℝ, ℝ)
          (fun t : ℝ ↦ 0 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
            Real.log (Real.exp t))
          (fun _ : ℝ ↦ (-4 : ℝ)) := by
  intro instR instC
  obtain ⟨hsol0, _⟩ := theorem_2_1_counterexample
  have hgrad_sol : IsConformalGradientRicciSolitonWithFactor
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
      (fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (-4 : ℝ)) := by
    refine ⟨contMDiff_const, fun p u v ↦ ?_⟩
    have h0 := hsol0.soliton_eq p u v
    have hprod0 : TauCeti.Manifold.prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t)
        (0 : Π y : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) = 0 := by
      funext q
      exact (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
        (by rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]; simp; rfl)
    rw [hprod0, TauCeti.Manifold.lieDerivMetric_zero] at h0
    simpa [TauCeti.Manifold.hessian_const] using h0
  refine ⟨hgrad_sol, fun hbase ↦ ?_⟩
  have hlog_eq : (fun t : ℝ ↦ 0 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
      Real.log (Real.exp t)) = fun t : ℝ ↦ (-2 : ℝ) * t := by
    funext t; rw [finrank_euclideanSpace_fin, Real.log_exp]; ring
  let e₁0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have hric0 :
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor (0 : ℝ) e₁0 e₁0 = 0 := by
    rw [CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ (0 : ℝ)
      (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space (0 : ℝ))]
    simp
  have hhess0 : TauCeti.Manifold.hessian 𝓘(ℝ, ℝ)
      (fun t : ℝ ↦ 0 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
        Real.log (Real.exp t)) (0 : ℝ) e₁0 e₁0 = 0 := by
    rw [hlog_eq, TauCeti.Manifold.hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one
        (Module.finrank_self ℝ),
      TauCeti.Manifold.laplaceBeltrami_eq_laplacian (f := fun t : ℝ ↦ (-2 : ℝ) * t)
        (by fun_prop)]
    simp [iteratedDeriv_succ]
  have heq := hbase.soliton_eq (0 : ℝ) e₁0 e₁0
  rw [hhess0, hric0] at heq
  have hin : inner ℝ e₁0 e₁0 = 1 := by
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change inner ℝ (1 : ℝ) (1 : ℝ) = 1
    simp
  rw [hin] at heq
  linarith

/-- **Fiber reduction for conformal gradient Ricci solitons with constant warping function**:
if `(B ×_f N, g, μ, φ)` is a conformal gradient Ricci soliton and `f` is constant (`f = fun _ ↦ c`),
then at any fixed base point `x₀ : B`, the fiber `(N, g_N)` admits a conformal gradient Ricci
soliton `(N, g_N, fun y ↦ μ(x₀, y) f(x₀)², fun y ↦ φ(x₀, y))`. -/
theorem theorem_2_2_fiber [T2Space B] [T2Space N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {c : ℝ} (hf_const : f = fun _ ↦ c)
    {φ : B × N → ℝ} {μ : B × N → ℝ}
    (hsol : IsConformalGradientRicciSolitonWithFactor (I.prod J) φ μ) (x₀ : B) :
    IsConformalGradientRicciSolitonWithFactor J (fun y ↦ φ (x₀, y))
      (fun y ↦ μ (x₀, y) * f x₀ ^ 2) := by
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hf_const ▸ contMDiff_const
  have hφ_F : ContMDiff J 𝓘(ℝ) ∞ (fun y ↦ φ (x₀, y)) :=
    hsol.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hφ_F, fun y u v ↦ ?_⟩
  have hhess_F :
      TauCeti.Manifold.hessian (I.prod J) φ (x₀, y)
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, u))
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, v)) =
        TauCeti.Manifold.hessian J (fun z ↦ φ (x₀, z)) y u v := by
    obtain ⟨U_s, hU_s, hUx⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u
    obtain ⟨W_s, hW_s, hWx⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v
    let V : Π p : B × N, TangentSpace (I.prod J) p :=
      TauCeti.Manifold.prodVectorField (0 : Π x : B, TangentSpace I x) U_s
    let W : Π p : B × N, TangentSpace (I.prod J) p :=
      TauCeti.Manifold.prodVectorField (0 : Π x : B, TangentSpace I x) W_s
    have hWd : MDiffAt (T% W) (x₀, y) :=
      TauCeti.Manifold.mdifferentiableAt_prodVectorField
        ((contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero)
        ((hW_s y).mdifferentiableAt (by simp))
    have hap := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := I.prod J) (x₀, y)
      ((hsol.contMDiff (x₀, y)).of_le (by simp)) V W hWd
    have hapF := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := J) y
      ((hφ_F y).of_le (by simp)) U_s W_s ((hW_s y).mdifferentiableAt (by simp))
    have hVx : V (x₀, y) = (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, u) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).injective
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
        ContinuousLinearEquiv.apply_symm_apply, hUx, Pi.zero_apply]
    have hWxy : W (x₀, y) = (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, v) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).injective
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
        ContinuousLinearEquiv.apply_symm_apply, hWx, Pi.zero_apply]
    rw [hVx, hWxy] at hap
    rw [hUx, hWx] at hapF
    rw [hap, hapF]
    have hmvf_prod : ∀ {ψ : B × N → ℝ} {z : N} (hψ : MDiffAt ψ (x₀, z)) (w : TangentSpace J z),
        mvfderiv (I.prod J) ψ (x₀, z)
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, z)).symm (0, w)) =
          mvfderiv J (fun t ↦ ψ (x₀, t)) z w := by
      intro ψ z hψ w
      have hprod : mfderiv J (I.prod J) (fun t : N ↦ (x₀, t)) z w =
          (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, z)).symm (0, w) := by
        apply (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, z)).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        have hp := congrArg (fun L : TangentSpace J z →L[ℝ]
            TangentSpace (I.prod J) (x₀, z) ↦ L w)
          (mfderiv_prodMk (I := J) (I' := I) (I'' := J) (x := z)
            (f := fun _ : N ↦ x₀) (g := (id : N → N))
            mdifferentiableAt_const mdifferentiableAt_id)
        change TauCeti.Manifold.tangentSpaceProdEquiv (x₀, z)
            (mfderiv J (I.prod J) (fun t : N ↦ (x₀, t)) z w) = (0, w)
        change mfderiv J (I.prod J) (fun t : N ↦ (x₀, t)) z w = _ at hp
        rw [hp, mfderiv_const, mfderiv_id, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
        rfl
      have hmf := DFunLike.congr_fun
        (mfderiv_comp (I := J) (I' := I.prod J) (I'' := 𝓘(ℝ)) z
          hψ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) w
      change mfderiv J 𝓘(ℝ) (fun t : N ↦ ψ (x₀, t)) z w =
          mfderiv (I.prod J) 𝓘(ℝ) ψ (x₀, z) (mfderiv J (I.prod J) (fun t : N ↦ (x₀, t)) z w)
        at hmf
      rw [hprod] at hmf
      exact congrArg (NormedSpace.fromTangentSpace (ψ (x₀, z))) hmf.symm
    have hcov_W :
        CovariantDerivative.leviCivitaConnection (I.prod J) (B × N) W (x₀, y)
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, u)) =
          (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm
            (0, CovariantDerivative.leviCivitaConnection J N W_s y u) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).injective
      have h0B : MDiffAt (T% (0 : Π x : B, TangentSpace I x)) x₀ :=
        (contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero
      rw [h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
        ((hf x₀).mdifferentiableAt (by simp)) h0B ((hW_s y).mdifferentiableAt (by simp))]
      have hgf : TauCeti.Manifold.mgradient I f x₀ = 0 := by
        rw [hf_const, TauCeti.Manifold.mgradient_const]; rfl
      rw [hgf]
      simp only [Pi.zero_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero,
        (CovariantDerivative.leviCivitaConnection I B).isCovariantDerivativeOnUniv.zero trivial]
      ext <;> simp [zero_div]
    have hterm2 :
        mvfderiv (I.prod J) φ (x₀, y)
          (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N) W (x₀, y)
            ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, u))) =
          mvfderiv J (fun w ↦ φ (x₀, w)) y
            (CovariantDerivative.leviCivitaConnection J N W_s y u) := by
      rw [hcov_W]
      exact hmvf_prod ((hsol.contMDiff (x₀, y)).mdifferentiableAt (by simp)) _
    have hslice_eq :
        (fun z : N ↦ mvfderiv (I.prod J) φ (x₀, z) (W (x₀, z))) =
          fun z : N ↦ mvfderiv J (fun w ↦ φ (x₀, w)) z (W_s z) := by
      funext z
      have hWz : W (x₀, z) =
          (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, z)).symm (0, W_s z) := by
        apply (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, z)).injective
        rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
          ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply]
      rw [hWz]
      exact hmvf_prod ((hsol.contMDiff (x₀, z)).mdifferentiableAt (by simp)) _
    have hdiff_dW :
        MDiffAt (fun q : B × N ↦ mvfderiv (I.prod J) φ q (W q)) (x₀, y) := by
      let _ : IsManifold (I.prod J) (∞ + 1) (B × N) := by
        simpa using (inferInstance : IsManifold (I.prod J) ∞ (B × N))
      have hWs : CMDiff ∞ (T% W) :=
        TauCeti.Manifold.contMDiff_prodVectorField
          (contMDiff_zeroSection ℝ (TangentSpace I)) hW_s
      have hG : CMDiff ∞ (T% (TauCeti.Manifold.mgradient (I.prod J) φ)) :=
        TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hsol.contMDiff)
      have hfun : (fun q : B × N ↦ mvfderiv (I.prod J) φ q (W q)) =
          fun q ↦ inner ℝ (TauCeti.Manifold.mgradient (I.prod J) φ q) (W q) := by
        funext q; exact (TauCeti.Manifold.inner_mgradient (v := W q)).symm
      rw [hfun]
      exact TauCeti.Manifold.mdifferentiableAt_inner
        ((hG (x₀, y)).mdifferentiableAt (by simp))
        ((hWs (x₀, y)).mdifferentiableAt (by simp))
    have hterm1 :
        mvfderiv (I.prod J) (fun q ↦ mvfderiv (I.prod J) φ q (W q)) (x₀, y)
          ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, u)) =
          mvfderiv J (fun z ↦ mvfderiv J (fun w ↦ φ (x₀, w)) z (W_s z)) y u := by
      rw [hmvf_prod hdiff_dW u, hslice_eq]
    rw [hterm1, hterm2]
  have htilde0 : warpedRicciAux I F f x₀ = 0 := by
    rw [warpedRicciAux_def, hf_const, TauCeti.Manifold.laplaceBeltrami_const,
      TauCeti.Manifold.mgradient_const]
    simp
  have heq := hsol.soliton_eq (x₀, y)
    ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, u))
    ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, v))
  rw [hhess_F, h.inner_eq, warped_ricciTensor_eq_tilde I h hf (x₀, y)] at heq
  have hH0 : TauCeti.Manifold.hessian I f x₀ 0 0 = 0 := by
    simp [TauCeti.Manifold.hessian_def]
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, inner_zero_left, zero_add,
    htilde0, hH0, mul_zero, sub_zero, zero_mul] at heq
  linarith

end BaseAndFiberReductions2

end Papers.arxiv_2104_00576

