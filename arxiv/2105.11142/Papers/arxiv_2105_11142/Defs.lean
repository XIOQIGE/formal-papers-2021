module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumendu Roy, Santu Dey, Arindam
   Bhattacharyya, "Geometrical structure in a perfect fluid spacetime with conformal
   Ricci-Yamabe soliton", arXiv:2105.11142, https://arxiv.org/abs/2105.11142. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.PseudoRiemannian.ConformalCalculus

/-!
# Core Definitions for Conformal Ricci–Yamabe Solitons on Perfect Fluid Spacetimes

This module formalizes the geometric flow, soliton, perfect-fluid spacetime, and torse-forming
vector-field definitions introduced in Sections 1 and 2 of Roy, Dey, and Bhattacharyya,
*Geometrical structure in a perfect fluid spacetime with conformal Ricci-Yamabe soliton*
(`arXiv:2105.11142`).

## Main declarations

- `IsRiemannianFlow`, `ricciYamabeMap`, `IsRicciYamabeFlow`, `IsYamabeFlowFamily`,
  `IsEinsteinFlowFamily`, `IsRicciYamabeFlow.ricciYamabeMap_eq_zero`,
  `isRicciYamabeFlow_one_zero_iff`, `isRicciYamabeFlow_zero_one_iff`,
  `isRicciYamabeFlow_one_neg_one_iff`: smooth Riemannian flows, the $(\alpha, \beta)$-Ricci–Yamabe
  map and flow, and its specializations to Ricci, Yamabe, and Einstein flows.
- `IsRicciYamabeSoliton`, `IsGradientRicciYamabeSoliton`,
  `isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_grad`: Ricci–Yamabe solitons and gradient
  Ricci–Yamabe solitons on smooth pseudo-Riemannian manifolds.
- `IsConformalRicciYamabeSoliton`, `IsConformalGradientRicciYamabeSoliton`,
  `IsExpandingSoliton`, `IsSteadySoliton`, `IsShrinkingSoliton`,
  `isConformalRicciYamabeSoliton_iff_isRicciYamabeSoliton_of_p_add_eq_zero`,
  `IsConformalEtaRicciYamabeSoliton`, `IsConformalGradientEtaRicciYamabeSoliton`,
  `isConformalEtaRicciYamabeSoliton_mu_zero_iff`: conformal Ricci–Yamabe solitons, conformal
  $\eta$-Ricci–Yamabe solitons, sign regimes, and reduction equivalences.
- `metricDual`, `IsUnitTimelikeField`, `IsUnitTimelikeField.metricDual_self`,
  `IsUnitTimelikeField.metricTrace_metricDual_sq`, `IsTorseFormingUnitTimelike`,
  `perfectFluidStressEnergy`, `IsDustFluid`, `IsRadiationFluid`, `IsPerfectFluidSpacetime`,
  `fluidA`, `fluidB`: perfect-fluid energy–momentum tensor, Einstein field equation in four
  dimensions, torse-forming unit timelike vector fields, and fluid scalar coefficients.

## Source correspondence

`main.tex` (`arXiv:2105.11142`):
- Section 1 (Definitions 1.1–1.4): geometric flow and soliton definitions and specializations.
- Section 2 (`\label{2.1}`, Example 2.1, and dust fluid):
  perfect-fluid stress-energy tensor, Einstein field equation, unit timelike and torse-forming
  fields, and fluid scalar coefficients.

## Formalization Notes

None in the definitions of Sections 1–2; note that the sign convention for $(\Lambda, \beta)$ flips
between `\label{1.7}` and `\label{1.9}`, which is preserved verbatim and bridged explicitly in
`isConformalRicciYamabeSoliton_iff_isRicciYamabeSoliton_of_p_add_eq_zero`.
-/

public section

namespace Papers.arxiv_2105_11142

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Geometric Flows and the Ricci–Yamabe Map -/

section GeometricFlows

section RiemannianFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **Riemannian flow** on a smooth manifold `M` over an open subset `s ⊆ ℝ`: a one-parameter
family of smooth Riemannian metrics `g : ℝ → ContMDiffRiemannianMetric` whose pointwise inner
products vary smoothly with time on `s`. -/
def IsRiemannianFlow
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop :=
  IsOpen s ∧ ∀ (x : M) (u v : TangentSpace I x),
    ContDiffOn ℝ ∞ (fun τ ↦ (g τ).inner x u v) s

theorem isRiemannianFlow_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsRiemannianFlow g s ↔
      IsOpen s ∧ ∀ (x : M) (u v : TangentSpace I x),
        ContDiffOn ℝ ∞ (fun τ ↦ (g τ).inner x u v) s :=
  Iff.rfl

@[simp, grind =]
theorem isRiemannianFlow_iff
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsRiemannianFlow g s ↔
      IsOpen s ∧ ∀ (x : M) (u v : TangentSpace I x),
        ContDiffOn ℝ ∞ (fun τ ↦ (g τ).inner x u v) s :=
  Iff.rfl

end RiemannianFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The **`(α, β)`-Ricci–Yamabe map** `RY^{(α, β, g)}(t) = ∂_t g(t) + 2 α Ric(t) + β r(t) g(t)`
evaluated pointwise at `(t, x, u, v)` for a one-parameter family of smooth Riemannian metrics `g`.
-/
def ricciYamabeMap
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α β : ℝ) (t : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  deriv (fun τ ↦ (g τ).inner x u v) t +
    2 * α * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g t).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) +
    β * (g t).scalarCurvature x * (g t).inner x u v

theorem ricciYamabeMap_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α β t : ℝ) (x : M) (u v : TangentSpace I x) :
    ricciYamabeMap g α β t x u v =
      deriv (fun τ ↦ (g τ).inner x u v) t +
        2 * α * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
            ⟨(g t).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) +
        β * (g t).scalarCurvature x * (g t).inner x u v := by
  rfl

/-- An **`(α, β)`-Ricci–Yamabe flow** on a time set `s ⊆ ℝ`: a one-parameter family of smooth
Riemannian metrics satisfying `∂_t g(t) = -(2 α Ric(t) + β r(t) g(t))` pointwise on `s`. -/
def IsRicciYamabeFlow
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α β : ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-(2 * α * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) +
        β * (g t).scalarCurvature x * (g t).inner x u v)) t

theorem isRicciYamabeFlow_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α β : ℝ) (s : Set ℝ) :
    IsRicciYamabeFlow g α β s ↔
      ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-(2 * α * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
              ⟨(g t).toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) +
            β * (g t).scalarCurvature x * (g t).inner x u v)) t :=
  Iff.rfl

@[simp, grind =]
theorem isRicciYamabeFlow_iff
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α β : ℝ) (s : Set ℝ) :
    IsRicciYamabeFlow g α β s ↔
      ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-(2 * α * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
              ⟨(g t).toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) +
            β * (g t).scalarCurvature x * (g t).inner x u v)) t :=
  Iff.rfl

/-- **Hamilton's Yamabe flow** on a time set `s ⊆ ℝ`: a one-parameter family of smooth Riemannian
metrics satisfying `∂_t g(t) = -r(t) g(t)` pointwise on `s`. -/
def IsYamabeFlowFamily
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-(g t).scalarCurvature x * (g t).inner x u v) t

theorem isYamabeFlowFamily_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsYamabeFlowFamily g s ↔
      ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-(g t).scalarCurvature x * (g t).inner x u v) t :=
  Iff.rfl

@[simp, grind =]
theorem isYamabeFlowFamily_iff
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsYamabeFlowFamily g s ↔
      ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-(g t).scalarCurvature x * (g t).inner x u v) t :=
  Iff.rfl

/-- The **Einstein flow** on a time set `s ⊆ ℝ`: a one-parameter family of smooth Riemannian
metrics satisfying `∂_t g(t) = -(2 Ric(t) - r(t) g(t))` pointwise on `s`. -/
def IsEinsteinFlowFamily
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-(2 * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) -
        (g t).scalarCurvature x * (g t).inner x u v)) t

theorem isEinsteinFlowFamily_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsEinsteinFlowFamily g s ↔
      ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-(2 * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
              ⟨(g t).toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) -
            (g t).scalarCurvature x * (g t).inner x u v)) t :=
  Iff.rfl

@[simp, grind =]
theorem isEinsteinFlowFamily_iff
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsEinsteinFlowFamily g s ↔
      ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-(2 * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
              ⟨(g t).toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) -
            (g t).scalarCurvature x * (g t).inner x u v)) t :=
  Iff.rfl

/-- Every `(α, β)`-Ricci–Yamabe flow makes the `(α, β)`-Ricci–Yamabe map vanish on `s`. -/
theorem IsRicciYamabeFlow.ricciYamabeMap_eq_zero
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {α β : ℝ} {s : Set ℝ} (h : IsRicciYamabeFlow g α β s)
    {t : ℝ} (ht : t ∈ s) (x : M) (u v : TangentSpace I x) :
    ricciYamabeMap g α β t x u v = 0 := by
  rw [ricciYamabeMap_def, (h t ht x u v).deriv]
  ring

/-- The `(1, 0)`-Ricci–Yamabe flow coincides with Hamilton's Ricci flow. -/
theorem isRicciYamabeFlow_one_zero_iff
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsRicciYamabeFlow g 1 0 s ↔ TauCeti.Manifold.IsRicciFlowFamily g s := by
  rw [isRicciYamabeFlow_iff, TauCeti.Manifold.isRicciFlowFamily_iff]
  refine forall₂_congr fun t _ ↦ forall₃_congr fun x u v ↦ ?_
  have hval :
      -(2 * (1 : ℝ) * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) +
        (0 : ℝ) * (g t).scalarCurvature x * (g t).inner x u v) =
      -2 * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) := by
    ring
  rw [hval]

/-- The `(0, 1)`-Ricci–Yamabe flow coincides with the Yamabe flow. -/
theorem isRicciYamabeFlow_zero_one_iff
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsRicciYamabeFlow g 0 1 s ↔ IsYamabeFlowFamily g s := by
  rw [isRicciYamabeFlow_iff, isYamabeFlowFamily_iff]
  refine forall₂_congr fun t _ ↦ forall₃_congr fun x u v ↦ ?_
  have hval :
      -(2 * (0 : ℝ) * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) +
        (1 : ℝ) * (g t).scalarCurvature x * (g t).inner x u v) =
      -(g t).scalarCurvature x * (g t).inner x u v := by
    ring
  rw [hval]

/-- The `(1, -1)`-Ricci–Yamabe flow coincides with the Einstein flow. -/
theorem isRicciYamabeFlow_one_neg_one_iff
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) :
    IsRicciYamabeFlow g 1 (-1) s ↔ IsEinsteinFlowFamily g s := by
  rw [isRicciYamabeFlow_iff, isEinsteinFlowFamily_iff]
  refine forall₂_congr fun t _ ↦ forall₃_congr fun x u v ↦ ?_
  have hval :
      -(2 * (1 : ℝ) * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) +
        (-1 : ℝ) * (g t).scalarCurvature x * (g t).inner x u v) =
      -(2 * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) -
        (g t).scalarCurvature x * (g t).inner x u v) := by
    ring
  rw [hval]

end GeometricFlows

/-! ### 2. Soliton Sign Regimes -/

section SolitonRegimes

/-- A conformal soliton constant `lam` is **expanding** when `0 < lam`. -/
def IsExpandingSoliton (lam : ℝ) : Prop := 0 < lam

theorem isExpandingSoliton_def (lam : ℝ) : IsExpandingSoliton lam ↔ 0 < lam := Iff.rfl

@[simp, grind =]
theorem isExpandingSoliton_iff (lam : ℝ) : IsExpandingSoliton lam ↔ 0 < lam := Iff.rfl

/-- A conformal soliton constant `lam` is **steady** when `lam = 0`. -/
def IsSteadySoliton (lam : ℝ) : Prop := lam = 0

theorem isSteadySoliton_def (lam : ℝ) : IsSteadySoliton lam ↔ lam = 0 := Iff.rfl

@[simp, grind =]
theorem isSteadySoliton_iff (lam : ℝ) : IsSteadySoliton lam ↔ lam = 0 := Iff.rfl

/-- A conformal soliton constant `lam` is **shrinking** when `lam < 0`. -/
def IsShrinkingSoliton (lam : ℝ) : Prop := lam < 0

theorem isShrinkingSoliton_def (lam : ℝ) : IsShrinkingSoliton lam ↔ lam < 0 := Iff.rfl

@[simp, grind =]
theorem isShrinkingSoliton_iff (lam : ℝ) : IsShrinkingSoliton lam ↔ lam < 0 := Iff.rfl

end SolitonRegimes

/-! ### 3. Ricci–Yamabe, Conformal Ricci–Yamabe, and Conformal `η`-Ricci–Yamabe Solitons -/

section Solitons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞] [T2Space M]

/-- An **`(α, β)`-Ricci–Yamabe soliton** `(g, V, lam, α, β)` on a smooth pseudo-Riemannian manifold:
a smooth vector field `V` satisfying `𝓛_V g + 2 α Ric = (2 lam - β r) g`. -/
structure IsRicciYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) (α β : M → ℝ) :
    Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise Ricci–Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric cov V x u v + 2 * α x * cov.ricciTensor x u v =
      (2 * lam - β x * g.scalarCurvature cov x) * g x u v

@[simp, grind =]
theorem isRicciYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (lam : ℝ) (α β : M → ℝ) :
    IsRicciYamabeSoliton g cov V lam α β ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric cov V x u v + 2 * α x * cov.ricciTensor x u v =
          (2 * lam - β x * g.scalarCurvature cov x) * g x u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A **gradient `(α, β)`-Ricci–Yamabe soliton** `(g, f, lam, α, β)`: a smooth potential function
`f` satisfying `Hess_g f + α Ric = (lam - (1 / 2) β r) g`. -/
structure IsGradientRicciYamabeSoliton (f : M → ℝ) (lam : ℝ) (α β : M → ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Pointwise gradient Ricci–Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    PseudoRiemannian.hessian g cov f x u v + α x * cov.ricciTensor x u v =
      (lam - (1 / 2 : ℝ) * β x * g.scalarCurvature cov x) * g x u v

@[simp, grind =]
theorem isGradientRicciYamabeSoliton_iff (f : M → ℝ) (lam : ℝ) (α β : M → ℝ) :
    IsGradientRicciYamabeSoliton g cov f lam α β ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        PseudoRiemannian.hessian g cov f x u v + α x * cov.ricciTensor x u v =
          (lam - (1 / 2 : ℝ) * β x * g.scalarCurvature cov x) * g x u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- For the Levi-Civita connection of `g` and a smooth function `f`, `f` defines a gradient
Ricci–Yamabe soliton if and only if `grad g f` defines a Ricci–Yamabe soliton with the same
parameters. -/
theorem isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_grad
    (hcov : g.IsLeviCivitaConnection cov)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (lam : ℝ) (α β : M → ℝ) :
    IsGradientRicciYamabeSoliton g cov f lam α β ↔
      IsRicciYamabeSoliton g cov (PseudoRiemannian.grad g f) lam α β := by
  rw [isGradientRicciYamabeSoliton_iff, isRicciYamabeSoliton_iff]
  have hgrad : CMDiff ∞ (T% (PseudoRiemannian.grad g f)) := PseudoRiemannian.contMDiff_grad g hf
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hgrad, fun x u v ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hf, fun x u v ↦ ?_⟩⟩
  · have hL := PseudoRiemannian.lieDerivMetric_grad_eq_two_mul_hessian hcov
      ((hf x).of_le (by simp)) u v
    have hx := h x u v
    linarith
  · have hL := PseudoRiemannian.lieDerivMetric_grad_eq_two_mul_hessian hcov
      ((hf x).of_le (by simp)) u v
    have hx := h x u v
    linarith

/-- A **conformal `(α, β)`-Ricci–Yamabe soliton** `(g, V, lam, α, β, p)` on a smooth
pseudo-Riemannian manifold of dimension `n = Module.finrank ℝ E`: a smooth vector field `V`
solving `𝓛_V g + 2 α Ric + (2 lam - β r - (p + 2 / n)) g = 0`. -/
structure IsConformalRicciYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (α β p : M → ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise conformal Ricci–Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric cov V x u v + 2 * α x * cov.ricciTensor x u v +
      (2 * lam - β x * g.scalarCurvature cov x -
        (p x + 2 / (Module.finrank ℝ E : ℝ))) * g x u v = 0

@[simp, grind =]
theorem isConformalRicciYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (α β p : M → ℝ) :
    IsConformalRicciYamabeSoliton g cov V lam α β p ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric cov V x u v + 2 * α x * cov.ricciTensor x u v +
          (2 * lam - β x * g.scalarCurvature cov x -
            (p x + 2 / (Module.finrank ℝ E : ℝ))) * g x u v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A **conformal gradient `(α, β)`-Ricci–Yamabe soliton**: a smooth potential function `f` whose
sharp gradient `grad g f` solves the conformal Ricci–Yamabe soliton equation. -/
def IsConformalGradientRicciYamabeSoliton (f : M → ℝ) (lam : ℝ) (α β p : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧
    IsConformalRicciYamabeSoliton g cov (PseudoRiemannian.grad g f) lam α β p

theorem isConformalGradientRicciYamabeSoliton_def (f : M → ℝ) (lam : ℝ) (α β p : M → ℝ) :
    IsConformalGradientRicciYamabeSoliton g cov f lam α β p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        IsConformalRicciYamabeSoliton g cov (PseudoRiemannian.grad g f) lam α β p :=
  Iff.rfl

@[simp, grind =]
theorem isConformalGradientRicciYamabeSoliton_iff (f : M → ℝ) (lam : ℝ) (α β p : M → ℝ) :
    IsConformalGradientRicciYamabeSoliton g cov f lam α β p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        IsConformalRicciYamabeSoliton g cov (PseudoRiemannian.grad g f) lam α β p :=
  Iff.rfl

/-- When the conformal pressure field satisfies `p + 2 / n = 0` everywhere, a conformal
Ricci–Yamabe soliton reduces to an ordinary Ricci–Yamabe soliton with negated `(lam, β)`. -/
theorem isConformalRicciYamabeSoliton_iff_isRicciYamabeSoliton_of_p_add_eq_zero
    (V : Π x : M, TangentSpace I x) (lam : ℝ) (α β p : M → ℝ)
    (hp : ∀ x : M, p x + 2 / (Module.finrank ℝ E : ℝ) = 0) :
    IsConformalRicciYamabeSoliton g cov V lam α β p ↔
      IsRicciYamabeSoliton g cov V (-lam) α (fun x ↦ -β x) := by
  rw [isConformalRicciYamabeSoliton_iff, isRicciYamabeSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  rw [hp x]
  constructor <;> intro h <;> linarith

/-- A **conformal `η`-Ricci–Yamabe soliton** `(g, ξ, lam, mu, α, β, p)` on a smooth
pseudo-Riemannian manifold of dimension `n = Module.finrank ℝ E`: a smooth vector field `ξ`
solving `𝓛_ξ g + 2 α Ric + (2 lam - β r - (p + 2 / n)) g + 2 mu (η ⊗ η) = 0`, where
`η(u) = g(u, ξ)`. -/
structure IsConformalEtaRicciYamabeSoliton (ξ : Π x : M, TangentSpace I x) (lam mu : ℝ)
    (α β p : M → ℝ) : Prop where
  /-- The potential vector field `ξ` is smooth. -/
  contMDiff : CMDiff ∞ (T% ξ)
  /-- Pointwise conformal `η`-Ricci–Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric cov ξ x u v + 2 * α x * cov.ricciTensor x u v +
      (2 * lam - β x * g.scalarCurvature cov x -
        (p x + 2 / (Module.finrank ℝ E : ℝ))) * g x u v +
      2 * mu * (g x u (ξ x) * g x v (ξ x)) = 0

@[simp, grind =]
theorem isConformalEtaRicciYamabeSoliton_iff (ξ : Π x : M, TangentSpace I x) (lam mu : ℝ)
    (α β p : M → ℝ) :
    IsConformalEtaRicciYamabeSoliton g cov ξ lam mu α β p ↔
      CMDiff ∞ (T% ξ) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric cov ξ x u v + 2 * α x * cov.ricciTensor x u v +
          (2 * lam - β x * g.scalarCurvature cov x -
            (p x + 2 / (Module.finrank ℝ E : ℝ))) * g x u v +
          2 * mu * (g x u (ξ x) * g x v (ξ x)) = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A **conformal gradient `η`-Ricci–Yamabe soliton**: a smooth potential function `f` whose sharp
gradient `grad g f` solves the conformal `η`-Ricci–Yamabe soliton equation. -/
def IsConformalGradientEtaRicciYamabeSoliton (f : M → ℝ) (lam mu : ℝ) (α β p : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧
    IsConformalEtaRicciYamabeSoliton g cov (PseudoRiemannian.grad g f) lam mu α β p

theorem isConformalGradientEtaRicciYamabeSoliton_def (f : M → ℝ) (lam mu : ℝ) (α β p : M → ℝ) :
    IsConformalGradientEtaRicciYamabeSoliton g cov f lam mu α β p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        IsConformalEtaRicciYamabeSoliton g cov (PseudoRiemannian.grad g f) lam mu α β p :=
  Iff.rfl

@[simp, grind =]
theorem isConformalGradientEtaRicciYamabeSoliton_iff (f : M → ℝ) (lam mu : ℝ) (α β p : M → ℝ) :
    IsConformalGradientEtaRicciYamabeSoliton g cov f lam mu α β p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        IsConformalEtaRicciYamabeSoliton g cov (PseudoRiemannian.grad g f) lam mu α β p :=
  Iff.rfl

/-- Setting `mu = 0` reduces a conformal `η`-Ricci–Yamabe soliton to a conformal Ricci–Yamabe
soliton. -/
theorem isConformalEtaRicciYamabeSoliton_mu_zero_iff (ξ : Π x : M, TangentSpace I x)
    (lam : ℝ) (α β p : M → ℝ) :
    IsConformalEtaRicciYamabeSoliton g cov ξ lam 0 α β p ↔
      IsConformalRicciYamabeSoliton g cov ξ lam α β p := by
  simp [isConformalEtaRicciYamabeSoliton_iff, isConformalRicciYamabeSoliton_iff]

end Solitons

/-! ### 4. Perfect Fluid Equations of State and Ricci Coefficients -/

section FluidScalars

variable {M : Type*}

/-- A **dust fluid** has identically vanishing isotropic pressure `ρ = 0`. -/
def IsDustFluid (ρ : M → ℝ) : Prop := ∀ x : M, ρ x = 0

theorem isDustFluid_def (ρ : M → ℝ) : IsDustFluid ρ ↔ ∀ x : M, ρ x = 0 := Iff.rfl

@[simp, grind =]
theorem isDustFluid_iff (ρ : M → ℝ) : IsDustFluid ρ ↔ ∀ x : M, ρ x = 0 := Iff.rfl

/-- A **radiation fluid** satisfies the equation of state `σ = 3 ρ`. -/
def IsRadiationFluid (ρ σ : M → ℝ) : Prop := ∀ x : M, σ x = 3 * ρ x

theorem isRadiationFluid_def (ρ σ : M → ℝ) : IsRadiationFluid ρ σ ↔ ∀ x : M, σ x = 3 * ρ x :=
  Iff.rfl

@[simp, grind =]
theorem isRadiationFluid_iff (ρ σ : M → ℝ) : IsRadiationFluid ρ σ ↔ ∀ x : M, σ x = 3 * ρ x :=
  Iff.rfl

/-- The metric coefficient `A(x) = lam + κ (σ(x) - ρ(x)) / 2` in the Ricci tensor decomposition
`Ric = A g + B (η ⊗ η)` of a four-dimensional perfect fluid spacetime. -/
def fluidA (lam κ : ℝ) (ρ σ : M → ℝ) (x : M) : ℝ := lam + κ * (σ x - ρ x) / 2

theorem fluidA_def (lam κ : ℝ) (ρ σ : M → ℝ) :
    fluidA lam κ ρ σ = fun x ↦ lam + κ * (σ x - ρ x) / 2 := by
  rfl

@[simp, grind =]
theorem fluidA_apply (lam κ : ℝ) (ρ σ : M → ℝ) (x : M) :
    fluidA lam κ ρ σ x = lam + κ * (σ x - ρ x) / 2 := by
  rfl

/-- The velocity-tensor coefficient `B(x) = κ (σ(x) + ρ(x))` in the Ricci tensor decomposition
`Ric = A g + B (η ⊗ η)` of a four-dimensional perfect fluid spacetime. -/
def fluidB (κ : ℝ) (ρ σ : M → ℝ) (x : M) : ℝ := κ * (σ x + ρ x)

theorem fluidB_def (κ : ℝ) (ρ σ : M → ℝ) :
    fluidB κ ρ σ = fun x ↦ κ * (σ x + ρ x) := by
  rfl

@[simp, grind =]
theorem fluidB_apply (κ : ℝ) (ρ σ : M → ℝ) (x : M) :
    fluidB κ ρ σ x = κ * (σ x + ρ x) := by
  rfl

end FluidScalars

/-! ### 5. Metric Dual, Torse-Forming Unit Timelike Fields, and Perfect Fluid Spacetimes -/

section PerfectFluidDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **metric dual 1-form** `V♭_x = g_x(V_x, ·)` of a vector field `V` with respect to a smooth
nondegenerate metric `g`. -/
def metricDual (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  g x (V x)

theorem metricDual_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (x : M) :
    metricDual g V x = g x (V x) := by
  rfl

@[simp, grind =]
theorem metricDual_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    metricDual g V x u = g x u (V x) :=
  g.apply_comm x (V x) u

/-- Left-argument form of `metricDual`: `(V♭)_x(u) = g_x(V_x, u)`. -/
theorem metricDual_eq_apply_left (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    metricDual g V x u = g x (V x) u := by
  rfl

/-- Applying the sharp musical isomorphism to `metricDual g V x` recovers `V x`. -/
theorem sharp_metricDual [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (x : M) :
    g.sharp x (metricDual g V x).toLinearMap = V x :=
  ((g.eq_sharp_iff x (V x) (metricDual g V x).toLinearMap).2 fun _ ↦ rfl).symm

/-- A **smooth unit timelike vector field** `ξ` for a smooth nondegenerate metric `g`: smooth and
satisfying `g(ξ, ξ) = -1` at every point. -/
structure IsUnitTimelikeField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) : Prop where
  /-- The unit timelike vector field `ξ` is smooth. -/
  contMDiff : CMDiff ∞ (T% ξ)
  /-- Pointwise unit timelike normalization `g(ξ, ξ) = -1`. -/
  norm_sq_eq : ∀ x : M, g x (ξ x) (ξ x) = -1

@[simp, grind =]
theorem isUnitTimelikeField_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) :
    IsUnitTimelikeField g ξ ↔ CMDiff ∞ (T% ξ) ∧ ∀ x : M, g x (ξ x) (ξ x) = -1 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.norm_sq_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- For a unit timelike vector field `ξ`, its metric dual satisfies `η(ξ) = -1`. -/
theorem IsUnitTimelikeField.metricDual_self
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitTimelikeField g ξ) (x : M) :
    metricDual g ξ x (ξ x) = -1 :=
  hξ.norm_sq_eq x

/-- For a unit timelike vector field `ξ`, the metric trace of `η ⊗ η` equals `-1`. -/
theorem IsUnitTimelikeField.metricTrace_metricDual_sq [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitTimelikeField g ξ) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
      ((metricDual g ξ x).toLinearMap.smulRight (metricDual g ξ x).toLinearMap) = -1 := by
  rw [LinearMap.BilinForm.metricTrace_smulRight, ← g.sharp_eq_metricSharp x,
    sharp_metricDual g ξ x]
  exact hξ.metricDual_self x

/-- Continuous-bilinear-form version of `IsUnitTimelikeField.metricTrace_metricDual_sq`. -/
theorem IsUnitTimelikeField.metricTrace_clm_metricDual_sq [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitTimelikeField g ξ) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
      ((metricDual g ξ x).smulRight (metricDual g ξ x)).toBilinForm = -1 := by
  have heq : ((metricDual g ξ x).smulRight (metricDual g ξ x)).toBilinForm =
      (metricDual g ξ x).toLinearMap.smulRight (metricDual g ξ x).toLinearMap := by
    ext u v
    rfl
  rw [heq]
  exact hξ.metricTrace_metricDual_sq x

/-- A **torse-forming unit timelike vector field** `ξ` for `(g, cov)`: a smooth unit timelike
vector field satisfying `∇_u ξ = u + η(u) ξ` at every point `x` and every `u ∈ T_x M`. -/
structure IsTorseFormingUnitTimelike (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ξ : Π x : M, TangentSpace I x) : Prop extends IsUnitTimelikeField g ξ where
  /-- Pointwise torse-forming identity `∇_u ξ = u + η(u) ξ`. -/
  cov_eq : ∀ (x : M) (u : TangentSpace I x), cov ξ x u = u + metricDual g ξ x u • ξ x

@[simp, grind =]
theorem isTorseFormingUnitTimelike_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ξ : Π x : M, TangentSpace I x) :
    IsTorseFormingUnitTimelike g cov ξ ↔
      IsUnitTimelikeField g ξ ∧
        ∀ (x : M) (u : TangentSpace I x), cov ξ x u = u + metricDual g ξ x u • ξ x :=
  ⟨fun h ↦ ⟨h.toIsUnitTimelikeField, h.cov_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The **perfect-fluid energy–momentum tensor** `T = ρ g + (σ + ρ) (η ⊗ η)` associated to a
metric `g`, velocity vector field `ξ`, isotropic pressure `ρ`, and energy density `σ`. -/
def perfectFluidStressEnergy (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ρ x • g x + (σ x + ρ x) • (g x (ξ x)).smulRight (g x (ξ x))

theorem perfectFluidStressEnergy_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) (x : M) :
    perfectFluidStressEnergy g ξ ρ σ x =
      ρ x • g x + (σ x + ρ x) • (g x (ξ x)).smulRight (g x (ξ x)) := by
  rfl

@[simp, grind =]
theorem perfectFluidStressEnergy_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    perfectFluidStressEnergy g ξ ρ σ x u v =
      ρ x * g x u v + (σ x + ρ x) * (metricDual g ξ x u * metricDual g ξ x v) := by
  rw [perfectFluidStressEnergy_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    metricDual_apply, g.apply_comm x (ξ x)]

/-- Symmetry of the perfect-fluid energy–momentum tensor in its tangent arguments. -/
theorem perfectFluidStressEnergy_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    perfectFluidStressEnergy g ξ ρ σ x u v = perfectFluidStressEnergy g ξ ρ σ x v u := by
  simp only [perfectFluidStressEnergy_apply, g.apply_comm x u v, mul_comm]

/-- A **four-dimensional perfect fluid spacetime** `(M^4, g, cov, ξ, lam, κ, ρ, σ)`: a smooth
four-dimensional pseudo-Riemannian manifold with Levi-Civita connection `cov`, smooth unit
timelike fluid velocity `ξ`, cosmological constant `lam`, gravitational coupling `κ`, pressure `ρ`,
and energy density `σ` solving Einstein's gravitational field equation
`Ric + (lam - r / 2) g = κ T`. -/
structure IsPerfectFluidSpacetime [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] [T2Space M]
    (ξ : Π x : M, TangentSpace I x) (lam κ : ℝ) (ρ σ : M → ℝ) : Prop where
  /-- The spacetime dimension is `4`. -/
  finrank_eq_four : Module.finrank ℝ E = 4
  /-- The connection `cov` is the Levi-Civita connection of `g`. -/
  isLeviCivita : g.IsLeviCivitaConnection cov
  /-- The velocity field `ξ` is a smooth unit timelike vector field. -/
  isUnitTimelike : IsUnitTimelikeField g ξ
  /-- Einstein's gravitational field equation `Ric + (lam - r / 2) g = κ T`. -/
  einstein_eq : ∀ (x : M) (u v : TangentSpace I x),
    cov.ricciTensor x u v + (lam - g.scalarCurvature cov x / 2) * g x u v =
      κ * perfectFluidStressEnergy g ξ ρ σ x u v

@[simp, grind =]
theorem isPerfectFluidSpacetime_iff [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] [T2Space M]
    (ξ : Π x : M, TangentSpace I x) (lam κ : ℝ) (ρ σ : M → ℝ) :
    IsPerfectFluidSpacetime g cov ξ lam κ ρ σ ↔
      Module.finrank ℝ E = 4 ∧
        g.IsLeviCivitaConnection cov ∧
        IsUnitTimelikeField g ξ ∧
        ∀ (x : M) (u v : TangentSpace I x),
          cov.ricciTensor x u v + (lam - g.scalarCurvature cov x / 2) * g x u v =
            κ * perfectFluidStressEnergy g ξ ρ σ x u v :=
  ⟨fun h ↦ ⟨h.finrank_eq_four, h.isLeviCivita, h.isUnitTimelike, h.einstein_eq⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end PerfectFluidDefs

end

end Papers.arxiv_2105_11142
