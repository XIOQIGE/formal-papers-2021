module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "The generalized Ermakov conservative system: A discussion", arXiv:2109.06276 (v1),
   https://arxiv.org/abs/2109.06276, DOI: https://doi.org/10.1140/epjp/s13360-021-01946-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Point Noether Symmetries of Autonomous Conservative Riemannian Systems

This module formalizes Section 4, Theorem 1 (`\label{thm.point.Noether.autonomous.systems}`,
`\label{eq.PN1}`–`\label{eq.PN6d}`) of Antonios Mitsopoulos and Michael Tsamparlis,
*"The generalized Ermakov conservative system: A discussion"*, `arXiv:2109.06276v1`
(`main.tex`, lines 208–278), under standard Lean axioms.

Working universe-polymorphically on smooth finite-dimensional Hausdorff Riemannian manifolds
equipped with `RiemannianBundle`, `leviCivitaConnection`, covariant curve acceleration
`CovariantDerivative.accelerationWithin` / `CovariantDerivative.acceleration`, Riemannian gradient
`TauCeti.Manifold.mgradient`, Killing vector fields `TauCeti.Manifold.IsKillingField`, and
homothetic vector fields `TauCeti.Manifold.IsHomotheticFieldWith`, we establish:

1. **Autonomous conservative Riemannian dynamical systems** (`IsAutonomousConservativeSolOn`,
   `IsAutonomousConservativeSol`), the Christoffel-symbol coordinate bridge
   `accelerationWithin_eq_neg_mgradient_chart_iff` (`\label{eq.PN1}`), and the flat
   inner-product-space reductions `isAutonomousConservativeSolOn_model_space_iff` and
   `isAutonomousConservativeSol_model_space_iff`.
2. **First-prolongation point Noether symmetries and the general Riemannian Noether theorem**
   (`riemannianLagrangian`, `riemannianHamiltonian`, `IsPointNoetherSymmetryOn`,
   `IsPointNoetherSymmetry`, `noetherFirstIntegral`, `hasDerivWithinAt_noetherFirstIntegral`,
   and within-domain, open-interval, and global conservation).
3. **Theorem 1 — Cases 1, 2, and 3** (`\label{thm.point.Noether.autonomous.systems}`):
   - **Case 1** (`\label{eq.PN4a}`–`\label{eq.PN4b}`): time-translation symmetry `∂_t` and
     conservation of the Riemannian Hamiltonian `H = (1/2) ‖q'‖² + V(q)`.
   - **Case 2** (`\label{eq.PN5a}`–`\label{eq.PN5c}`): Killing and homothetic point symmetries
     `2 ψ_B t ∂_t + B` with `⟪B, ∇V⟫ + 2 ψ_B V + c₁ = 0`, conservation of `noetherIntegralCase2`,
     and the converse equivalence `isPointNoetherSymmetry_case2_iff`.
   - **Case 3** (`\label{eq.PN6a}`–`\label{eq.PN6d}`): gradient Killing and gradient homothetic
     point symmetries `2 ψ (∫ C dt) ∂_t + C ∇Φ` with `C'' = -c₂ C` and `D' = -c₃ C`, together with
     conservation of `noetherIntegralCase3`.
4. **Curved-manifold non-vacuity benchmark**: instantiation on the unit 2-sphere
   `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` along `TauCeti.sphereGreatCircle` with constant
   non-zero Riemannian Hamiltonian `1 / 2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_06276

open Bundle CovariantDerivative Filter Function Metric Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

/-! ### 1. Autonomous conservative Riemannian dynamical systems -/

section DynamicalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Solution predicate on spatial domain `U ⊆ M` and parameter set `J ⊆ ℝ` for the autonomous
conservative Riemannian equation `D_t q'(t) = -∇V(q(t))`. -/
def IsAutonomousConservativeSolOn (V : M → ℝ) (U : Set M) (q : ℝ → M) (J : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I 2 q J ∧ Set.MapsTo q J U ∧
    ∀ t ∈ J, accelerationWithin (leviCivitaConnection I M) q J t = -mgradient I V (q t)

variable (I) in
/-- Definitional unfolding of `IsAutonomousConservativeSolOn`. -/
theorem isAutonomousConservativeSolOn_def (V : M → ℝ) (U : Set M) (q : ℝ → M) (J : Set ℝ) :
    IsAutonomousConservativeSolOn I V U q J =
      (ContMDiffOn 𝓘(ℝ, ℝ) I 2 q J ∧ Set.MapsTo q J U ∧
        ∀ t ∈ J, accelerationWithin (leviCivitaConnection I M) q J t = -mgradient I V (q t)) := by
  rw [IsAutonomousConservativeSolOn]

/-- Logical characterization of `IsAutonomousConservativeSolOn`. -/
@[simp, grind =]
theorem isAutonomousConservativeSolOn_iff {V : M → ℝ} {U : Set M} {q : ℝ → M} {J : Set ℝ} :
    IsAutonomousConservativeSolOn I V U q J ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I 2 q J ∧ Set.MapsTo q J U ∧
        ∀ t ∈ J, accelerationWithin (leviCivitaConnection I M) q J t = -mgradient I V (q t) := by
  rw [IsAutonomousConservativeSolOn]

variable (I) in
/-- Global all-time solution predicate on `M` for `D_t q'(t) = -∇V(q(t))`. -/
def IsAutonomousConservativeSol (V : M → ℝ) (q : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I 2 q ∧
    ∀ t : ℝ, acceleration (leviCivitaConnection I M) q t = -mgradient I V (q t)

variable (I) in
/-- Definitional unfolding of `IsAutonomousConservativeSol`. -/
theorem isAutonomousConservativeSol_def (V : M → ℝ) (q : ℝ → M) :
    IsAutonomousConservativeSol I V q =
      (ContMDiff 𝓘(ℝ, ℝ) I 2 q ∧
        ∀ t : ℝ, acceleration (leviCivitaConnection I M) q t = -mgradient I V (q t)) := by
  rw [IsAutonomousConservativeSol]

/-- Logical characterization of `IsAutonomousConservativeSol`. -/
@[simp, grind =]
theorem isAutonomousConservativeSol_iff {V : M → ℝ} {q : ℝ → M} :
    IsAutonomousConservativeSol I V q ↔
      ContMDiff 𝓘(ℝ, ℝ) I 2 q ∧
        ∀ t : ℝ, acceleration (leviCivitaConnection I M) q t = -mgradient I V (q t) := by
  rw [IsAutonomousConservativeSol]

/-- Restricting `IsAutonomousConservativeSolOn` to `Set.univ` in space and time recovers
`IsAutonomousConservativeSol`. -/
theorem isAutonomousConservativeSolOn_univ_iff {V : M → ℝ} {q : ℝ → M} :
    IsAutonomousConservativeSolOn I V Set.univ q Set.univ ↔
      IsAutonomousConservativeSol I V q := by
  simp [contMDiffOn_univ, mapsTo_univ]

/-- **Christoffel-symbol coordinate bridge.** In any chart around `x : M` containing `q t`, the
covariant equation `D_t q'(t) = -∇V(q(t))` reads `u''(t) + Γ(u'(t), u'(t)) = -(∇V(q(t)))_chart`
for `u = extChartAt I x ∘ q`. -/
theorem accelerationWithin_eq_neg_mgradient_chart_iff {V : M → ℝ} {q : ℝ → M} {J : Set ℝ}
    {x : M} {t : ℝ} (hJ : UniqueDiffOn ℝ J) (hq : ContMDiffOn 𝓘(ℝ, ℝ) I 2 q J) (ht : t ∈ J)
    (hx : q t ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    accelerationWithin (leviCivitaConnection I M) q J t = -mgradient I V (q t) ↔
      derivWithin (derivWithin (extChartAt I x ∘ q) J) J t +
        christoffelMap (Module.finBasis ℝ E)
          ((leviCivitaConnection I M).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x).baseSet)) (q t)
          (derivWithin (extChartAt I x ∘ q) J t)
          (derivWithin (extChartAt I x ∘ q) J t) =
        -(trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (q t)
          (mgradient I V (q t)) := by
  let e := trivializationAt E (TangentSpace I) x
  rw [accelerationWithin_eq_symmL (leviCivitaConnection I M) q hJ hq ht hx]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (e.continuousLinearMapAt ℝ (q t)) h
    rwa [e.continuousLinearMapAt_symmL hx, map_neg] at h'
  · rw [h, map_neg, e.symmL_continuousLinearMapAt hx]

end DynamicalSystem

section FlatModelSpaceBridge

private theorem christoffelMap_leviCivitaConnection_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x y v u : F) :
    christoffelMap (Module.finBasis ℝ F)
      ((leviCivitaConnection 𝓘(ℝ, F) F).isCovariantDerivativeOn
        (s := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).baseSet)) y v u = 0 := by
  let e := trivializationAt F (TangentSpace 𝓘(ℝ, F)) x
  have hy : y ∈ e.baseSet := by simp [e]
  have hsymm := covariantDerivative_symm_apply_symm (I := 𝓘(ℝ, F)) (b := Module.finBasis ℝ F)
    (e := e) ((leviCivitaConnection 𝓘(ℝ, F) F).isCovariantDerivativeOn (s := e.baseSet)) hy v u
  have he_symm : ∀ z w : F, e.symm z w = (tangentSpaceCastModel 𝓘(ℝ, F) z).symm w := by
    intro z w
    rw [← e.symmL_apply (R := ℝ) (by simp [e]), TangentBundle.symmL_model_space]
    rfl
  simp only [he_symm] at hsymm
  have hconn := leviCivitaConnection_eq_fderiv_model_space (x := y)
    (V := fun z : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) z).symm v)
    (differentiableAt_const (x := y) v) u
  have hf0 : fderiv ℝ (fun z : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) z).symm v) y u = 0 := by
    change fderiv ℝ (fun _ : F ↦ v) y u = 0
    simp
  rw [hf0] at hconn
  have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, F) y) hsymm
  rw [ContinuousLinearEquiv.apply_symm_apply, hconn] at hcast
  exact hcast.symm

/-- On a finite-dimensional real inner-product space `F`, the Levi-Civita covariant acceleration
within `J` equals `derivWithin (derivWithin q J) J t`. -/
theorem accelerationWithin_leviCivitaConnection_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (q : ℝ → F) (J : Set ℝ) (t : ℝ) (hq : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) q J) (ht : t ∈ J) :
    tangentSpaceCastModel 𝓘(ℝ, F) (q t)
      (accelerationWithin (leviCivitaConnection 𝓘(ℝ, F) F) q J t) =
      derivWithin (derivWithin q J) J t := by
  have hmem : q t ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (q t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) (q t)
  rw [accelerationWithin_def, alongCurveWithin_apply,
    alongCurveInChartWithin_curveVelocityWithin _ q hq ht hmem,
    christoffelMap_leviCivitaConnection_model_space, add_zero,
    TangentBundle.symmL_model_space, extChartAt_model_space_eq_id]
  rfl

/-- **Flat inner-product-space characterization of `IsAutonomousConservativeSolOn`.** On an open
interval/set `J ⊆ ℝ`, `IsAutonomousConservativeSolOn 𝓘(ℝ, F) V U q J` reduces to `ContDiffOn ℝ 2`
and the Euclidean Newton equation `deriv (deriv q) t = -gradient V (q t)` on `J`. -/
theorem isAutonomousConservativeSolOn_model_space_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : F → ℝ} {U : Set F} {q : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) :
    IsAutonomousConservativeSolOn 𝓘(ℝ, F) V U q J ↔
      ContDiffOn ℝ 2 q J ∧ Set.MapsTo q J U ∧
        ∀ t ∈ J, deriv (deriv q) t = -gradient V (q t) := by
  rw [isAutonomousConservativeSolOn_iff, contMDiffOn_iff_contDiffOn]
  refine and_congr_right fun hq ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have hqd : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) q J :=
    (contMDiffOn_iff_contDiffOn.mpr hq).mdifferentiableOn (by norm_num)
  have hacc := accelerationWithin_leviCivitaConnection_model_space q J t hqd ht
  have hgrad : tangentSpaceCastModel 𝓘(ℝ, F) (q t) (-mgradient 𝓘(ℝ, F) V (q t)) =
      -gradient V (q t) := by
    rw [map_neg]
    exact congrArg Neg.neg (mgradient_eq_gradient_of_eq rfl V (q t))
  have hderivEq : derivWithin (derivWithin q J) J t = deriv (deriv q) t := by
    have heq : derivWithin q J =ᶠ[𝓝 t] deriv q := by
      filter_upwards [hJ.mem_nhds ht] with s hs
      exact derivWithin_of_mem_nhds (hJ.mem_nhds hs)
    rw [derivWithin_of_mem_nhds (hJ.mem_nhds ht), heq.deriv_eq]
  rw [← (tangentSpaceCastModel 𝓘(ℝ, F) (q t)).injective.eq_iff, hacc, hgrad, hderivEq]

/-- **Global flat inner-product-space characterization of `IsAutonomousConservativeSol`.** -/
theorem isAutonomousConservativeSol_model_space_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : F → ℝ} {q : ℝ → F} :
    IsAutonomousConservativeSol 𝓘(ℝ, F) V q ↔
      ContDiff ℝ 2 q ∧ ∀ t : ℝ, deriv (deriv q) t = -gradient V (q t) := by
  rw [← isAutonomousConservativeSolOn_univ_iff,
    isAutonomousConservativeSolOn_model_space_iff isOpen_univ]
  simp [contDiffOn_univ, mapsTo_univ]

end FlatModelSpaceBridge

/-! ### 2. Riemannian Lagrangian, Hamiltonian, and general point Noether theorem -/

section FiberwiseQuantities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Total time derivative `D_t g(t, q, v) = ∂_t g(t, q) + d_q g(t, ·)(v)` of a scalar `g`. -/
def totalTimeDeriv (g : ℝ → M → ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) : ℝ :=
  deriv (fun s ↦ g s q) t + mvfderiv I (g t) q v

variable (I) in
/-- Unapplied definitional unfolding of `totalTimeDeriv`. -/
theorem totalTimeDeriv_def (g : ℝ → M → ℝ) :
    totalTimeDeriv I g = fun t q v ↦ deriv (fun s ↦ g s q) t + mvfderiv I (g t) q v := by
  ext t q v; rw [totalTimeDeriv]

/-- Pointwise formula for `totalTimeDeriv`. -/
@[simp, grind =]
theorem totalTimeDeriv_apply (g : ℝ → M → ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) :
    totalTimeDeriv I g t q v = deriv (fun s ↦ g s q) t + mvfderiv I (g t) q v := by
  rw [totalTimeDeriv]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **Riemannian Lagrangian** `L(q, v) = (1/2) ‖v‖² - V(q)`. -/
def riemannianLagrangian (V : M → ℝ) (q : M) (v : TangentSpace I q) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - V q

variable (I) in
/-- Unapplied definitional unfolding of `riemannianLagrangian`. -/
theorem riemannianLagrangian_def (V : M → ℝ) :
    riemannianLagrangian I V = fun q v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 - V q := by
  ext q v; rw [riemannianLagrangian]

/-- Pointwise formula for `riemannianLagrangian`. -/
@[simp, grind =]
theorem riemannianLagrangian_apply (V : M → ℝ) (q : M) (v : TangentSpace I q) :
    riemannianLagrangian I V q v = (1 / 2 : ℝ) * ‖v‖ ^ 2 - V q := by
  rw [riemannianLagrangian]

variable (I) in
/-- The **Riemannian Hamiltonian** `H(q, v) = (1/2) ‖v‖² + V(q)`. -/
def riemannianHamiltonian (V : M → ℝ) (q : M) (v : TangentSpace I q) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 + V q

variable (I) in
/-- Unapplied definitional unfolding of `riemannianHamiltonian`. -/
theorem riemannianHamiltonian_def (V : M → ℝ) :
    riemannianHamiltonian I V = fun q v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + V q := by
  ext q v; rw [riemannianHamiltonian]

/-- Pointwise formula for `riemannianHamiltonian`. -/
@[simp, grind =]
theorem riemannianHamiltonian_apply (V : M → ℝ) (q : M) (v : TangentSpace I q) :
    riemannianHamiltonian I V q v = (1 / 2 : ℝ) * ‖v‖ ^ 2 + V q := by
  rw [riemannianHamiltonian]

variable (I) in
/-- The **Noether first integral** `I(t, q, v) = ξ(t, q) H(q, v) - ⟪η(t, q), v⟫ + f(t, q)`. -/
def noetherFirstIntegral (V : M → ℝ) (ξ : ℝ → M → ℝ) (η : ℝ → Π q : M, TangentSpace I q)
    (f : ℝ → M → ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) : ℝ :=
  ξ t q * riemannianHamiltonian I V q v - inner ℝ (η t q) v + f t q

variable (I) in
/-- Unapplied definitional unfolding of `noetherFirstIntegral`. -/
theorem noetherFirstIntegral_def (V : M → ℝ) (ξ : ℝ → M → ℝ)
    (η : ℝ → Π q : M, TangentSpace I q) (f : ℝ → M → ℝ) :
    noetherFirstIntegral I V ξ η f =
      fun t q v ↦ ξ t q * riemannianHamiltonian I V q v - inner ℝ (η t q) v + f t q := by
  ext t q v; rw [noetherFirstIntegral]

/-- Pointwise formula for `noetherFirstIntegral`. -/
@[simp, grind =]
theorem noetherFirstIntegral_apply (V : M → ℝ) (ξ : ℝ → M → ℝ)
    (η : ℝ → Π q : M, TangentSpace I q) (f : ℝ → M → ℝ) (t : ℝ) (q : M)
    (v : TangentSpace I q) :
    noetherFirstIntegral I V ξ η f t q v =
      ξ t q * riemannianHamiltonian I V q v - inner ℝ (η t q) v + f t q := by
  rw [noetherFirstIntegral]

end FiberwiseQuantities

section GeneralPointNoether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Total covariant time derivative `D_t η(t, q, v) = ∂_t η(t, q) + ∇_v (η(t, ·))(q)`. -/
def totalCovariantTimeDeriv (η : ℝ → Π q : M, TangentSpace I q) (t : ℝ) (q : M)
    (v : TangentSpace I q) : TangentSpace I q :=
  deriv (fun s ↦ η s q) t + leviCivitaConnection I M (η t) q v

variable (I) in
/-- Unapplied definitional unfolding of `totalCovariantTimeDeriv`. -/
theorem totalCovariantTimeDeriv_def (η : ℝ → Π q : M, TangentSpace I q) :
    totalCovariantTimeDeriv I η =
      fun t q v ↦ deriv (fun s ↦ η s q) t + leviCivitaConnection I M (η t) q v := by
  ext t q v; rw [totalCovariantTimeDeriv]

/-- Pointwise formula for `totalCovariantTimeDeriv`. -/
@[simp, grind =]
theorem totalCovariantTimeDeriv_apply (η : ℝ → Π q : M, TangentSpace I q) (t : ℝ) (q : M)
    (v : TangentSpace I q) :
    totalCovariantTimeDeriv I η t q v =
      deriv (fun s ↦ η s q) t + leviCivitaConnection I M (η t) q v := by
  rw [totalCovariantTimeDeriv]

variable (I) in
/-- First-prolongation Noether left-hand side `X^{[1]}(L) + L D_t ξ` for `X = ξ ∂_t + η`. -/
def noetherProlongationLHS (V : M → ℝ) (ξ : ℝ → M → ℝ) (η : ℝ → Π q : M, TangentSpace I q)
    (t : ℝ) (q : M) (v : TangentSpace I q) : ℝ :=
  inner ℝ (totalCovariantTimeDeriv I η t q v - totalTimeDeriv I ξ t q v • v) v -
    inner ℝ (mgradient I V q) (η t q) +
    riemannianLagrangian I V q v * totalTimeDeriv I ξ t q v

variable (I) in
/-- Unapplied definitional unfolding of `noetherProlongationLHS`. -/
theorem noetherProlongationLHS_def (V : M → ℝ) (ξ : ℝ → M → ℝ)
    (η : ℝ → Π q : M, TangentSpace I q) :
    noetherProlongationLHS I V ξ η = fun t q v ↦
      inner ℝ (totalCovariantTimeDeriv I η t q v - totalTimeDeriv I ξ t q v • v) v -
        inner ℝ (mgradient I V q) (η t q) +
        riemannianLagrangian I V q v * totalTimeDeriv I ξ t q v := by
  ext t q v; rw [noetherProlongationLHS]

/-- Pointwise formula for `noetherProlongationLHS`. -/
@[simp, grind =]
theorem noetherProlongationLHS_apply (V : M → ℝ) (ξ : ℝ → M → ℝ)
    (η : ℝ → Π q : M, TangentSpace I q) (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherProlongationLHS I V ξ η t q v =
      inner ℝ (totalCovariantTimeDeriv I η t q v - totalTimeDeriv I ξ t q v • v) v -
        inner ℝ (mgradient I V q) (η t q) +
        riemannianLagrangian I V q v * totalTimeDeriv I ξ t q v := by
  rw [noetherProlongationLHS]

/-- Algebraic rearrangement `X^{[1]}(L) + L D_t ξ = ⟪D_t η, v⟫ - ⟪∇V(q), η⟫ - H(q, v) D_t ξ`. -/
theorem noetherProlongationLHS_eq_sub_hamiltonian (V : M → ℝ) (ξ : ℝ → M → ℝ)
    (η : ℝ → Π q : M, TangentSpace I q) (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherProlongationLHS I V ξ η t q v =
      inner ℝ (totalCovariantTimeDeriv I η t q v) v -
        inner ℝ (mgradient I V q) (η t q) -
        riemannianHamiltonian I V q v * totalTimeDeriv I ξ t q v := by
  rw [noetherProlongationLHS_apply, riemannianLagrangian_apply, riemannianHamiltonian_apply,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

variable (I) in
/-- A **point Noether symmetry** of `riemannianLagrangian I V` on spatial domain `U ⊆ M`. -/
structure IsPointNoetherSymmetryOn (V : M → ℝ) (U : Set M) (ξ : ℝ → M → ℝ)
    (η : ℝ → Π q : M, TangentSpace I q) (f : ℝ → M → ℝ) : Prop where
  /-- Joint `C¹` regularity of `ξ` on `ℝ × U`. -/
  contMDiffOn_ξ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry ξ) (Set.univ ×ˢ U)
  /-- Joint `C¹` regularity of `η` on `ℝ × U`. -/
  contMDiffOn_η : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, η p.1 p.2⟩ : TangentBundle I M)) (Set.univ ×ˢ U)
  /-- Joint `C¹` regularity of the gauge function `f` on `ℝ × U`. -/
  contMDiffOn_f : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry f) (Set.univ ×ˢ U)
  /-- First-prolongation Noether identity `X^{[1]}(L) + L D_t ξ = D_t f` on `ℝ × U`. -/
  prolongation_eq : ∀ t : ℝ, ∀ q ∈ U, ∀ v : TangentSpace I q,
    noetherProlongationLHS I V ξ η t q v = totalTimeDeriv I f t q v

/-- Unpacked logical characterization of `IsPointNoetherSymmetryOn`. -/
@[simp, grind =]
theorem isPointNoetherSymmetryOn_iff {V : M → ℝ} {U : Set M} {ξ : ℝ → M → ℝ}
    {η : ℝ → Π q : M, TangentSpace I q} {f : ℝ → M → ℝ} :
    IsPointNoetherSymmetryOn I V U ξ η f ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry ξ) (Set.univ ×ˢ U) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 1
          (fun p : ℝ × M ↦ (⟨p.2, η p.1 p.2⟩ : TangentBundle I M)) (Set.univ ×ˢ U) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry f) (Set.univ ×ˢ U) ∧
        ∀ t : ℝ, ∀ q ∈ U, ∀ v : TangentSpace I q,
          noetherProlongationLHS I V ξ η t q v = totalTimeDeriv I f t q v :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

variable (I) in
/-- Global **point Noether symmetry** on `M` (`U = Set.univ`). -/
def IsPointNoetherSymmetry (V : M → ℝ) (ξ : ℝ → M → ℝ) (η : ℝ → Π q : M, TangentSpace I q)
    (f : ℝ → M → ℝ) : Prop :=
  IsPointNoetherSymmetryOn I V Set.univ ξ η f

variable (I) in
/-- Definitional unfolding of `IsPointNoetherSymmetry`. -/
theorem isPointNoetherSymmetry_def (V : M → ℝ) (ξ : ℝ → M → ℝ)
    (η : ℝ → Π q : M, TangentSpace I q) (f : ℝ → M → ℝ) :
    IsPointNoetherSymmetry I V ξ η f = IsPointNoetherSymmetryOn I V Set.univ ξ η f := by
  rw [IsPointNoetherSymmetry]

/-- Logical characterization of `IsPointNoetherSymmetry`. -/
@[simp, grind =]
theorem isPointNoetherSymmetry_iff {V : M → ℝ} {ξ : ℝ → M → ℝ}
    {η : ℝ → Π q : M, TangentSpace I q} {f : ℝ → M → ℝ} :
    IsPointNoetherSymmetry I V ξ η f ↔ IsPointNoetherSymmetryOn I V Set.univ ξ η f := by
  rw [IsPointNoetherSymmetry]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem hasDerivWithinAt_uncurry_along_curve
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {g : ℝ → M → F'} {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F') (Function.uncurry g) (t, q t))
    (hq : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I q J t) :
    HasDerivWithinAt (fun r ↦ g r (q r))
      (deriv (fun s ↦ g s (q t)) t + mvfderiv I (g t) (q t) (curveVelocityWithin I q J t))
      J t := by
  set v := curveVelocityWithin I q J t
  let w : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, q t) :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ), v)
  have hgraph : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun r ↦ (r, q r)) J t
      ((ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :=
    (hasMFDerivWithinAt_id J t).prodMk (hasMFDerivWithinAt_curveVelocityWithin hq)
  have hcomp := hg.hasMFDerivAt.comp_hasMFDerivWithinAt t hgraph
  have hval : mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry g) (t, q t) w =
      deriv (fun s ↦ g s (q t)) t + mvfderiv I (g t) (q t) v := by
    rw [hg.mvfderiv_prod_eq_add_apply]
    dsimp only [w, Function.uncurry_apply_pair]
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    rfl
  have hsmul : (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F') (Function.uncurry g) (t, q t)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight v)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        (deriv (fun s ↦ g s (q t)) t + mvfderiv I (g t) (q t) v) := by
    apply ContinuousLinearMap.ext_ring
    have harg : (((ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight v)) (1 : ℝ) :
        TangentSpace (𝓘(ℝ, ℝ).prod I) (t, q t)) = w :=
      Prod.ext rfl (one_smul ℝ (v : E))
    have h1 : (((1 : ℝ →L[ℝ] ℝ).smulRight
        (deriv (fun s ↦ g s (q t)) t + mvfderiv I (g t) (q t) v)) (1 : ℝ) : F') =
        deriv (fun s ↦ g s (q t)) t + mvfderiv I (g t) (q t) v :=
      one_smul ℝ _
    exact ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F') (Function.uncurry g) (t, q t)) harg).trans
      ((mvfderiv_apply_eq_mfderiv_apply (Function.uncurry g) (t, q t) w).symm.trans hval)).trans
      h1.symm
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact (hcomp.congr_mfderiv hsmul).hasFDerivWithinAt

private theorem alongCurveWithin_timeDependent_eq_totalCovariantTimeDeriv
    {U : Set M} {η : ℝ → Π x : M, TangentSpace I x} {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hJ : UniqueDiffWithinAt ℝ J t)
    (hη : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, η p.1 p.2⟩ : TangentBundle I M)) (Set.univ ×ˢ U))
    (hq : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I q J t) (hqt : q t ∈ U) :
    alongCurveWithin (leviCivitaConnection I M) q (fun r ↦ η r (q r)) J t =
      totalCovariantTimeDeriv I η t (q t) (curveVelocityWithin I q J t) := by
  let x := q t
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ (U ∩ e.baseSet)) :=
    (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod (hU.inter e.open_baseSet)
  have hmem : (t, x) ∈ (Set.univ : Set ℝ) ×ˢ (U ∩ e.baseSet) := ⟨trivial, hqt, hx⟩
  have hη_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' E p.2 (η p.1 p.2)) (t, x) :=
    (hη.mono (Set.prod_mono Subset.rfl inter_subset_left)).contMDiffAt (hopen.mem_nhds hmem)
  have hsrc : TotalSpace.mk' E x (η t x) ∈ e.source := e.coe_mem_source.2 hx
  have hcoord_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E)
      (fun p : ℝ × M ↦ e.continuousLinearMapAt ℝ p.2 (η p.1 p.2)) (t, x) := by
    have h2 := ((e.contMDiffAt_iff (f := fun p : ℝ × M ↦ TotalSpace.mk' E p.2 (η p.1 p.2))
      hsrc).1 hη_at).2.mdifferentiableAt one_ne_zero
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact e.continuousLinearMapAt_apply_of_mem ℝ hp.2.2 (η p.1 p.2)
  have hchain := hasDerivWithinAt_uncurry_along_curve
    (g := fun r y ↦ e.continuousLinearMapAt ℝ y (η r y)) hcoord_at hq
  have hηt : MDiffAt (T% (η t)) x :=
    (hη_at.comp x ((contMDiffAt_const (c := t)).prodMk contMDiffAt_id)).mdifferentiableAt
      one_ne_zero
  have hfixed := hasDerivWithinAt_comp_curve
    (g := fun y ↦ e.continuousLinearMapAt ℝ y (η t y))
    (hcoord_at.comp x ((mdifferentiableAt_const (c := t)).prodMk mdifferentiableAt_id))
    (hasMFDerivWithinAt_curveVelocityWithin hq)
  have hsc₁ : sectionCoord ℝ (F := E) q (fun r ↦ η r (q r)) x =
      fun r ↦ e.continuousLinearMapAt ℝ (q r) (η r (q r)) :=
    funext fun r ↦ sectionCoord_apply _ _ x r
  have hsc₂ : sectionCoord ℝ (F := E) q (fun r ↦ η t (q r)) x =
      (fun y ↦ e.continuousLinearMapAt ℝ y (η t y)) ∘ q :=
    funext fun r ↦ sectionCoord_apply _ _ x r
  have hd_along : derivWithin (sectionCoord ℝ (F := E) q (fun r ↦ η r (q r)) x) J t =
      deriv (fun s ↦ e.continuousLinearMapAt ℝ x (η s x)) t +
        derivWithin (sectionCoord ℝ (F := E) q (fun r ↦ η t (q r)) x) J t := by
    rw [hsc₁, hsc₂, hchain.derivWithin hJ, hfixed.derivWithin hJ]
  have hd_time : deriv (fun s ↦ e.continuousLinearMapAt ℝ x (η s x)) t =
      e.continuousLinearMapAt ℝ x (deriv (fun s ↦ η s x) t) := by
    have hcomp_s : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        ((fun p : ℝ × M ↦ e.continuousLinearMapAt ℝ p.2 (η p.1 p.2)) ∘ fun s : ℝ ↦ (s, x)) t :=
      MDifferentiableAt.comp t hcoord_at
        ((mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))).prodMk
          (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (c := x)))
    have hdiff_s : DifferentiableAt ℝ (fun s ↦ e.continuousLinearMapAt ℝ x (η s x)) t :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp_s
    have hη_eq : (fun s ↦ η s x) =
        fun s ↦ e.symmL ℝ x (e.continuousLinearMapAt ℝ x (η s x)) :=
      funext fun s ↦ (e.symmL_continuousLinearMapAt hx (η s x)).symm
    have hdiff_η : DifferentiableAt ℝ (fun s ↦ η s x) t := by
      rw [hη_eq]
      exact (e.symmL ℝ x).differentiableAt.comp t hdiff_s
    exact ((e.continuousLinearMapAt ℝ x).hasFDerivAt.comp_hasDerivAt t hdiff_η.hasDerivAt).deriv
  have hpull := alongCurveInChartWithin_pullback (leviCivitaConnection I M) q (η t) hx hJ
    (hasMFDerivWithinAt_curveVelocityWithin hq) hηt
  rw [alongCurveInChartWithin_apply] at hpull
  have hsc_t : sectionCoord ℝ (F := E) q (fun r ↦ η r (q r)) x t =
      sectionCoord ℝ (F := E) q (fun r ↦ η t (q r)) x t := by
    simp only [sectionCoord_apply]
  rw [alongCurveWithin_apply, alongCurveInChartWithin_apply]
  change e.symmL ℝ x (derivWithin (sectionCoord ℝ (F := E) q (fun r ↦ η r (q r)) x) J t +
    christoffelMap (Module.finBasis ℝ E)
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) x
      (sectionCoord ℝ (F := E) q (fun r ↦ η r (q r)) x t)
      (derivWithin (extChartAt I x ∘ q) J t)) = _
  rw [hd_along, hsc_t, add_assoc, hpull, hd_time, map_add, e.symmL_continuousLinearMapAt hx,
    e.symmL_continuousLinearMapAt hx, totalCovariantTimeDeriv_apply]

/-- Derivative of `riemannianHamiltonian` along any `C²` curve `q`:
`d/dt H(q(t), q'(t)) = ⟪D_t q'(t) + ∇V(q(t)), q'(t)⟫`. -/
theorem hasDerivWithinAt_riemannianHamiltonian_along_curve
    {V : M → ℝ} {U : Set M} {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U)
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) I 2 q J) (hmaps : Set.MapsTo q J U) (ht : t ∈ J) :
    HasDerivWithinAt
      (fun s ↦ riemannianHamiltonian I V (q s) (curveVelocityWithin I q J s))
      (inner ℝ (accelerationWithin (leviCivitaConnection I M) q J t + mgradient I V (q t))
        (curveVelocityWithin I q J t))
      J t := by
  set v := curveVelocityWithin I q J
  have hqd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I q J t :=
    (hq t ht).mdifferentiableWithinAt (by norm_num)
  have hv_coord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) q v (q t)) J t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin q hJ hq ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (q t))
  have hkin := (isMetricCompatible_leviCivitaConnection (M := M) I)
    |>.hasDerivWithinAt_inner_alongCurveWithin hqd hv_coord hv_coord
  have hkin' : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2)
      (inner ℝ (accelerationWithin (leviCivitaConnection I M) q J t) (v t)) J t := by
    have heq : (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * inner ℝ (v s) (v s) :=
      funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]
    refine (hkin.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [← accelerationWithin_def, real_inner_comm (v t)]
    ring
  have hVd : MDifferentiableAt I 𝓘(ℝ) V (q t) :=
    (hV.contMDiffAt (hU.mem_nhds (hmaps ht))).mdifferentiableAt one_ne_zero
  have hpot : HasDerivWithinAt (fun s ↦ V (q s)) (inner ℝ (mgradient I V (q t)) (v t)) J t := by
    rw [inner_mgradient]
    exact hasDerivWithinAt_comp_curve hVd (hasMFDerivWithinAt_curveVelocityWithin hqd)
  simp only [riemannianHamiltonian_apply]
  refine (hkin'.add hpot).congr_deriv ?_
  rw [inner_add_left]

/-- **Off-shell Lagrange–Noether derivative identity** along any `C²` curve `q`. -/
theorem hasDerivWithinAt_noetherFirstIntegral
    {V : M → ℝ} {U : Set M} {ξ : ℝ → M → ℝ} {η : ℝ → Π x : M, TangentSpace I x}
    {f : ℝ → M → ℝ} {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U)
    (hξ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry ξ) (Set.univ ×ˢ U))
    (hη : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, η p.1 p.2⟩ : TangentBundle I M)) (Set.univ ×ˢ U))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry f) (Set.univ ×ˢ U))
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) I 2 q J) (hmaps : Set.MapsTo q J U) (ht : t ∈ J) :
    HasDerivWithinAt
      (fun s ↦ noetherFirstIntegral I V ξ η f s (q s) (curveVelocityWithin I q J s))
      (totalTimeDeriv I f t (q t) (curveVelocityWithin I q J t) -
        noetherProlongationLHS I V ξ η t (q t) (curveVelocityWithin I q J t) +
        inner ℝ (ξ t (q t) • curveVelocityWithin I q J t - η t (q t))
          (accelerationWithin (leviCivitaConnection I M) q J t + mgradient I V (q t)))
      J t := by
  set v := curveVelocityWithin I q J
  have hqt : q t ∈ U := hmaps ht
  have hmem : (t, q t) ∈ (Set.univ : Set ℝ) ×ˢ U := ⟨trivial, hqt⟩
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ U) :=
    (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hU
  have hqd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I q J t :=
    (hq t ht).mdifferentiableWithinAt (by norm_num)
  have hξd := hasDerivWithinAt_uncurry_along_curve
    ((hξ.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt one_ne_zero) hqd
  have hfd := hasDerivWithinAt_uncurry_along_curve
    ((hf.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt one_ne_zero) hqd
  have hHd := hasDerivWithinAt_riemannianHamiltonian_along_curve hU hJ hV hq hmaps ht
  have hη_lift : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun r ↦ TotalSpace.mk' E (q r) (η r (q r))) J t := by
    have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun r ↦ (⟨q r, η r (q r)⟩ : TangentBundle I M)) J :=
      hη.comp ((contMDiffOn_id (I := 𝓘(ℝ, ℝ)) (s := J)).prodMk (hq.of_le one_le_two))
        fun s hs ↦ ⟨trivial, hmaps hs⟩
    exact (hcomp t ht).mdifferentiableWithinAt one_ne_zero
  have hη_coord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) q (fun r ↦ η r (q r)) (q t)) J t :=
    differentiableWithinAt_sectionCoord q (fun r ↦ η r (q r)) hη_lift
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (q t))
  have hv_coord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) q v (q t)) J t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin q hJ hq ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (q t))
  have hpair := (isMetricCompatible_leviCivitaConnection (M := M) I)
    |>.hasDerivWithinAt_inner_alongCurveWithin hqd hη_coord hv_coord
  rw [alongCurveWithin_timeDependent_eq_totalCovariantTimeDeriv hU (hJ t ht) hη hqd hqt,
    ← accelerationWithin_def] at hpair
  simp only [noetherFirstIntegral_apply]
  refine (((hξd.mul hHd).sub hpair).add hfd).congr_deriv ?_
  dsimp only [v]
  rw [noetherProlongationLHS_eq_sub_hamiltonian, ← totalTimeDeriv_apply, ← totalTimeDeriv_apply]
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left,
    real_inner_comm (curveVelocityWithin I q J t),
    real_inner_comm (η t (q t)) (mgradient I V (q t))]
  ring

/-- **General Riemannian Point Noether Theorem (within-domain version).** -/
theorem IsPointNoetherSymmetryOn.hasDerivWithinAt_noetherFirstIntegral_eq_zero
    {V : M → ℝ} {U : Set M} {ξ : ℝ → M → ℝ} {η : ℝ → Π x : M, TangentSpace I x}
    {f : ℝ → M → ℝ} {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hsym : IsPointNoetherSymmetryOn I V U ξ η f)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht : t ∈ J) :
    HasDerivWithinAt
      (fun s ↦ noetherFirstIntegral I V ξ η f s (q s) (curveVelocityWithin I q J s)) 0 J t := by
  rcases isAutonomousConservativeSolOn_iff.mp hsol with ⟨hq, hmaps, hode⟩
  refine (hasDerivWithinAt_noetherFirstIntegral hU hJ hV hsym.contMDiffOn_ξ hsym.contMDiffOn_η
    hsym.contMDiffOn_f hq hmaps ht).congr_deriv ?_
  rw [hsym.prolongation_eq t (q t) (hmaps ht), hode t ht, neg_add_cancel, inner_zero_right]
  ring

/-- **General Riemannian Point Noether Theorem (open-interval `HasDerivAt` version).** -/
theorem IsPointNoetherSymmetryOn.hasDerivAt_noetherFirstIntegral_eq_zero
    {V : M → ℝ} {U : Set M} {ξ : ℝ → M → ℝ} {η : ℝ → Π x : M, TangentSpace I x}
    {f : ℝ → M → ℝ} {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hsym : IsPointNoetherSymmetryOn I V U ξ η f)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : IsOpen J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht : t ∈ J) :
    HasDerivAt (fun s ↦ noetherFirstIntegral I V ξ η f s (q s) (curveVelocity I q s)) 0 t := by
  refine ((hsym.hasDerivWithinAt_noetherFirstIntegral_eq_zero hsol hU hJ.uniqueDiffOn hV ht)
    |>.hasDerivAt (hJ.mem_nhds ht)).congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds ht] with s hs
  rw [curveVelocityWithin_of_mem_nhds (hJ.mem_nhds hs)]

/-- **Constancy of the Noether first integral** on any preconnected time set `J`. -/
theorem IsPointNoetherSymmetryOn.noetherFirstIntegral_eq_on
    {V : M → ℝ} {U : Set M} {ξ : ℝ → M → ℝ} {η : ℝ → Π x : M, TangentSpace I x}
    {f : ℝ → M → ℝ} {q : ℝ → M} {J : Set ℝ} {t₁ t₂ : ℝ}
    (hsym : IsPointNoetherSymmetryOn I V U ξ η f)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hconn : IsPreconnected J)
    (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    noetherFirstIntegral I V ξ η f t₁ (q t₁) (curveVelocityWithin I q J t₁) =
      noetherFirstIntegral I V ξ η f t₂ (q t₂) (curveVelocityWithin I q J t₂) :=
  hconn.eq_of_hasDerivWithinAt_zero
    (fun _ ht ↦ hsym.hasDerivWithinAt_noetherFirstIntegral_eq_zero hsol hU hJ hV ht) ht₁ ht₂

/-- **Global General Riemannian Point Noether Theorem (`HasDerivAt` version).** -/
theorem IsPointNoetherSymmetry.hasDerivAt_noetherFirstIntegral_eq_zero
    {V : M → ℝ} {ξ : ℝ → M → ℝ} {η : ℝ → Π x : M, TangentSpace I x} {f : ℝ → M → ℝ}
    {q : ℝ → M} (hsym : IsPointNoetherSymmetry I V ξ η f)
    (hsol : IsAutonomousConservativeSol I V q) (hV : ContMDiff I 𝓘(ℝ) 1 V) (t : ℝ) :
    HasDerivAt (fun s ↦ noetherFirstIntegral I V ξ η f s (q s) (curveVelocity I q s)) 0 t :=
  (isPointNoetherSymmetry_iff.mp hsym).hasDerivAt_noetherFirstIntegral_eq_zero
    (isAutonomousConservativeSolOn_univ_iff.mpr hsol) isOpen_univ isOpen_univ
    hV.contMDiffOn (mem_univ t)

/-- **Global constancy of the Noether first integral** along all-time solutions on `M`. -/
theorem IsPointNoetherSymmetry.noetherFirstIntegral_eq
    {V : M → ℝ} {ξ : ℝ → M → ℝ} {η : ℝ → Π x : M, TangentSpace I x} {f : ℝ → M → ℝ}
    {q : ℝ → M} (hsym : IsPointNoetherSymmetry I V ξ η f)
    (hsol : IsAutonomousConservativeSol I V q) (hV : ContMDiff I 𝓘(ℝ) 1 V) (t₁ t₂ : ℝ) :
    noetherFirstIntegral I V ξ η f t₁ (q t₁) (curveVelocity I q t₁) =
      noetherFirstIntegral I V ξ η f t₂ (q t₂) (curveVelocity I q t₂) :=
  isPreconnected_univ.eq_of_hasDerivWithinAt_zero
    (fun s _ ↦ (hsym.hasDerivAt_noetherFirstIntegral_eq_zero hsol hV s).hasDerivWithinAt)
    (mem_univ t₁) (mem_univ t₂)

end GeneralPointNoether

/-! ### 3. Point Noether symmetries of autonomous conservative systems: Cases 1, 2, and 3 -/

section TheoremOneCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_timeSmul_section {c : ℝ → ℝ} {X : Π q : M, TangentSpace I q}
    (hc : ContDiff ℝ 1 c) (hX : CMDiff ∞ (T% X)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, c p.1 • X p.2⟩ : TangentBundle I M)) := by
  intro p₀
  let e := trivializationAt E (TangentSpace I) p₀.2
  have hp₀ : p₀.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p₀.2
  have hsrc : TotalSpace.mk' E p₀.2 (c p₀.1 • X p₀.2) ∈ e.source := e.coe_mem_source.2 hp₀
  have hXsrc : TotalSpace.mk' E p₀.2 (X p₀.2) ∈ e.source := e.coe_mem_source.2 hp₀
  rw [show I.tangent = I.prod 𝓘(ℝ, E) from rfl]
  refine (e.contMDiffAt_iff (f := fun p : ℝ × M ↦ TotalSpace.mk' E p.2 (c p.1 • X p.2))
    hsrc).2 ⟨contMDiffAt_snd, ?_⟩
  have hXcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) 1
      (fun p : ℝ × M ↦ (e (TotalSpace.mk' E p.2 (X p.2))).2) p₀ :=
    (((e.contMDiffAt_iff (f := T% X) hXsrc).1 (hX.of_le (by simp) p₀.2)).2).comp p₀ contMDiffAt_snd
  have hc_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (fun p : ℝ × M ↦ c p.1) p₀ :=
    hc.contMDiff.contMDiffAt.comp p₀ contMDiffAt_fst
  refine (hc_at.smul hXcoord).congr_of_eventuallyEq ?_
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ e.baseSet) :=
    (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod e.open_baseSet
  filter_upwards [hopen.mem_nhds ⟨trivial, hp₀⟩] with p hp
  change (e (TotalSpace.mk' E p.2 (c p.1 • X p.2))).2 =
    c p.1 • (e (TotalSpace.mk' E p.2 (X p.2))).2
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp.2, map_smul,
    e.continuousLinearMapAt_apply_of_mem ℝ hp.2]

/-! #### Case 1: Time translation `∂_t` and the Riemannian Hamiltonian -/

omit [T2Space M] in
/-- **Case 1 point Noether symmetry (open-domain version):** `ξ₁ = 1`, `η₁ = 0`, `f₁ = 0`. -/
theorem isPointNoetherSymmetryOn_case1 (V : M → ℝ) (U : Set M) :
    IsPointNoetherSymmetryOn I V U (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) where
  contMDiffOn_ξ := contMDiffOn_const
  contMDiffOn_η := by
    simpa only [zero_smul] using
      (contMDiff_timeSmul_section (c := fun _ ↦ 0) contDiff_const
        (isKillingField_zero (I := I) (M := M)).contMDiff).contMDiffOn
  contMDiffOn_f := contMDiffOn_const
  prolongation_eq t q _ v := by
    have hzero : (fun _ : M ↦ (0 : TangentSpace I _)) = (0 : Π y : M, TangentSpace I y) := rfl
    simp [noetherProlongationLHS_apply, totalCovariantTimeDeriv_apply, totalTimeDeriv_apply,
      mvfderiv_const, hzero]

omit [T2Space M] in
/-- **Case 1 point Noether symmetry (global version).** -/
theorem isPointNoetherSymmetry_case1 (V : M → ℝ) :
    IsPointNoetherSymmetry I V (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  isPointNoetherSymmetryOn_case1 V Set.univ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Case 1 Noether first integral equals `riemannianHamiltonian`. -/
theorem noetherFirstIntegral_case1 (V : M → ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherFirstIntegral I V (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) t q v =
      riemannianHamiltonian I V q v := by
  simp [noetherFirstIntegral_apply]

omit [T2Space M] in
/-- **Conservation of `riemannianHamiltonian` (within-domain version).** -/
theorem IsAutonomousConservativeSolOn.hasDerivWithinAt_riemannianHamiltonian
    {V : M → ℝ} {U : Set M} {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht : t ∈ J) :
    HasDerivWithinAt
      (fun s ↦ riemannianHamiltonian I V (q s) (curveVelocityWithin I q J s)) 0 J t := by
  simpa only [noetherFirstIntegral_case1] using
    (isPointNoetherSymmetryOn_case1 V U).hasDerivWithinAt_noetherFirstIntegral_eq_zero
      hsol hU hJ hV ht

omit [T2Space M] in
/-- **Conservation of `riemannianHamiltonian` (open-interval `HasDerivAt` version).** -/
theorem IsAutonomousConservativeSolOn.hasDerivAt_riemannianHamiltonian
    {V : M → ℝ} {U : Set M} {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : IsOpen J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht : t ∈ J) :
    HasDerivAt (fun s ↦ riemannianHamiltonian I V (q s) (curveVelocity I q s)) 0 t := by
  simpa only [noetherFirstIntegral_case1] using
    (isPointNoetherSymmetryOn_case1 V U).hasDerivAt_noetherFirstIntegral_eq_zero
      hsol hU hJ hV ht

omit [T2Space M] in
/-- **Constancy of `riemannianHamiltonian`** along solutions on preconnected time sets. -/
theorem IsAutonomousConservativeSolOn.riemannianHamiltonian_eq_on
    {V : M → ℝ} {U : Set M} {q : ℝ → M} {J : Set ℝ} {t₁ t₂ : ℝ}
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hconn : IsPreconnected J)
    (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    riemannianHamiltonian I V (q t₁) (curveVelocityWithin I q J t₁) =
      riemannianHamiltonian I V (q t₂) (curveVelocityWithin I q J t₂) := by
  simpa only [noetherFirstIntegral_case1] using
    (isPointNoetherSymmetryOn_case1 V U).noetherFirstIntegral_eq_on
      hsol hU hJ hconn hV ht₁ ht₂

omit [T2Space M] in
/-- **Global conservation of `riemannianHamiltonian` (`HasDerivAt` version).** -/
theorem IsAutonomousConservativeSol.hasDerivAt_riemannianHamiltonian
    {V : M → ℝ} {q : ℝ → M} (hsol : IsAutonomousConservativeSol I V q)
    (hV : ContMDiff I 𝓘(ℝ) 1 V) (t : ℝ) :
    HasDerivAt (fun s ↦ riemannianHamiltonian I V (q s) (curveVelocity I q s)) 0 t := by
  simpa only [noetherFirstIntegral_case1] using
    (isPointNoetherSymmetry_case1 V).hasDerivAt_noetherFirstIntegral_eq_zero hsol hV t

omit [T2Space M] in
/-- **Global constancy of `riemannianHamiltonian`** along all-time solutions on `M`. -/
theorem IsAutonomousConservativeSol.riemannianHamiltonian_eq
    {V : M → ℝ} {q : ℝ → M} (hsol : IsAutonomousConservativeSol I V q)
    (hV : ContMDiff I 𝓘(ℝ) 1 V) (t₁ t₂ : ℝ) :
    riemannianHamiltonian I V (q t₁) (curveVelocity I q t₁) =
      riemannianHamiltonian I V (q t₂) (curveVelocity I q t₂) := by
  simpa only [noetherFirstIntegral_case1] using
    (isPointNoetherSymmetry_case1 V).noetherFirstIntegral_eq hsol hV t₁ t₂

/-! #### Case 2: Killing and homothetic vector fields `2 ψ_B t ∂_t + B` -/

variable (I) in
/-- The **Case 2 Noether first integral** `I₂ = 2 ψ_B t H(q, v) - ⟪B(q), v⟫ + c₁ t`. -/
def noetherIntegralCase2 (V : M → ℝ) (ψB : ℝ) (B : Π q : M, TangentSpace I q) (c₁ : ℝ)
    (t : ℝ) (q : M) (v : TangentSpace I q) : ℝ :=
  2 * ψB * t * riemannianHamiltonian I V q v - inner ℝ (B q) v + c₁ * t

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
variable (I) in
/-- Unapplied definitional unfolding of `noetherIntegralCase2`. -/
theorem noetherIntegralCase2_def (V : M → ℝ) (ψB : ℝ) (B : Π q : M, TangentSpace I q) (c₁ : ℝ) :
    noetherIntegralCase2 I V ψB B c₁ =
      fun t q v ↦ 2 * ψB * t * riemannianHamiltonian I V q v - inner ℝ (B q) v + c₁ * t := by
  ext t q v; rw [noetherIntegralCase2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pointwise formula for `noetherIntegralCase2`. -/
@[simp, grind =]
theorem noetherIntegralCase2_apply (V : M → ℝ) (ψB : ℝ) (B : Π q : M, TangentSpace I q)
    (c₁ : ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherIntegralCase2 I V ψB B c₁ t q v =
      2 * ψB * t * riemannianHamiltonian I V q v - inner ℝ (B q) v + c₁ * t := by
  rw [noetherIntegralCase2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- `noetherFirstIntegral` for `(2 ψ_B t, B, c₁ t)` coincides with `noetherIntegralCase2`. -/
theorem noetherFirstIntegral_case2 (V : M → ℝ) (ψB : ℝ) (B : Π q : M, TangentSpace I q)
    (c₁ : ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherFirstIntegral I V (fun t _ ↦ 2 * ψB * t) (fun _ q ↦ B q) (fun t _ ↦ c₁ * t) t q v =
      noetherIntegralCase2 I V ψB B c₁ t q v := by
  rw [noetherFirstIntegral_apply, noetherIntegralCase2_apply]

omit [T2Space M] in
private theorem case2_prolongation_sub (V : M → ℝ) (ψB : ℝ) (B : Π q : M, TangentSpace I q)
    (c₁ : ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherProlongationLHS I V (fun s _ ↦ 2 * ψB * s) (fun _ y ↦ B y) t q v -
      totalTimeDeriv I (fun s _ ↦ c₁ * s) t q v =
      (inner ℝ (leviCivitaConnection I M B q v) v - ψB * ‖v‖ ^ 2) -
        (inner ℝ (B q) (mgradient I V q) + 2 * ψB * V q + c₁) := by
  have hdξ : deriv (fun s : ℝ ↦ 2 * ψB * s) t = 2 * ψB := by simp
  have hdf : deriv (fun s : ℝ ↦ c₁ * s) t = c₁ := by simp
  rw [noetherProlongationLHS_eq_sub_hamiltonian, totalCovariantTimeDeriv_apply,
    totalTimeDeriv_apply, totalTimeDeriv_apply, hdξ, hdf, deriv_const, zero_add,
    mvfderiv_const, mvfderiv_const, zero_apply, add_zero, add_zero,
    riemannianHamiltonian_apply, real_inner_comm (mgradient I V q) (B q)]
  ring

/-- **Case 2 point Noether symmetry (open-domain version).** -/
theorem isPointNoetherSymmetryOn_case2 {V : M → ℝ} {U : Set M} {ψB : ℝ}
    {B : Π q : M, TangentSpace I q} {c₁ : ℝ}
    (hB : IsHomotheticFieldWith I ψB B)
    (hV_cond : ∀ q ∈ U, inner ℝ (B q) (mgradient I V q) + 2 * ψB * V q + c₁ = 0) :
    IsPointNoetherSymmetryOn I V U (fun t _ ↦ 2 * ψB * t) (fun _ q ↦ B q)
      (fun t _ ↦ c₁ * t) where
  contMDiffOn_ξ := (contMDiff_const.mul contMDiff_fst).contMDiffOn
  contMDiffOn_η := by
    simpa only [one_smul] using
      (contMDiff_timeSmul_section (c := fun _ ↦ 1) contDiff_const hB.contMDiff).contMDiffOn
  contMDiffOn_f := (contMDiff_const.mul contMDiff_fst).contMDiffOn
  prolongation_eq t q hq v := by
    have hsub := case2_prolongation_sub V ψB B c₁ t q v
    have hdiag := hB.isConformalKillingFieldWith.inner_covariantDerivative_self
      (isMetricCompatible_leviCivitaConnection (M := M) I)
      (torsion_leviCivitaConnection_eq_zero (M := M) I) q v
    rw [hdiag, hV_cond q hq] at hsub
    linarith

/-- **Case 2 point Noether symmetry (global version).** -/
theorem isPointNoetherSymmetry_case2 {V : M → ℝ} {ψB : ℝ} {B : Π q : M, TangentSpace I q}
    {c₁ : ℝ} (hB : IsHomotheticFieldWith I ψB B)
    (hV_cond : ∀ q : M, inner ℝ (B q) (mgradient I V q) + 2 * ψB * V q + c₁ = 0) :
    IsPointNoetherSymmetry I V (fun t _ ↦ 2 * ψB * t) (fun _ q ↦ B q) (fun t _ ↦ c₁ * t) :=
  isPointNoetherSymmetryOn_case2 hB fun q _ ↦ hV_cond q

/-- **Case 2 Killing specialization (`ψ_B = 0`, open-domain version).** -/
theorem isPointNoetherSymmetryOn_killing {V : M → ℝ} {U : Set M}
    {B : Π q : M, TangentSpace I q} {c₁ : ℝ} (hB : IsKillingField I B)
    (hV_cond : ∀ q ∈ U, inner ℝ (B q) (mgradient I V q) + c₁ = 0) :
    IsPointNoetherSymmetryOn I V U (fun t _ ↦ 2 * (0 : ℝ) * t) (fun _ q ↦ B q)
      (fun t _ ↦ c₁ * t) :=
  isPointNoetherSymmetryOn_case2 hB.isHomotheticFieldWith_zero fun q hq ↦ by
    rw [mul_zero, zero_mul, add_zero]
    exact hV_cond q hq

/-- **Case 2 unit-factor homothetic specialization (`ψ_B = 1`, open-domain version).** -/
theorem isPointNoetherSymmetryOn_homothetic_one {V : M → ℝ} {U : Set M}
    {B : Π q : M, TangentSpace I q} {c₁ : ℝ} (hB : IsHomotheticFieldWith I 1 B)
    (hV_cond : ∀ q ∈ U, inner ℝ (B q) (mgradient I V q) + 2 * V q + c₁ = 0) :
    IsPointNoetherSymmetryOn I V U (fun t _ ↦ 2 * (1 : ℝ) * t) (fun _ q ↦ B q)
      (fun t _ ↦ c₁ * t) :=
  isPointNoetherSymmetryOn_case2 hB fun q hq ↦ by
    rw [mul_one]
    exact hV_cond q hq

/-- **Case 2 converse characterization.** A smooth vector field `B` generates a global Case 2
point Noether symmetry `(2 ψ_B t, B, c₁ t)` if and only if `B` is homothetic with factor `ψ_B`
and `⟪B(q), ∇V(q)⟫ + 2 ψ_B V(q) + c₁ = 0` everywhere on `M`. -/
theorem isPointNoetherSymmetry_case2_iff {V : M → ℝ} {ψB : ℝ} {B : Π q : M, TangentSpace I q}
    {c₁ : ℝ} (hB : CMDiff ∞ (T% B)) :
    IsPointNoetherSymmetry I V (fun t _ ↦ 2 * ψB * t) (fun _ q ↦ B q) (fun t _ ↦ c₁ * t) ↔
      IsHomotheticFieldWith I ψB B ∧
        ∀ q : M, inner ℝ (B q) (mgradient I V q) + 2 * ψB * V q + c₁ = 0 := by
  refine ⟨fun hsym ↦ ?_, fun ⟨hH, hcond⟩ ↦ isPointNoetherSymmetry_case2 hH hcond⟩
  have hprol := (isPointNoetherSymmetry_iff.mp hsym).prolongation_eq
  have hpot : ∀ q : M, inner ℝ (B q) (mgradient I V q) + 2 * ψB * V q + c₁ = 0 := by
    intro q
    have h0 := case2_prolongation_sub V ψB B c₁ 0 q 0
    rw [hprol 0 q (mem_univ q) 0, sub_self, map_zero, inner_zero_right, norm_zero,
      zero_pow two_ne_zero, mul_zero, sub_zero, zero_sub] at h0
    linarith
  refine ⟨?_, hpot⟩
  rw [isHomotheticFieldWith_iff,
    (isMetricCompatible_leviCivitaConnection (M := M) I).isConformalKillingFieldWith_iff_inner_self
      (torsion_leviCivitaConnection_eq_zero (M := M) I)]
  refine ⟨hB, fun q v ↦ ?_⟩
  have hv := case2_prolongation_sub V ψB B c₁ 0 q v
  rw [hprol 0 q (mem_univ q) v, hpot q, sub_self, sub_zero] at hv
  linarith

/-- **Conservation of `noetherIntegralCase2` (within-domain version).** -/
theorem hasDerivWithinAt_noetherIntegralCase2_eq_zero
    {V : M → ℝ} {U : Set M} {ψB : ℝ} {B : Π q : M, TangentSpace I q} {c₁ : ℝ}
    {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hB : IsHomotheticFieldWith I ψB B)
    (hV_cond : ∀ y ∈ U, inner ℝ (B y) (mgradient I V y) + 2 * ψB * V y + c₁ = 0)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht : t ∈ J) :
    HasDerivWithinAt
      (fun s ↦ noetherIntegralCase2 I V ψB B c₁ s (q s) (curveVelocityWithin I q J s)) 0 J t := by
  simpa only [noetherFirstIntegral_case2] using
    (isPointNoetherSymmetryOn_case2 hB hV_cond).hasDerivWithinAt_noetherFirstIntegral_eq_zero
      hsol hU hJ hV ht

/-- **Conservation of `noetherIntegralCase2` (open-interval `HasDerivAt` version).** -/
theorem hasDerivAt_noetherIntegralCase2_eq_zero_on
    {V : M → ℝ} {U : Set M} {ψB : ℝ} {B : Π q : M, TangentSpace I q} {c₁ : ℝ}
    {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hB : IsHomotheticFieldWith I ψB B)
    (hV_cond : ∀ y ∈ U, inner ℝ (B y) (mgradient I V y) + 2 * ψB * V y + c₁ = 0)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : IsOpen J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht : t ∈ J) :
    HasDerivAt (fun s ↦ noetherIntegralCase2 I V ψB B c₁ s (q s) (curveVelocity I q s)) 0 t := by
  simpa only [noetherFirstIntegral_case2] using
    (isPointNoetherSymmetryOn_case2 hB hV_cond).hasDerivAt_noetherFirstIntegral_eq_zero
      hsol hU hJ hV ht

/-- **Constancy of `noetherIntegralCase2`** along solutions on preconnected time sets. -/
theorem noetherIntegralCase2_eq_on
    {V : M → ℝ} {U : Set M} {ψB : ℝ} {B : Π q : M, TangentSpace I q} {c₁ : ℝ}
    {q : ℝ → M} {J : Set ℝ} {t₁ t₂ : ℝ}
    (hB : IsHomotheticFieldWith I ψB B)
    (hV_cond : ∀ y ∈ U, inner ℝ (B y) (mgradient I V y) + 2 * ψB * V y + c₁ = 0)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hconn : IsPreconnected J)
    (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    noetherIntegralCase2 I V ψB B c₁ t₁ (q t₁) (curveVelocityWithin I q J t₁) =
      noetherIntegralCase2 I V ψB B c₁ t₂ (q t₂) (curveVelocityWithin I q J t₂) := by
  simpa only [noetherFirstIntegral_case2] using
    (isPointNoetherSymmetryOn_case2 hB hV_cond).noetherFirstIntegral_eq_on
      hsol hU hJ hconn hV ht₁ ht₂

/-- **Global conservation of `noetherIntegralCase2` (`HasDerivAt` version).** -/
theorem hasDerivAt_noetherIntegralCase2_eq_zero
    {V : M → ℝ} {ψB : ℝ} {B : Π q : M, TangentSpace I q} {c₁ : ℝ} {q : ℝ → M}
    (hB : IsHomotheticFieldWith I ψB B)
    (hV_cond : ∀ y : M, inner ℝ (B y) (mgradient I V y) + 2 * ψB * V y + c₁ = 0)
    (hsol : IsAutonomousConservativeSol I V q) (hV : ContMDiff I 𝓘(ℝ) 1 V) (t : ℝ) :
    HasDerivAt (fun s ↦ noetherIntegralCase2 I V ψB B c₁ s (q s) (curveVelocity I q s)) 0 t := by
  simpa only [noetherFirstIntegral_case2] using
    (isPointNoetherSymmetry_case2 hB hV_cond).hasDerivAt_noetherFirstIntegral_eq_zero hsol hV t

/-- **Global constancy of `noetherIntegralCase2`** along all-time solutions on `M`. -/
theorem noetherIntegralCase2_eq
    {V : M → ℝ} {ψB : ℝ} {B : Π q : M, TangentSpace I q} {c₁ : ℝ} {q : ℝ → M}
    (hB : IsHomotheticFieldWith I ψB B)
    (hV_cond : ∀ y : M, inner ℝ (B y) (mgradient I V y) + 2 * ψB * V y + c₁ = 0)
    (hsol : IsAutonomousConservativeSol I V q) (hV : ContMDiff I 𝓘(ℝ) 1 V) (t₁ t₂ : ℝ) :
    noetherIntegralCase2 I V ψB B c₁ t₁ (q t₁) (curveVelocity I q t₁) =
      noetherIntegralCase2 I V ψB B c₁ t₂ (q t₂) (curveVelocity I q t₂) := by
  simpa only [noetherFirstIntegral_case2] using
    (isPointNoetherSymmetry_case2 hB hV_cond).noetherFirstIntegral_eq hsol hV t₁ t₂

/-! #### Case 3: Gradient Killing and gradient homothetic vector fields -/

variable (I) in
/-- The **Case 3 Noether first integral**
`I₃ = 2 ψ H(q, v) 𝒞(t) - C(t) ⟪∇Φ(q), v⟫ + C'(t) Φ(q) - c₃ 𝒞(t)`. -/
def noetherIntegralCase3 (V : M → ℝ) (ψ : ℝ) (Φ : M → ℝ) (c₃ : ℝ) (𝒞 C : ℝ → ℝ)
    (t : ℝ) (q : M) (v : TangentSpace I q) : ℝ :=
  2 * ψ * riemannianHamiltonian I V q v * 𝒞 t - C t * inner ℝ (mgradient I Φ q) v +
    deriv C t * Φ q - c₃ * 𝒞 t

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
variable (I) in
/-- Unapplied definitional unfolding of `noetherIntegralCase3`. -/
theorem noetherIntegralCase3_def (V : M → ℝ) (ψ : ℝ) (Φ : M → ℝ) (c₃ : ℝ) (𝒞 C : ℝ → ℝ) :
    noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C = fun t q v ↦
      2 * ψ * riemannianHamiltonian I V q v * 𝒞 t - C t * inner ℝ (mgradient I Φ q) v +
        deriv C t * Φ q - c₃ * 𝒞 t := by
  ext t q v; rw [noetherIntegralCase3]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pointwise formula for `noetherIntegralCase3`. -/
@[simp, grind =]
theorem noetherIntegralCase3_apply (V : M → ℝ) (ψ : ℝ) (Φ : M → ℝ) (c₃ : ℝ) (𝒞 C : ℝ → ℝ)
    (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C t q v =
      2 * ψ * riemannianHamiltonian I V q v * 𝒞 t - C t * inner ℝ (mgradient I Φ q) v +
        deriv C t * Φ q - c₃ * 𝒞 t := by
  rw [noetherIntegralCase3]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- For any gauge function `D`, `noetherFirstIntegral` of Case 3 differs from
`noetherIntegralCase3` by `D t + c₃ * 𝒞 t`. -/
theorem noetherFirstIntegral_case3_sub (V : M → ℝ) (ψ : ℝ) (Φ : M → ℝ) (c₃ : ℝ)
    (𝒞 C D : ℝ → ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherFirstIntegral I V (fun s _ ↦ 2 * ψ * 𝒞 s) (fun s y ↦ C s • mgradient I Φ y)
        (fun s y ↦ deriv C s * Φ y + D s) t q v -
      noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C t q v =
      D t + c₃ * 𝒞 t := by
  rw [noetherFirstIntegral_apply, noetherIntegralCase3_apply, real_inner_smul_left]
  ring

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- For the canonical gauge `D(t) = -c₃ 𝒞(t)`, `noetherFirstIntegral` equals
`noetherIntegralCase3`. -/
theorem noetherFirstIntegral_case3_canonical (V : M → ℝ) (ψ : ℝ) (Φ : M → ℝ) (c₃ : ℝ)
    (𝒞 C : ℝ → ℝ) (t : ℝ) (q : M) (v : TangentSpace I q) :
    noetherFirstIntegral I V (fun s _ ↦ 2 * ψ * 𝒞 s) (fun s y ↦ C s • mgradient I Φ y)
        (fun s y ↦ deriv C s * Φ y + (-c₃ * 𝒞 s)) t q v =
      noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C t q v := by
  have h := noetherFirstIntegral_case3_sub V ψ Φ c₃ 𝒞 C (fun s ↦ -c₃ * 𝒞 s) t q v
  linarith

/-- **Case 3 point Noether symmetry (open-domain version).** -/
theorem isPointNoetherSymmetryOn_case3 {V : M → ℝ} {U : Set M} {ψ c₂ c₃ : ℝ} {Φ : M → ℝ}
    {𝒞 C D : ℝ → ℝ}
    (hΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (hΦ_hom : IsHomotheticFieldWith I ψ (mgradient I Φ))
    (hV_cond : ∀ q ∈ U,
      inner ℝ (mgradient I Φ q) (mgradient I V q) + 2 * ψ * V q = c₂ * Φ q + c₃)
    (h𝒞 : ∀ t, HasDerivAt 𝒞 (C t) t) (hC_reg : ContDiff ℝ 2 C)
    (hC_ode : ∀ t, deriv (deriv C) t = -c₂ * C t)
    (hD : ∀ t, HasDerivAt D (-c₃ * C t) t) :
    IsPointNoetherSymmetryOn I V U (fun t _ ↦ 2 * ψ * 𝒞 t)
      (fun t q ↦ C t • mgradient I Φ q) (fun t q ↦ deriv C t * Φ q + D t) where
  contMDiffOn_ξ := by
    have h𝒞_c1 : ContDiff ℝ 1 𝒞 := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (h𝒞 t).differentiableAt, hC_reg.continuous.congr fun t ↦ ((h𝒞 t).deriv).symm⟩
    exact (contMDiff_const.mul (h𝒞_c1.contMDiff.comp contMDiff_fst)).contMDiffOn
  contMDiffOn_η := (contMDiff_timeSmul_section (hC_reg.of_le one_le_two) hΦ_hom.contMDiff)
    |>.contMDiffOn
  contMDiffOn_f := by
    have hC'_c1 : ContDiff ℝ 1 (deriv C) := by simpa using hC_reg.iterate_deriv' 1 1
    have hD_c1 : ContDiff ℝ 1 D := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hD t).differentiableAt,
        (continuous_const.mul hC_reg.continuous).congr fun t ↦ ((hD t).deriv).symm⟩
    exact (((hC'_c1.contMDiff.comp contMDiff_fst).mul
      ((hΦ_smooth.of_le (by simp)).comp contMDiff_snd)).add
        (hD_c1.contMDiff.comp contMDiff_fst)).contMDiffOn
  prolongation_eq t q hq v := by
    have hC'_diff : DifferentiableAt ℝ (deriv C) t :=
      ((hC_reg.iterate_deriv' 1 1 : ContDiff ℝ 1 (deriv C)).differentiable (by simp)) t
    have hdξ : totalTimeDeriv I (fun s _ ↦ 2 * ψ * 𝒞 s) t q v = 2 * ψ * C t := by
      rw [totalTimeDeriv_apply, ((h𝒞 t).const_mul (2 * ψ)).deriv, mvfderiv_const,
        zero_apply, add_zero]
    have hdη_t : deriv (fun s ↦ C s • mgradient I Φ q) t = deriv C t • mgradient I Φ q :=
      (((hC_reg.differentiable (by norm_num) t).hasDerivAt).smul_const (mgradient I Φ q)).deriv
    have hdη_q : leviCivitaConnection I M (fun y ↦ C t • mgradient I Φ y) q v =
        C t • leviCivitaConnection I M (mgradient I Φ) q v := by
      have hsmul : (fun y : M ↦ C t • mgradient I Φ y) = (fun _ : M ↦ C t) • mgradient I Φ := rfl
      rw [hsmul, (leviCivitaConnection I M).covariantDerivative_smul_section_apply
        mdifferentiableAt_const (hΦ_hom.contMDiff.mdifferentiable (by simp) q) v,
        mvfderiv_const, zero_apply, zero_smul, add_zero]
    have hdf_t : deriv (fun s ↦ deriv C s * Φ q + D s) t = -c₂ * C t * Φ q - c₃ * C t := by
      have hfun : (fun s ↦ deriv C s * Φ q + D s) = (fun s ↦ deriv C s * Φ q) + D := rfl
      rw [hfun, ((hC'_diff.hasDerivAt.mul_const (Φ q)).add (hD t)).deriv, hC_ode t]
      ring
    have hdf_q : mvfderiv I (fun y ↦ deriv C t * Φ y + D t) q v =
        deriv C t * inner ℝ (mgradient I Φ q) v := by
      have hΦd : MDiffAt Φ q := hΦ_smooth.mdifferentiable (by simp) q
      rw [show (fun y : M ↦ deriv C t * Φ y + D t) =
          (deriv C t • Φ) + (fun _ : M ↦ D t) from rfl,
        mvfderiv_add (hΦd.const_smul (deriv C t)) mdifferentiableAt_const,
        TauCeti.mvfderiv_const_smul_field, mvfderiv_const, add_apply,
        smul_apply, zero_apply, add_zero, smul_eq_mul, inner_mgradient]
    have hdiag := hΦ_hom.isConformalKillingFieldWith.inner_covariantDerivative_self
      (isMetricCompatible_leviCivitaConnection (M := M) I)
      (torsion_leviCivitaConnection_eq_zero (M := M) I) q v
    rw [noetherProlongationLHS_eq_sub_hamiltonian, hdξ, totalCovariantTimeDeriv_apply,
      totalTimeDeriv_apply, hdη_t, hdη_q, hdf_t, hdf_q, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_smul_right, hdiag,
      real_inner_comm (mgradient I Φ q) (mgradient I V q), riemannianHamiltonian_apply]
    linear_combination -C t * hV_cond q hq

/-- **Case 3 point Noether symmetry (global version).** -/
theorem isPointNoetherSymmetry_case3 {V : M → ℝ} {ψ c₂ c₃ : ℝ} {Φ : M → ℝ} {𝒞 C D : ℝ → ℝ}
    (hΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦ_hom : IsHomotheticFieldWith I ψ (mgradient I Φ))
    (hV_cond : ∀ q : M,
      inner ℝ (mgradient I Φ q) (mgradient I V q) + 2 * ψ * V q = c₂ * Φ q + c₃)
    (h𝒞 : ∀ t, HasDerivAt 𝒞 (C t) t) (hC_reg : ContDiff ℝ 2 C)
    (hC_ode : ∀ t, deriv (deriv C) t = -c₂ * C t) (hD : ∀ t, HasDerivAt D (-c₃ * C t) t) :
    IsPointNoetherSymmetry I V (fun t _ ↦ 2 * ψ * 𝒞 t)
      (fun t q ↦ C t • mgradient I Φ q) (fun t q ↦ deriv C t * Φ q + D t) :=
  isPointNoetherSymmetryOn_case3 hΦ_smooth hΦ_hom (fun q _ ↦ hV_cond q) h𝒞 hC_reg hC_ode hD

/-- **Case 3 gradient Killing specialization (`ψ = 0`, open-domain version).** -/
theorem isPointNoetherSymmetryOn_gradient_killing {V : M → ℝ} {U : Set M} {c₂ c₃ : ℝ}
    {Φ : M → ℝ} {𝒞 C D : ℝ → ℝ}
    (hΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦ_kill : IsKillingField I (mgradient I Φ))
    (hV_cond : ∀ q ∈ U, inner ℝ (mgradient I Φ q) (mgradient I V q) = c₂ * Φ q + c₃)
    (h𝒞 : ∀ t, HasDerivAt 𝒞 (C t) t) (hC_reg : ContDiff ℝ 2 C)
    (hC_ode : ∀ t, deriv (deriv C) t = -c₂ * C t) (hD : ∀ t, HasDerivAt D (-c₃ * C t) t) :
    IsPointNoetherSymmetryOn I V U (fun t _ ↦ 2 * (0 : ℝ) * 𝒞 t)
      (fun t q ↦ C t • mgradient I Φ q) (fun t q ↦ deriv C t * Φ q + D t) :=
  isPointNoetherSymmetryOn_case3 hΦ_smooth hΦ_kill.isHomotheticFieldWith_zero
    (fun q hq ↦ by rw [mul_zero, zero_mul, add_zero]; exact hV_cond q hq) h𝒞 hC_reg hC_ode hD

/-- **Conservation of `noetherIntegralCase3` (within-domain version).** -/
theorem hasDerivWithinAt_noetherIntegralCase3_eq_zero
    {V : M → ℝ} {U : Set M} {ψ c₂ c₃ : ℝ} {Φ : M → ℝ} {𝒞 C : ℝ → ℝ}
    {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦ_hom : IsHomotheticFieldWith I ψ (mgradient I Φ))
    (hV_cond : ∀ y ∈ U,
      inner ℝ (mgradient I Φ y) (mgradient I V y) + 2 * ψ * V y = c₂ * Φ y + c₃)
    (h𝒞 : ∀ s, HasDerivAt 𝒞 (C s) s) (hC_reg : ContDiff ℝ 2 C)
    (hC_ode : ∀ s, deriv (deriv C) s = -c₂ * C s)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht : t ∈ J) :
    HasDerivWithinAt
      (fun s ↦ noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C s (q s) (curveVelocityWithin I q J s))
      0 J t := by
  simpa only [noetherFirstIntegral_case3_canonical] using
    (isPointNoetherSymmetryOn_case3 hΦ_smooth hΦ_hom hV_cond h𝒞 hC_reg hC_ode
      fun s ↦ (h𝒞 s).const_mul (-c₃))
      |>.hasDerivWithinAt_noetherFirstIntegral_eq_zero hsol hU hJ hV ht

/-- **Conservation of `noetherIntegralCase3` (open-interval `HasDerivAt` version).** -/
theorem hasDerivAt_noetherIntegralCase3_eq_zero_on
    {V : M → ℝ} {U : Set M} {ψ c₂ c₃ : ℝ} {Φ : M → ℝ} {𝒞 C : ℝ → ℝ}
    {q : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦ_hom : IsHomotheticFieldWith I ψ (mgradient I Φ))
    (hV_cond : ∀ y ∈ U,
      inner ℝ (mgradient I Φ y) (mgradient I V y) + 2 * ψ * V y = c₂ * Φ y + c₃)
    (h𝒞 : ∀ s, HasDerivAt 𝒞 (C s) s) (hC_reg : ContDiff ℝ 2 C)
    (hC_ode : ∀ s, deriv (deriv C) s = -c₂ * C s)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : IsOpen J) (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht : t ∈ J) :
    HasDerivAt
      (fun s ↦ noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C s (q s) (curveVelocity I q s)) 0 t := by
  simpa only [noetherFirstIntegral_case3_canonical] using
    (isPointNoetherSymmetryOn_case3 hΦ_smooth hΦ_hom hV_cond h𝒞 hC_reg hC_ode
      fun s ↦ (h𝒞 s).const_mul (-c₃))
      |>.hasDerivAt_noetherFirstIntegral_eq_zero hsol hU hJ hV ht

/-- **Constancy of `noetherIntegralCase3`** along solutions on preconnected time sets. -/
theorem noetherIntegralCase3_eq_on
    {V : M → ℝ} {U : Set M} {ψ c₂ c₃ : ℝ} {Φ : M → ℝ} {𝒞 C : ℝ → ℝ}
    {q : ℝ → M} {J : Set ℝ} {t₁ t₂ : ℝ}
    (hΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦ_hom : IsHomotheticFieldWith I ψ (mgradient I Φ))
    (hV_cond : ∀ y ∈ U,
      inner ℝ (mgradient I Φ y) (mgradient I V y) + 2 * ψ * V y = c₂ * Φ y + c₃)
    (h𝒞 : ∀ s, HasDerivAt 𝒞 (C s) s) (hC_reg : ContDiff ℝ 2 C)
    (hC_ode : ∀ s, deriv (deriv C) s = -c₂ * C s)
    (hsol : IsAutonomousConservativeSolOn I V U q J)
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hconn : IsPreconnected J)
    (hV : ContMDiffOn I 𝓘(ℝ) 1 V U) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C t₁ (q t₁) (curveVelocityWithin I q J t₁) =
      noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C t₂ (q t₂) (curveVelocityWithin I q J t₂) :=
  hconn.eq_of_hasDerivWithinAt_zero
    (fun _ ht ↦ hasDerivWithinAt_noetherIntegralCase3_eq_zero hΦ_smooth hΦ_hom hV_cond
      h𝒞 hC_reg hC_ode hsol hU hJ hV ht) ht₁ ht₂

/-- **Global conservation of `noetherIntegralCase3` (`HasDerivAt` version).** -/
theorem hasDerivAt_noetherIntegralCase3_eq_zero
    {V : M → ℝ} {ψ c₂ c₃ : ℝ} {Φ : M → ℝ} {𝒞 C : ℝ → ℝ} {q : ℝ → M}
    (hΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦ_hom : IsHomotheticFieldWith I ψ (mgradient I Φ))
    (hV_cond : ∀ y : M,
      inner ℝ (mgradient I Φ y) (mgradient I V y) + 2 * ψ * V y = c₂ * Φ y + c₃)
    (h𝒞 : ∀ s, HasDerivAt 𝒞 (C s) s) (hC_reg : ContDiff ℝ 2 C)
    (hC_ode : ∀ s, deriv (deriv C) s = -c₂ * C s)
    (hsol : IsAutonomousConservativeSol I V q) (hV : ContMDiff I 𝓘(ℝ) 1 V) (t : ℝ) :
    HasDerivAt
      (fun s ↦ noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C s (q s) (curveVelocity I q s)) 0 t :=
  hasDerivAt_noetherIntegralCase3_eq_zero_on hΦ_smooth hΦ_hom (fun y _ ↦ hV_cond y)
    h𝒞 hC_reg hC_ode (isAutonomousConservativeSolOn_univ_iff.mpr hsol)
    isOpen_univ isOpen_univ hV.contMDiffOn (mem_univ t)

/-- **Global constancy of `noetherIntegralCase3`** along all-time solutions on `M`. -/
theorem noetherIntegralCase3_eq
    {V : M → ℝ} {ψ c₂ c₃ : ℝ} {Φ : M → ℝ} {𝒞 C : ℝ → ℝ} {q : ℝ → M}
    (hΦ_smooth : ContMDiff I 𝓘(ℝ) ∞ Φ) (hΦ_hom : IsHomotheticFieldWith I ψ (mgradient I Φ))
    (hV_cond : ∀ y : M,
      inner ℝ (mgradient I Φ y) (mgradient I V y) + 2 * ψ * V y = c₂ * Φ y + c₃)
    (h𝒞 : ∀ s, HasDerivAt 𝒞 (C s) s) (hC_reg : ContDiff ℝ 2 C)
    (hC_ode : ∀ s, deriv (deriv C) s = -c₂ * C s)
    (hsol : IsAutonomousConservativeSol I V q) (hV : ContMDiff I 𝓘(ℝ) 1 V) (t₁ t₂ : ℝ) :
    noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C t₁ (q t₁) (curveVelocity I q t₁) =
      noetherIntegralCase3 I V ψ Φ c₃ 𝒞 C t₂ (q t₂) (curveVelocity I q t₂) :=
  isPreconnected_univ.eq_of_hasDerivWithinAt_zero
    (fun s _ ↦ (hasDerivAt_noetherIntegralCase3_eq_zero hΦ_smooth hΦ_hom hV_cond
      h𝒞 hC_reg hC_ode hsol hV s).hasDerivWithinAt)
    (mem_univ t₁) (mem_univ t₂)

end TheoremOneCases

/-! ### 4. Curved-manifold non-vacuity benchmark on the unit 2-sphere `S²` -/

section SphereBenchmark

private local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp [finrank_euclideanSpace]⟩

/-- Every great-circle geodesic `TauCeti.sphereGreatCircle` on `S²` solves
`IsAutonomousConservativeSol` for zero potential. -/
theorem isAutonomousConservativeSol_sphereGreatCircle
    (p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpq : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) = 0) :
    IsAutonomousConservativeSol (𝓡 2) (fun _ ↦ (0 : ℝ)) (TauCeti.sphereGreatCircle p q hpq) := by
  have hgeo := TauCeti.isGeodesicCurve_sphereGreatCircle (n := 2) p q hpq
  rw [isGeodesicCurve_iff] at hgeo
  refine ⟨hgeo.1, fun t ↦ ?_⟩
  rw [hgeo.2 t, mgradient_const, Pi.zero_apply, neg_zero]

/-- Along any great-circle geodesic on `S²` with `V = 0`, the conserved Riemannian Hamiltonian
equals `1 / 2` for all `t`. -/
theorem riemannianHamiltonian_sphereGreatCircle
    (p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpq : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) = 0) (t : ℝ) :
    riemannianHamiltonian (𝓡 2) (fun _ ↦ (0 : ℝ)) (TauCeti.sphereGreatCircle p q hpq t)
      (curveVelocity (𝓡 2) (TauCeti.sphereGreatCircle p q hpq) t) = 1 / 2 := by
  rw [riemannianHamiltonian_apply, TauCeti.norm_curveVelocity_sphereGreatCircle]
  norm_num

/-- Curved-manifold non-vacuity witness on `S² ⊂ ℝ³`: a non-constant smooth trajectory solving
`IsAutonomousConservativeSol` with conserved positive Case 1 Noether integral `1 / 2`. -/
theorem exists_nonconstant_conservative_sol_sphereTwo :
    ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsAutonomousConservativeSol (𝓡 2) (fun _ ↦ (0 : ℝ)) γ ∧
      γ 0 ≠ γ (Real.pi / 2) ∧
      ∀ t : ℝ,
        noetherFirstIntegral (𝓡 2) (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          t (γ t) (curveVelocity (𝓡 2) γ t) = 1 / 2 := by
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hpq : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [PiLp.inner_apply]
    simp [p, q]
  refine ⟨TauCeti.sphereGreatCircle p q hpq,
    isAutonomousConservativeSol_sphereGreatCircle p q hpq, ?_, fun t ↦ ?_⟩
  · rw [TauCeti.sphereGreatCircle_zero, TauCeti.sphereGreatCircle_pi_div_two]
    intro h
    have h0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = (q : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (x : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [p, q] at h0
  · rw [noetherFirstIntegral_case1, riemannianHamiltonian_sphereGreatCircle]

end SphereBenchmark

end

end Papers.arxiv_2109_06276
