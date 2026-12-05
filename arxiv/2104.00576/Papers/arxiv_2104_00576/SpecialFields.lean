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

public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection
public import Papers.arxiv_2104_00576.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorField.ModelChart

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Killing and Conformal Vector Fields on Warped-Product Conformal Ricci Solitons

This module formalizes Section 3 of Dipen Ganguly, Nirabhra Basu, and Arindam Bhattacharyya,
*Characteristics of conformal Ricci soliton on warped product spaces* (`arXiv:2104.00576v1`),
analyzing conformal Ricci solitons on warped products `(B ×_f N, g_B + f² g_N)` under Killing and
conformal hypotheses on the soliton potential field `ξ = (ξ_B, ξ_F)`:

1. Lie-derivative characterizations of Killing (`𝓛_X g = 0`) and conformal vector fields
   (`𝓛_X g = ρ g` and `𝓛_X g = 2 ρ g`), together with the Einstein criterion
   `isEinstein_of_ricciTensor_eq_smul`.
2. Horizontal and vertical Killing-field Einstein criteria, including the repaired horizontal
   Killing theorem (`ξ_B(f) = 0`) and an explicit warped-product counterexample
   `ℝ ×_{exp(exp(-t))} ℝ²` demonstrating why `ξ_B(f) = 0` cannot be omitted.
3. Conformal gradient Ricci soliton reduction for the base when `ξ_B` is Killing, repaired for
   the logarithmic Hessian remainder `2 (dim F) f⁻² df ⊗ df`, together with its constant-warping
   special case and hyperbolic counterexample.
4. Simultaneous Killing and conformal vector fields on the base and fiber, the general Einstein
   characterization for conformal soliton fields (`Ric = (μ / 2 - ρ) g ↔ 𝓛_ξ g = 2 ρ g`), and the
   converse warped-product soliton construction from a harmonic-Hessian warping function of
   constant gradient norm, witnessed on `(0, ∞) ×_t ℝ`.

## Main declarations

- `Papers.arxiv_2104_00576.isKillingField_iff_lieDerivMetric`,
  `Papers.arxiv_2104_00576.isConformalKillingFieldWith_half_iff`,
  `Papers.arxiv_2104_00576.isConformalKillingFieldWith_iff_two_mul`,
  `Papers.arxiv_2104_00576.isEinstein_of_ricciTensor_eq_smul`.
- `Papers.arxiv_2104_00576.prop_3_1_base_repaired`,
  `Papers.arxiv_2104_00576.prop_3_1_base_counterexample`,
  `Papers.arxiv_2104_00576.prop_3_1_fiber`.
- `Papers.arxiv_2104_00576.theorem_3_1_repaired`,
  `Papers.arxiv_2104_00576.theorem_3_1_of_const`,
  `Papers.arxiv_2104_00576.theorem_3_1_counterexample`.
- `Papers.arxiv_2104_00576.theorem_3_2`,
  `Papers.arxiv_2104_00576.prop_3_2`,
  `Papers.arxiv_2104_00576.prop_3_2_einstein`,
  `Papers.arxiv_2104_00576.theorem_3_3`,
  `Papers.arxiv_2104_00576.theorem_3_4`,
  `Papers.arxiv_2104_00576.theorem_3_4_witness`.

## Source correspondence

- Definition 3.1: `isKillingField_iff_lieDerivMetric`,
  `isConformalKillingFieldWith_half_iff`, `isConformalKillingFieldWith_iff_two_mul`.
- Proposition 3.1: `prop_3_1_base_repaired`, `prop_3_1_base_counterexample`, `prop_3_1_fiber`.
- Theorem 3.1: `theorem_3_1_repaired`, `theorem_3_1_of_const`, `theorem_3_1_counterexample`.
- Theorem 3.2: `theorem_3_2`.
- Proposition 3.2: `prop_3_2`, `prop_3_2_einstein`.
- Theorem 3.3: `theorem_3_3`.
- Theorem 3.4: `theorem_3_4`, `theorem_3_4_witness`.

## Formalization Notes

- Proposition 3.1(1) omits the hypothesis `ξ_B(f) = 0`: `𝓛^B_{ξ_B} g_B = 0` alone leaves the
  vertical Lie derivative term `2 f ξ_B(f) g_F` nonzero; see `prop_3_1_base_counterexample` and
  `prop_3_1_base_repaired`.
- Theorem 3.1 inherits the logarithmic Hessian remainder `-2 n f⁻² df ⊗ df` when replacing
  `-(2 n / f) Hess f` by `2 Hess(-n ln f)`; see `theorem_3_1_counterexample` and
  `theorem_3_1_repaired`.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_00576

/-! ### 1. Killing and Conformal Vector Field Bridges and Einstein Criterion -/

section BridgesAndEinstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise metric Lie-derivative characterization of a Killing vector field: `X` is Killing
if and only if it is smooth and `(𝓛_X g)_x(u, v) = 0` everywhere. -/
theorem isKillingField_iff_lieDerivMetric
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : Π x : M, TangentSpace I x} :
    TauCeti.Manifold.IsKillingField I X ↔
      CMDiff ∞ (T% X) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I X x u v = 0 := by
  rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h x u v ↦ ?_, fun h x ↦ ?_⟩
  · rw [h x]; simp
  · ext u v; exact h x u v

/-- Metric Lie-derivative characterization of a conformal vector field with raw factor `ρ`:
`IsConformalKillingFieldWith I (fun x ↦ ρ x / 2) X` holds if and only if `X` is smooth and
`(𝓛_X g)_x(u, v) = ρ(x) ⟪u, v⟫` everywhere. -/
theorem isConformalKillingFieldWith_half_iff
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ρ : M → ℝ} {X : Π x : M, TangentSpace I x} :
    TauCeti.Manifold.IsConformalKillingFieldWith I (fun x ↦ ρ x / 2) X ↔
      CMDiff ∞ (T% X) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I X x u v = ρ x * inner ℝ u v := by
  rw [TauCeti.Manifold.isConformalKillingFieldWith_iff_lieDerivMetric_eq]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  have h2 : 2 * (ρ x / 2) = ρ x := by ring
  rw [h2]

/-- Metric Lie-derivative characterization of a conformal vector field with factor `2 ρ`:
`IsConformalKillingFieldWith I ρ X` holds if and only if `X` is smooth and
`(𝓛_X g)_x(u, v) = 2 ρ(x) ⟪u, v⟫` everywhere. -/
theorem isConformalKillingFieldWith_iff_two_mul
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ρ : M → ℝ} {X : Π x : M, TangentSpace I x} :
    TauCeti.Manifold.IsConformalKillingFieldWith I ρ X ↔
      CMDiff ∞ (T% X) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I X x u v = 2 * ρ x * inner ℝ u v :=
  TauCeti.Manifold.isConformalKillingFieldWith_iff_lieDerivMetric_eq

/-- A smooth connection whose Ricci tensor is pointwise proportional to the Riemannian metric,
`Ric_x(u, v) = a(x) ⟪u, v⟫`, is Einstein in all dimensions including zero. -/
theorem isEinstein_of_ricciTensor_eq_smul
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] {a : M → ℝ}
    (h : ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = a x * inner ℝ u v) :
    cov.IsEinstein := by
  rw [CovariantDerivative.isEinstein_iff]
  intro x
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (TangentSpace I x)) with h0 | hpos
  · rw [CovariantDerivative.isEinsteinAt_iff]
    have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp h0
    ext u v
    simp [Subsingleton.elim u 0]
  · rw [cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul x hpos]
    refine ⟨a x, ?_⟩
    ext u v
    simpa [LinearMap.smul_apply, innerₗ_apply_apply] using h x u v

end BridgesAndEinstein

/-! ### 2. Killing Fields on Warped Products and Einstein Criteria -/

section KillingFields

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [T2Space B] [IsManifold I ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : B ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  {f : B → ℝ}

/-- **Both-lifts Killing Einstein theorem**: if `(B ×_f N, g, μ, (ξ_B, ξ_F))` is a conformal
Ricci soliton on a warped product where `ξ_B` is Killing on `B`, `ξ_F` is Killing on `N`, and
`df(ξ_B) = 0`, then `Ric = (μ / 2) g` and `(B ×_f N, g)` is Einstein. -/
theorem theorem_3_2
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (hB : TauCeti.Manifold.IsKillingField I ξ_B)
    (hF : TauCeti.Manifold.IsKillingField J ξ_F)
    (hξf : ∀ x : B, mvfderiv I f x (ξ_B x) = 0) :
    (∀ (p : B × N) (u v : TangentSpace (I.prod J) p),
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p u v =
        (μ p / 2) * inner ℝ u v) ∧
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).IsEinstein := by
  have hB_lie := (isKillingField_iff_lieDerivMetric.mp hB).2
  have hF_lie := (isKillingField_iff_lieDerivMetric.mp hF).2
  have hric : ∀ (p : B × N) (u v : TangentSpace (I.prod J) p),
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p u v =
        (μ p / 2) * inner ℝ u v := by
    intro p u v
    have hlie : TauCeti.Manifold.lieDerivMetric (I.prod J)
        (TauCeti.Manifold.prodVectorField ξ_B ξ_F) p u v = 0 := by
      rw [warped_lieDerivMetric_prodVectorField I h ((hf p.1).mdifferentiableAt (by simp))
        ((hB.contMDiff p.1).mdifferentiableAt (by simp))
        ((hF.contMDiff p.2).mdifferentiableAt (by simp)),
        hB_lie, hF_lie, hξf]
      ring
    have heq := hsol.soliton_eq p u v
    rw [hlie, zero_add] at heq
    linarith
  exact ⟨hric, isEinstein_of_ricciTensor_eq_smul hric⟩

/-- **Repaired horizontal Killing Einstein criterion**: if `(B ×_f N, g, μ, (ξ_B, 0))` is a
conformal Ricci soliton on a warped product where `ξ_B` is Killing on `B` and preserves the
warping function (`df(ξ_B) = 0`), then `Ric = (μ / 2) g` and `(B ×_f N, g)` is Einstein. -/
theorem prop_3_1_base_repaired
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ξ_B : Π x : B, TangentSpace I x} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B (0 : Π y : N, TangentSpace J y)) μ)
    (hkill : TauCeti.Manifold.IsKillingField I ξ_B)
    (hξf : ∀ x : B, mvfderiv I f x (ξ_B x) = 0) :
    (∀ (p : B × N) (u v : TangentSpace (I.prod J) p),
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p u v =
        (μ p / 2) * inner ℝ u v) ∧
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).IsEinstein :=
  theorem_3_2 I h hf hsol hkill TauCeti.Manifold.isKillingField_zero hξf

/-- **Vertical Killing Einstein criterion**: if `(B ×_f N, g, μ, (0, ξ_F))` is a conformal Ricci
soliton on a warped product where `ξ_F` is Killing on `N`, then `Ric = (μ / 2) g` and
`(B ×_f N, g)` is Einstein. -/
theorem prop_3_1_fiber
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField (0 : Π x : B, TangentSpace I x) ξ_F) μ)
    (hkill : TauCeti.Manifold.IsKillingField J ξ_F) :
    (∀ (p : B × N) (u v : TangentSpace (I.prod J) p),
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p u v =
        (μ p / 2) * inner ℝ u v) ∧
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).IsEinstein :=
  theorem_3_2 I h hf hsol TauCeti.Manifold.isKillingField_zero hkill fun x ↦ by
    simp only [Pi.zero_apply, map_zero]

/-- **Repaired base conformal gradient soliton reduction under a base Killing field**: if
`(B ×_f N, g, μ, (ξ_B, ξ_F))` is a conformal Ricci soliton with `f > 0` and `ξ_B` Killing on `B`,
then at any fixed `y₀ : N` the base satisfies
`2 Hess^B(-n ln f) + 2 Ric^B = μ(·, y₀) g_B + 2 n f⁻² df ⊗ df`. -/
theorem theorem_3_1_repaired
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x : B, 0 < f x) {ξ_B : Π x : B, TangentSpace I x}
    {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (hkill : TauCeti.Manifold.IsKillingField I ξ_B) (y₀ : N) (x : B) (u v : TangentSpace I x) :
    2 * TauCeti.Manifold.hessian I
        (fun z ↦ -(Module.finrank ℝ F : ℝ) * Real.log (f z)) x u v +
      2 * (CovariantDerivative.leviCivitaConnection I B).ricciTensor x u v =
      μ (x, y₀) * inner ℝ u v +
        2 * (Module.finrank ℝ F : ℝ) / f x ^ 2 * mvfderiv I f x u * mvfderiv I f x v := by
  have hbase := theorem_2_1_base_repaired I h hf hf_pos hsol y₀ x u v
  rw [lieDerivMetric_sub_n_mgradient_log (Module.finrank ℝ F : ℝ) hkill.contMDiff hf hf_pos x u v,
    (isKillingField_iff_lieDerivMetric.mp hkill).2 x u v] at hbase
  have hlog : ContMDiff I 𝓘(ℝ) 2 (fun z ↦ Real.log (f z)) := fun z ↦
    ((Real.contDiffAt_log.mpr (hf_pos z).ne').contMDiffAt.comp z (hf z)).of_le (by simp)
  have hsmul : TauCeti.Manifold.hessian I
      (fun z ↦ -(Module.finrank ℝ F : ℝ) * Real.log (f z)) x u v =
      -(Module.finrank ℝ F : ℝ) *
        TauCeti.Manifold.hessian I (fun z ↦ Real.log (f z)) x u v := by
    change TauCeti.Manifold.hessian I
      ((-(Module.finrank ℝ F : ℝ)) • fun z ↦ Real.log (f z)) x u v = _
    exact TauCeti.Manifold.hessian_smul I (-(Module.finrank ℝ F : ℝ)) hlog x u v
  rw [hsmul, hessian_log ((hf x).of_le (by simp)) (hf_pos x) u v]
  have hfx0 : f x ≠ 0 := (hf_pos x).ne'
  field_simp [hfx0] at hbase ⊢
  linarith

/-- When the warping function `f` is constant, the base manifold genuinely inherits a conformal
gradient Ricci soliton with potential `-n ln f` whenever `ξ_B` is Killing on `B`. -/
theorem theorem_3_1_of_const
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {c : ℝ} (hc : 0 < c)
    (hf_const : f = fun _ ↦ c) {ξ_B : Π x : B, TangentSpace I x}
    {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (hkill : TauCeti.Manifold.IsKillingField I ξ_B) (y₀ : N) :
    IsConformalGradientRicciSolitonWithFactor I
      (fun z ↦ -(Module.finrank ℝ F : ℝ) * Real.log (f z)) (fun x ↦ μ (x, y₀)) := by
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hf_const ▸ contMDiff_const
  have hf_pos : ∀ x : B, 0 < f x := fun x ↦ by simp [hf_const, hc]
  have hlog : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ Real.log (f z)) := fun z ↦
    (Real.contDiffAt_log.mpr (hf_pos z).ne').contMDiffAt.comp z (hf z)
  refine ⟨contMDiff_const.mul hlog, fun x u v ↦ ?_⟩
  have hrep := theorem_3_1_repaired I h hf hf_pos hsol hkill y₀ x u v
  have hdf : mvfderiv I f x u = 0 := by rw [hf_const, mvfderiv_const, zero_apply]
  rw [hdf, mul_zero, zero_mul, add_zero] at hrep
  exact hrep

end KillingFields

/-! ### 3. Counterexamples to the Unguarded Horizontal Killing and Base Gradient Statements -/

section Counterexamples

/-- **Counterexample to the unguarded horizontal Killing criterion**: on
`M = ℝ ×_f ℝ²` with `f(t) = exp(exp(-t))`, `ξ_B = ∂_t` is Killing on `(ℝ, dt²)` and
`(M, g, μ, (ξ_B, 0))` is a conformal Ricci soliton with `μ(t, y) = -4 (e^{-t} + e^{-2t})`,
yet `(M, g)` is not Einstein (horizontal Ricci eigenvalue `-2(e^{-t} + e^{-2t})` differs from
vertical Ricci eigenvalue `-(e^{-t} + 2 e^{-2t})`). -/
theorem prop_3_1_base_counterexample :
    let f : ℝ → ℝ := fun t ↦ Real.exp (Real.exp (-t))
    let gW : Bundle.ContMDiffRiemannianMetric
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p) :=
      ((riemannianMetricVectorSpace ℝ).ofLE le_top).warpedProdTangentSpace
        f ((Real.contDiff_exp (n := ∞)).comp
          ((Real.contDiff_exp (n := ∞)).comp (contDiff_neg (n := ∞)))).contMDiff
        (fun _ ↦ Real.exp_ne_zero _)
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE le_top)
    let _ : RiemannianBundle (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      ⟨gW.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      Bundle.instIsContMDiffRiemannianBundle gW
    let ξ_B : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := TauCeti.constVectorField (1 : ℝ)
    let μ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ -4 * (Real.exp (-p.1) + Real.exp (-2 * p.1))
    TauCeti.Manifold.IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) f ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ) ξ_B ∧
      IsConformalRicciSolitonWithFactor
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (TauCeti.Manifold.prodVectorField ξ_B
          (0 : Π y : EuclideanSpace ℝ (Fin 2),
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
        μ ∧
      ¬ (CovariantDerivative.leviCivitaConnection
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (ℝ × EuclideanSpace ℝ (Fin 2))).IsEinstein := by
  intro f gW _ _ ξ_B μ
  have hw : TauCeti.Manifold.IsWarpedProduct 𝓘(ℝ, ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) f := by
    refine TauCeti.Manifold.isWarpedProduct_of_eq (fun t ↦ Real.exp_ne_zero _) ?_
    change gW.toRiemannianMetric = _
    rw [Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_toRiemannianMetric,
      Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE,
      Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]
    rfl
  have hf_cd : ContDiff ℝ ∞ f :=
    Real.contDiff_exp.comp (Real.contDiff_exp.comp contDiff_neg)
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f := hf_cd.contMDiff
  have hξ_eq : ξ_B = fun t : ℝ ↦ (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
    funext t
    change TauCeti.constVectorField (1 : ℝ) t = (1 : ℝ)
    rw [TauCeti.constVectorField_apply]
    rfl
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ) ξ_B := by
    rw [isKillingField_iff_lieDerivMetric]
    refine ⟨TauCeti.contMDiff_constVectorField (1 : ℝ), fun t u v ↦ ?_⟩
    have hc : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ ξ_B t = 0 := by
      rw [hξ_eq]
      exact TauCeti.Manifold.leviCivitaConnection_const_model_space (1 : ℝ) t
    rw [TauCeti.Manifold.lieDerivMetric_apply, hc]
    simp
  have hderiv1 : ∀ t : ℝ, deriv f t = -Real.exp (-t) * f t := by
    intro t
    have hd : HasDerivAt f (-Real.exp (-t) * f t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_neg t).exp
      simpa [f, mul_comm, mul_assoc] using h1.exp
    exact hd.deriv
  have hderiv2 : ∀ t : ℝ, deriv (deriv f) t = (Real.exp (-t) + Real.exp (-2 * t)) * f t := by
    intro t
    have hfn : deriv f = fun s ↦ -Real.exp (-s) * f s := funext hderiv1
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      have h1' := ((hasDerivAt_neg t).exp).neg
      simpa [Pi.neg_def] using h1'
    have h2 : HasDerivAt f (-Real.exp (-t) * f t) t := by
      simpa [f, mul_comm, mul_assoc] using ((hasDerivAt_neg t).exp).exp
    have hd : deriv (fun s ↦ -Real.exp (-s) * f s) t =
        Real.exp (-t) * f t + -Real.exp (-t) * (-Real.exp (-t) * f t) :=
      (h1.mul h2).deriv
    rw [hfn, hd]
    have hexp2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination f t * hexp2
  have hlap : ∀ t : ℝ,
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, ℝ) f t =
        (Real.exp (-t) + Real.exp (-2 * t)) * f t := by
    intro t
    rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian (hf_cd.of_le (by simp)) t]
    simp [iteratedDeriv_succ, hderiv2]
  have hhess : ∀ (t : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) t),
      TauCeti.Manifold.hessian 𝓘(ℝ, ℝ) f t u v =
        (Real.exp (-t) + Real.exp (-2 * t)) * f t * inner ℝ u v := by
    intro t u v
    rw [TauCeti.Manifold.hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one
      (Module.finrank_self ℝ), hlap]
  have hgrad_sq : ∀ t : ℝ,
      ‖TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t‖ ^ 2 = Real.exp (-2 * t) * f t ^ 2 := by
    intro t
    have hgrad : gradient f t = deriv f t := by
      rw [gradient_eq_deriv]; exact conj_trivial (deriv f t)
    have hg : NormedSpace.fromTangentSpace t (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t) =
        deriv f t := by
      change TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t = (deriv f t : ℝ)
      rw [TauCeti.Manifold.mgradient_eq_gradient, hgrad]
    rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_vectorSpace, hg,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hderiv1]
    have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    linear_combination f t ^ 2 * hexp2
  have hmvf : ∀ t : ℝ, mvfderiv 𝓘(ℝ, ℝ) f t (ξ_B t) = -Real.exp (-t) * f t := by
    intro t
    rw [hξ_eq, mvfderiv_eq_fderiv]
    change deriv f t = -Real.exp (-t) * f t
    exact hderiv1 t
  have hric : ∀ (p : ℝ × EuclideanSpace ℝ (Fin 2))
      (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p),
      (CovariantDerivative.leviCivitaConnection
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (ℝ × EuclideanSpace ℝ (Fin 2))).ricciTensor p u v =
        -2 * (Real.exp (-p.1) + Real.exp (-2 * p.1)) *
            inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
              (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 -
          (Real.exp (-p.1) + 2 * Real.exp (-2 * p.1)) * f p.1 ^ 2 *
            inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
              (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 := by
    intro p u v
    rw [warped_ricciTensor_eq_tilde _ hw hf p u v,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space p.1,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space p.2,
      hhess, warpedRicciAux_def, hlap, hgrad_sq, finrank_euclideanSpace_fin]
    simp only [LinearMap.zero_apply, zero_sub, add_zero]
    have hf0 : f p.1 ≠ 0 := Real.exp_ne_zero _
    field_simp [hf0]
    ring
  have hsol : IsConformalRicciSolitonWithFactor
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (TauCeti.Manifold.prodVectorField ξ_B
        (0 : Π y : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
      μ := by
    refine ⟨TauCeti.Manifold.contMDiff_prodVectorField hkill.contMDiff
      (contMDiff_zeroSection ℝ _), fun p u v ↦ ?_⟩
    have h0N : MDiffAt (T% (0 : Π y : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)) p.2 :=
      (contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero
    rw [warped_lieDerivMetric_prodVectorField _ hw ((hf p.1).mdifferentiableAt (by simp))
        ((hkill.contMDiff p.1).mdifferentiableAt (by simp)) h0N,
      (isKillingField_iff_lieDerivMetric.mp hkill).2, TauCeti.Manifold.lieDerivMetric_zero,
      hmvf, hric, hw.inner_eq]
    simp [μ]
    ring
  refine ⟨hw, hkill, hsol, fun hEin ↦ ?_⟩
  let p₀ : ℝ × EuclideanSpace ℝ (Fin 2) := (0, 0)
  have hpos : 1 ≤ Module.finrank ℝ (TangentSpace
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p₀) := by
    change 1 ≤ Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2))
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨lam, hlam⟩ := ((CovariantDerivative.leviCivitaConnection
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (ℝ × EuclideanSpace ℝ (Fin 2))).isEinsteinAt_iff_exists_ricciTensor_eq_smul p₀ hpos).mp
    (hEin.isEinsteinAt p₀)
  let uH := (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ))
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p₀).symm
    ((1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)), 0)
  let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 2))).symm
      (EuclideanSpace.single 0 (1 : ℝ))
  let uV := (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ))
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p₀).symm (0, e₀)
  have hH := congrArg (fun B ↦ B uH uH) hlam
  have hV := congrArg (fun B ↦ B uV uV) hlam
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, hw.inner_eq, hric] at hH hV
  simp only [uH, uV, ContinuousLinearEquiv.apply_symm_apply, p₀, neg_zero, mul_zero,
    Real.exp_zero, inner_zero_left, mul_zero, add_zero, zero_add, sub_zero, smul_eq_mul] at hH hV
  have hin1 : inner ℝ (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = 1 := by
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change inner ℝ (1 : ℝ) (1 : ℝ) = 1
    simp
  have hin2 : inner ℝ e₀ e₀ = 1 := by
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    simp only [e₀, ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq,
      PiLp.norm_single, norm_one, one_pow]
  rw [hin1] at hH
  rw [hin2] at hV
  have hlam4 : lam = -4 := by linarith
  have hf2 : f 0 ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_ne_zero _)
  have hlam3 : lam = -3 := mul_right_cancel₀ hf2 (by linarith)
  linarith

/-- **Counterexample to the unguarded base gradient reduction under a base Killing field**:
on `M = ℝ ×_{exp} ℝ²` (`horosphericalWarpedMetric 2`), `ξ_B = 0` is Killing on `ℝ` and
`(M, g, -4, (0, 0))` is a conformal Ricci soliton, yet `-2 ln(exp t) = -2 t` does not satisfy the
conformal gradient Ricci soliton equation with factor `-4` on `(ℝ, dt²)` (`0 ≠ -4`). -/
theorem theorem_3_1_counterexample :
    let _ : RiemannianBundle (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      ⟨(TauCeti.Manifold.horosphericalWarpedMetric 2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.Manifold.horosphericalWarpedMetric 2)
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ) (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t) ∧
      IsConformalRicciSolitonWithFactor
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (TauCeti.Manifold.prodVectorField
          (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t)
          (0 : Π y : EuclideanSpace ℝ (Fin 2),
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y))
        (fun _ ↦ (-4 : ℝ)) ∧
      ¬ IsConformalGradientRicciSolitonWithFactor 𝓘(ℝ, ℝ)
          (fun t : ℝ ↦ -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
            Real.log (Real.exp t))
          (fun _ : ℝ ↦ (-4 : ℝ)) := by
  intro _ _
  obtain ⟨hsol, _⟩ := theorem_2_1_counterexample
  obtain ⟨_, hnot⟩ := theorem_2_2_base_counterexample
  refine ⟨TauCeti.Manifold.isKillingField_zero, hsol, fun hbase ↦ hnot ?_⟩
  have hfun : (fun t : ℝ ↦ 0 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
      Real.log (Real.exp t)) =
      fun t : ℝ ↦ -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
        Real.log (Real.exp t) := by
    funext t; ring
  rw [hfun]
  exact hbase

end Counterexamples

/-! ### 4. Conformal Vector Fields on Warped Products -/

section ConformalFields

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Conformal characterization of Einstein conformal Ricci solitons**: on a Riemannian
manifold `(M, g)` admitting a conformal Ricci soliton `(M, g, μ, ξ)`, the Ricci tensor equals
`(μ / 2 - ρ) g` if and only if `ξ` is conformal Killing with factor `2 ρ` (`𝓛_ξ g = 2 ρ g`). -/
theorem prop_3_2 {ξ : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor I ξ μ) (ρ : M → ℝ) :
    (∀ (x : M) (u v : TangentSpace I x),
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
        (μ x / 2 - ρ x) * inner ℝ u v) ↔
      TauCeti.Manifold.IsConformalKillingFieldWith I ρ ξ := by
  rw [isConformalKillingFieldWith_iff_two_mul]
  constructor
  · intro hric
    refine ⟨hsol.contMDiff, fun x u v ↦ ?_⟩
    have hs := hsol.soliton_eq x u v
    have hr := hric x u v
    linarith
  · intro hconf x u v
    have hs := hsol.soliton_eq x u v
    have hl := hconf.2 x u v
    linarith

/-- If `(M, g, μ, ξ)` is a conformal Ricci soliton and `ξ` is conformal Killing with factor
`2 ρ`, then `(M, g)` is Einstein. -/
theorem prop_3_2_einstein {ξ : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor I ξ μ) {ρ : M → ℝ}
    (hconf : TauCeti.Manifold.IsConformalKillingFieldWith I ρ ξ) :
    (CovariantDerivative.leviCivitaConnection I M).IsEinstein :=
  isEinstein_of_ricciTensor_eq_smul ((prop_3_2 hsol ρ).mpr hconf)

end ConformalFields

section WarpedConformalFields

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [T2Space B] [IsManifold I ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : B ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  {f : B → ℝ}

/-- **Warped-product conformal field from base and fiber conformal components**: if `ξ_B` and
`ξ_F` are conformal Killing with factors `2 ρ_B` and `2 ρ_F` and
`ρ_B(x) = ρ_F(y) + ξ_B(ln f)(x)`, then `(ξ_B, ξ_F)` is conformal Killing on `(B ×_f N, g)` with
factor `2 ρ_B ∘ Prod.fst`. -/
theorem warped_isConformalKillingFieldWith_prodVectorField
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x : B, 0 < f x) {ξ_B : Π x : B, TangentSpace I x}
    {ξ_F : Π y : N, TangentSpace J y} {ρ_B : B → ℝ} {ρ_F : N → ℝ}
    (hB : TauCeti.Manifold.IsConformalKillingFieldWith I ρ_B ξ_B)
    (hF : TauCeti.Manifold.IsConformalKillingFieldWith J ρ_F ξ_F)
    (hrel : ∀ p : B × N, ρ_B p.1 = ρ_F p.2 + mvfderiv I (Real.log ∘ f) p.1 (ξ_B p.1)) :
    TauCeti.Manifold.IsConformalKillingFieldWith (I.prod J) (fun p : B × N ↦ ρ_B p.1)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) := by
  rw [isConformalKillingFieldWith_iff_two_mul]
  refine ⟨TauCeti.Manifold.contMDiff_prodVectorField hB.contMDiff hF.contMDiff, fun p u v ↦ ?_⟩
  have hB_lie := (isConformalKillingFieldWith_iff_two_mul.mp hB).2 p.1
  have hF_lie := (isConformalKillingFieldWith_iff_two_mul.mp hF).2 p.2
  have hlog_deriv : mvfderiv I (Real.log ∘ f) p.1 (ξ_B p.1) =
      (f p.1)⁻¹ * mvfderiv I f p.1 (ξ_B p.1) := by
    rw [TauCeti.mvfderiv_scalar_comp ((hf p.1).mdifferentiableAt (by simp))
        (Real.differentiableAt_log (hf_pos p.1).ne'),
      smul_apply, smul_eq_mul, Real.deriv_log]
  have hrel' := hrel p
  rw [hlog_deriv] at hrel'
  have hfx0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
  have hmix : f p.1 ^ 2 * ρ_F p.2 + f p.1 * mvfderiv I f p.1 (ξ_B p.1) =
      ρ_B p.1 * f p.1 ^ 2 := by
    have hmul := congrArg (fun r : ℝ ↦ f p.1 ^ 2 * r) hrel'
    field_simp [hfx0] at hmul ⊢
    linarith
  rw [warped_lieDerivMetric_prodVectorField I h ((hf p.1).mdifferentiableAt (by simp))
      ((hB.contMDiff p.1).mdifferentiableAt (by simp))
      ((hF.contMDiff p.2).mdifferentiableAt (by simp)),
    hB_lie, hF_lie, h.inner_eq]
  linear_combination 2 * inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
    (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 * hmix

/-- **Einstein criterion for warped-product conformal components**: if `(B ×_f N, g, μ, (ξ_B, ξ_F))`
is a conformal Ricci soliton with `f > 0`, `ξ_B` and `ξ_F` conformal with factors `2 ρ_B` and
`2 ρ_F`, and `ρ_B = ρ_F + ξ_B(ln f)`, then `Ric = (μ / 2 - ρ_B ∘ fst) g` and `(B ×_f N, g)` is
Einstein. -/
theorem theorem_3_3
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x : B, 0 < f x) {ξ_B : Π x : B, TangentSpace I x}
    {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ} {ρ_B : B → ℝ} {ρ_F : N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (hB : TauCeti.Manifold.IsConformalKillingFieldWith I ρ_B ξ_B)
    (hF : TauCeti.Manifold.IsConformalKillingFieldWith J ρ_F ξ_F)
    (hrel : ∀ p : B × N, ρ_B p.1 = ρ_F p.2 + mvfderiv I (Real.log ∘ f) p.1 (ξ_B p.1)) :
    (∀ (p : B × N) (u v : TangentSpace (I.prod J) p),
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor p u v =
        (μ p / 2 - ρ_B p.1) * inner ℝ u v) ∧
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).IsEinstein := by
  have hconf := warped_isConformalKillingFieldWith_prodVectorField I h hf hf_pos hB hF hrel
  exact ⟨(prop_3_2 hsol (fun p ↦ ρ_B p.1)).mpr hconf, prop_3_2_einstein hsol hconf⟩

/-- **Warped-product conformal Ricci soliton construction**: if `(B, g_B, μ, ξ_B)` is a conformal
Ricci soliton, `(N, g_N)` is Einstein with constant `β`, `ξ_F` is conformal Killing on `N` with
factor `2 ρ`, `Hess^B f = 0`, `‖∇^B f‖² = k²`, and
`(2 ρ - μ) f² + 2 f ξ_B(f) + 2 β + 2 (1 - dim F) k² = 0`, then `(B ×_f N, g, μ ∘ fst, (ξ_B, ξ_F))`
is a conformal Ricci soliton. -/
theorem theorem_3_4
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y}
    {μ : B → ℝ} {β : ℝ} {ρ : N → ℝ} {k : ℝ}
    (hB_sol : IsConformalRicciSolitonWithFactor I ξ_B μ)
    (hF_ein : (CovariantDerivative.leviCivitaConnection J N).IsEinsteinWith β)
    (hF_conf : TauCeti.Manifold.IsConformalKillingFieldWith J ρ ξ_F)
    (hHess : ∀ (x : B) (u v : TangentSpace I x), TauCeti.Manifold.hessian I f x u v = 0)
    (hk : ∀ x : B, ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 = k ^ 2)
    (hquad : ∀ p : B × N,
      (2 * ρ p.2 - μ p.1) * f p.1 ^ 2 + 2 * f p.1 * mvfderiv I f p.1 (ξ_B p.1) +
        2 * β + 2 * (1 - (Module.finrank ℝ F : ℝ)) * k ^ 2 = 0) :
    IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) (fun p ↦ μ p.1) := by
  refine ⟨TauCeti.Manifold.contMDiff_prodVectorField hB_sol.contMDiff hF_conf.contMDiff,
    fun p u v ↦ ?_⟩
  have hlap : TauCeti.Manifold.laplaceBeltrami I f p.1 = 0 := by
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I f p.1
      (stdOrthonormalBasis ℝ (TangentSpace I p.1))]
    simp [hHess]
  have htilde : warpedRicciAux I F f p.1 = ((Module.finrank ℝ F : ℝ) - 1) * k ^ 2 := by
    rw [warpedRicciAux_def, hlap, hk]
    ring
  have hF_lie := (isConformalKillingFieldWith_iff_two_mul.mp hF_conf).2 p.2
  have hB_eq := hB_sol.soliton_eq p.1
    (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
    (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
  have hF_eq := (CovariantDerivative.isEinsteinWith_iff _ β).mp hF_ein p.2
    (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
    (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
  rw [warped_lieDerivMetric_prodVectorField I h ((hf p.1).mdifferentiableAt (by simp))
      ((hB_sol.contMDiff p.1).mdifferentiableAt (by simp))
      ((hF_conf.contMDiff p.2).mdifferentiableAt (by simp)),
    warped_ricciTensor_eq_tilde I h hf p u v, h.inner_eq, hF_lie, hF_eq, hHess, htilde]
  have hq := hquad p
  have hq' :
      f p.1 ^ 2 * (2 * ρ p.2) + 2 * f p.1 * mvfderiv I f p.1 (ξ_B p.1) +
        2 * β - 2 * (((Module.finrank ℝ F : ℝ) - 1) * k ^ 2) = μ p.1 * f p.1 ^ 2 := by
    linarith
  have hbase_part :
      TauCeti.Manifold.lieDerivMetric I ξ_B p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 +
        2 * (CovariantDerivative.leviCivitaConnection I B).ricciTensor p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 =
        μ p.1 * inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 := hB_eq
  linear_combination hbase_part +
    inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
      (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 * hq'

end WarpedConformalFields

/-! ### 5. Non-Constant Warping Witness on `(0, ∞) ×_t ℝ` -/

section Theorem34Witness

open scoped TauCeti

/-- **Non-vacuous witness with non-constant warping**: on `B = (0, ∞)` (equipped with the
restricted Euclidean metric) and `N = ℝ` with non-constant warping function `f(t) = t`,
`ξ_B = t ∂_t`, `μ = 2`, `ξ_F = 0`, `ρ = 0`, `β = 0`, `k = 1`, every hypothesis of the
warped-product conformal Ricci soliton construction is jointly satisfied, yielding a conformal
Ricci soliton on `(0, ∞) ×_t ℝ`. -/
theorem theorem_3_4_witness :
    let B : TopologicalSpace.Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩
    let f : B → ℝ := Subtype.val
    let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f := contMDiff_subtype_val
    let gB : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ
        (fun t : B ↦ TangentSpace 𝓘(ℝ, ℝ) t) :=
      ((riemannianMetricVectorSpace ℝ).ofLE le_top).restrictOpenTangentSpace B
    let gW : Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (ℝ × ℝ)
        (fun q : B × ℝ ↦ TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q) :=
      gB.warpedProdTangentSpace f hf (fun t ↦ t.2.ne')
        ((riemannianMetricVectorSpace ℝ).ofLE le_top)
    let _ : RiemannianBundle (fun q : B × ℝ ↦ TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q) :=
      ⟨gW.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (ℝ × ℝ)
        (fun q : B × ℝ ↦ TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q) :=
      Bundle.instIsContMDiffRiemannianBundle gW
    let ξ_B : Π t : B, TangentSpace 𝓘(ℝ, ℝ) t :=
      fun t ↦ f t • TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t
    let μ : B → ℝ := fun _ ↦ 2
    let ξ_F : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y := 0
    let ρ : ℝ → ℝ := fun _ ↦ 0
    (∃ t₁ t₂ : B, f t₁ ≠ f t₂) ∧
      (∀ t : B, 0 < f t) ∧
      TauCeti.Manifold.IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ f ∧
      IsConformalRicciSolitonWithFactor 𝓘(ℝ, ℝ) ξ_B μ ∧
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).IsEinsteinWith (0 : ℝ) ∧
      TauCeti.Manifold.IsConformalKillingFieldWith 𝓘(ℝ, ℝ) ρ ξ_F ∧
      (∀ (t : B) (u v : TangentSpace 𝓘(ℝ, ℝ) t),
        TauCeti.Manifold.hessian 𝓘(ℝ, ℝ) f t u v = 0) ∧
      (∀ t : B, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t‖ ^ 2 = (1 : ℝ) ^ 2) ∧
      (∀ p : B × ℝ,
        (2 * ρ p.2 - μ p.1) * f p.1 ^ 2 + 2 * f p.1 * mvfderiv 𝓘(ℝ, ℝ) f p.1 (ξ_B p.1) +
          2 * (0 : ℝ) + 2 * (1 - (Module.finrank ℝ ℝ : ℝ)) * (1 : ℝ) ^ 2 = 0) ∧
      IsConformalRicciSolitonWithFactor (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (TauCeti.Manifold.prodVectorField ξ_B ξ_F) (fun p ↦ μ p.1) := by
  intro B f hf gB gW _ _ ξ_B μ ξ_F ρ
  have hnonconst : ∃ t₁ t₂ : B, f t₁ ≠ f t₂ :=
    ⟨⟨1, zero_lt_one⟩, ⟨2, zero_lt_two⟩, by simp [f]⟩
  have hf_pos : ∀ t : B, 0 < f t := fun t ↦ t.2
  have hw : TauCeti.Manifold.IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ f := by
    refine ⟨fun p v w ↦ ?_⟩
    change gW.inner p v w = _
    rw [Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
      Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
      Bundle.ContMDiffRiemannianMetric.ofLE_inner,
      TauCeti.Manifold.inner_tangentSpace_open]
    rfl
  have hiso : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f : B → ℝ) :=
    { contMDiff := hf
      isInvertible_mfderiv := fun t ↦
        ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t,
          (TauCeti.Manifold.mfderiv_subtype_val t).symm⟩
      inner_mfderiv := fun t u v ↦ by
        rw [TauCeti.Manifold.inner_tangentSpace_open]
        change inner ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : B → ℝ) t u)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : B → ℝ) t v) =
          RiemannianBundle.g.inner t.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u)
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t v)
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        rfl }
  have hgrad_id : ∀ x : ℝ, TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x = (1 : ℝ) := by
    intro x
    have hgrad : gradient (id : ℝ → ℝ) x = 1 := by
      rw [gradient_eq_deriv]; simp
    change TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) id x = (1 : ℝ)
    rw [TauCeti.Manifold.mgradient_eq_gradient, hgrad]
  have hgrad_map : ∀ t : B,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f : B → ℝ) t (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t) =
        (1 : TangentSpace 𝓘(ℝ, ℝ) t.1) := by
    intro t
    have hm := hiso.mfderiv_mgradient_comp (φ := (id : ℝ → ℝ)) mdifferentiableAt_id (x := t)
    exact hm.trans (hgrad_id t.1)
  have hk : ∀ t : B, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t‖ ^ 2 = (1 : ℝ) ^ 2 := by
    intro t
    rw [← real_inner_self_eq_norm_sq, ← hiso.inner_mfderiv t, hgrad_map t,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change inner ℝ (1 : ℝ) (1 : ℝ) = 1 ^ 2
    simp
  have hHess : ∀ (t : B) (u v : TangentSpace 𝓘(ℝ, ℝ) t),
      TauCeti.Manifold.hessian 𝓘(ℝ, ℝ) f t u v = 0 := by
    intro t u v
    have hc := hiso.hessian_comp (u := (id : ℝ → ℝ)) (x := t)
      (contDiffAt_id (n := 2).contMDiffAt) u v
    change TauCeti.Manifold.hessian 𝓘(ℝ, ℝ) f t u v =
      TauCeti.Manifold.hessian 𝓘(ℝ, ℝ) id t.1
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t u) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t v) at hc
    rw [hc, TauCeti.Manifold.hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one
        (Module.finrank_self ℝ),
      TauCeti.Manifold.laplaceBeltrami_eq_laplacian (f := (id : ℝ → ℝ)) contDiff_id t.1]
    simp [iteratedDeriv_succ]
  have hB_sol : IsConformalRicciSolitonWithFactor 𝓘(ℝ, ℝ) ξ_B μ := by
    let _ : IsManifold 𝓘(ℝ, ℝ) (∞ + 1) B := by
      simpa using (inferInstance : IsManifold 𝓘(ℝ, ℝ) ∞ B)
    have hgrad_sm : CMDiff ∞ (T% (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f)) :=
      TauCeti.Manifold.contMDiff_mgradient hf
    have hξ_sm : CMDiff ∞ (T% ξ_B) := hf.smul_section hgrad_sm
    refine ⟨hξ_sm, fun t u v ↦ ?_⟩
    have hcov_grad : ∀ w : TangentSpace 𝓘(ℝ, ℝ) t,
        CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) B
          (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f) t w = 0 := by
      intro w
      apply ext_inner_right ℝ
      intro z
      rw [← TauCeti.Manifold.hessian_def, hHess t w z, inner_zero_left]
    have hcov_ξ : ∀ w : TangentSpace 𝓘(ℝ, ℝ) t,
        CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) B ξ_B t w =
          inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t) w •
            TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t := by
      intro w
      have hl :=
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) B).covariantDerivative_smul_section_apply
          (f := f) (σ := TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f)
          ((hf t).mdifferentiableAt (by simp)) ((hgrad_sm t).mdifferentiableAt (by simp)) w
      change CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) B
          (f • TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f) t w = _ at hl
      rw [show (f • TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f) = ξ_B from rfl] at hl
      rw [hl, hcov_grad w, smul_zero, zero_add, TauCeti.Manifold.inner_mgradient]
    have hin_prod :
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t) u *
            inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t) v =
          inner ℝ u v := by
      rw [← hiso.inner_mfderiv t _ u, ← hiso.inner_mfderiv t _ v, hgrad_map t,
        ← hiso.inner_mfderiv t u v,
        TauCeti.Manifold.inner_tangentSpace_vectorSpace,
        TauCeti.Manifold.inner_tangentSpace_vectorSpace,
        TauCeti.Manifold.inner_tangentSpace_vectorSpace]
      change inner ℝ (1 : ℝ) (NormedSpace.fromTangentSpace t.1 _) *
          inner ℝ (1 : ℝ) (NormedSpace.fromTangentSpace t.1 _) =
        inner ℝ (NormedSpace.fromTangentSpace t.1 _) (NormedSpace.fromTangentSpace t.1 _)
      simp [RCLike.inner_apply, mul_comm]
    have hric_B :
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) B).ricciTensor t u v = 0 := by
      rw [(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) B).ricciTensor_eq_zero_of_finrank_le_one
        t (by rw [Module.finrank_self])]
      simp
    have hc_u :
        inner ℝ u (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t) =
          inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t) u :=
      real_inner_comm _ _
    rw [TauCeti.Manifold.lieDerivMetric_apply, hcov_ξ u, hcov_ξ v, real_inner_smul_left,
      real_inner_smul_right, hc_u, hric_B]
    simp only [μ]
    linear_combination 2 * hin_prod
  have hF_ein : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).IsEinsteinWith (0 : ℝ) := by
    rw [CovariantDerivative.isEinsteinWith_iff]
    intro y u v
    rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space y]
    simp
  have hF_conf : TauCeti.Manifold.IsConformalKillingFieldWith 𝓘(ℝ, ℝ) ρ ξ_F := by
    rw [show ρ = (0 : ℝ → ℝ) from rfl, TauCeti.Manifold.isConformalKillingFieldWith_zero_iff]
    exact TauCeti.Manifold.isKillingField_zero
  have hquad : ∀ p : B × ℝ,
      (2 * ρ p.2 - μ p.1) * f p.1 ^ 2 + 2 * f p.1 * mvfderiv 𝓘(ℝ, ℝ) f p.1 (ξ_B p.1) +
        2 * (0 : ℝ) + 2 * (1 - (Module.finrank ℝ ℝ : ℝ)) * (1 : ℝ) ^ 2 = 0 := by
    intro p
    have hmvf : mvfderiv 𝓘(ℝ, ℝ) f p.1 (ξ_B p.1) = f p.1 := by
      rw [← TauCeti.Manifold.inner_mgradient]
      dsimp only [ξ_B]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hk p.1]
      ring
    rw [hmvf, Module.finrank_self]
    simp only [ρ, μ]
    ring
  exact ⟨hnonconst, hf_pos, hw, hB_sol, hF_ein, hF_conf, hHess, hk, hquad,
    theorem_3_4 _ hw hf hB_sol hF_ein hF_conf hHess hk hquad⟩

end Theorem34Witness

end Papers.arxiv_2104_00576
