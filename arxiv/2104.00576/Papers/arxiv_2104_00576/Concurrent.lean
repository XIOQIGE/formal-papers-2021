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

public import PaperLib.Geometry.DifferentialGeometry.ConformalKillingCurvature
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import Papers.arxiv_2104_00576.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd

/-!
# Concircular and Concurrent Conformal Ricci Solitons on Warped Products

This module formalizes Section 4 of Dipen Ganguly, Nirabhra Basu, and Arindam Bhattacharyya,
*Characteristics of conformal Ricci soliton on warped product spaces* (`arXiv:2104.00576v1`):

1. **Concurrent vector fields** (`IsConcurrentField`): closed conformal vector fields with constant
   conformal factor `1`, density of `{y | ξ y ≠ 0}`, potential `φ = (1 / 2) ‖ξ‖²` (`∇φ = ξ`), and
   rigidity `μ = 2`, `Ric = 0` for any conformal Ricci soliton with a concurrent vector field in
   positive dimension.
2. **Concircular conformal Ricci solitons**: repaired Einstein factor `Ric = (μ / 2 - α) g` and
   soliton-type identity `λ = p / 2 + α` under the conformal Ricci flow scalar curvature constraint
   `Scal = -1`, with explicit warped-product counterexamples to the unguarded formulas.
3. **Concurrent conformal Ricci solitons**: verification that `Ric = (μ - 2) g` holds verbatim in
   all dimensions, together with the repaired soliton-type identity `λ = p / 2 + 1 + 1 / n` and a
   Euclidean counterexample.
4. **Warped products with concurrent soliton vector field**: constancy `μ = 2`, total-dimension
   soliton-type identity `λ = p / 2 + 1 + 1 / (dim B + dim F)` with counterexample, Ricci flatness
   of `M`, `B`, and `N`, induced conformal gradient Ricci solitons on all three manifolds, and a
   non-vacuity witness on `ℝ × EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2104_00576.IsConcurrentField`,
  `Papers.arxiv_2104_00576.isConcurrentField_def`,
  `Papers.arxiv_2104_00576.isConcurrentField_iff`.
- `Papers.arxiv_2104_00576.isClosedConformalFieldWith_const_ricciTensor_left_eq_zero`,
  `Papers.arxiv_2104_00576.IsConcurrentField.eq_mgradient_half_norm_sq`,
  `Papers.arxiv_2104_00576.IsConcurrentField.dense_ne_zero`,
  `Papers.arxiv_2104_00576.IsConcurrentField.factor_eq_two_of_conformalRicciSoliton`.
- `Papers.arxiv_2104_00576.theorem_4_1_einstein_repaired`,
  `Papers.arxiv_2104_00576.theorem_4_1_einstein_counterexample`,
  `Papers.arxiv_2104_00576.theorem_4_1_type_repaired`,
  `Papers.arxiv_2104_00576.theorem_4_1_type_counterexample`.
- `Papers.arxiv_2104_00576.corollary_4_1_einstein`,
  `Papers.arxiv_2104_00576.corollary_4_1_type_repaired`,
  `Papers.arxiv_2104_00576.corollary_4_1_type_counterexample`.
- `Papers.arxiv_2104_00576.theorem_4_2_factor_eq_two`,
  `Papers.arxiv_2104_00576.theorem_4_2_type_repaired`,
  `Papers.arxiv_2104_00576.theorem_4_2_type_signs_repaired`,
  `Papers.arxiv_2104_00576.theorem_4_2_type_counterexample`,
  `Papers.arxiv_2104_00576.theorem_4_2_ricci_flat`,
  `Papers.arxiv_2104_00576.theorem_4_2_gradient`,
  `Papers.arxiv_2104_00576.theorem_4_2_witness`.

## Source correspondence

- Definition 4.1: `IsConcurrentField`, `isConcurrentField_def`, `isConcurrentField_iff`.
- Theorem 4.1: `theorem_4_1_einstein_repaired`, `theorem_4_1_einstein_counterexample`,
  `theorem_4_1_type_repaired`, `theorem_4_1_type_counterexample`.
- Corollary 4.1: `corollary_4_1_einstein`, `corollary_4_1_type_repaired`,
  `corollary_4_1_type_counterexample`.
- Theorem 4.2: `theorem_4_2_factor_eq_two`, `theorem_4_2_type_repaired`,
  `theorem_4_2_type_signs_repaired`, `theorem_4_2_type_counterexample`,
  `theorem_4_2_ricci_flat`, `theorem_4_2_gradient`, `theorem_4_2_witness`.

## Formalization Notes

- Theorem 4.1(1) drops the factor `1 / 2` on `μ` when solving `2 α g + 2 Ric = μ g`, giving
  `Ric = (μ - 2 α) g` instead of `Ric = (μ / 2 - α) g`; see `theorem_4_1_einstein_repaired` and
  `theorem_4_1_einstein_counterexample`.
- Theorem 4.1(2) propagates that factor omission under `Scal = -1`, writing
  `(p + 2 α + 1 / n)` in place of `λ = p / 2 + α` (`-2 / n` cancels on both sides); see
  `theorem_4_1_type_repaired` and `theorem_4_1_type_counterexample`.
- Corollary 4.1(2) states the sign condition `(p + 2 + 1 / n)` instead of `λ = p / 2 + 1 + 1 / n`
  coming from `μ = 2` and `μ = 2 λ - (p + 2 / n)`; see `corollary_4_1_type_repaired` and
  `corollary_4_1_type_counterexample`. (By contrast, Corollary 4.1(1) holds verbatim because
  `μ = 2` in positive dimension.)
- Theorem 4.2(1) uses the fiber dimension `n = dim F` instead of the total manifold dimension
  `dim M = dim B + dim F` in `1 / n`, giving `(p / 2 + 1 / dim F + 1)` instead of
  `λ = p / 2 + 1 + 1 / (dim B + dim F)`; see `theorem_4_2_type_repaired` and
  `theorem_4_2_type_counterexample`.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_00576

/-! ### 1. Concurrent Vector Fields and Soliton Factor Rigidity -/

section ConcurrentFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A smooth vector field `ξ` on a Riemannian manifold `(M, g)` is **concurrent** if
`∇_v ξ = v` for every `x : M` and `v ∈ T_x M`. -/
def IsConcurrentField (ξ : Π x : M, TangentSpace I x) : Prop :=
  TauCeti.Manifold.IsClosedConformalFieldWith I 1 ξ

/-- Propositional unfolding of `IsConcurrentField`. -/
theorem isConcurrentField_def (ξ : Π x : M, TangentSpace I x) :
    IsConcurrentField I ξ = TauCeti.Manifold.IsClosedConformalFieldWith I 1 ξ :=
  rfl

/-- Unpacked characterization of `IsConcurrentField`. -/
@[simp, grind =]
theorem isConcurrentField_iff {ξ : Π x : M, TangentSpace I x} :
    IsConcurrentField I ξ ↔
      CMDiff ∞ (T% ξ) ∧ ∀ (x : M) (v : TangentSpace I x),
        CovariantDerivative.leviCivitaConnection I M ξ x v = v := by
  rw [isConcurrentField_def, TauCeti.Manifold.isClosedConformalFieldWith_iff]
  simp only [Pi.one_apply, one_smul]

/-- Every concurrent vector field is smooth. -/
theorem IsConcurrentField.contMDiff {ξ : Π x : M, TangentSpace I x}
    (h : IsConcurrentField I ξ) : CMDiff ∞ (T% ξ) :=
  (isConcurrentField_iff.1 h).1

/-- The Levi-Civita covariant derivative of a concurrent vector field is the identity. -/
theorem IsConcurrentField.leviCivitaConnection_eq {ξ : Π x : M, TangentSpace I x}
    (h : IsConcurrentField I ξ) (x : M) (v : TangentSpace I x) :
    CovariantDerivative.leviCivitaConnection I M ξ x v = v :=
  (isConcurrentField_iff.1 h).2 x v

/-- On a positive-dimensional Riemannian manifold, the nonvanishing locus `{y : M | ξ y ≠ 0}` of a
concurrent vector field `ξ` is dense in `M`. -/
theorem IsConcurrentField.dense_ne_zero (hdim : 1 ≤ Module.finrank ℝ E)
    {ξ : Π x : M, TangentSpace I x} (hconc : IsConcurrentField I ξ) :
    Dense {y : M | ξ y ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  by_contra h_empty
  have hU_zero : ∀ y ∈ U, ξ y = 0 := by
    intro y hy
    by_contra hne
    exact h_empty ⟨y, hy, hne⟩
  have hξ_ev : ξ =ᶠ[𝓝 x] (0 : Π y : M, TangentSpace I y) :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) hU_zero
  have hξd : MDiffAt (T% ξ) x := (hconc.contMDiff x).mdifferentiableAt (by simp)
  have h0d : MDiffAt (T% (0 : Π y : M, TangentSpace I y)) x :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq hξd h0d Filter.univ_mem hξ_ev
  have hfin : 0 < Module.finrank ℝ (TangentSpace I x) := by
    rw [TauCeti.finrank_tangentSpace]; exact hdim
  have _ : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_pos hfin
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  have hv0 : v = 0 := by
    calc v = CovariantDerivative.leviCivitaConnection I M ξ x v :=
          (hconc.leviCivitaConnection_eq x v).symm
      _ = CovariantDerivative.leviCivitaConnection I M
            (0 : Π y : M, TangentSpace I y) x v := by rw [hcov]
      _ = 0 := by
          rw [(CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero
            trivial]
          simp
  exact hv hv0

/-- Any closed conformal vector field with a constant conformal factor satisfies `Ric(ξ, v) = 0`
everywhere on a Hausdorff Riemannian manifold. -/
theorem isClosedConformalFieldWith_const_ricciTensor_left_eq_zero [T2Space M]
    {c : ℝ} {ξ : Π x : M, TangentSpace I x}
    (hξ : TauCeti.Manifold.IsClosedConformalFieldWith I (fun _ ↦ c) ξ)
    (x : M) (v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (ξ x) v = 0 := by
  have hck := hξ.isConformalKillingFieldWith
  have hskew0 : TauCeti.Manifold.skewCovariantDeriv I ξ = 0 :=
    funext hξ.skewCovariantDeriv_eq_zero
  have hdiv0 : TauCeti.Manifold.divSkewCovariantDeriv I ξ x = 0 := by
    rw [TauCeti.Manifold.divSkewCovariantDeriv_eq_sum ξ x
        (stdOrthonormalBasis ℝ (TangentSpace I x)), hskew0,
      ((CovariantDerivative.leviCivitaConnection I M).hom
        (CovariantDerivative.leviCivitaConnection I M)).isCovariantDerivativeOnUniv.zero
        trivial]
    simp
  rw [hck.ricciTensor_eq x v, hdiv0, TauCeti.Manifold.mgradient_const]
  simp

/-- A concurrent vector field satisfies `Ric(ξ, v) = 0` everywhere on a Hausdorff Riemannian
manifold. -/
theorem IsConcurrentField.ricciTensor_left_eq_zero [T2Space M]
    {ξ : Π x : M, TangentSpace I x} (hconc : IsConcurrentField I ξ)
    (x : M) (v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (ξ x) v = 0 :=
  isClosedConformalFieldWith_const_ricciTensor_left_eq_zero hconc x v

/-- The half-squared norm `φ(x) = (1 / 2) ‖ξ(x)‖²` of a concurrent vector field `ξ` is smooth
and satisfies `grad φ = ξ`. -/
theorem IsConcurrentField.eq_mgradient_half_norm_sq
    {ξ : Π x : M, TangentSpace I x} (hconc : IsConcurrentField I ξ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (1 / 2 : ℝ) * ‖ξ x‖ ^ 2) ∧
      TauCeti.Manifold.mgradient I (fun x ↦ (1 / 2 : ℝ) * ‖ξ x‖ ^ 2) = ξ := by
  have hinner : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (ξ y) (ξ y)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hconc.contMDiff hconc.contMDiff
  have hfun : (fun y ↦ (1 / 2 : ℝ) * ‖ξ y‖ ^ 2) = fun y ↦ (1 / 2 : ℝ) * inner ℝ (ξ y) (ξ y) := by
    funext y; rw [real_inner_self_eq_norm_sq]
  refine ⟨by rw [hfun]; exact contMDiff_const.mul hinner, ?_⟩
  funext x
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have hξd : MDiffAt (T% ξ) x := (hconc.contMDiff x).mdifferentiableAt (by simp)
  have hm := hcov.mvfderiv_inner_eq (fun _ ↦ v) hξd hξd
  dsimp only at hm
  rw [hconc.leviCivitaConnection_eq x v, real_inner_comm v (ξ x)] at hm
  have hinner_d : MDiffAt (fun y ↦ inner ℝ (ξ y) (ξ y)) x :=
    (hinner x).mdifferentiableAt (by simp)
  have hmul := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
    (mvfderiv_mul (mdifferentiableAt_const (c := (1 / 2 : ℝ))) hinner_d)
  rw [hfun]
  change inner ℝ (ξ x) v =
    mvfderiv I ((fun _ : M ↦ (1 / 2 : ℝ)) * (fun y ↦ inner ℝ (ξ y) (ξ y))) x v
  rw [hmul]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero]
  linarith [hm, real_inner_comm (ξ x) v]

/-- On a positive-dimensional Hausdorff Riemannian manifold, any conformal Ricci soliton with a
concurrent vector field `ξ` has constant soliton factor `μ = 2` and vanishing Ricci curvature. -/
theorem IsConcurrentField.factor_eq_two_of_conformalRicciSoliton [T2Space M]
    (hdim : 1 ≤ Module.finrank ℝ E) {ξ : Π x : M, TangentSpace I x}
    (hconc : IsConcurrentField I ξ) {μ : M → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor I ξ μ) :
    (∀ x : M, μ x = 2) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = 0 := by
  have hric : ∀ (x : M) (u v : TangentSpace I x),
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
        (μ x / 2 - 1) * inner ℝ u v := by
    intro x u v
    have hlie : TauCeti.Manifold.lieDerivMetric I ξ x u v = 2 * inner ℝ u v := by
      rw [TauCeti.Manifold.lieDerivMetric_apply, hconc.leviCivitaConnection_eq x u,
        hconc.leviCivitaConnection_eq x v]
      ring
    have heq := hsol.soliton_eq x u v
    rw [hlie] at heq
    linarith
  have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ_eq : μ = fun x ↦
      2 * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x /
        (Module.finrank ℝ E : ℝ) + 1) := by
    funext x
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hscal : (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
        (Module.finrank ℝ E : ℝ) * (μ x / 2 - 1) := by
      rw [(CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b]
      simp only [hric, b.inner_eq_one, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul]
    rw [hscal]
    field_simp [hdim_ne]
    ring
  have hcont_μ : Continuous μ := by
    rw [hμ_eq]
    exact continuous_const.mul
      (((CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.div_const
        _).add continuous_const)
  have hμ_dense : ∀ y ∈ {z : M | ξ z ≠ 0}, μ y = (2 : ℝ) := by
    intro y hy
    have h0 := hconc.ricciTensor_left_eq_zero y (ξ y)
    rw [hric y (ξ y) (ξ y)] at h0
    have hin : inner ℝ (ξ y) (ξ y) ≠ 0 := inner_self_ne_zero.mpr hy
    have hfac : μ y / 2 - 1 = 0 := (mul_eq_zero.mp h0).resolve_right hin
    linarith
  have hμ_all : ∀ x : M, μ x = 2 :=
    fun x ↦ congrFun (hcont_μ.ext_on (hconc.dense_ne_zero hdim) continuous_const hμ_dense) x
  refine ⟨hμ_all, fun x u v ↦ ?_⟩
  rw [hric x u v, hμ_all x]
  ring

end ConcurrentFields

/-! ### 2. Concircular Soliton Vector Fields -/

section ConcircularSolitons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Repaired Einstein characterization for concircular conformal Ricci solitons**: if
`∇_v ξ = α v` and `𝓛_ξ g + 2 Ric = μ g`, then `(M, g)` is Einstein and satisfies
`Ric = (μ / 2 - α) g` (fixing the omitted factor of `1 / 2` on `μ`). -/
theorem theorem_4_1_einstein_repaired
    {α : M → ℝ} {ξ : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hconc : TauCeti.Manifold.IsClosedConformalFieldWith I α ξ)
    (hsol : IsConformalRicciSolitonWithFactor I ξ μ) :
    (∀ (x : M) (u v : TangentSpace I x),
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
        (μ x / 2 - α x) * inner ℝ u v) ∧
      (CovariantDerivative.leviCivitaConnection I M).IsEinstein := by
  have hric : ∀ (x : M) (u v : TangentSpace I x),
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
        (μ x / 2 - α x) * inner ℝ u v := by
    intro x u v
    have hlie : TauCeti.Manifold.lieDerivMetric I ξ x u v = 2 * α x * inner ℝ u v :=
      (TauCeti.Manifold.isConformalKillingFieldWith_iff_lieDerivMetric_eq.1
        hconc.isConformalKillingFieldWith).2 x u v
    have heq := hsol.soliton_eq x u v
    rw [hlie] at heq
    linarith
  refine ⟨hric, ?_⟩
  rw [(CovariantDerivative.leviCivitaConnection I M).isEinstein_iff]
  intro x
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (TangentSpace I x)) with hn | hn
  · rw [(CovariantDerivative.leviCivitaConnection I M).isEinsteinAt_iff]
    ext u v
    have hsub : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp hn
    rw [hsub.elim u 0]; simp
  · rw [(CovariantDerivative.leviCivitaConnection I M).isEinsteinAt_iff_exists_ricciTensor_eq_smul
      x hn]
    exact ⟨μ x / 2 - α x, by ext u v; exact hric x u v⟩

/-- **Counterexample to the unguarded concircular Einstein factor**: on `M = ℝ ×_{exp} ℝ²`
(`horosphericalWarpedMetric 2`), `V = (exp t, 0)` is closed conformal with `α(t, y) = exp t`
and solves `𝓛_V g + 2 Ric = μ g` with `μ(t, y) = 2 exp t - 4`, while `Ric = -2 g`, so at
`p = (0, 0)`, `Ric_p ≠ (μ(p) - 2 α(p)) g_p` (`-2 ≠ -4`). -/
theorem theorem_4_1_einstein_counterexample :
    let _ : RiemannianBundle (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      ⟨(TauCeti.Manifold.horosphericalWarpedMetric 2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.Manifold.horosphericalWarpedMetric 2)
    let V : Π q : ℝ × EuclideanSpace ℝ (Fin 2),
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q :=
      TauCeti.Manifold.prodVectorField
        (fun t : ℝ ↦ (Real.exp t : TangentSpace 𝓘(ℝ, ℝ) t))
        (0 : Π y : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    let α : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp q.1
    let μ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ 2 * Real.exp q.1 - 4
    let p : ℝ × EuclideanSpace ℝ (Fin 2) := (0, 0)
    TauCeti.Manifold.IsClosedConformalFieldWith
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) α V ∧
      IsConformalRicciSolitonWithFactor
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) V μ ∧
      (∀ (q : ℝ × EuclideanSpace ℝ (Fin 2))
        (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q),
        (CovariantDerivative.leviCivitaConnection
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (ℝ × EuclideanSpace ℝ (Fin 2))).ricciTensor q u v = -2 * inner ℝ u v) ∧
      (CovariantDerivative.leviCivitaConnection
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (ℝ × EuclideanSpace ℝ (Fin 2))).ricciTensor p ≠
        (μ p - 2 * α p) • innerₗ (TangentSpace
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p) := by
  intro _ _ V α μ p
  have hw : TauCeti.Manifold.IsWarpedProduct 𝓘(ℝ, ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) Real.exp :=
    TauCeti.Manifold.isWarpedProduct_horosphericalWarpedMetric 2
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ Real.exp :=
    (Real.contDiff_exp (n := ∞)).contMDiff
  let W : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ Real.exp t
  have hW_sm : CMDiff ∞ (T% W) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact Real.contDiff_exp
  have hV_sm : CMDiff ∞ (T% V) :=
    TauCeti.Manifold.contMDiff_prodVectorField hW_sm (contMDiff_zeroSection ℝ _)
  have hW_cov : ∀ (t : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) t),
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ W t u = Real.exp t • u := by
    intro t u
    have hconn := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (V := (W : ℝ → ℝ)) (x := t) Real.differentiableAt_exp (tangentSpaceCastModel 𝓘(ℝ, ℝ) t u)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hconn
    rw [(Real.hasDerivAt_exp t).hasFDerivAt.fderiv] at hconn
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective
    rw [hconn, map_smul]
    simp [smul_eq_mul, mul_comm]
  have hV_closed : TauCeti.Manifold.IsClosedConformalFieldWith
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) α V := by
    refine ⟨hV_sm, fun q u ↦ ?_⟩
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [hw.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
      ((hexp q.1).mdifferentiableAt (by simp)) ((hW_sm q.1).mdifferentiableAt (by simp)) u]
    have hmv : mvfderiv 𝓘(ℝ, ℝ) Real.exp q.1 (W q.1) = Real.exp q.1 * Real.exp q.1 := by
      rw [mvfderiv_eq_fderiv, (Real.hasDerivAt_exp q.1).hasFDerivAt.fderiv]
      change Real.exp q.1 • Real.exp q.1 = Real.exp q.1 * Real.exp q.1
      simp [smul_eq_mul]
    have hex0 : Real.exp q.1 ≠ 0 := Real.exp_ne_zero q.1
    rw [hW_cov q.1 _, hmv, mul_div_cancel_right₀ _ hex0]
    change (Real.exp q.1 • (TauCeti.Manifold.tangentSpaceProdEquiv q u).1,
        Real.exp q.1 • (TauCeti.Manifold.tangentSpaceProdEquiv q u).2) =
      TauCeti.Manifold.tangentSpaceProdEquiv q (α q • u)
    rw [map_smul]
    rfl
  have hric_M : ∀ (q : ℝ × EuclideanSpace ℝ (Fin 2))
      (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q),
      (CovariantDerivative.leviCivitaConnection
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (ℝ × EuclideanSpace ℝ (Fin 2))).ricciTensor q u v = -2 * inner ℝ u v := by
    intro q u v
    have h0 := theorem_2_1_counterexample.1.soliton_eq q u v
    have hprod0 : TauCeti.Manifold.prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t)
        (0 : Π y : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) = 0 := by
      funext z
      exact (TauCeti.Manifold.tangentSpaceProdEquiv z).injective
        (by rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]; simp; rfl)
    rw [hprod0, TauCeti.Manifold.lieDerivMetric_zero, zero_apply, zero_apply, zero_add] at h0
    linarith
  have hsol : IsConformalRicciSolitonWithFactor
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) V μ := by
    refine ⟨hV_sm, fun q u v ↦ ?_⟩
    have hlie := (TauCeti.Manifold.isConformalKillingFieldWith_iff_lieDerivMetric_eq.1
      hV_closed.isConformalKillingFieldWith).2 q u v
    rw [hlie, hric_M q u v]
    simp only [α, μ]
    ring
  refine ⟨hV_closed, hsol, hric_M, fun hbad ↦ ?_⟩
  let u₀ : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p :=
    (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)), 0)
  have hu₀_in : inner ℝ u₀ u₀ = 1 := by
    rw [hw.inner_eq, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, mul_zero, add_zero,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change inner ℝ (1 : ℝ) (1 : ℝ) = 1
    simp
  have hpair := congrArg (fun B : TangentSpace _ p →ₗ[ℝ] TangentSpace _ p →ₗ[ℝ] ℝ ↦ B u₀ u₀) hbad
  rw [hric_M p u₀ u₀, LinearMap.smul_apply, LinearMap.smul_apply, innerₗ_apply_apply, hu₀_in]
    at hpair
  simp only [α, μ, p, Real.exp_zero, smul_eq_mul, mul_one] at hpair
  linarith

/-- **Repaired soliton-type characterization for concircular conformal Ricci solitons**: on a
positive-dimensional Hausdorff Riemannian manifold satisfying `Scal = -1`, any concircular
conformal Ricci soliton `(ξ, λ, p)` with factor `α` satisfies `λ = p(x) / 2 + α(x)` everywhere
(so `-2 / n` cancels from both sides). -/
theorem theorem_4_1_type_repaired
    (hdim : 1 ≤ Module.finrank ℝ E)
    {α : M → ℝ} {ξ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hconc : TauCeti.Manifold.IsClosedConformalFieldWith I α ξ)
    (hsol : IsConformalRicciSoliton I ξ lam p)
    (hscal : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = -1) :
    ∀ x : M, lam = p x / 2 + α x := by
  intro x
  rw [isConformalRicciSoliton_def] at hsol
  have hric := (theorem_4_1_einstein_repaired hconc hsol).1
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htr : (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) *
        (conformalSolitonFactor (Module.finrank ℝ E) lam p x / 2 - α x) := by
    rw [(CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b]
    simp only [hric, b.inner_eq_one, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul]
  rw [hscal x, conformalSolitonFactor_def] at htr
  have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hdim_ne] at htr
  have hfac : (Module.finrank ℝ E : ℝ) * (2 * lam - p x - 2 * α x) = 0 := by linarith
  have hzero : 2 * lam - p x - 2 * α x = 0 := (mul_eq_zero.mp hfac).resolve_left hdim_ne
  linarith

/-- Repaired expanding/steady/shrinking equivalence for concircular conformal Ricci solitons under
`Scal = -1`: the sign of `λ` matches the sign of `p(x) / 2 + α(x)`. -/
theorem theorem_4_1_type_signs_repaired
    (hdim : 1 ≤ Module.finrank ℝ E)
    {α : M → ℝ} {ξ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hconc : TauCeti.Manifold.IsClosedConformalFieldWith I α ξ)
    (hsol : IsConformalRicciSoliton I ξ lam p)
    (hscal : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = -1)
    (x : M) :
    (lam < 0 ↔ p x / 2 + α x < 0) ∧
      (lam = 0 ↔ p x / 2 + α x = 0) ∧
      (0 < lam ↔ 0 < p x / 2 + α x) := by
  have heq := theorem_4_1_type_repaired hdim hconc hsol hscal x
  rw [heq]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **Counterexample to the unguarded concircular type criterion**: on `ℝ ×_f ℝ²` with
`c = (√6)⁻¹` and `f(t) = exp(c t)`, `V(t, y) = (c⁻¹ exp(c t), 0)` is closed conformal with
`α(t, y) = exp(c t)` and gives a steady (`λ = 0`) conformal Ricci soliton with `Scal = -1` and
`p(t, y) = -2 exp(c t)`, yet `p(0, 0) + 2 α(0, 0) + 1 / 3 = 1 / 3 > 0`. -/
theorem theorem_4_1_type_counterexample :
    let c : ℝ := (Real.sqrt 6)⁻¹
    let f : ℝ → ℝ := fun t ↦ Real.exp (c * t)
    let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) : ContDiff ℝ ∞ f).contMDiff
    let hf₀ : ∀ t : ℝ, f t ≠ 0 := fun t ↦ Real.exp_ne_zero (c * t)
    let g := ((riemannianMetricVectorSpace ℝ).ofLE le_top).warpedProdTangentSpace
      f hf hf₀ ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE le_top)
    let _ : RiemannianBundle (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 2))
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q) :=
      Bundle.instIsContMDiffRiemannianBundle g
    let V : Π q : ℝ × EuclideanSpace ℝ (Fin 2),
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q :=
      TauCeti.Manifold.prodVectorField
        (fun t : ℝ ↦ (c⁻¹ * Real.exp (c * t) : TangentSpace 𝓘(ℝ, ℝ) t))
        (0 : Π y : EuclideanSpace ℝ (Fin 2),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    let α : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp (c * q.1)
    let p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ -2 * Real.exp (c * q.1)
    TauCeti.Manifold.IsClosedConformalFieldWith
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) α V ∧
      IsConformalRicciSoliton
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) V 0 p ∧
      (∀ q : ℝ × EuclideanSpace ℝ (Fin 2),
        (CovariantDerivative.leviCivitaConnection
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (ℝ × EuclideanSpace ℝ (Fin 2))).scalarCurvature q = -1) ∧
      (0 : ℝ) < p (0, 0) + 2 * α (0, 0) +
        1 / (Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ) := by
  intro c f hf hf₀ g _ _ V α p
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hw : TauCeti.Manifold.IsWarpedProduct 𝓘(ℝ, ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) f :=
    ⟨fun q v w ↦ by
      change g.inner q v w = _
      rw [Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
        Bundle.ContMDiffRiemannianMetric.ofLE_inner,
        Bundle.ContMDiffRiemannianMetric.ofLE_inner]
      rfl⟩
  have hf_hasDeriv : ∀ t : ℝ, HasDerivAt f (c * f t) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    simpa [f, mul_comm] using hmul.exp
  have hf_deriv : deriv f = fun t ↦ c * f t := funext fun t ↦ (hf_hasDeriv t).deriv
  have hgrad_f : ∀ t : ℝ, ‖TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t‖ = c * f t := by
    intro t
    have hgrad : gradient f t = c * f t := by
      rw [gradient_eq_deriv, (hf_hasDeriv t).deriv]; exact conj_trivial _
    rw [norm_eq_sqrt_real_inner, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    have hg : NormedSpace.fromTangentSpace t (TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t) =
        c * f t := by
      change TauCeti.Manifold.mgradient 𝓘(ℝ, ℝ) f t = (c * f t : ℝ)
      rw [TauCeti.Manifold.mgradient_eq_gradient, hgrad]
    rw [hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq (mul_nonneg hc_pos.le (Real.exp_pos _).le)]
  have hlap_f : ∀ t : ℝ, TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, ℝ) f t = c ^ 2 * f t := by
    intro t
    rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian (hf.contDiff.of_le (by simp)) t]
    simp [iteratedDeriv_succ, hf_deriv, ((hf_hasDeriv t).const_mul c).deriv]
    ring
  have hhess_f : ∀ (t : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) t),
      TauCeti.Manifold.hessian 𝓘(ℝ, ℝ) f t u v = c ^ 2 * f t * inner ℝ u v := by
    intro t u v
    rw [TauCeti.Manifold.hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one
      (Module.finrank_self ℝ), hlap_f]
  let W : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ c⁻¹ * Real.exp (c * t)
  have hW_cd : ContDiff ℝ ∞ (W : ℝ → ℝ) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hW_sm : CMDiff ∞ (T% W) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact hW_cd
  have hV_sm : CMDiff ∞ (T% V) :=
    TauCeti.Manifold.contMDiff_prodVectorField hW_sm (contMDiff_zeroSection ℝ _)
  have hW_hasDeriv : ∀ t : ℝ, HasDerivAt (W : ℝ → ℝ) (f t) t := by
    intro t
    have h := (hf_hasDeriv t).const_mul c⁻¹
    have hval : c⁻¹ * (c * f t) = f t := by field_simp [hc_ne]
    rwa [hval] at h
  have hW_cov : ∀ (t : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) t),
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ W t u = f t • u := by
    intro t u
    have hconn := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (V := W)
      (hW_hasDeriv t).differentiableAt (tangentSpaceCastModel 𝓘(ℝ, ℝ) t u)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hconn
    rw [(hW_hasDeriv t).hasFDerivAt.fderiv] at hconn
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective
    rw [hconn, map_smul]
    simp [smul_eq_mul, mul_comm]
  have hV_closed : TauCeti.Manifold.IsClosedConformalFieldWith
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) α V := by
    refine ⟨hV_sm, fun q u ↦ ?_⟩
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [hw.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero
      ((hf q.1).mdifferentiableAt (by simp)) ((hW_sm q.1).mdifferentiableAt (by simp)) u]
    have hmv : mvfderiv 𝓘(ℝ, ℝ) f q.1 (W q.1) = c * f q.1 * (c⁻¹ * f q.1) := by
      rw [mvfderiv_eq_fderiv, (hf_hasDeriv q.1).hasFDerivAt.fderiv]
      change (c⁻¹ * Real.exp (c * q.1)) • (c * f q.1) = c * f q.1 * (c⁻¹ * f q.1)
      simp [smul_eq_mul, f, mul_comm]
    have hf_ne : f q.1 ≠ 0 := hf₀ q.1
    have hfac : mvfderiv 𝓘(ℝ, ℝ) f q.1 (W q.1) / f q.1 = f q.1 := by
      rw [hmv]; field_simp [hc_ne, hf_ne]
    rw [hW_cov q.1 _, hfac]
    change (f q.1 • (TauCeti.Manifold.tangentSpaceProdEquiv q u).1,
        f q.1 • (TauCeti.Manifold.tangentSpaceProdEquiv q u).2) =
      TauCeti.Manifold.tangentSpaceProdEquiv q (α q • u)
    rw [map_smul]
    rfl
  have hric_M : ∀ (q : ℝ × EuclideanSpace ℝ (Fin 2))
      (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q),
      (CovariantDerivative.leviCivitaConnection
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (ℝ × EuclideanSpace ℝ (Fin 2))).ricciTensor q u v = -(1 / 3 : ℝ) * inner ℝ u v := by
    intro q u v
    rw [hw.ricciTensor_eq hf q u v, hw.inner_eq]
    have hric_R : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q u).1
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 = 0 := by
      rw [CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ q.1
        (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space q.1)]
      simp
    have hric_E : (CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).ricciTensor q.2
        (TauCeti.Manifold.tangentSpaceProdEquiv q u).2
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).2 = 0 := by
      rw [CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ q.2
        (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space q.2)]
      simp
    rw [hric_R, hric_E, hhess_f, hlap_f, hgrad_f, finrank_euclideanSpace_fin]
    have hf_ne : f q.1 ≠ 0 := hf₀ q.1
    field_simp [hf_ne]
    rw [hc_sq]
    ring
  have hsol : IsConformalRicciSoliton
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) V 0 p := by
    rw [isConformalRicciSoliton_iff]
    refine ⟨hV_sm, fun q u v ↦ ?_⟩
    have hlie := (TauCeti.Manifold.isConformalKillingFieldWith_iff_lieDerivMetric_eq.1
      hV_closed.isConformalKillingFieldWith).2 q u v
    rw [hlie, hric_M q u v, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    simp only [α, p]
    rw [show ((1 + 2 : ℕ) : ℝ) = 3 by norm_num]
    ring
  have hscal : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2),
      (CovariantDerivative.leviCivitaConnection
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (ℝ × EuclideanSpace ℝ (Fin 2))).scalarCurvature q = -1 := by
    intro q
    rw [hw.scalarCurvature hf q (hf₀ q.1)]
    have hscal_R : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).scalarCurvature q.1 = 0 :=
      TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space q.1
    have hscal_E : (CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).scalarCurvature q.2 = 0 :=
      TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space q.2
    rw [hscal_R, hscal_E, hlap_f, hgrad_f, finrank_euclideanSpace_fin]
    have hf_ne : f q.1 ≠ 0 := hf₀ q.1
    field_simp [hf_ne]
    rw [hc_sq]
    ring
  refine ⟨hV_closed, hsol, hscal, ?_⟩
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  simp only [α, p, mul_zero, Real.exp_zero]
  norm_num

end ConcircularSolitons

/-! ### 3. Concurrent Conformal Ricci Solitons -/

section ConcurrentSolitons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Einstein characterization for concurrent conformal Ricci solitons**: if `ξ` is concurrent
(`∇_v ξ = v`) and `𝓛_ξ g + 2 Ric = μ g`, then `(M, g)` is Einstein and satisfies
`Ric = (μ - 2) g` in every dimension `n ≥ 0` (since `μ = 2` whenever `n ≥ 1`). -/
theorem corollary_4_1_einstein
    {ξ : Π x : M, TangentSpace I x} {μ : M → ℝ}
    (hconc : IsConcurrentField I ξ)
    (hsol : IsConformalRicciSolitonWithFactor I ξ μ) :
    (∀ (x : M) (u v : TangentSpace I x),
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
        (μ x - 2) * inner ℝ u v) ∧
      (CovariantDerivative.leviCivitaConnection I M).IsEinstein := by
  have hE : (CovariantDerivative.leviCivitaConnection I M).IsEinstein :=
    (theorem_4_1_einstein_repaired hconc hsol).2
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
  · refine ⟨fun x u v ↦ ?_, hE⟩
    have hsub : Subsingleton (TangentSpace I x) :=
      Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, h0])
    rw [hsub.elim u 0]
    simp
  · obtain ⟨hμ, hric⟩ := hconc.factor_eq_two_of_conformalRicciSoliton hpos hsol
    refine ⟨fun x u v ↦ ?_, hE⟩
    rw [hric x u v, hμ x]
    ring

/-- **Repaired soliton-type characterization for concurrent conformal Ricci solitons**: on a
positive-dimensional Hausdorff Riemannian manifold, any conformal Ricci soliton `(ξ, λ, p)` with a
concurrent vector field `ξ` satisfies `λ = p(x) / 2 + 1 + 1 / n` everywhere. -/
theorem corollary_4_1_type_repaired
    (hdim : 1 ≤ Module.finrank ℝ E)
    {ξ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hconc : IsConcurrentField I ξ)
    (hsol : IsConformalRicciSoliton I ξ lam p) :
    ∀ x : M, lam = p x / 2 + 1 + 1 / (Module.finrank ℝ E : ℝ) := by
  intro x
  rw [isConformalRicciSoliton_def] at hsol
  have hμ := (hconc.factor_eq_two_of_conformalRicciSoliton hdim hsol).1 x
  rw [conformalSolitonFactor_def] at hμ
  have hdiv : (2 : ℝ) / (Module.finrank ℝ E : ℝ) = 2 * (1 / (Module.finrank ℝ E : ℝ)) := by ring
  rw [hdiv] at hμ
  linarith

/-- Repaired expanding/steady/shrinking equivalence for concurrent conformal Ricci solitons: the
sign of `λ` matches the sign of `p(x) / 2 + 1 + 1 / n`. -/
theorem corollary_4_1_type_signs_repaired
    (hdim : 1 ≤ Module.finrank ℝ E)
    {ξ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hconc : IsConcurrentField I ξ)
    (hsol : IsConformalRicciSoliton I ξ lam p) (x : M) :
    (lam < 0 ↔ p x / 2 + 1 + 1 / (Module.finrank ℝ E : ℝ) < 0) ∧
      (lam = 0 ↔ p x / 2 + 1 + 1 / (Module.finrank ℝ E : ℝ) = 0) ∧
      (0 < lam ↔ 0 < p x / 2 + 1 + 1 / (Module.finrank ℝ E : ℝ)) := by
  have heq := corollary_4_1_type_repaired hdim hconc hsol x
  rw [heq]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **Counterexample to the unguarded concurrent type criterion**: on `EuclideanSpace ℝ (Fin 3)`
with radial field `ξ(x) = x`, `λ = 1 / 12 > 0` (shrinking) and `p = -5 / 2` satisfy
`IsConcurrentField` and `IsConformalRicciSoliton`, yet `p(0) + 2 + 1 / 3 = -1 / 6 < 0`. -/
theorem corollary_4_1_type_counterexample :
    let ξ : Π x : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
      fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm x
    let lam : ℝ := 1 / 12
    let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -5 / 2
    IsConcurrentField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ ∧
      IsConformalRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ lam p ∧
      0 < lam ∧
      p 0 + 2 + 1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < 0 := by
  intro ξ lam p
  have hconc : IsConcurrentField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ := by
    rw [isConcurrentField_def, TauCeti.Manifold.isClosedConformalFieldWith_model_space_iff]
    simp only [ξ, ContinuousLinearEquiv.apply_symm_apply, Pi.one_apply, one_smul]
    exact ⟨contDiff_id, fun x u ↦ by simp⟩
  have hsol : IsConformalRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ lam p := by
    rw [isConformalRicciSoliton_iff]
    refine ⟨hconc.contMDiff, fun x u v ↦ ?_⟩
    rw [TauCeti.Manifold.lieDerivMetric_apply, hconc.leviCivitaConnection_eq x u,
      hconc.leviCivitaConnection_eq x v,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space x,
      LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, add_zero, finrank_euclideanSpace_fin]
    simp only [lam, p]
    ring
  refine ⟨hconc, hsol, by norm_num [lam], ?_⟩
  rw [finrank_euclideanSpace_fin]
  norm_num [p]

end ConcurrentSolitons

/-! ### 4. Warped Products with Concurrent Soliton Vector Fields -/

section WarpedConcurrent

section FactorOnly

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun p : B × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : B × N ↦ TangentSpace (I.prod J) p)]

/-- **Soliton factor constancy on warped products with concurrent vector fields**: when
`dim(B × N) ≥ 1`, any conformal Ricci soliton with concurrent potential `(ξ_B, ξ_F)` on `B × N`
has constant soliton factor `μ = 2`. -/
theorem theorem_4_2_factor_eq_two [T2Space B] [T2Space N]
    (hdim : 1 ≤ Module.finrank ℝ (E × F))
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hconc : IsConcurrentField (I.prod J) (TauCeti.Manifold.prodVectorField ξ_B ξ_F))
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ) :
    ∀ q : B × N, μ q = 2 :=
  (hconc.factor_eq_two_of_conformalRicciSoliton hdim hsol).1

/-- **Repaired soliton-type characterization on warped products with concurrent vector fields**:
when `dim(B × N) ≥ 1`, any conformal Ricci soliton `(B ×_f N, (ξ_B, ξ_F), λ, p)` with concurrent
potential satisfies `λ = p(q) / 2 + 1 + 1 / (dim B + dim F)` everywhere. -/
theorem theorem_4_2_type_repaired [T2Space B] [T2Space N]
    (hdim : 1 ≤ Module.finrank ℝ (E × F))
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y}
    {lam : ℝ} {p : B × N → ℝ}
    (hconc : IsConcurrentField (I.prod J) (TauCeti.Manifold.prodVectorField ξ_B ξ_F))
    (hsol : IsConformalRicciSoliton (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) lam p) :
    ∀ q : B × N,
      lam = p q / 2 + 1 + 1 / ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ F : ℝ)) := by
  intro q
  have h := corollary_4_1_type_repaired hdim hconc hsol q
  rwa [Module.finrank_prod, Nat.cast_add] at h

/-- Repaired expanding/steady/shrinking equivalence on warped products with concurrent vector
fields: the sign of `λ` matches the sign of `p(q) / 2 + 1 + 1 / (dim B + dim F)`. -/
theorem theorem_4_2_type_signs_repaired [T2Space B] [T2Space N]
    (hdim : 1 ≤ Module.finrank ℝ (E × F))
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y}
    {lam : ℝ} {p : B × N → ℝ}
    (hconc : IsConcurrentField (I.prod J) (TauCeti.Manifold.prodVectorField ξ_B ξ_F))
    (hsol : IsConformalRicciSoliton (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) lam p) (q : B × N) :
    (lam < 0 ↔
        p q / 2 + 1 + 1 / ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ F : ℝ)) < 0) ∧
      (lam = 0 ↔
        p q / 2 + 1 + 1 / ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ F : ℝ)) = 0) ∧
      (0 < lam ↔
        0 < p q / 2 + 1 + 1 / ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ F : ℝ))) := by
  have heq := theorem_4_2_type_repaired I hdim hconc hsol q
  rw [heq]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

end FactorOnly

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

private theorem isConcurrentField_prodVectorField_of_const
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {c : ℝ} (hf_const : f = fun _ ↦ c)
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y}
    (hB : IsConcurrentField I ξ_B) (hF : IsConcurrentField J ξ_F) :
    IsConcurrentField (I.prod J) (TauCeti.Manifold.prodVectorField ξ_B ξ_F) := by
  rw [isConcurrentField_iff]
  refine ⟨TauCeti.Manifold.contMDiff_prodVectorField hB.contMDiff hF.contMDiff, fun q v ↦ ?_⟩
  apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
  have hf : MDiffAt f q.1 := (hf_const ▸ contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ f).mdifferentiableAt
    (by simp)
  have hBd : MDiffAt (T% ξ_B) q.1 := (hB.contMDiff q.1).mdifferentiableAt (by simp)
  have hFd : MDiffAt (T% ξ_F) q.2 := (hF.contMDiff q.2).mdifferentiableAt (by simp)
  rw [h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hf hBd hFd v,
    hB.leviCivitaConnection_eq q.1 _, hF.leviCivitaConnection_eq q.2 _]
  have hgf : TauCeti.Manifold.mgradient I f q.1 = 0 := by
    rw [hf_const, TauCeti.Manifold.mgradient_const]; rfl
  have hdf : mvfderiv I f q.1 = 0 := by
    rw [hf_const, mvfderiv_const]
  rw [hgf, hdf]
  simp only [zero_apply, smul_zero, zero_div, zero_smul, sub_zero, add_zero]

/-- **Ricci flatness of warped product, base, and fiber**: if `(B ×_f N, g, μ, (ξ_B, ξ_F))` is a
conformal Ricci soliton with concurrent vector field `(ξ_B, ξ_F)` and constant warping function
`f = c`, then `B ×_f N`, `B`, and `N` are all Ricci-flat. -/
theorem theorem_4_2_ricci_flat [T2Space B] [T2Space N] [Nonempty B] [Nonempty N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {c : ℝ}
    (hf_const : f = fun _ ↦ c)
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (hconcM : IsConcurrentField (I.prod J) (TauCeti.Manifold.prodVectorField ξ_B ξ_F)) :
    (∀ (q : B × N) (u v : TangentSpace (I.prod J) q),
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor q u v = 0) ∧
    (∀ (x : B) (u v : TangentSpace I x),
      (CovariantDerivative.leviCivitaConnection I B).ricciTensor x u v = 0) ∧
    (∀ (y : N) (u v : TangentSpace J y),
      (CovariantDerivative.leviCivitaConnection J N).ricciTensor y u v = 0) := by
  have hric_M : ∀ (q : B × N) (u v : TangentSpace (I.prod J) q),
      (CovariantDerivative.leviCivitaConnection (I.prod J) (B × N)).ricciTensor q u v = 0 := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ (E × F)) with h0 | hpos
    · intro q u v
      have hsub : Subsingleton (TangentSpace (I.prod J) q) :=
        Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, h0])
      rw [hsub.elim u 0]; simp
    · exact (hconcM.factor_eq_two_of_conformalRicciSoliton hpos hsol).2
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hf_const ▸ contMDiff_const
  obtain ⟨x₀⟩ := ‹Nonempty B›
  obtain ⟨y₀⟩ := ‹Nonempty N›
  refine ⟨hric_M, fun x u v ↦ ?_, fun y u v ↦ ?_⟩
  · have hH := warped_ricciTensor_horizontal I h hf (x, y₀) u v
    have h0 := hric_M (x, y₀)
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (u, 0))
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x, y₀)).symm (v, 0))
    have hhf : TauCeti.Manifold.hessian I f x u v = 0 := by
      rw [hf_const, TauCeti.Manifold.hessian_const]
    rw [h0, hhf, mul_zero, sub_zero] at hH
    exact hH.symm
  · have hV := h.ricciTensor_vertical hf (x₀, y) u v
    have h0 := hric_M (x₀, y)
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, u))
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y)).symm (0, v))
    have hlap : TauCeti.Manifold.laplaceBeltrami I f x₀ = 0 := by
      rw [hf_const, TauCeti.Manifold.laplaceBeltrami_const]
    have hgrad : TauCeti.Manifold.mgradient I f x₀ = 0 := by
      rw [hf_const, TauCeti.Manifold.mgradient_const]; rfl
    rw [h0, hlap, hgrad] at hV
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, zero_mul, sub_zero] at hV
    exact hV.symm

/-- **Conformal gradient Ricci solitons on warped product, base, and fiber**: under the hypotheses
of `theorem_4_2_ricci_flat` with `c > 0` and concurrency of `ξ_B` and `ξ_F`, all three manifolds
`B ×_f N`, `B`, and `N` admit conformal gradient Ricci solitons with half-squared-norm potentials.
-/
theorem theorem_4_2_gradient [T2Space B] [T2Space N] [Nonempty B] [Nonempty N]
    (h : TauCeti.Manifold.IsWarpedProduct I J N f) {c : ℝ} (hc : 0 < c)
    (hf_const : f = fun _ ↦ c)
    {ξ_B : Π x : B, TangentSpace I x} {ξ_F : Π y : N, TangentSpace J y} {μ : B × N → ℝ}
    (hsol : IsConformalRicciSolitonWithFactor (I.prod J)
      (TauCeti.Manifold.prodVectorField ξ_B ξ_F) μ)
    (hconcM : IsConcurrentField (I.prod J) (TauCeti.Manifold.prodVectorField ξ_B ξ_F))
    (hconcB : IsConcurrentField I ξ_B) (hconcF : IsConcurrentField J ξ_F) :
    IsConformalGradientRicciSolitonWithFactor (I.prod J)
      (fun q ↦ (1 / 2 : ℝ) * ‖TauCeti.Manifold.prodVectorField ξ_B ξ_F q‖ ^ 2) μ ∧
    (∀ y₀ : N, IsConformalGradientRicciSolitonWithFactor I
      (fun x ↦ (1 / 2 : ℝ) * ‖ξ_B x‖ ^ 2) (fun x ↦ μ (x, y₀))) ∧
    (∀ x₀ : B, IsConformalGradientRicciSolitonWithFactor J
      (fun y ↦ c ^ 2 * ((1 / 2 : ℝ) * ‖ξ_F y‖ ^ 2)) (fun y ↦ μ (x₀, y) * c ^ 2)) ∧
    IsConformalGradientRicciSolitonWithFactor J
      (fun y ↦ (1 / 2 : ℝ) * ‖ξ_F y‖ ^ 2) (fun _ ↦ 2) := by
  obtain ⟨hM_sm, hM_grad⟩ := hconcM.eq_mgradient_half_norm_sq
  obtain ⟨hB_sm, hB_grad⟩ := hconcB.eq_mgradient_half_norm_sq
  obtain ⟨hF_sm, hF_grad⟩ := hconcF.eq_mgradient_half_norm_sq
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hf_const ▸ contMDiff_const
  have hN_ric : ∀ (y : N) (u v : TangentSpace J y),
      (CovariantDerivative.leviCivitaConnection J N).ricciTensor y u v = 0 :=
    (theorem_4_2_ricci_flat I h hf_const hsol hconcM).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isConformalGradientRicciSolitonWithFactor_iff_mgradient hM_sm, hM_grad]
    exact hsol
  · intro y₀
    rw [isConformalGradientRicciSolitonWithFactor_iff_mgradient hB_sm, hB_grad]
    have hbase := theorem_2_1_base_of_const I h hc hf_const hsol y₀
    have hlog_const : Real.log ∘ f = fun _ ↦ Real.log c := by
      funext z; simp [hf_const]
    have hgrad_log : TauCeti.Manifold.mgradient I (Real.log ∘ f) = 0 := by
      rw [hlog_const, TauCeti.Manifold.mgradient_const]
    simpa only [hgrad_log, Pi.zero_apply, smul_zero, sub_zero] using hbase
  · intro x₀
    have hF_sm2 : ContMDiff J 𝓘(ℝ) ∞ (fun y ↦ c ^ 2 * ((1 / 2 : ℝ) * ‖ξ_F y‖ ^ 2)) :=
      contMDiff_const.mul hF_sm
    have hF_grad2 : TauCeti.Manifold.mgradient J
        (fun y ↦ c ^ 2 * ((1 / 2 : ℝ) * ‖ξ_F y‖ ^ 2)) = fun y ↦ (c ^ 2) • ξ_F y := by
      have hsm : (fun y ↦ c ^ 2 * ((1 / 2 : ℝ) * ‖ξ_F y‖ ^ 2)) =
          (c ^ 2) • fun y ↦ (1 / 2 : ℝ) * ‖ξ_F y‖ ^ 2 := rfl
      rw [hsm, TauCeti.Manifold.mgradient_smul, hF_grad]
      rfl
    rw [isConformalGradientRicciSolitonWithFactor_iff_mgradient hF_sm2, hF_grad2]
    have hfib := theorem_2_1_fiber I h hf hsol x₀
    rw [hf_const] at hfib
    refine hfib.congr fun y ↦ ?_
    rw [mvfderiv_const, zero_apply, warpedRicciAux_def,
      TauCeti.Manifold.laplaceBeltrami_const, TauCeti.Manifold.mgradient_const]
    simp
  · rw [isConformalGradientRicciSolitonWithFactor_iff_mgradient hF_sm, hF_grad,
      isConformalRicciSolitonWithFactor_iff]
    refine ⟨hconcF.contMDiff, fun y u v ↦ ?_⟩
    rw [TauCeti.Manifold.lieDerivMetric_apply, hconcF.leviCivitaConnection_eq y u,
      hconcF.leviCivitaConnection_eq y v, hN_ric y u v]
    ring

section ProdExamples

open scoped TauCeti

private theorem prod_real_euclidean_concurrent_and_ricci :
    let ξ_B : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ t
    let ξ_F : Π y : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y).symm y
    let ξ := TauCeti.Manifold.prodVectorField ξ_B ξ_F
    IsConcurrentField 𝓘(ℝ, ℝ) ξ_B ∧
      IsConcurrentField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ξ_F ∧
      IsConcurrentField (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ ∧
      ∀ (q : ℝ × EuclideanSpace ℝ (Fin 2))
        (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) q),
        (CovariantDerivative.leviCivitaConnection
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (ℝ × EuclideanSpace ℝ (Fin 2))).ricciTensor q u v = 0 := by
  intro ξ_B ξ_F ξ
  have hB : IsConcurrentField 𝓘(ℝ, ℝ) ξ_B := by
    rw [isConcurrentField_iff]
    refine ⟨?_, fun t u ↦ ?_⟩
    · rw [contMDiff_vectorSpace_iff_contDiff]
      exact contDiff_id
    · have hconn := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
        (V := (ξ_B : ℝ → ℝ)) (x := t) differentiableAt_id (tangentSpaceCastModel 𝓘(ℝ, ℝ) t u)
      simp only [ContinuousLinearEquiv.symm_apply_apply] at hconn
      have hconn' : tangentSpaceCastModel 𝓘(ℝ, ℝ) t
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ ξ_B t u) =
          fderiv ℝ (id : ℝ → ℝ) t (tangentSpaceCastModel 𝓘(ℝ, ℝ) t u) := hconn
      rw [(hasDerivAt_id t).hasFDerivAt.fderiv] at hconn'
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective
      simpa using hconn'
  have hF : IsConcurrentField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ξ_F :=
    TauCeti.Manifold.isClosedConformalFieldWith_euclideanRadial
  have hconc : IsConcurrentField (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ :=
    isConcurrentField_prodVectorField_of_const _ TauCeti.Manifold.isWarpedProduct_one rfl hB hF
  refine ⟨hB, hF, hconc, fun q u v ↦ ?_⟩
  have hric_B : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor q.1
      (TauCeti.Manifold.tangentSpaceProdEquiv q u).1
      (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 = 0 := by
    rw [CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ q.1
      (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space q.1)]
    simp
  have hric_F : (CovariantDerivative.leviCivitaConnection
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).ricciTensor q.2
      (TauCeti.Manifold.tangentSpaceProdEquiv q u).2
      (TauCeti.Manifold.tangentSpaceProdEquiv q v).2 = 0 := by
    rw [CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ q.2
      (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space q.2)]
    simp
  rw [TauCeti.Manifold.isWarpedProduct_one.ricciTensor_eq contMDiff_const q u v, hric_B, hric_F]
  simp [TauCeti.Manifold.hessian_const, TauCeti.Manifold.laplaceBeltrami_const,
    TauCeti.Manifold.mgradient_const]

/-- **Counterexample to the fiber-dimension soliton-type criterion on warped products**: on
`M = ℝ ×₁ EuclideanSpace ℝ (Fin 2)` (`f = 1`, `dim B = 1`, `dim F = 2`, `dim M = 3`),
`ξ(t, y) = (t, y)` is concurrent and solves `IsConformalRicciSoliton` with `λ = -1 / 12 < 0`
(expanding) and `p = -17 / 6`, yet `p(0, 0) / 2 + 1 / dim F + 1 = 1 / 12 > 0`. -/
theorem theorem_4_2_type_counterexample :
    let ξ_B : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ t
    let ξ_F : Π y : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y).symm y
    let ξ := TauCeti.Manifold.prodVectorField ξ_B ξ_F
    let lam : ℝ := -1 / 12
    let p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -17 / 6
    IsConcurrentField (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ ∧
      IsConformalRicciSoliton (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ lam p ∧
      lam < 0 ∧
      (0 : ℝ) < p (0, 0) / 2 +
        1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 1 := by
  intro ξ_B ξ_F ξ lam p
  obtain ⟨_, _, hconc, hric⟩ := prod_real_euclidean_concurrent_and_ricci
  have hsol : IsConformalRicciSoliton (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ lam p := by
    rw [isConformalRicciSoliton_iff]
    refine ⟨hconc.contMDiff, fun q u v ↦ ?_⟩
    have hlie : TauCeti.Manifold.lieDerivMetric
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ q u v = 2 * inner ℝ u v := by
      rw [TauCeti.Manifold.lieDerivMetric_apply, hconc.leviCivitaConnection_eq q u,
        hconc.leviCivitaConnection_eq q v]
      ring
    rw [hlie, hric q u v, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    simp only [lam, p]
    rw [show ((1 + 2 : ℕ) : ℝ) = 3 by norm_num]
    ring
  refine ⟨hconc, hsol, by norm_num [lam], ?_⟩
  rw [finrank_euclideanSpace_fin]
  norm_num [p]

/-- **Non-vacuity witness for warped-product concurrent conformal Ricci solitons**: on
`M = ℝ ×₁ EuclideanSpace ℝ (Fin 2)`, the radial product field `ξ(t, y) = (t, y)` satisfies all
hypotheses of `theorem_4_2_factor_eq_two`, `theorem_4_2_type_repaired`, `theorem_4_2_ricci_flat`,
and `theorem_4_2_gradient`. -/
theorem theorem_4_2_witness :
    let ξ_B : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ t
    let ξ_F : Π y : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y).symm y
    let ξ := TauCeti.Manifold.prodVectorField ξ_B ξ_F
    let f : ℝ → ℝ := fun _ ↦ 1
    let μ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -8 / 3
    1 ≤ Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) ∧
      TauCeti.Manifold.IsWarpedProduct 𝓘(ℝ, ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) f ∧
      IsConcurrentField 𝓘(ℝ, ℝ) ξ_B ∧
      IsConcurrentField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ξ_F ∧
      IsConcurrentField (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ ∧
      IsConformalRicciSolitonWithFactor
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ μ ∧
      IsConformalRicciSoliton
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ 0 p := by
  intro ξ_B ξ_F ξ f μ p
  obtain ⟨hB, hF, hconc, hric⟩ := prod_real_euclidean_concurrent_and_ricci
  have hsol_fact : IsConformalRicciSolitonWithFactor
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ μ := by
    rw [isConformalRicciSolitonWithFactor_iff]
    refine ⟨hconc.contMDiff, fun q u v ↦ ?_⟩
    have hlie : TauCeti.Manifold.lieDerivMetric
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ q u v = 2 * inner ℝ u v := by
      rw [TauCeti.Manifold.lieDerivMetric_apply, hconc.leviCivitaConnection_eq q u,
        hconc.leviCivitaConnection_eq q v]
      ring
    rw [hlie, hric q u v]
    simp only [μ]
    ring
  have hsol : IsConformalRicciSoliton
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ξ 0 p := by
    rw [isConformalRicciSoliton_def]
    refine hsol_fact.congr fun q ↦ ?_
    rw [conformalSolitonFactor_def, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
    norm_num [μ, p]
  refine ⟨?_, TauCeti.Manifold.isWarpedProduct_one, hB, hF, hconc, hsol_fact, hsol⟩
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  norm_num

end ProdExamples

end WarpedConcurrent

end Papers.arxiv_2104_00576
