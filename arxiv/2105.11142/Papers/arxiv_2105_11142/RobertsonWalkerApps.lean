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

public import PaperLib.Geometry.RobertsonWalker.PerfectFluid
public import Papers.arxiv_2105_11142.ConformalSoliton
public import Papers.arxiv_2105_11142.EtaSoliton

import PaperLib.Geometry.PseudoRiemannian.BilinearDivergence
import Papers.arxiv_2105_11142.PerfectFluid
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Perfect Fluid Spacetimes and Four-Dimensional Robertson–Walker Applications

This module formalizes Section 5 of Roy, Dey, and Bhattacharyya, *Geometrical structure in a
perfect fluid spacetime with conformal Ricci-Yamabe soliton* (`arXiv:2105.11142`): the Ricci-tensor
characterization of four-dimensional perfect fluid spacetimes, the linear correspondence between
the Ricci coefficients `(A, B)` and the physical fluid scalars `(ρ, σ)` under Einstein's field
equation, the contracted second Bianchi coupling between `A` and `B`, the equivalence between
perfect-fluid four-dimensional generalized Robertson–Walker (GRW) spacetimes and classical
Robertson–Walker (RW) spacetimes (constant-curvature 3-dimensional Riemannian fiber), and the
application of Theorems 3.1, 3.3, 3.4, 3.5, and 4.1 (and Example 4.2) on four-dimensional
Robertson–Walker spacetimes.

## Main declarations

- `IsPerfectFluidRicci`, `isPerfectFluidRicci_def`, `isPerfectFluidRicci_iff`,
  `IsPerfectFluidSpacetime.isPerfectFluidRicci`, `isPerfectFluidSpacetime_of_ricciTensor_eq`,
  `exists_isPerfectFluidSpacetime_iff_isPerfectFluidRicci`: equivalence between Einstein's
  perfect-fluid field equation (`κ ≠ 0`) and the perfect-fluid Ricci form
  `Ric = A g + B η ⊗ η`, with explicit linear formulas for `ρ` and `σ` in terms of `A` and `B`.
- `perfectFluidRicci_bianchi_coupling`: differential constraint between `A` and `B` implied by the
  twice-contracted second Bianchi identity `2 div Ric = d(Scal)`.
- `IsRobertsonWalkerFiber`, `isRobertsonWalkerFiber_def`, `isRobertsonWalkerFiber_iff`,
  `grwWarpedMetric_isLorentzianMetric`, `grwUnitTimeField_isUnitTimelikeField`,
  `grwUnitTimeField_isTorseForming_of_timeDeriv_eq`, `grwUnitTimeField_isTorseForming_iff`:
  four-dimensional GRW Lorentzian structure and torse-forming characterization of `∂_t`.
- `grw_isPerfectFluidRicci_iff_isRobertsonWalker`,
  `grw_exists_isPerfectFluidSpacetime_iff_isRobertsonWalker`,
  `robertsonWalker_isPerfectFluidSpacetime`: characterization of four-dimensional perfect-fluid GRW
  spacetimes as Robertson–Walker spacetimes, with explicit Friedmann density and pressure formulas.
- `robertsonWalker_theorem_3_1`, `robertsonWalker_theorem_3_3`,
  `robertsonWalker_theorem_3_4_i_repaired`, `robertsonWalker_theorem_3_4_ii`,
  `robertsonWalker_theorem_3_5_repaired`,
  `robertsonWalker_theorem_3_5_div_of_const_psi_const_alpha`,
  `robertsonWalker_theorem_3_5_norm_sq`, `robertsonWalker_theorem_4_1_repaired`,
  `robertsonWalker_example_4_2`: verification of Theorems 3.1, 3.3, 3.4, 3.5, 4.1, and Example 4.2
  on four-dimensional Robertson–Walker spacetimes.

## Source correspondence

`main.tex` (`arXiv:2105.11142`), Section 5 (lines 387–397):
- GRW and RW metric definitions, global unit timelike field, and torse-forming characterization.
- Perfect-fluid Ricci tensor `R_{ij} = A g_{ij} + B u_i u_j`, linear relation to `(ρ, σ)` via
  Einstein's field equation, and Bianchi coupling `∇^m R_{im} = (1/2) ∇_i R`.
- Equivalence of four-dimensional perfect-fluid GRW spacetimes with Robertson–Walker spacetimes,
  and transfer of Theorems 3.1, 3.3, 3.4, 3.5, and 4.1.

## Formalization Notes

Section 5 itself introduces no additional errata; the transferred statements of Theorems 3.4(i),
3.5, and 4.1 on four-dimensional Robertson–Walker spacetimes use the sharp repaired statements from
Sections 3 and 4 (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2105_11142

open Bundle CovariantDerivative FiberBundle Manifold RobertsonWalker TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Manifold RobertsonWalker Topology

noncomputable section

/-! ### 1. Perfect-Fluid Ricci Form, Einstein Equation Equivalence, and Bianchi Coupling -/

section PerfectFluidRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A pseudo-Riemannian manifold with connection `cov` and vector field `ξ` has **perfect-fluid
Ricci form** along `ξ` if its Ricci tensor decomposes as `Ric = A g + B η ⊗ η` for scalar fields
`A, B : M → ℝ`, where `η = metricDual g ξ`. -/
def IsPerfectFluidRicci
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (ξ : Π x : M, TangentSpace I x) : Prop :=
  ∃ A B : M → ℝ, ∀ (x : M) (u v : TangentSpace I x),
    cov.ricciTensor x u v = A x * g x u v + B x * (metricDual g ξ x u * metricDual g ξ x v)

/-- Propositional unfolding of `IsPerfectFluidRicci`. -/
theorem isPerfectFluidRicci_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (ξ : Π x : M, TangentSpace I x) :
    IsPerfectFluidRicci g cov ξ ↔
      ∃ A B : M → ℝ, ∀ (x : M) (u v : TangentSpace I x),
        cov.ricciTensor x u v = A x * g x u v + B x * (metricDual g ξ x u * metricDual g ξ x v) :=
  Iff.rfl

/-- Characterization of `IsPerfectFluidRicci`. -/
@[simp, grind =]
theorem isPerfectFluidRicci_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (ξ : Π x : M, TangentSpace I x) :
    IsPerfectFluidRicci g cov ξ ↔
      ∃ A B : M → ℝ, ∀ (x : M) (u v : TangentSpace I x),
        cov.ricciTensor x u v = A x * g x u v + B x * (metricDual g ξ x u * metricDual g ξ x v) :=
  Iff.rfl

/-- Every four-dimensional perfect fluid spacetime has perfect-fluid Ricci form with
`A = fluidA lam κ ρ σ` and `B = fluidB κ ρ σ`. -/
theorem IsPerfectFluidSpacetime.isPerfectFluidRicci
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {ξ : Π x : M, TangentSpace I x} {lam κ : ℝ} {ρ σ : M → ℝ}
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ) :
    IsPerfectFluidRicci g cov ξ :=
  ⟨fluidA lam κ ρ σ, fluidB κ ρ σ, hpf.ricciTensor_eq⟩

/-- Scalar curvature of a four-dimensional manifold whose Ricci tensor has perfect-fluid form
`Ric = A g + B η ⊗ η` along a unit timelike field `ξ`: `r = 4 A - B`. -/
theorem scalarCurvature_eq_of_ricciTensor_perfectFluid
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {ξ : Π x : M, TangentSpace I x} {A B : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hξ : IsUnitTimelikeField g ξ)
    (hric : ∀ (x : M) (u v : TangentSpace I x),
      cov.ricciTensor x u v = A x * g x u v + B x * (metricDual g ξ x u * metricDual g ξ x v))
    (x : M) :
    g.scalarCurvature cov x = 4 * A x - B x := by
  have hB : cov.ricciTensor x =
      A x • (g x).toBilinForm +
        B x • ((metricDual g ξ x).toLinearMap.smulRight (metricDual g ξ x).toLinearMap) := by
    ext u v
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe] using hric x u v
  rw [g.scalarCurvature_def, hB, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, hξ.metricTrace_metricDual_sq x,
    TauCeti.finrank_tangentSpace, hdim]
  norm_num; ring

/-- Converse to the Einstein-to-Ricci reduction: on a four-dimensional spacetime with Levi-Civita
connection `cov`, unit timelike velocity field `ξ`, and Ricci tensor `Ric = A g + B η ⊗ η`,
for any cosmological constant `lam` and nonzero gravitational coupling `κ`, solving linearly
`ρ = (B - 2 A + 2 lam) / (2 κ)` and `σ = (B + 2 A - 2 lam) / (2 κ)` yields an exact
`IsPerfectFluidSpacetime`. -/
theorem isPerfectFluidSpacetime_of_ricciTensor_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {ξ : Π x : M, TangentSpace I x} {A B : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hcov : g.IsLeviCivitaConnection cov)
    (hξ : IsUnitTimelikeField g ξ)
    (hric : ∀ (x : M) (u v : TangentSpace I x),
      cov.ricciTensor x u v = A x * g x u v + B x * (metricDual g ξ x u * metricDual g ξ x v))
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    IsPerfectFluidSpacetime g cov ξ lam κ
      (fun x ↦ (B x - 2 * A x + 2 * lam) / (2 * κ))
      (fun x ↦ (B x + 2 * A x - 2 * lam) / (2 * κ)) := by
  refine ⟨hdim, hcov, hξ, fun x u v ↦ ?_⟩
  rw [hric x u v, scalarCurvature_eq_of_ricciTensor_perfectFluid hdim hξ hric x,
    perfectFluidStressEnergy_apply]
  field_simp [hκ]
  ring

/-- Linear equivalence between Einstein's perfect-fluid field equation (`κ ≠ 0`) and the
perfect-fluid Ricci form `Ric = A g + B η ⊗ η` in dimension four. -/
theorem exists_isPerfectFluidSpacetime_iff_isPerfectFluidRicci
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {ξ : Π x : M, TangentSpace I x}
    (hdim : Module.finrank ℝ E = 4) (hcov : g.IsLeviCivitaConnection cov)
    (hξ : IsUnitTimelikeField g ξ) (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    (∃ ρ σ : M → ℝ, IsPerfectFluidSpacetime g cov ξ lam κ ρ σ) ↔
      IsPerfectFluidRicci g cov ξ := by
  refine ⟨fun ⟨_, _, hpf⟩ ↦ hpf.isPerfectFluidRicci, fun hric ↦ ?_⟩
  obtain ⟨A, B, hAB⟩ := (isPerfectFluidRicci_iff g cov ξ).1 hric
  exact ⟨_, _, isPerfectFluidSpacetime_of_ricciTensor_eq hdim hcov hξ hAB lam hκ⟩

/-- Twice-contracted second Bianchi coupling for the scalars `(A, B)` of a four-dimensional
perfect-fluid Ricci tensor `Ric = A g + B η ⊗ η`: `A` and `B` satisfy
`2 dA(z) - dB(z) = 2 (dB(ξ) η(z) + B (div(ξ) η(z) + g(∇_ξ ξ, z)))`. -/
theorem perfectFluidRicci_bianchi_coupling
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {ξ : Π x : M, TangentSpace I x} {A B : M → ℝ}
    (hdim : Module.finrank ℝ E = 4) (hcov : g.IsLeviCivitaConnection cov)
    (hξ : IsUnitTimelikeField g ξ)
    (hric : ∀ (x : M) (u v : TangentSpace I x),
      cov.ricciTensor x u v = A x * g x u v + B x * (metricDual g ξ x u * metricDual g ξ x v))
    {x : M} (hA : MDiffAt A x) (hB : MDiffAt B x) (z : TangentSpace I x) :
    2 * mvfderiv I A x z - mvfderiv I B x z =
      2 * (mvfderiv I B x (ξ x) * metricDual g ξ x z +
        B x * (TauCeti.Manifold.divVec cov ξ x * metricDual g ξ x z +
          g x (cov ξ x (ξ x)) z)) := by
  have hbianchi :=
    hcov.isMetricCompatible.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
      hcov.torsion x z
  have hR_eq : (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) =
      fun y ↦ A y • g y + B y • (g y (ξ y)).smulRight (g y (ξ y)) := by
    funext y
    ext u v
    simpa only [LinearMap.toContinuousBilinearMap_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, metricDual_eq_apply_left] using hric y u v
  have hScal_eq : g.scalarCurvature cov = (4 : ℝ) • A - B :=
    funext fun y ↦ scalarCurvature_eq_of_ricciTensor_perfectFluid hdim hξ hric y
  have hξd : MDiffAt (T% ξ) x := hξ.contMDiff.mdifferentiableAt (by simp)
  have hS₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (A y • g y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hfn : (fun y ↦ (A y • g y) (σ y) (τ y)) = fun y ↦ A y * g y (σ y) (τ y) :=
      funext fun y ↦ by simp
    rw [hfn]
    exact hA.mul (g.mdifferentiableAt_apply hσ hτ)
  have hS₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (B y • (g y (ξ y)).smulRight (g y (ξ y))) (σ y) (τ y)) x :=
    fun σ τ hσ hτ ↦ by
      have hfn : (fun y ↦ (B y • (g y (ξ y)).smulRight (g y (ξ y))) (σ y) (τ y)) =
          fun y ↦ B y * (g y (ξ y) (σ y) * g y (ξ y) (τ y)) :=
        funext fun y ↦ by simp
      rw [hfn]
      exact hB.mul ((g.mdifferentiableAt_apply hξd hσ).mul (g.mdifferentiableAt_apply hξd hτ))
  have hdiv : g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x z =
      mvfderiv I A x z +
        (mvfderiv I B x (ξ x) * g x (ξ x) z +
          B x * (TauCeti.Manifold.divVec cov ξ x * g x (ξ x) z + g x (cov ξ x (ξ x)) z)) := by
    rw [hR_eq, PseudoRiemannian.divBilin_add g cov hS₁ hS₂ z,
      PseudoRiemannian.divBilin_smul_metric hcov.isMetricCompatible hA z,
      PseudoRiemannian.divBilin_rankOne hcov.isMetricCompatible hξd hB z]
  have hdScal : mvfderiv I (g.scalarCurvature cov) x z =
      4 * mvfderiv I A x z - mvfderiv I B x z := by
    rw [hScal_eq, mvfderiv_sub (hA.const_smul 4) hB, TauCeti.mvfderiv_const_smul_field]
    simp only [sub_apply, smul_apply, smul_eq_mul]
  rw [hdiv, hdScal, ← metricDual_eq_apply_left g ξ x z] at hbianchi
  linarith

end PerfectFluidRicci

/-! ### 2. Four-Dimensional GRW Spacetimes and Robertson–Walker Characterization -/

section RobertsonWalkerFiberDef

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF]

/-- A smooth Riemannian fiber `(F, g_F)` is a **Robertson–Walker fiber** if it has constant
sectional curvature `k ∈ ℝ`. -/
def IsRobertsonWalkerFiber (JF : ModelWithCorners ℝ EF HF) (F : Type*)
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] : Prop :=
  ∃ k : ℝ, (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k

/-- Propositional unfolding of `IsRobertsonWalkerFiber`. -/
theorem isRobertsonWalkerFiber_def (JF : ModelWithCorners ℝ EF HF) (F : Type*)
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] :
    IsRobertsonWalkerFiber JF F ↔
      ∃ k : ℝ, (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k :=
  Iff.rfl

/-- Characterization of `IsRobertsonWalkerFiber`. -/
@[simp, grind =]
theorem isRobertsonWalkerFiber_iff (JF : ModelWithCorners ℝ EF HF) (F : Type*)
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] :
    IsRobertsonWalkerFiber JF F ↔
      ∃ k : ℝ, (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k :=
  Iff.rfl

end RobertsonWalkerFiberDef

section GRWCharacterization

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]

private lemma finrank_grw_model (hdim : Module.finrank ℝ EF = 3) :
    Module.finrank ℝ (ℝ × EF) = 4 := by
  rw [Module.finrank_prod, Module.finrank_self, hdim]

omit [T2Space F] in
/-- Every four-dimensional generalized Robertson–Walker spacetime `U ×_f F` (with `dim F = 3`)
carries a smooth Lorentzian metric of signature `(-, +, +, +)`. -/
theorem grwWarpedMetric_isLorentzianMetric (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) :
    IsLorentzianMetric 3
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))) := by
  have h := isLorentzianMetric_grwWarpedMetric U f hf hf_pos
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))
  rwa [hdim] at h

omit [FiniteDimensional ℝ EF] [T2Space F] in
/-- The canonical time coordinate field `∂_t` on a GRW spacetime `U ×_f F` is a globally defined
smooth unit timelike vector field (making `U ×_f F` a time-oriented Lorentzian spacetime). -/
theorem grwUnitTimeField_isUnitTimelikeField
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) :
    IsUnitTimelikeField
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwUnitTimeField (JF := JF) U F) :=
  ⟨contMDiff_grwUnitTimeField (JF := JF) (F := F) U,
    grwWarpedMetric_grwUnitTimeField_self U f hf hf_pos
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))⟩

omit [T2Space F] in
/-- On a GRW spacetime `U ×_f F` whose scale factor satisfies `f' = f`, the unit timelike field
`∂_t` is torse-forming (`∇_X ∂_t = X + η(X) ∂_t`). -/
theorem grwUnitTimeField_isTorseForming_of_timeDeriv_eq
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf' : ∀ t : U, timeDeriv U f t = f t) :
    IsTorseFormingUnitTimelike
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) :=
  ⟨grwUnitTimeField_isUnitTimelikeField U f hf hf_pos, fun p u ↦ by
    rw [metricDual_apply]
    exact grwUnitTimeField_torseForming_of_timeDeriv_eq U f hf hf_pos
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)) hf' p u⟩

omit [T2Space F] in
/-- On a nonempty GRW spacetime `U ×_f F` with positive-dimensional fiber, `∂_t` satisfies the
normalized torse-forming equation `∇_X ∂_t = X + η(X) ∂_t` if and only if `f' = f` on `U`. -/
theorem grwUnitTimeField_isTorseForming_iff [Nonempty F] (hdim : 0 < Module.finrank ℝ EF)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) :
    IsTorseFormingUnitTimelike
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) ↔
      ∀ t : U, timeDeriv U f t = f t := by
  refine ⟨fun h ↦ ?_, grwUnitTimeField_isTorseForming_of_timeDeriv_eq U f hf hf_pos⟩
  refine (grwUnitTimeField_torseForming_iff U f hf hf_pos
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)) hdim).1 fun p u ↦ ?_
  simpa only [metricDual_apply] using h.cov_eq p u

/-- **4D GRW perfect-fluid Ricci $\iff$ Robertson–Walker**: a four-dimensional GRW spacetime
`U ×_f F` with nonempty open base `U ⊆ ℝ` and connected 3-dimensional Riemannian fiber `F` has
perfect-fluid Ricci form along `∂_t` if and only if `F` has constant sectional curvature. -/
theorem grw_isPerfectFluidRicci_iff_isRobertsonWalker
    (U : Opens ℝ) [Nonempty U] [PreconnectedSpace F] (hdim : Module.finrank ℝ EF = 3)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) :
    IsPerfectFluidRicci
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) ↔
      IsRobertsonWalkerFiber JF F := by
  rw [isPerfectFluidRicci_iff, isRobertsonWalkerFiber_iff]
  simpa only [metricDual_apply] using
    grwWarpedMetric_perfectFluidRicci_iff_hasConstantSectionalCurvature
      (JF := JF) (F := F) U hdim f hf hf_pos

/-- **4D GRW perfect-fluid Einstein solution $\iff$ Robertson–Walker**: for any cosmological
constant `lam` and nonzero gravitational coupling `κ`, a four-dimensional GRW spacetime `U ×_f F`
with nonempty open base `U ⊆ ℝ` and connected 3-dimensional Riemannian fiber `F` is a perfect fluid
spacetime along `∂_t` if and only if `F` has constant sectional curvature. -/
theorem grw_exists_isPerfectFluidSpacetime_iff_isRobertsonWalker
    (U : Opens ℝ) [Nonempty U] [PreconnectedSpace F] (hdim : Module.finrank ℝ EF = 3)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    (∃ ρ σ : U × F → ℝ, IsPerfectFluidSpacetime
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) lam κ ρ σ) ↔
      IsRobertsonWalkerFiber JF F :=
  (exists_isPerfectFluidSpacetime_iff_isPerfectFluidRicci
      (finrank_grw_model hdim)
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF)
          (V := fun y : F ↦ TangentSpace JF y))).isLeviCivitaConnection_leviCivitaConnection
      (grwUnitTimeField_isUnitTimelikeField U f hf hf_pos) lam hκ).trans
    (grw_isPerfectFluidRicci_iff_isRobertsonWalker U hdim f hf hf_pos)

/-- Every four-dimensional Robertson–Walker spacetime `U ×_f F` (whose 3-dimensional Riemannian
fiber has constant sectional curvature `k`) is a perfect fluid spacetime along `∂_t` for any
cosmological constant `lam` and nonzero gravitational constant `κ`, with Friedmann pressure
`ρ(t) = (lam - (k + (f'(t))^2 + 2 f(t) f''(t)) / f(t)^2) / κ` and Friedmann energy density
`σ(t) = ((3 k + 3 (f'(t))^2) / f(t)^2 - lam) / κ`. -/
theorem robertsonWalker_isPerfectFluidSpacetime
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    IsPerfectFluidSpacetime
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) lam κ
      (fun p ↦ (lam - (k + (timeDeriv U f p.1) ^ 2 +
        2 * f p.1 * timeDeriv U (timeDeriv U f) p.1) / f p.1 ^ 2) / κ)
      (fun p ↦ ((3 * k + 3 * (timeDeriv U f p.1) ^ 2) / f p.1 ^ 2 - lam) / κ) := by
  have hF : ∀ (y : F) (u₂ v₂ : TangentSpace JF y),
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y u₂ v₂ =
        (2 * k) * inner ℝ u₂ v₂ := by
    intro y u₂ v₂
    have hric := (hk.hasSectionalCurvatureAt y).ricciTensor_eq
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero JF)
    have h := congr($hric u₂ v₂)
    have hdim_y : Module.finrank ℝ (TangentSpace JF y) = 3 := hdim
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, hdim_y] at h
    rw [h]; ring
  have hric := grwWarpedMetric_ricciTensor_perfectFluid_of_ricciTensor_fiber
    (JF := JF) (F := F) hdim U f hf hf_pos k hF
  have hpf := isPerfectFluidSpacetime_of_ricciTensor_eq (finrank_grw_model hdim)
    (grwWarpedMetric U f hf hf_pos
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := JF) (n := ∞) (F := EF)
        (V := fun y : F ↦ TangentSpace JF y))).isLeviCivitaConnection_leviCivitaConnection
    (grwUnitTimeField_isUnitTimelikeField U f hf hf_pos)
    (fun p u v ↦ by simpa only [metricDual_apply] using hric p u v) lam hκ
  have hρ_eq :
      (fun p : U × F ↦ ((2 * k + 2 * (timeDeriv U f p.1) ^ 2 -
          2 * f p.1 * timeDeriv U (timeDeriv U f) p.1) / f p.1 ^ 2 -
        2 * ((2 * k + f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          2 * (timeDeriv U f p.1) ^ 2) / f p.1 ^ 2) + 2 * lam) / (2 * κ)) =
      fun p : U × F ↦ (lam - (k + (timeDeriv U f p.1) ^ 2 +
        2 * f p.1 * timeDeriv U (timeDeriv U f) p.1) / f p.1 ^ 2) / κ := by
    funext p
    have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
    field_simp [hκ, hf0]; ring
  have hσ_eq :
      (fun p : U × F ↦ ((2 * k + 2 * (timeDeriv U f p.1) ^ 2 -
          2 * f p.1 * timeDeriv U (timeDeriv U f) p.1) / f p.1 ^ 2 +
        2 * ((2 * k + f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          2 * (timeDeriv U f p.1) ^ 2) / f p.1 ^ 2) - 2 * lam) / (2 * κ)) =
      fun p : U × F ↦ ((3 * k + 3 * (timeDeriv U f p.1) ^ 2) / f p.1 ^ 2 - lam) / κ := by
    funext p
    have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
    field_simp [hκ, hf0]; ring
  rwa [hρ_eq, hσ_eq] at hpf

end GRWCharacterization

/-! ### 3. Section 5 Applications: Theorems 3.1, 3.3, 3.4, 3.5, and 4.1 on 4D RW Spacetimes -/

section RobertsonWalkerApplications

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]

omit [T2Space F] in
private lemma grad_negTime_grw
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) :
    PseudoRiemannian.grad
        (grwWarpedMetric U f hf hf_pos
          (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
            (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
        (fun q : U × F ↦ -q.1.1) =
      grwUnitTimeField (JF := JF) U F := by
  funext p
  symm
  rw [PseudoRiemannian.eq_grad_iff]
  intro u
  exact grwWarpedMetric_grwUnitTimeField_eq_mvfderiv_negTime U f hf hf_pos
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)) p u

/-- **Section 5 / Theorem 3.1 on a 4D Robertson–Walker spacetime**: for any four-dimensional
Robertson–Walker spacetime `U ×_f F` with `f' = f` (making `∂_t` torse-forming), a self-potential
conformal Ricci–Yamabe soliton `(g, ∂_t, Lambda, α, β)` satisfies the exact formula for `Lambda`
and is expanding, steady, or shrinking according to the sign of that expression. -/
theorem robertsonWalker_theorem_3_1
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf' : ∀ t : U, timeDeriv U f t = f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) {Lambda : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) Lambda α β p)
    (q : U × F) :
    let ρ : U × F → ℝ := fun x ↦ (lam - (k + (timeDeriv U f x.1) ^ 2 +
      2 * f x.1 * timeDeriv U (timeDeriv U f) x.1) / f x.1 ^ 2) / κ
    let σ : U × F → ℝ := fun x ↦ ((3 * k + 3 * (timeDeriv U f x.1) ^ 2) / f x.1 ^ 2 - lam) / κ
    let expr : ℝ := (κ / 2) * ((α q + β q) * σ q + 3 * (α q - β q) * ρ q) +
      (2 * β q - α q) * lam + (1 / 2 : ℝ) * (p q + 1 / 2)
    Lambda = expr ∧
      (IsExpandingSoliton Lambda ↔ 0 < expr) ∧
      (IsSteadySoliton Lambda ↔ expr = 0) ∧
      (IsShrinkingSoliton Lambda ↔ expr < 0) := by
  have hpf := robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F)
    hdim U f hf hf_pos k hk lam hκ
  have htf := grwUnitTimeField_isTorseForming_of_timeDeriv_eq (JF := JF) (F := F)
    U f hf hf_pos hf'
  exact ⟨theorem_3_1_lambda_eq hpf htf hsol q,
    theorem_3_1_expanding_iff hpf htf hsol q,
    theorem_3_1_steady_iff hpf htf hsol q,
    theorem_3_1_shrinking_iff hpf htf hsol q⟩

/-- **Section 5 / Theorem 3.3 on a 4D Robertson–Walker spacetime**: on a four-dimensional
Robertson–Walker spacetime `U ×_f F` with `f' = f` admitting a conformal Ricci–Yamabe soliton with
nowhere-vanishing `α`, the potential `V` is conformal Killing if and only if the spacetime is
Einstein. -/
theorem robertsonWalker_theorem_3_3
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf' : ∀ t : U, timeDeriv U f t = f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    {V : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q}
    {Lambda : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V Lambda α β p)
    (hα : ∀ q : U × F, α q ≠ 0) :
    PseudoRiemannian.IsConformalKilling
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V ↔
    PseudoRiemannian.IsEinstein
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      :=
  theorem_3_3
    (robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F) hdim U f hf hf_pos k hk 0
      one_ne_zero)
    (grwUnitTimeField_isTorseForming_of_timeDeriv_eq (JF := JF) (F := F) U f hf hf_pos hf') hsol hα

/-- **Section 5 / Theorem 3.4(i) (repaired) on a 4D Robertson–Walker spacetime**: a conformal
Killing potential `V` of a conformal Ricci–Yamabe soliton on a four-dimensional Robertson–Walker
spacetime is proper conformal Killing if and only if its conformal factor expression is
non-constant. -/
theorem robertsonWalker_theorem_3_4_i_repaired
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0)
    {V : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q}
    {Lambda : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V Lambda α β p)
    (hck : PseudoRiemannian.IsConformalKilling
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V) :
    let ρ : U × F → ℝ := fun x ↦ (lam - (k + (timeDeriv U f x.1) ^ 2 +
      2 * f x.1 * timeDeriv U (timeDeriv U f) x.1) / f x.1 ^ 2) / κ
    let σ : U × F → ℝ := fun x ↦ ((3 * k + 3 * (timeDeriv U f x.1) ^ 2) / f x.1 ^ 2 - lam) / κ
    PseudoRiemannian.IsProperConformalKilling
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V ↔
      ¬ ∃ c : ℝ, ∀ x : U × F,
        (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) +
          (2 * β x - α x) * lam - Lambda + (1 / 2 : ℝ) * (p x + 1 / 2) = c :=
  theorem_3_4_i_repaired
    (robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F) hdim U f hf hf_pos k hk lam hκ)
    hsol hck

/-- **Section 5 / Theorem 3.4(ii) on a 4D Robertson–Walker spacetime**: on a four-dimensional
Robertson–Walker spacetime `U ×_f F` with `f' = f`, any conformal Killing potential `V` of a
conformal Ricci–Yamabe soliton with constant `(α, β, p)` is homothetic. -/
theorem robertsonWalker_theorem_3_4_ii
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf' : ∀ t : U, timeDeriv U f t = f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    {V : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q}
    {Lambda : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V Lambda α β p)
    (hck : PseudoRiemannian.IsConformalKilling
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V)
    (hconst : ∃ a₀ b₀ p₀ : ℝ, (∀ q, α q = a₀) ∧ (∀ q, β q = b₀) ∧ (∀ q, p q = p₀)) :
    PseudoRiemannian.IsHomothetic
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V :=
  theorem_3_4_ii_homothetic
    (robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F) hdim U f hf hf_pos k hk 0
      one_ne_zero)
    (grwUnitTimeField_isTorseForming_of_timeDeriv_eq (JF := JF) (F := F) U f hf hf_pos hf')
    hsol hck hconst

/-- **Section 5 / Theorem 3.5 (repaired divergence) on a 4D Robertson–Walker spacetime**: sharp
repaired formula for `(div F)(y)` on a four-dimensional Robertson–Walker spacetime with `f' = f`
and smooth `(α, β, p)`. -/
theorem robertsonWalker_theorem_3_5_repaired
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf' : ∀ t : U, timeDeriv U f t = f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0)
    {V : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q}
    {Lambda : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V Lambda α β p)
    (hα : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ α)
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ β)
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ p)
    (q : U × F) (y : TangentSpace (𝓘(ℝ, ℝ).prod JF) q) :
    let g := grwWarpedMetric U f hf hf_pos
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := JF) (n := ∞) (F := EF) (V := fun z : F ↦ TangentSpace JF z))
    let cov := g.leviCivitaConnection
    let ξ := grwUnitTimeField (JF := JF) U F
    let ρ : U × F → ℝ := fun x ↦ (lam - (k + (timeDeriv U f x.1) ^ 2 +
      2 * f x.1 * timeDeriv U (timeDeriv U f) x.1) / f x.1 ^ 2) / κ
    let σ : U × F → ℝ := fun x ↦ ((3 * k + 3 * (timeDeriv U f x.1) ^ 2) / f x.1 ^ 2 - lam) / κ
    PseudoRiemannian.divSkewEndo g cov V q y =
      -fluidB κ ρ σ q * (3 * α q + metricDual g ξ q (V q)) * metricDual g ξ q y -
        fluidA lam κ ρ σ q * metricDual g V q y +
        3 * mvfderiv (𝓘(ℝ, ℝ).prod JF)
          (fun z ↦ Lambda - β z * g.scalarCurvature cov z / 2 - (1 / 2 : ℝ) * (p z + 1 / 2) +
            α z * fluidA lam κ ρ σ z) q y -
        mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun z ↦ α z * fluidB κ ρ σ z) q y -
        mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun z ↦ α z * fluidB κ ρ σ z) q (ξ q) *
          metricDual g ξ q y :=
  theorem_3_5_div_repaired
    (robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F) hdim U f hf hf_pos k hk lam hκ)
    (grwUnitTimeField_isTorseForming_of_timeDeriv_eq (JF := JF) (F := F) U f hf hf_pos hf')
    hsol hα hβ hp q y

/-- **Section 5 / Theorem 3.5 (exact divergence under constant `psi` and `α`) on a 4D
Robertson–Walker spacetime**. -/
theorem robertsonWalker_theorem_3_5_div_of_const_psi_const_alpha
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (hf' : ∀ t : U, timeDeriv U f t = f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0)
    {V : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q}
    {Lambda : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V Lambda α β p)
    (hconst :
      let g := grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun z : F ↦ TangentSpace JF z))
      let cov := g.leviCivitaConnection
      let ρ : U × F → ℝ := fun x ↦ (lam - (k + (timeDeriv U f x.1) ^ 2 +
        2 * f x.1 * timeDeriv U (timeDeriv U f) x.1) / f x.1 ^ 2) / κ
      let σ : U × F → ℝ := fun x ↦ ((3 * k + 3 * (timeDeriv U f x.1) ^ 2) / f x.1 ^ 2 - lam) / κ
      ∃ c₁ c₂ : ℝ,
        (∀ z : U × F, Lambda - β z * g.scalarCurvature cov z / 2 - (1 / 2 : ℝ) * (p z + 1 / 2) +
          α z * fluidA lam κ ρ σ z = c₁) ∧
        (∀ z : U × F, α z = c₂))
    (q : U × F) (y : TangentSpace (𝓘(ℝ, ℝ).prod JF) q) :
    let g := grwWarpedMetric U f hf hf_pos
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := JF) (n := ∞) (F := EF) (V := fun z : F ↦ TangentSpace JF z))
    let cov := g.leviCivitaConnection
    let ξ := grwUnitTimeField (JF := JF) U F
    let ρ : U × F → ℝ := fun x ↦ (lam - (k + (timeDeriv U f x.1) ^ 2 +
      2 * f x.1 * timeDeriv U (timeDeriv U f) x.1) / f x.1 ^ 2) / κ
    let σ : U × F → ℝ := fun x ↦ ((3 * k + 3 * (timeDeriv U f x.1) ^ 2) / f x.1 ^ 2 - lam) / κ
    PseudoRiemannian.divSkewEndo g cov V q y =
      -κ * (σ q + ρ q) * (3 * α q + metricDual g ξ q (V q)) * metricDual g ξ q y -
        (lam + κ * (σ q - ρ q) / 2) * metricDual g V q y :=
  theorem_3_5_div_of_const_psi_const_alpha
    (robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F) hdim U f hf hf_pos k hk lam hκ)
    (grwUnitTimeField_isTorseForming_of_timeDeriv_eq (JF := JF) (F := F) U f hf hf_pos hf')
    hsol hconst q y

/-- **Section 5 / Theorem 3.5 (squared-norm identity) on a 4D Robertson–Walker spacetime**. -/
theorem robertsonWalker_theorem_3_5_norm_sq
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    {V : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q}
    {Lambda : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      V Lambda α β p)
    (q : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) q) :
    let g := grwWarpedMetric U f hf hf_pos
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := JF) (n := ∞) (F := EF) (V := fun z : F ↦ TangentSpace JF z))
    let cov := g.leviCivitaConnection
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun z ↦ g z (V z) (V z)) q u +
      2 * g q (PseudoRiemannian.skewEndo g cov V q u) (V q) -
      g.lieDerivMetric cov V q u (V q) = 0 :=
  theorem_3_5_norm_sq
    (robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F) hdim U f hf hf_pos k hk 0
      one_ne_zero)
    hsol q u

/-- **Section 5 / Theorem 4.1 (repaired) on any 4D Robertson–Walker spacetime**: for an arbitrary
smooth positive scale factor `f`, the smooth potential `φ(t, y) = -t` satisfies
`grad φ = ∂_t`; if `(g, ∂_t, Lambda, mu, α, β)` is a conformal gradient `η`-Ricci–Yamabe soliton,
then `Δ_g φ = -3 (mu + κ α (σ + ρ))` (and explicitly equals `3 f'(t) / f(t)`). -/
theorem robertsonWalker_theorem_4_1_repaired
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) {Lambda mu : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalGradientEtaRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (fun q : U × F ↦ -q.1.1) Lambda mu α β p)
    (q : U × F) :
    let g := grwWarpedMetric U f hf hf_pos
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := JF) (n := ∞) (F := EF) (V := fun z : F ↦ TangentSpace JF z))
    let cov := g.leviCivitaConnection
    let ρ : U × F → ℝ := fun x ↦ (lam - (k + (timeDeriv U f x.1) ^ 2 +
      2 * f x.1 * timeDeriv U (timeDeriv U f) x.1) / f x.1 ^ 2) / κ
    let σ : U × F → ℝ := fun x ↦ ((3 * k + 3 * (timeDeriv U f x.1) ^ 2) / f x.1 ^ 2 - lam) / κ
    PseudoRiemannian.laplaceBeltrami g cov (fun x : U × F ↦ -x.1.1) q =
        -3 * (mu + κ * α q * (σ q + ρ q)) ∧
      PseudoRiemannian.laplaceBeltrami g cov (fun x : U × F ↦ -x.1.1) q =
        3 * (timeDeriv U f q.1 / f q.1) := by
  have hgrad := grad_negTime_grw (JF := JF) (F := F) U f hf hf_pos
  have hpf := robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F)
    hdim U f hf hf_pos k hk lam hκ
  rw [← hgrad] at hpf
  refine ⟨theorem_4_1_repaired hpf hsol q, ?_⟩
  rw [PseudoRiemannian.laplaceBeltrami_def, hgrad, divVec_grwUnitTimeField, hdim]
  norm_num

/-- **Section 5 / Example 4.2 on a 4D Robertson–Walker radiation fluid**: explicit formulas for
`Lambda` and `mu` on a four-dimensional Robertson–Walker spacetime satisfying the radiation
equation of state `σ = 3 ρ`. -/
theorem robertsonWalker_example_4_2
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (k : ℝ)
    (hk : (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k)
    (lam : ℝ) {κ : ℝ} (hκ : κ ≠ 0) {Lambda mu : ℝ} {α β p : U × F → ℝ}
    (hsol : IsConformalEtaRicciYamabeSoliton
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)))
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) Lambda mu α β p)
    (hrad :
      let ρ : U × F → ℝ := fun x ↦ (lam - (k + (timeDeriv U f x.1) ^ 2 +
        2 * f x.1 * timeDeriv U (timeDeriv U f) x.1) / f x.1 ^ 2) / κ
      let σ : U × F → ℝ := fun x ↦ ((3 * k + 3 * (timeDeriv U f x.1) ^ 2) / f x.1 ^ 2 - lam) / κ
      IsRadiationFluid ρ σ)
    (q : U × F) :
    let ρ : U × F → ℝ := fun x ↦ (lam - (k + (timeDeriv U f x.1) ^ 2 +
      2 * f x.1 * timeDeriv U (timeDeriv U f) x.1) / f x.1 ^ 2) / κ
    Lambda = (2 * β q - α q) * lam - κ * α q * ρ q + (1 / 2 : ℝ) * (p q + 1 / 2) -
        timeDeriv U f q.1 / f q.1 ∧
      mu = -4 * κ * α q * ρ q - timeDeriv U f q.1 / f q.1 := by
  have hpf := robertsonWalker_isPerfectFluidSpacetime (JF := JF) (F := F)
    hdim U f hf hf_pos k hk lam hκ
  have hdiv : TauCeti.Manifold.divVec
      (grwWarpedMetric U f hf hf_pos
        (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y))).leviCivitaConnection
      (grwUnitTimeField (JF := JF) U F) q = 3 * (timeDeriv U f q.1 / f q.1) := by
    rw [divVec_grwUnitTimeField, hdim]; norm_num
  have hL := example_4_2_lambda hpf hsol hrad q
  have hM := example_4_2_mu hpf hsol hrad q
  rw [hdiv] at hL hM
  refine ⟨by linarith, by linarith⟩

end RobertsonWalkerApplications

end

end Papers.arxiv_2105_11142
