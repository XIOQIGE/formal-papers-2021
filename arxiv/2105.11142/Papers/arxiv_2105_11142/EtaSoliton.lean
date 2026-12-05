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

public import PaperLib.Geometry.PseudoRiemannian.ConformalCalculus
public import PaperLib.Geometry.RobertsonWalker.PerfectFluid
public import Papers.arxiv_2105_11142.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Papers.arxiv_2105_11142.PerfectFluid
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Conformal `η`-Ricci–Yamabe Solitons and Laplace/Poisson Applications

This module formalizes Section 4 (conformal $\eta$-Ricci–Yamabe solitons in four-dimensional
perfect fluid spacetimes, the gradient Laplacian formula, its sharp repair and counterexample on
four-dimensional de Sitter space, and the radiation-fluid specialization) and Section 6 (harmonicity
under the Cauchy–Riemann equations, two-dimensional electrostatics, and the Poisson/Laplace
equations from Gauss's law for gravitation) of Roy, Dey, and Bhattacharyya, *Geometrical structure
in a perfect fluid spacetime with conformal Ricci-Yamabe soliton* (`arXiv:2105.11142`).

## Main declarations

- `etaSoliton_combined_eq`, `etaSoliton_expanded_eq`, `etaSoliton_trace_eq`: expanded conformal
  $\eta$-Ricci–Yamabe soliton identities and metric-trace contraction in a four-dimensional perfect
  fluid spacetime.
- `etaSoliton_self_eq_repaired`, `etaSoliton_lambda_eq_repaired`, `etaSoliton_mu_eq_repaired`,
  `theorem_4_1_repaired`, `theorem_4_1_eq_paper_rhs_iff`, `theorem_4_1_counterexample`: repaired
  self-contraction, $\Lambda$ and $\mu$ formulas, gradient Laplace–Beltrami equation, exact
  agreement locus with the paper's formula, and an explicit counterexample on `expFlatRWMetric`.
- `example_4_2_lambda`, `example_4_2_mu`, `example_4_2_witness`: radiation-fluid specialization
  ($\sigma = 3\rho$) and a non-vacuity witness on `expFlatRWMetric`.
- `partialX`, `partialX_def`, `partialY`, `partialY_def`, `cauchyRiemann_harmonic_fst`,
  `cauchyRiemann_harmonic_snd`, `cauchyRiemann_harmonic`, `electrostatics_of_potential`: planar
  partial derivatives, harmonicity from the Cauchy–Riemann equations, and curl-free / Poisson
  relations for two-dimensional electrostatic potentials.
- `poisson_of_gauss_law`, `laplace_of_empty_space`, `theorem_4_1_harmonic_iff`: gravitational
  Poisson and empty-space Laplace equations on pseudo-Riemannian manifolds and harmonicity
  characterization for conformal gradient $\eta$-Ricci–Yamabe solitons.

## Source correspondence

`main.tex` (`arXiv:2105.11142`):
- Section 4 (`\label{4.1}`–`\label{4.7}`, Theorem 4.1, Example 4.2): conformal
  $\eta$-Ricci–Yamabe soliton equations, repaired gradient Laplacian equation, counterexample, and
  radiation-fluid example.
- Section 6 (lines 398–412): Cauchy–Riemann harmonicity, two-dimensional electrostatic equations,
  and gravitational Gauss law / Poisson / Laplace equations.

## Formalization Notes

In Section 4 (`\label{4.4}`–`\label{4.7}` and Theorem 4.1), substituting
$r = 4\lambda + \kappa(\sigma - 3\rho)$ into $\beta r / 2$ yields
$2\beta\lambda + (\kappa/2)\beta(\sigma - 3\rho)$; the paper carries an extra factor of $2$ on
$\beta$ inside the $\kappa/2$ bracket of `\label{4.4}`, propagating a spurious
$-2\kappa\beta(\sigma - 3\rho)$ term into `\label{4.5}`–`\label{4.7}`. Under the exact algebra all
$\beta$-terms cancel from $\mu$ and $\Delta_g f$, giving
$\Delta_g f = -3(\mu + \kappa\alpha(\sigma + \rho))$ (`theorem_4_1_repaired`). The discrepancy
vanishes iff $\kappa\beta(\sigma - 3\rho) = 0$ (`theorem_4_1_eq_paper_rhs_iff`), which explains why
Example 4.2 ($\sigma = 3\rho$) is unaffected, and fails on the flat-fiber exponential
Robertson–Walker spacetime `expFlatRWMetric` (`theorem_4_1_counterexample`).
-/

public section

namespace Papers.arxiv_2105_11142

open Bundle CovariantDerivative FiberBundle Manifold RobertsonWalker TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Manifold RobertsonWalker Topology

noncomputable section

/-! ### 1. Section 4: Conformal `η`-Ricci–Yamabe Solitons in Perfect Fluid Spacetimes -/

section EtaSolitonUnitField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem unitTimelike_cov_self_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitTimelikeField g ξ)
    (x : M) (u : TangentSpace I x) :
    g x (cov ξ x u) (ξ x) = 0 := by
  have hconst : (fun y ↦ g y (ξ y) (ξ y)) = fun _ ↦ (-1 : ℝ) := funext hξ.norm_sq_eq
  have hd := hcov.mvfderiv_eq (hξ.contMDiff.mdifferentiableAt (by simp))
    (hξ.contMDiff.mdifferentiableAt (by simp)) u
  rw [hconst, mvfderiv_const, zero_apply, g.apply_comm x (ξ x)] at hd
  linarith

end EtaSolitonUnitField

section EtaSolitonGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞] [T2Space M]
  {ξ : Π x : M, TangentSpace I x} {lam κ Lambda mu : ℝ} {ρ σ α β p : M → ℝ}

/-- Combined conformal `η`-Ricci–Yamabe soliton equation in a four-dimensional perfect fluid
spacetime, obtained by substituting the perfect-fluid Ricci decomposition into the soliton
equation. -/
theorem etaSoliton_combined_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalEtaRicciYamabeSoliton g cov ξ Lambda mu α β p)
    (x : M) (u v : TangentSpace I x) :
    g x (cov ξ x u) v + g x u (cov ξ x v) +
      2 * α x * ((lam + κ * (σ x - ρ x) / 2) * g x u v +
        κ * (σ x + ρ x) * (metricDual g ξ x u * metricDual g ξ x v)) +
      (2 * Lambda - β x * g.scalarCurvature cov x - (p x + 1 / 2)) * g x u v +
      2 * mu * (metricDual g ξ x u * metricDual g ξ x v) = 0 := by
  have h := hsol.soliton_eq x u v
  rw [g.lieDerivMetric_apply, hpf.ricciTensor_eq x u v, fluidA_apply, fluidB_apply,
    hpf.finrank_eq_four, metricDual_apply, metricDual_apply] at h
  rw [metricDual_apply, metricDual_apply]
  norm_num at h
  linarith

/-- Expanded conformal `η`-Ricci–Yamabe soliton equation in a four-dimensional perfect fluid
spacetime, grouping the metric, `η ⊗ η`, and symmetrized covariant-derivative terms. -/
theorem etaSoliton_expanded_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalEtaRicciYamabeSoliton g cov ξ Lambda mu α β p)
    (x : M) (u v : TangentSpace I x) :
    (Lambda - β x * g.scalarCurvature cov x / 2 - (1 / 2 : ℝ) * (p x + 1 / 2) +
        α x * lam + α x * κ * (σ x - ρ x) / 2) * g x u v +
      (mu + α x * κ * (σ x + ρ x)) * (metricDual g ξ x u * metricDual g ξ x v) +
      (1 / 2 : ℝ) * (g x (cov ξ x u) v + g x u (cov ξ x v)) = 0 := by
  have h := etaSoliton_combined_eq hpf hsol x u v
  linarith

/-- Metric-trace contraction of the conformal `η`-Ricci–Yamabe soliton equation in a
four-dimensional perfect fluid spacetime, expressing `4 Lambda - mu` in terms of the fluid scalars
and `div ξ`. -/
theorem etaSoliton_trace_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalEtaRicciYamabeSoliton g cov ξ Lambda mu α β p) (x : M) :
    4 * Lambda - mu =
      4 * (2 * β x - α x) * lam + κ * (2 * β x - α x) * (σ x - 3 * ρ x) +
        2 * (p x + 1 / 2) - TauCeti.Manifold.divVec cov ξ x := by
  let c₁ : ℝ :=
    Lambda - β x * g.scalarCurvature cov x / 2 - (1 / 2 : ℝ) * (p x + 1 / 2) +
      α x * lam + α x * κ * (σ x - ρ x) / 2
  let c₂ : ℝ := mu + α x * κ * (σ x + ρ x)
  have hB :
      c₁ • (g x).toBilinForm +
        c₂ • ((metricDual g ξ x).toLinearMap.smulRight (metricDual g ξ x).toLinearMap) +
        (1 / 2 : ℝ) • g.lieDerivMetric cov ξ x = 0 := by
    ext u v
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, g.lieDerivMetric_apply] using
      etaSoliton_expanded_eq hpf hsol x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hB
  rw [LinearMap.BilinForm.metricTrace_zero, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, hpf.isUnitTimelike.metricTrace_metricDual_sq x,
    g.metricTrace_lieDerivMetric cov ξ x, TauCeti.finrank_tangentSpace,
    hpf.finrank_eq_four] at htr
  have hr := hpf.scalarCurvature_eq x
  dsimp only [c₁, c₂] at htr
  rw [hr] at htr
  norm_num at htr
  linarith

/-- Self-evaluation along the unit timelike velocity field `ξ` of the conformal `η`-Ricci–Yamabe
soliton equation in a four-dimensional perfect fluid spacetime, yielding the exact expression for
`Lambda - mu`. -/
theorem etaSoliton_self_eq_repaired
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalEtaRicciYamabeSoliton g cov ξ Lambda mu α β p) (x : M) :
    Lambda - mu =
      (2 * β x - α x) * lam +
        (κ / 2) * ((β x + α x) * σ x - 3 * (β x - α x) * ρ x) +
        (1 / 2 : ℝ) * (p x + 1 / 2) := by
  have h := etaSoliton_expanded_eq hpf hsol x (ξ x) (ξ x)
  have hcov0 := unitTimelike_cov_self_eq_zero hpf.isLeviCivita.isMetricCompatible
    hpf.isUnitTimelike x (ξ x)
  rw [hpf.isUnitTimelike.norm_sq_eq x, hpf.isUnitTimelike.metricDual_self x,
    g.apply_comm x (ξ x) (cov ξ x (ξ x)), hcov0, hpf.scalarCurvature_eq x] at h
  linarith

/-- Exact formula for the soliton constant `Lambda` in a four-dimensional perfect fluid spacetime
admitting a conformal `η`-Ricci–Yamabe soliton. -/
theorem etaSoliton_lambda_eq_repaired
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalEtaRicciYamabeSoliton g cov ξ Lambda mu α β p) (x : M) :
    Lambda =
      (2 * β x - α x) * lam +
        (κ / 2) * ((β x - α x) * σ x + (α x - 3 * β x) * ρ x) +
        (1 / 2 : ℝ) * (p x + 1 / 2) - TauCeti.Manifold.divVec cov ξ x / 3 := by
  calc Lambda = ((4 * Lambda - mu) - (Lambda - mu)) / 3 := by ring
    _ = _ := by
      rw [etaSoliton_trace_eq hpf hsol x, etaSoliton_self_eq_repaired hpf hsol x]
      ring

/-- Exact formula for the `η`-soliton constant `mu` in a four-dimensional perfect fluid spacetime
admitting a conformal `η`-Ricci–Yamabe soliton; all `β`-terms cancel identically. -/
theorem etaSoliton_mu_eq_repaired
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalEtaRicciYamabeSoliton g cov ξ Lambda mu α β p) (x : M) :
    mu = -κ * α x * (σ x + ρ x) - TauCeti.Manifold.divVec cov ξ x / 3 := by
  calc mu = Lambda - (Lambda - mu) := by ring
    _ = _ := by
      rw [etaSoliton_self_eq_repaired hpf hsol x, etaSoliton_lambda_eq_repaired hpf hsol x]
      ring

/-- Repaired Laplace–Beltrami equation satisfied by the smooth potential `f` of a conformal
gradient `η`-Ricci–Yamabe soliton in a four-dimensional perfect fluid spacetime:
`Δ_g f = -3 (mu + κ α (σ + ρ))`. -/
theorem theorem_4_1_repaired
    {f : M → ℝ}
    (hpf : IsPerfectFluidSpacetime g cov (PseudoRiemannian.grad g f) lam κ ρ σ)
    (hsol : IsConformalGradientEtaRicciYamabeSoliton g cov f Lambda mu α β p) (x : M) :
    PseudoRiemannian.laplaceBeltrami g cov f x = -3 * (mu + κ * α x * (σ x + ρ x)) := by
  have hsol' := (isConformalGradientEtaRicciYamabeSoliton_iff g cov f Lambda mu α β p).1 hsol
  have hmu := etaSoliton_mu_eq_repaired hpf hsol'.2 x
  rw [PseudoRiemannian.laplaceBeltrami_def]
  linarith

/-- For a conformal gradient `η`-Ricci–Yamabe soliton in a four-dimensional perfect fluid
spacetime, the exact Laplacian formula agrees with the un-repaired expression
`-3 (mu + κ (((2 β + 3 α) / 3) σ - (2 β - α) ρ))` at `x` if and only if
`κ β (σ - 3 ρ) = 0` at `x`. -/
theorem theorem_4_1_eq_paper_rhs_iff
    {f : M → ℝ}
    (hpf : IsPerfectFluidSpacetime g cov (PseudoRiemannian.grad g f) lam κ ρ σ)
    (hsol : IsConformalGradientEtaRicciYamabeSoliton g cov f Lambda mu α β p) (x : M) :
    PseudoRiemannian.laplaceBeltrami g cov f x =
        -3 * (mu + κ * (((2 * β x + 3 * α x) / 3) * σ x - (2 * β x - α x) * ρ x)) ↔
      κ * β x * (σ x - 3 * ρ x) = 0 := by
  rw [theorem_4_1_repaired hpf hsol x]
  have hdiff :
      -3 * (mu + κ * α x * (σ x + ρ x)) -
        (-3 * (mu + κ * (((2 * β x + 3 * α x) / 3) * σ x - (2 * β x - α x) * ρ x))) =
      2 * (κ * β x * (σ x - 3 * ρ x)) := by
    ring
  constructor <;> intro h <;> linarith

/-- Specialization of the soliton constant `Lambda` to a four-dimensional radiation fluid
(`σ = 3 ρ`). -/
theorem example_4_2_lambda
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalEtaRicciYamabeSoliton g cov ξ Lambda mu α β p)
    (hrad : IsRadiationFluid ρ σ) (x : M) :
    Lambda =
      (2 * β x - α x) * lam - κ * α x * ρ x + (1 / 2 : ℝ) * (p x + 1 / 2) -
        TauCeti.Manifold.divVec cov ξ x / 3 := by
  rw [etaSoliton_lambda_eq_repaired hpf hsol x, (isRadiationFluid_iff ρ σ).1 hrad x]
  ring

/-- Specialization of the `η`-soliton constant `mu` to a four-dimensional radiation fluid
(`σ = 3 ρ`). -/
theorem example_4_2_mu
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalEtaRicciYamabeSoliton g cov ξ Lambda mu α β p)
    (hrad : IsRadiationFluid ρ σ) (x : M) :
    mu = -4 * κ * α x * ρ x - TauCeti.Manifold.divVec cov ξ x / 3 := by
  rw [etaSoliton_mu_eq_repaired hpf hsol x, (isRadiationFluid_iff ρ σ).1 hrad x]
  ring

end EtaSolitonGeneral

/-! ### 2. Concrete Counterexample and Radiation-Fluid Witness on `expFlatRWMetric` -/

section ExpFlatWitnesses

private theorem finrank_expFlatRW_model :
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

private theorem contMDiff_negTime :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ -q.1.1) :=
  (contMDiff_subtype_val.comp contMDiff_fst).neg

private theorem grad_negTime_eq_expFlatRWUnitField :
    PseudoRiemannian.grad expFlatRWMetric
        (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ -q.1.1) =
      expFlatRWUnitField := by
  funext p
  symm
  rw [PseudoRiemannian.eq_grad_iff]
  intro u
  rw [expFlatRWMetric_def, expFlatRWUnitField_def]
  exact grwWarpedMetric_grwUnitTimeField_eq_mvfderiv_negTime (⊤ : Opens ℝ) expScale
    contMDiff_expScale expScale_pos
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) p u

private theorem isTorseFormingUnitTimelike_expFlatRWUnitField :
    IsTorseFormingUnitTimelike expFlatRWMetric expFlatRWMetric.leviCivitaConnection
      expFlatRWUnitField :=
  ⟨⟨contMDiff_expFlatRWUnitField, expFlatRWMetric_unitField_self⟩, fun p u ↦ by
    rw [metricDual_apply]
    exact expFlatRWUnitField_torseForming p u⟩

/-- Counterexample and non-vacuity witness on the four-dimensional flat-fiber exponential
Robertson–Walker (de Sitter) spacetime `expFlatRWMetric` with potential `f(t, y) = -t`,
`ξ = grad f = ∂_t`, `lam = 2`, `κ = 1`, `ρ = -1`, `σ = 1`, `α = 1`, `β = 1`, `Lambda = 0`,
`mu = -1`, `p = -9 / 2`. All perfect-fluid, torse-forming, and conformal gradient
`η`-Ricci–Yamabe soliton hypotheses hold, while `Δ_g f = 3` refutes the un-repaired right-hand
side `-5` (as well as the un-repaired expressions for `Lambda - mu`, `Lambda`, and `mu`) at every
spacetime point `x`. -/
theorem theorem_4_1_counterexample (x : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    let f : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ -q.1.1
    let g := expFlatRWMetric
    let cov := expFlatRWMetric.leviCivitaConnection
    let ξ := PseudoRiemannian.grad g f
    IsPerfectFluidSpacetime g cov ξ 2 1 (fun _ ↦ -1) (fun _ ↦ 1) ∧
      IsTorseFormingUnitTimelike g cov ξ ∧
      IsConformalGradientEtaRicciYamabeSoliton g cov f 0 (-1)
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ -(9 / 2)) ∧
      PseudoRiemannian.laplaceBeltrami g cov f x = 3 ∧
      PseudoRiemannian.laplaceBeltrami g cov f x ≠
        -3 * ((-1 : ℝ) + 1 * (((2 * 1 + 3 * 1) / 3) * 1 - (2 * 1 - 1) * (-1))) ∧
      (0 : ℝ) - (-1) ≠
        (2 * 1 - 1) * 2 + (1 / 2 : ℝ) * ((2 * 1 + 1) * 1 - 3 * (2 * 1 - 1) * (-1)) +
          (1 / 2 : ℝ) * (-(9 / 2) + 1 / 2) ∧
      (0 : ℝ) ≠
        (2 * 1 - 1) * 2 +
          (1 / 2 : ℝ) * (((2 * 1 - 3 * 1) / 3) * 1 - (2 * 1 - 1) * (-1)) +
          (1 / 2 : ℝ) * (-(9 / 2) + 1 / 2) - TauCeti.Manifold.divVec cov ξ x / 3 ∧
      (-1 : ℝ) ≠
        -(1 : ℝ) * (((2 * 1 + 3 * 1) / 3) * 1 - (2 * 1 - 1) * (-1)) -
          TauCeti.Manifold.divVec cov ξ x / 3 := by
  dsimp only
  have hgrad : PseudoRiemannian.grad expFlatRWMetric
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ -q.1.1) = expFlatRWUnitField :=
    grad_negTime_eq_expFlatRWUnitField
  have htf : IsTorseFormingUnitTimelike expFlatRWMetric expFlatRWMetric.leviCivitaConnection
      (PseudoRiemannian.grad expFlatRWMetric
        (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ -q.1.1)) := by
    rw [hgrad]
    exact isTorseFormingUnitTimelike_expFlatRWUnitField
  have hpf : IsPerfectFluidSpacetime expFlatRWMetric expFlatRWMetric.leviCivitaConnection
      (PseudoRiemannian.grad expFlatRWMetric
        (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ -q.1.1))
      2 1 (fun _ ↦ -1) (fun _ ↦ 1) := by
    refine ⟨finrank_expFlatRW_model, expFlatRWMetric.isLeviCivitaConnection_leviCivitaConnection,
      htf.toIsUnitTimelikeField, fun q u v ↦ ?_⟩
    rw [ricciTensor_expFlatRWMetric, scalarCurvature_expFlatRWMetric,
      perfectFluidStressEnergy_apply]
    ring
  have hsol : IsConformalGradientEtaRicciYamabeSoliton expFlatRWMetric
      expFlatRWMetric.leviCivitaConnection
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ -q.1.1)
      0 (-1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ -(9 / 2)) := by
    rw [isConformalGradientEtaRicciYamabeSoliton_iff]
    refine ⟨contMDiff_negTime, ⟨htf.contMDiff, fun q u v ↦ ?_⟩⟩
    rw [htf.lieDerivMetric_eq q u v, ricciTensor_expFlatRWMetric,
      scalarCurvature_expFlatRWMetric, finrank_expFlatRW_model, metricDual_apply,
      metricDual_apply]
    norm_num
    ring
  have hdiv : TauCeti.Manifold.divVec expFlatRWMetric.leviCivitaConnection
      (PseudoRiemannian.grad expFlatRWMetric
        (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ -q.1.1)) x = 3 := by
    rw [hgrad]
    exact divVec_expFlatRWUnitField x
  have hlap : PseudoRiemannian.laplaceBeltrami expFlatRWMetric
      expFlatRWMetric.leviCivitaConnection
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ -q.1.1) x = 3 := by
    rw [PseudoRiemannian.laplaceBeltrami_def, hdiv]
  refine ⟨hpf, htf, hsol, hlap, ?_, ?_, ?_, ?_⟩
  · rw [hlap]
    norm_num
  · norm_num
  · rw [hdiv]
    norm_num
  · rw [hdiv]
    norm_num

/-- Non-vacuity witness for the radiation-fluid specialization on the four-dimensional flat-fiber
exponential Robertson–Walker spacetime `expFlatRWMetric` with `ρ = σ = 0`, `lam = 3`, `κ = 1`,
`α = 1`, `β = 0`, `Lambda = 0`, `mu = -1`, and `p = 15 / 2`. -/
theorem example_4_2_witness :
    IsRadiationFluid (M := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
        (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsPerfectFluidSpacetime expFlatRWMetric expFlatRWMetric.leviCivitaConnection
        expFlatRWUnitField 3 1 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsTorseFormingUnitTimelike expFlatRWMetric expFlatRWMetric.leviCivitaConnection
        expFlatRWUnitField ∧
      IsConformalEtaRicciYamabeSoliton expFlatRWMetric expFlatRWMetric.leviCivitaConnection
        expFlatRWUnitField 0 (-1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 15 / 2) := by
  have htf := isTorseFormingUnitTimelike_expFlatRWUnitField
  refine ⟨(isRadiationFluid_iff _ _).2 fun _ ↦ by ring, ?_, htf, ?_⟩
  · refine ⟨finrank_expFlatRW_model, expFlatRWMetric.isLeviCivitaConnection_leviCivitaConnection,
      htf.toIsUnitTimelikeField, fun q u v ↦ ?_⟩
    rw [ricciTensor_expFlatRWMetric, scalarCurvature_expFlatRWMetric,
      perfectFluidStressEnergy_apply]
    ring
  · refine ⟨htf.contMDiff, fun q u v ↦ ?_⟩
    rw [htf.lieDerivMetric_eq q u v, ricciTensor_expFlatRWMetric,
      scalarCurvature_expFlatRWMetric, finrank_expFlatRW_model, metricDual_apply,
      metricDual_apply]
    norm_num
    ring

end ExpFlatWitnesses

/-! ### 3. Section 6: Cauchy–Riemann, Electrostatics, and Gravitational Poisson/Laplace -/

section PlanarCalculus

/-- First-coordinate partial derivative `∂_x f(p) = (Df)_p(1, 0)` of a scalar function on
`ℝ × ℝ`. -/
def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

@[simp, grind =]
theorem partialX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX f p = fderiv ℝ f p (1, 0) := by
  rfl

/-- Second-coordinate partial derivative `∂_y f(p) = (Df)_p(0, 1)` of a scalar function on
`ℝ × ℝ`. -/
def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

@[simp, grind =]
theorem partialY_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY f p = fderiv ℝ f p (0, 1) := by
  rfl

private theorem fderiv_directional_eq_sndFDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (p w₁ w₂ : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q w₂) p w₁ = fderiv ℝ (fderiv ℝ f) p w₁ w₂ := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) p := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
      (hf.contDiffAt (x := p)).fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hhas : HasFDerivAt (fun q ↦ fderiv ℝ f q w₂)
      ((ContinuousLinearMap.apply ℝ ℝ w₂).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ w₂).hasFDerivAt.comp p hdiff.hasFDerivAt
  rw [hhas.fderiv]
  rfl

private theorem partialX_partialY_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    partialX (partialY f) p = partialY (partialX f) p := by
  have hY : partialY f = fun q ↦ fderiv ℝ f q (0, 1) := funext (partialY_def f)
  have hX : partialX f = fun q ↦ fderiv ℝ f q (1, 0) := funext (partialX_def f)
  rw [partialX_def, partialY_def, hY, hX,
    fderiv_directional_eq_sndFDeriv hf p (1, 0) (0, 1),
    fderiv_directional_eq_sndFDeriv hf p (0, 1) (1, 0)]
  exact (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- If `v : ℝ × ℝ → ℝ` is `C²` and `(u, v)` satisfies the Cauchy–Riemann equations
`∂_x u = ∂_y v` and `∂_y u = -∂_x v`, then `u` satisfies the two-dimensional Laplace equation
`∂_x² u + ∂_y² u = 0`. -/
theorem cauchyRiemann_harmonic_fst {u v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v)
    (hcr₁ : ∀ p : ℝ × ℝ, partialX u p = partialY v p)
    (hcr₂ : ∀ p : ℝ × ℝ, partialY u p = -partialX v p) :
    ∀ p : ℝ × ℝ, partialX (partialX u) p + partialY (partialY u) p = 0 := by
  intro p
  have h1 : partialX u = partialY v := funext hcr₁
  have h2 : partialY u = fun q ↦ -partialX v q := funext hcr₂
  rw [h1, h2, partialY_def, fderiv_fun_neg, neg_apply, ← partialY_def,
    partialX_partialY_eq hv p]
  ring

/-- If `u : ℝ × ℝ → ℝ` is `C²` and `(u, v)` satisfies the Cauchy–Riemann equations
`∂_x u = ∂_y v` and `∂_y u = -∂_x v`, then `v` satisfies the two-dimensional Laplace equation
`∂_x² v + ∂_y² v = 0`. -/
theorem cauchyRiemann_harmonic_snd {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hcr₁ : ∀ p : ℝ × ℝ, partialX u p = partialY v p)
    (hcr₂ : ∀ p : ℝ × ℝ, partialY u p = -partialX v p) :
    ∀ p : ℝ × ℝ, partialX (partialX v) p + partialY (partialY v) p = 0 := by
  intro p
  have h1 : partialX v = fun q ↦ -partialY u q := funext fun q ↦ by linarith [hcr₂ q]
  have h2 : partialY v = partialX u := funext fun q ↦ (hcr₁ q).symm
  rw [h1, h2, partialX_def, fderiv_fun_neg, neg_apply, ← partialX_def,
    partialX_partialY_eq hu p]
  ring

/-- Both components of a `C²` pair `(u, v)` satisfying the Cauchy–Riemann equations are harmonic
on `ℝ × ℝ`. -/
theorem cauchyRiemann_harmonic {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hcr₁ : ∀ p : ℝ × ℝ, partialX u p = partialY v p)
    (hcr₂ : ∀ p : ℝ × ℝ, partialY u p = -partialX v p) :
    (∀ p : ℝ × ℝ, partialX (partialX u) p + partialY (partialY u) p = 0) ∧
      (∀ p : ℝ × ℝ, partialX (partialX v) p + partialY (partialY v) p = 0) :=
  ⟨cauchyRiemann_harmonic_fst hv hcr₁ hcr₂, cauchyRiemann_harmonic_snd hu hcr₁ hcr₂⟩

/-- A planar electrostatic field `(u, v) = (∂_x V, ∂_y V)` generated by a `C²` scalar potential
`V` with divergence `∂_x u + ∂_y v = L` is curl-free (`∂_x v - ∂_y u = 0`) and satisfies the
two-dimensional Poisson equation `∂_x² V + ∂_y² V = L`. -/
theorem electrostatics_of_potential {V u v L : ℝ × ℝ → ℝ}
    (hV : ContDiff ℝ 2 V) (hu : ∀ p : ℝ × ℝ, u p = partialX V p)
    (hv : ∀ p : ℝ × ℝ, v p = partialY V p) {p : ℝ × ℝ}
    (hdiv : partialX u p + partialY v p = L p) :
    partialX v p - partialY u p = 0 ∧
      partialX (partialX V) p + partialY (partialY V) p = L p := by
  refine ⟨?_, ?_⟩
  · rw [funext hu, funext hv, partialX_partialY_eq hV p, sub_self]
  · rwa [funext hu, funext hv] at hdiv

end PlanarCalculus

section GravityAndLaplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **Poisson's equation for gravity from Gauss's law**: if a smooth gravitational potential `V`
generates the field `F = -grad_g V` satisfying `div F = -4 π G rhoMass` at `x`, then
`Δ_g V(x) = 4 π G rhoMass(x)`. -/
theorem poisson_of_gauss_law
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    {F : Π y : M, TangentSpace I y}
    (hF : ∀ y : M, F y = -(PseudoRiemannian.grad g V y))
    {G : ℝ} {rhoMass : M → ℝ} {x : M}
    (hgauss : TauCeti.Manifold.divVec cov F x = -4 * Real.pi * G * rhoMass x) :
    PseudoRiemannian.laplaceBeltrami g cov V x = 4 * Real.pi * G * rhoMass x := by
  have hF_eq : F = (-1 : ℝ) • PseudoRiemannian.grad g V := by
    funext y
    simp [hF y]
  have hcovF : cov F x = (-1 : ℝ) • cov (PseudoRiemannian.grad g V) x := by
    rw [hF_eq]
    exact cov.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
      (PseudoRiemannian.mdifferentiableAt_grad g ((hV x).of_le (by simp)))
  have hdiv :
      TauCeti.Manifold.divVec cov F x = -PseudoRiemannian.laplaceBeltrami g cov V x := by
    rw [TauCeti.Manifold.divVec_def, hcovF, PseudoRiemannian.laplaceBeltrami_def,
      TauCeti.Manifold.divVec_def]
    change LinearMap.trace ℝ (TangentSpace I x)
        ((-1 : ℝ) • (cov (PseudoRiemannian.grad g V) x).toLinearMap) = _
    rw [map_smul, smul_eq_mul]
    ring
  linarith

/-- **Laplace's equation in empty space**: under Gauss's law for `F = -grad_g V`, vanishing mass
density `rhoMass x = 0` implies `Δ_g V(x) = 0`. -/
theorem laplace_of_empty_space
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V)
    {F : Π y : M, TangentSpace I y}
    (hF : ∀ y : M, F y = -(PseudoRiemannian.grad g V y))
    {G : ℝ} {rhoMass : M → ℝ} {x : M}
    (hgauss : TauCeti.Manifold.divVec cov F x = -4 * Real.pi * G * rhoMass x)
    (hempty : rhoMass x = 0) :
    PseudoRiemannian.laplaceBeltrami g cov V x = 0 := by
  rw [poisson_of_gauss_law hV hF hgauss, hempty, mul_zero]

/-- Harmonicity criterion for the potential of a conformal gradient `η`-Ricci–Yamabe soliton in a
four-dimensional perfect fluid spacetime: `Δ_g f(x) = 0` if and only if
`mu + κ α(x) (σ(x) + ρ(x)) = 0`. -/
theorem theorem_4_1_harmonic_iff
    [ContMDiffCovariantDerivative cov ∞] [T2Space M]
    {f : M → ℝ} {lam κ Lambda mu : ℝ} {ρ σ α β p : M → ℝ}
    (hpf : IsPerfectFluidSpacetime g cov (PseudoRiemannian.grad g f) lam κ ρ σ)
    (hsol : IsConformalGradientEtaRicciYamabeSoliton g cov f Lambda mu α β p) (x : M) :
    PseudoRiemannian.laplaceBeltrami g cov f x = 0 ↔
      mu + κ * α x * (σ x + ρ x) = 0 := by
  rw [theorem_4_1_repaired hpf hsol x]
  constructor <;> intro h <;> linarith

end GravityAndLaplace

end

end Papers.arxiv_2105_11142
