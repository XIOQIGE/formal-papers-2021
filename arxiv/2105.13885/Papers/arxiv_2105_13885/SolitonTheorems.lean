module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumendu Roy, Santu Dey, Arindam
   Bhattacharyya, "Conformal Yamabe soliton and $*$-Yamabe soliton with torse forming potential
   vector field", arXiv:2105.13885v1, https://arxiv.org/abs/2105.13885. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13885.SolitonsAndConnections
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Soliton Classification Theorems for Torse-Forming Potential Vector Fields

This module formalizes Sections 3 and 4 of Roy–Dey–Bhattacharyya (`arXiv:2105.13885v1`) on
nondegenerate pseudo-Riemannian manifolds `(M, g)`:

- **Section 3 (Riemannian / Levi-Civita connection)**: `theorem_3_1` and its five
  specializations `corollary_3_2_{concircular,concurrent,recurrent,parallel,torqued}`.
- **Section 3 (Semi-symmetric metric connection $\bar{\nabla}$)**: `theorem_3_3` and
  `corollary_3_4_{concircular,concurrent,recurrent,parallel,torqued}`.
- **Section 3 (Projective semi-symmetric connection $\tilde{\nabla}$)**: `theorem_3_5` and
  `corollary_3_6_{concircular,concurrent,recurrent,parallel,torqued}`.
- **Section 4 ($*$-Yamabe soliton)**: `theorem_4_1` and
  `corollary_4_2_{concircular,concurrent,recurrent,parallel,torqued}`.
- **Errata disproofs for converse claims**: `conformal_and_star_yamabe_converse_counterexample`,
  `conformal_yamabe_converse_connections_counterexample`, and
  `conformal_and_star_yamabe_concurrent_converse_counterexample` exhibit genuine non-torse-forming
  potential vector fields on $\mathbb{R}^3 \setminus \{x = y = 0\}$ satisfying the conformal
  Yamabe and $*$-Yamabe soliton equations together with the corresponding scalar identities.

## Main declarations

- `Papers.«arxiv-2105.13885».theorem_3_1`, `corollary_3_2_concircular`,
  `corollary_3_2_concurrent`, `corollary_3_2_recurrent`, `corollary_3_2_parallel`,
  `corollary_3_2_torqued`.
- `Papers.«arxiv-2105.13885».theorem_3_3`, `corollary_3_4_concircular`,
  `corollary_3_4_concurrent`, `corollary_3_4_recurrent`, `corollary_3_4_parallel`,
  `corollary_3_4_torqued`.
- `Papers.«arxiv-2105.13885».theorem_3_5`, `corollary_3_6_concircular`,
  `corollary_3_6_concurrent`, `corollary_3_6_recurrent`, `corollary_3_6_parallel`,
  `corollary_3_6_torqued`.
- `Papers.«arxiv-2105.13885».theorem_4_1`, `corollary_4_2_concircular`,
  `corollary_4_2_concurrent`, `corollary_4_2_recurrent`, `corollary_4_2_parallel`,
  `corollary_4_2_torqued`.
- `Papers.«arxiv-2105.13885».conformal_and_star_yamabe_converse_counterexample`,
  `conformal_yamabe_converse_connections_counterexample`,
  `conformal_and_star_yamabe_concurrent_converse_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2105.13885v1`), Theorems 3.1, 3.3, 3.5, 4.1
  and Corollaries 3.2, 3.4, 3.6, 4.2 (`\eqref{3.1}`–`\eqref{4.4}`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2105_13885

section Section3And4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [IsManifold I ∞ M] [T2Space M] in
private lemma finrank_ne_zero_of_ne_zero {x : M} {v : TangentSpace I x} (hv : v ≠ 0) :
    (Module.finrank ℝ E : ℝ) ≠ 0 := by
  have : Nontrivial (TangentSpace I x) := ⟨⟨v, 0, hv⟩⟩
  have hpos : 0 < Module.finrank ℝ E := by
    rw [← TauCeti.finrank_tangentSpace (I := I) (x := x)]
    exact Module.finrank_pos
  exact Nat.cast_ne_zero.mpr hpos.ne'

omit [T2Space M] in
private lemma metricTrace_lieDerivMetric_torseForming
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {τ : Π x : M, TangentSpace I x} {φ : M → ℝ}
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.lieDerivMetric cov τ x) =
      2 * (Module.finrank ℝ E : ℝ) * φ x + 2 * α x (τ x) := by
  rw [g.metricTrace_lieDerivMetric cov τ x, divVec_def]
  have hcov : (cov τ x).toLinearMap =
      φ x • LinearMap.id + (α x).toLinearMap.smulRight (τ x) := by
    ext u
    simp [hτ.cov_eq x u]
  rw [hcov, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    TauCeti.finrank_tangentSpace, smul_eq_mul]
  change 2 * (φ x * (Module.finrank ℝ E : ℝ) + α x (τ x)) = _
  ring

omit [T2Space M] in
private lemma metricTrace_lieDerivMetric_semiSymmetric_torseForming
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x)
    {τ : Π x : M, TangentSpace I x} {φ : M → ℝ}
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (g.lieDerivMetric (semiSymmetricMetricConn g cov ρ) τ x) =
      2 * (Module.finrank ℝ E : ℝ) * φ x +
        2 * ((Module.finrank ℝ E : ℝ) - 1) * g x (τ x) (ρ x) + 2 * α x (τ x) := by
  rw [g.metricTrace_lieDerivMetric (semiSymmetricMetricConn g cov ρ) τ x, divVec_def]
  have hcov' : (semiSymmetricMetricConn g cov ρ τ x).toLinearMap =
      (φ x + g x (τ x) (ρ x)) • LinearMap.id +
        (α x).toLinearMap.smulRight (τ x) -
        ((g x).toBilinForm (τ x)).smulRight (ρ x) := by
    ext u
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, semiSymmetricMetricConn_apply, hτ.cov_eq x u,
      LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.toBilinForm_apply,
      add_smul]
    rw [g.apply_comm x u (τ x)]
    module
  rw [hcov', map_sub, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight, TauCeti.finrank_tangentSpace, smul_eq_mul]
  change 2 * ((φ x + g x (τ x) (ρ x)) * (Module.finrank ℝ E : ℝ) + α x (τ x) -
      g x (τ x) (ρ x)) = _
  ring

omit [T2Space M] in
private lemma metricTrace_lieDerivMetric_projSemiSymmetric_torseForming
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x)
    {τ : Π x : M, TangentSpace I x} {φ : M → ℝ}
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (g.lieDerivMetric (projSemiSymmetricConn g cov ρ) τ x) =
      2 * (Module.finrank ℝ E : ℝ) * φ x +
        2 * ((Module.finrank ℝ E : ℝ) - 1) * g x (τ x) (ρ x) + 2 * α x (τ x) := by
  have hn : ((Module.finrank ℝ E : ℝ) + 1) ≠ 0 := by positivity
  rw [g.metricTrace_lieDerivMetric (projSemiSymmetricConn g cov ρ) τ x, divVec_def]
  have hcov : (projSemiSymmetricConn g cov ρ τ x).toLinearMap =
      (φ x + ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * g x (τ x) (ρ x)) •
          LinearMap.id +
        (α x).toLinearMap.smulRight (τ x) -
        ((1 / ((Module.finrank ℝ E : ℝ) + 1)) • (g x).toBilinForm (ρ x)).smulRight (τ x) := by
    ext u
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, projSemiSymmetricConn_apply, hτ.cov_eq x u,
      LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul, add_smul]
    rw [g.apply_comm x (ρ x) u]
    module
  rw [hcov, map_sub, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight, TauCeti.finrank_tangentSpace, smul_eq_mul]
  change 2 * ((φ x +
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * g x (τ x) (ρ x)) *
      (Module.finrank ℝ E : ℝ) + α x (τ x) -
      (1 / ((Module.finrank ℝ E : ℝ) + 1)) * g x (ρ x) (τ x)) = _
  rw [g.apply_comm x (ρ x) (τ x)]
  field_simp [hn]
  ring

private lemma solitonType_iff_of_eq {lam val : ℝ} (h : lam = val) :
    (HasSolitonType lam .expanding ↔ 0 < val) ∧
      (HasSolitonType lam .steady ↔ val = 0) ∧
      (HasSolitonType lam .shrinking ↔ val < 0) := by
  subst h; simp

private lemma solitonConstClassification_of_eq {M : Type*} {lam : ℝ} {F : M → ℝ}
    (hpt : ∀ x : M, lam = F x) : SolitonConstClassification lam F :=
  ⟨hpt, fun x y ↦ (hpt x).symm.trans (hpt y), fun x ↦ solitonType_iff_of_eq (hpt x)⟩

private lemma conformalYamabeSoliton_metricTrace_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g cov τ lam p) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.lieDerivMetric cov τ x) +
      (2 * lam - 2 * g.scalarCurvature cov x -
        (p x + 2 / (Module.finrank ℝ E : ℝ))) * (Module.finrank ℝ E : ℝ) = 0 := by
  have hbil :
      g.lieDerivMetric cov τ x +
        (2 * lam - 2 * g.scalarCurvature cov x -
          (p x + 2 / (Module.finrank ℝ E : ℝ))) • (g x).toBilinForm = 0 := by
    ext u v
    simpa using hsol.soliton_eq x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbil
  rwa [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, LinearMap.BilinForm.metricTrace_zero,
    TauCeti.finrank_tangentSpace] at htr

/-! #### Conformal Yamabe Soliton with Respect to the Levi-Civita Connection -/

/-- **Theorem 3.1 (`arXiv:2105.13885v1`)**: If `(g, τ, λ)` is a conformal Yamabe soliton with
respect to a smooth connection `cov` (in particular, the Levi-Civita connection of `g`) and `τ` is
torse-forming with `(φ, α)`, then at every `x : M`,
`λ = r(x) - φ(x) - α_x(τ(x)) / n + (1 / 2) (p(x) + 2 / n)`.
In particular, this expression is constant on `M`, and the soliton is expanding, steady, or
shrinking according to whether it is positive, zero, or negative. -/
theorem theorem_3_1
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g cov τ lam p)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x - α x (τ x) / (Module.finrank ℝ E : ℝ) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) := by
  refine solitonConstClassification_of_eq fun x ↦ ?_
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := finrank_ne_zero_of_ne_zero (hτ.nowhere_vanishing x)
  have htr := conformalYamabeSoliton_metricTrace_eq hsol x
  rw [metricTrace_lieDerivMetric_torseForming g cov hτ x] at htr
  have hmul :
      (lam - (g.scalarCurvature cov x - φ x - α x (τ x) / (Module.finrank ℝ E : ℝ) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)))) *
        (2 * (Module.finrank ℝ E : ℝ)) = 0 := by
    field_simp [hn] at htr ⊢
    linarith
  have h2n : (2 * (Module.finrank ℝ E : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2n)

/-- **Corollary 3.2(i) (`arXiv:2105.13885v1`)**: Concircular (`α = 0`) specialization of
`theorem_3_1` for a smooth connection `cov` (in particular, the Levi-Civita connection of `g`). -/
theorem corollary_3_2_concircular
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g cov τ lam p)
    {φ : M → ℝ} (hτ : IsConcircular cov τ φ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x + (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) := by
  simpa [zero_div, sub_zero] using theorem_3_1 hsol hτ

/-- **Corollary 3.2(ii) (`arXiv:2105.13885v1`)**: Concurrent (`α = 0, φ = 1`) specialization of
`theorem_3_1` for a smooth connection `cov` (in particular, the Levi-Civita connection of `g`). -/
theorem corollary_3_2_concurrent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g cov τ lam p)
    (hτ : IsConcurrent cov τ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - 1 + (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) := by
  simpa [zero_div, sub_zero] using theorem_3_1 hsol hτ

/-- **Corollary 3.2(iii) (`arXiv:2105.13885v1`)**: Recurrent (`φ = 0`) specialization of
`theorem_3_1` for a smooth connection `cov` (in particular, the Levi-Civita connection of `g`). -/
theorem corollary_3_2_recurrent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g cov τ lam p)
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hτ : IsRecurrent cov τ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - α x (τ x) / (Module.finrank ℝ E : ℝ) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) := by
  simpa [sub_zero] using theorem_3_1 hsol hτ

/-- **Corollary 3.2(iv) (`arXiv:2105.13885v1`)**: Parallel (`φ = 0, α = 0`) specialization of
`theorem_3_1` for a smooth connection `cov` (in particular, the Levi-Civita connection of `g`). -/
theorem corollary_3_2_parallel
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g cov τ lam p)
    (hτ : IsParallel cov τ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x + (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) := by
  simpa [zero_div, sub_zero] using theorem_3_1 hsol hτ

/-- **Corollary 3.2(v) (`arXiv:2105.13885v1`)**: Torqued (`α(τ) = 0`) specialization of
`theorem_3_1` for a smooth connection `cov` (in particular, the Levi-Civita connection of `g`). -/
theorem corollary_3_2_torqued
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g cov τ lam p)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hτ : IsTorqued cov τ φ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x + (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) := by
  simpa [hτ.apply_self_eq_zero, zero_div, sub_zero] using theorem_3_1 hsol hτ.torseForming

/-! #### Conformal Yamabe Soliton with Respect to the Semi-Symmetric Metric Connection -/

/-- **Theorem 3.3 (`arXiv:2105.13885v1`)**: If `(g, τ, λ)` is a conformal Yamabe soliton with
respect to the semi-symmetric metric connection `∇̄` generated by smooth `ρ`, and `τ` is
torse-forming with respect to `cov` with `(φ, α)`, then at every `x : M`,
`λ = r(x) - φ(x) - 2(n - 1)a(x) + (1/2)(p(x) + 2/n) - ((n - 1)/n) g(τ(x), ρ(x)) - α_x(τ(x))/n`.
In particular, this expression is constant on `M`, and the soliton is expanding, steady, or
shrinking according to whether it is positive, zero, or negative. -/
theorem theorem_3_3
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov ρ) τ lam p)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) -
        α x (τ x) / (Module.finrank ℝ E : ℝ) := by
  refine solitonConstClassification_of_eq fun x ↦ ?_
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := finrank_ne_zero_of_ne_zero (hτ.nowhere_vanishing x)
  have htr := conformalYamabeSoliton_metricTrace_eq hsol x
  rw [metricTrace_lieDerivMetric_semiSymmetric_torseForming g cov ρ hτ x,
    scalarCurvature_semiSymmetricMetricConn hcov hρ x] at htr
  have hmul :
      (lam - (g.scalarCurvature cov x - φ x -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) -
        α x (τ x) / (Module.finrank ℝ E : ℝ))) *
        (2 * (Module.finrank ℝ E : ℝ)) = 0 := by
    field_simp [hn] at htr ⊢
    linarith
  have h2n : (2 * (Module.finrank ℝ E : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2n)

private lemma theorem_3_3_zero_alpha
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov ρ) τ lam p)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) (hα : ∀ x : M, α x (τ x) = 0) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) := by
  simpa [hα, zero_div, sub_zero] using theorem_3_3 hcov hρ hsol hτ

/-- **Corollary 3.4(i) (`arXiv:2105.13885v1`)**: Concircular (`α = 0`) specialization of
`theorem_3_3`. -/
theorem corollary_3_4_concircular
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov ρ) τ lam p)
    {φ : M → ℝ} (hτ : IsConcircular cov τ φ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) :=
  theorem_3_3_zero_alpha hcov hρ hsol hτ (fun _ ↦ rfl)

/-- **Corollary 3.4(ii) (`arXiv:2105.13885v1`)**: Concurrent (`α = 0, φ = 1`) specialization of
`theorem_3_3`. -/
theorem corollary_3_4_concurrent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov ρ) τ lam p)
    (hτ : IsConcurrent cov τ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - 1 -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) :=
  theorem_3_3_zero_alpha hcov hρ hsol hτ (fun _ ↦ rfl)

/-- **Corollary 3.4(iii) (`arXiv:2105.13885v1`)**: Recurrent (`φ = 0`) specialization of
`theorem_3_3`. -/
theorem corollary_3_4_recurrent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov ρ) τ lam p)
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hτ : IsRecurrent cov τ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) -
        α x (τ x) / (Module.finrank ℝ E : ℝ) := by
  simpa [sub_zero] using theorem_3_3 hcov hρ hsol hτ

/-- **Corollary 3.4(iv) (`arXiv:2105.13885v1`)**: Parallel (`φ = 0, α = 0`) specialization of
`theorem_3_3`. -/
theorem corollary_3_4_parallel
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov ρ) τ lam p)
    (hτ : IsParallel cov τ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) := by
  simpa [sub_zero] using theorem_3_3_zero_alpha hcov hρ hsol hτ (fun _ ↦ rfl)

/-- **Corollary 3.4(v) (`arXiv:2105.13885v1`)**: Torqued (`α(τ) = 0`) specialization of
`theorem_3_3`. -/
theorem corollary_3_4_torqued
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov ρ) τ lam p)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hτ : IsTorqued cov τ φ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) :=
  theorem_3_3_zero_alpha hcov hρ hsol hτ.torseForming hτ.apply_self_eq_zero

/-! #### Conformal Yamabe Soliton with Respect to the Projective Semi-Symmetric Connection -/

/-- **Theorem 3.5 (`arXiv:2105.13885v1`)**: If `(g, τ, λ)` is a conformal Yamabe soliton with
respect to the projective semi-symmetric connection `∇̃` generated by smooth `ρ`, and `τ` is
torse-forming with respect to `cov` with `(φ, α)`, then at every `x : M`,
`λ = r(x) - φ(x) + Tr_g(θ)(x) - (n - 1) Tr_g(ω)(x)`
`  + (1/2)(p(x) + 2/n) - ((n - 1)/n) g(τ(x), ρ(x)) - α_x(τ(x))/n`.
In particular, this expression is constant on `M`, and the soliton is expanding, steady, or
shrinking according to whether it is positive, zero, or negative. -/
theorem theorem_3_5
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (projSemiSymmetricConn g cov ρ) τ lam p)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) -
        α x (τ x) / (Module.finrank ℝ E : ℝ) := by
  refine solitonConstClassification_of_eq fun x ↦ ?_
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := finrank_ne_zero_of_ne_zero (hτ.nowhere_vanishing x)
  have htr := conformalYamabeSoliton_metricTrace_eq hsol x
  rw [metricTrace_lieDerivMetric_projSemiSymmetric_torseForming g cov ρ hτ x,
    scalarCurvature_projSemiSymmetricConn hcov hρ x] at htr
  have hmul :
      (lam - (g.scalarCurvature cov x - φ x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) -
        α x (τ x) / (Module.finrank ℝ E : ℝ))) *
        (2 * (Module.finrank ℝ E : ℝ)) = 0 := by
    field_simp [hn] at htr ⊢
    linarith
  have h2n : (2 * (Module.finrank ℝ E : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2n)

private lemma theorem_3_5_zero_alpha
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (projSemiSymmetricConn g cov ρ) τ lam p)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) (hα : ∀ x : M, α x (τ x) = 0) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) := by
  simpa [hα, zero_div, sub_zero] using theorem_3_5 hcov hρ hsol hτ

/-- **Corollary 3.6(i) (`arXiv:2105.13885v1`)**: Concircular (`α = 0`) specialization of
`theorem_3_5`. -/
theorem corollary_3_6_concircular
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (projSemiSymmetricConn g cov ρ) τ lam p)
    {φ : M → ℝ} (hτ : IsConcircular cov τ φ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) :=
  theorem_3_5_zero_alpha hcov hρ hsol hτ (fun _ ↦ rfl)

/-- **Corollary 3.6(ii) (`arXiv:2105.13885v1`)**: Concurrent (`α = 0, φ = 1`) specialization of
`theorem_3_5`. -/
theorem corollary_3_6_concurrent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (projSemiSymmetricConn g cov ρ) τ lam p)
    (hτ : IsConcurrent cov τ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - 1 +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) :=
  theorem_3_5_zero_alpha hcov hρ hsol hτ (fun _ ↦ rfl)

/-- **Corollary 3.6(iii) (`arXiv:2105.13885v1`)**: Recurrent (`φ = 0`) specialization of
`theorem_3_5`. -/
theorem corollary_3_6_recurrent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (projSemiSymmetricConn g cov ρ) τ lam p)
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hτ : IsRecurrent cov τ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) -
        α x (τ x) / (Module.finrank ℝ E : ℝ) := by
  simpa [sub_zero] using theorem_3_5 hcov hρ hsol hτ

/-- **Corollary 3.6(iv) (`arXiv:2105.13885v1`)**: Parallel (`φ = 0, α = 0`) specialization of
`theorem_3_5`. -/
theorem corollary_3_6_parallel
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (projSemiSymmetricConn g cov ρ) τ lam p)
    (hτ : IsParallel cov τ) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) := by
  simpa [sub_zero] using theorem_3_5_zero_alpha hcov hρ hsol hτ (fun _ ↦ rfl)

/-- **Corollary 3.6(v) (`arXiv:2105.13885v1`)**: Torqued (`α(τ) = 0`) specialization of
`theorem_3_5`. -/
theorem corollary_3_6_torqued
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    {τ : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalYamabeSoliton g (projSemiSymmetricConn g cov ρ) τ lam p)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hτ : IsTorqued cov τ φ α) :
    SolitonConstClassification lam fun x ↦
      g.scalarCurvature cov x - φ x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) +
        (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ)) -
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * g x (τ x) (ρ x) :=
  theorem_3_5_zero_alpha hcov hρ hsol hτ.torseForming hτ.apply_self_eq_zero

/-! #### $*$-Yamabe Soliton with Respect to the Levi-Civita Connection (Section 4) -/

/-- **Theorem 4.1 (`arXiv:2105.13885v1`)**: If `(g, τ, λ)` is a `$*$-Yamabe` soliton with respect to
a smooth connection `cov` (in particular, the Levi-Civita connection of `g`) and `(1, 1)`-tensor
field `φTensor`, and `τ` is torse-forming with `(φ, α)`, then at every `x : M`,
`λ = r*(x) - φ(x) - α_x(τ(x)) / n`.
In particular, this expression is constant on `M`, and the soliton is expanding, steady, or
shrinking according to whether it is positive, zero, or negative. -/
theorem theorem_4_1
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {φTensor : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {τ : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsStarYamabeSoliton g cov φTensor τ lam)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hτ : IsTorseForming cov τ φ α) :
    SolitonConstClassification lam fun x ↦
      starScalarCurvature g cov φTensor x - φ x - α x (τ x) / (Module.finrank ℝ E : ℝ) := by
  refine solitonConstClassification_of_eq fun x ↦ ?_
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := finrank_ne_zero_of_ne_zero (hτ.nowhere_vanishing x)
  have hbil :
      (1 / 2 : ℝ) • g.lieDerivMetric cov τ x =
        (starScalarCurvature g cov φTensor x - lam) • (g x).toBilinForm := by
    ext u v
    simpa using hsol.soliton_eq x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbil
  rw [LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace,
    metricTrace_lieDerivMetric_torseForming g cov hτ x] at htr
  have hmul :
      (lam - (starScalarCurvature g cov φTensor x - φ x -
        α x (τ x) / (Module.finrank ℝ E : ℝ))) * (Module.finrank ℝ E : ℝ) = 0 := by
    field_simp [hn] at htr ⊢
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hn)

/-- **Corollary 4.2(i) (`arXiv:2105.13885v1`)**: Concircular (`α = 0`) specialization of
`theorem_4_1`. -/
theorem corollary_4_2_concircular
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {φTensor : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {τ : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsStarYamabeSoliton g cov φTensor τ lam)
    {φ : M → ℝ} (hτ : IsConcircular cov τ φ) :
    SolitonConstClassification lam fun x ↦
      starScalarCurvature g cov φTensor x - φ x := by
  simpa [zero_div, sub_zero] using theorem_4_1 hsol hτ

/-- **Corollary 4.2(ii) (`arXiv:2105.13885v1`)**: Concurrent (`α = 0, φ = 1`) specialization of
`theorem_4_1`. -/
theorem corollary_4_2_concurrent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {φTensor : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {τ : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsStarYamabeSoliton g cov φTensor τ lam)
    (hτ : IsConcurrent cov τ) :
    SolitonConstClassification lam fun x ↦
      starScalarCurvature g cov φTensor x - 1 := by
  simpa [zero_div, sub_zero] using theorem_4_1 hsol hτ

/-- **Corollary 4.2(iii) (`arXiv:2105.13885v1`)**: Recurrent (`φ = 0`) specialization of
`theorem_4_1`. -/
theorem corollary_4_2_recurrent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {φTensor : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {τ : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsStarYamabeSoliton g cov φTensor τ lam)
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hτ : IsRecurrent cov τ α) :
    SolitonConstClassification lam fun x ↦
      starScalarCurvature g cov φTensor x - α x (τ x) / (Module.finrank ℝ E : ℝ) := by
  simpa [sub_zero] using theorem_4_1 hsol hτ

/-- **Corollary 4.2(iv) (`arXiv:2105.13885v1`)**: Parallel (`φ = 0, α = 0`) specialization of
`theorem_4_1`. -/
theorem corollary_4_2_parallel
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {φTensor : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {τ : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsStarYamabeSoliton g cov φTensor τ lam)
    (hτ : IsParallel cov τ) :
    SolitonConstClassification lam (starScalarCurvature g cov φTensor) := by
  simpa [zero_div, sub_zero] using theorem_4_1 hsol hτ

/-- **Corollary 4.2(v) (`arXiv:2105.13885v1`)**: Torqued (`α(τ) = 0`) specialization of
`theorem_4_1`. -/
theorem corollary_4_2_torqued
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {φTensor : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {τ : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsStarYamabeSoliton g cov φTensor τ lam)
    {φ : M → ℝ} {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} (hτ : IsTorqued cov τ φ α) :
    SolitonConstClassification lam fun x ↦
      starScalarCurvature g cov φTensor x - φ x := by
  simpa [hτ.apply_self_eq_zero, zero_div, sub_zero] using theorem_4_1 hsol hτ.torseForming

end Section3And4

/-! #### Errata Disproof for Converse Claims in Sections 3 and 4 -/

section ConverseCounterexample

open scoped TauCeti

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- Open subset `ℝ³ \ (z\text{-axis})` used to witness non-torse-forming Killing soliton
solutions. -/
def puncturedZAxis3 : Opens R3 where
  carrier := {p : R3 | p 0 ≠ 0 ∨ p 1 ≠ 0}
  is_open' :=
    (isOpen_ne_fun (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const).union
      (isOpen_ne_fun (EuclideanSpace.proj (1 : Fin 3)).continuous continuous_const)

/-- Constant-coefficient linear generator `rotField3Lin(x, y, z) = (-y, x, 0)` of infinitesimal
rotations around the `z`-axis in `ℝ³`. -/
def rotField3Lin : R3 →L[ℝ] R3 :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) -
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

private lemma rotField3Lin_apply (p : R3) (i : Fin 3) :
    rotField3Lin p i = match i with | 0 => -p 1 | 1 => p 0 | 2 => 0 := by
  fin_cases i <;>
    simp [rotField3Lin, sub_apply, ContinuousLinearMap.smulRight_apply]

private lemma puncturedZAxis3_curv_zero (x : puncturedZAxis3) :
    (CovariantDerivative.leviCivitaConnection I3 puncturedZAxis3).curvatureTensor x = 0 := by
  ext u v w
  let hloc : TauCeti.IsLocalRiemannianIsometry I3 I3 (Subtype.val : puncturedZAxis3 → _) :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun y ↦
        ⟨TauCeti.Manifold.tangentSpaceOpenEquiv y,
          (TauCeti.Manifold.mfderiv_subtype_val y).symm⟩
      inner_mfderiv := fun y a b ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val y, ContinuousLinearEquiv.coe_coe]
        exact (TauCeti.Manifold.inner_tangentSpace_open puncturedZAxis3 y a b).symm }
  have hnat := hloc.mfderiv_curvatureTensor x u v w
  have hflat :
      (CovariantDerivative.leviCivitaConnection I3 R3).curvatureTensor x.1 = 0 :=
    curvatureTensor_leviCivitaConnection_model_space x.1
  change mfderiv I3 I3 (Subtype.val : puncturedZAxis3 → R3) x
      ((CovariantDerivative.leviCivitaConnection I3 puncturedZAxis3).curvatureTensor x u v w) =
    _ at hnat
  rw [hflat, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply] at hnat
  rw [TauCeti.Manifold.mfderiv_subtype_val x, ContinuousLinearEquiv.coe_coe] at hnat
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x).injective
    (hnat.trans (map_zero _).symm)

private lemma puncturedZAxis3_linear_smooth (L : R3 →L[ℝ] R3) :
    CMDiff ∞ (T% fun x : puncturedZAxis3 ↦
      (tangentSpaceCastModel I3 x).symm (L x.1)) := by
  let τAmb : Π y : R3, TangentSpace I3 y :=
    fun y ↦ (tangentSpaceCastModel I3 y).symm (L y)
  have hτAmb_smooth : CMDiff ∞ (T% τAmb) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact L.contDiff
  have hτ_eq : ∀ x : puncturedZAxis3, (tangentSpaceCastModel I3 x).symm (L x.1) =
      mpullback I3 I3 Subtype.val τAmb x := by
    intro x
    rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val x, ContinuousLinearMap.inverse_equiv]
    apply (tangentSpaceOpenEquiv (I := I3) x).injective
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  refine (hτAmb_smooth.mpullback_vectorField contMDiff_subtype_val (fun x ↦ ?_) le_rfl).congr
    fun x ↦ ?_
  · rw [TauCeti.Manifold.mfderiv_subtype_val x]
    exact ContinuousLinearMap.isInvertible_equiv
  · change TotalSpace.mk' R3 x _ = TotalSpace.mk' R3 x _
    rw [hτ_eq x]

private lemma puncturedZAxis3_linear_cov_apply (L : R3 →L[ℝ] R3)
    (x : puncturedZAxis3) (v : TangentSpace I3 x) :
    let cov := CovariantDerivative.leviCivitaConnection I3 puncturedZAxis3
    let τ : Π y : puncturedZAxis3, TangentSpace I3 y :=
      fun y ↦ (tangentSpaceCastModel I3 y).symm (L y.1)
    cov τ x v = (tangentSpaceCastModel I3 x).symm
      (L (tangentSpaceCastModel I3 x v)) := by
  intro cov τ
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 puncturedZAxis3
  have hcov : g.IsLeviCivitaConnection cov :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I3 puncturedZAxis3
  let gAmb := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 R3
  have hg_amb : gAmb.restrictOpenTangentSpace puncturedZAxis3 = g :=
    ContMDiffNondegenerateMetric.ofRiemannianBundle_restrictOpenTangentSpace puncturedZAxis3
  let covAmb := CovariantDerivative.leviCivitaConnection I3 R3
  have hcovAmb : gAmb.IsLeviCivitaConnection covAmb :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I3 R3
  let τAmb : Π y : R3, TangentSpace I3 y := fun y ↦ (tangentSpaceCastModel I3 y).symm (L y)
  have hτAmb_smooth : CMDiff ∞ (T% τAmb) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact L.contDiff
  have hτ_eq : τ = mpullback I3 I3 Subtype.val τAmb := by
    funext y
    rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val y, ContinuousLinearMap.inverse_equiv]
    apply (tangentSpaceOpenEquiv (I := I3) y).injective
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  have hres : (gAmb.restrictOpenTangentSpace puncturedZAxis3).IsLeviCivitaConnection cov := by
    rw [hg_amb]; exact hcov
  have htr :=
    ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
      (g := gAmb) (U := puncturedZAxis3) (cov := covAmb) (covU := cov) hres hcovAmb
      ((hτAmb_smooth.mdifferentiable (by simp)) x.1) v
  rw [← hτ_eq] at htr
  have hAmb : tangentSpaceCastModel I3 x.1
      (covAmb τAmb x.1 (tangentSpaceOpenEquiv (I := I3) x v)) =
      L (tangentSpaceCastModel I3 x.1 (tangentSpaceOpenEquiv (I := I3) x v)) := by
    have hτAmb_eq : (τAmb : R3 → R3) = L := rfl
    have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (V := τAmb) ((L.hasFDerivAt (x := x.1)).differentiableAt)
      (tangentSpaceCastModel I3 x.1 (tangentSpaceOpenEquiv (I := I3) x v))
    have hf : fderiv ℝ (τAmb : R3 → R3) x.1 = L := by
      rw [hτAmb_eq]
      exact (L.hasFDerivAt (x := x.1)).fderiv
    rw [hf] at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  have hcomb := (congrArg (tangentSpaceCastModel I3 x.1) htr).trans hAmb
  have hL : tangentSpaceCastModel I3 x.1 (tangentSpaceOpenEquiv (I := I3) x (cov τ x v)) =
      tangentSpaceCastModel I3 x (cov τ x v) :=
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply x (cov τ x v)
  have hR : tangentSpaceCastModel I3 x.1 (tangentSpaceOpenEquiv (I := I3) x v) =
      tangentSpaceCastModel I3 x v :=
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply x v
  rw [hL, hR] at hcomb
  exact (tangentSpaceCastModel I3 x).injective
    (hcomb.trans (ContinuousLinearEquiv.apply_symm_apply _ _).symm)

private lemma puncturedZAxis3_metric_apply (x : puncturedZAxis3)
    (a b : TangentSpace I3 x) :
    ContMDiffNondegenerateMetric.ofRiemannianBundle I3 puncturedZAxis3 x a b =
      inner ℝ (tangentSpaceCastModel I3 x a) (tangentSpaceCastModel I3 x b) := by
  rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    TauCeti.Manifold.inner_tangentSpace_open]
  change inner ℝ (tangentSpaceCastModel I3 x.1 (tangentSpaceOpenEquiv (I := I3) x a))
    (tangentSpaceCastModel I3 x.1 (tangentSpaceOpenEquiv (I := I3) x b)) = _
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

private lemma puncturedZAxis3_phiTensor_ne_zero (x : puncturedZAxis3) :
    ((tangentSpaceCastModel I3 x).symm.toLinearMap ∘ₗ
      rotField3Lin.toLinearMap ∘ₗ
      (tangentSpaceCastModel I3 x).toLinearMap) ≠ 0 := by
  intro hzero
  let e0 : TangentSpace I3 x :=
    (tangentSpaceCastModel I3 x).symm (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hval := congrArg (fun (L0 : TangentSpace I3 x →ₗ[ℝ] TangentSpace I3 x) ↦
    (tangentSpaceCastModel I3 x (L0 e0)) 1) hzero
  change (tangentSpaceCastModel I3 x ((tangentSpaceCastModel I3 x).symm
      (rotField3Lin (tangentSpaceCastModel I3 x e0)))) 1 = 0 at hval
  rw [ContinuousLinearEquiv.apply_symm_apply] at hval
  have he0 : tangentSpaceCastModel I3 x e0 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  rw [he0, rotField3Lin_apply] at hval
  simp at hval

private lemma puncturedZAxis3_starScalar_zero (x : puncturedZAxis3) :
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 puncturedZAxis3
    let cov := CovariantDerivative.leviCivitaConnection I3 puncturedZAxis3
    let φTensor : Π y : puncturedZAxis3, TangentSpace I3 y →ₗ[ℝ] TangentSpace I3 y :=
      fun y ↦ (tangentSpaceCastModel I3 y).symm.toLinearMap ∘ₗ
        rotField3Lin.toLinearMap ∘ₗ (tangentSpaceCastModel I3 y).toLinearMap
    starScalarCurvature g cov φTensor x = 0 := by
  intro g cov φTensor
  rw [starScalarCurvature_def]
  have hB : starRicciBilinForm cov φTensor x = 0 := by
    ext a b
    rw [starRicciBilinForm_apply, puncturedZAxis3_curv_zero x]
    simp
  rw [hB, LinearMap.BilinForm.metricTrace_zero]

private lemma puncturedZAxis3_zero_conns_soliton
    {τ : Π x : puncturedZAxis3, TangentSpace I3 x} {lam : ℝ} {p : puncturedZAxis3 → ℝ}
    (hsol : IsConformalYamabeSoliton
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I3 puncturedZAxis3)
      (CovariantDerivative.leviCivitaConnection I3 puncturedZAxis3) τ lam p) :
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 puncturedZAxis3
    let cov := CovariantDerivative.leviCivitaConnection I3 puncturedZAxis3
    let zeroSec : Π x : puncturedZAxis3, TangentSpace I3 x := 0
    (∃ (_ : ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov zeroSec) ∞),
        IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov zeroSec) τ lam p) ∧
      (∃ (_ : ContMDiffCovariantDerivative (projSemiSymmetricConn g cov zeroSec) ∞),
        IsConformalYamabeSoliton g (projSemiSymmetricConn g cov zeroSec) τ lam p) := by
  intro g cov zeroSec
  have hcov : g.IsLeviCivitaConnection cov :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I3 puncturedZAxis3
  have h0 : CMDiff ∞ (T% zeroSec) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I3 : puncturedZAxis3 → Type _)
  have hsm_inst : ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov zeroSec) ∞ :=
    contMDiffCovariantDerivative_semiSymmetricMetricConn g cov h0
  have hps_inst : ContMDiffCovariantDerivative (projSemiSymmetricConn g cov zeroSec) ∞ :=
    contMDiffCovariantDerivative_projSemiSymmetricConn g cov h0
  refine ⟨⟨hsm_inst, hsol.contMDiff, fun x u v ↦ ?_⟩,
    ⟨hps_inst, hsol.contMDiff, fun x u v ↦ ?_⟩⟩
  · have hsc : g.scalarCurvature (semiSymmetricMetricConn g cov zeroSec) x =
        g.scalarCurvature cov x := by
      rw [scalarCurvature_semiSymmetricMetricConn hcov h0 x, ssmcScalarA_eq]
      simp [zeroSec]
    have hlie : g.lieDerivMetric (semiSymmetricMetricConn g cov zeroSec) τ x u v =
        g.lieDerivMetric cov τ x u v := by
      simp [ContMDiffNondegenerateMetric.lieDerivMetric_apply, semiSymmetricMetricConn_apply,
        zeroSec]
    rw [hlie, hsc]
    exact hsol.soliton_eq x u v
  · have hsc : g.scalarCurvature (projSemiSymmetricConn g cov zeroSec) x =
        g.scalarCurvature cov x := by
      rw [scalarCurvature_projSemiSymmetricConn hcov h0 x, metricTrace_projTheta,
        metricTrace_projOmega_eq_projOmegaTrue]
      have htr0 :
          (g x).toBilinForm.metricTrace (g.nondegenerate x)
            (projOmegaTrue g cov zeroSec x) = 0 := by
        have hbil : projOmegaTrue g cov zeroSec x = 0 := by
          ext a b
          have hcov0 : cov zeroSec x = 0 := by rw [show zeroSec = 0 from rfl, cov.zero]; rfl
          simp [projOmegaTrue_apply, zeroSec, hcov0]
        rw [hbil, LinearMap.BilinForm.metricTrace_zero]
      rw [htr0]
      ring
    have hlie : g.lieDerivMetric (projSemiSymmetricConn g cov zeroSec) τ x u v =
        g.lieDerivMetric cov τ x u v := by
      simp [ContMDiffNondegenerateMetric.lieDerivMetric_apply, projSemiSymmetricConn_apply,
        zeroSec]
    rw [hlie, hsc]
    exact hsol.soliton_eq x u v

/-- **Errata disproof for Sections 3 and 4 (`Theorem 3.1`, `Theorem 4.1`, and
`Corollaries 3.2, 4.2`)**: on the open subset `U = {(x, y, z) ∈ ℝ³ | x ≠ 0 ∨ y ≠ 0}` equipped
with the flat Euclidean metric `g` and Levi-Civita connection `cov`, the nowhere-vanishing
rotational Killing vector field `τ(x, y, z) = (-y, x, 0)` satisfies
`IsConformalYamabeSoliton g cov τ 0 (fun _ ↦ -2/3)` (with `r = 0`, `λ = 0 = r + (1/2)(p + 2/3)`)
and `IsStarYamabeSoliton g cov φTensor τ 0` for a nonzero `(1, 1)`-tensor field `φTensor`
(with `r* = 0`, `λ = 0 = r*`), yet `τ` is not torse-forming for *any* pair `(φ, α)`
(and hence not concircular, concurrent, recurrent, parallel, or torqued). -/
theorem conformal_and_star_yamabe_converse_counterexample :
    let U := puncturedZAxis3
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 U
    let cov := CovariantDerivative.leviCivitaConnection I3 U
    let τ : Π x : U, TangentSpace I3 x :=
      fun x ↦ (tangentSpaceCastModel I3 x).symm (rotField3Lin x.1)
    let φTensor : Π x : U, TangentSpace I3 x →ₗ[ℝ] TangentSpace I3 x :=
      fun x ↦ (tangentSpaceCastModel I3 x).symm.toLinearMap ∘ₗ
        rotField3Lin.toLinearMap ∘ₗ (tangentSpaceCastModel I3 x).toLinearMap
    (∀ x : U, τ x ≠ 0) ∧
      (∀ x : U, φTensor x ≠ 0) ∧
      IsConformalYamabeSoliton g cov τ 0 (fun _ ↦ -(2 / 3 : ℝ)) ∧
      (∀ x : U, (0 : ℝ) = g.scalarCurvature cov x +
        (1 / 2 : ℝ) * (-(2 / 3 : ℝ) + 2 / (Module.finrank ℝ R3 : ℝ))) ∧
      IsStarYamabeSoliton g cov φTensor τ 0 ∧
      (∀ x : U, (0 : ℝ) = starScalarCurvature g cov φTensor x) ∧
      (∀ (φ : U → ℝ) (α : Π x : U, TangentSpace I3 x →L[ℝ] ℝ),
        ¬ IsTorseForming cov τ φ α) := by
  intro U g cov τ φTensor
  have hτ_smooth : CMDiff ∞ (T% τ) := puncturedZAxis3_linear_smooth rotField3Lin
  have hcov_apply (x : U) (v : TangentSpace I3 x) :
      cov τ x v = (tangentSpaceCastModel I3 x).symm
        (rotField3Lin (tangentSpaceCastModel I3 x v)) :=
    puncturedZAxis3_linear_cov_apply rotField3Lin x v
  have hKilling (x : U) (u v : TangentSpace I3 x) : g.lieDerivMetric cov τ x u v = 0 := by
    rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hcov_apply x u, hcov_apply x v,
      puncturedZAxis3_metric_apply, puncturedZAxis3_metric_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, rotField3Lin_apply]
    ring
  have hnz : ∀ x : U, τ x ≠ 0 := by
    intro x hzero
    rcases x.2 with hx0 | hx1
    · have hq := congrArg (fun q : TangentSpace I3 x ↦
        (tangentSpaceCastModel I3 x q) 1) hzero
      have hτ1 : (tangentSpaceCastModel I3 x (τ x)) 1 = x.1 0 := by
        dsimp [τ]; rw [ContinuousLinearEquiv.apply_symm_apply]; exact rotField3Lin_apply x.1 1
      rw [hτ1, map_zero] at hq
      exact hx0 hq
    · have hq := congrArg (fun q : TangentSpace I3 x ↦
        (tangentSpaceCastModel I3 x q) 0) hzero
      have hτ0 : (tangentSpaceCastModel I3 x (τ x)) 0 = -x.1 1 := by
        dsimp [τ]; rw [ContinuousLinearEquiv.apply_symm_apply]; exact rotField3Lin_apply x.1 0
      rw [hτ0, map_zero] at hq
      exact hx1 (neg_eq_zero.mp hq)
  refine ⟨hnz, puncturedZAxis3_phiTensor_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hτ_smooth, fun x u v ↦ ?_⟩
    have hr0 : g.scalarCurvature cov x = 0 :=
      g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov x (puncturedZAxis3_curv_zero x)
    have hdim : (Module.finrank ℝ R3 : ℝ) = 3 := by simp
    rw [hKilling x u v, hr0, hdim]
    ring
  · intro x
    have hr0 : g.scalarCurvature cov x = 0 :=
      g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov x (puncturedZAxis3_curv_zero x)
    have hdim : (Module.finrank ℝ R3 : ℝ) = 3 := by simp
    rw [hr0, hdim]
    ring
  · refine ⟨hτ_smooth, fun x u v ↦ ?_⟩
    rw [hKilling x u v, puncturedZAxis3_starScalar_zero x]
    ring
  · intro x
    exact (puncturedZAxis3_starScalar_zero x).symm
  · intro φ α htf
    let x0 : U := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), Or.inl one_ne_zero⟩
    let cast0 := tangentSpaceCastModel (I := I3) (M := U)
    let e1 : TangentSpace I3 x0 := (cast0 x0).symm (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    let e2 : TangentSpace I3 x0 := (cast0 x0).symm (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hτ_coord (i : Fin 3) :
        (cast0 x0 (τ x0)) i = match i with | 0 => 0 | 1 => 1 | 2 => 0 := by
      have hcast : cast0 x0 (τ x0) = rotField3Lin x0.1 := by
        dsimp [τ, cast0]; rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [hcast, rotField3Lin_apply]
      have hx00 : x0.1 0 = 1 := by simp [x0]
      have hx01 : x0.1 1 = 0 := by simp [x0]
      fin_cases i <;> simp [hx00, hx01]
    have he1_coord (i : Fin 3) :
        (cast0 x0 e1) i = match i with | 0 => 0 | 1 => 1 | 2 => 0 := by
      have hcast : cast0 x0 e1 = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        dsimp [e1, cast0]; rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [hcast]
      fin_cases i <;> simp
    have he2_coord (i : Fin 3) :
        (cast0 x0 e2) i = match i with | 0 => 0 | 1 => 0 | 2 => 1 := by
      have hcast : cast0 x0 e2 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        dsimp [e2, cast0]; rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [hcast]
      fin_cases i <;> simp
    have h2 := congrArg (cast0 x0) (htf.cov_eq x0 e2)
    have hcov2 : cast0 x0 (cov τ x0 e2) = rotField3Lin (cast0 x0 e2) := by
      rw [hcov_apply x0 e2]; rfl
    rw [hcov2, map_add, map_smul, map_smul] at h2
    have hr2 : rotField3Lin (cast0 x0 e2) = 0 := by
      ext i
      rw [rotField3Lin_apply]
      fin_cases i <;> simp [he2_coord 0, he2_coord 1]
    rw [hr2] at h2
    have h2_2 := congrArg (fun q : R3 ↦ q 2) h2
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      he2_coord 2, hτ_coord 2, mul_one, mul_zero, add_zero] at h2_2
    have hφ : φ x0 = 0 := h2_2.symm
    have h1 := congrArg (cast0 x0) (htf.cov_eq x0 e1)
    have hcov1 : cast0 x0 (cov τ x0 e1) = rotField3Lin (cast0 x0 e1) := by
      rw [hcov_apply x0 e1]; rfl
    rw [hcov1, hφ, zero_smul, zero_add, map_smul] at h1
    have h1_0 := congrArg (fun q : R3 ↦ q 0) h1
    have h1_0L : rotField3Lin (cast0 x0 e1) 0 = -1 := by
      rw [rotField3Lin_apply, he1_coord 1]
    rw [h1_0L] at h1_0
    simp only [PiLp.smul_apply, smul_eq_mul, hτ_coord 0, mul_zero] at h1_0
    norm_num at h1_0

/-- **Errata disproof for the converse claims of Theorems 3.3 and 3.5 (and Corollaries 3.4, 3.6)**:
with `ρ = 0`, the rotational Killing vector field `τ(x, y, z) = (-y, x, 0)` on `puncturedZAxis3`
also satisfies the conformal Yamabe soliton equations and scalar identities for both
`semiSymmetricMetricConn g cov 0` and `projSemiSymmetricConn g cov 0`, without being
torse-forming. -/
theorem conformal_yamabe_converse_connections_counterexample :
    let U := puncturedZAxis3
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 U
    let cov := CovariantDerivative.leviCivitaConnection I3 U
    let τ : Π x : U, TangentSpace I3 x :=
      fun x ↦ (tangentSpaceCastModel I3 x).symm (rotField3Lin x.1)
    let zeroSec : Π x : U, TangentSpace I3 x := 0
    (∃ (_ : ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov zeroSec) ∞),
        IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov zeroSec)
          τ 0 (fun _ ↦ -(2 / 3 : ℝ))) ∧
      (∃ (_ : ContMDiffCovariantDerivative (projSemiSymmetricConn g cov zeroSec) ∞),
        IsConformalYamabeSoliton g (projSemiSymmetricConn g cov zeroSec)
          τ 0 (fun _ ↦ -(2 / 3 : ℝ))) ∧
      (∀ (φ : U → ℝ) (α : Π x : U, TangentSpace I3 x →L[ℝ] ℝ),
        ¬ IsTorseForming cov τ φ α) := by
  intro U g cov τ zeroSec
  rcases conformal_and_star_yamabe_converse_counterexample with ⟨-, -, hsol, -, -, -, hnot⟩
  rcases puncturedZAxis3_zero_conns_soliton hsol with ⟨hsm, hps⟩
  exact ⟨hsm, hps, hnot⟩

private abbrev pzMetric : ContMDiffNondegenerateMetric (I := I3) (M := puncturedZAxis3) :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle I3 puncturedZAxis3

private abbrev pzCov :
    CovariantDerivative I3 R3 (fun x : puncturedZAxis3 ↦ TangentSpace I3 x) :=
  CovariantDerivative.leviCivitaConnection I3 puncturedZAxis3

private lemma puncturedZAxis3_concurrent_lc :
    let τ : Π x : puncturedZAxis3, TangentSpace I3 x :=
      fun x ↦ (tangentSpaceCastModel I3 x).symm (x.1 + rotField3Lin x.1)
    let φTensor : Π x : puncturedZAxis3, TangentSpace I3 x →ₗ[ℝ] TangentSpace I3 x :=
      fun x ↦ (tangentSpaceCastModel I3 x).symm.toLinearMap ∘ₗ
        rotField3Lin.toLinearMap ∘ₗ (tangentSpaceCastModel I3 x).toLinearMap
    (∀ x : puncturedZAxis3, τ x ≠ 0) ∧
      (∀ x : puncturedZAxis3, φTensor x ≠ 0) ∧
      IsConformalYamabeSoliton pzMetric pzCov τ 0 (fun _ ↦ (4 / 3 : ℝ)) ∧
      (∀ x : puncturedZAxis3, (0 : ℝ) = pzMetric.scalarCurvature pzCov x - 1 +
        (1 / 2 : ℝ) * ((4 / 3 : ℝ) + 2 / (Module.finrank ℝ R3 : ℝ))) ∧
      IsStarYamabeSoliton pzMetric pzCov φTensor τ (-1 : ℝ) ∧
      (∀ x : puncturedZAxis3, (-1 : ℝ) = starScalarCurvature pzMetric pzCov φTensor x - 1) := by
  intro τ φTensor
  let L : R3 →L[ℝ] R3 := ContinuousLinearMap.id ℝ _ + rotField3Lin
  have hτ_smooth : CMDiff ∞ (T% τ) := puncturedZAxis3_linear_smooth L
  have hτ_eq : τ = fun y ↦ (tangentSpaceCastModel I3 y).symm (L y.1) := by
    funext y
    simp [τ, L]
  have hcov_apply (x : puncturedZAxis3) (v : TangentSpace I3 x) :
      pzCov τ x v = (tangentSpaceCastModel I3 x).symm (L (tangentSpaceCastModel I3 x v)) := by
    rw [hτ_eq]
    exact puncturedZAxis3_linear_cov_apply L x v
  have hLie (x : puncturedZAxis3) (u v : TangentSpace I3 x) :
      pzMetric.lieDerivMetric pzCov τ x u v = 2 * pzMetric x u v := by
    rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hcov_apply x u, hcov_apply x v,
      puncturedZAxis3_metric_apply, puncturedZAxis3_metric_apply, puncturedZAxis3_metric_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [L]
    simp only [add_apply, ContinuousLinearMap.id_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      PiLp.add_apply, rotField3Lin_apply]
    ring
  have hnz : ∀ x : puncturedZAxis3, τ x ≠ 0 := by
    intro x hzero
    have h0 := congrArg (fun q : TangentSpace I3 x ↦ (tangentSpaceCastModel I3 x q) 0) hzero
    have h1 := congrArg (fun q : TangentSpace I3 x ↦ (tangentSpaceCastModel I3 x q) 1) hzero
    have hτ0 : (tangentSpaceCastModel I3 x (τ x)) 0 = x.1 0 - x.1 1 := by
      dsimp [τ]
      rw [ContinuousLinearEquiv.apply_symm_apply, PiLp.add_apply, rotField3Lin_apply]
      ring
    have hτ1 : (tangentSpaceCastModel I3 x (τ x)) 1 = x.1 1 + x.1 0 := by
      dsimp [τ]
      rw [ContinuousLinearEquiv.apply_symm_apply, PiLp.add_apply, rotField3Lin_apply]
    rw [hτ0, map_zero, PiLp.zero_apply] at h0
    rw [hτ1, map_zero, PiLp.zero_apply] at h1
    rcases x.2 with hx0 | hx1 <;> [exact hx0 (by linarith); exact hx1 (by linarith)]
  refine ⟨hnz, puncturedZAxis3_phiTensor_ne_zero, ⟨hτ_smooth, fun x u v ↦ ?_⟩, ?_, ?_, ?_⟩
  · have hr0 : pzMetric.scalarCurvature pzCov x = 0 :=
      pzMetric.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero pzCov x
        (puncturedZAxis3_curv_zero x)
    have hdim : (Module.finrank ℝ R3 : ℝ) = 3 := by simp
    rw [hLie x u v, hr0, hdim]
    ring
  · intro x
    have hr0 : pzMetric.scalarCurvature pzCov x = 0 :=
      pzMetric.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero pzCov x
        (puncturedZAxis3_curv_zero x)
    have hdim : (Module.finrank ℝ R3 : ℝ) = 3 := by simp
    rw [hr0, hdim]
    ring
  · refine ⟨hτ_smooth, fun x u v ↦ ?_⟩
    rw [hLie x u v, puncturedZAxis3_starScalar_zero x]
    ring
  · intro x
    rw [puncturedZAxis3_starScalar_zero x]
    ring

private lemma puncturedZAxis3_concurrent_not_torseForming :
    let τ : Π x : puncturedZAxis3, TangentSpace I3 x :=
      fun x ↦ (tangentSpaceCastModel I3 x).symm (x.1 + rotField3Lin x.1)
    ∀ (φ : puncturedZAxis3 → ℝ) (α : Π x : puncturedZAxis3, TangentSpace I3 x →L[ℝ] ℝ),
      ¬ IsTorseForming pzCov τ φ α := by
  intro τ φ α htf
  let x0 : puncturedZAxis3 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), Or.inl one_ne_zero⟩
  let cast0 := tangentSpaceCastModel (I := I3) (M := puncturedZAxis3)
  let e1 : TangentSpace I3 x0 := (cast0 x0).symm (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  let e2 : TangentSpace I3 x0 := (cast0 x0).symm (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hτ_coord (i : Fin 3) :
      (cast0 x0 (τ x0)) i = match i with | 0 => 1 | 1 => 1 | 2 => 0 := by
    have hcast : cast0 x0 (τ x0) = x0.1 + rotField3Lin x0.1 := by
      dsimp [τ, cast0]; rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hcast, PiLp.add_apply, rotField3Lin_apply]
    have hx00 : x0.1 0 = 1 := by simp [x0]
    have hx01 : x0.1 1 = 0 := by simp [x0]
    have hx02 : x0.1 2 = 0 := by simp [x0]
    fin_cases i <;> simp [hx00, hx01, hx02]
  have he1_coord (i : Fin 3) :
      (cast0 x0 e1) i = match i with | 0 => 0 | 1 => 1 | 2 => 0 := by
    have hcast : cast0 x0 e1 = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      dsimp [e1, cast0]; rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hcast]
    fin_cases i <;> simp
  have he2_coord (i : Fin 3) :
      (cast0 x0 e2) i = match i with | 0 => 0 | 1 => 0 | 2 => 1 := by
    have hcast : cast0 x0 e2 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      dsimp [e2, cast0]; rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hcast]
    fin_cases i <;> simp
  let L : R3 →L[ℝ] R3 := ContinuousLinearMap.id ℝ _ + rotField3Lin
  have hτ_eq : τ = fun y ↦ (tangentSpaceCastModel I3 y).symm (L y.1) := by
    funext y
    simp [τ, L]
  have h2 := congrArg (cast0 x0) (htf.cov_eq x0 e2)
  have hcov2 : cast0 x0 (pzCov τ x0 e2) = L (cast0 x0 e2) := by
    rw [hτ_eq]
    exact (congrArg (cast0 x0) (puncturedZAxis3_linear_cov_apply L x0 e2)).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)
  rw [hcov2, map_add, map_smul, map_smul] at h2
  have hL2 : L (cast0 x0 e2) = cast0 x0 e2 := by
    ext i
    dsimp only [L]
    rw [add_apply, ContinuousLinearMap.id_apply, PiLp.add_apply, rotField3Lin_apply]
    fin_cases i <;> simp [he2_coord 0, he2_coord 1, he2_coord 2]
  rw [hL2] at h2
  have h2_2 := congrArg (fun q : R3 ↦ q 2) h2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he2_coord 2, hτ_coord 2,
    mul_one, mul_zero, add_zero] at h2_2
  have hφ : φ x0 = 1 := h2_2.symm
  have h1 := congrArg (cast0 x0) (htf.cov_eq x0 e1)
  have hcov1 : cast0 x0 (pzCov τ x0 e1) = L (cast0 x0 e1) := by
    rw [hτ_eq]
    exact (congrArg (cast0 x0) (puncturedZAxis3_linear_cov_apply L x0 e1)).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)
  rw [hcov1, hφ, one_smul, map_add, map_smul] at h1
  have h1_0 := congrArg (fun q : R3 ↦ q 0) h1
  have h1_1 := congrArg (fun q : R3 ↦ q 1) h1
  have h1_0L : L (cast0 x0 e1) 0 = -1 := by
    dsimp only [L]
    rw [add_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      rotField3Lin_apply, he1_coord 0, he1_coord 1]
    ring
  have h1_1L : L (cast0 x0 e1) 1 = 1 := by
    dsimp only [L]
    rw [add_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      rotField3Lin_apply, he1_coord 0, he1_coord 1]
    ring
  rw [h1_0L] at h1_0
  rw [h1_1L] at h1_1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1_coord 0, he1_coord 1,
    hτ_coord 0, hτ_coord 1, zero_add, mul_one] at h1_0 h1_1
  linarith

/-- **Errata disproof for the concurrent converse claims (`Corollary 3.2(ii)`, `Corollary 3.4(ii)`,
`Corollary 3.6(ii)`, and `Corollary 4.2(ii)`)**: on `puncturedZAxis3` with flat Euclidean metric
`g`, Levi-Civita connection `cov`, and `ρ = 0`, the nowhere-vanishing vector field
`τ(x, y, z) = (x - y, x + y, z)` satisfies `IsConformalYamabeSoliton g cov τ 0 (fun _ ↦ 4 / 3)`
(as well as for `semiSymmetricMetricConn g cov 0` and `projSemiSymmetricConn g cov 0`), the
exact `(ii)` scalar identity `0 = r - 1 + (1 / 2) * (4 / 3 + 2 / 3)`, and `IsStarYamabeSoliton`
at `λ = -1 = r* - 1` for a nonzero `(1, 1)`-tensor field `φTensor`, yet `τ` is not torse-forming
for *any* pair `(φ, α)` (and hence not concurrent). -/
theorem conformal_and_star_yamabe_concurrent_converse_counterexample :
    let U := puncturedZAxis3
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I3 U
    let cov := CovariantDerivative.leviCivitaConnection I3 U
    let zeroSec : Π x : U, TangentSpace I3 x := 0
    let τ : Π x : U, TangentSpace I3 x :=
      fun x ↦ (tangentSpaceCastModel I3 x).symm (x.1 + rotField3Lin x.1)
    let φTensor : Π x : U, TangentSpace I3 x →ₗ[ℝ] TangentSpace I3 x :=
      fun x ↦ (tangentSpaceCastModel I3 x).symm.toLinearMap ∘ₗ
        rotField3Lin.toLinearMap ∘ₗ (tangentSpaceCastModel I3 x).toLinearMap
    (∀ x : U, τ x ≠ 0) ∧
      (∀ x : U, φTensor x ≠ 0) ∧
      IsConformalYamabeSoliton g cov τ 0 (fun _ ↦ (4 / 3 : ℝ)) ∧
      (∃ (_ : ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov zeroSec) ∞),
        IsConformalYamabeSoliton g (semiSymmetricMetricConn g cov zeroSec)
          τ 0 (fun _ ↦ (4 / 3 : ℝ))) ∧
      (∃ (_ : ContMDiffCovariantDerivative (projSemiSymmetricConn g cov zeroSec) ∞),
        IsConformalYamabeSoliton g (projSemiSymmetricConn g cov zeroSec)
          τ 0 (fun _ ↦ (4 / 3 : ℝ))) ∧
      (∀ x : U, (0 : ℝ) = g.scalarCurvature cov x - 1 +
        (1 / 2 : ℝ) * ((4 / 3 : ℝ) + 2 / (Module.finrank ℝ R3 : ℝ))) ∧
      IsStarYamabeSoliton g cov φTensor τ (-1 : ℝ) ∧
      (∀ x : U, (-1 : ℝ) = starScalarCurvature g cov φTensor x - 1) ∧
      (∀ (φ : U → ℝ) (α : Π x : U, TangentSpace I3 x →L[ℝ] ℝ),
        ¬ IsTorseForming cov τ φ α) := by
  intro U g cov zeroSec τ φTensor
  rcases puncturedZAxis3_concurrent_lc with ⟨hnz, hφ_nz, hsol, hr_id, hstar, hst_id⟩
  rcases puncturedZAxis3_zero_conns_soliton hsol with ⟨hsm, hps⟩
  exact ⟨hnz, hφ_nz, hsol, hsm, hps, hr_id, hstar, hst_id,
    puncturedZAxis3_concurrent_not_torseForming⟩

end ConverseCounterexample

end Papers.arxiv_2105_13885
