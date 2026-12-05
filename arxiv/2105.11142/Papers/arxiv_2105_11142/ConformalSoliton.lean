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

import PaperLib.Geometry.PseudoRiemannian.ConformalLieRicci
import Papers.arxiv_2105_11142.PerfectFluid
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Conformal Ricci–Yamabe Solitons in Torse-Forming Perfect Fluid Spacetimes

This module formalizes Section 3 of Roy, Dey, and Bhattacharyya, *Geometrical structure in a
perfect fluid spacetime with conformal Ricci-Yamabe soliton* (`arXiv:2105.11142`): self-potential
conformal Ricci–Yamabe solitons along a torse-forming unit timelike velocity field $\xi$ (with
constant-$\alpha$ obstruction and spherical-fiber FLRW witnesses), the conformal Killing $\iff$
Einstein equivalence, conformal factor formulas with an unconditional proof of homotheticity for
constant $(\alpha, \beta, p)$ and sharp repair/counterexample for the proper conformal Killing
claim, and skew-endomorphism curvature, divergence, and squared-norm identities (with derivative
corrections, constant-coefficient specialization, and a de Sitter counterexample).

## Main declarations

- `conformalRicciYamabeSoliton_self_eq`, `conformalRicciYamabeSoliton_self_fluidB_eq_neg_one`,
  `theorem_3_1_lambda_eq_with_scalar`, `theorem_3_1_lambda_eq`, `theorem_3_1_expanding_iff`,
  `theorem_3_1_steady_iff`, `theorem_3_1_shrinking_iff`,
  `not_conformalRicciYamabeSoliton_self_of_const_alpha`,
  `exists_expSphereRW_conformalRicciYamabeSoliton_self`, `remark_3_2_lambda_eq`,
  `remark_3_2_expanding_iff`, `remark_3_2_steady_iff`, `remark_3_2_shrinking_iff`,
  `exists_expSphereRW_remark_3_2`.
- `theorem_3_3_einstein_of_conformalKilling`, `theorem_3_3_conformalKilling_of_einstein`,
  `theorem_3_3`, `exists_expFlatRW_theorem_3_3_witness`.
- `conformalFactor_eq`, `conformalFactor_eq_fluidB`, `theorem_3_4_ii_homothetic`,
  `theorem_3_4_i_repaired`, `theorem_3_4_i_counterexample`.
- `theorem_3_5_cov_V_eq`, `theorem_3_5_curvature_V_repaired`, `theorem_3_5_div_repaired`,
  `theorem_3_5_div_of_const_psi_const_alpha`, `theorem_3_5_norm_sq`, `theorem_3_5_counterexample`.

## Source correspondence

`main.tex` (`arXiv:2105.11142`), Section 3:
- `\label{3.1}`–`\label{3.5}`, Theorem 3.1, and Remark 3.2.
- `\label{3.6}`–`\label{3.9}` and Theorem 3.3.
- `\label{3.10}`–`\label{3.13}` and Theorem 3.4.
- `\label{3.14}`–`\label{3.29}` and Theorem 3.5.

## Formalization Notes

1. `\label{3.3}` omits the metric factor $g(X, Y)$ on its first bracket (restored in
   `conformalRicciYamabeSoliton_self_eq`), and no self-potential soliton exists with constant
   $\alpha$ (`not_conformalRicciYamabeSoliton_self_of_const_alpha`); Theorem 3.1 holds with
   non-constant $\alpha$ (witnessed on `expSphereRWMetric`).
2. In Theorem 3.4(i), non-constant $(\alpha, \beta, p)$ do not force $V$ to be proper conformal
   Killing because cancellations can leave $\Phi$ constant (`theorem_3_4_i_counterexample`);
   the sharp criterion is non-constancy of `\label{3.13}` (`theorem_3_4_i_repaired`).
3. In `\label{3.21}`–`\label{3.26}` and Theorem 3.5, differentiating `\label{3.20}` omits
   $d\psi$ and $d(\alpha B)$, adding $3\,d\psi(Y) - d(\alpha B)(Y) - d(\alpha B)(\xi)\,\eta(Y)$
   to $(\mathrm{div}\,F)(Y)$ (`theorem_3_5_div_repaired`), vanishing when $(\psi, \alpha)$ are
   constant (`theorem_3_5_div_of_const_psi_const_alpha`) and refuted on `expFlatRWMetric` for
   time-dependent $p$ (`theorem_3_5_counterexample`).
-/

public section

namespace Papers.arxiv_2105_11142

open Bundle CovariantDerivative FiberBundle Manifold RobertsonWalker TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff Manifold RobertsonWalker Topology

noncomputable section

/-! ### 0. Shared Linear-Algebraic and Endomorphism Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private theorem exists_ortho_nonnull {ξ : Π x : M, TangentSpace I x} {x : M}
    (hdim : Module.finrank ℝ E = 4) (hξ : g x (ξ x) (ξ x) = -1) :
    ∃ u : TangentSpace I x, metricDual g ξ x u = 0 ∧ g x u u ≠ 0 := by
  let φ : TangentSpace I x →ₗ[ℝ] ℝ := (metricDual g ξ x).toLinearMap
  have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  have hrk : Module.finrank ℝ (TangentSpace I x) = 4 := by rw [TauCeti.finrank_tangentSpace, hdim]
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ; omega
  have : Nontrivial (LinearMap.ker φ) := Module.finrank_pos_iff.mp hker_pos
  by_contra hnone; push Not at hnone
  have hbilin : ∀ u v : TangentSpace I x,
      metricDual g ξ x u = 0 → metricDual g ξ x v = 0 → g x u v = 0 := fun u v hu hv ↦ by
    have h1 := hnone (u + v) (by rw [map_add, hu, hv, add_zero])
    have h2 := hnone u hu; have h3 := hnone v hv
    simp only [map_add, add_apply, g.apply_comm x v u] at h1; linarith
  obtain ⟨⟨u, hu⟩, hune⟩ := exists_ne (0 : LinearMap.ker φ)
  have hu0 : u ≠ 0 := fun h ↦ hune (Subtype.ext h)
  have hdeg : ∀ w : TangentSpace I x, g x u w = 0 := fun w ↦ by
    let w' : TangentSpace I x := w + metricDual g ξ x w • ξ x
    have hw' : metricDual g ξ x w' = 0 := by
      simp only [w', map_add, map_smul, smul_eq_mul, metricDual_apply, hξ]; ring
    rw [show w = w' - metricDual g ξ x w • ξ x by simp [w'], map_sub, map_smul, smul_eq_mul,
      hbilin u w' hu hw', ← metricDual_apply g ξ x u, show metricDual g ξ x u = 0 from hu]; ring
  exact hu0 ((g.flat x).injective (by ext w; simp [g.flat_apply_apply, hdeg w]))

private theorem metricTrace_smulRight_metric (x : M)
    (α : Module.Dual ℝ (TangentSpace I x)) (y : TangentSpace I x) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (α.smulRight (g x y).toLinearMap) = α y := by
  rw [LinearMap.BilinForm.metricTrace_smulRight]
  have hy : (g x).toBilinForm.metricSharp (g.nondegenerate x) (g x y).toLinearMap = y :=
    ((LinearMap.BilinForm.eq_metricSharp_iff (g.nondegenerate x) y (g x y).toLinearMap).2
      fun _ ↦ rfl).symm
  rw [hy]

private theorem divSkewEndo_eq_zero_of_skewEndo_eq_zero [T2Space M]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hF0 : ∀ q : M, PseudoRiemannian.skewEndo g cov V q = 0)
    (x : M) (y : TangentSpace I x) :
    PseudoRiemannian.divSkewEndo g cov V x y = 0 := by
  have hFd : MDiffAt (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) q
      (PseudoRiemannian.skewEndo g cov V q)) x :=
    (PseudoRiemannian.contMDiff_skewEndo g cov hV).mdifferentiable (by simp) x
  have hhom0 : cov.hom cov (PseudoRiemannian.skewEndo g cov V) x = 0 := by
    ext w u
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    rw [cov.hom_apply cov hFd (hU.mdifferentiableAt (by simp)) w,
      show PseudoRiemannian.skewEndo g cov V = fun _ ↦ 0 from funext hF0]
    simp only [zero_apply, sub_zero]
    rw [show (fun y : M ↦ (0 : TangentSpace I y)) = 0 from rfl, cov.zero]
    rfl
  have h0 : ((0 : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x).toLinearMap₁₂.flip
      y) = 0 := by
    ext z; rfl
  rw [PseudoRiemannian.divSkewEndo_def, hhom0, h0, map_zero]

end Helpers

/-! ### 1. Self-Potential Conformal Ricci–Yamabe Solitons and Remark 3.2 -/

section SelfSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞] [T2Space M]
  {ξ : Π x : M, TangentSpace I x} {lam κ Lambda : ℝ} {ρ σ α β p : M → ℝ}

/-- Expanded self-potential conformal Ricci–Yamabe soliton equation in a four-dimensional perfect
fluid spacetime with torse-forming unit timelike velocity field `ξ`. -/
theorem conformalRicciYamabeSoliton_self_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p)
    (x : M) (u v : TangentSpace I x) :
    (Lambda - β x * g.scalarCurvature cov x / 2 - (1 / 2 : ℝ) * (p x + 1 / 2) +
        α x * lam + α x * κ * (σ x - ρ x) / 2 + 1) * g x u v +
      (α x * κ * (σ x + ρ x) + 1) * (metricDual g ξ x u * metricDual g ξ x v) = 0 := by
  have hs := hsol.soliton_eq x u v
  rw [htf.lieDerivMetric_eq x u v, hpf.ricciTensor_eq x u v, hpf.finrank_eq_four,
    fluidA_apply, fluidB_apply] at hs
  simp only [metricDual_apply] at hs ⊢
  norm_num at hs
  linarith

/-- In a four-dimensional perfect fluid spacetime with torse-forming unit timelike field `ξ`
admitting a self-potential conformal Ricci–Yamabe soliton, `α x * fluidB κ ρ σ x + 1 = 0`. -/
theorem conformalRicciYamabeSoliton_self_fluidB_eq_neg_one
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p) (x : M) :
    α x * fluidB κ ρ σ x + 1 = 0 := by
  obtain ⟨u, hu_orth, hu_ne⟩ := exists_ortho_nonnull hpf.finrank_eq_four
    (htf.toIsUnitTimelikeField.norm_sq_eq x)
  have hu := conformalRicciYamabeSoliton_self_eq hpf htf hsol x u u
  rw [hu_orth, mul_zero, mul_zero, add_zero] at hu
  have hc₁ := (mul_eq_zero.mp hu).resolve_right hu_ne
  have hξ := conformalRicciYamabeSoliton_self_eq hpf htf hsol x (ξ x) (ξ x)
  rw [hc₁, zero_mul, zero_add, htf.toIsUnitTimelikeField.metricDual_self x] at hξ
  rw [fluidB_apply]; linarith

/-- Soliton constant `Lambda` of a self-potential conformal Ricci–Yamabe soliton in terms of scalar
curvature, pressure, and energy density. -/
theorem theorem_3_1_lambda_eq_with_scalar
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p) (x : M) :
    Lambda =
      α x * κ * (σ x + 3 * ρ x) / 2 + β x * g.scalarCurvature cov x / 2 - α x * lam +
        (1 / 2 : ℝ) * (p x + 1 / 2) := by
  have hξ := conformalRicciYamabeSoliton_self_eq hpf htf hsol x (ξ x) (ξ x)
  rw [htf.toIsUnitTimelikeField.norm_sq_eq x, htf.toIsUnitTimelikeField.metricDual_self x] at hξ
  linarith

/-- Soliton constant `Lambda` of a self-potential conformal Ricci–Yamabe soliton expressed purely
in terms of the fluid scalars and soliton coefficients. -/
theorem theorem_3_1_lambda_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p) (x : M) :
    Lambda =
      (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) + (2 * β x - α x) * lam +
        (1 / 2 : ℝ) * (p x + 1 / 2) := by
  rw [theorem_3_1_lambda_eq_with_scalar hpf htf hsol x, hpf.scalarCurvature_eq x]; ring

/-- Expanding regime characterization for a self-potential conformal Ricci–Yamabe soliton. -/
theorem theorem_3_1_expanding_iff
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p) (x : M) :
    IsExpandingSoliton Lambda ↔
      0 < (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) + (2 * β x - α x) * lam +
        (1 / 2 : ℝ) * (p x + 1 / 2) := by
  rw [isExpandingSoliton_iff, theorem_3_1_lambda_eq hpf htf hsol x]

/-- Steady regime characterization for a self-potential conformal Ricci–Yamabe soliton. -/
theorem theorem_3_1_steady_iff
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p) (x : M) :
    IsSteadySoliton Lambda ↔
      (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) + (2 * β x - α x) * lam +
        (1 / 2 : ℝ) * (p x + 1 / 2) = 0 := by
  rw [isSteadySoliton_iff, theorem_3_1_lambda_eq hpf htf hsol x]

/-- Shrinking regime characterization for a self-potential conformal Ricci–Yamabe soliton. -/
theorem theorem_3_1_shrinking_iff
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p) (x : M) :
    IsShrinkingSoliton Lambda ↔
      (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) + (2 * β x - α x) * lam +
        (1 / 2 : ℝ) * (p x + 1 / 2) < 0 := by
  rw [isShrinkingSoliton_iff, theorem_3_1_lambda_eq hpf htf hsol x]

/-- Constant-`α` obstruction: no nonempty four-dimensional torse-forming perfect fluid spacetime
admits a self-potential conformal Ricci–Yamabe soliton with globally constant `α`. -/
theorem not_conformalRicciYamabeSoliton_self_of_const_alpha [Nonempty M]
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p)
    (hα : ∃ c : ℝ, ∀ x : M, α x = c) : False := by
  obtain ⟨c, hc⟩ := hα
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hB : ∀ x : M, c * fluidB κ ρ σ x + 1 = 0 := fun x ↦ by
    have h := conformalRicciYamabeSoliton_self_fluidB_eq_neg_one hpf htf hsol x
    rwa [hc x] at h
  have hc0 : c ≠ 0 := fun h ↦ by
    have hx := hB x₀; rw [h, zero_mul, zero_add] at hx; exact one_ne_zero hx
  have hB_const : fluidB κ ρ σ = fun _ : M ↦ -(1 / c) := funext fun x ↦ by
    have hx := hB x; field_simp [hc0]; linarith
  have hd_self := hpf.mvfderiv_fluidB_self htf x₀
  rw [hB_const, mvfderiv_const, zero_apply] at hd_self
  dsimp only at hd_self
  have h1c : (1 : ℝ) / c = 0 := by linarith
  exact hc0 ((div_eq_zero_iff.mp h1c).resolve_left one_ne_zero)

/-- Soliton constant formula in the ordinary Ricci–Yamabe specialization `p x + 1 / 2 = 0`. -/
theorem remark_3_2_lambda_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p)
    {x : M} (hp : p x + 1 / 2 = 0) :
    Lambda =
      (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) + (2 * β x - α x) * lam := by
  rw [theorem_3_1_lambda_eq hpf htf hsol x, hp]; ring

/-- Expanding regime characterization when `p x + 1 / 2 = 0`. -/
theorem remark_3_2_expanding_iff
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p)
    {x : M} (hp : p x + 1 / 2 = 0) :
    IsExpandingSoliton Lambda ↔
      0 < (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) + (2 * β x - α x) * lam := by
  rw [isExpandingSoliton_iff, remark_3_2_lambda_eq hpf htf hsol hp]

/-- Steady regime characterization when `p x + 1 / 2 = 0`. -/
theorem remark_3_2_steady_iff
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p)
    {x : M} (hp : p x + 1 / 2 = 0) :
    IsSteadySoliton Lambda ↔
      (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) + (2 * β x - α x) * lam = 0 := by
  rw [isSteadySoliton_iff, remark_3_2_lambda_eq hpf htf hsol hp]

/-- Shrinking regime characterization when `p x + 1 / 2 = 0`. -/
theorem remark_3_2_shrinking_iff
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov ξ Lambda α β p)
    {x : M} (hp : p x + 1 / 2 = 0) :
    IsShrinkingSoliton Lambda ↔
      (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) + (2 * β x - α x) * lam < 0 := by
  rw [isShrinkingSoliton_iff, remark_3_2_lambda_eq hpf htf hsol hp]

end SelfSoliton

/-! ### 2. Spherical-Fiber Exponential FLRW Non-Vacuity Witnesses -/

section ExpSphereWitnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem finrank_expSphereRW_model :
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

private theorem isTorseFormingUnitTimelike_expSphereRW :
    IsTorseFormingUnitTimelike expSphereRWMetric expSphereRWMetric.leviCivitaConnection
      expSphereRWUnitField :=
  ⟨⟨contMDiff_expSphereRWUnitField, expSphereRWMetric_unitField_self⟩, fun q u ↦ by
    rw [metricDual_apply]; exact expSphereRWUnitField_torseForming q u⟩

private theorem isPerfectFluidSpacetime_expSphereRW :
    IsPerfectFluidSpacetime expSphereRWMetric expSphereRWMetric.leviCivitaConnection
      expSphereRWUnitField 0 1
      (fun q ↦ -3 - Real.exp (-2 * q.1.1))
      (fun q ↦ 3 + 3 * Real.exp (-2 * q.1.1)) := by
  refine ⟨finrank_expSphereRW_model, expSphereRWMetric.isLeviCivitaConnection_leviCivitaConnection,
    isTorseFormingUnitTimelike_expSphereRW.toIsUnitTimelikeField, fun q u v ↦ ?_⟩
  rw [ricciTensor_expSphereRWMetric, scalarCurvature_expSphereRWMetric,
    perfectFluidStressEnergy_apply, metricDual_apply, metricDual_apply]; ring

private theorem contMDiff_comp_time_sphere {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ f q.1.1) :=
  hf.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_fst)

private theorem expSphereRW_soliton_cancel {t a b c : ℝ} (hc : c = 3 * Real.exp (2 * t)) :
    2 * (a + b) + 2 * (-(1 / 2 : ℝ) * Real.exp (2 * t)) *
        ((3 + 2 * Real.exp (-2 * t)) * a + 2 * Real.exp (-2 * t) * b) + c * a = 0 := by
  subst hc
  have hexp : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
  calc
    _ = (2 - 2 * (Real.exp (2 * t) * Real.exp (-2 * t))) * (a + b) := by ring
    _ = 0 := by rw [hexp]; ring

private theorem contMDiff_expSphere_rho :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        -3 - Real.exp (-2 * q.1.1)) :=
  contMDiff_comp_time_sphere
    (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))

private theorem contMDiff_expSphere_sigma :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        3 + 3 * Real.exp (-2 * q.1.1)) :=
  contMDiff_comp_time_sphere (contDiff_const.add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))))

private theorem contMDiff_expSphere_alpha :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        -(1 / 2 : ℝ) * Real.exp (2 * q.1.1)) :=
  contMDiff_comp_time_sphere
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))

/-- Non-vacuity witness on the spherical-fiber exponential FLRW spacetime `expSphereRWMetric` for
every soliton constant `Lambda : ℝ` (covering expanding, steady, and shrinking regimes). -/
theorem exists_expSphereRW_conformalRicciYamabeSoliton_self (Lambda : ℝ) :
    ∃ ρ σ α β p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ ρ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ σ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ α ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ β ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p ∧
      IsPerfectFluidSpacetime expSphereRWMetric expSphereRWMetric.leviCivitaConnection
        expSphereRWUnitField 0 1 ρ σ ∧
      IsTorseFormingUnitTimelike expSphereRWMetric expSphereRWMetric.leviCivitaConnection
        expSphereRWUnitField ∧
      IsConformalRicciYamabeSoliton expSphereRWMetric expSphereRWMetric.leviCivitaConnection
        expSphereRWUnitField Lambda α β p := by
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        2 * Lambda - 3 * Real.exp (2 * q.1.1) - 1 / 2) :=
    contMDiff_comp_time_sphere ((contDiff_const.sub
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).sub
        contDiff_const)
  have hsol : IsConformalRicciYamabeSoliton expSphereRWMetric
      expSphereRWMetric.leviCivitaConnection expSphereRWUnitField Lambda
      (fun q ↦ -(1 / 2 : ℝ) * Real.exp (2 * q.1.1)) (fun _ ↦ 0)
      (fun q ↦ 2 * Lambda - 3 * Real.exp (2 * q.1.1) - 1 / 2) := by
    refine ⟨contMDiff_expSphereRWUnitField, fun q u v ↦ ?_⟩
    rw [isTorseFormingUnitTimelike_expSphereRW.lieDerivMetric_eq q u v,
      ricciTensor_expSphereRWMetric, scalarCurvature_expSphereRWMetric,
      finrank_expSphereRW_model, metricDual_apply, metricDual_apply]
    exact expSphereRW_soliton_cancel (by norm_num)
  exact ⟨_, _, _, _, _, contMDiff_expSphere_rho, contMDiff_expSphere_sigma,
    contMDiff_expSphere_alpha, contMDiff_const, hp,
    isPerfectFluidSpacetime_expSphereRW, isTorseFormingUnitTimelike_expSphereRW, hsol⟩

/-- Non-vacuity witness on `expSphereRWMetric` for the ordinary Ricci–Yamabe specialization
`p + 1 / 2 = 0` for every soliton constant `Lambda : ℝ`. -/
theorem exists_expSphereRW_remark_3_2 (Lambda : ℝ) :
    ∃ ρ σ α β p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ ρ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ σ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ α ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ β ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p ∧
      (∀ q, p q + 1 / 2 = 0) ∧
      IsPerfectFluidSpacetime expSphereRWMetric expSphereRWMetric.leviCivitaConnection
        expSphereRWUnitField 0 1 ρ σ ∧
      IsTorseFormingUnitTimelike expSphereRWMetric expSphereRWMetric.leviCivitaConnection
        expSphereRWUnitField ∧
      IsConformalRicciYamabeSoliton expSphereRWMetric expSphereRWMetric.leviCivitaConnection
        expSphereRWUnitField Lambda α β p := by
  have hden_ne : ∀ t : ℝ, 12 + 6 * Real.exp (-2 * t) ≠ 0 := fun t ↦ by positivity
  have hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (2 * Lambda - 3 * Real.exp (2 * q.1.1)) / (12 + 6 * Real.exp (-2 * q.1.1))) :=
    contMDiff_comp_time_sphere
      ((contDiff_const.sub
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).div
        (contDiff_const.add
          (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))))
        hden_ne)
  have hsol : IsConformalRicciYamabeSoliton expSphereRWMetric
      expSphereRWMetric.leviCivitaConnection expSphereRWUnitField Lambda
      (fun q ↦ -(1 / 2 : ℝ) * Real.exp (2 * q.1.1))
      (fun q ↦ (2 * Lambda - 3 * Real.exp (2 * q.1.1)) / (12 + 6 * Real.exp (-2 * q.1.1)))
      (fun _ ↦ -(1 / 2 : ℝ)) := by
    refine ⟨contMDiff_expSphereRWUnitField, fun q u v ↦ ?_⟩
    rw [isTorseFormingUnitTimelike_expSphereRW.lieDerivMetric_eq q u v,
      ricciTensor_expSphereRWMetric, scalarCurvature_expSphereRWMetric,
      finrank_expSphereRW_model, metricDual_apply, metricDual_apply]
    exact expSphereRW_soliton_cancel (by rw [div_mul_cancel₀ _ (hden_ne q.1.1)]; norm_num)
  exact ⟨_, _, _, _, _, contMDiff_expSphere_rho, contMDiff_expSphere_sigma,
    contMDiff_expSphere_alpha, hβ, contMDiff_const, fun _ ↦ by norm_num,
    isPerfectFluidSpacetime_expSphereRW, isTorseFormingUnitTimelike_expSphereRW, hsol⟩

end ExpSphereWitnesses

/-! ### 3. Conformal Killing Potentials and the Einstein Equivalence -/

section ConformalKillingEinstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞] [T2Space M]
  {ξ V : Π x : M, TangentSpace I x} {lam κ Lambda : ℝ} {ρ σ α β p : M → ℝ}

/-- If a four-dimensional torse-forming perfect fluid spacetime admits a conformal Ricci–Yamabe
soliton whose potential `V` is conformal Killing and `α` is nowhere zero, then the spacetime is
Einstein with constant Ricci factor `3`. -/
theorem theorem_3_3_einstein_of_conformalKilling
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hα : ∀ x : M, α x ≠ 0) (hck : PseudoRiemannian.IsConformalKilling g cov V) :
    PseudoRiemannian.IsEinsteinWith g cov (fun _ ↦ 3) := by
  rw [PseudoRiemannian.isConformalKilling_iff] at hck
  obtain ⟨Φ, hΦ⟩ := hck
  rw [PseudoRiemannian.isEinsteinWith_iff]
  intro x u v
  have hθ : ∀ a b : TangentSpace I x,
      cov.ricciTensor x a b =
        (-(Lambda + Φ x - β x * g.scalarCurvature cov x / 2 -
          (1 / 2 : ℝ) * (p x + 1 / 2)) / α x) * g x a b := fun a b ↦ by
    have hs := hsol.soliton_eq x a b
    rw [hΦ.lieDerivMetric_eq x a b, hpf.finrank_eq_four] at hs
    have hαx := hα x
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hαx)
    field_simp [hαx]
    linarith
  have hself := hθ (ξ x) (ξ x)
  have hric := htf.ricciTensor_self_self hpf.isLeviCivita x
  rw [hpf.finrank_eq_four] at hric
  rw [hric, htf.toIsUnitTimelikeField.norm_sq_eq x] at hself
  have hval : -(Lambda + Φ x - β x * g.scalarCurvature cov x / 2 -
      (1 / 2 : ℝ) * (p x + 1 / 2)) / α x = 3 := by
    simp only [Nat.cast_ofNat] at hself
    linarith
  rw [hθ u v, hval]

/-- On any Einstein manifold admitting a conformal Ricci–Yamabe soliton `(g, V, Lambda, α, β, p)`,
the potential vector field `V` is conformal Killing (without requiring `α ≠ 0`). -/
theorem theorem_3_3_conformalKilling_of_einstein
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hein : PseudoRiemannian.IsEinstein g cov) :
    PseudoRiemannian.IsConformalKilling g cov V := by
  rw [PseudoRiemannian.isEinstein_iff] at hein
  obtain ⟨θ, hθ⟩ := hein
  rw [PseudoRiemannian.isEinsteinWith_iff] at hθ
  rw [PseudoRiemannian.isConformalKilling_iff]
  refine ⟨fun x ↦ -(Lambda + α x * θ x - β x * g.scalarCurvature cov x / 2 -
      (1 / 2 : ℝ) * (p x + 2 / (Module.finrank ℝ E : ℝ))),
    hsol.contMDiff, fun x u v ↦ ?_⟩
  have hs := hsol.soliton_eq x u v
  rw [hθ x u v] at hs
  linarith

/-- Equivalence between conformal Killing potentials and the Einstein property in a
four-dimensional torse-forming perfect fluid spacetime with nowhere-vanishing `α`. -/
theorem theorem_3_3
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hα : ∀ x : M, α x ≠ 0) :
    PseudoRiemannian.IsConformalKilling g cov V ↔ PseudoRiemannian.IsEinstein g cov :=
  ⟨fun hck ↦ (PseudoRiemannian.isEinstein_iff g cov).2
      ⟨fun _ ↦ 3, theorem_3_3_einstein_of_conformalKilling hpf htf hsol hα hck⟩,
    theorem_3_3_conformalKilling_of_einstein hsol⟩

end ConformalKillingEinstein

/-! ### 4. Conformal Factor, Unconditional Homotheticity, and Proper Conformal Killing Repair -/

section Theorem34

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞] [T2Space M]
  {ξ V : Π x : M, TangentSpace I x} {lam κ Lambda : ℝ} {ρ σ α β p Φ : M → ℝ}

/-- Explicit formula for the conformal factor `Φ` of a conformal Killing potential `V` in a
four-dimensional perfect fluid spacetime admitting a conformal Ricci–Yamabe soliton. -/
theorem conformalFactor_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hck : PseudoRiemannian.IsConformalKillingWith g cov Φ V) (x : M) :
    Φ x =
      (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) +
        (2 * β x - α x) * lam - Lambda + (1 / 2 : ℝ) * (p x + 1 / 2) := by
  have hs := hsol.soliton_eq x (ξ x) (ξ x)
  rw [hck.lieDerivMetric_eq x (ξ x) (ξ x), hpf.ricciTensor_eq x (ξ x) (ξ x),
    hpf.scalarCurvature_eq x, hpf.finrank_eq_four, hpf.isUnitTimelike.norm_sq_eq x,
    hpf.isUnitTimelike.metricDual_self x, fluidA_apply, fluidB_apply] at hs
  norm_num at hs; linarith

/-- Conformal factor `Φ` expressed in terms of the velocity-tensor coefficient `fluidB` in a
four-dimensional torse-forming perfect fluid spacetime. -/
theorem conformalFactor_eq_fluidB
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hck : PseudoRiemannian.IsConformalKillingWith g cov Φ V) (x : M) :
    Φ x =
      (6 * β x - 3 * α x - Lambda + (1 / 2 : ℝ) * (p x + 1 / 2)) +
        (3 / 2 : ℝ) * β x * fluidB κ ρ σ x := by
  have hs := hsol.soliton_eq x (ξ x) (ξ x)
  have hA : fluidA lam κ ρ σ x = fluidB κ ρ σ x + 3 := by
    linarith [hpf.fluidA_sub_fluidB_eq_three htf x]
  rw [hck.lieDerivMetric_eq x (ξ x) (ξ x), hpf.ricciTensor_eq x (ξ x) (ξ x), hA,
    hpf.scalarCurvature_eq_twelve_add_three_mul_fluidB htf x, hpf.finrank_eq_four,
    hpf.isUnitTimelike.norm_sq_eq x, hpf.isUnitTimelike.metricDual_self x] at hs
  have h4 : (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [h4] at hs; linarith

omit [ContMDiffCovariantDerivative cov ∞] [T2Space M] in
private theorem lieDerivOneForm_metricDual_self
    (hcov : g.IsLeviCivitaConnection cov) (hξ : IsUnitTimelikeField g ξ)
    (hck : PseudoRiemannian.IsConformalKillingWith g cov Φ V) (y : M) :
    PseudoRiemannian.lieDerivOneForm (fun z u ↦ metricDual g ξ z u) V ξ y = -Φ y := by
  have hL := hcov.lieDerivMetric_eq_mvfderiv (x := y)
    (hck.contMDiff.mdifferentiableAt (by simp))
    (hξ.contMDiff.mdifferentiableAt (by simp)) (hξ.contMDiff.mdifferentiableAt (by simp))
  rw [hck.lieDerivMetric_eq y (ξ y) (ξ y), hξ.norm_sq_eq y,
    show (fun z ↦ g z (ξ z) (ξ z)) = fun _ : M ↦ (-1 : ℝ) from funext hξ.norm_sq_eq,
    mvfderiv_const, zero_apply, g.apply_comm y (ξ y)] at hL
  rw [PseudoRiemannian.lieDerivOneForm_def,
    show (fun z ↦ metricDual g ξ z (ξ z)) = fun _ : M ↦ (-1 : ℝ) from funext hξ.metricDual_self,
    mvfderiv_const, zero_apply, metricDual_apply]
  linarith

private theorem lieDerivRicci_torseForming_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hck : PseudoRiemannian.IsConformalKillingWith g cov Φ V)
    {U' W' : Π y : M, TangentSpace I y} (hU' : CMDiff ∞ (T% U')) (hW' : CMDiff ∞ (T% W'))
    (y : M) :
    PseudoRiemannian.lieDerivRicci cov V U' W' y =
      (2 * fluidB κ ρ σ y * metricDual g ξ y (V y) + 2 * (3 + fluidB κ ρ σ y) * Φ y) *
          g y (U' y) (W' y) +
        2 * fluidB κ ρ σ y * metricDual g ξ y (V y) *
          (metricDual g ξ y (U' y) * metricDual g ξ y (W' y)) +
        fluidB κ ρ σ y *
          (PseudoRiemannian.lieDerivOneForm (fun z u ↦ metricDual g ξ z u) V U' y *
              metricDual g ξ y (W' y) +
            metricDual g ξ y (U' y) *
              PseudoRiemannian.lieDerivOneForm (fun z u ↦ metricDual g ξ z u) V W' y) := by
  have hAd := (hpf.contMDiff_fluidA htf).mdifferentiableAt (x := y) (by simp)
  have hBd := (hpf.contMDiff_fluidB htf).mdifferentiableAt (x := y) (by simp)
  have hVd := hck.contMDiff.mdifferentiableAt (x := y) (by simp)
  have hU'd := hU'.mdifferentiableAt (x := y) (by simp)
  have hW'd := hW'.mdifferentiableAt (x := y) (by simp)
  have hξd := htf.contMDiff.mdifferentiableAt (x := y) (by simp)
  have hηU' : MDiffAt (fun z ↦ metricDual g ξ z (U' z)) y := by
    rw [show (fun z ↦ metricDual g ξ z (U' z)) = fun z ↦ g z (ξ z) (U' z) from
      funext fun z ↦ metricDual_eq_apply_left g ξ z (U' z)]
    exact g.mdifferentiableAt_apply hξd hU'd
  have hηW' : MDiffAt (fun z ↦ metricDual g ξ z (W' z)) y := by
    rw [show (fun z ↦ metricDual g ξ z (W' z)) = fun z ↦ g z (ξ z) (W' z) from
      funext fun z ↦ metricDual_eq_apply_left g ξ z (W' z)]
    exact g.mdifferentiableAt_apply hξd hW'd
  have hgUW := g.mdifferentiableAt_apply hU'd hW'd
  have hRfun : (fun z u w ↦ cov.ricciTensor z u w) =
      fun z u w ↦ fluidA lam κ ρ σ z * g z u w +
        fluidB κ ρ σ z * (metricDual g ξ z u * metricDual g ξ z w) :=
    funext fun z ↦ funext fun u ↦ funext fun w ↦ hpf.ricciTensor_eq z u w
  have hdA : mvfderiv I (fluidA lam κ ρ σ) y (V y) =
      2 * fluidB κ ρ σ y * metricDual g ξ y (V y) := by
    have hA_eq : fluidA lam κ ρ σ = fluidB κ ρ σ + fun _ : M ↦ (3 : ℝ) := funext fun z ↦ by
      dsimp only [Pi.add_apply]; linarith [hpf.fluidA_sub_fluidB_eq_three htf z]
    rw [hA_eq, mvfderiv_add hBd mdifferentiableAt_const, mvfderiv_const, add_zero]
    exact hpf.mvfderiv_fluidB_eq htf y (V y)
  have hAy : fluidA lam κ ρ σ y = 3 + fluidB κ ρ σ y := by
    linarith [hpf.fluidA_sub_fluidB_eq_three htf y]
  rw [PseudoRiemannian.lieDerivRicci_def,
    ← PseudoRiemannian.lieDerivBilinApply_def (fun z u w ↦ cov.ricciTensor z u w) V U' W' y, hRfun,
    PseudoRiemannian.lieDerivBilinApply_add (hAd.mul hgUW) (hBd.mul (hηU'.mul hηW')),
    PseudoRiemannian.lieDerivBilinApply_smul_fun hAd hgUW,
    PseudoRiemannian.lieDerivBilinApply_smul_fun hBd (hηU'.mul hηW'),
    PseudoRiemannian.lieDerivBilinApply_metric_eq_lieDerivMetric hpf.isLeviCivita hVd hU'd hW'd,
    PseudoRiemannian.lieDerivBilinApply_rankOne hηU' hηW',
    hck.lieDerivMetric_eq y (U' y) (W' y), hdA, hpf.mvfderiv_fluidB_eq htf y (V y), hAy]
  ring

/-- Unconditional homotheticity: in a four-dimensional torse-forming perfect fluid spacetime
admitting a conformal Ricci–Yamabe soliton with constant `(α, β, p)` (including `α = 0`), every
conformal Killing potential vector field `V` is homothetic. -/
theorem theorem_3_4_ii_homothetic
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hck : PseudoRiemannian.IsConformalKilling g cov V)
    (hconst : ∃ a₀ b₀ p₀ : ℝ, (∀ x, α x = a₀) ∧ (∀ x, β x = b₀) ∧ (∀ x, p x = p₀)) :
    PseudoRiemannian.IsHomothetic g cov V := by
  rw [PseudoRiemannian.isConformalKilling_iff] at hck
  obtain ⟨Φ, hΦ⟩ := hck
  obtain ⟨a₀, b₀, p₀, hα, hβ, hp⟩ := hconst
  let c₀ : ℝ := 6 * b₀ - 3 * a₀ - Lambda + (1 / 2 : ℝ) * (p₀ + 1 / 2)
  let c₁ : ℝ := (3 / 2 : ℝ) * b₀
  have hΦ_eq : ∀ y : M, Φ y = c₀ + c₁ * fluidB κ ρ σ y := fun y ↦ by
    have h := conformalFactor_eq_fluidB hpf htf hsol hΦ y
    rwa [hα y, hβ y, hp y] at h
  rw [PseudoRiemannian.isHomothetic_iff]
  by_cases hB0 : ∀ x : M, fluidB κ ρ σ x = 0
  · refine ⟨c₀, (PseudoRiemannian.isHomotheticWith_iff g cov c₀ V).2 <| hΦ.congr fun x ↦ ?_⟩
    rw [hΦ_eq x, hB0 x, mul_zero, add_zero]
  · push Not at hB0
    obtain ⟨x₀, hBx₀⟩ := hB0
    have hΦ_fun : Φ = (fun _ : M ↦ c₀) + c₁ • fluidB κ ρ σ := funext hΦ_eq
    have hB_cmd : ContMDiff I 𝓘(ℝ) ∞ (fluidB κ ρ σ) := hpf.contMDiff_fluidB htf
    have hYano : ∀ {U' W' : Π y : M, TangentSpace I y},
        CMDiff ∞ (T% U') → CMDiff ∞ (T% W') → ∀ y : M,
          PseudoRiemannian.lieDerivRicci cov V U' W' y =
            -6 * c₁ * fluidB κ ρ σ y * g y (U' y) (W' y) -
              12 * c₁ * fluidB κ ρ σ y *
                (metricDual g ξ y (U' y) * metricDual g ξ y (W' y)) := fun {U' W'} hU' hW' y ↦ by
      have hB2 : ContMDiffAt I 𝓘(ℝ) 2 (fluidB κ ρ σ) y := (hB_cmd y).of_le (by simp)
      have hcB2 : ContMDiffAt I 𝓘(ℝ) 2 (c₁ • fluidB κ ρ σ) y := contMDiffAt_const.mul hB2
      have hH : PseudoRiemannian.hessian g cov Φ y (U' y) (W' y) =
          c₁ * (2 * fluidB κ ρ σ y * g y (U' y) (W' y) +
            6 * fluidB κ ρ σ y * (metricDual g ξ y (U' y) * metricDual g ξ y (W' y))) := by
        rw [hΦ_fun, PseudoRiemannian.hessian_add g cov contMDiffAt_const hcB2,
          PseudoRiemannian.hessian_const, zero_add, PseudoRiemannian.hessian_smul g cov c₁ hB2,
          LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
          hpf.hessian_fluidB_eq htf y (U' y) (W' y)]
      have hL : PseudoRiemannian.laplaceBeltrami g cov Φ y = 2 * c₁ * fluidB κ ρ σ y := by
        rw [hΦ_fun, PseudoRiemannian.laplaceBeltrami_add g cov contMDiffAt_const hcB2,
          PseudoRiemannian.laplaceBeltrami_const, zero_add,
          PseudoRiemannian.laplaceBeltrami_smul g cov c₁ hB2,
          hpf.laplaceBeltrami_fluidB_eq htf y]; ring
      rw [hΦ.lieDerivRicci_eq hpf.isLeviCivita hU' hW' y, hpf.finrank_eq_four, hH, hL]
      norm_num; ring
    have hΦ_lin : ∀ y : M, Φ y = c₁ * fluidB κ ρ σ y := fun y ↦ by
      have h1 := hYano htf.contMDiff htf.contMDiff y
      have h2 := lieDerivRicci_torseForming_eq hpf htf hΦ htf.contMDiff htf.contMDiff y
      rw [lieDerivOneForm_metricDual_self hpf.isLeviCivita htf.toIsUnitTimelikeField hΦ y] at h2
      rw [htf.toIsUnitTimelikeField.norm_sq_eq y,
        htf.toIsUnitTimelikeField.metricDual_self y] at h1 h2
      linarith
    have hηV_on : ∀ y : M, fluidB κ ρ σ y ≠ 0 →
        metricDual g ξ y (V y) = -c₁ * (6 + fluidB κ ρ σ y) := fun y hBy ↦ by
      obtain ⟨u₀, hu₀_orth, hu₀_ne⟩ := exists_ortho_nonnull hpf.finrank_eq_four
        (htf.toIsUnitTimelikeField.norm_sq_eq y)
      obtain ⟨W', hW', hW'y⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u₀
      have h1 := hYano hW' hW' y
      have h2 := lieDerivRicci_torseForming_eq hpf htf hΦ hW' hW' y
      rw [hW'y, hu₀_orth] at h1 h2
      rw [hΦ_lin y] at h2
      have heq : (2 * fluidB κ ρ σ y * (metricDual g ξ y (V y) + c₁ * (6 + fluidB κ ρ σ y))) *
          g y u₀ u₀ = 0 := by linarith
      have hsum := (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hu₀_ne)).resolve_left
        (mul_ne_zero two_ne_zero hBy)
      linarith
    have hev : (fun y : M ↦ metricDual g ξ y (V y)) =ᶠ[𝓝 x₀]
        fun y : M ↦ -c₁ * (6 + fluidB κ ρ σ y) := by
      filter_upwards [(isOpen_ne.preimage hB_cmd.continuous).mem_nhds hBx₀] with y hy
      exact hηV_on y hy
    have hd_lhs : mvfderiv I (fun y ↦ metricDual g ξ y (V y)) x₀ (ξ x₀) =
        2 * c₁ * fluidB κ ρ σ x₀ := by
      have hfn : (fun y : M ↦ -c₁ * (6 + fluidB κ ρ σ y)) =
          (-c₁) • ((fun _ : M ↦ (6 : ℝ)) + fluidB κ ρ σ) := funext fun _ ↦ rfl
      rw [hev.mvfderiv_eq, hfn, TauCeti.mvfderiv_const_smul_field,
        mvfderiv_add mdifferentiableAt_const (hB_cmd.mdifferentiableAt (by simp)),
        mvfderiv_const, zero_add, smul_apply, smul_eq_mul, hpf.mvfderiv_fluidB_self htf x₀]
      ring
    have hd_rhs : mvfderiv I (fun y ↦ metricDual g ξ y (V y)) x₀ (ξ x₀) =
        -c₁ * fluidB κ ρ σ x₀ := by
      have hlie := htf.lieDerivMetricDual_eq hpf.isLeviCivita
        (hΦ.contMDiff.mdifferentiableAt (by simp)) (htf.contMDiff.mdifferentiableAt (by simp))
        (x := x₀)
      have hself := lieDerivOneForm_metricDual_self hpf.isLeviCivita
        htf.toIsUnitTimelikeField hΦ x₀
      rw [PseudoRiemannian.lieDerivOneForm_def] at hself
      rw [← hlie, hself, hΦ_lin x₀]; ring
    have hc₁0 : c₁ = 0 := by
      have h3c : 3 * c₁ = 0 := (mul_eq_zero.mp (show 3 * c₁ * fluidB κ ρ σ x₀ = 0 by linarith)
        ).resolve_right hBx₀
      linarith
    refine ⟨0, (PseudoRiemannian.isHomotheticWith_iff g cov 0 V).2 <| hΦ.congr fun y ↦ ?_⟩
    rw [hΦ_lin y, hc₁0, zero_mul]

/-- Sharp characterization of when a conformal Killing potential `V` of a conformal Ricci–Yamabe
soliton in a four-dimensional perfect fluid spacetime is proper conformal Killing. -/
theorem theorem_3_4_i_repaired
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hck : PseudoRiemannian.IsConformalKilling g cov V) :
    PseudoRiemannian.IsProperConformalKilling g cov V ↔
      ¬ ∃ c : ℝ, ∀ x : M,
        (κ / 2) * ((α x + β x) * σ x + 3 * (α x - β x) * ρ x) +
          (2 * β x - α x) * lam - Lambda + (1 / 2 : ℝ) * (p x + 1 / 2) = c := by
  rw [PseudoRiemannian.isConformalKilling_iff] at hck
  obtain ⟨Φ, hΦ⟩ := hck
  have hdim : 0 < Module.finrank ℝ E := by rw [hpf.finrank_eq_four]; norm_num
  rw [hΦ.isProperConformalKilling_iff hdim]
  refine not_congr (exists_congr fun c ↦ forall_congr' fun x ↦ ?_)
  rw [conformalFactor_eq hpf hsol hΦ x]

end Theorem34

/-! ### 5. Skew-Endomorphism Curvature, Divergence, and Squared-Norm Identities -/

section Theorem35

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞] [T2Space M]
  {ξ V : Π x : M, TangentSpace I x} {lam κ Lambda : ℝ} {ρ σ α β p : M → ℝ}

/-- Covariant derivative decomposition of the potential vector field `V` of a conformal
Ricci–Yamabe soliton in a four-dimensional perfect fluid spacetime in terms of its
skew-self-adjoint endomorphism `skewEndo g cov V`. -/
theorem theorem_3_5_cov_V_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (x : M) (u : TangentSpace I x) :
    cov V x u =
      -PseudoRiemannian.skewEndo g cov V x u -
        (Lambda - β x * g.scalarCurvature cov x / 2 - (1 / 2 : ℝ) * (p x + 1 / 2) +
          α x * fluidA lam κ ρ σ x) • u -
        (α x * fluidB κ ρ σ x * metricDual g ξ x u) • ξ x := by
  apply (g.flat x).injective
  ext v
  rw [g.flat_apply_apply, g.flat_apply_apply]
  have hs := hsol.soliton_eq x u v
  rw [g.lieDerivMetric_apply, hpf.ricciTensor_eq x u v, hpf.finrank_eq_four,
    metricDual_apply, metricDual_apply, fluidA_apply, fluidB_apply] at hs
  have hsk := PseudoRiemannian.apply_skewEndo_apply g cov V x u v
  rw [PseudoRiemannian.apply_apply_skewEndo, g.apply_comm x (cov V x v) u] at hsk
  simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    g.apply_comm x (ξ x) v, metricDual_apply, fluidA_apply, fluidB_apply]
  have h4 : (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [h4] at hs
  linarith

private theorem cov_cov_V_apply
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    {x : M}
    (hpsi : MDiffAt (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
      (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) x)
    (hαB : MDiffAt (fun y ↦ α y * fluidB κ ρ σ y) x)
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (w : TangentSpace I x) :
    cov (fun y ↦ cov V y (Z y)) x w =
      -(cov.hom cov (PseudoRiemannian.skewEndo g cov V) x w (Z x) +
          PseudoRiemannian.skewEndo g cov V x (cov Z x w)) -
        (mvfderiv I (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
            (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) x w • Z x +
          (Lambda - β x * g.scalarCurvature cov x / 2 - (1 / 2 : ℝ) * (p x + 1 / 2) +
            α x * fluidA lam κ ρ σ x) • cov Z x w) -
        ((mvfderiv I (fun y ↦ α y * fluidB κ ρ σ y) x w * metricDual g ξ x (Z x) +
            (α x * fluidB κ ρ σ x) * (metricDual g ξ x (cov Z x w) + g x w (Z x) +
              metricDual g ξ x w * metricDual g ξ x (Z x))) • ξ x +
          (α x * fluidB κ ρ σ x * metricDual g ξ x (Z x)) • (w + metricDual g ξ x w • ξ x)) := by
  let psi : M → ℝ := fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
    (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y
  let αB : M → ℝ := fun y ↦ α y * fluidB κ ρ σ y
  let F := PseudoRiemannian.skewEndo g cov V
  have hFd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (F y)) x :=
    (PseudoRiemannian.contMDiff_skewEndo g cov hsol.contMDiff).mdifferentiable (by simp) x
  have hZd := hZ.mdifferentiableAt (x := x) (by simp)
  have hξd := htf.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hFZd : MDiffAt (T% (fun y ↦ F y (Z y))) x := hFd.clm_bundle_apply hZd
  have hηZ : MDiffAt (fun y ↦ metricDual g ξ y (Z y)) x := by
    rw [show (fun y ↦ metricDual g ξ y (Z y)) = fun y ↦ g y (ξ y) (Z y) from
      funext fun y ↦ metricDual_eq_apply_left g ξ y (Z y)]
    exact g.mdifferentiableAt_apply hξd hZd
  have hαBη : MDiffAt (fun y ↦ αB y * metricDual g ξ y (Z y)) x := hαB.mul hηZ
  have hfun : (fun y ↦ cov V y (Z y)) =
      ((-1 : ℝ) • (fun y ↦ F y (Z y))) +
        ((-psi) • Z + (-(fun y ↦ αB y * metricDual g ξ y (Z y))) • ξ) := funext fun y ↦ by
    have h := theorem_3_5_cov_V_eq hpf hsol y (Z y)
    change cov V y (Z y) = (-1 : ℝ) • F y (Z y) + ((-psi y) • Z y +
      (-(αB y * metricDual g ξ y (Z y))) • ξ y)
    rw [h]
    change -(F y (Z y)) - psi y • Z y - (αB y * metricDual g ξ y (Z y)) • ξ y = _
    module
  have h1d : MDiffAt (T% ((-1 : ℝ) • (fun y ↦ F y (Z y)))) x :=
    (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section hFZd
  have h2d : MDiffAt (T% ((-psi) • Z)) x := hpsi.neg.smul_section hZd
  have h3d : MDiffAt (T% ((-(fun y ↦ αB y * metricDual g ξ y (Z y))) • ξ)) x :=
    hαBη.neg.smul_section hξd
  rw [hfun,
    cov.isCovariantDerivativeOnUniv.add h1d (mdifferentiableAt_add_section h2d h3d), add_apply,
    cov.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hFZd, smul_apply, neg_one_smul,
    cov.isCovariantDerivativeOnUniv.add h2d h3d, add_apply,
    cov.isCovariantDerivativeOnUniv.leibniz hZd hpsi.neg, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply,
    cov.isCovariantDerivativeOnUniv.leibniz hξd hαBη.neg, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply,
    show mvfderiv I (-psi) x w = -mvfderiv I psi x w by
      rw [show (-psi : M → ℝ) = fun y ↦ -(psi y) from rfl, mvfderiv_fun_neg, neg_apply],
    show mvfderiv I (-(fun y ↦ αB y * metricDual g ξ y (Z y))) x w =
      -mvfderiv I (fun y ↦ αB y * metricDual g ξ y (Z y)) x w by
      rw [show (-(fun y ↦ αB y * metricDual g ξ y (Z y)) : M → ℝ) =
        fun y ↦ -(αB y * metricDual g ξ y (Z y)) from rfl, mvfderiv_fun_neg, neg_apply]]
  have hcovFZ : cov (fun y ↦ F y (Z y)) x w = cov.hom cov F x w (Z x) + F x (cov Z x w) := by
    rw [cov.hom_apply cov hFd hZd w]; abel
  have hd_mul : mvfderiv I (fun y ↦ αB y * metricDual g ξ y (Z y)) x w =
      mvfderiv I αB x w * metricDual g ξ x (Z x) +
        αB x * mvfderiv I (fun y ↦ metricDual g ξ y (Z y)) x w := by
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w) (mvfderiv_mul hαB hηZ)
    simp only [add_apply, smul_apply, smul_eq_mul] at h
    rw [show (fun y ↦ αB y * metricDual g ξ y (Z y)) = αB * fun y ↦ metricDual g ξ y (Z y) from
      rfl, h]; ring
  have hm_η : mvfderiv I (fun y ↦ metricDual g ξ y (Z y)) x w =
      metricDual g ξ x (cov Z x w) + g x w (Z x) +
        metricDual g ξ x w * metricDual g ξ x (Z x) := by
    linarith [htf.cov_metricDual_eq hpf.isLeviCivita hZd w]
  rw [hcovFZ, hd_mul, hm_η, htf.cov_eq x w]
  simp only [Pi.neg_apply]
  change _ = -(cov.hom cov F x w (Z x) + F x (cov Z x w)) -
    (mvfderiv I psi x w • Z x + psi x • cov Z x w) - _
  module

private theorem curvature_V_repaired_aux
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    {x : M}
    (hpsi : MDiffAt (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
      (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) x)
    (hαB : MDiffAt (fun y ↦ α y * fluidB κ ρ σ y) x)
    (u v : TangentSpace I x) :
    cov.curvatureTensor x u v (V x) =
      cov.hom cov (PseudoRiemannian.skewEndo g cov V) x v u -
        cov.hom cov (PseudoRiemannian.skewEndo g cov V) x u v +
        (α x * fluidB κ ρ σ x) • (metricDual g ξ x u • v - metricDual g ξ x v • u) +
        (mvfderiv I (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
            (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) x v • u -
          mvfderiv I (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
            (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) x u • v) +
        (mvfderiv I (fun y ↦ α y * fluidB κ ρ σ y) x v * metricDual g ξ x u -
          mvfderiv I (fun y ↦ α y * fluidB κ ρ σ y) x u * metricDual g ξ x v) • ξ x := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have htor := (torsion_eq_zero_iff cov).1 hpf.isLeviCivita.torsion (x := x)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  rw [cov.curvatureTensor_apply x hX hY hsol.contMDiff, curvatureOperator_apply,
    cov_cov_V_apply hpf htf hsol hpsi hαB hY (X x),
    cov_cov_V_apply hpf htf hsol hpsi hαB hX (Y x),
    theorem_3_5_cov_V_eq hpf hsol x (mlieBracket I X Y x),
    ← htor, map_sub, map_sub, g.apply_comm x (Y x) (X x)]
  module

private theorem div_repaired_aux
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    {x : M}
    (hpsi : MDiffAt (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
      (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) x)
    (hαB : MDiffAt (fun y ↦ α y * fluidB κ ρ σ y) x)
    (y : TangentSpace I x) :
    PseudoRiemannian.divSkewEndo g cov V x y =
      -fluidB κ ρ σ x * (3 * α x + metricDual g ξ x (V x)) * metricDual g ξ x y -
        fluidA lam κ ρ σ x * metricDual g V x y +
        3 * mvfderiv I (fun z ↦ Lambda - β z * g.scalarCurvature cov z / 2 -
          (1 / 2 : ℝ) * (p z + 1 / 2) + α z * fluidA lam κ ρ σ z) x y -
        mvfderiv I (fun z ↦ α z * fluidB κ ρ σ z) x y -
        mvfderiv I (fun z ↦ α z * fluidB κ ρ σ z) x (ξ x) * metricDual g ξ x y := by
  let psi : M → ℝ := fun z ↦ Lambda - β z * g.scalarCurvature cov z / 2 -
    (1 / 2 : ℝ) * (p z + 1 / 2) + α z * fluidA lam κ ρ σ z
  let αB : M → ℝ := fun z ↦ α z * fluidB κ ρ σ z
  let F := PseudoRiemannian.skewEndo g cov V
  let ηL : Module.Dual ℝ (TangentSpace I x) := (metricDual g ξ x).toLinearMap
  let gyL : Module.Dual ℝ (TangentSpace I x) := (g x y).toLinearMap
  let dpsiL : Module.Dual ℝ (TangentSpace I x) := (mvfderiv I psi x).toLinearMap
  let dαBL : Module.Dual ℝ (TangentSpace I x) := (mvfderiv I αB x).toLinearMap
  have hB :
      (g x).toBilinForm.compLeft (((cov.curvatureTensor x).flip y).flip (V x)) =
        -((g x).toBilinForm.compRight ((cov.hom cov F x).toLinearMap₁₂.flip y)) +
          (αB x) • (ηL.smulRight gyL - (metricDual g ξ x y) • (g x).toBilinForm) +
          ((mvfderiv I psi x y) • (g x).toBilinForm - dpsiL.smulRight gyL) +
          ((mvfderiv I αB x y) • (ηL.smulRight ηL) -
            (metricDual g ξ x y) • (dαBL.smulRight ηL)) := by
    ext w z
    have hcurv := congrArg (fun q ↦ g x q z) (curvature_V_repaired_aux hpf htf hsol hpsi hαB w y)
    have hcyc := PseudoRiemannian.skewEndo_cyclic_sum_eq_zero hpf.isLeviCivita hsol.contMDiff
      x w y z
    have hskew := PseudoRiemannian.apply_hom_skewEndo_comm hpf.isLeviCivita.isMetricCompatible
      hsol.contMDiff x w y z
    have hcomm := g.apply_comm x (cov.hom cov F x y w) z
    have hcomp : ((g x).toBilinForm.compRight ((cov.hom cov F x).toLinearMap₁₂.flip y)) w z =
        g x w (cov.hom cov F x z y) := rfl
    simp only [LinearMap.BilinForm.compLeft_apply, LinearMap.flip_apply,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      hcomp, LinearMap.smulRight_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, ηL, gyL, dpsiL, dαBL,
      psi, αB, F]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      ← metricDual_eq_apply_left g ξ x z] at hcurv
    dsimp only [F] at hcomm
    linarith
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hB
  rw [← g.ricciTensor_eq_metricTrace cov x y (V x),
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_neg,
    ← PseudoRiemannian.divSkewEndo_eq_metricTrace g cov V x y,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_sub,
    metricTrace_smulRight_metric x ηL y, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, metricTrace_smulRight_metric x dpsiL y,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    hpf.isUnitTimelike.metricTrace_metricDual_sq x,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smulRight,
    ← g.sharp_eq_metricSharp x, sharp_metricDual g ξ x,
    TauCeti.finrank_tangentSpace, hpf.finrank_eq_four, hpf.ricciTensor_eq x y (V x)] at htr
  simp only [ηL, dpsiL, dαBL, ContinuousLinearMap.coe_coe, Nat.cast_ofNat,
    ← metricDual_apply g V x y, psi, αB] at htr
  linarith

private theorem contMDiff_psi
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hβ : ContMDiff I 𝓘(ℝ) ∞ β) (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
      (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) :=
  ((contMDiff_const.sub ((hβ.mul (PseudoRiemannian.contMDiff_scalarCurvature g cov)).div_const 2)
    ).sub (contMDiff_const.mul (hp.add contMDiff_const))).add
    (hα.mul (hpf.contMDiff_fluidA htf))

/-- Repaired curvature action `R(u, v) V` for a conformal Ricci–Yamabe soliton in a
four-dimensional torse-forming perfect fluid spacetime with smooth coefficients `α, β, p`. -/
theorem theorem_3_5_curvature_V_repaired
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hβ : ContMDiff I 𝓘(ℝ) ∞ β) (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (x : M) (u v : TangentSpace I x) :
    cov.curvatureTensor x u v (V x) =
      cov.hom cov (PseudoRiemannian.skewEndo g cov V) x v u -
        cov.hom cov (PseudoRiemannian.skewEndo g cov V) x u v +
        (α x * fluidB κ ρ σ x) • (metricDual g ξ x u • v - metricDual g ξ x v • u) +
        (mvfderiv I (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
            (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) x v • u -
          mvfderiv I (fun y ↦ Lambda - β y * g.scalarCurvature cov y / 2 -
            (1 / 2 : ℝ) * (p y + 1 / 2) + α y * fluidA lam κ ρ σ y) x u • v) +
        (mvfderiv I (fun y ↦ α y * fluidB κ ρ σ y) x v * metricDual g ξ x u -
          mvfderiv I (fun y ↦ α y * fluidB κ ρ σ y) x u * metricDual g ξ x v) • ξ x :=
  curvature_V_repaired_aux hpf htf hsol
    ((contMDiff_psi hpf htf hα hβ hp).mdifferentiableAt (by simp))
    ((hα.mul (hpf.contMDiff_fluidB htf)).mdifferentiableAt (by simp)) u v

/-- Sharp repaired divergence formula for `skewEndo g cov V` in a four-dimensional torse-forming
perfect fluid spacetime with smooth soliton coefficients `α, β, p`. -/
theorem theorem_3_5_div_repaired
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hβ : ContMDiff I 𝓘(ℝ) ∞ β) (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (x : M) (y : TangentSpace I x) :
    PseudoRiemannian.divSkewEndo g cov V x y =
      -fluidB κ ρ σ x * (3 * α x + metricDual g ξ x (V x)) * metricDual g ξ x y -
        fluidA lam κ ρ σ x * metricDual g V x y +
        3 * mvfderiv I (fun z ↦ Lambda - β z * g.scalarCurvature cov z / 2 -
          (1 / 2 : ℝ) * (p z + 1 / 2) + α z * fluidA lam κ ρ σ z) x y -
        mvfderiv I (fun z ↦ α z * fluidB κ ρ σ z) x y -
        mvfderiv I (fun z ↦ α z * fluidB κ ρ σ z) x (ξ x) * metricDual g ξ x y :=
  div_repaired_aux hpf htf hsol
    ((contMDiff_psi hpf htf hα hβ hp).mdifferentiableAt (by simp))
    ((hα.mul (hpf.contMDiff_fluidB htf)).mdifferentiableAt (by simp)) y

/-- Exact constant-coefficient specialization of the divergence identity: when both the metric
coefficient `psi` and `α` are constant, the derivative corrections vanish identically (the `dB`
terms cancel via the Bianchi identity `dB = 2 B η`). -/
theorem theorem_3_5_div_of_const_psi_const_alpha
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (hconst : ∃ c₁ c₂ : ℝ,
      (∀ z : M, Lambda - β z * g.scalarCurvature cov z / 2 - (1 / 2 : ℝ) * (p z + 1 / 2) +
        α z * fluidA lam κ ρ σ z = c₁) ∧
      (∀ z : M, α z = c₂))
    (x : M) (y : TangentSpace I x) :
    PseudoRiemannian.divSkewEndo g cov V x y =
      -κ * (σ x + ρ x) * (3 * α x + metricDual g ξ x (V x)) * metricDual g ξ x y -
        (lam + κ * (σ x - ρ x) / 2) * metricDual g V x y := by
  obtain ⟨c₁, c₂, hpsi_c, hα_c⟩ := hconst
  have hpsi_fun : (fun z : M ↦ Lambda - β z * g.scalarCurvature cov z / 2 -
      (1 / 2 : ℝ) * (p z + 1 / 2) + α z * fluidA lam κ ρ σ z) = fun _ : M ↦ c₁ :=
    funext hpsi_c
  have hαB_fun : (fun z : M ↦ α z * fluidB κ ρ σ z) = c₂ • fluidB κ ρ σ :=
    funext fun z ↦ by simp [hα_c z]
  have hpsi_d : MDiffAt (fun z : M ↦ Lambda - β z * g.scalarCurvature cov z / 2 -
      (1 / 2 : ℝ) * (p z + 1 / 2) + α z * fluidA lam κ ρ σ z) x := by
    rw [hpsi_fun]; exact mdifferentiableAt_const
  have hαB_d : MDiffAt (fun z : M ↦ α z * fluidB κ ρ σ z) x := by
    rw [hαB_fun]; exact ((hpf.contMDiff_fluidB htf).mdifferentiableAt (by simp)).const_smul c₂
  have hdiv := div_repaired_aux hpf htf hsol hpsi_d hαB_d y
  rw [hpsi_fun, hαB_fun, mvfderiv_const, zero_apply, TauCeti.mvfderiv_const_smul_field,
    smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, hpf.mvfderiv_fluidB_eq htf x y,
    hpf.mvfderiv_fluidB_self htf x, fluidA_apply, fluidB_apply] at hdiv
  linarith

/-- Pointwise squared-norm identity relating the differential of `g(V, V)`, the skew endomorphism
`skewEndo g cov V`, and the metric Lie derivative `𝓛_V g`. -/
theorem theorem_3_5_norm_sq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hsol : IsConformalRicciYamabeSoliton g cov V Lambda α β p)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (V y) (V y)) x u +
      2 * g x (PseudoRiemannian.skewEndo g cov V x u) (V x) -
      g.lieDerivMetric cov V x u (V x) = 0 :=
  PseudoRiemannian.mvfderiv_self_add_two_apply_skewEndo_sub_lieDerivMetric
    hpf.isLeviCivita.isMetricCompatible (hsol.contMDiff.mdifferentiableAt (by simp)) u

end Theorem35

/-! ### 6. Concrete de Sitter Witness and Counterexamples on `expFlatRWMetric` -/

section ExpFlatModels

private theorem finrank_expFlatRW_model :
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

private theorem isTorseFormingUnitTimelike_expFlatRW :
    IsTorseFormingUnitTimelike expFlatRWMetric expFlatRWMetric.leviCivitaConnection
      expFlatRWUnitField :=
  ⟨⟨contMDiff_expFlatRWUnitField, expFlatRWMetric_unitField_self⟩, fun q u ↦ by
    rw [metricDual_apply]; exact expFlatRWUnitField_torseForming q u⟩

private theorem isPerfectFluidSpacetime_expFlatRW_vacuum :
    IsPerfectFluidSpacetime expFlatRWMetric expFlatRWMetric.leviCivitaConnection
      expFlatRWUnitField 3 1 (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨finrank_expFlatRW_model, expFlatRWMetric.isLeviCivitaConnection_leviCivitaConnection,
    isTorseFormingUnitTimelike_expFlatRW.toIsUnitTimelikeField, fun q u v ↦ ?_⟩
  rw [ricciTensor_expFlatRWMetric, scalarCurvature_expFlatRWMetric,
    perfectFluidStressEnergy_apply]; ring

private theorem contMDiff_exp_mul_time_flat (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ Real.exp (c * q.1.1)) :=
  Real.contDiff_exp.contMDiff.comp
    (contMDiff_const.mul (contMDiff_subtype_val.comp contMDiff_fst))

private abbrev expFlatCanonicalField :
    Π q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q :=
  grwCanonicalField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) expScale

private theorem leviCivita_expFlatCanonicalField
    (q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :
    expFlatRWMetric.leviCivitaConnection expFlatCanonicalField q u = Real.exp q.1.1 • u := by
  rw [expFlatRWMetric_def, expFlatCanonicalField,
    leviCivitaConnection_grwCanonicalField, timeDeriv_expScale, expScale_apply]

private theorem isConformalKillingWith_expFlatCanonicalField :
    PseudoRiemannian.IsConformalKillingWith expFlatRWMetric
      expFlatRWMetric.leviCivitaConnection (fun q ↦ Real.exp q.1.1) expFlatCanonicalField := by
  refine ⟨contMDiff_grwCanonicalField (⊤ : Opens ℝ) contMDiff_expScale, fun q u v ↦ ?_⟩
  rw [expFlatRWMetric.lieDerivMetric_apply, leviCivita_expFlatCanonicalField,
    leviCivita_expFlatCanonicalField, map_smul, map_smul, smul_apply, smul_eq_mul]; ring

private theorem isConformalRicciYamabeSoliton_expFlatCanonicalField :
    IsConformalRicciYamabeSoliton expFlatRWMetric expFlatRWMetric.leviCivitaConnection
      expFlatCanonicalField 0 (fun _ ↦ 1) (fun _ ↦ 0) (fun q ↦ 2 * Real.exp q.1.1 + 11 / 2) := by
  refine ⟨contMDiff_grwCanonicalField (⊤ : Opens ℝ) contMDiff_expScale, fun q u v ↦ ?_⟩
  rw [isConformalKillingWith_expFlatCanonicalField.lieDerivMetric_eq q u v,
    ricciTensor_expFlatRWMetric, scalarCurvature_expFlatRWMetric, finrank_expFlatRW_model]
  norm_num; ring

private theorem skewEndo_expFlatCanonicalField
    (q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    PseudoRiemannian.skewEndo expFlatRWMetric expFlatRWMetric.leviCivitaConnection
      expFlatCanonicalField q = 0 := by
  ext v
  apply (expFlatRWMetric.flat q).injective
  ext u
  rw [expFlatRWMetric.flat_apply_apply, expFlatRWMetric.flat_apply_apply,
    expFlatRWMetric.apply_comm q (PseudoRiemannian.skewEndo _ _ _ q v) u,
    PseudoRiemannian.apply_apply_skewEndo, leviCivita_expFlatCanonicalField,
    leviCivita_expFlatCanonicalField, map_smul, map_smul, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, expFlatRWMetric.apply_comm q v u, zero_apply, map_zero, zero_apply]
  ring

/-- Non-vacuity witness on the flat-fiber exponential Robertson–Walker (de Sitter) spacetime
`expFlatRWMetric` with canonical proper conformal Killing potential `V = e^t ∂_t`, `α = 1`,
`β = 0`, `Lambda = 0`, and `p(t, y) = 2 e^t + 11 / 2`. -/
theorem exists_expFlatRW_theorem_3_3_witness :
    let g := expFlatRWMetric
    let cov := expFlatRWMetric.leviCivitaConnection
    let ξ := expFlatRWUnitField
    let V := grwCanonicalField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) expScale
    IsPerfectFluidSpacetime g cov ξ 3 1 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsTorseFormingUnitTimelike g cov ξ ∧
      IsConformalRicciYamabeSoliton g cov V 0 (fun _ ↦ 1) (fun _ ↦ 0)
        (fun q ↦ 2 * Real.exp q.1.1 + 11 / 2) ∧
      PseudoRiemannian.IsConformalKilling g cov V ∧
      PseudoRiemannian.IsEinstein g cov :=
  ⟨isPerfectFluidSpacetime_expFlatRW_vacuum, isTorseFormingUnitTimelike_expFlatRW,
    isConformalRicciYamabeSoliton_expFlatCanonicalField,
    (PseudoRiemannian.isConformalKilling_iff _ _ _).2
      ⟨fun q ↦ Real.exp q.1.1, isConformalKillingWith_expFlatCanonicalField⟩,
    (PseudoRiemannian.isEinstein_iff _ _).2
      ⟨fun _ ↦ 3, (PseudoRiemannian.isEinsteinWith_iff _ _ _).2 ricciTensor_expFlatRWMetric⟩⟩

/-- Counterexample refuting the claim that non-constant `(α, β, p)` force a conformal Killing
potential `V` to be proper conformal Killing: on `expFlatRWMetric` with `V = 0`, smooth
non-constant `α(t, y) = 1 + e^{-t}` (nowhere zero), `β(t, y) = e^{-t}`, and
`p(t, y) = 11 / 2 - 6 e^{-t}`, all standing hypotheses hold while `V = 0` is homothetic. -/
theorem theorem_3_4_i_counterexample :
    let g := expFlatRWMetric
    let cov := expFlatRWMetric.leviCivitaConnection
    let ξ := expFlatRWUnitField
    let V : Π q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q := 0
    let α : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ 1 + Real.exp (-q.1.1)
    let β : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ Real.exp (-q.1.1)
    let p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ 11 / 2 - 6 * Real.exp (-q.1.1)
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞ α ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞ β ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞ p ∧
      (∀ q, α q ≠ 0) ∧
      (¬ ∃ c : ℝ, ∀ q, α q = c) ∧
      (¬ ∃ c : ℝ, ∀ q, β q = c) ∧
      (¬ ∃ c : ℝ, ∀ q, p q = c) ∧
      IsPerfectFluidSpacetime g cov ξ 3 1 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsTorseFormingUnitTimelike g cov ξ ∧
      IsConformalRicciYamabeSoliton g cov V 0 α β p ∧
      PseudoRiemannian.IsConformalKilling g cov V ∧
      PseudoRiemannian.IsHomotheticWith g cov 0 V ∧
      ¬ PseudoRiemannian.IsProperConformalKilling g cov V := by
  dsimp only
  have hexp_cmd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-q.1.1)) := by
    simpa only [neg_one_mul] using contMDiff_exp_mul_time_flat (-1)
  have hq_ne : Real.exp (-(0 : ℝ)) ≠ Real.exp (-(1 : ℝ)) :=
    (Real.exp_lt_exp.mpr (by norm_num : -(1 : ℝ) < -(0 : ℝ))).ne'
  have hhom : PseudoRiemannian.IsHomotheticWith expFlatRWMetric
      expFlatRWMetric.leviCivitaConnection 0 0 :=
    (PseudoRiemannian.isHomotheticWith_iff _ _ _ _).2
      ⟨contMDiff_zeroSection ℝ _, fun q u v ↦ by rw [expFlatRWMetric.lieDerivMetric_zero]; simp⟩
  have hck : PseudoRiemannian.IsConformalKilling expFlatRWMetric
      expFlatRWMetric.leviCivitaConnection 0 :=
    (PseudoRiemannian.isConformalKilling_iff _ _ _).2
      ⟨fun _ ↦ 0, (PseudoRiemannian.isHomotheticWith_iff _ _ _ _).1 hhom⟩
  have hnot_prop : ¬ PseudoRiemannian.IsProperConformalKilling expFlatRWMetric
      expFlatRWMetric.leviCivitaConnection 0 := fun hprop ↦
    ((PseudoRiemannian.isProperConformalKilling_iff _ _ _).1 hprop).2
      ((PseudoRiemannian.isHomothetic_iff _ _ _).2 ⟨0, hhom⟩)
  refine ⟨contMDiff_const.add hexp_cmd, hexp_cmd,
    contMDiff_const.sub (contMDiff_const.mul hexp_cmd), fun q ↦ by positivity,
    fun ⟨c, hc⟩ ↦ hq_ne (by
      have h0 : 1 + Real.exp (-(0 : ℝ)) = c := hc (⟨0, trivial⟩, 0)
      have h1 : 1 + Real.exp (-(1 : ℝ)) = c := hc (⟨1, trivial⟩, 0)
      linarith),
    fun ⟨c, hc⟩ ↦ hq_ne (by
      have h0 : Real.exp (-(0 : ℝ)) = c := hc (⟨0, trivial⟩, 0)
      have h1 : Real.exp (-(1 : ℝ)) = c := hc (⟨1, trivial⟩, 0)
      linarith),
    fun ⟨c, hc⟩ ↦ hq_ne (by
      have h0 : 11 / 2 - 6 * Real.exp (-(0 : ℝ)) = c := hc (⟨0, trivial⟩, 0)
      have h1 : 11 / 2 - 6 * Real.exp (-(1 : ℝ)) = c := hc (⟨1, trivial⟩, 0)
      exact mul_left_cancel₀ (by norm_num : (6 : ℝ) ≠ 0)
        (sub_right_inj.mp (h0.trans h1.symm))),
    isPerfectFluidSpacetime_expFlatRW_vacuum, isTorseFormingUnitTimelike_expFlatRW,
    ⟨contMDiff_zeroSection ℝ _, fun q u v ↦ ?_⟩, hck, hhom, hnot_prop⟩
  rw [expFlatRWMetric.lieDerivMetric_zero, LinearMap.zero_apply, LinearMap.zero_apply,
    ricciTensor_expFlatRWMetric, scalarCurvature_expFlatRWMetric, finrank_expFlatRW_model]
  norm_num; ring

/-- Counterexample refuting the uncorrected divergence formula when the conformal pressure field
`p` is time-dependent: on `expFlatRWMetric` with `V = e^t ∂_t`, constant `α = 1`, `β = 0`,
`Lambda = 0`, and smooth `p(t, y) = 2 e^t + 11 / 2`, the skew endomorphism vanishes identically
so `(div F)(ξ) = 0`, whereas the uncorrected right-hand side evaluates to `3 ≠ 0` at `t = 0`. -/
theorem theorem_3_5_counterexample :
    let g := expFlatRWMetric
    let cov := expFlatRWMetric.leviCivitaConnection
    let ξ := expFlatRWUnitField
    let V := grwCanonicalField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) expScale
    let x : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) := (⟨0, trivial⟩, 0)
    IsPerfectFluidSpacetime g cov ξ 3 1 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsTorseFormingUnitTimelike g cov ξ ∧
      IsConformalRicciYamabeSoliton g cov V 0 (fun _ ↦ 1) (fun _ ↦ 0)
        (fun q ↦ 2 * Real.exp q.1.1 + 11 / 2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞
        (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.exp q.1.1 + 11 / 2) ∧
      (∀ q, PseudoRiemannian.skewEndo g cov V q = 0) ∧
      PseudoRiemannian.divSkewEndo g cov V x (ξ x) = 0 ∧
      (-(1 : ℝ) * (0 + 0) * (3 * 1 + metricDual g ξ x (V x)) * metricDual g ξ x (ξ x) -
        (3 + 1 * (0 - 0) / 2) * metricDual g V x (ξ x)) = 3 ∧
      PseudoRiemannian.divSkewEndo g cov V x (ξ x) ≠
        -(1 : ℝ) * (0 + 0) * (3 * 1 + metricDual g ξ x (V x)) * metricDual g ξ x (ξ x) -
          (3 + 1 * (0 - 0) / 2) * metricDual g V x (ξ x) := by
  dsimp only
  let x : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) := (⟨0, trivial⟩, 0)
  have hdiv0 : PseudoRiemannian.divSkewEndo expFlatRWMetric expFlatRWMetric.leviCivitaConnection
      expFlatCanonicalField x (expFlatRWUnitField x) = 0 :=
    divSkewEndo_eq_zero_of_skewEndo_eq_zero
      (contMDiff_grwCanonicalField (⊤ : Opens ℝ) contMDiff_expScale)
      skewEndo_expFlatCanonicalField x (expFlatRWUnitField x)
  have hVx : expFlatCanonicalField x = expFlatRWUnitField x := by
    rw [expFlatCanonicalField, grwCanonicalField_eq_smul_grwUnitTimeField, expScale_apply,
      ← expFlatRWUnitField_def]
    change Real.exp 0 • expFlatRWUnitField x = expFlatRWUnitField x
    rw [Real.exp_zero, one_smul]
  have hηV : metricDual expFlatRWMetric expFlatCanonicalField x (expFlatRWUnitField x) = -1 := by
    rw [metricDual_apply, hVx, expFlatRWMetric_unitField_self]
  have hrhs :
      -(1 : ℝ) * (0 + 0) *
          (3 * 1 + metricDual expFlatRWMetric expFlatRWUnitField x (expFlatCanonicalField x)) *
          metricDual expFlatRWMetric expFlatRWUnitField x (expFlatRWUnitField x) -
        (3 + 1 * (0 - 0) / 2) *
          metricDual expFlatRWMetric expFlatCanonicalField x (expFlatRWUnitField x) = 3 := by
    rw [hηV]; ring
  have hp_cmd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.exp q.1.1 + 11 / 2) :=
    (contMDiff_const.mul (by simpa only [one_mul] using contMDiff_exp_mul_time_flat 1)).add
      contMDiff_const
  exact ⟨isPerfectFluidSpacetime_expFlatRW_vacuum, isTorseFormingUnitTimelike_expFlatRW,
    isConformalRicciYamabeSoliton_expFlatCanonicalField, hp_cmd,
    skewEndo_expFlatCanonicalField, hdiv0, hrhs, by rw [hdiv0, hrhs]; norm_num⟩

end ExpFlatModels

end

end Papers.arxiv_2105_11142
