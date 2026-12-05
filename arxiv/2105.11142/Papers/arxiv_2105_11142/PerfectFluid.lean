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

public import Papers.arxiv_2105_11142.Defs
public import PaperLib.Geometry.PseudoRiemannian.ConformalCalculus
public import PaperLib.Geometry.PseudoRiemannian.BilinearDivergence

import PaperLib.LinearAlgebra.Charpoly.Algebraic
import PaperLib.LinearAlgebra.End.Projective
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Four-Dimensional Perfect Fluid Spacetimes and Torse-Forming Vector Fields

This module formalizes Section 2 of Roy, Dey, and Bhattacharyya, *Geometrical structure in a
perfect fluid spacetime with conformal Ricci-Yamabe soliton* (`arXiv:2105.11142`), together with
the conservation laws implied by the twice-contracted second Bianchi identity for four-dimensional
perfect fluid spacetimes admitting a torse-forming unit timelike velocity field.

## Main declarations

- `IsPerfectFluidSpacetime.ricciTensor_eq_with_scalar`,
  `IsPerfectFluidSpacetime.scalarCurvature_eq`, `IsPerfectFluidSpacetime.ricciTensor_eq`,
  `IsPerfectFluidSpacetime.ricciOp_eq`: contractions and Ricci decompositions in a
  four-dimensional perfect fluid spacetime.
- `perfectFluidStressEnergy_radiation`, `IsPerfectFluidSpacetime.scalarCurvature_radiation`,
  `perfectFluidStressEnergy_dust`: radiation-fluid and dust-fluid specializations.
- `stressEnergyOp`, `stressEnergyOp_apply`, `stressEnergyOp_self`, `stressEnergyOp_of_ortho`,
  `charpoly_stressEnergyOp`, `charpoly_einsteinTensor_ne_paper_claim`: characteristic polynomial of
  the raised stress-energy operator $T^\sharp$, including the sign discrepancy in Section 2.
- `IsTorseFormingUnitTimelike.cov_self_eq_zero`,
  `IsTorseFormingUnitTimelike.cov_metricDual_eq`,
  `IsTorseFormingUnitTimelike.curvatureTensor_apply_self`,
  `IsTorseFormingUnitTimelike.metricDual_curvatureTensor`,
  `IsTorseFormingUnitTimelike.lieDerivMetric_eq`,
  `IsTorseFormingUnitTimelike.ricciTensor_apply_self`,
  `IsTorseFormingUnitTimelike.ricciTensor_self_self`,
  `IsTorseFormingUnitTimelike.divVec_eq`,
  `IsTorseFormingUnitTimelike.lieDerivMetricDual_eq`: identities for torse-forming unit timelike
  vector fields in arbitrary finite dimension.
- `IsPerfectFluidSpacetime.fluidA_sub_fluidB_eq_three`,
  `IsPerfectFluidSpacetime.scalarCurvature_eq_twelve_add_three_mul_fluidB`,
  `IsPerfectFluidSpacetime.fluidB_eq_scalarCurvature_sub_twelve_div_three`,
  `IsPerfectFluidSpacetime.contMDiff_fluidB`, `IsPerfectFluidSpacetime.contMDiff_fluidA`,
  `IsPerfectFluidSpacetime.mvfderiv_fluidB_eq`, `IsPerfectFluidSpacetime.mvfderiv_fluidB_self`,
  `IsPerfectFluidSpacetime.grad_fluidB_eq`, `IsPerfectFluidSpacetime.hessian_fluidB_eq`,
  `IsPerfectFluidSpacetime.laplaceBeltrami_fluidB_eq`: contracted Bianchi conservation laws for a
  four-dimensional perfect fluid spacetime with a torse-forming unit timelike field.

## Source correspondence

`main.tex` (`arXiv:2105.11142`), Section 2:
- `\label{2.3}`–`\label{2.6}`: Einstein equation contractions, scalar curvature, Ricci tensor,
  and Ricci operator.
- Example 2.1, dust fluid (`p. 5`), and characteristic polynomial of $T^\sharp$.
- `\label{2.7}`–`\label{2.12}`: torse-forming unit timelike curvature, Ricci, divergence, and
  Lie-derivative identities.

## Formalization Notes

In Section 2 (unnumbered characteristic polynomial remark), the paper states
$\chi(\tau) = (\tau - 8\pi \sigma)(\tau - 8\pi \rho)^3$ for $8\pi T^\sharp$. With signature
$(-, +, +, +)$ and $g(\xi, \xi) = -1$, $T^\sharp \xi = -\sigma \xi$, so the true characteristic
polynomial of $\kappa T^\sharp$ is $(\tau + \kappa \sigma)(\tau - \kappa \rho)^3$ (proved in
`charpoly_stressEnergyOp` and refuted against the paper's sign in
`charpoly_einsteinTensor_ne_paper_claim`).
-/

public section

namespace Papers.arxiv_2105_11142

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Four-Dimensional Perfect Fluid Contractions, Special Fluids, and Spectrum -/

section PerfectFluidContractions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section FieldEqs

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞] [T2Space M]
  {ξ : Π x : M, TangentSpace I x} {lam κ : ℝ} {ρ σ : M → ℝ}

/-- Rearranged form of Einstein's field equation solving for the Ricci tensor in terms of scalar
curvature, pressure, and energy density. -/
theorem IsPerfectFluidSpacetime.ricciTensor_eq_with_scalar
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v =
      (-lam + g.scalarCurvature cov x / 2 + κ * ρ x) * g x u v +
        κ * (σ x + ρ x) * (metricDual g ξ x u * metricDual g ξ x v) := by
  have he := hpf.einstein_eq x u v
  rw [perfectFluidStressEnergy_apply] at he
  linarith

/-- Scalar curvature of a four-dimensional perfect fluid spacetime:
`r = 4 lam + κ (σ - 3 ρ)`. -/
theorem IsPerfectFluidSpacetime.scalarCurvature_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ) (x : M) :
    g.scalarCurvature cov x = 4 * lam + κ * (σ x - 3 * ρ x) := by
  have hB : cov.ricciTensor x =
      (-lam + g.scalarCurvature cov x / 2 + κ * ρ x) • (g x).toBilinForm +
        (κ * (σ x + ρ x)) •
          ((metricDual g ξ x).toLinearMap.smulRight (metricDual g ξ x).toLinearMap) := by
    ext u v
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe] using hpf.ricciTensor_eq_with_scalar x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hB
  rw [← g.scalarCurvature_def cov x, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    LinearMap.BilinForm.metricTrace_smul, hpf.isUnitTimelike.metricTrace_metricDual_sq x,
    TauCeti.finrank_tangentSpace, hpf.finrank_eq_four] at htr
  norm_num at htr
  linarith

/-- Explicit Ricci tensor decomposition `Ric = A g + B (η ⊗ η)` of a four-dimensional perfect
fluid spacetime. -/
theorem IsPerfectFluidSpacetime.ricciTensor_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v =
      fluidA lam κ ρ σ x * g x u v +
        fluidB κ ρ σ x * (metricDual g ξ x u * metricDual g ξ x v) := by
  rw [hpf.ricciTensor_eq_with_scalar x u v, hpf.scalarCurvature_eq x, fluidA_apply, fluidB_apply]
  ring

/-- Explicit Ricci operator decomposition `Q u = A u + B η(u) ξ` of a four-dimensional perfect
fluid spacetime. -/
theorem IsPerfectFluidSpacetime.ricciOp_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (x : M) (u : TangentSpace I x) :
    g.ricciOp cov x u =
      fluidA lam κ ρ σ x • u + (fluidB κ ρ σ x * metricDual g ξ x u) • ξ x := by
  have heq :
      fluidA lam κ ρ σ x • (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x) +
          (fluidB κ ρ σ x • (metricDual g ξ x).toLinearMap).smulRight (ξ x) =
        g.ricciOp cov x := by
    rw [g.ricciOp_def, LinearMap.BilinForm.eq_metricOp_iff (g.nondegenerate x)]
    intro a v
    change g x (fluidA lam κ ρ σ x • a + (fluidB κ ρ σ x * metricDual g ξ x a) • ξ x) v =
      cov.ricciTensor x a v
    rw [hpf.ricciTensor_eq x a v, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← metricDual_eq_apply_left g ξ x v]
    ring
  exact (LinearMap.congr_fun heq u).symm

/-- For a radiation fluid (`σ = 3 ρ`), the scalar curvature of a four-dimensional perfect fluid
spacetime is constant and equals `4 lam`. -/
theorem IsPerfectFluidSpacetime.scalarCurvature_radiation
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (hrad : IsRadiationFluid ρ σ) (x : M) :
    g.scalarCurvature cov x = 4 * lam := by
  rw [isRadiationFluid_iff] at hrad
  rw [hpf.scalarCurvature_eq x, hrad x]
  ring

end FieldEqs

section SpecialFluidsAndSpectrum

omit [FiniteDimensional ℝ E] in
/-- For a radiation fluid (`σ = 3 ρ`), the energy–momentum tensor simplifies to
`T(u, v) = ρ (g(u, v) + 4 η(u) η(v))`. -/
theorem perfectFluidStressEnergy_radiation
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) {ρ σ : M → ℝ}
    (hrad : IsRadiationFluid ρ σ) (x : M) (u v : TangentSpace I x) :
    perfectFluidStressEnergy g ξ ρ σ x u v =
      ρ x * (g x u v + 4 * (metricDual g ξ x u * metricDual g ξ x v)) := by
  rw [isRadiationFluid_iff] at hrad
  rw [perfectFluidStressEnergy_apply, hrad x]
  ring

omit [FiniteDimensional ℝ E] in
/-- For a dust fluid (`ρ = 0`), the energy–momentum tensor reduces to
`T(u, v) = σ η(u) η(v)`. -/
theorem perfectFluidStressEnergy_dust
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) {ρ σ : M → ℝ}
    (hdust : IsDustFluid ρ) (x : M) (u v : TangentSpace I x) :
    perfectFluidStressEnergy g ξ ρ σ x u v =
      σ x * (metricDual g ξ x u * metricDual g ξ x v) := by
  rw [isDustFluid_iff] at hdust
  rw [perfectFluidStressEnergy_apply, hdust x]
  ring

/-- The **raised stress-energy operator** `T♯_x : T_x M →ₗ[ℝ] T_x M` characterized by
`g_x(T♯_x u, v) = T_x(u, v)`. -/
def stressEnergyOp
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (g x).toBilinForm.metricOp (g.nondegenerate x)
    (perfectFluidStressEnergy g ξ ρ σ x).toBilinForm

theorem stressEnergyOp_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) (x : M) :
    stressEnergyOp g ξ ρ σ x =
      (g x).toBilinForm.metricOp (g.nondegenerate x)
        (perfectFluidStressEnergy g ξ ρ σ x).toBilinForm := by
  rfl

/-- Explicit action of the raised stress-energy operator:
`T♯ u = ρ u + (σ + ρ) η(u) ξ`. -/
@[simp, grind =]
theorem stressEnergyOp_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    stressEnergyOp g ξ ρ σ x u =
      ρ x • u + ((σ x + ρ x) * metricDual g ξ x u) • ξ x := by
  have heq :
      ρ x • (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x) +
          ((σ x + ρ x) • (metricDual g ξ x).toLinearMap).smulRight (ξ x) =
        stressEnergyOp g ξ ρ σ x := by
    rw [stressEnergyOp_def, LinearMap.BilinForm.eq_metricOp_iff (g.nondegenerate x)]
    intro a v
    change g x (ρ x • a + ((σ x + ρ x) * metricDual g ξ x a) • ξ x) v =
      perfectFluidStressEnergy g ξ ρ σ x a v
    rw [perfectFluidStressEnergy_apply, map_add, map_smul, map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, ← metricDual_eq_apply_left g ξ x v]
    ring
  exact (LinearMap.congr_fun heq u).symm

/-- The unit timelike velocity field `ξ` is an eigenvector of `T♯` with eigenvalue `-σ`. -/
theorem stressEnergyOp_self
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) {x : M}
    (hξ : g x (ξ x) (ξ x) = -1) :
    stressEnergyOp g ξ ρ σ x (ξ x) = -(σ x) • ξ x := by
  rw [stressEnergyOp_apply, metricDual_apply, hξ]
  module

/-- Every tangent vector `u` orthogonal to `ξ` is an eigenvector of `T♯` with eigenvalue `ρ`. -/
theorem stressEnergyOp_of_ortho
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) {x : M}
    {u : TangentSpace I x} (hu : metricDual g ξ x u = 0) :
    stressEnergyOp g ξ ρ σ x u = ρ x • u := by
  rw [stressEnergyOp_apply, hu, mul_zero, zero_smul, add_zero]

private theorem scaleRoots_X_sub_C_mul_X_pow (c : ℝ) (a : ℝ) (k : ℕ) :
    (Polynomial.X ^ k * (Polynomial.X - Polynomial.C a)).scaleRoots c =
      Polynomial.X ^ k * (Polynomial.X - Polynomial.C (c * a)) := by
  ext m
  have hdeg : (Polynomial.X ^ k * (Polynomial.X - Polynomial.C a) : Polynomial ℝ).natDegree =
      k + 1 := by
    rw [Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero)
      (Polynomial.X_sub_C_ne_zero a), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_X_sub_C]
  rw [Polynomial.coeff_scaleRoots, hdeg]
  have h1 : (Polynomial.X ^ k * (Polynomial.X - Polynomial.C a) : Polynomial ℝ) =
      Polynomial.X ^ (k + 1) - Polynomial.C a * Polynomial.X ^ k := by
    ring
  have h2 : (Polynomial.X ^ k * (Polynomial.X - Polynomial.C (c * a)) : Polynomial ℝ) =
      Polynomial.X ^ (k + 1) - Polynomial.C (c * a) * Polynomial.X ^ k := by
    ring
  rw [h1, h2]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
  by_cases hm1 : m = k + 1
  · subst hm1
    simp
  · by_cases hm2 : m = k
    · subst hm2
      simp only [hm1, ↓reduceIte]
      rw [show m + 1 - m = 1 by omega, pow_one]
      ring
    · simp [hm1, hm2]

/-- In four dimensions with `g_x(ξ_x, ξ_x) = -1`, the characteristic polynomial of the raised
stress-energy operator `T♯_x` is `(X + C (σ x)) * (X - C (ρ x)) ^ 3`. -/
theorem charpoly_stressEnergyOp
    (hdim : Module.finrank ℝ E = 4)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) (ρ σ : M → ℝ) {x : M}
    (hξ : g x (ξ x) (ξ x) = -1) :
    (stressEnergyOp g ξ ρ σ x).charpoly =
      (Polynomial.X + Polynomial.C (σ x)) * (Polynomial.X - Polynomial.C (ρ x)) ^ 3 := by
  have hT_eq : stressEnergyOp g ξ ρ σ x =
      (-(σ x + ρ x) •
          ((-(metricDual g ξ x).toLinearMap).smulRight (ξ x))) +
        ρ x • (1 : Module.End ℝ (TangentSpace I x)) := by
    ext u
    simp only [stressEnergyOp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      Module.End.one_eq_id, LinearMap.id_apply]
    module
  have hrk : Module.finrank ℝ (TangentSpace I x) = 4 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hd : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by omega
  let R : Module.End ℝ (TangentSpace I x) :=
    (-(metricDual g ξ x).toLinearMap).smulRight (ξ x)
  have hR_char : R.charpoly =
      Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    have h := LinearMap.charpoly_smulRight hd (-(metricDual g ξ x).toLinearMap) (ξ x)
    have hval : (-(metricDual g ξ x).toLinearMap) (ξ x) = 1 := by
      simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, metricDual_apply, hξ, neg_neg]
    rw [hrk, hval] at h
    exact h
  have hscale : (-(σ x + ρ x) • R).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X + Polynomial.C (σ x + ρ x)) := by
    rw [LinearMap.charpoly_smul, hR_char, scaleRoots_X_sub_C_mul_X_pow]
    simp only [mul_one, map_neg, sub_neg_eq_add]
  rw [hT_eq, LinearMap.charpoly_add_smul, hscale, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    show Polynomial.X - Polynomial.C (ρ x) + Polynomial.C (σ x + ρ x) =
      Polynomial.X + Polynomial.C (σ x) by
      simp only [Polynomial.C_add]
      ring]
  ring

/-- Counterexample refuting the paper's sign claim `(τ - 8πσ)(τ - 8πρ)^3` for the characteristic
polynomial of `8π T♯` on a four-dimensional spacetime with `g(ξ, ξ) = -1` (Section 2): for
`κ = 8π`, `σ = 1`, `ρ = 0`, the true eigenvalue on `ξ` is `-8π` rather than `+8π`. -/
theorem charpoly_einsteinTensor_ne_paper_claim
    (hdim : Module.finrank ℝ E = 4)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ξ : Π x : M, TangentSpace I x) {x : M} (hξ : g x (ξ x) (ξ x) = -1) :
    ((8 * Real.pi) • stressEnergyOp g ξ (fun _ ↦ 0) (fun _ ↦ 1) x).charpoly ≠
      (Polynomial.X - Polynomial.C (8 * Real.pi * 1)) *
        (Polynomial.X - Polynomial.C (8 * Real.pi * 0)) ^ 3 := by
  intro heq
  have htrue : ((8 * Real.pi) • stressEnergyOp g ξ (fun _ ↦ 0) (fun _ ↦ 1) x).charpoly =
      (Polynomial.X + Polynomial.C (8 * Real.pi)) * Polynomial.X ^ 3 := by
    rw [LinearMap.charpoly_smul, charpoly_stressEnergyOp hdim g ξ _ _ hξ]
    have hmul : (Polynomial.X + Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 3 =
        Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
      simp only [map_zero, sub_zero, map_neg, map_one, sub_neg_eq_add]
      ring
    rw [hmul, scaleRoots_X_sub_C_mul_X_pow]
    simp only [mul_neg, mul_one, map_neg, sub_neg_eq_add]
    ring
  rw [htrue] at heq
  have heval := congrArg (Polynomial.eval (8 * Real.pi)) heq
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_one, mul_zero, sub_self, zero_mul] at heval
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < (8 * Real.pi + 8 * Real.pi) * (8 * Real.pi) ^ 3 := by positivity
  linarith

end SpecialFluidsAndSpectrum

end PerfectFluidContractions

/-! ### 2. Torse-Forming Unit Timelike Vector Fields -/

section TorseForming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {ξ : Π x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- A torse-forming unit timelike vector field is geodesic: `∇_ξ ξ = 0`. -/
theorem IsTorseFormingUnitTimelike.cov_self_eq_zero
    (htf : IsTorseFormingUnitTimelike g cov ξ) (x : M) :
    cov ξ x (ξ x) = 0 := by
  rw [htf.cov_eq x (ξ x), htf.toIsUnitTimelikeField.metricDual_self x]
  module

/-- Covariant derivative of the dual 1-form `η` of a torse-forming unit timelike field:
`(∇_u η)(Y_x) = g(u, Y_x) + η(u) η(Y_x)`. -/
theorem IsTorseFormingUnitTimelike.cov_metricDual_eq
    (hcov : g.IsLeviCivitaConnection cov) (htf : IsTorseFormingUnitTimelike g cov ξ)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ metricDual g ξ y (Y y)) x u - metricDual g ξ x (cov Y x u) =
      g x u (Y x) + metricDual g ξ x u * metricDual g ξ x (Y x) := by
  have hfun : (fun y ↦ metricDual g ξ y (Y y)) = fun y ↦ g y (ξ y) (Y y) :=
    funext fun y ↦ metricDual_eq_apply_left g ξ y (Y y)
  have hm := hcov.isMetricCompatible.mvfderiv_eq
    (htf.contMDiff.mdifferentiableAt (by simp)) hY u
  rw [hfun, hm, htf.cov_eq x u, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    ← metricDual_eq_apply_left g ξ x (cov Y x u),
    ← metricDual_eq_apply_left g ξ x (Y x)]
  ring

/-- Curvature action on a torse-forming unit timelike vector field:
`R(u, v) ξ = η(v) u - η(u) v`. -/
theorem IsTorseFormingUnitTimelike.curvatureTensor_apply_self
    [ContMDiffCovariantDerivative cov ∞] [T2Space M]
    (hcov : g.IsLeviCivitaConnection cov) (htf : IsTorseFormingUnitTimelike g cov ξ)
    (x : M) (u v : TangentSpace I x) :
    cov.curvatureTensor x u v (ξ x) =
      metricDual g ξ x v • u - metricDual g ξ x u • v := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hXd := hX.mdifferentiableAt (by simp) (x := x)
  have hYd := hY.mdifferentiableAt (by simp) (x := x)
  have htor := (torsion_eq_zero_iff cov).1 hcov.torsion hXd hYd
  let fY : M → ℝ := fun y ↦ metricDual g ξ y (Y y)
  let fX : M → ℝ := fun y ↦ metricDual g ξ y (X y)
  have hcovY : (fun y ↦ cov ξ y (Y y)) = Y + fY • ξ := funext fun y ↦ htf.cov_eq y (Y y)
  have hcovX : (fun y ↦ cov ξ y (X y)) = X + fX • ξ := funext fun y ↦ htf.cov_eq y (X y)
  have hηY : MDiffAt fY x := by
    have hfun : fY = fun y ↦ g y (ξ y) (Y y) := funext fun y ↦ metricDual_eq_apply_left g ξ y (Y y)
    rw [hfun]
    exact g.mdifferentiableAt_apply (htf.contMDiff.mdifferentiableAt (by simp)) hYd
  have hηX : MDiffAt fX x := by
    have hfun : fX = fun y ↦ g y (ξ y) (X y) := funext fun y ↦ metricDual_eq_apply_left g ξ y (X y)
    rw [hfun]
    exact g.mdifferentiableAt_apply (htf.contMDiff.mdifferentiableAt (by simp)) hXd
  have hξd := htf.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hXη : MDiffAt (T% (fX • ξ)) x := hηX.smul_section hξd
  have hYη : MDiffAt (T% (fY • ξ)) x := hηY.smul_section hξd
  have h1 : cov (fun y ↦ cov ξ y (Y y)) x (X x) =
      cov Y x (X x) + (mvfderiv I fY x (X x) • ξ x + fY x • cov ξ x (X x)) := by
    rw [hcovY, cov.isCovariantDerivativeOnUniv.add hYd hYη, add_apply,
      cov.isCovariantDerivativeOnUniv.leibniz hξd hηY, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    module
  have h2 : cov (fun y ↦ cov ξ y (X y)) x (Y x) =
      cov X x (Y x) + (mvfderiv I fX x (Y x) • ξ x + fX x • cov ξ x (Y x)) := by
    rw [hcovX, cov.isCovariantDerivativeOnUniv.add hXd hXη, add_apply,
      cov.isCovariantDerivativeOnUniv.leibniz hξd hηX, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    module
  have hdY := htf.cov_metricDual_eq hcov hYd (X x)
  have hdX := htf.cov_metricDual_eq hcov hXd (Y x)
  have hmY : mvfderiv I fY x (X x) =
      metricDual g ξ x (cov Y x (X x)) + g x (X x) (Y x) + fX x * fY x := by
    change mvfderiv I (fun y ↦ metricDual g ξ y (Y y)) x (X x) = _
    linarith
  have hmX : mvfderiv I fX x (Y x) =
      metricDual g ξ x (cov X x (Y x)) + g x (Y x) (X x) + fY x * fX x := by
    change mvfderiv I (fun y ↦ metricDual g ξ y (X y)) x (Y x) = _
    linarith
  rw [cov.curvatureTensor_apply x hX hY htf.contMDiff, curvatureOperator_apply, h1, h2, hmY, hmX,
    htf.cov_eq x (X x), htf.cov_eq x (Y x), htf.cov_eq x (mlieBracket I X Y x), ← htor,
    map_sub, g.apply_comm x (Y x) (X x)]
  change _ = fY x • X x - fX x • Y x
  module

/-- Dual curvature identity for a torse-forming unit timelike field:
`η(R(u, v) z) = η(u) g(v, z) - η(v) g(u, z)`. -/
theorem IsTorseFormingUnitTimelike.metricDual_curvatureTensor
    [ContMDiffCovariantDerivative cov ∞] [T2Space M]
    (hcov : g.IsLeviCivitaConnection cov) (htf : IsTorseFormingUnitTimelike g cov ξ)
    (x : M) (u v z : TangentSpace I x) :
    metricDual g ξ x (cov.curvatureTensor x u v z) =
      metricDual g ξ x u * g x v z - metricDual g ξ x v * g x u z := by
  rw [metricDual_apply, hcov.apply_curvatureTensor_eq_neg x u v z (ξ x),
    htf.curvatureTensor_apply_self hcov x u v, g.apply_comm x z, map_sub, map_smul, map_smul,
    sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- Lie derivative of the metric along a torse-forming unit timelike field:
`𝓛_ξ g = 2 (g + η ⊗ η)`. -/
theorem IsTorseFormingUnitTimelike.lieDerivMetric_eq
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric cov ξ x u v =
      2 * (g x u v + metricDual g ξ x u * metricDual g ξ x v) := by
  rw [g.lieDerivMetric_apply, htf.cov_eq x u, htf.cov_eq x v, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, g.apply_comm x u, map_add, map_smul, smul_eq_mul,
    g.apply_comm x (ξ x) v, ← metricDual_apply g ξ x u, ← metricDual_apply g ξ x v,
    g.apply_comm x u v]
  ring

/-- Ricci contraction with a torse-forming unit timelike field:
`Ric(u, ξ) = (n - 1) η(u)`. -/
theorem IsTorseFormingUnitTimelike.ricciTensor_apply_self
    [ContMDiffCovariantDerivative cov ∞] [T2Space M]
    (hcov : g.IsLeviCivitaConnection cov) (htf : IsTorseFormingUnitTimelike g cov ξ)
    (x : M) (u : TangentSpace I x) :
    cov.ricciTensor x u (ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * metricDual g ξ x u := by
  have hcurv : (((cov.curvatureTensor x).flip u).flip (ξ x)) =
      (metricDual g ξ x u) • LinearMap.id -
        (metricDual g ξ x).toLinearMap.smulRight u := by
    ext w
    simp only [LinearMap.flip_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe]
    rw [htf.curvatureTensor_apply_self hcov x w u]
  rw [cov.ricciTensor_apply, hcurv, map_sub, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight, TauCeti.finrank_tangentSpace, ContinuousLinearMap.coe_coe,
    smul_eq_mul]
  ring

/-- Self-evaluation of the Ricci tensor along a torse-forming unit timelike field:
`Ric(ξ, ξ) = -(n - 1)`. -/
theorem IsTorseFormingUnitTimelike.ricciTensor_self_self
    [ContMDiffCovariantDerivative cov ∞] [T2Space M]
    (hcov : g.IsLeviCivitaConnection cov) (htf : IsTorseFormingUnitTimelike g cov ξ)
    (x : M) :
    cov.ricciTensor x (ξ x) (ξ x) = -((Module.finrank ℝ E : ℝ) - 1) := by
  rw [htf.ricciTensor_apply_self hcov x (ξ x), htf.toIsUnitTimelikeField.metricDual_self x]
  ring

/-- Divergence of a torse-forming unit timelike vector field: `div ξ = n - 1`. -/
theorem IsTorseFormingUnitTimelike.divVec_eq
    (htf : IsTorseFormingUnitTimelike g cov ξ) (x : M) :
    TauCeti.Manifold.divVec cov ξ x = (Module.finrank ℝ E : ℝ) - 1 := by
  have hlin : (cov ξ x).toLinearMap =
      LinearMap.id + (metricDual g ξ x).toLinearMap.smulRight (ξ x) := by
    ext u
    simp only [ContinuousLinearMap.coe_coe, htf.cov_eq x u, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply]
  rw [TauCeti.Manifold.divVec_def, hlin, map_add, LinearMap.trace_id,
    LinearMap.trace_smulRight, TauCeti.finrank_tangentSpace,
    ContinuousLinearMap.coe_coe, htf.toIsUnitTimelikeField.metricDual_self x]
  ring

/-- Closedness of the dual 1-form `η` of a torse-forming unit timelike field expressed via Lie
brackets: `V(η(X)) - η([V, X]) = X(η(V))`. -/
theorem IsTorseFormingUnitTimelike.lieDerivMetricDual_eq
    (hcov : g.IsLeviCivitaConnection cov) (htf : IsTorseFormingUnitTimelike g cov ξ)
    {V X : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) (hX : MDiffAt (T% X) x) :
    mvfderiv I (fun y ↦ metricDual g ξ y (X y)) x (V x) -
        metricDual g ξ x (VectorField.mlieBracket I V X x) =
      mvfderiv I (fun y ↦ metricDual g ξ y (V y)) x (X x) := by
  have h1 := htf.cov_metricDual_eq hcov hX (V x)
  have h2 := htf.cov_metricDual_eq hcov hV (X x)
  have htor := congrArg (metricDual g ξ x) ((torsion_eq_zero_iff cov).1 hcov.torsion hV hX)
  rw [map_sub] at htor
  rw [g.apply_comm x (V x) (X x)] at h1
  linarith

end TorseForming

/-! ### 3. Four-Dimensional Torse-Forming Perfect Fluid Conservation Laws -/

section TorseFormingPerfectFluid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞] [T2Space M]
  {ξ : Π x : M, TangentSpace I x} {lam κ : ℝ} {ρ σ : M → ℝ}

/-- In a four-dimensional perfect fluid spacetime with torse-forming unit timelike velocity field
`ξ`, the Ricci decomposition coefficients satisfy `A - B = 3`. -/
theorem IsPerfectFluidSpacetime.fluidA_sub_fluidB_eq_three
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ) (x : M) :
    fluidA lam κ ρ σ x - fluidB κ ρ σ x = 3 := by
  have h1 := hpf.ricciTensor_eq x (ξ x) (ξ x)
  have h2 := htf.ricciTensor_self_self hpf.isLeviCivita x
  rw [hpf.finrank_eq_four] at h2
  rw [htf.toIsUnitTimelikeField.metricDual_self x, htf.toIsUnitTimelikeField.norm_sq_eq x] at h1
  rw [h1] at h2
  change fluidA lam κ ρ σ x * -1 + fluidB κ ρ σ x * (-1 * -1) = -((4 : ℝ) - 1) at h2
  linarith

/-- Scalar curvature of a four-dimensional torse-forming perfect fluid spacetime in terms of `B`:
`r = 12 + 3 B`. -/
theorem IsPerfectFluidSpacetime.scalarCurvature_eq_twelve_add_three_mul_fluidB
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ) (x : M) :
    g.scalarCurvature cov x = 12 + 3 * fluidB κ ρ σ x := by
  have h1 := hpf.scalarCurvature_eq x
  have h2 := hpf.fluidA_sub_fluidB_eq_three htf x
  rw [fluidA_apply, fluidB_apply] at h2
  rw [fluidB_apply]
  linarith

/-- The velocity-tensor coefficient `B` expressed in terms of scalar curvature:
`B = (r - 12) / 3`. -/
theorem IsPerfectFluidSpacetime.fluidB_eq_scalarCurvature_sub_twelve_div_three
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ) (x : M) :
    fluidB κ ρ σ x = (g.scalarCurvature cov x - 12) / 3 := by
  have hr := hpf.scalarCurvature_eq_twelve_add_three_mul_fluidB htf x
  linarith

/-- In a four-dimensional torse-forming perfect fluid spacetime, the scalar coefficient `B` is
smooth on `M`. -/
theorem IsPerfectFluidSpacetime.contMDiff_fluidB
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ) :
    ContMDiff I 𝓘(ℝ) ∞ (fluidB κ ρ σ) := by
  have hfun : fluidB κ ρ σ = fun x ↦ (g.scalarCurvature cov x - 12) / 3 :=
    funext (hpf.fluidB_eq_scalarCurvature_sub_twelve_div_three htf)
  rw [hfun]
  exact ((PseudoRiemannian.contMDiff_scalarCurvature g cov).sub contMDiff_const).div_const 3

/-- In a four-dimensional torse-forming perfect fluid spacetime, the scalar coefficient `A` is
smooth on `M`. -/
theorem IsPerfectFluidSpacetime.contMDiff_fluidA
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ) :
    ContMDiff I 𝓘(ℝ) ∞ (fluidA lam κ ρ σ) := by
  have hfun : fluidA lam κ ρ σ = fun x ↦ fluidB κ ρ σ x + 3 := by
    funext x
    have hsub := hpf.fluidA_sub_fluidB_eq_three htf x
    linarith
  rw [hfun]
  exact (hpf.contMDiff_fluidB htf).add contMDiff_const

private theorem mvfderiv_fluidB_bianchi_aux
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (x : M) (z : TangentSpace I x) :
    mvfderiv I (fluidB κ ρ σ) x z =
      2 * mvfderiv I (fluidB κ ρ σ) x (ξ x) * metricDual g ξ x z +
        6 * fluidB κ ρ σ x * metricDual g ξ x z := by
  have hRfun : (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) =
      fun y ↦ (fluidA lam κ ρ σ y • g y) +
        (fluidB κ ρ σ y • ((g y (ξ y)).smulRight (g y (ξ y)))) := by
    funext y
    ext u v
    simpa only [LinearMap.toContinuousBilinearMap_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, metricDual_apply,
      g.apply_comm y (ξ y)] using hpf.ricciTensor_eq y u v
  have hA_diff : MDiffAt (fluidA lam κ ρ σ) x :=
    (hpf.contMDiff_fluidA htf).mdifferentiableAt (by simp)
  have hB_diff : MDiffAt (fluidB κ ρ σ) x :=
    (hpf.contMDiff_fluidB htf).mdifferentiableAt (by simp)
  have hξ_diff : MDiffAt (T% ξ) x := htf.contMDiff.mdifferentiableAt (by simp)
  have hBg_diff : ∀ ⦃σ₁ σ₂ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ₁) x → MDiffAt (T% σ₂) x →
      MDiffAt (fun y ↦ (fluidA lam κ ρ σ y • g y) (σ₁ y) (σ₂ y)) x := fun σ₁ σ₂ h1 h2 ↦ by
    have hfn : (fun y ↦ (fluidA lam κ ρ σ y • g y) (σ₁ y) (σ₂ y)) =
        fun y ↦ fluidA lam κ ρ σ y * g y (σ₁ y) (σ₂ y) := funext fun y ↦ rfl
    rw [hfn]
    exact hA_diff.mul (g.mdifferentiableAt_apply h1 h2)
  have hBrk_diff : ∀ ⦃σ₁ σ₂ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ₁) x → MDiffAt (T% σ₂) x →
      MDiffAt (fun y ↦
        (fluidB κ ρ σ y • (g y (ξ y)).smulRight (g y (ξ y))) (σ₁ y) (σ₂ y)) x :=
    fun σ₁ σ₂ h1 h2 ↦ by
    have hfn : (fun y ↦
        (fluidB κ ρ σ y • (g y (ξ y)).smulRight (g y (ξ y))) (σ₁ y) (σ₂ y)) =
        fun y ↦ fluidB κ ρ σ y * (g y (ξ y) (σ₁ y) * g y (ξ y) (σ₂ y)) := funext fun y ↦ by
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [hfn]
    exact hB_diff.mul ((g.mdifferentiableAt_apply hξ_diff h1).mul
      (g.mdifferentiableAt_apply hξ_diff h2))
  have hdiv : g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x z =
      mvfderiv I (fluidA lam κ ρ σ) x z +
        (mvfderiv I (fluidB κ ρ σ) x (ξ x) * g x (ξ x) z +
          fluidB κ ρ σ x *
            (TauCeti.Manifold.divVec cov ξ x * g x (ξ x) z + g x (cov ξ x (ξ x)) z)) := by
    rw [hRfun, PseudoRiemannian.divBilin_add g cov hBg_diff hBrk_diff z,
      PseudoRiemannian.divBilin_smul_metric hpf.isLeviCivita.isMetricCompatible hA_diff z,
      PseudoRiemannian.divBilin_rankOne hpf.isLeviCivita.isMetricCompatible hξ_diff hB_diff z]
  have hbianchi :=
    hpf.isLeviCivita.isMetricCompatible.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
      hpf.isLeviCivita.torsion x z
  have hScal_eq : g.scalarCurvature cov = fun y ↦ 12 + 3 * fluidB κ ρ σ y :=
    funext (hpf.scalarCurvature_eq_twelve_add_three_mul_fluidB htf)
  have hA_eq : fluidA lam κ ρ σ = fun y ↦ fluidB κ ρ σ y + 3 := by
    funext y
    have hsub := hpf.fluidA_sub_fluidB_eq_three htf y
    linarith
  have hdScal : mvfderiv I (g.scalarCurvature cov) x z =
      3 * mvfderiv I (fluidB κ ρ σ) x z := by
    rw [hScal_eq,
      show (fun y ↦ (12 : ℝ) + 3 * fluidB κ ρ σ y) = (fun _ : M ↦ (12 : ℝ)) +
        (3 : ℝ) • fluidB κ ρ σ from funext fun y ↦ rfl,
      mvfderiv_add mdifferentiableAt_const (hB_diff.const_smul 3), mvfderiv_const,
      TauCeti.mvfderiv_const_smul_field]
    simp only [smul_apply, smul_eq_mul, zero_add]
  have hdA : mvfderiv I (fluidA lam κ ρ σ) x z = mvfderiv I (fluidB κ ρ σ) x z := by
    rw [hA_eq, show (fun y ↦ fluidB κ ρ σ y + (3 : ℝ)) = fluidB κ ρ σ + fun _ : M ↦ (3 : ℝ) from
      funext fun y ↦ rfl, mvfderiv_add hB_diff mdifferentiableAt_const, mvfderiv_const]
    simp only [add_zero]
  rw [hdScal, hdiv, hdA, htf.divVec_eq x, hpf.finrank_eq_four, htf.cov_self_eq_zero x,
    map_zero, zero_apply, add_zero, g.apply_comm x (ξ x) z, ← metricDual_apply g ξ x z]
    at hbianchi
  change 2 * (mvfderiv I (fluidB κ ρ σ) x z +
      (mvfderiv I (fluidB κ ρ σ) x (ξ x) * metricDual g ξ x z +
        fluidB κ ρ σ x * (((4 : ℝ) - 1) * metricDual g ξ x z))) =
    3 * mvfderiv I (fluidB κ ρ σ) x z at hbianchi
  linarith

/-- Directional derivative of `B` along the unit timelike velocity field: `dB(ξ) = -2 B`. -/
theorem IsPerfectFluidSpacetime.mvfderiv_fluidB_self
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ) (x : M) :
    mvfderiv I (fluidB κ ρ σ) x (ξ x) = -2 * fluidB κ ρ σ x := by
  have h := mvfderiv_fluidB_bianchi_aux hpf htf x (ξ x)
  rw [htf.toIsUnitTimelikeField.metricDual_self x] at h
  linarith

/-- Twice-contracted Bianchi conservation law for `B`: `dB = 2 B η`. -/
theorem IsPerfectFluidSpacetime.mvfderiv_fluidB_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (x : M) (z : TangentSpace I x) :
    mvfderiv I (fluidB κ ρ σ) x z = 2 * fluidB κ ρ σ x * metricDual g ξ x z := by
  have h := mvfderiv_fluidB_bianchi_aux hpf htf x z
  rw [hpf.mvfderiv_fluidB_self htf x] at h
  linarith

/-- Gradient of `B` in a four-dimensional torse-forming perfect fluid spacetime:
`grad B = (2 B) • ξ`. -/
theorem IsPerfectFluidSpacetime.grad_fluidB_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ) (x : M) :
    PseudoRiemannian.grad g (fluidB κ ρ σ) x = (2 * fluidB κ ρ σ x) • ξ x := by
  symm
  rw [PseudoRiemannian.eq_grad_iff]
  intro v
  rw [map_smul, smul_apply, smul_eq_mul, hpf.mvfderiv_fluidB_eq htf x v, metricDual_apply,
    g.apply_comm x (ξ x) v]

/-- Hessian of `B` in a four-dimensional torse-forming perfect fluid spacetime:
`Hess_g B(u, v) = 2 B g(u, v) + 6 B η(u) η(v)`. -/
theorem IsPerfectFluidSpacetime.hessian_fluidB_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ)
    (x : M) (u v : TangentSpace I x) :
    PseudoRiemannian.hessian g cov (fluidB κ ρ σ) x u v =
      2 * fluidB κ ρ σ x * g x u v +
        6 * fluidB κ ρ σ x * (metricDual g ξ x u * metricDual g ξ x v) := by
  have hgrad : PseudoRiemannian.grad g (fluidB κ ρ σ) =
      (fun y ↦ 2 * fluidB κ ρ σ y) • ξ :=
    funext (hpf.grad_fluidB_eq htf)
  have hB_diff : MDiffAt (fun y ↦ 2 * fluidB κ ρ σ y) x :=
    mdifferentiableAt_const.mul ((hpf.contMDiff_fluidB htf).mdifferentiableAt (by simp))
  have hξ_diff : MDiffAt (T% ξ) x := htf.contMDiff.mdifferentiableAt (by simp)
  have h2B : mvfderiv I (fun y ↦ 2 * fluidB κ ρ σ y) x u =
      2 * mvfderiv I (fluidB κ ρ σ) x u := by
    rw [show (fun y ↦ 2 * fluidB κ ρ σ y) = (2 : ℝ) • fluidB κ ρ σ from funext fun y ↦ rfl,
      TauCeti.mvfderiv_const_smul_field]
    rfl
  rw [PseudoRiemannian.hessian_apply, hgrad,
    cov.isCovariantDerivativeOnUniv.leibniz hξ_diff hB_diff,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_smul,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h2B,
    hpf.mvfderiv_fluidB_eq htf x u, htf.cov_eq x u, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, g.apply_comm x (ξ x) v, ← metricDual_apply g ξ x v]
  ring

/-- Laplace–Beltrami operator of `B` in a four-dimensional torse-forming perfect fluid spacetime:
`Δ_g B = 2 B`. -/
theorem IsPerfectFluidSpacetime.laplaceBeltrami_fluidB_eq
    (hpf : IsPerfectFluidSpacetime g cov ξ lam κ ρ σ)
    (htf : IsTorseFormingUnitTimelike g cov ξ) (x : M) :
    PseudoRiemannian.laplaceBeltrami g cov (fluidB κ ρ σ) x = 2 * fluidB κ ρ σ x := by
  have hH : PseudoRiemannian.hessian g cov (fluidB κ ρ σ) x =
      (2 * fluidB κ ρ σ x) • (g x).toBilinForm +
        (6 * fluidB κ ρ σ x) •
          ((metricDual g ξ x).toLinearMap.smulRight (metricDual g ξ x).toLinearMap) := by
    ext u v
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe] using hpf.hessian_fluidB_eq htf x u v
  rw [PseudoRiemannian.laplaceBeltrami_eq_metricTrace_hessian, hH,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, LinearMap.BilinForm.metricTrace_smul,
    hpf.isUnitTimelike.metricTrace_metricDual_sq x, TauCeti.finrank_tangentSpace,
    hpf.finrank_eq_four]
  rw [fluidB_apply]
  norm_num
  ring

end TorseFormingPerfectFluid

end

end Papers.arxiv_2105_11142
