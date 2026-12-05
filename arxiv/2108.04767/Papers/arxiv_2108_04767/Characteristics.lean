module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Michel Grundland, "Symmetries and
   Riemann Invariants", arXiv:2108.04767 (v1), https://arxiv.org/abs/2108.04767. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2108_04767.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Analysis.ODE.Frobenius

/-!
# Generalized Method of Characteristics for Multiple Riemann Waves

This module formalizes the generalized method of characteristics for simple and multiple Riemann
`k`-wave solutions of homogeneous first-order hydrodynamic-type PDE systems from Section 1 of
A. Michel Grundland, *Symmetries and Riemann Invariants* (`arXiv:2108.04767v1`).

All definitions and proofs in this module rely solely on standard Lean axioms.

## Source correspondence

- `differentiableAt_riemannInvariant_comp`, `coordDeriv_riemannInvariant_comp`,
  `coordDeriv_of_eventuallyEq_simpleWave`, `coordDeriv_of_simpleWaveEq`,
  `finrank_range_fderiv_comp_scalar_le_one`, `finrank_range_fderiv_le_one_of_simpleWaveEq`,
  `wavePencil_mulVec_deriv_eq_zero_of_simpleWave`, `hasNontrivialWaveKernel_of_simpleWaveSolution`,
  `satisfiesHydrodynamicSystem_simpleWave_iff`: simple Riemann wave differentiation, rank-at-most-1
  property, characteristic kernel condition `ker(λ_i A^i(u)) ≠ 0`, and PDE equivalence
  (`conference_pavel2021.tex`, `eqs. (1.1)–(1.4)`, lines 213–243).
- `HasWaveTangentDecomposition`, `finrank_range_fderiv_le_of_hasWaveTangentDecomposition`,
  `satisfiesHydrodynamicSystem_of_waveTangentDecomposition`: `k`-wave tangent map decomposition,
  rank-at-most-`k` bound, and reduction of the hydrodynamic system via the wave relation
  (`eqs. (1.5)–(1.6)`, steps `1)–2)`, lines 249–266).
- `SatisfiesHodographInvolutivity`, `lieBracket_smul_smul`,
  `satisfiesHodographInvolutivity_smul`, `lieBracket_smul_smul_eq_zero_iff`: hodograph involutivity
  conditions, scaling invariance, and Frobenius commutation equations for holonomic rescaling
  (`eq. (1.7)`, steps `2)–3)`, lines 263–273).
- `SatisfiesHolonomicParametrization`, `exists_holonomicParametrization_of_lieBracket_eq_zero`,
  `lieBracket_eq_zero_of_holonomicParametrization`, `coordDeriv_comp_lam_mem_span`: holonomic
  parametrization `∂f^α/∂r^s = γ^α_s(f(r))`, local Frobenius existence and rank-`k` property for
  pairwise commuting vector fields, vanishing of the Lie brackets `[γ_s, γ_r] = 0` along the
  parametrized manifold, and pullback of covector involutivity (`eqs. (1.8)–(1.9)`, step `3)`,
  lines 271–286).
- `SatisfiesSecondOrderWaveConstraint`, `coordDeriv_coordDeriv_comm`,
  `satisfiesSecondOrderWaveConstraint_iff_comm`, `normalizedInvolutivity_of_linearFunctional`,
  `satisfiesSecondOrderWaveConstraint_of_normalizedInvolutivity`: second-order linear differential
  constraints for wave covectors and their derivation from normalized hodograph involutivity
  (`eq. (1.10)`, step `4)`, lines 288–292).
- `SatisfiesPfaffianWaveSystem`, `SatisfiesImplicitHodographEq`,
  `implicitHodographEq_iff_riemannInvariant_eq`,
  `satisfiesPfaffianWaveSystem_of_implicitHodographEq`,
  `not_satisfiesPfaffianWaveSystem_unconstrained_psi`,
  `hasWaveTangentDecomposition_of_characteristics`,
  `satisfiesHydrodynamicSystem_of_characteristics`,
  `satisfiesHydrodynamicSystem_of_implicitHodographCharacteristics`: Pfaffian wave system,
  implicit hodograph formula, compatibility conditions and unconstrained counterexample, and
  synthesis of Riemann `k`-wave solutions (`eqs. (1.11)–(1.12)`, step `5)`, lines 293–319).

## Formalization Notes

In `conference_pavel2021.tex`, lines 295–311 (`eqs. (1.11)–(1.12)`), the implicit hodograph
functions `ψ^s(r^1, ..., r^k)` are described in slide shorthand as arbitrary functions of
`(r^1, ..., r^k)` solving the uncoupled Pfaffian wave system `dr^s = ξ^s(x) λ^s(r)`. For `k ≥ 2`,
off-diagonal coupling vanishes iff `(ψ^1, ..., ψ^k)` satisfy the same first-order Darboux
compatibility equations as `(λ^1_μ, ..., λ^k_μ)` (proved in
`satisfiesPfaffianWaveSystem_of_implicitHodographEq`, with unconstrained `p = k = 2` counterexample
`not_satisfiesPfaffianWaveSystem_unconstrained_psi`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_04767

open scoped Matrix Topology

/-! ### Simple Riemann waves: chain rule, rank bound, and dispersion criterion -/

private theorem hasFDerivAt_sum_mul_coord {p : ℕ} {a : (Fin p → ℝ) → (Fin p → ℝ)} {x : Fin p → ℝ}
    (ha : ∀ j : Fin p, DifferentiableAt ℝ (fun y ↦ a y j) x) :
    HasFDerivAt (fun y : Fin p → ℝ ↦ ∑ j : Fin p, a y j * y j)
      (∑ j : Fin p,
        (a x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j +
          x j • fderiv ℝ (fun y ↦ a y j) x)) x := by
  simpa [Finset.sum_fn] using HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (ha j).hasFDerivAt.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).hasFDerivAt (x := x))

private theorem coordDeriv_sum_mul_coord {p : ℕ} {a : (Fin p → ℝ) → (Fin p → ℝ)} {x : Fin p → ℝ}
    (ha : ∀ j : Fin p, DifferentiableAt ℝ (fun y ↦ a y j) x) (i : Fin p) :
    coordDeriv (fun y : Fin p → ℝ ↦ ∑ j : Fin p, a y j * y j) x i =
      a x i + ∑ j : Fin p, x j * coordDeriv (fun y ↦ a y j) x i := by
  rw [coordDeriv_of_hasFDerivAt (hasFDerivAt_sum_mul_coord ha) i]
  simp [sum_apply, add_apply, smul_apply, Pi.single_apply, Finset.sum_add_distrib]

/-- Total spatial differentiability of `y ↦ riemannInvariant lam y (u y)` at `x` when `u` is
differentiable at `x` and `lam` is differentiable at `u x`. -/
theorem differentiableAt_riemannInvariant_comp {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu : DifferentiableAt ℝ u x) (hlam : DifferentiableAt ℝ lam (u x)) :
    DifferentiableAt ℝ (fun y ↦ riemannInvariant lam y (u y)) x := by
  have ha : ∀ j : Fin p, DifferentiableAt ℝ (fun y ↦ lam (u y) j) x := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).differentiableAt.comp
      (u x) hlam).comp x hu
  simpa [riemannInvariant_def] using (hasFDerivAt_sum_mul_coord ha).differentiableAt

/-- Total spatial coordinate derivative of `y ↦ riemannInvariant lam y (u y)` at `x`. -/
theorem coordDeriv_riemannInvariant_comp {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu : DifferentiableAt ℝ u x) (hlam : DifferentiableAt ℝ lam (u x)) (i : Fin p) :
    coordDeriv (fun y ↦ riemannInvariant lam y (u y)) x i =
      lam (u x) i +
        ∑ α : Fin q, coordDeriv (riemannInvariant lam x) (u x) α * coordDeriv u x i α := by
  have ha : ∀ j : Fin p, DifferentiableAt ℝ (fun y ↦ lam (u y) j) x := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).differentiableAt.comp
      (u x) hlam).comp x hu
  have hfun : (fun y ↦ riemannInvariant lam y (u y)) = fun y ↦ ∑ j : Fin p, lam (u y) j * y j := by
    ext y; simp
  rw [hfun, coordDeriv_sum_mul_coord ha i]
  congr 1
  have hterm : ∀ j : Fin p, x j * coordDeriv (fun y ↦ lam (u y) j) x i =
      ∑ α : Fin q, (coordDeriv (fun v ↦ lam v j) (u x) α * x j) * coordDeriv u x i α := fun j ↦ by
    have hj : DifferentiableAt ℝ (fun v ↦ lam v j) (u x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).differentiableAt.comp
        (u x) hlam
    have hcomp := coordDeriv_comp hj hu i
    rw [Function.comp_def] at hcomp
    rw [hcomp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by simp only [smul_eq_mul]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← Finset.sum_mul, ← coordDeriv_riemannInvariant_state x hlam α]

private theorem deriv_pi_apply {q : ℕ} {f : ℝ → (Fin q → ℝ)} {r₀ : ℝ}
    (hf : DifferentiableAt ℝ f r₀) (α : Fin q) :
    deriv (fun s ↦ f s α) r₀ = deriv f r₀ α :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).hasFDerivAt).comp_hasDerivAt
    r₀ hf.hasDerivAt).deriv

private theorem fderiv_eq_of_eventuallyEq_comp_scalar {p q : ℕ}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {f : ℝ → (Fin q → ℝ)} {ρ : (Fin p → ℝ) → ℝ}
    {x : Fin p → ℝ} (heq : u =ᶠ[𝓝 x] fun y ↦ f (ρ y))
    (hf : DifferentiableAt ℝ f (ρ x)) (hρ : DifferentiableAt ℝ ρ x) :
    fderiv ℝ u x = (fderiv ℝ ρ x).smulRight (deriv f (ρ x)) := by
  rw [heq.fderiv_eq]
  have hcomp : HasFDerivAt (f ∘ ρ)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (ρ x))).comp (fderiv ℝ ρ x)) x :=
    hf.hasDerivAt.hasFDerivAt.comp x hρ.hasFDerivAt
  change fderiv ℝ (f ∘ ρ) x = _
  rw [hcomp.fderiv]
  ext v α; simp

private theorem simpleWave_denom_mul_coordDeriv {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {f : ℝ → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (heq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariant lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : DifferentiableAt ℝ lam (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariant lam x (u x))) (i : Fin p) :
    (1 - ∑ α : Fin q,
        coordDeriv (riemannInvariant lam x) (u x) α *
          deriv (fun s ↦ f s α) (riemannInvariant lam x (u x))) *
      coordDeriv (fun y ↦ riemannInvariant lam y (u y)) x i = lam (u x) i := by
  set r₀ := riemannInvariant lam x (u x)
  let ρ : (Fin p → ℝ) → ℝ := fun y ↦ riemannInvariant lam y (u y)
  have hfd := fderiv_eq_of_eventuallyEq_comp_scalar heq hf
    (differentiableAt_riemannInvariant_comp hu hlam)
  have hcu : coordDeriv u x i = coordDeriv ρ x i • deriv f r₀ := by
    rw [coordDeriv_apply, hfd, ContinuousLinearMap.smulRight_apply, ← coordDeriv_apply]
  have hρi := coordDeriv_riemannInvariant_comp hu hlam i
  change coordDeriv ρ x i = _ at hρi
  have hsum :
      ∑ α : Fin q, coordDeriv (riemannInvariant lam x) (u x) α * coordDeriv u x i α =
        (∑ α : Fin q,
          coordDeriv (riemannInvariant lam x) (u x) α * deriv (fun s ↦ f s α) r₀) *
          coordDeriv ρ x i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [hcu, Pi.smul_apply, smul_eq_mul, deriv_pi_apply hf α]; ring
  linarith

/-- Explicit chain-rule formula for the spatial partial derivatives of a map locally satisfying the
implicit simple wave equation `u y = f (riemannInvariant lam y (u y))` near `x`. -/
theorem coordDeriv_of_eventuallyEq_simpleWave {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {f : ℝ → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (heq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariant lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : DifferentiableAt ℝ lam (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariant lam x (u x)))
    (hden : 1 - ∑ α : Fin q,
      coordDeriv (riemannInvariant lam x) (u x) α *
        deriv (fun s ↦ f s α) (riemannInvariant lam x (u x)) ≠ 0) (i : Fin p) :
    coordDeriv u x i =
      ((1 - ∑ α : Fin q,
          coordDeriv (riemannInvariant lam x) (u x) α *
            deriv (fun s ↦ f s α) (riemannInvariant lam x (u x)))⁻¹ *
        lam (u x) i) • deriv f (riemannInvariant lam x (u x)) := by
  have hfd := fderiv_eq_of_eventuallyEq_comp_scalar heq hf
    (differentiableAt_riemannInvariant_comp hu hlam)
  have hlin := simpleWave_denom_mul_coordDeriv heq hu hlam hf i
  rw [coordDeriv_apply, hfd, ContinuousLinearMap.smulRight_apply, ← coordDeriv_apply]
  congr 1
  calc
    coordDeriv (fun y ↦ riemannInvariant lam y (u y)) x i
      = (1 - ∑ α : Fin q, coordDeriv (riemannInvariant lam x) (u x) α *
          deriv (fun s ↦ f s α) (riemannInvariant lam x (u x)))⁻¹ *
        ((1 - ∑ α : Fin q, coordDeriv (riemannInvariant lam x) (u x) α *
          deriv (fun s ↦ f s α) (riemannInvariant lam x (u x))) *
          coordDeriv (fun y ↦ riemannInvariant lam y (u y)) x i) := by
        rw [inv_mul_cancel_left₀ hden]
    _ = _ := by rw [hlin]

/-- Explicit spatial partial derivative formula for a solution of `SatisfiesSimpleWaveEq lam f u E`
at an interior point `E ∈ 𝓝 x`. -/
theorem coordDeriv_of_simpleWaveEq {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {f : ℝ → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)} {x : Fin p → ℝ}
    (hsw : SatisfiesSimpleWaveEq lam f u E) (hE : E ∈ 𝓝 x)
    (hu : DifferentiableAt ℝ u x) (hlam : DifferentiableAt ℝ lam (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariant lam x (u x)))
    (hden : 1 - ∑ α : Fin q,
      coordDeriv (riemannInvariant lam x) (u x) α *
        deriv (fun s ↦ f s α) (riemannInvariant lam x (u x)) ≠ 0) (i : Fin p) :
    coordDeriv u x i =
      ((1 - ∑ α : Fin q,
          coordDeriv (riemannInvariant lam x) (u x) α *
            deriv (fun s ↦ f s α) (riemannInvariant lam x (u x)))⁻¹ *
        lam (u x) i) • deriv f (riemannInvariant lam x (u x)) := by
  rw [satisfiesSimpleWaveEq_iff] at hsw
  exact coordDeriv_of_eventuallyEq_simpleWave (Filter.eventually_of_mem hE hsw) hu hlam hf hden i

/-- Any map locally factoring through a differentiable scalar function `ρ` has differential rank at
most `1`. -/
theorem finrank_range_fderiv_comp_scalar_le_one {p q : ℕ}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {f : ℝ → (Fin q → ℝ)} {ρ : (Fin p → ℝ) → ℝ} {x : Fin p → ℝ}
    (heq : u =ᶠ[𝓝 x] fun y ↦ f (ρ y)) (hf : DifferentiableAt ℝ f (ρ x))
    (hρ : DifferentiableAt ℝ ρ x) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ u x).toLinearMap) ≤ 1 := by
  have hfd := fderiv_eq_of_eventuallyEq_comp_scalar heq hf hρ
  have hsub : LinearMap.range (fderiv ℝ u x).toLinearMap ≤ Submodule.span ℝ {deriv f (ρ x)} := by
    rintro w ⟨v, rfl⟩
    change fderiv ℝ u x v ∈ _
    rw [hfd, ContinuousLinearMap.smulRight_apply]
    exact Submodule.mem_span_singleton.mpr ⟨fderiv ℝ ρ x v, rfl⟩
  exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card {deriv f (ρ x)})

/-- Every differentiable solution of `SatisfiesSimpleWaveEq lam f u E` has differential rank at
most `1` at any interior point `E ∈ 𝓝 x`. -/
theorem finrank_range_fderiv_le_one_of_simpleWaveEq {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {f : ℝ → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)} {x : Fin p → ℝ}
    (hsw : SatisfiesSimpleWaveEq lam f u E) (hE : E ∈ 𝓝 x)
    (hu : DifferentiableAt ℝ u x) (hlam : DifferentiableAt ℝ lam (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariant lam x (u x))) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ u x).toLinearMap) ≤ 1 := by
  rw [satisfiesSimpleWaveEq_iff] at hsw
  exact finrank_range_fderiv_comp_scalar_le_one (Filter.eventually_of_mem hE hsw) hf
    (differentiableAt_riemannInvariant_comp hu hlam)

/-- For any differentiable simple Riemann wave solving the hydrodynamic system on `E`, the profile
derivative `deriv f (riemannInvariant lam x (u x))` lies in the right kernel of
`wavePencil A lam (u x)` at every interior point `E ∈ 𝓝 x`. -/
theorem wavePencil_mulVec_deriv_eq_zero_of_simpleWave {p q : ℕ}
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {f : ℝ → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)} {x : Fin p → ℝ}
    (hpde : SatisfiesHydrodynamicSystem A u E) (hsw : SatisfiesSimpleWaveEq lam f u E)
    (hx : x ∈ E) (hE : E ∈ 𝓝 x) (hlam : DifferentiableAt ℝ lam (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariant lam x (u x))) :
    wavePencil A lam (u x) *ᵥ deriv f (riemannInvariant lam x (u x)) = 0 := by
  rw [satisfiesHydrodynamicSystem_iff] at hpde
  obtain ⟨hu, hsum0⟩ := hpde x hx
  rw [satisfiesSimpleWaveEq_iff] at hsw
  have heq := Filter.eventually_of_mem hE hsw
  have hfd := fderiv_eq_of_eventuallyEq_comp_scalar heq hf
    (differentiableAt_riemannInvariant_comp hu hlam)
  set r₀ := riemannInvariant lam x (u x)
  set D : ℝ :=
    1 - ∑ α : Fin q, coordDeriv (riemannInvariant lam x) (u x) α * deriv (fun s ↦ f s α) r₀
  rw [wavePencil_mulVec]
  calc
    ∑ i : Fin p, lam (u x) i • (A i (u x) *ᵥ deriv f r₀)
      = ∑ i : Fin p,
          (D * coordDeriv (fun y ↦ riemannInvariant lam y (u y)) x i) •
            (A i (u x) *ᵥ deriv f r₀) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [simpleWave_denom_mul_coordDeriv heq hu hlam hf i]
    _ = D • ∑ i : Fin p, A i (u x) *ᵥ coordDeriv u x i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coordDeriv_apply u, hfd, ContinuousLinearMap.smulRight_apply, ← coordDeriv_apply,
            Matrix.mulVec_smul, mul_smul]
    _ = 0 := by rw [hsum0, smul_zero]

/-- Any non-stationary simple Riemann wave solution (`fderiv ℝ u x ≠ 0`) of the hydrodynamic system
witnesses the characteristic dispersion condition `HasNontrivialWaveKernel A lam (u x)`. -/
theorem hasNontrivialWaveKernel_of_simpleWaveSolution {p q : ℕ}
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {f : ℝ → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)} {x : Fin p → ℝ}
    (hpde : SatisfiesHydrodynamicSystem A u E) (hsw : SatisfiesSimpleWaveEq lam f u E)
    (hx : x ∈ E) (hE : E ∈ 𝓝 x) (hlam : DifferentiableAt ℝ lam (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariant lam x (u x))) (hdu : fderiv ℝ u x ≠ 0) :
    HasNontrivialWaveKernel A lam (u x) := by
  have hker := wavePencil_mulVec_deriv_eq_zero_of_simpleWave hpde hsw hx hE hlam hf
  rw [satisfiesHydrodynamicSystem_iff] at hpde
  rw [satisfiesSimpleWaveEq_iff] at hsw
  have hfd := fderiv_eq_of_eventuallyEq_comp_scalar (Filter.eventually_of_mem hE hsw) hf
    (differentiableAt_riemannInvariant_comp (hpde x hx).1 hlam)
  have hdf_ne : deriv f (riemannInvariant lam x (u x)) ≠ 0 := fun hdf0 ↦
    hdu (by rw [hfd, hdf0]; ext v; simp)
  rw [hasNontrivialWaveKernel_iff]
  exact ⟨deriv f (riemannInvariant lam x (u x)), hdf_ne, hker⟩

/-- On an open set `E` where the implicit simple-wave scalar denominator is nonzero, a
differentiable simple wave `u` solves `SatisfiesHydrodynamicSystem A u E` if and only if
`deriv f (riemannInvariant lam x (u x))` lies in the right kernel of `wavePencil A lam (u x)` at
every `x ∈ E`. -/
theorem satisfiesHydrodynamicSystem_simpleWave_iff {p q : ℕ}
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} {f : ℝ → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hopen : IsOpen E) (hsw : SatisfiesSimpleWaveEq lam f u E)
    (hu : ∀ x ∈ E, DifferentiableAt ℝ u x) (hlam : ∀ x ∈ E, DifferentiableAt ℝ lam (u x))
    (hf : ∀ x ∈ E, DifferentiableAt ℝ f (riemannInvariant lam x (u x)))
    (hden : ∀ x ∈ E, 1 - ∑ α : Fin q,
      coordDeriv (riemannInvariant lam x) (u x) α *
        deriv (fun s ↦ f s α) (riemannInvariant lam x (u x)) ≠ 0) :
    SatisfiesHydrodynamicSystem A u E ↔
      ∀ x ∈ E, wavePencil A lam (u x) *ᵥ deriv f (riemannInvariant lam x (u x)) = 0 := by
  constructor
  · exact fun hpde x hx ↦ wavePencil_mulVec_deriv_eq_zero_of_simpleWave hpde hsw hx
      (hopen.mem_nhds hx) (hlam x hx) (hf x hx)
  · intro hker
    rw [satisfiesHydrodynamicSystem_iff]
    intro x hx
    refine ⟨hu x hx, ?_⟩
    set c : ℝ := (1 - ∑ α : Fin q, coordDeriv (riemannInvariant lam x) (u x) α *
      deriv (fun s ↦ f s α) (riemannInvariant lam x (u x)))⁻¹
    have hcu := coordDeriv_of_simpleWaveEq hsw (hopen.mem_nhds hx) (hu x hx) (hlam x hx)
      (hf x hx) (hden x hx)
    calc
      ∑ i : Fin p, A i (u x) *ᵥ coordDeriv u x i
        = ∑ i : Fin p,
            (c * lam (u x) i) • (A i (u x) *ᵥ deriv f (riemannInvariant lam x (u x))) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcu i, Matrix.mulVec_smul]
      _ = c • (wavePencil A lam (u x) *ᵥ deriv f (riemannInvariant lam x (u x))) := by
            rw [wavePencil_mulVec, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]
      _ = 0 := by rw [hker x hx, smul_zero]

/-! ### Tangent map decomposition for multiple Riemann `k`-waves -/

/-- Tangent map decomposition asserting that `u` is differentiable on `E` and its coordinate
derivatives expand as `coordDeriv u x μ = ∑ s, (xi s x * lam s (u x) μ) • gamma s (u x)`. -/
def HasWaveTangentDecomposition {p q k : ℕ}
    (xi : Fin k → (Fin p → ℝ) → ℝ) (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) : Prop :=
  ∀ x ∈ E, DifferentiableAt ℝ u x ∧
    ∀ μ : Fin p, coordDeriv u x μ = ∑ s : Fin k, (xi s x * lam s (u x) μ) • gamma s (u x)

/-- Unapplied functional definition of `HasWaveTangentDecomposition`. -/
theorem hasWaveTangentDecomposition_def {p q k : ℕ} :
    HasWaveTangentDecomposition (p := p) (q := q) (k := k) = fun xi lam gamma u E ↦
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧
        ∀ μ : Fin p, coordDeriv u x μ = ∑ s : Fin k, (xi s x * lam s (u x) μ) • gamma s (u x) := by
  rfl

/-- Pointwise characterization of `HasWaveTangentDecomposition`. -/
@[simp, grind =]
theorem hasWaveTangentDecomposition_iff {p q k : ℕ}
    (xi : Fin k → (Fin p → ℝ) → ℝ) (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    HasWaveTangentDecomposition xi lam gamma u E ↔
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧
        ∀ μ : Fin p, coordDeriv u x μ = ∑ s : Fin k, (xi s x * lam s (u x) μ) • gamma s (u x) := by
  rfl

/-- Componentwise characterization of `HasWaveTangentDecomposition` in index notation
`coordDeriv u x μ α = ∑ s, xi s x * gamma s (u x) α * lam s (u x) μ`. -/
theorem hasWaveTangentDecomposition_iff_entry {p q k : ℕ}
    (xi : Fin k → (Fin p → ℝ) → ℝ) (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    HasWaveTangentDecomposition xi lam gamma u E ↔
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧
        ∀ μ : Fin p, ∀ α : Fin q,
          coordDeriv u x μ α = ∑ s : Fin k, xi s x * gamma s (u x) α * lam s (u x) μ := by
  rw [hasWaveTangentDecomposition_iff]
  refine forall₂_congr fun x _ ↦ and_congr_right fun _ ↦ forall_congr' fun μ ↦ ?_
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun α ↦ ?_
  rw [show (∑ s : Fin k, xi s x * lam s (u x) μ * gamma s (u x) α) =
    ∑ s : Fin k, xi s x * gamma s (u x) α * lam s (u x) μ from
    Finset.sum_congr rfl fun s _ ↦ by ring]

/-- Any map satisfying `HasWaveTangentDecomposition` on `E` has differential rank at most `k` at
every point `x ∈ E`. -/
theorem finrank_range_fderiv_le_of_hasWaveTangentDecomposition {p q k : ℕ}
    {xi : Fin k → (Fin p → ℝ) → ℝ} {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (htan : HasWaveTangentDecomposition xi lam gamma u E) {x : Fin p → ℝ} (hx : x ∈ E) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ u x).toLinearMap) ≤ k := by
  rw [hasWaveTangentDecomposition_iff] at htan
  obtain ⟨_, hdecomp⟩ := htan x hx
  have hsub : LinearMap.range (fderiv ℝ u x).toLinearMap ≤
      Submodule.span ℝ (Set.range fun s : Fin k ↦ gamma s (u x)) := by
    rintro w ⟨v, rfl⟩
    change fderiv ℝ u x v ∈ _
    rw [fderiv_apply_eq_sum_coordDeriv]
    refine Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ (v μ) ?_
    rw [hdecomp μ]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_range_le_card (fun s : Fin k ↦ gamma s (u x))).trans (by simp))

/-- Superposition principle for the tangent map: if `(lam, gamma)` satisfies
`SatisfiesWaveRelation` on `B` and `u` maps `E` into `B` with
`HasWaveTangentDecomposition xi lam gamma u E`, then `u` solves
`SatisfiesHydrodynamicSystem A u E`. -/
theorem satisfiesHydrodynamicSystem_of_waveTangentDecomposition {p q k : ℕ}
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {xi : Fin k → (Fin p → ℝ) → ℝ} {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {B : Set (Fin q → ℝ)} {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hw : SatisfiesWaveRelation A lam gamma B) (hmem : ∀ x ∈ E, u x ∈ B)
    (htan : HasWaveTangentDecomposition xi lam gamma u E) :
    SatisfiesHydrodynamicSystem A u E := by
  rw [satisfiesWaveRelation_iff] at hw
  rw [hasWaveTangentDecomposition_iff] at htan
  rw [satisfiesHydrodynamicSystem_iff]
  intro x hx
  obtain ⟨hu, hdecomp⟩ := htan x hx
  refine ⟨hu, ?_⟩
  calc
    ∑ μ : Fin p, A μ (u x) *ᵥ coordDeriv u x μ
      = ∑ μ : Fin p, ∑ s : Fin k, (xi s x * lam s (u x) μ) • (A μ (u x) *ᵥ gamma s (u x)) :=
          Finset.sum_congr rfl fun μ _ ↦ by
            rw [hdecomp μ, Matrix.mulVec_sum]
            exact Finset.sum_congr rfl fun s _ ↦ Matrix.mulVec_smul _ _ _
    _ = ∑ s : Fin k, xi s x • (wavePencil A (lam s) (u x) *ᵥ gamma s (u x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [wavePencil_mulVec, Finset.smul_sum]
          exact Finset.sum_congr rfl fun μ _ ↦ by rw [mul_smul]
    _ = 0 := Finset.sum_eq_zero fun s _ ↦ by rw [hw (u x) (hmem x hx) s, smul_zero]

/-! ### Hodograph involutivity and holonomic parametrization -/

/-- Hodograph involutivity conditions on `B`: for every `u ∈ B`, each `lam s` and `gamma s` is
differentiable at `u`, and for `s ≠ r` the Lie bracket `[gamma s, gamma r](u)` lies in
`span {gamma s u, gamma r u}` while the directional derivative of `lam s` along `gamma r` lies in
`span {lam s u, lam r u}`. -/
def SatisfiesHodographInvolutivity {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)) (B : Set (Fin q → ℝ)) : Prop :=
  ∀ u ∈ B,
    (∀ s : Fin k, DifferentiableAt ℝ (lam s) u ∧ DifferentiableAt ℝ (gamma s) u) ∧
      ∀ s r : Fin k, s ≠ r →
        VectorField.lieBracket ℝ (gamma s) (gamma r) u ∈ Submodule.span ℝ {gamma s u, gamma r u} ∧
        fderiv ℝ (lam s) u (gamma r u) ∈ Submodule.span ℝ {lam s u, lam r u}

/-- Unapplied functional definition of `SatisfiesHodographInvolutivity`. -/
theorem satisfiesHodographInvolutivity_def {p q k : ℕ} :
    SatisfiesHodographInvolutivity (p := p) (q := q) (k := k) = fun lam gamma B ↦
      ∀ u ∈ B,
        (∀ s : Fin k, DifferentiableAt ℝ (lam s) u ∧ DifferentiableAt ℝ (gamma s) u) ∧
          ∀ s r : Fin k, s ≠ r →
            VectorField.lieBracket ℝ (gamma s) (gamma r) u ∈
              Submodule.span ℝ {gamma s u, gamma r u} ∧
            fderiv ℝ (lam s) u (gamma r u) ∈ Submodule.span ℝ {lam s u, lam r u} := by
  rfl

/-- Pointwise characterization of `SatisfiesHodographInvolutivity`. -/
@[simp, grind =]
theorem satisfiesHodographInvolutivity_iff {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)) (B : Set (Fin q → ℝ)) :
    SatisfiesHodographInvolutivity lam gamma B ↔
      ∀ u ∈ B,
        (∀ s : Fin k, DifferentiableAt ℝ (lam s) u ∧ DifferentiableAt ℝ (gamma s) u) ∧
          ∀ s r : Fin k, s ≠ r →
            VectorField.lieBracket ℝ (gamma s) (gamma r) u ∈
              Submodule.span ℝ {gamma s u, gamma r u} ∧
            fderiv ℝ (lam s) u (gamma r u) ∈ Submodule.span ℝ {lam s u, lam r u} := by
  rfl

/-- Product expansion for the Lie bracket `[sigma • V, tau • W]` of two scalar-rescaled vector
fields at `u`. -/
theorem lieBracket_smul_smul {q : ℕ}
    {sigma tau : (Fin q → ℝ) → ℝ} {V W : (Fin q → ℝ) → (Fin q → ℝ)} {u : Fin q → ℝ}
    (hσ : DifferentiableAt ℝ sigma u) (hτ : DifferentiableAt ℝ tau u)
    (hV : DifferentiableAt ℝ V u) (hW : DifferentiableAt ℝ W u) :
    VectorField.lieBracket ℝ (fun v ↦ sigma v • V v) (fun v ↦ tau v • W v) u =
      (sigma u * fderiv ℝ tau u (V u)) • W u -
        (tau u * fderiv ℝ sigma u (W u)) • V u +
        (sigma u * tau u) • VectorField.lieBracket ℝ V W u := by
  rw [VectorField.lieBracket_smul_left hσ hV, VectorField.lieBracket_smul_right hτ hW]
  ext α
  simp only [map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem span_pair_le_span_smul_pair {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (v w : M) :
    Submodule.span ℝ {v, w} ≤ Submodule.span ℝ {a • v, b • w} := by
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · have hmem : a⁻¹ • (a • z) ∈ Submodule.span ℝ {a • z, b • w} :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    rwa [inv_smul_smul₀ ha] at hmem
  · rw [Set.mem_singleton_iff] at hz; subst hz
    have hmem : b⁻¹ • (b • z) ∈ Submodule.span ℝ {a • v, b • z} :=
      Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rwa [inv_smul_smul₀ hb] at hmem

/-- Scaling invariance of `SatisfiesHodographInvolutivity` under nonvanishing differentiable
rescalings of both the wave covectors `lam` and polarization vector fields `gamma`. -/
theorem satisfiesHodographInvolutivity_smul {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {tau sigma : Fin k → (Fin q → ℝ) → ℝ} {B : Set (Fin q → ℝ)}
    (hinv : SatisfiesHodographInvolutivity lam gamma B)
    (hτ_diff : ∀ u ∈ B, ∀ s : Fin k, DifferentiableAt ℝ (tau s) u)
    (hσ_diff : ∀ u ∈ B, ∀ s : Fin k, DifferentiableAt ℝ (sigma s) u)
    (hτ_ne : ∀ u ∈ B, ∀ s : Fin k, tau s u ≠ 0)
    (hσ_ne : ∀ u ∈ B, ∀ s : Fin k, sigma s u ≠ 0) :
    SatisfiesHodographInvolutivity
      (fun s v ↦ tau s v • lam s v) (fun s v ↦ sigma s v • gamma s v) B := by
  rw [satisfiesHodographInvolutivity_iff] at hinv ⊢
  intro u hu
  obtain ⟨hdiff, hspan⟩ := hinv u hu
  refine ⟨fun s ↦ ⟨(hτ_diff u hu s).smul (hdiff s).1, (hσ_diff u hu s).smul (hdiff s).2⟩, ?_⟩
  intro s r hsr
  obtain ⟨hbr, hdlam⟩ := hspan s r hsr
  have hsg := span_pair_le_span_smul_pair (hσ_ne u hu s) (hσ_ne u hu r) (gamma s u) (gamma r u)
  have hsl := span_pair_le_span_smul_pair (hτ_ne u hu s) (hτ_ne u hu r) (lam s u) (lam r u)
  constructor
  · rw [lieBracket_smul_smul (hσ_diff u hu s) (hσ_diff u hu r) (hdiff s).2 (hdiff r).2]
    refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) (hsg (Submodule.smul_mem _ _ hbr))
    · exact hsg (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · exact hsg (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · have hsmul : HasFDerivAt (fun v ↦ tau s v • lam s v)
        (tau s u • fderiv ℝ (lam s) u + (fderiv ℝ (tau s) u).smulRight (lam s u)) u :=
      (hτ_diff u hu s).hasFDerivAt.smul (hdiff s).1.hasFDerivAt
    have happ : fderiv ℝ (fun v ↦ tau s v • lam s v) u (sigma r u • gamma r u) =
        (tau s u * sigma r u) • fderiv ℝ (lam s) u (gamma r u) +
          fderiv ℝ (tau s) u (sigma r u • gamma r u) • lam s u := by
      rw [hsmul.fderiv]; ext μ; simp; ring
    rw [happ]
    exact Submodule.add_mem _ (hsl (Submodule.smul_mem _ _ hdlam))
      (hsl (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))))

/-- Exact differential criterion for rescaled linearly independent vector fields `sigma • V` and
`tau • W` satisfying `[V, W](u) = cV • V u + cW • W u` to commute at `u`. -/
theorem lieBracket_smul_smul_eq_zero_iff {q : ℕ}
    {sigma tau : (Fin q → ℝ) → ℝ} {V W : (Fin q → ℝ) → (Fin q → ℝ)} {u : Fin q → ℝ} {cV cW : ℝ}
    (hσ : DifferentiableAt ℝ sigma u) (hτ : DifferentiableAt ℝ tau u)
    (hV : DifferentiableAt ℝ V u) (hW : DifferentiableAt ℝ W u)
    (hbr : VectorField.lieBracket ℝ V W u = cV • V u + cW • W u)
    (hlin : LinearIndependent ℝ ![V u, W u]) :
    VectorField.lieBracket ℝ (fun v ↦ sigma v • V v) (fun v ↦ tau v • W v) u = 0 ↔
      tau u * fderiv ℝ sigma u (W u) = sigma u * tau u * cV ∧
        sigma u * fderiv ℝ tau u (V u) = -(sigma u * tau u * cW) := by
  rw [lieBracket_smul_smul hσ hτ hV hW, hbr]
  have hcomb : (sigma u * fderiv ℝ tau u (V u)) • W u - (tau u * fderiv ℝ sigma u (W u)) • V u +
        (sigma u * tau u) • (cV • V u + cW • W u) =
      (sigma u * tau u * cV - tau u * fderiv ℝ sigma u (W u)) • V u +
        (sigma u * fderiv ℝ tau u (V u) + sigma u * tau u * cW) • W u := by
    ext α; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcomb]
  have hp := LinearIndependent.pair_iff.mp hlin
  constructor
  · intro h0; obtain ⟨h1, h2⟩ := hp _ _ h0; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [show sigma u * tau u * cV - tau u * fderiv ℝ sigma u (W u) = 0 by linarith,
      show sigma u * fderiv ℝ tau u (V u) + sigma u * tau u * cW = 0 by linarith,
      zero_smul, zero_smul, add_zero]

/-- Holonomic parametrization of an integral manifold in hodograph space: `f` is differentiable on
`U` and satisfies `coordDeriv f r s = gamma s (f r)` for all `r ∈ U` and `s : Fin k`. -/
def SatisfiesHolonomicParametrization {q k : ℕ}
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (U : Set (Fin k → ℝ)) : Prop :=
  ∀ r ∈ U, DifferentiableAt ℝ f r ∧ ∀ s : Fin k, coordDeriv f r s = gamma s (f r)

/-- Unapplied functional definition of `SatisfiesHolonomicParametrization`. -/
theorem satisfiesHolonomicParametrization_def {q k : ℕ} :
    SatisfiesHolonomicParametrization (q := q) (k := k) = fun gamma f U ↦
      ∀ r ∈ U, DifferentiableAt ℝ f r ∧ ∀ s : Fin k, coordDeriv f r s = gamma s (f r) := by
  rfl

/-- Pointwise characterization of `SatisfiesHolonomicParametrization`. -/
@[simp, grind =]
theorem satisfiesHolonomicParametrization_iff {q k : ℕ}
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (U : Set (Fin k → ℝ)) :
    SatisfiesHolonomicParametrization gamma f U ↔
      ∀ r ∈ U, DifferentiableAt ℝ f r ∧ ∀ s : Fin k, coordDeriv f r s = gamma s (f r) := by
  rfl

/-- Componentwise characterization of `SatisfiesHolonomicParametrization` via scalar partial
derivatives `coordDeriv (fun r' ↦ f r' α) r s = gamma s (f r) α`. -/
theorem satisfiesHolonomicParametrization_iff_entry {q k : ℕ}
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (U : Set (Fin k → ℝ)) :
    SatisfiesHolonomicParametrization gamma f U ↔
      ∀ r ∈ U, DifferentiableAt ℝ f r ∧
        ∀ s : Fin k, ∀ α : Fin q, coordDeriv (fun r' ↦ f r' α) r s = gamma s (f r) α := by
  rw [satisfiesHolonomicParametrization_iff]
  refine forall₂_congr fun r _ ↦ and_congr_right fun hf ↦ forall_congr' fun s ↦ ?_
  rw [funext_iff]
  exact forall_congr' fun α ↦ by rw [coordDeriv_pi_apply hf s α]

/-- Local Frobenius integrability sufficiency for holonomic parametrizations: if the `k` vector
fields `gamma s` are `C^(n + 1)` and pairwise commute (`[gamma s, gamma t] = 0`) on a neighborhood
`B ∈ 𝓝 u₀`, then there exists a `C^(n + 1)` map `f` on an open neighborhood `U` of `0` sending `0`
to `u₀` and `U` into `B`, satisfying `SatisfiesHolonomicParametrization gamma f U`, and having full
differential rank `k` at `0` whenever `(gamma s u₀)_{s : Fin k}` is linearly independent. -/
theorem exists_holonomicParametrization_of_lieBracket_eq_zero {q k : ℕ} {n : ℕ∞}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)} {B : Set (Fin q → ℝ)} {u₀ : Fin q → ℝ}
    (hB : B ∈ 𝓝 u₀) (hgamma : ∀ s : Fin k, ContDiffOn ℝ (n + 1) (gamma s) B)
    (hcomm : ∀ u ∈ B, ∀ s t : Fin k, s ≠ t → VectorField.lieBracket ℝ (gamma s) (gamma t) u = 0) :
    ∃ (U : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → (Fin q → ℝ)),
      IsOpen U ∧ 0 ∈ U ∧ f 0 = u₀ ∧ ContDiffOn ℝ (n + 1) f U ∧ (∀ r ∈ U, f r ∈ B) ∧
        SatisfiesHolonomicParametrization gamma f U ∧
        (LinearIndependent ℝ (fun s : Fin k ↦ gamma s u₀) →
          Module.finrank ℝ (LinearMap.range (fderiv ℝ f 0).toLinearMap) = k) := by
  let T : Fin k → (Fin q → ℝ) →L[ℝ] ((Fin k → ℝ) →L[ℝ] (Fin q → ℝ)) := fun s ↦
    ContinuousLinearMap.smulRightL ℝ (Fin k → ℝ) (Fin q → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) s)
  let L : (Fin q → ℝ) → ((Fin k → ℝ) →L[ℝ] (Fin q → ℝ)) := fun u ↦ ∑ s : Fin k, T s (gamma s u)
  let F : (Fin k → ℝ) × (Fin q → ℝ) → ((Fin k → ℝ) →L[ℝ] (Fin q → ℝ)) := fun p ↦ L p.2
  let S : Set ((Fin k → ℝ) × (Fin q → ℝ)) := Set.univ ×ˢ interior B
  have hS_open : IsOpen S := isOpen_univ.prod isOpen_interior
  have hp₀S : ((0 : Fin k → ℝ), u₀) ∈ S := ⟨Set.mem_univ 0, mem_interior_iff_mem_nhds.mpr hB⟩
  have hL_smooth : ContDiffOn ℝ (n + 1) L (interior B) :=
    ContDiffOn.sum fun s _ ↦ (T s).contDiff.comp_contDiffOn ((hgamma s).mono interior_subset)
  have hF_smooth : ContDiffOn ℝ (n + 1) F S :=
    hL_smooth.comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  have hint : ∀ᶠ p in 𝓝 ((0 : Fin k → ℝ), u₀), TauCeti.IsFrobeniusIntegrableAt F p := by
    filter_upwards [hS_open.mem_nhds hp₀S] with p hp
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro v w
    have hB_nhds : B ∈ 𝓝 p.2 :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hp.2) interior_subset
    have hγ_diff : ∀ s : Fin k, DifferentiableAt ℝ (gamma s) p.2 := fun s ↦
      ((hgamma s).contDiffAt hB_nhds).differentiableAt (by simp)
    have hF_fd : HasFDerivAt F
        (∑ s : Fin k, (T s).comp
          ((fderiv ℝ (gamma s) p.2).comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin q → ℝ)))) p := by
      simpa [F, L, Finset.sum_fn] using HasFDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦
        (T s).hasFDerivAt.comp p ((hγ_diff s).hasFDerivAt.comp p (hasFDerivAt_snd))
    have hexpand : ∀ a b : Fin k → ℝ, fderiv ℝ F p (a, F p a) b =
        ∑ s : Fin k, ∑ t : Fin k, (a t * b s) • fderiv ℝ (gamma s) p.2 (gamma t p.2) := by
      intro a b
      rw [hF_fd.fderiv]
      simp [F, L, T, smul_smul]
    rw [hexpand v w, hexpand w v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm (v s) (w t)]
    by_cases hst : s = t
    · subst hst; rfl
    · have h0 := hcomm p.2 (interior_subset hp.2) s t hst
      rw [VectorField.lieBracket, sub_eq_zero] at h0
      rw [h0]
  obtain ⟨α, W, hW_open, hp₀W, hα_smooth, hα0, -, hα_sol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt
      hF_smooth (hS_open.mem_nhds hp₀S) hint
  let f : (Fin k → ℝ) → (Fin q → ℝ) := fun r ↦ α (r, u₀)
  let U₁ : Set (Fin k → ℝ) := (fun r ↦ (r, u₀)) ⁻¹' W
  have hU₁_open : IsOpen U₁ := hW_open.preimage (continuous_id.prodMk continuous_const)
  have h0U₁ : (0 : Fin k → ℝ) ∈ U₁ := hp₀W
  have hf_fd : ∀ r ∈ U₁, HasFDerivAt f (F (r, f r)) r := fun r hr ↦ hα_sol (r, u₀) hr
  have hf_nhds : f ⁻¹' B ∈ 𝓝 (0 : Fin k → ℝ) :=
    (hf_fd 0 h0U₁).continuousAt (by simpa [f, hα0] using hB)
  obtain ⟨U₂, hU₂_sub, hU₂_open, h0U₂⟩ := mem_nhds_iff.mp hf_nhds
  let U : Set (Fin k → ℝ) := U₁ ∩ U₂
  have hcoord : ∀ r ∈ U₁, ∀ s : Fin k, coordDeriv f r s = gamma s (f r) := fun r hr s ↦ by
    rw [coordDeriv_of_hasFDerivAt (hf_fd r hr) s]
    simp [F, L, T, Pi.single_apply]
  refine ⟨U, f, hU₁_open.inter hU₂_open, ⟨h0U₁, h0U₂⟩, hα0,
    (hα_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hr ↦ hr).mono
      Set.inter_subset_left,
    fun r hr ↦ hU₂_sub hr.2,
    (satisfiesHolonomicParametrization_iff gamma f U).mpr fun r hr ↦
      ⟨(hf_fd r hr.1).differentiableAt, hcoord r hr.1⟩, ?_⟩
  intro hlin
  have hinj : Function.Injective (fderiv ℝ f 0).toLinearMap := by
    intro v₁ v₂ hv
    change fderiv ℝ f 0 v₁ = fderiv ℝ f 0 v₂ at hv
    simp only [fderiv_apply_eq_sum_coordDeriv, hcoord 0 h0U₁, f, hα0] at hv
    exact funext (Fintype.linearIndependent_iffₛ.mp hlin v₁ v₂ hv)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private theorem differentiableAt_coordDeriv_of_contDiffAt_two {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (Fin n → ℝ) → E} {r : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g r) (i : Fin n) :
    DifferentiableAt ℝ (fun r' ↦ coordDeriv g r' i) r := by
  obtain ⟨f', ⟨V, hV, hf'⟩, hf'1⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hg
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) r :=
    (hf'1.differentiableAt one_ne_zero).congr_of_eventuallyEq
      (Filter.eventually_of_mem hV fun y hy ↦ (hf' y hy).fderiv)
  simpa [Function.comp_def, coordDeriv_apply] using
    ((ContinuousLinearMap.apply ℝ E (Pi.single i 1)).hasFDerivAt.comp r
      hdg.hasFDerivAt).differentiableAt

/-- Symmetry of second coordinate partial derivatives for any `C^2` map `g`. -/
theorem coordDeriv_coordDeriv_comm {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℝ) → E} {r : Fin n → ℝ} (hg : ContDiffAt ℝ 2 g r) (s ℓ : Fin n) :
    coordDeriv (fun r' ↦ coordDeriv g r' ℓ) r s = coordDeriv (fun r' ↦ coordDeriv g r' s) r ℓ := by
  obtain ⟨f', ⟨V, hV, hf'⟩, hf'1⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hg
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) r :=
    (hf'1.differentiableAt one_ne_zero).congr_of_eventuallyEq
      (Filter.eventually_of_mem hV fun y hy ↦ (hf' y hy).fderiv)
  have hev : ∀ i j : Fin n, coordDeriv (fun r' ↦ coordDeriv g r' i) r j =
      fderiv ℝ (fderiv ℝ g) r (Pi.single j 1) (Pi.single i 1) := fun i j ↦ by
    have hcomp :=
      (ContinuousLinearMap.apply ℝ E (Pi.single i 1)).hasFDerivAt.comp r hdg.hasFDerivAt
    simpa [Function.comp_def, coordDeriv_apply] using coordDeriv_of_hasFDerivAt hcomp j
  rw [hev ℓ s, hev s ℓ]
  exact (hg.isSymmSndFDerivAt (by simp)).eq (Pi.single s 1) (Pi.single ℓ 1)

/-- Integrability necessity for holonomic parametrizations: if `f` is `C^2` at `r` and satisfies
`SatisfiesHolonomicParametrization gamma f U` on a neighborhood `U ∈ 𝓝 r`, then
`[gamma s, gamma t](f r) = 0` for all `s, t : Fin k`. -/
theorem lieBracket_eq_zero_of_holonomicParametrization {q k : ℕ}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {f : (Fin k → ℝ) → (Fin q → ℝ)} {U : Set (Fin k → ℝ)} {r : Fin k → ℝ}
    (hhol : SatisfiesHolonomicParametrization gamma f U) (hU : U ∈ 𝓝 r)
    (hf2 : ContDiffAt ℝ 2 f r) (s t : Fin k)
    (hγs : DifferentiableAt ℝ (gamma s) (f r)) (hγt : DifferentiableAt ℝ (gamma t) (f r)) :
    VectorField.lieBracket ℝ (gamma s) (gamma t) (f r) = 0 := by
  rw [satisfiesHolonomicParametrization_iff] at hhol
  obtain ⟨hfr, hcoord_r⟩ := hhol r (mem_of_mem_nhds hU)
  have hdir : ∀ i j : Fin k, DifferentiableAt ℝ (gamma i) (f r) →
      coordDeriv (fun r' ↦ coordDeriv f r' i) r j = fderiv ℝ (gamma i) (f r) (gamma j (f r)) := by
    intro i j hγi
    have hev : (fun r' ↦ coordDeriv f r' i) =ᶠ[𝓝 r] gamma i ∘ f :=
      Filter.eventually_of_mem hU fun r' hr' ↦ (hhol r' hr').2 i
    rw [coordDeriv_apply, hev.fderiv_eq, (hγi.hasFDerivAt.comp r hfr.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ← coordDeriv_apply, hcoord_r j]
  rw [VectorField.lieBracket, ← hdir t s hγt, ← hdir s t hγs, coordDeriv_coordDeriv_comm hf2 s t,
    sub_self]

/-- Pulling back the covector involutivity condition along a holonomic parametrization `f` yields
`coordDeriv (fun r' ↦ lam s (f r')) r ℓ ∈ span {lam s (f r), lam ℓ (f r)}` for `s ≠ ℓ`. -/
theorem coordDeriv_comp_lam_mem_span {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {B : Set (Fin q → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)} {U : Set (Fin k → ℝ)}
    (hinv : SatisfiesHodographInvolutivity lam gamma B)
    (hhol : SatisfiesHolonomicParametrization gamma f U)
    {r : Fin k → ℝ} (hr : r ∈ U) (hfr : f r ∈ B) {s ℓ : Fin k} (hsℓ : s ≠ ℓ) :
    coordDeriv (fun r' ↦ lam s (f r')) r ℓ ∈ Submodule.span ℝ {lam s (f r), lam ℓ (f r)} := by
  rw [satisfiesHodographInvolutivity_iff] at hinv
  rw [satisfiesHolonomicParametrization_iff] at hhol
  obtain ⟨hf, hcoord⟩ := hhol r hr
  obtain ⟨hdiff, hspan⟩ := hinv (f r) hfr
  have hcomp : HasFDerivAt (fun r' ↦ lam s (f r'))
      ((fderiv ℝ (lam s) (f r)).comp (fderiv ℝ f r)) r :=
    (hdiff s).1.hasFDerivAt.comp r hf.hasFDerivAt
  rw [coordDeriv_of_hasFDerivAt hcomp ℓ, ContinuousLinearMap.comp_apply, ← coordDeriv_apply,
    hcoord ℓ]
  exact (hspan s ℓ hsℓ).2

/-! ### Second-order linear differential constraints for wave covectors -/

/-- Second-order linear hyperbolic differential constraint on the parametrized wave covectors
`tildeLam`: for all `r ∈ U`, each `tildeLam s` is differentiable at `r`, and for `s ≠ ℓ` the
partial derivative `r' ↦ coordDeriv (tildeLam s) r' ℓ` is differentiable at `r` and satisfies
`∂_{r^s}(∂_{r^ℓ} tildeLam^s) + alpha^s_ℓ ∂_{r^s} tildeLam^s + beta^s_ℓ ∂_{r^ℓ} tildeLam^s = 0`. -/
def SatisfiesSecondOrderWaveConstraint {p k : ℕ}
    (tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ))
    (alpha beta : Fin k → Fin k → (Fin k → ℝ) → ℝ) (U : Set (Fin k → ℝ)) : Prop :=
  ∀ r ∈ U,
    (∀ s : Fin k, DifferentiableAt ℝ (tildeLam s) r) ∧
      ∀ s ℓ : Fin k, s ≠ ℓ →
        DifferentiableAt ℝ (fun r' ↦ coordDeriv (tildeLam s) r' ℓ) r ∧
          coordDeriv (fun r' ↦ coordDeriv (tildeLam s) r' ℓ) r s +
            alpha s ℓ r • coordDeriv (tildeLam s) r s +
            beta s ℓ r • coordDeriv (tildeLam s) r ℓ = 0

/-- Unapplied functional definition of `SatisfiesSecondOrderWaveConstraint`. -/
theorem satisfiesSecondOrderWaveConstraint_def {p k : ℕ} :
    SatisfiesSecondOrderWaveConstraint (p := p) (k := k) = fun tildeLam alpha beta U ↦
      ∀ r ∈ U,
        (∀ s : Fin k, DifferentiableAt ℝ (tildeLam s) r) ∧
          ∀ s ℓ : Fin k, s ≠ ℓ →
            DifferentiableAt ℝ (fun r' ↦ coordDeriv (tildeLam s) r' ℓ) r ∧
              coordDeriv (fun r' ↦ coordDeriv (tildeLam s) r' ℓ) r s +
                alpha s ℓ r • coordDeriv (tildeLam s) r s +
                beta s ℓ r • coordDeriv (tildeLam s) r ℓ = 0 := by
  rfl

/-- Pointwise characterization of `SatisfiesSecondOrderWaveConstraint`. -/
@[simp, grind =]
theorem satisfiesSecondOrderWaveConstraint_iff {p k : ℕ}
    (tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ))
    (alpha beta : Fin k → Fin k → (Fin k → ℝ) → ℝ) (U : Set (Fin k → ℝ)) :
    SatisfiesSecondOrderWaveConstraint tildeLam alpha beta U ↔
      ∀ r ∈ U,
        (∀ s : Fin k, DifferentiableAt ℝ (tildeLam s) r) ∧
          ∀ s ℓ : Fin k, s ≠ ℓ →
            DifferentiableAt ℝ (fun r' ↦ coordDeriv (tildeLam s) r' ℓ) r ∧
              coordDeriv (fun r' ↦ coordDeriv (tildeLam s) r' ℓ) r s +
                alpha s ℓ r • coordDeriv (tildeLam s) r s +
                beta s ℓ r • coordDeriv (tildeLam s) r ℓ = 0 := by
  rfl

/-- Equivalence between `SatisfiesSecondOrderWaveConstraint` and the reversed mixed-partial
equation when each wave covector `tildeLam s` is `C^2` on `U`. -/
theorem satisfiesSecondOrderWaveConstraint_iff_comm {p k : ℕ}
    {tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ)}
    (alpha beta : Fin k → Fin k → (Fin k → ℝ) → ℝ) {U : Set (Fin k → ℝ)}
    (hc2 : ∀ r ∈ U, ∀ s : Fin k, ContDiffAt ℝ 2 (tildeLam s) r) :
    SatisfiesSecondOrderWaveConstraint tildeLam alpha beta U ↔
      ∀ r ∈ U, ∀ s ℓ : Fin k, s ≠ ℓ →
        coordDeriv (fun r' ↦ coordDeriv (tildeLam s) r' s) r ℓ +
          alpha s ℓ r • coordDeriv (tildeLam s) r s +
          beta s ℓ r • coordDeriv (tildeLam s) r ℓ = 0 := by
  rw [satisfiesSecondOrderWaveConstraint_iff]
  refine forall₂_congr fun r hr ↦ ⟨fun h s ℓ hsℓ ↦ ?_, fun h ↦ ?_⟩
  · rw [← coordDeriv_coordDeriv_comm (hc2 r hr s) s ℓ]
    exact (h.2 s ℓ hsℓ).2
  · refine ⟨fun s ↦ (hc2 r hr s).differentiableAt (by simp), fun s ℓ hsℓ ↦
      ⟨differentiableAt_coordDeriv_of_contDiffAt_two (hc2 r hr s) ℓ, ?_⟩⟩
    rw [coordDeriv_coordDeriv_comm (hc2 r hr s) s ℓ]
    exact h s ℓ hsℓ

/-- If wave covectors `tildeLam` on an open set `U` are normalized by a continuous linear
functional `L` (`L (tildeLam m r) = 1`) and satisfy `∂_{r^ℓ} tildeLam^s ∈ span {tildeLam^s,
tildeLam^ℓ}`, then `∂_{r^ℓ} tildeLam^s` is a scalar multiple of `tildeLam^ℓ - tildeLam s`. -/
theorem normalizedInvolutivity_of_linearFunctional {p k : ℕ}
    {tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ)}
    {L : (Fin p → ℝ) →L[ℝ] ℝ} {U : Set (Fin k → ℝ)} (hopen : IsOpen U)
    (hnorm : ∀ m : Fin k, ∀ r ∈ U, L (tildeLam m r) = 1) {r : Fin k → ℝ} (hr : r ∈ U)
    {s ℓ : Fin k} (hlam : DifferentiableAt ℝ (tildeLam s) r)
    (hspan : coordDeriv (tildeLam s) r ℓ ∈ Submodule.span ℝ {tildeLam s r, tildeLam ℓ r}) :
    ∃ b : ℝ, coordDeriv (tildeLam s) r ℓ = b • (tildeLam ℓ r - tildeLam s r) := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hspan
  have heq : (fun r' ↦ L (tildeLam s r')) =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hr) (hnorm s)
  have hcomp : HasFDerivAt (fun r' ↦ L (tildeLam s r')) (L.comp (fderiv ℝ (tildeLam s) r)) r :=
    L.hasFDerivAt.comp r hlam.hasFDerivAt
  have hc := coordDeriv_of_hasFDerivAt hcomp ℓ
  rw [coordDeriv_apply, heq.fderiv_eq] at hc
  have h0 : L (coordDeriv (tildeLam s) r ℓ) = 0 := by simpa [coordDeriv_apply] using hc.symm
  rw [← hab, map_add, map_smul, map_smul, hnorm s r hr, hnorm ℓ r hr, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h0
  refine ⟨b, ?_⟩
  rw [← hab, show a = -b by linarith]
  ext μ; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Derivation of `SatisfiesSecondOrderWaveConstraint` from normalized hodograph involutivity
`coordDeriv (tildeLam s) r ℓ = b s ℓ r • (tildeLam ℓ r - tildeLam s r)` on an open set `U`. -/
theorem satisfiesSecondOrderWaveConstraint_of_normalizedInvolutivity {p k : ℕ}
    {tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ)}
    {b : Fin k → Fin k → (Fin k → ℝ) → ℝ} {U : Set (Fin k → ℝ)} (hopen : IsOpen U)
    (hlam : ∀ r ∈ U, ∀ s : Fin k, DifferentiableAt ℝ (tildeLam s) r)
    (hb : ∀ r ∈ U, ∀ s ℓ : Fin k, s ≠ ℓ → DifferentiableAt ℝ (b s ℓ) r)
    (hb_ne : ∀ r ∈ U, ∀ s ℓ : Fin k, s ≠ ℓ → b s ℓ r ≠ 0)
    (hinv : ∀ r ∈ U, ∀ s ℓ : Fin k, s ≠ ℓ →
      coordDeriv (tildeLam s) r ℓ = b s ℓ r • (tildeLam ℓ r - tildeLam s r)) :
    SatisfiesSecondOrderWaveConstraint tildeLam b
      (fun s ℓ r ↦ b ℓ s r - coordDeriv (b s ℓ) r s / b s ℓ r) U := by
  rw [satisfiesSecondOrderWaveConstraint_iff]
  intro r hr
  refine ⟨hlam r hr, fun s ℓ hsℓ ↦ ?_⟩
  have hev : (fun r' ↦ coordDeriv (tildeLam s) r' ℓ) =ᶠ[𝓝 r] b s ℓ • (tildeLam ℓ - tildeLam s) :=
    Filter.eventually_of_mem (hopen.mem_nhds hr) fun r' hr' ↦ hinv r' hr' s ℓ hsℓ
  have hprod := (hb r hr s ℓ hsℓ).hasFDerivAt.smul
    ((hlam r hr ℓ).hasFDerivAt.sub (hlam r hr s).hasFDerivAt)
  refine ⟨(hprod.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  have h2nd : coordDeriv (fun r' ↦ coordDeriv (tildeLam s) r' ℓ) r s =
      b s ℓ r • (coordDeriv (tildeLam ℓ) r s - coordDeriv (tildeLam s) r s) +
        coordDeriv (b s ℓ) r s • (tildeLam ℓ r - tildeLam s r) := by
    rw [coordDeriv_apply, hev.fderiv_eq, hprod.fderiv]
    simp [add_apply, smul_apply, coordDeriv_apply]
  have hb0 := hb_ne r hr s ℓ hsℓ
  rw [h2nd, hinv r hr ℓ s hsℓ.symm, hinv r hr s ℓ hsℓ]
  ext μ
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
  field_simp [hb0]; ring

/-! ### Pfaffian wave system, implicit hodograph formula, and `k`-wave synthesis -/

/-- Uncoupled Pfaffian wave system `dr^s = xi s x • tildeLam s (rMap x)` on `E`. -/
def SatisfiesPfaffianWaveSystem {p k : ℕ}
    (xi : Fin k → (Fin p → ℝ) → ℝ) (tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ))
    (rMap : (Fin p → ℝ) → (Fin k → ℝ)) (E : Set (Fin p → ℝ)) : Prop :=
  ∀ x ∈ E, DifferentiableAt ℝ rMap x ∧
    ∀ s : Fin k, ∀ μ : Fin p, coordDeriv rMap x μ s = xi s x * tildeLam s (rMap x) μ

/-- Unapplied functional definition of `SatisfiesPfaffianWaveSystem`. -/
theorem satisfiesPfaffianWaveSystem_def {p k : ℕ} :
    SatisfiesPfaffianWaveSystem (p := p) (k := k) =
      fun xi tildeLam (rMap : (Fin p → ℝ) → (Fin k → ℝ)) E ↦
        ∀ x ∈ E, DifferentiableAt ℝ rMap x ∧
          ∀ s : Fin k, ∀ μ : Fin p, coordDeriv rMap x μ s = xi s x * tildeLam s (rMap x) μ := by
  rfl

/-- Pointwise characterization of `SatisfiesPfaffianWaveSystem`. -/
@[simp, grind =]
theorem satisfiesPfaffianWaveSystem_iff {p k : ℕ}
    (xi : Fin k → (Fin p → ℝ) → ℝ) (tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ))
    (rMap : (Fin p → ℝ) → (Fin k → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesPfaffianWaveSystem xi tildeLam rMap E ↔
      ∀ x ∈ E, DifferentiableAt ℝ rMap x ∧
        ∀ s : Fin k, ∀ μ : Fin p, coordDeriv rMap x μ s = xi s x * tildeLam s (rMap x) μ := by
  rfl

/-- Implicit hodograph system `∑ μ, tildeLam s (rMap x) μ * x μ = psi s (rMap x)` defining the
Riemann invariant map `rMap` on `E`. -/
def SatisfiesImplicitHodographEq {p k : ℕ}
    (tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ)) (psi : Fin k → (Fin k → ℝ) → ℝ)
    (rMap : (Fin p → ℝ) → (Fin k → ℝ)) (E : Set (Fin p → ℝ)) : Prop :=
  ∀ x ∈ E, ∀ s : Fin k, ∑ μ : Fin p, tildeLam s (rMap x) μ * x μ = psi s (rMap x)

/-- Unapplied functional definition of `SatisfiesImplicitHodographEq`. -/
theorem satisfiesImplicitHodographEq_def {p k : ℕ} :
    SatisfiesImplicitHodographEq (p := p) (k := k) = fun tildeLam psi rMap E ↦
      ∀ x ∈ E, ∀ s : Fin k, ∑ μ : Fin p, tildeLam s (rMap x) μ * x μ = psi s (rMap x) := by
  rfl

/-- Pointwise characterization of `SatisfiesImplicitHodographEq`. -/
@[simp, grind =]
theorem satisfiesImplicitHodographEq_iff {p k : ℕ}
    (tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ)) (psi : Fin k → (Fin k → ℝ) → ℝ)
    (rMap : (Fin p → ℝ) → (Fin k → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesImplicitHodographEq tildeLam psi rMap E ↔
      ∀ x ∈ E, ∀ s : Fin k, ∑ μ : Fin p, tildeLam s (rMap x) μ * x μ = psi s (rMap x) := by
  rfl

/-- Along a composite state `u x = f (rMap x)`, `SatisfiesImplicitHodographEq` for `lam s ∘ f`
expresses `psi s (rMap x)` directly as the linear Riemann invariant
`riemannInvariant (lam s) x (f (rMap x))`. -/
theorem implicitHodographEq_iff_riemannInvariant_eq {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (f : (Fin k → ℝ) → (Fin q → ℝ))
    (psi : Fin k → (Fin k → ℝ) → ℝ)
    (rMap : (Fin p → ℝ) → (Fin k → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesImplicitHodographEq (fun s r ↦ lam s (f r)) psi rMap E ↔
      ∀ x ∈ E, ∀ s : Fin k, riemannInvariant (lam s) x (f (rMap x)) = psi s (rMap x) := by
  simp [satisfiesImplicitHodographEq_iff, riemannInvariant_apply]

/-- Implicit differentiation of `SatisfiesImplicitHodographEq`: when `tildeLam` and `psi` share
compatible Darboux coefficients `(a, b)` for off-diagonal partial derivatives `s ≠ ℓ` and the
diagonal denominators are nonzero on an open set `E`, `rMap` solves
`SatisfiesPfaffianWaveSystem`. -/
theorem satisfiesPfaffianWaveSystem_of_implicitHodographEq {p k : ℕ}
    {tildeLam : Fin k → (Fin k → ℝ) → (Fin p → ℝ)} {psi : Fin k → (Fin k → ℝ) → ℝ}
    {a b : Fin k → Fin k → (Fin k → ℝ) → ℝ}
    {rMap : (Fin p → ℝ) → (Fin k → ℝ)} {E : Set (Fin p → ℝ)}
    (hopen : IsOpen E) (himp : SatisfiesImplicitHodographEq tildeLam psi rMap E)
    (hr : ∀ x ∈ E, DifferentiableAt ℝ rMap x)
    (hlam_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (tildeLam s) (rMap x))
    (hpsi_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (psi s) (rMap x))
    (hlam_compat : ∀ x ∈ E, ∀ s ℓ : Fin k, s ≠ ℓ →
      coordDeriv (tildeLam s) (rMap x) ℓ =
        a s ℓ (rMap x) • tildeLam s (rMap x) + b s ℓ (rMap x) • tildeLam ℓ (rMap x))
    (hpsi_compat : ∀ x ∈ E, ∀ s ℓ : Fin k, s ≠ ℓ →
      coordDeriv (psi s) (rMap x) ℓ =
        a s ℓ (rMap x) * psi s (rMap x) + b s ℓ (rMap x) * psi ℓ (rMap x))
    (hden : ∀ x ∈ E, ∀ s : Fin k,
      coordDeriv (psi s) (rMap x) s -
        ∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) s μ * x μ ≠ 0) :
    SatisfiesPfaffianWaveSystem
      (fun s x ↦
        (coordDeriv (psi s) (rMap x) s -
          ∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) s μ * x μ)⁻¹)
      tildeLam rMap E := by
  rw [satisfiesImplicitHodographEq_iff] at himp
  rw [satisfiesPfaffianWaveSystem_iff]
  intro x hx
  refine ⟨hr x hx, fun s ν ↦ ?_⟩
  have hev : (fun y ↦ ∑ μ : Fin p, tildeLam s (rMap y) μ * y μ) =ᶠ[𝓝 x] fun y ↦ psi s (rMap y) :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ himp y hy s
  have ha_diff : ∀ μ : Fin p, DifferentiableAt ℝ (fun y ↦ tildeLam s (rMap y) μ) x := fun μ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) μ).differentiableAt.comp
      (rMap x) (hlam_diff x hx s)).comp x (hr x hx)
  have hlhs : coordDeriv (fun y ↦ ∑ μ : Fin p, tildeLam s (rMap y) μ * y μ) x ν =
      tildeLam s (rMap x) ν +
        ∑ ℓ : Fin k, coordDeriv rMap x ν ℓ *
          (∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) ℓ μ * x μ) := by
    rw [coordDeriv_sum_mul_coord ha_diff ν]
    congr 1
    have hterm : ∀ μ : Fin p, x μ * coordDeriv (fun y ↦ tildeLam s (rMap y) μ) x ν =
        ∑ ℓ : Fin k, coordDeriv rMap x ν ℓ * (coordDeriv (tildeLam s) (rMap x) ℓ μ * x μ) := by
      intro μ
      have hμ : DifferentiableAt ℝ (fun r ↦ tildeLam s r μ) (rMap x) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) μ).differentiableAt.comp
          (rMap x) (hlam_diff x hx s)
      have hcomp := coordDeriv_comp hμ (hr x hx) ν
      rw [Function.comp_def] at hcomp
      rw [hcomp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [← coordDeriv_pi_apply (hlam_diff x hx s) ℓ μ, smul_eq_mul]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (Finset.mul_sum _ _ _).symm
  have hrhs : coordDeriv (fun y ↦ psi s (rMap y)) x ν =
      ∑ ℓ : Fin k, coordDeriv rMap x ν ℓ * coordDeriv (psi s) (rMap x) ℓ := by
    have hcomp := coordDeriv_comp (hpsi_diff x hx s) (hr x hx) ν
    rw [Function.comp_def] at hcomp; simpa [smul_eq_mul] using hcomp
  have heq_deriv : coordDeriv (fun y ↦ ∑ μ : Fin p, tildeLam s (rMap y) μ * y μ) x ν =
      coordDeriv (fun y ↦ psi s (rMap y)) x ν := by
    rw [coordDeriv_apply, hev.fderiv_eq, ← coordDeriv_apply]
  rw [hlhs, hrhs] at heq_deriv
  have hoff : ∀ ℓ : Fin k, ℓ ≠ s →
      coordDeriv (psi s) (rMap x) ℓ -
        ∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) ℓ μ * x μ = 0 := by
    intro ℓ hℓs
    have hsum_ℓ : ∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) ℓ μ * x μ =
        a s ℓ (rMap x) * psi s (rMap x) + b s ℓ (rMap x) * psi ℓ (rMap x) := by
      calc
        ∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) ℓ μ * x μ
          = ∑ μ : Fin p, (a s ℓ (rMap x) * tildeLam s (rMap x) μ +
              b s ℓ (rMap x) * tildeLam ℓ (rMap x) μ) * x μ :=
            Finset.sum_congr rfl fun μ _ ↦ by
              rw [congrFun (hlam_compat x hx s ℓ hℓs.symm) μ]; simp
        _ = a s ℓ (rMap x) * (∑ μ : Fin p, tildeLam s (rMap x) μ * x μ) +
              b s ℓ (rMap x) * (∑ μ : Fin p, tildeLam ℓ (rMap x) μ * x μ) := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
        _ = _ := by rw [himp x hx s, himp x hx ℓ]
    rw [hpsi_compat x hx s ℓ hℓs.symm, hsum_ℓ, sub_self]
  set D : ℝ :=
    coordDeriv (psi s) (rMap x) s - ∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) s μ * x μ
  have hsingle : (∑ ℓ : Fin k, coordDeriv rMap x ν ℓ *
        (coordDeriv (psi s) (rMap x) ℓ -
          ∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) ℓ μ * x μ)) =
      coordDeriv rMap x ν s * D :=
    Finset.sum_eq_single s (fun ℓ _ hℓs ↦ by rw [hoff ℓ hℓs, mul_zero])
      (fun hs_abs ↦ absurd (Finset.mem_univ s) hs_abs)
  have hsub : (∑ ℓ : Fin k, coordDeriv rMap x ν ℓ *
        (coordDeriv (psi s) (rMap x) ℓ -
          ∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) ℓ μ * x μ)) =
      (∑ ℓ : Fin k, coordDeriv rMap x ν ℓ * coordDeriv (psi s) (rMap x) ℓ) -
        ∑ ℓ : Fin k, coordDeriv rMap x ν ℓ *
          (∑ μ : Fin p, coordDeriv (tildeLam s) (rMap x) ℓ μ * x μ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hdiag : D * coordDeriv rMap x ν s = tildeLam s (rMap x) ν := by linarith
  calc
    coordDeriv rMap x ν s = D⁻¹ * (D * coordDeriv rMap x ν s) := by
      rw [inv_mul_cancel_left₀ (hden x hx s)]
    _ = D⁻¹ * tildeLam s (rMap x) ν := by rw [hdiag]

/-- Without cross-derivative compatibility on `psi`, `SatisfiesImplicitHodographEq` does not imply
`SatisfiesPfaffianWaveSystem`, even for constant linearly independent wave covectors satisfying
`SatisfiesSecondOrderWaveConstraint`. -/
theorem not_satisfiesPfaffianWaveSystem_unconstrained_psi :
    let tildeLam : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun s _ ↦ Pi.single s 1
    let psi : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun r ↦ r 0 + r 1, fun r ↦ r 1]
    let rMap : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 - x 1, x 1]
    SatisfiesSecondOrderWaveConstraint tildeLam 0 0 Set.univ ∧
      SatisfiesImplicitHodographEq tildeLam psi rMap Set.univ ∧
      ¬ ∃ xi : Fin 2 → (Fin 2 → ℝ) → ℝ,
          SatisfiesPfaffianWaveSystem xi tildeLam rMap Set.univ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesSecondOrderWaveConstraint_iff]; simp
  · rw [satisfiesImplicitHodographEq_iff]
    exact fun x _ ↦ Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩
  · rintro ⟨xi, hpf⟩
    rw [satisfiesPfaffianWaveSystem_iff] at hpf
    obtain ⟨hr0, h0⟩ := hpf 0 (Set.mem_univ 0)
    have hspec := h0 0 1
    rw [show (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 by simp, mul_zero,
      coordDeriv_pi_apply hr0 1 0] at hspec
    have hsub : (fun y : Fin 2 → ℝ ↦ (![y 0 - y 1, y 1] : Fin 2 → ℝ) 0) = fun y ↦ y 0 - y 1 := by
      ext y; simp
    have hd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 - y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    rw [hsub, coordDeriv_of_hasFDerivAt hd 1] at hspec
    simp at hspec

/-- Composing a holonomic parametrization `f` with a solution `rMap` of
`SatisfiesPfaffianWaveSystem` yields `HasWaveTangentDecomposition` for `u x = f (rMap x)`. -/
theorem hasWaveTangentDecomposition_of_characteristics {p q k : ℕ}
    {xi : Fin k → (Fin p → ℝ) → ℝ} {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {f : (Fin k → ℝ) → (Fin q → ℝ)} {U : Set (Fin k → ℝ)}
    {rMap : (Fin p → ℝ) → (Fin k → ℝ)} {E : Set (Fin p → ℝ)}
    (hhol : SatisfiesHolonomicParametrization gamma f U)
    (hpf : SatisfiesPfaffianWaveSystem xi (fun s r ↦ lam s (f r)) rMap E)
    (hrU : ∀ x ∈ E, rMap x ∈ U) :
    HasWaveTangentDecomposition xi lam gamma (fun x ↦ f (rMap x)) E := by
  rw [satisfiesHolonomicParametrization_iff] at hhol
  rw [satisfiesPfaffianWaveSystem_iff] at hpf
  rw [hasWaveTangentDecomposition_iff]
  intro x hx
  obtain ⟨hr, hpf_x⟩ := hpf x hx
  obtain ⟨hf, hhol_x⟩ := hhol (rMap x) (hrU x hx)
  refine ⟨hf.comp x hr, fun μ ↦ ?_⟩
  have hcomp := coordDeriv_comp hf hr μ
  rw [Function.comp_def] at hcomp; rw [hcomp]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hpf_x s μ, hhol_x s]

/-- Full synthesis of the generalized method of characteristics: if `(lam, gamma)` satisfies
`SatisfiesWaveRelation` on `B`, `f` is a holonomic parametrization on `U` mapping `U` into `B`,
and `rMap` solves `SatisfiesPfaffianWaveSystem` on `E` with values in `U`, then
`u x = f (rMap x)` solves `SatisfiesHydrodynamicSystem A (fun x ↦ f (rMap x)) E`. -/
theorem satisfiesHydrodynamicSystem_of_characteristics {p q k : ℕ}
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {xi : Fin k → (Fin p → ℝ) → ℝ} {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {B : Set (Fin q → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)} {U : Set (Fin k → ℝ)}
    {rMap : (Fin p → ℝ) → (Fin k → ℝ)} {E : Set (Fin p → ℝ)}
    (hw : SatisfiesWaveRelation A lam gamma B)
    (hhol : SatisfiesHolonomicParametrization gamma f U)
    (hpf : SatisfiesPfaffianWaveSystem xi (fun s r ↦ lam s (f r)) rMap E)
    (hrU : ∀ x ∈ E, rMap x ∈ U) (hfB : ∀ r ∈ U, f r ∈ B) :
    SatisfiesHydrodynamicSystem A (fun x ↦ f (rMap x)) E :=
  satisfiesHydrodynamicSystem_of_waveTangentDecomposition hw
    (fun x hx ↦ hfB (rMap x) (hrU x hx))
    (hasWaveTangentDecomposition_of_characteristics hhol hpf hrU)

/-- End-to-end Riemann `k`-wave construction from the implicit hodograph equations: combining
`SatisfiesWaveRelation`, `SatisfiesHolonomicParametrization`, and compatible
`SatisfiesImplicitHodographEq` on an open spatial domain `E` produces a solution
`u x = f (rMap x)` of `SatisfiesHydrodynamicSystem`. -/
theorem satisfiesHydrodynamicSystem_of_implicitHodographCharacteristics {p q k : ℕ}
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {B : Set (Fin q → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)} {U : Set (Fin k → ℝ)}
    {psi : Fin k → (Fin k → ℝ) → ℝ} {a b : Fin k → Fin k → (Fin k → ℝ) → ℝ}
    {rMap : (Fin p → ℝ) → (Fin k → ℝ)} {E : Set (Fin p → ℝ)}
    (hopen : IsOpen E) (hw : SatisfiesWaveRelation A lam gamma B)
    (hhol : SatisfiesHolonomicParametrization gamma f U)
    (hrU : ∀ x ∈ E, rMap x ∈ U) (hfB : ∀ r ∈ U, f r ∈ B)
    (himp : SatisfiesImplicitHodographEq (fun s r ↦ lam s (f r)) psi rMap E)
    (hr : ∀ x ∈ E, DifferentiableAt ℝ rMap x)
    (hlam_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (f (rMap x)))
    (hpsi_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (psi s) (rMap x))
    (hlam_compat : ∀ x ∈ E, ∀ s ℓ : Fin k, s ≠ ℓ →
      coordDeriv (fun r ↦ lam s (f r)) (rMap x) ℓ =
        a s ℓ (rMap x) • lam s (f (rMap x)) + b s ℓ (rMap x) • lam ℓ (f (rMap x)))
    (hpsi_compat : ∀ x ∈ E, ∀ s ℓ : Fin k, s ≠ ℓ →
      coordDeriv (psi s) (rMap x) ℓ =
        a s ℓ (rMap x) * psi s (rMap x) + b s ℓ (rMap x) * psi ℓ (rMap x))
    (hden : ∀ x ∈ E, ∀ s : Fin k,
      coordDeriv (psi s) (rMap x) s -
        ∑ μ : Fin p, coordDeriv (fun r ↦ lam s (f r)) (rMap x) s μ * x μ ≠ 0) :
    SatisfiesHydrodynamicSystem A (fun x ↦ f (rMap x)) E := by
  have htilde_diff : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (fun r ↦ lam s (f r)) (rMap x) := by
    rw [satisfiesHolonomicParametrization_iff] at hhol
    exact fun x hx s ↦ (hlam_diff x hx s).comp (rMap x) (hhol (rMap x) (hrU x hx)).1
  exact satisfiesHydrodynamicSystem_of_characteristics hw hhol
    (satisfiesPfaffianWaveSystem_of_implicitHodographEq hopen himp hr htilde_diff hpsi_diff
      hlam_compat hpsi_compat hden)
    hrU hfB

end Papers.arxiv_2108_04767
