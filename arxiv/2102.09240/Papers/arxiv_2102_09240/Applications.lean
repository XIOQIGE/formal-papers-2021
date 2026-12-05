/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Pigazzini, Cenap Ozel, Patrick
   Linker, Saeid Jafari, "On PNDP-manifold", arXiv:2102.09240, https://arxiv.org/abs/2102.09240,
   DOI: https://doi.org/10.33786/pjaa.2021.v08i01(i).011. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2102_09240.PNDPManifold
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Ricci-Flat Warping Constancy and Wormhole / Black-Hole Embedding Profiles

Formalization of the Section 4 calculations of `arXiv:2102.09240` (*On PNDP-manifold*, equations
`(5)`–`(10)`):
- vanishing of the gradient `∇f = 0` (`|∇f|² = 0`) and constancy of the warping function
  `f(x, y) = f₁(x) + f₂(y)` (as well as `f₁` and `f₂` individually) in the Ricci-flat (`R' = 0`,
  `lam = 0`) PNDP scalar systems `(1*)` and `(1**)`;
- the Morris–Thorne radial metric factor `1 + ξ'(r)² = (1 - b(r)/r)⁻¹` for shape function
  `b(r) = r ξ'(r)² / (1 + ξ'(r)²)`, its `(2+1)`-Minkowski specialization (`Φ(r) = 0`, `ξ'(r) = 0`),
  the throat bound `b(r) < r` (`r > 0`), and the throat limit `b(r) → r₀ ↔ |ξ'(r)| → ∞` as
  `r → r₀⁺`;
- the equivalence between the geometric flare-out inequality `b'(r) < b(r) / r` and
  `ξ'(r) ξ''(r) < 0` (negative energy density `ρ(r) < 0`);
- the Schwarzschild embedding profile `ξ(r) = 4M / √(2M / (r - 2M))` (`b(r) = 2M` for `r > 2M`,
  throat behavior at `r₀ = 2M`) and the repaired Schwarzschild redshift
  `Φ(r) = (1 / 2) log(1 - 2M / r)` (`exp(2 Φ(r)) = 1 - 2M / r > 0` for `r > 2M`);
- the `(4, -3)` graphene wormhole virtual dimension (`4 - 3 = 1` spatial, `1 + 1 = 2` spacetime).

## Main declarations

* `Papers.arxiv_2102_09240.sq_grad_eq_zero_of_ricciFlat_scalarSystem`,
  `Papers.arxiv_2102_09240.warping_const_of_ricciFlat_scalarSystem`,
  `Papers.arxiv_2102_09240.warping_const_of_ricciFlat_scalarSystem_finrank_ne_one`: gradient
  vanishing and full constancy of `f₁ + f₂`, `f₁`, and `f₂` when `R' = 0` and `lam = 0`.
* `Papers.arxiv_2102_09240.inducedRadialFactor`, `Papers.arxiv_2102_09240.morrisThorneShape`,
  `Papers.arxiv_2102_09240.wormholeEnergyDensity`,
  `Papers.arxiv_2102_09240.minkowski_specialization_of_radial_metric`: radial metric coefficients
  and `(2+1)`-Minkowski specialization `(7)`–`(8)`.
* `Papers.arxiv_2102_09240.morrisThorneShape_lt_self`,
  `Papers.arxiv_2102_09240.tendsto_morrisThorneShape_iff_tendsto_abs_deriv`,
  `Papers.arxiv_2102_09240.deriv_morrisThorneShape_lt_div_iff`,
  `Papers.arxiv_2102_09240.wormholeEnergyDensity_lt_zero_iff`: throat limit `(*)` and flare-out
  equivalence `(**)`.
* `Papers.arxiv_2102_09240.schwarzschildProfile`,
  `Papers.arxiv_2102_09240.morrisThorneShape_schwarzschildProfile`,
  `Papers.arxiv_2102_09240.schwarzschildProfile_throat`,
  `Papers.arxiv_2102_09240.schwarzschildRedshift`,
  `Papers.arxiv_2102_09240.exp_two_mul_schwarzschildRedshift`: Schwarzschild radial embedding and
  repaired redshift function.
* `Papers.arxiv_2102_09240.grapheneWormhole_virtualDim`: `(4, -3)` graphene wormhole virtual
  dimension computation (`(9)`–`(10)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_09240

open Bundle CovariantDerivative FiberBundle Filter Manifold TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

section RicciFlatConstancy

/-- Section 4 (line 456): in the positive-virtual-dimension PNDP scalar system `(1*)` with
`R' = 0`, `lam = 0`, and `n' = dim B' ≥ 2`, the first equation `R' f - Δ' f' n' = n' f lam`
forces `Δ' f' = 0`, and the fifth equation `f Δ' f' + (n' - 1) |∇f|² + lam f² = 0` forces
`|∇f|² = 0` (hence `∇f = 0`). -/
theorem sq_grad_eq_zero_of_ricciFlat_scalarSystem
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {F : DerivedFlatFiber} {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hn' : 2 ≤ Module.finrank ℝ E₁)
    (hR' : ∀ x : M₁, (leviCivitaConnection I₁ M₁).scalarCurvature x = 0)
    (hsys : IsPNDPScalarPositiveDimSystem I₁ I₂ M₁ M₂ F f₁ f₂ 0) :
    ∀ p : M₁ × M₂,
      ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 = 0 ∧
      mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p = 0 := by
  rw [isPNDPScalarPositiveDimSystem_iff] at hsys
  rcases hsys with ⟨h1, _, _, _, h5⟩
  have hn'_ne : (Module.finrank ℝ E₁ : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Module.finrank ℝ E₁ ≠ 0)
  have hn'_sub_ne : (Module.finrank ℝ E₁ : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E₁ : ℝ) := by exact_mod_cast hn'
    linarith
  intro p
  have hp1 := h1 p
  rw [hR' p.1] at hp1
  have hlap : laplaceBeltrami I₁ f₁ p.1 = 0 := by
    have hmul : laplaceBeltrami I₁ f₁ p.1 * (Module.finrank ℝ E₁ : ℝ) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hn'_ne
  have hp5 := h5 p
  rw [hlap] at hp5
  have hmul5 :
      ((Module.finrank ℝ E₁ : ℝ) - 1) *
        ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 = 0 := by
    linarith
  have hsq : ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hmul5).resolve_left hn'_sub_ne
  refine ⟨hsq, ?_⟩
  have hnorm : ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ = 0 :=
    sq_eq_zero_iff.mp hsq
  exact norm_eq_zero.mp hnorm

private lemma const_components_of_mgradient_add_eq_zero
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [ConnectedSpace M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [ConnectedSpace M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : MDifferentiable I₁ 𝓘(ℝ) f₁) (hf₂ : MDifferentiable I₂ 𝓘(ℝ) f₂)
    (hgrad : ∀ p : M₁ × M₂,
      mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p = 0) :
    (∃ c : ℝ, ∀ p : M₁ × M₂, f₁ p.1 + f₂ p.2 = c) ∧
    (∃ c₁ : ℝ, ∀ x : M₁, f₁ x = c₁) ∧
    (∃ c₂ : ℝ, ∀ y : M₂, f₂ y = c₂) := by
  let _ : IsManifold (I₁.prod I₂) 1 (M₁ × M₂) := .of_le (n := ∞) (by simp)
  let g : M₁ × M₂ → ℝ := fun q ↦ f₁ q.1 + f₂ q.2
  have hg : MDifferentiable (I₁.prod I₂) 𝓘(ℝ) g :=
    (hf₁.comp mdifferentiable_fst).add (hf₂.comp mdifferentiable_snd)
  have hmf : ∀ z : M₁ × M₂, mfderiv (I₁.prod I₂) 𝓘(ℝ) g z = 0 := fun z ↦ by
    ext w
    apply (NormedSpace.fromTangentSpace (g z)).injective
    exact ContinuousLinearMap.ext_iff.mp (mgradient_eq_zero_iff.mp (hgrad z)) w
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M₁)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty M₂)
  have hc : ∀ p : M₁ × M₂, g p = g (x₀, y₀) := fun p ↦ hg.apply_eq_of_mfderiv_eq_zero hmf p (x₀, y₀)
  refine ⟨⟨g (x₀, y₀), hc⟩, ⟨g (x₀, y₀) - f₂ y₀, fun x ↦ ?_⟩, ⟨g (x₀, y₀) - f₁ x₀, fun y ↦ ?_⟩⟩
  · linarith [hc (x, y₀)]
  · linarith [hc (x₀, y)]

/-- Section 4 (line 456): over connected base factors `M₁` and `M₂`, vanishing of the gradient in
the Ricci-flat (`R' = 0`, `lam = 0`, `n' ≥ 2`) PNDP scalar system `(1*)` forces `f₁ + f₂`, `f₁`,
and `f₂` to be constant. -/
theorem warping_const_of_ricciFlat_scalarSystem
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
    [ConnectedSpace M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    [ConnectedSpace M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {F : DerivedFlatFiber} {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : MDifferentiable I₁ 𝓘(ℝ) f₁) (hf₂ : MDifferentiable I₂ 𝓘(ℝ) f₂)
    (hn' : 2 ≤ Module.finrank ℝ E₁)
    (hR' : ∀ x : M₁, (leviCivitaConnection I₁ M₁).scalarCurvature x = 0)
    (hsys : IsPNDPScalarPositiveDimSystem I₁ I₂ M₁ M₂ F f₁ f₂ 0) :
    (∃ c : ℝ, ∀ p : M₁ × M₂, f₁ p.1 + f₂ p.2 = c) ∧
    (∃ c₁ : ℝ, ∀ x : M₁, f₁ x = c₁) ∧
    (∃ c₂ : ℝ, ∀ y : M₂, f₂ y = c₂) :=
  const_components_of_mgradient_add_eq_zero hf₁ hf₂
    (fun p ↦ (sq_grad_eq_zero_of_ricciFlat_scalarSystem hn' hR' hsys p).2)

/-- Section 4 (line 456) and `Example 2`: in the general PNDP scalar system `(1**)` with
`R' = 0`, `lam = 0`, `F.baseDim ≠ 0`, and `F.baseDim ≠ 1` over connected base factors `M₁` and
`M₂`, `f₁ + f₂`, `f₁`, and `f₂` are constant (covering cases such as `d = 3, n' = 1`). -/
theorem warping_const_of_ricciFlat_scalarSystem_finrank_ne_one
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
    [ConnectedSpace M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    [ConnectedSpace M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {F : DerivedFlatFiber} {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : MDifferentiable I₁ 𝓘(ℝ) f₁) (hf₂ : MDifferentiable I₂ 𝓘(ℝ) f₂)
    (hd₀ : F.baseDim ≠ 0) (hd₁ : F.baseDim ≠ 1)
    (hR' : ∀ x : M₁, (leviCivitaConnection I₁ M₁).scalarCurvature x = 0)
    (hsys : IsPNDPScalarSystem I₁ I₂ M₁ M₂ F f₁ f₂ 0) :
    (∃ c : ℝ, ∀ p : M₁ × M₂, f₁ p.1 + f₂ p.2 = c) ∧
    (∃ c₁ : ℝ, ∀ x : M₁, f₁ x = c₁) ∧
    (∃ c₂ : ℝ, ∀ y : M₂, f₂ y = c₂) := by
  rw [isPNDPScalarSystem_iff] at hsys
  rcases hsys with ⟨h1, _, _, _, h5⟩
  have hd₀' : (F.baseDim : ℝ) ≠ 0 := by exact_mod_cast hd₀
  have hd₁' : (F.baseDim : ℝ) - 1 ≠ 0 := by
    intro h
    apply hd₁
    exact_mod_cast sub_eq_zero.mp h
  have hgrad : ∀ p : M₁ × M₂,
      mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p = 0 := by
    intro p
    have hp1 := h1 p
    rw [hR' p.1] at hp1
    have hlap : laplaceBeltrami I₁ f₁ p.1 = 0 := by
      have hmul : laplaceBeltrami I₁ f₁ p.1 * (F.baseDim : ℝ) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hd₀'
    have hp5 := h5 p
    rw [hlap] at hp5
    have hmul5 :
        ((F.baseDim : ℝ) - 1) *
          ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 = 0 := by
      linarith
    have hsq :
        ‖mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hmul5).resolve_left hd₁'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact const_components_of_mgradient_add_eq_zero hf₁ hf₂ hgrad

end RicciFlatConstancy

section MorrisThorneWormhole

/-- Induced radial metric coefficient `1 + ξ'(r)²` in equation `(7)` of `arXiv:2102.09240`. -/
def inducedRadialFactor (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 + (deriv ξ r) ^ 2

/-- Unfolding of `inducedRadialFactor`. -/
theorem inducedRadialFactor_def (ξ : ℝ → ℝ) (r : ℝ) :
    inducedRadialFactor ξ r = 1 + (deriv ξ r) ^ 2 := by
  rw [inducedRadialFactor]

/-- Morris–Thorne wormhole shape function `b(r) = r ξ'(r)² / (1 + ξ'(r)²)` in equation `(8)` of
`arXiv:2102.09240`. -/
def morrisThorneShape (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * ((deriv ξ r) ^ 2 / (1 + (deriv ξ r) ^ 2))

/-- Unfolding of `morrisThorneShape`. -/
theorem morrisThorneShape_def (ξ : ℝ → ℝ) (r : ℝ) :
    morrisThorneShape ξ r = r * ((deriv ξ r) ^ 2 / (1 + (deriv ξ r) ^ 2)) := by
  rw [morrisThorneShape]

/-- Energy density `ρ(r) = ξ'(r) ξ''(r) / (r (1 + ξ'(r)²)²)` from Section 4 (line 474). -/
def wormholeEnergyDensity (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (deriv ξ r * deriv (deriv ξ) r) / (r * (1 + (deriv ξ r) ^ 2) ^ 2)

/-- Unfolding of `wormholeEnergyDensity`. -/
theorem wormholeEnergyDensity_def (ξ : ℝ → ℝ) (r : ℝ) :
    wormholeEnergyDensity ξ r =
      (deriv ξ r * deriv (deriv ξ) r) / (r * (1 + (deriv ξ r) ^ 2) ^ 2) := by
  rw [wormholeEnergyDensity]

/-- Specialization of `(7)` to `(2+1)`-Minkowski spacetime (Section 4, line 474): when
`r > 0`, `Φ(r) = 0`, and `ξ'(r) = 0`, `-exp(2 Φ(r)) = -1`, `1 + ξ'(r)² = 1`, `b(r) = 0`, and
`ρ(r) = 0`. -/
theorem minkowski_specialization_of_radial_metric {Φ ξ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hΦ : Φ r = 0) (hξ : deriv ξ r = 0) :
    -Real.exp (2 * Φ r) = -1 ∧
    inducedRadialFactor ξ r = 1 ∧
    morrisThorneShape ξ r = 0 ∧
    wormholeEnergyDensity ξ r = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hΦ]
  · simp [inducedRadialFactor_def, hξ]
  · simp [morrisThorneShape_def, hξ]
  · rw [wormholeEnergyDensity_def]
    have hden : r * (1 + (deriv ξ r) ^ 2) ^ 2 ≠ 0 := by positivity
    exact (div_eq_iff hden).mpr (by simp [hξ])

/-- Strict throat bound for finite derivative: for `r > 0`, `b(r) < r` (so `b(r₀) = r₀` cannot
occur at a finite derivative `ξ'(r₀)`). -/
theorem morrisThorneShape_lt_self (ξ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    morrisThorneShape ξ r < r := by
  rw [morrisThorneShape_def]
  have hden : 0 < 1 + (deriv ξ r) ^ 2 := by positivity
  have hfrac : (deriv ξ r) ^ 2 / (1 + (deriv ξ r) ^ 2) < 1 :=
    (div_lt_one hden).mpr (by linarith)
  exact mul_lt_of_lt_one_right hr hfrac

/-- Throat condition `(*)` in Section 4 (line 481): for `r₀ > 0`, `b(r) → r₀` as `r → r₀⁺` if
and only if `|ξ'(r)| → ∞` as `r → r₀⁺`. -/
theorem tendsto_morrisThorneShape_iff_tendsto_abs_deriv (ξ : ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (morrisThorneShape ξ) (𝓝[>] r₀) (𝓝 r₀) ↔
      Tendsto (fun r ↦ |deriv ξ r|) (𝓝[>] r₀) atTop := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] r₀) (𝓝 r₀) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · intro hb
    have hsub_nhds : Tendsto (fun r ↦ r - morrisThorneShape ξ r) (𝓝[>] r₀) (𝓝 0) := by
      simpa only [sub_self] using hid.sub hb
    have hsub_pos : ∀ᶠ r in 𝓝[>] r₀, 0 < r - morrisThorneShape ξ r := by
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      exact sub_pos.mpr (morrisThorneShape_lt_self ξ (hr₀.trans hr))
    have hsub_gt : Tendsto (fun r ↦ r - morrisThorneShape ξ r) (𝓝[>] r₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub_nhds, hsub_pos⟩
    have hinv : Tendsto (fun r ↦ (r - morrisThorneShape ξ r)⁻¹) (𝓝[>] r₀) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub_gt
    have hmul : Tendsto (fun r ↦ r * (r - morrisThorneShape ξ r)⁻¹) (𝓝[>] r₀) atTop :=
      hid.pos_mul_atTop hr₀ hinv
    have h1d : Tendsto (fun r ↦ 1 + (deriv ξ r) ^ 2) (𝓝[>] r₀) atTop := by
      refine hmul.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      have hr_ne : r ≠ 0 := (hr₀.trans hr).ne'
      have hden : 1 + (deriv ξ r) ^ 2 ≠ 0 := by positivity
      rw [morrisThorneShape_def]
      field_simp
      ring
    have hsq : Tendsto (fun r ↦ (deriv ξ r) ^ 2) (𝓝[>] r₀) atTop := by
      have h := tendsto_atTop_add_const_right (𝓝[>] r₀) (-1 : ℝ) h1d
      exact h.congr (fun r ↦ by ring)
    have habs : Tendsto (fun r ↦ Real.sqrt ((deriv ξ r) ^ 2)) (𝓝[>] r₀) atTop :=
      Real.tendsto_sqrt_atTop.comp hsq
    simpa only [Real.sqrt_sq_eq_abs] using habs
  · intro habs
    have hsq : Tendsto (fun r ↦ (deriv ξ r) ^ 2) (𝓝[>] r₀) atTop := by
      have h := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp habs
      simpa only [Function.comp_def, sq_abs] using h
    have h1d : Tendsto (fun r ↦ 1 + (deriv ξ r) ^ 2) (𝓝[>] r₀) atTop :=
      tendsto_const_nhds.add_atTop hsq
    have hinv : Tendsto (fun r ↦ (1 + (deriv ξ r) ^ 2)⁻¹) (𝓝[>] r₀) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1d
    have hmul : Tendsto (fun r ↦ r * (1 + (deriv ξ r) ^ 2)⁻¹) (𝓝[>] r₀) (𝓝 0) := by
      simpa only [mul_zero] using hid.mul hinv
    have hsub : Tendsto (fun r ↦ r - r * (1 + (deriv ξ r) ^ 2)⁻¹) (𝓝[>] r₀) (𝓝 r₀) := by
      simpa only [sub_zero] using hid.sub hmul
    refine hsub.congr (fun r ↦ ?_)
    have hden : 1 + (deriv ξ r) ^ 2 ≠ 0 := by positivity
    rw [morrisThorneShape_def]
    field_simp
    ring

/-- Comparison between `(7)` and `(8)`: for `r ≠ 0`, `1 - b(r) / r = (1 + ξ'(r)²)⁻¹`. -/
theorem one_sub_morrisThorneShape_div (ξ : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    1 - morrisThorneShape ξ r / r = (inducedRadialFactor ξ r)⁻¹ := by
  have hden : 1 + (deriv ξ r) ^ 2 ≠ 0 := by positivity
  simp only [morrisThorneShape_def, inducedRadialFactor_def]
  field_simp
  ring

/-- Comparison between `(7)` and `(8)`: for `r ≠ 0`, the Morris–Thorne radial coefficient
`(1 - b(r) / r)⁻¹` equals `1 + ξ'(r)²`. -/
theorem inv_one_sub_morrisThorneShape_div (ξ : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    (1 - morrisThorneShape ξ r / r)⁻¹ = inducedRadialFactor ξ r := by
  rw [one_sub_morrisThorneShape_div ξ hr, inv_inv]

/-- Explicit derivative of the Morris–Thorne shape function `b(r) = r ξ'(r)² / (1 + ξ'(r)²)`:
for `r ≠ 0` and twice-differentiable `ξ`,
`b'(r) = b(r) / r + 2 r ξ'(r) ξ''(r) / (1 + ξ'(r)²)²`. -/
theorem deriv_morrisThorneShape {ξ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hξ₂ : DifferentiableAt ℝ (deriv ξ) r) :
    deriv (morrisThorneShape ξ) r =
      morrisThorneShape ξ r / r +
        2 * r * (deriv ξ r * deriv (deriv ξ) r) / (1 + (deriv ξ r) ^ 2) ^ 2 := by
  have hden : 1 + (deriv ξ r) ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t ↦ (deriv ξ t) ^ 2) (2 * deriv ξ r * deriv (deriv ξ) r) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hξ₂.hasDerivAt.fun_pow 2
  have hden_deriv :
      HasDerivAt (fun t ↦ 1 + (deriv ξ t) ^ 2) (2 * deriv ξ r * deriv (deriv ξ) r) r := by
    simpa only [zero_add] using (hasDerivAt_const r (1 : ℝ)).fun_add hsq
  have hquot :
      HasDerivAt (fun t ↦ (deriv ξ t) ^ 2 / (1 + (deriv ξ t) ^ 2))
        (((2 * deriv ξ r * deriv (deriv ξ) r) * (1 + (deriv ξ r) ^ 2) -
            (deriv ξ r) ^ 2 * (2 * deriv ξ r * deriv (deriv ξ) r)) /
          (1 + (deriv ξ r) ^ 2) ^ 2) r :=
    hsq.fun_div hden_deriv hden
  have hb :
      HasDerivAt (morrisThorneShape ξ)
        (1 * ((deriv ξ r) ^ 2 / (1 + (deriv ξ r) ^ 2)) +
          r * (((2 * deriv ξ r * deriv (deriv ξ) r) * (1 + (deriv ξ r) ^ 2) -
              (deriv ξ r) ^ 2 * (2 * deriv ξ r * deriv (deriv ξ) r)) /
            (1 + (deriv ξ r) ^ 2) ^ 2)) r :=
    (hasDerivAt_id r).fun_mul hquot
  rw [hb.deriv, morrisThorneShape_def]
  field_simp
  ring

/-- Morris–Thorne flare-out equivalence (`(**)` in Section 4, line 481): for `r > 0` and
twice-differentiable `ξ`, `b'(r) < b(r) / r` holds if and only if `ξ'(r) ξ''(r) < 0`. -/
theorem deriv_morrisThorneShape_lt_div_iff {ξ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hξ₂ : DifferentiableAt ℝ (deriv ξ) r) :
    deriv (morrisThorneShape ξ) r < morrisThorneShape ξ r / r ↔
      deriv ξ r * deriv (deriv ξ) r < 0 := by
  rw [deriv_morrisThorneShape hr.ne' hξ₂]
  have hden : 0 < (1 + (deriv ξ r) ^ 2) ^ 2 := by positivity
  constructor
  · intro hlt
    have hneg : 2 * r * (deriv ξ r * deriv (deriv ξ) r) / (1 + (deriv ξ r) ^ 2) ^ 2 < 0 := by
      linarith
    have hnum : 2 * r * (deriv ξ r * deriv (deriv ξ) r) < 0 := by
      simpa using (div_lt_iff₀ hden).mp hneg
    nlinarith
  · intro hprod
    have hnum : 2 * r * (deriv ξ r * deriv (deriv ξ) r) < 0 := by nlinarith
    have hneg : 2 * r * (deriv ξ r * deriv (deriv ξ) r) / (1 + (deriv ξ r) ^ 2) ^ 2 < 0 :=
      div_neg_of_neg_of_pos hnum hden
    linarith

/-- Flare-out sign equivalence with the energy density `ρ(r)` (Section 4, lines 474 and 481):
for `r > 0`, `ρ(r) < 0 ↔ ξ'(r) ξ''(r) < 0`. -/
theorem wormholeEnergyDensity_lt_zero_iff (ξ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    wormholeEnergyDensity ξ r < 0 ↔ deriv ξ r * deriv (deriv ξ) r < 0 := by
  rw [wormholeEnergyDensity_def]
  have hden : 0 < r * (1 + (deriv ξ r) ^ 2) ^ 2 := by positivity
  rw [div_lt_iff₀ hden, zero_mul]

end MorrisThorneWormhole

section SchwarzschildSpecialization

/-- Schwarzschild embedding profile `ξ(r) = 4M / √(2M / (r - 2M))` from Section 4 (line 485). -/
def schwarzschildProfile (M r : ℝ) : ℝ :=
  4 * M / Real.sqrt (2 * M / (r - 2 * M))

/-- Unfolding of `schwarzschildProfile`. -/
theorem schwarzschildProfile_def (M r : ℝ) :
    schwarzschildProfile M r = 4 * M / Real.sqrt (2 * M / (r - 2 * M)) := by
  rw [schwarzschildProfile]

/-- For `M > 0` and `r > 2M`, `schwarzschildProfile M` has derivative `√(2M / (r - 2M))`. -/
theorem hasDerivAt_schwarzschildProfile {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (schwarzschildProfile M) (Real.sqrt (2 * M / (r - 2 * M))) r := by
  have hsub : 0 < r - 2 * M := sub_pos.mpr hr
  have hsub_ne : r - 2 * M ≠ 0 := hsub.ne'
  have harg_pos : 0 < 2 * M / (r - 2 * M) := div_pos (by linarith) hsub
  have harg_ne : 2 * M / (r - 2 * M) ≠ 0 := harg_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt (2 * M / (r - 2 * M)) := Real.sqrt_pos.mpr harg_pos
  have hsqrt_ne : Real.sqrt (2 * M / (r - 2 * M)) ≠ 0 := hsqrt_pos.ne'
  have h1 : HasDerivAt (fun t ↦ t - 2 * M) 1 r := by
    simpa using (hasDerivAt_id r).sub_const (2 * M)
  have h2 : HasDerivAt (fun t ↦ 2 * M / (t - 2 * M))
      ((0 * (r - 2 * M) - 2 * M * 1) / (r - 2 * M) ^ 2) r :=
    (hasDerivAt_const r (2 * M)).fun_div h1 hsub_ne
  have h3 : HasDerivAt (fun t ↦ Real.sqrt (2 * M / (t - 2 * M)))
      (((0 * (r - 2 * M) - 2 * M * 1) / (r - 2 * M) ^ 2) /
        (2 * Real.sqrt (2 * M / (r - 2 * M)))) r :=
    h2.sqrt harg_ne
  have h4 : HasDerivAt (schwarzschildProfile M)
      ((0 * Real.sqrt (2 * M / (r - 2 * M)) -
          4 * M * (((0 * (r - 2 * M) - 2 * M * 1) / (r - 2 * M) ^ 2) /
            (2 * Real.sqrt (2 * M / (r - 2 * M))))) /
        Real.sqrt (2 * M / (r - 2 * M)) ^ 2) r :=
    (hasDerivAt_const r (4 * M)).fun_div h3 hsqrt_ne
  convert h4 using 1
  have hsq_eq : Real.sqrt (2 * M / (r - 2 * M)) ^ 2 = 2 * M / (r - 2 * M) :=
    Real.sq_sqrt harg_pos.le
  calc
    Real.sqrt (2 * M / (r - 2 * M))
      = Real.sqrt (2 * M / (r - 2 * M)) ^ 2 / Real.sqrt (2 * M / (r - 2 * M)) := by
        field_simp
    _ = (2 * M / (r - 2 * M)) / Real.sqrt (2 * M / (r - 2 * M)) := by rw [hsq_eq]
    _ = (0 * Real.sqrt (2 * M / (r - 2 * M)) -
          4 * M * (((0 * (r - 2 * M) - 2 * M * 1) / (r - 2 * M) ^ 2) /
            (2 * Real.sqrt (2 * M / (r - 2 * M))))) /
          Real.sqrt (2 * M / (r - 2 * M)) ^ 2 := by
        rw [hsq_eq]
        field_simp
        ring

/-- For `M > 0` and `r > 2M`, the Schwarzschild embedding profile produces constant shape
function `b(r) = 2M` (Section 4, line 485). -/
theorem morrisThorneShape_schwarzschildProfile {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    morrisThorneShape (schwarzschildProfile M) r = 2 * M := by
  have hsub : 0 < r - 2 * M := sub_pos.mpr hr
  have harg_pos : 0 < 2 * M / (r - 2 * M) := div_pos (by linarith) hsub
  have hd : deriv (schwarzschildProfile M) r = Real.sqrt (2 * M / (r - 2 * M)) :=
    (hasDerivAt_schwarzschildProfile hM hr).deriv
  rw [morrisThorneShape_def, hd, Real.sq_sqrt harg_pos.le]
  have hr_pos : 0 < r := by linarith
  field_simp
  ring

/-- Throat behavior of `schwarzschildProfile M` at `r₀ = 2M` (`M > 0`, Section 4, lines 481–485):
`ξ(r) → 0` and `ξ'(r) → ∞` as `r → 2M⁺`. -/
theorem schwarzschildProfile_throat {M : ℝ} (hM : 0 < M) :
    Tendsto (schwarzschildProfile M) (𝓝[>] (2 * M)) (𝓝 0) ∧
    Tendsto (fun r ↦ deriv (schwarzschildProfile M) r) (𝓝[>] (2 * M)) atTop := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (2 * M)) (𝓝 (2 * M)) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hsub_nhds : Tendsto (fun r : ℝ ↦ r - 2 * M) (𝓝[>] (2 * M)) (𝓝 0) := by
    simpa only [sub_self] using hid.sub_const (2 * M)
  have hsub_pos : ∀ᶠ r in 𝓝[>] (2 * M), 0 < r - 2 * M := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact sub_pos.mpr hr
  have hsub_gt : Tendsto (fun r : ℝ ↦ r - 2 * M) (𝓝[>] (2 * M)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub_nhds, hsub_pos⟩
  have hinv : Tendsto (fun r : ℝ ↦ (r - 2 * M)⁻¹) (𝓝[>] (2 * M)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_gt
  have hquot : Tendsto (fun r : ℝ ↦ 2 * M / (r - 2 * M)) (𝓝[>] (2 * M)) atTop := by
    have h := hinv.const_mul_atTop (by linarith : 0 < 2 * M)
    simpa only [div_eq_mul_inv] using h
  have hsqrt : Tendsto (fun r : ℝ ↦ Real.sqrt (2 * M / (r - 2 * M))) (𝓝[>] (2 * M)) atTop :=
    Real.tendsto_sqrt_atTop.comp hquot
  have hlim : Tendsto (schwarzschildProfile M) (𝓝[>] (2 * M)) (𝓝 0) := by
    have hinv_sqrt :
        Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * M / (r - 2 * M)))⁻¹) (𝓝[>] (2 * M)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    have hmul :
        Tendsto (fun r : ℝ ↦ 4 * M * (Real.sqrt (2 * M / (r - 2 * M)))⁻¹)
          (𝓝[>] (2 * M)) (𝓝 0) := by
      simpa only [mul_zero] using hinv_sqrt.const_mul (4 * M)
    exact hmul.congr (fun r ↦ by simp only [schwarzschildProfile_def, div_eq_mul_inv])
  have hderiv : Tendsto (fun r ↦ deriv (schwarzschildProfile M) r) (𝓝[>] (2 * M)) atTop := by
    refine hsqrt.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact (hasDerivAt_schwarzschildProfile hM hr).deriv.symm
  exact ⟨hlim, hderiv⟩

/-- Repaired Schwarzschild redshift function `Φ(r) = (1 / 2) log(1 - 2M / r)` for `r > 2M > 0`
(repairing `main.tex` line 485, where `log(2M / r - 1)` has negative argument for `r > 2M`). -/
def schwarzschildRedshift (M r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 - 2 * M / r)

/-- Unfolding of `schwarzschildRedshift`. -/
theorem schwarzschildRedshift_def (M r : ℝ) :
    schwarzschildRedshift M r = (1 / 2 : ℝ) * Real.log (1 - 2 * M / r) := by
  rw [schwarzschildRedshift]

/-- For `M > 0` and `r > 2M`, the repaired Schwarzschild redshift `Φ(r)` satisfies
`exp(2 Φ(r)) = 1 - 2M / r > 0` and `-exp(2 Φ(r)) = -(1 - b(r) / r)`. -/
theorem exp_two_mul_schwarzschildRedshift {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    Real.exp (2 * schwarzschildRedshift M r) = 1 - 2 * M / r ∧
    -Real.exp (2 * schwarzschildRedshift M r) =
      -(1 - morrisThorneShape (schwarzschildProfile M) r / r) ∧
    0 < 1 - 2 * M / r := by
  have hr_pos : 0 < r := by linarith
  have hpos : 0 < 1 - 2 * M / r := sub_pos.mpr ((div_lt_one hr_pos).mpr hr)
  have hexp : Real.exp (2 * schwarzschildRedshift M r) = 1 - 2 * M / r := by
    rw [schwarzschildRedshift_def]
    have hmul : 2 * ((1 / 2 : ℝ) * Real.log (1 - 2 * M / r)) = Real.log (1 - 2 * M / r) := by
      ring
    rw [hmul, Real.exp_log hpos]
  refine ⟨hexp, ?_, hpos⟩
  rw [hexp, morrisThorneShape_schwarzschildProfile hM hr]

end SchwarzschildSpecialization

section GrapheneWormhole

/-- Section 4 (lines 491–502, equations `(9)`–`(10)`): a `(4, -3)`-PNDP manifold has derived
flat fiber `F = ℝ³ + E` (`rank(E) = 6`, virtual dimension `-3`) over a `4`-dimensional base,
yielding spatial virtual dimension `4 - 3 = 1` (`Type II`) and `(1 + 1)`-dimensional emergent
spacetime when combined with `1`-dimensional Time. -/
theorem grapheneWormhole_virtualDim :
    let F := DerivedFlatFiber.symmetric 3 (by omega)
    F.totalVirtualDim 4 = 1 ∧
    classifyPNDP 4 F.baseDim = .typeII_positive ∧
    F.totalVirtualDim 4 + 1 = 2 := by
  intro F
  simp [F, classifyPNDP_def]

end GrapheneWormhole

end Papers.arxiv_2102_09240
