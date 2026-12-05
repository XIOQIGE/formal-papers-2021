module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12515.Defs
public import Papers.arxiv_2110_12515.HomogeneousSolutions
public import Papers.arxiv_2110_12515.NonHomogeneousSolutions
public import Papers.arxiv_2110_12515.DelayedHeatEquation

/-!
# End-to-End Variation-of-Constants Formulas and Delayed Heat Equation Solutions

This module wires together `HomogeneousSolutions`, `NonHomogeneousSolutions`, and
`DelayedHeatEquation` to provide the complete closed-form variation-of-constants theorems of
Section 3 (Theorems 11, 12, and 15 combined with Eq. (53)) and their Section 5 instantiations
for the 1D delayed Dirichlet heat equation (Eqs. (78)–(79)), all under standard Lean axioms.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2110_12515

section AbstractCombined

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- `homSolFormula1` is the unique `IsClassicalHomSolution` of the delay evolution equation for
`φ ∈ C¹([-τ, 0], X)` taking values in `T.domain` with continuous `s ↦ A₀ φ(s)`. -/
theorem theorem11_hom_classical_representation
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ φ' : ℝ → X}
    (hφ_deriv : ∀ s ∈ Set.Icc (-τ) 0, HasDerivWithinAt φ (φ' s) (Set.Icc (-τ) 0) s)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-τ) 0))
    (hφ_dom : ∀ s ∈ Set.Icc (-τ) 0, φ s ∈ T.domain)
    (hA₀φ_cont : ContinuousOn (generatorOn T φ) (Set.Icc (-τ) 0)) :
    IsClassicalHomSolution T A₁ τ φ (homSolFormula1 T A₁ τ φ φ') ∧
    ∀ u, IsClassicalHomSolution T A₁ τ φ u →
      ∀ t ≥ -τ, u t = homSolFormula1 T A₁ τ φ φ' t := by
  have h11 := theorem11_classical_representation T A₁ hτ hφ_deriv hφ'_cont hφ_dom hA₀φ_cont
  exact ⟨(isClassicalHomSolution_iff ..).mpr h11.1,
    fun u hu => h11.2 u ((isClassicalHomSolution_iff ..).mp hu)⟩

/-- For `φ ∈ C([-τ, 0], X)`, `homSolFormula2` is the unique `IsMildHomSolution` of the delay
evolution equation. -/
theorem theorem12_hom_mild_solution
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → X}
    (hφ_cont : ContinuousOn φ (Set.Icc (-τ) 0)) :
    IsMildHomSolution T A₁ τ φ (homSolFormula2 T A₁ τ φ) ∧
    ∀ u, IsMildHomSolution T A₁ τ φ u →
      ∀ t ≥ -τ, u t = homSolFormula2 T A₁ τ φ t := by
  have hm := theorem12_mild_solution T A₁ hτ hφ_cont
  refine ⟨(isMildHomSolution_iff ..).mpr hm, fun u hu => ?_⟩
  exact isMildHomSolution_unique T A₁ hτ ((isMildHomSolution_iff ..).mp hu) hm

/-- For `φ ∈ C¹([-τ, 0], X)` with `φ 0 ∈ T.domain`, `homSolFormula2` is the unique
`IsClassicalHomSolution` of the homogeneous delay evolution equation. -/
theorem theorem12_hom_classical_solution
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ φ' : ℝ → X}
    (hφ_deriv : ∀ s ∈ Set.Icc (-τ) 0, HasDerivWithinAt φ (φ' s) (Set.Icc (-τ) 0) s)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-τ) 0))
    (hφ0_dom : φ 0 ∈ T.domain) :
    IsClassicalHomSolution T A₁ τ φ (homSolFormula2 T A₁ τ φ) ∧
    ∀ u, IsClassicalHomSolution T A₁ τ φ u →
      ∀ t ≥ -τ, u t = homSolFormula2 T A₁ τ φ t := by
  have hc := theorem12_classical_solution T A₁ hτ hφ_deriv hφ'_cont hφ0_dom
  refine ⟨(isClassicalHomSolution_iff ..).mpr hc, fun u hu => ?_⟩
  exact isClassicalHomSolution_unique T A₁ hτ ((isClassicalHomSolution_iff ..).mp hu) hc

/-- For `φ ∈ C([-τ, 0], X)` and `g ∈ C([0, ∞), X)`, `homSolFormula2 T A₁ τ φ + particularSeries
T A₁ τ g` is the unique mild solution of the non-homogeneous delay evolution equation, and for
`t ≥ 0` agrees with the full variation-of-constants integral formula. -/
theorem theorem15_nonHom_mild_closed_form
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ g : ℝ → X}
    (hφ_cont : ContinuousOn φ (Set.Icc (-τ) 0))
    (hg_cont : ContinuousOn g (Set.Ici 0)) :
    let u := homSolFormula2 T A₁ τ φ + particularSeries T A₁ τ g
    IsMildNonHomSolution T A₁ τ φ g u ∧
    (∀ v, IsMildNonHomSolution T A₁ τ φ g v → ∀ t ≥ -τ, v t = u t) ∧
    (∀ t ≥ 0, u t =
      dysonSeries T A₁ τ t (φ 0) +
        (∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))) +
        (∫ s in (0 : ℝ)..t, dysonSeries T A₁ τ (t - s) (g s))) := by
  intro u
  have hu₀ : IsMildNonHomSolution T A₁ τ φ 0 (homSolFormula2 T A₁ τ φ) :=
    theorem12_mild_solution T A₁ hτ hφ_cont
  have hu₁ : IsMildNonHomSolution T A₁ τ 0 g (particularSeries T A₁ τ g) :=
    theorem15_particular_mild T A₁ hτ hg_cont
  have hsol : IsMildNonHomSolution T A₁ τ φ g u :=
    superposition_mild T A₁ hg_cont hu₀ hu₁
  refine ⟨hsol, fun v hv => isMildNonHomSolution_unique T A₁ hτ hv hsol, fun t ht => ?_⟩
  simp only [u, Pi.add_apply, homSolFormula2_of_nonneg T A₁ τ φ ht,
    particularSeries_eq_dysonSeries_conv T A₁ hτ hg_cont ht]

/-- For `φ ∈ C¹([-τ, 0], X)` with `φ 0 ∈ T.domain` and `g ∈ C¹([0, ∞), X)`, `homSolFormula2 T A₁
τ φ + particularSeries T A₁ τ g` is the unique classical solution of the delay evolution
equation. -/
theorem theorem15_nonHom_classical_closed_form
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ φ' g g' : ℝ → X}
    (hφ_deriv : ∀ s ∈ Set.Icc (-τ) 0, HasDerivWithinAt φ (φ' s) (Set.Icc (-τ) 0) s)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-τ) 0))
    (hφ0_dom : φ 0 ∈ T.domain)
    (hg_deriv : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hg'_cont : ContinuousOn g' (Set.Ici 0)) :
    let u := homSolFormula2 T A₁ τ φ + particularSeries T A₁ τ g
    IsClassicalNonHomSolution T A₁ τ φ g u ∧
    (∀ v, IsClassicalNonHomSolution T A₁ τ φ g v → ∀ t ≥ -τ, v t = u t) ∧
    (∀ t ≥ 0, u t =
      dysonSeries T A₁ τ t (φ 0) +
        (∫ s in (-τ)..(0 : ℝ), dysonSeries T A₁ τ (t - τ - s) (A₁ (φ s))) +
        (∫ s in (0 : ℝ)..t, dysonSeries T A₁ τ (t - s) (g s))) := by
  intro u
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun t ht => (hg_deriv t ht).continuousWithinAt
  have hu₀ : IsClassicalNonHomSolution T A₁ τ φ 0 (homSolFormula2 T A₁ τ φ) :=
    theorem12_classical_solution T A₁ hτ hφ_deriv hφ'_cont hφ0_dom
  have h15 := theorem15_nonHom_classical T A₁ hτ hg_deriv hg'_cont hu₀
  refine ⟨h15.1, h15.2, fun t ht => ?_⟩
  simp only [u, Pi.add_apply, homSolFormula2_of_nonneg T A₁ τ φ ht,
    particularSeries_eq_dysonSeries_conv T A₁ hτ hg_cont ht]

end AbstractCombined

section DelayedHeatSolutions

/-- Any mild (and hence any classical) solution `u` of the 1D delayed Dirichlet heat equation
admits the spectral expansion for all `t ≥ 0`. -/
theorem delayedHeat_mild_solution_hasSum (a b : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {φ ψ u : ℝ → heatSpace}
    (hφ : ContinuousOn φ (Set.Icc (-τ) 0))
    (hψ : ContinuousOn ψ (Set.Ici 0))
    (hu : IsMildNonHomSolution (heatSemigroup1D a) (heatDelayOp b) τ φ ψ u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) *
            pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) t *
            ⟪φ 0, dirichletSineBasis n⟫_ℝ +
          b * (∫ s in (-τ)..(0 : ℝ),
            heatFundamentalMode a b τ n (t - τ - s) * ⟪φ s, dirichletSineBasis n⟫_ℝ) +
          (∫ s in (0 : ℝ)..t,
            heatFundamentalMode a b τ n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ)) •
        dirichletSineBasis n)
      (u t) := by
  have h15 := theorem15_nonHom_mild_closed_form (heatSemigroup1D a) (heatDelayOp b) hτ hφ hψ
  have heq : u t =
      dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ t (φ 0) +
        (∫ s in (-τ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - τ - s) (heatDelayOp b (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s)) := by
    rw [h15.2.1 u hu t (by linarith), h15.2.2 t ht]
  rw [heq]
  exact heatSolution_formula2_hasSum a b hτ ht hφ (hψ.mono fun _ hs => hs.1)

/-- Any classical solution `u` of the 1D delayed Dirichlet heat equation with `φ ∈ C¹([-τ, 0],
X)`, `φ(s) ∈ D(A₀)` on `[-τ, 0]`, and `s ↦ A₀ φ(s)` continuous on `[-τ, 0]` admits the spectral
expansion for all `t ≥ -τ`. -/
theorem delayedHeat_classical_solution_hasSum (a b : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {φ φ' ψ u : ℝ → heatSpace}
    (hφ_deriv : ∀ s ∈ Set.Icc (-τ) 0, HasDerivWithinAt φ (φ' s) (Set.Icc (-τ) 0) s)
    (hφ'_cont : ContinuousOn φ' (Set.Icc (-τ) 0))
    (hφ_dom : ∀ s ∈ Set.Icc (-τ) 0, φ s ∈ (heatSemigroup1D a).domain)
    (hA₀φ_cont : ContinuousOn (generatorOn (heatSemigroup1D a) φ) (Set.Icc (-τ) 0))
    (hψ : ContinuousOn ψ (Set.Ici 0))
    (hu : IsClassicalNonHomSolution (heatSemigroup1D a) (heatDelayOp b) τ φ ψ u)
    {t : ℝ} (ht : -τ ≤ t) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (t + τ))) *
            pureDelayedExpScaled τ (b * Real.exp (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * τ)) (t + τ) *
            ⟪φ (-τ), dirichletSineBasis n⟫_ℝ +
          (∫ s in (-τ)..(0 : ℝ),
            heatFundamentalMode a b τ n (t - s) *
              ⟪φ' s + (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) • φ s, dirichletSineBasis n⟫_ℝ) +
          (∫ s in (0 : ℝ)..t,
            heatFundamentalMode a b τ n (t - s) * ⟪ψ s, dirichletSineBasis n⟫_ℝ)) •
        dirichletSineBasis n)
      (u t) := by
  have hφ_cont : ContinuousOn φ (Set.Icc (-τ) 0) :=
    fun s hs => (hφ_deriv s hs).continuousWithinAt
  have hmild_u :=
    isClassicalNonHomSolution_toMild (heatSemigroup1D a) (heatDelayOp b) hτ.le hψ hu
  have h15 := theorem15_nonHom_mild_closed_form (heatSemigroup1D a) (heatDelayOp b) hτ hφ_cont hψ
  have h11 := theorem11_cauchy_formula_eq_formula2 (heatSemigroup1D a) (heatDelayOp b) hτ
    hφ_deriv hφ'_cont hφ_dom hA₀φ_cont t ht
  have hgen_eq : ∀ s ∈ Set.Icc (-τ) 0,
      heatGeneratorApply a (φ s) = generatorOn (heatSemigroup1D a) φ s := fun s hs => by
    rw [heatGeneratorApply_of_mem a (hφ_dom s hs),
      generatorOn_of_mem (heatSemigroup1D a) φ (hφ_dom s hs)]
  have hA₀_cont' : ContinuousOn (fun s => heatGeneratorApply a (φ s)) (Set.Icc (-τ) 0) :=
    hA₀φ_cont.congr hgen_eq
  have hint_eq :
      (∫ s in (-τ)..(0 : ℝ),
        dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s)
          (φ' s - generatorOn (heatSemigroup1D a) φ s)) =
      (∫ s in (-τ)..(0 : ℝ),
        dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s)
          (φ' s - heatGeneratorApply a (φ s))) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    rw [hgen_eq s hs]
  have hpart_eq : particularSeries (heatSemigroup1D a) (heatDelayOp b) τ ψ t =
      ∫ s in (0 : ℝ)..t, dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s) := by
    by_cases ht0 : 0 ≤ t
    · exact particularSeries_eq_dysonSeries_conv (heatSemigroup1D a) (heatDelayOp b) hτ hψ ht0
    · push Not at ht0
      rw [particularSeries_of_neg (heatSemigroup1D a) (heatDelayOp b) τ ψ ht0]
      symm
      rw [intervalIntegral.integral_symm t 0]
      have h0 : ∫ s in t..(0 : ℝ),
            dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s) =
          ∫ _ in t..(0 : ℝ), (0 : heatSpace) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ t := by
          rw [MeasureTheory.ae_iff]; simp
        filter_upwards [hne] with s _ hs
        rw [Set.uIoc_of_le ht0.le] at hs
        rw [dysonSeries_of_neg (heatSemigroup1D a) (heatDelayOp b) τ (by linarith [hs.1]),
          zero_apply]
      rw [h0, intervalIntegral.integral_zero, neg_zero]
  have hu_eq : u t =
      dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t + τ) (φ (-τ)) +
        (∫ s in (-τ)..(0 : ℝ),
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s)
            (φ' s - heatGeneratorApply a (φ s))) +
        (∫ s in (0 : ℝ)..t,
          dysonSeries (heatSemigroup1D a) (heatDelayOp b) τ (t - s) (ψ s)) := by
    rw [h15.2.1 u hmild_u t ht, Pi.add_apply, ← h11, homSolFormula1_def, hint_eq, hpart_eq]
  rw [hu_eq]
  exact heatSolution_formula1_hasSum a b hτ ht hφ_dom (hφ'_cont.sub hA₀_cont')
    (hψ.mono fun _ hs => hs.1)

end DelayedHeatSolutions

end Papers.arxiv_2110_12515

end
