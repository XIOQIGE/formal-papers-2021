module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13248.ConcreteDomains
public import Papers.arxiv_2110_13248.NonlinearDiffusion
public import Papers.arxiv_2110_13248.PartiallyExplicitStability
public import Papers.arxiv_2110_13248.ReactionLaws
public import Papers.arxiv_2110_13248.WeightedSobolev

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Concrete Sobolev Diffusion-Reaction Models and Joint 2D Stability

This module connects the abstract Gelfand-triple variational stability theorems of Sections 2–3
(`ImplicitExplicitStability`, `PartiallyExplicitStability`) to concrete PDE energy functionals and
high-contrast Sobolev spaces on bounded domains (`arXiv:2110.13248v1`):

1. **Section 2 Dirichlet potential**: proves `IsDiffusionPotential` with unit constants
   `c(u) = C(u) = 1` for `weightedDirichletEnergy Ω κ` on `WeightedH10 Ω κ`.
2. **Pullback Nemytskii reaction potentials**: proves `IsReactionPotential` for pullback Nemytskii
   potentials along `L^∞`-bounded embeddings, establishes `L^∞` bounds on finite-dimensional
   subspaces spanned by `L^∞`-bounded functions, and specializes to `langmuirDensity` and
   `cubicReactionDensity R`.
3. **Quartic nonlinear diffusion potential (related to Section 4.3)**: constructs the genuine
   variational quartic energy `F(u) = (1/2) ∫_Ω κ |∇u|² + (1/4) ∫_Ω κ u² |∇u|²` (a variational
   counterpart to Section 4.3's non-variational operator `f(u) = -∇·(κ(1+u²)∇u)`, whose
   linearization is non-symmetric), computes its exact first and second Fréchet variations on
   `L^∞`-bounded subspaces, and proves `IsDiffusionPotential` for its smooth ball-cutoff
   regularization `regularizedNonlinearDiffusionEnergy`.
4. **Joint non-vacuity on `unitSquare2D`**: instantiates `implicit_energy_stability`,
   `explicit_energy_stability`, and `partially_explicit_energy_stability` simultaneously on
   `(0, 1)²` with high-contrast `channelPermeability` (`10⁴` vs `1`), disjoint smooth bump subspaces
   `V₁, V₂`, step-jump source `indicatorSourceLp`, Langmuir and cubic reactions, and both linear
   and nonlinear diffusion potentials.

## Source correspondence

- Section 2, Example 1 (`paper1.tex`, lines 226–252):
  `isDiffusionPotential_weightedDirichletEnergy`, `isReactionPotential_pullbackNemytskii`.
- Section 4 (`paper1.tex`, lines 538–550, 701, 888, 978–982):
  linear and nonlinear diffusion operators, Langmuir and cubic reaction laws, high-contrast
  permeability on `(0, 1)²`, and joint stability instantiation.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace ContDiff Distributions

/-! ### 1. Section 2 Example: Weighted Dirichlet Energy Potential -/

section WeightedDirichletPotential

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
  (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]

/-- **Section 2 Example (`paper1.tex`, lines 244–252)**: on the weighted energy Hilbert space
`WeightedH10 Ω κ` with norm `‖v‖_V = ‖κ^{1/2} ∇v‖_{L²}`, the quadratic Dirichlet energy
`F(u) = (1 / 2) ∫_Ω κ |∇u|²` satisfies `IsDiffusionPotential` with unit constants
`c(u) = C(u) = 1`. -/
theorem isDiffusionPotential_weightedDirichletEnergy :
    IsDiffusionPotential (weightedDirichletEnergy Ω κ) (fun _ ↦ 1) (fun _ ↦ 1) where
  contDiff := contDiff_weightedDirichletEnergy Ω κ
  lower_nonneg _ := zero_le_one
  upper_pos _ := zero_lt_one
  secondVariation_lower u v := by
    rw [secondVariation_def]
    exact (fderiv_fderiv_weightedDirichletEnergy_self Ω κ u v).ge
  secondVariation_bounded u w v := by
    rw [secondVariation_def]
    exact abs_fderiv_fderiv_weightedDirichletEnergy_le Ω κ u w v

/-- Typeclass instance witnessing `IsDiffusionPotential` with `c = C = 1` for
`weightedDirichletEnergy Ω κ`. -/
instance instIsDiffusionPotentialWeightedDirichletEnergy :
    IsDiffusionPotential (weightedDirichletEnergy Ω κ) (fun _ ↦ 1) (fun _ ↦ 1) :=
  isDiffusionPotential_weightedDirichletEnergy Ω κ

end WeightedDirichletPotential

/-! ### 2. Pullback Nemytskii Reaction Potentials on `L^∞`-Bounded Subspaces -/

section PullbackReaction

private lemma exists_ae_norm_le_of_memLp_top {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} (hf : MemLp f ⊤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
  have hlt : eLpNormEssSup f μ < (⊤ : ℝ≥0∞) := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
  exact ⟨(C : ℝ), C.coe_nonneg, hC.mono fun _ hx ↦ hx⟩

private lemma lp_coeFn_finset_sum {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → Lp E 2 μ) :
    ((∑ i ∈ s, f i : Lp E 2 μ) : X → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : X → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    rw [hx]; rfl
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih]

private lemma memLp_finset_sum_top {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, MemLp (f i) ⊤ μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) ⊤ μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MemLp.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exact second Fréchet variation of a pullback Nemytskii reaction potential along an
`L^∞`-bounded linear embedding `ι : V →L[ℝ] Lp ℝ 2 μ`. -/
theorem secondVariation_pullbackNemytskii_apply
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ : ℝ → ℝ} (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    {L : ℝ≥0} (hL : LipschitzWith L (iteratedDeriv 2 Ψ))
    (ι : V →L[ℝ] Lp ℝ 2 μ)
    (hι_inf : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : V, ∀ᵐ x ∂μ, |(ι v) x| ≤ M * ‖v‖)
    (g₀ : Lp ℝ 2 μ) (u w v : V) :
    secondVariation (fun z : V ↦ nemytskiiPotential μ Ψ g₀ (ι z)) u w v =
      nemytskiiHessian μ Ψ (ι u) (ι w) (ι v) := by
  have hreg := contDiff_nemytskiiPotential_of_ae_abs_le μ b_low B hL ι hι_inf g₀
  have hf : fderiv ℝ (fun z : V ↦ nemytskiiPotential μ Ψ g₀ (ι z)) =
      fun z : V ↦ ι.gelfandDual (nemytskiiReaction μ Ψ g₀ (ι z)) :=
    funext fun z ↦ (hreg.2.1 z).fderiv
  rw [secondVariation_def, hf, (hreg.2.2 u).fderiv, ContinuousLinearMap.bilinearComp_apply]

/-- **Pullback Nemytskii Reaction Potential (`paper1.tex`, lines 226–243)**: for any
bounded-Hessian scalar density `Ψ` (`-b_low ≤ Ψ'' ≤ B`) with `L`-Lipschitz second derivative and
any continuous linear map `ι : V →L[ℝ] Lp ℝ 2 μ` satisfying an `L^∞` bound
`∀ v, ∀ᵐ x ∂μ, |(ι v) x| ≤ M * ‖v‖`, the pullback functional
`G(u) = ∫ x, (Ψ ((ι u) x) - g₀ x * (ι u) x) ∂μ` satisfies `IsReactionPotential` with
`g(u) = nemytskiiReaction μ Ψ g₀ (ι u)` and `b(u) = -b_low`. -/
theorem isReactionPotential_pullbackNemytskii
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ : ℝ → ℝ} (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    {L : ℝ≥0} (hL : LipschitzWith L (iteratedDeriv 2 Ψ))
    (ι : V →L[ℝ] Lp ℝ 2 μ)
    (hι_inf : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : V, ∀ᵐ x ∂μ, |(ι v) x| ≤ M * ‖v‖)
    (g₀ : Lp ℝ 2 μ) :
    IsReactionPotential ι
      (fun u : V ↦ nemytskiiPotential μ Ψ g₀ (ι u))
      (fun u : V ↦ nemytskiiReaction μ Ψ g₀ (ι u))
      (fun _ : V ↦ -b_low) b_low B where
  contDiff := (contDiff_nemytskiiPotential_of_ae_abs_le μ b_low B hL ι hι_inf g₀).1
  hasFDerivAt_gelfand := (contDiff_nemytskiiPotential_of_ae_abs_le μ b_low B hL ι hι_inf g₀).2.1
  b_low_pos := IsBoundedHessianDensity.b_low_pos (Ψ := Ψ) (b_low := b_low) (B := B)
  lower_bound _ := le_rfl
  B_pos := IsBoundedHessianDensity.B_pos (Ψ := Ψ) (b_low := b_low) (B := B)
  secondVariation_lower u v := by
    rw [secondVariation_pullbackNemytskii_apply μ b_low B hL ι hι_inf g₀ u v v]
    exact nemytskiiHessian_ge μ b_low B (ι u) (ι v)
  secondVariation_bounded u w v := by
    rw [secondVariation_pullbackNemytskii_apply μ b_low B hL ι hι_inf g₀ u w v]
    exact abs_nemytskiiHessian_le μ b_low B (ι u) (ι w) (ι v)

/-- On a finite-dimensional subspace `W : Submodule ℝ V` spanned by a finite family `v : Fin m → W`
whose images under `ι : V →L[ℝ] Lp E 2 μ` lie in `L^∞(μ)`, there is a uniform constant `M ≥ 0`
such that `‖(ι w.1) x‖ ≤ M * ‖w‖` almost everywhere for every `w : W`. -/
theorem exists_ae_norm_le_of_finiteDimensional_memLp_top
    {X E V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (ι : V →L[ℝ] Lp E 2 μ) {m : ℕ} (v : Fin m → W)
    (hv_span : Submodule.span ℝ (Set.range v) = ⊤)
    (hv_inf : ∀ j : Fin m, MemLp ((ι (v j).1 : X → E)) ⊤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : W, ∀ᵐ x ∂μ, ‖(ι w.1 : X → E) x‖ ≤ M * ‖w‖ := by
  let b := Module.finBasis ℝ W
  have hb_inf : ∀ i : Fin (Module.finrank ℝ W), MemLp ((ι (b i).1 : X → E)) ⊤ μ := by
    intro i
    have hmem : b i ∈ Submodule.span ℝ (Set.range v) := hv_span ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    have hmap : ι (b i).1 = ∑ j : Fin m, c j • ι (v j).1 := by
      have hsub : (b i).1 = ∑ j : Fin m, c j • (v j).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc.symm
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
    have hae :
        (ι (b i).1 : X → E) =ᵐ[μ] fun x ↦ ∑ j : Fin m, c j • (ι (v j).1 : X → E) x := by
      rw [hmap]
      have hsum :=
        lp_coeFn_finset_sum (Finset.univ : Finset (Fin m)) (fun j ↦ c j • ι (v j).1)
      have hsmul : ∀ j : Fin m,
          ((c j • ι (v j).1 : Lp E 2 μ) : X → E) =ᵐ[μ] fun x ↦ c j • (ι (v j).1 : X → E) x :=
        fun j ↦ Lp.coeFn_smul (c j) (ι (v j).1)
      filter_upwards [hsum, eventually_all.mpr hsmul] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun j _ ↦ hx2 j
    have hsum_mem : MemLp (fun x ↦ ∑ j : Fin m, c j • (ι (v j).1 : X → E) x) ⊤ μ :=
      memLp_finset_sum_top Finset.univ _ fun j _ ↦ (hv_inf j).const_smul (c j)
    exact hsum_mem.ae_eq hae.symm
  choose M_b hM_b0 hM_b using fun i ↦ exists_ae_norm_le_of_memLp_top (hb_inf i)
  let φ : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := b.equivFun.toContinuousLinearEquiv
  let C_coord : ℝ := ‖φ.toContinuousLinearMap‖
  refine ⟨C_coord * ∑ i : Fin (Module.finrank ℝ W), M_b i,
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ hM_b0 i), fun w ↦ ?_⟩
  have hw_expand : ι w.1 = ∑ i : Fin (Module.finrank ℝ W), b.equivFun w i • ι (b i).1 := by
    have hsub : w.1 = ∑ i : Fin (Module.finrank ℝ W), b.equivFun w i • (b i).1 := by
      have h1 : w = ∑ i : Fin (Module.finrank ℝ W), b.equivFun w i • b i :=
        (b.sum_equivFun w).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h1
    rw [hsub, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  have hae_w : (ι w.1 : X → E) =ᵐ[μ]
      fun x ↦ ∑ i : Fin (Module.finrank ℝ W), b.equivFun w i • (ι (b i).1 : X → E) x := by
    rw [hw_expand]
    have hsum := lp_coeFn_finset_sum (Finset.univ : Finset (Fin (Module.finrank ℝ W)))
      (fun i ↦ b.equivFun w i • ι (b i).1)
    have hsmul : ∀ i : Fin (Module.finrank ℝ W),
        ((b.equivFun w i • ι (b i).1 : Lp E 2 μ) : X → E) =ᵐ[μ]
          fun x ↦ b.equivFun w i • (ι (b i).1 : X → E) x :=
      fun i ↦ Lp.coeFn_smul (b.equivFun w i) (ι (b i).1)
    filter_upwards [hsum, eventually_all.mpr hsmul] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun i _ ↦ hx2 i
  filter_upwards [hae_w, eventually_all.mpr hM_b] with x hxw hxb
  rw [hxw]
  calc ‖∑ i : Fin (Module.finrank ℝ W), b.equivFun w i • (ι (b i).1 : X → E) x‖
      ≤ ∑ i : Fin (Module.finrank ℝ W), ‖b.equivFun w i • (ι (b i).1 : X → E) x‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin (Module.finrank ℝ W), |b.equivFun w i| * ‖(ι (b i).1 : X → E) x‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin (Module.finrank ℝ W), (C_coord * ‖w‖) * M_b i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoord : |b.equivFun w i| ≤ C_coord * ‖w‖ := by
          change |φ w i| ≤ C_coord * ‖w‖
          have h1 : |φ w i| ≤ ‖φ w‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm (φ w) i
          exact h1.trans (φ.toContinuousLinearMap.le_opNorm w)
        exact mul_le_mul hcoord (hxb i) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (C_coord * ∑ i : Fin (Module.finrank ℝ W), M_b i) * ‖w‖ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scalar specialization of `exists_ae_norm_le_of_finiteDimensional_memLp_top` for `E = ℝ`. -/
theorem exists_ae_abs_le_of_finiteDimensional_memLp_top
    {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (ι : V →L[ℝ] Lp ℝ 2 μ) {m : ℕ} (v : Fin m → W)
    (hv_span : Submodule.span ℝ (Set.range v) = ⊤)
    (hv_inf : ∀ j : Fin m, MemLp ((ι (v j).1 : X → ℝ)) ⊤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : W, ∀ᵐ x ∂μ, |(ι w.1 : X → ℝ) x| ≤ M * ‖w‖ := by
  simpa only [Real.norm_eq_abs] using
    exists_ae_norm_le_of_finiteDimensional_memLp_top W ι v hv_span hv_inf

/-- **Regularized Langmuir Reaction Potential (`paper1.tex`, lines 545, 888, 933)** on a
finite-dimensional subspace `W ≤ WeightedH10 Ω κ` spanned by `L^∞`-bounded functions, with
parameters `b_low = 1` and `B = 5`. -/
theorem isReactionPotential_pullbackLangmuir_of_finiteDimensional
    {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))]
    (W : Submodule ℝ (WeightedH10 Ω κ)) [FiniteDimensional ℝ W]
    {m : ℕ} (v : Fin m → W)
    (hv_span : Submodule.span ℝ (Set.range v) = ⊤)
    (hv_inf : ∀ j : Fin m,
      MemLp ((weightedValueL Ω κ (v j).1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    IsReactionPotential ((weightedValueL Ω κ).comp W.subtypeL)
      (fun u : W ↦ nemytskiiPotential
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
        langmuirDensity g₀ (weightedValueL Ω κ u.1))
      (fun u : W ↦ nemytskiiReaction
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
        langmuirDensity g₀ (weightedValueL Ω κ u.1))
      (fun _ : W ↦ -(1 : ℝ)) 1 5 := by
  have hinf :=
    exists_ae_abs_le_of_finiteDimensional_memLp_top W (weightedValueL Ω κ) v hv_span hv_inf
  exact isReactionPotential_pullbackNemytskii
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) 1 5
    lipschitzWith_iteratedDeriv_two_langmuirDensity
    ((weightedValueL Ω κ).comp W.subtypeL) hinf g₀

/-- **Regularized Cubic Bistable Reaction Potential (`paper1.tex`, lines 544, 701, 981)** on a
finite-dimensional subspace `W ≤ WeightedH10 Ω κ` spanned by `L^∞`-bounded functions, with
truncation radius `R > 0`, `b_low = 30 * R ^ 2 + 1`, and `B = 30 * R ^ 2 + 10`. -/
theorem isReactionPotential_pullbackCubic_of_finiteDimensional
    {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))]
    (W : Submodule ℝ (WeightedH10 Ω κ)) [FiniteDimensional ℝ W]
    {m : ℕ} (v : Fin m → W)
    (hv_span : Submodule.span ℝ (Set.range v) = ⊤)
    (hv_inf : ∀ j : Fin m,
      MemLp ((weightedValueL Ω κ (v j).1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {R : ℝ} (hR : 0 < R)
    (g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    IsReactionPotential ((weightedValueL Ω κ).comp W.subtypeL)
      (fun u : W ↦ nemytskiiPotential
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
        (cubicReactionDensity R) g₀ (weightedValueL Ω κ u.1))
      (fun u : W ↦ nemytskiiReaction
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
        (cubicReactionDensity R) g₀ (weightedValueL Ω κ u.1))
      (fun _ : W ↦ -(30 * R ^ 2 + 1)) (30 * R ^ 2 + 1) (30 * R ^ 2 + 10) := by
  have : IsBoundedHessianDensity (cubicReactionDensity R) (30 * R ^ 2 + 1) (30 * R ^ 2 + 10) :=
    isBoundedHessianDensity_cubicReactionDensity hR
  obtain ⟨L, hL⟩ := exists_lipschitzWith_iteratedDeriv_two_cubicReactionDensity hR
  have hinf :=
    exists_ae_abs_le_of_finiteDimensional_memLp_top W (weightedValueL Ω κ) v hv_span hv_inf
  exact isReactionPotential_pullbackNemytskii
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) (30 * R ^ 2 + 1) (30 * R ^ 2 + 10)
    hL ((weightedValueL Ω κ).comp W.subtypeL) hinf g₀

end PullbackReaction

end Papers.arxiv_2110_13248
