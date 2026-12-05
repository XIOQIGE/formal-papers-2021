/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darinka Dentcheva, Yang Lin, "Bias
   Reduction in Sample-Based Optimization", arXiv:2103.07553 (v1),
   https://arxiv.org/abs/2103.07553, DOI: https://doi.org/10.1137/20m1326428. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Foundational Estimators and Rescaled Kernel Measures for Sample-Based Optimization

Foundational population, SAA, measure-smoothed, and kernel-smoothed estimators, downward-bias
inequality, rescaled kernel probability measures, proper approximate convolution identities, and
excess set deviation from Sections 1, 2, and 2.1 of Dentcheva and Lin, *"Bias Reduction in
Sample-Based Optimization"* (`arXiv:2103.07553v1`).

## Main declarations

* `expectedObjective`, `stochOptVal`, `stochOptSet`, `saaObjective`, `saaOptVal`, `saaOptSet`,
  `integral_saaOptVal_le_stochOptVal`: population and SAA stochastic programs and downward bias
  inequality.
* `smoothedSampleObjective`, `smoothOptVal`, `smoothOptSet`, `kernelSampleObjective`,
  `kernelOptVal`, `kernelOptSet`: general measure-smoothed and kernel-smoothed sample estimators.
* `integral_add_smul_mul_eq_inv_pow_mul_integral`, `rescaledKernelMeasure`,
  `smoothedSampleObjective_rescaledKernelMeasure_eq_kernelSampleObjective`, `euclideanCube`,
  `IsProperApproxConvIdentity`, `isProperApproxConvIdentity_rescaledKernelMeasure`, `excessDist`:
  kernel change of variables, rescaled kernel probability measures, proper approximate convolution
  identities, and excess set deviation.

## Source correspondence

* `main.tex` (`arXiv:2103.07553v1`): lines 75–133
  (`\eqref{p:basic}`, `\eqref{SAAestimator}`, `\eqref{simpleineq}`) and lines 138–196 & 329–335
  (`\eqref{p:kernel}`, `\eqref{smoothE}`, `\eqref{p:smooth}`, approximate convolution identities,
  excess deviation).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_07553

/-! ### 1. True Stochastic Problem, SAA, and Downward Bias -/

section StochAndSAA

variable {Θ X Ω : Type*}

section StochProblem

variable [MeasurableSpace X]

/-- Expected objective $\mathbb{E}[F(u, X)] = \int F(u, x)\,dP(x)$ of $u \in \Theta$ under $P$. -/
def expectedObjective (P : Measure X) (F : Θ → X → ℝ) (u : Θ) : ℝ := ∫ x, F u x ∂P

theorem expectedObjective_def (P : Measure X) (F : Θ → X → ℝ) (u : Θ) :
    expectedObjective P F u = ∫ x, F u x ∂P := rfl

@[simp, grind =]
theorem expectedObjective_apply (P : Measure X) (F : Θ → X → ℝ) (u : Θ) :
    expectedObjective P F u = ∫ x, F u x ∂P := rfl

/-- Optimal value $\theta = \inf_{u \in U} \mathbb{E}[F(u, X)]$ over $U \subseteq \Theta$. -/
def stochOptVal (P : Measure X) (U : Set Θ) (F : Θ → X → ℝ) : ℝ :=
  sInf (expectedObjective P F '' U)

theorem stochOptVal_def (P : Measure X) (U : Set Θ) (F : Θ → X → ℝ) :
    stochOptVal P U F = sInf (expectedObjective P F '' U) := rfl

/-- Optimal solution set $S = \{u \in U \mid \text{$u$ minimizes $\mathbb{E}[F(\cdot, X)]$ on
$U$}\}$. -/
def stochOptSet (P : Measure X) (U : Set Θ) (F : Θ → X → ℝ) : Set Θ :=
  {u ∈ U | IsMinOn (expectedObjective P F) U u}

theorem stochOptSet_def (P : Measure X) (U : Set Θ) (F : Θ → X → ℝ) :
    stochOptSet P U F = {u ∈ U | IsMinOn (expectedObjective P F) U u} := rfl

@[simp, grind =]
theorem mem_stochOptSet_iff {P : Measure X} {U : Set Θ} {F : Θ → X → ℝ} {u : Θ} :
    u ∈ stochOptSet P U F ↔ u ∈ U ∧ IsMinOn (expectedObjective P F) U u := Iff.rfl

/-- Every optimal solution in `stochOptSet P U F` belongs to the feasible set `U`. -/
theorem stochOptSet_subset (P : Measure X) (U : Set Θ) (F : Θ → X → ℝ) :
    stochOptSet P U F ⊆ U := fun _ hu ↦ hu.1

/-- Under `BddBelow`, `stochOptVal P U F ≤ expectedObjective P F u` for every `u ∈ U`. -/
theorem stochOptVal_le_expectedObjective {P : Measure X} {U : Set Θ} {F : Θ → X → ℝ}
    (hbdd : BddBelow (expectedObjective P F '' U)) {u : Θ} (hu : u ∈ U) :
    stochOptVal P U F ≤ expectedObjective P F u := csInf_le hbdd ⟨u, hu, rfl⟩

/-- Any common lower bound for `expectedObjective P F` on nonempty `U` is `≤ stochOptVal P U F`. -/
theorem le_stochOptVal {P : Measure X} {U : Set Θ} {F : Θ → X → ℝ} (hU : U.Nonempty) {c : ℝ}
    (hc : ∀ u ∈ U, c ≤ expectedObjective P F u) : c ≤ stochOptVal P U F :=
  le_csInf (hU.image _) <| by rintro _ ⟨u, hu, rfl⟩; exact hc u hu

/-- If `u ∈ stochOptSet P U F`, then `expectedObjective P F u = stochOptVal P U F`. -/
theorem expectedObjective_eq_stochOptVal_of_mem_stochOptSet {P : Measure X} {U : Set Θ}
    {F : Θ → X → ℝ} {u : Θ} (hu : u ∈ stochOptSet P U F) :
    expectedObjective P F u = stochOptVal P U F :=
  le_antisymm (le_stochOptVal ⟨u, hu.1⟩ fun _ hv ↦ hu.2 hv)
    (stochOptVal_le_expectedObjective ⟨_, by rintro _ ⟨_, hv, rfl⟩; exact hu.2 hv⟩ hu.1)

/-- Under `BddBelow`, `u ∈ stochOptSet P U F` iff `u ∈ U` and `expectedObjective = stochOptVal`. -/
theorem mem_stochOptSet_iff_expectedObjective_eq_stochOptVal {P : Measure X} {U : Set Θ}
    {F : Θ → X → ℝ} (hbdd : BddBelow (expectedObjective P F '' U)) {u : Θ} :
    u ∈ stochOptSet P U F ↔ u ∈ U ∧ expectedObjective P F u = stochOptVal P U F :=
  ⟨fun hu ↦ ⟨hu.1, expectedObjective_eq_stochOptVal_of_mem_stochOptSet hu⟩,
    fun ⟨hu, heq⟩ ↦ ⟨hu, fun _ hv ↦ heq ▸ stochOptVal_le_expectedObjective hbdd hv⟩⟩

/-- Nonemptiness of `stochOptSet` on nonempty compact `U` under `ContinuousOn`. -/
theorem stochOptSet_nonempty_of_isCompact [TopologicalSpace Θ] {P : Measure X} {U : Set Θ}
    {F : Θ → X → ℝ} (hK : IsCompact U) (hU : U.Nonempty)
    (hcont : ContinuousOn (expectedObjective P F) U) : (stochOptSet P U F).Nonempty :=
  hK.exists_isMinOn hU hcont

end StochProblem

section SAAProblem

/-- SAA objective $\frac{1}{N} \sum_{i=1}^N F(u, \xi_i)$ for an $N$-sample $\xi$. -/
def saaObjective {N : ℕ} (ξ : Fin N → X) (F : Θ → X → ℝ) (u : Θ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, F u (ξ i)

theorem saaObjective_def {N : ℕ} (ξ : Fin N → X) (F : Θ → X → ℝ) (u : Θ) :
    saaObjective ξ F u = (N : ℝ)⁻¹ * ∑ i : Fin N, F u (ξ i) := rfl

@[simp, grind =]
theorem saaObjective_apply {N : ℕ} (ξ : Fin N → X) (F : Θ → X → ℝ) (u : Θ) :
    saaObjective ξ F u = (N : ℝ)⁻¹ * ∑ i : Fin N, F u (ξ i) := rfl

/-- Optimal value $\theta_{\mathrm{SAA}}^{(N)} = \inf_{u \in U} \frac{1}{N}\sum_{i=1}^N F(u,\xi_i)$
of the SAA problem over $U \subseteq \Theta$. -/
def saaOptVal {N : ℕ} (ξ : Fin N → X) (U : Set Θ) (F : Θ → X → ℝ) : ℝ :=
  sInf (saaObjective ξ F '' U)

theorem saaOptVal_def {N : ℕ} (ξ : Fin N → X) (U : Set Θ) (F : Θ → X → ℝ) :
    saaOptVal ξ U F = sInf (saaObjective ξ F '' U) := rfl

/-- Set of optimal solutions of the SAA problem over $U \subseteq \Theta$. -/
def saaOptSet {N : ℕ} (ξ : Fin N → X) (U : Set Θ) (F : Θ → X → ℝ) : Set Θ :=
  {u ∈ U | IsMinOn (saaObjective ξ F) U u}

theorem saaOptSet_def {N : ℕ} (ξ : Fin N → X) (U : Set Θ) (F : Θ → X → ℝ) :
    saaOptSet ξ U F = {u ∈ U | IsMinOn (saaObjective ξ F) U u} := rfl

@[simp, grind =]
theorem mem_saaOptSet_iff {N : ℕ} {ξ : Fin N → X} {U : Set Θ} {F : Θ → X → ℝ} {u : Θ} :
    u ∈ saaOptSet ξ U F ↔ u ∈ U ∧ IsMinOn (saaObjective ξ F) U u := Iff.rfl

/-- Every SAA minimizer belongs to the feasible set `U`. -/
theorem saaOptSet_subset {N : ℕ} (ξ : Fin N → X) (U : Set Θ) (F : Θ → X → ℝ) :
    saaOptSet ξ U F ⊆ U := fun _ hu ↦ hu.1

/-- Under `BddBelow`, `saaOptVal ξ U F ≤ saaObjective ξ F u` for every `u ∈ U`. -/
theorem saaOptVal_le_saaObjective {N : ℕ} {ξ : Fin N → X} {U : Set Θ} {F : Θ → X → ℝ}
    (hbdd : BddBelow (saaObjective ξ F '' U)) {u : Θ} (hu : u ∈ U) :
    saaOptVal ξ U F ≤ saaObjective ξ F u := csInf_le hbdd ⟨u, hu, rfl⟩

/-- Any common lower bound for `saaObjective ξ F` on nonempty `U` is `≤ saaOptVal ξ U F`. -/
theorem le_saaOptVal {N : ℕ} {ξ : Fin N → X} {U : Set Θ} {F : Θ → X → ℝ} (hU : U.Nonempty)
    {c : ℝ} (hc : ∀ u ∈ U, c ≤ saaObjective ξ F u) : c ≤ saaOptVal ξ U F :=
  le_csInf (hU.image _) <| by rintro _ ⟨u, hu, rfl⟩; exact hc u hu

/-- If `u ∈ saaOptSet ξ U F`, then `saaObjective ξ F u = saaOptVal ξ U F`. -/
theorem saaObjective_eq_saaOptVal_of_mem_saaOptSet {N : ℕ} {ξ : Fin N → X} {U : Set Θ}
    {F : Θ → X → ℝ} {u : Θ} (hu : u ∈ saaOptSet ξ U F) :
    saaObjective ξ F u = saaOptVal ξ U F :=
  le_antisymm (le_saaOptVal ⟨u, hu.1⟩ fun _ hv ↦ hu.2 hv)
    (saaOptVal_le_saaObjective ⟨_, by rintro _ ⟨_, hv, rfl⟩; exact hu.2 hv⟩ hu.1)

/-- Nonemptiness of `saaOptSet` on nonempty compact `U` under `ContinuousOn`. -/
theorem saaOptSet_nonempty_of_isCompact [TopologicalSpace Θ] {N : ℕ} {ξ : Fin N → X} {U : Set Θ}
    {F : Θ → X → ℝ} (hK : IsCompact U) (hU : U.Nonempty)
    (hcont : ContinuousOn (saaObjective ξ F) U) : (saaOptSet ξ U F).Nonempty :=
  hK.exists_isMinOn hU hcont

end SAAProblem

section DownwardBias

variable [MeasurableSpace X] [MeasurableSpace Ω]

/-- For identically distributed observations $X_1, \dots, X_N$ with common marginal $P$ and
$N > 0$, the SAA objective at a fixed $u \in \Theta$ is unbiased for `expectedObjective P F u`. -/
theorem integral_saaObjective_eq_expectedObjective {N : ℕ} (hN : 0 < N) {μ : Measure Ω}
    {P : Measure X} {X_seq : Fin N → Ω → X} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {F : Θ → X → ℝ} {u : Θ} (hint : Integrable (F u) P) :
    ∫ ω, saaObjective (fun i ↦ X_seq i ω) F u ∂μ = expectedObjective P F u := by
  have hint_i : ∀ i : Fin N, Integrable (fun ω ↦ F u (X_seq i ω)) μ := fun i ↦
    ((hident i).symm ▸ hint).comp_aemeasurable (hmeas i)
  have hsum : ∫ ω, (∑ i : Fin N, F u (X_seq i ω)) ∂μ = ∑ i : Fin N, ∫ ω, F u (X_seq i ω) ∂μ :=
    integral_finsetSum Finset.univ fun i _ ↦ hint_i i
  have hterm : ∀ i : Fin N, ∫ ω, F u (X_seq i ω) ∂μ = expectedObjective P F u := fun i ↦ by
    have hm : AEStronglyMeasurable (F u) (μ.map (X_seq i)) :=
      (hident i).symm ▸ hint.aestronglyMeasurable
    rw [← integral_map (hmeas i) hm, hident i, expectedObjective_apply]
  simp only [saaObjective_apply, integral_const_mul, hsum, hterm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Downward bias of Sample Average Approximation: for identically distributed observations
$X_1, \dots, X_N$ ($N > 0$) with marginal $P$ and a nonempty feasible set $U$ whose SAA objective
is a.e. bounded below on $U$, $\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] \le \theta$. -/
theorem integral_saaOptVal_le_stochOptVal {N : ℕ} (hN : 0 < N) {μ : Measure Ω}
    {P : Measure X} {X_seq : Fin N → Ω → X} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} (hU : U.Nonempty) {F : Θ → X → ℝ}
    (hintF : ∀ u ∈ U, Integrable (F u) P)
    (hbdd : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hintVal : Integrable (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) μ) :
    ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ ≤ stochOptVal P U F := by
  refine le_stochOptVal hU fun u hu ↦ ?_
  have hint_saa : Integrable (fun ω ↦ saaObjective (fun i ↦ X_seq i ω) F u) μ :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
      ((hident i).symm ▸ hintF u hu).comp_aemeasurable (hmeas i)) _
  have hae : (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) ≤ᵐ[μ]
      fun ω ↦ saaObjective (fun i ↦ X_seq i ω) F u := by
    filter_upwards [hbdd] with _ hω using saaOptVal_le_saaObjective hω hu
  exact (integral_mono_ae hintVal hint_saa hae).trans_eq
    (integral_saaObjective_eq_expectedObjective hN hmeas hident (hintF u hu))

end DownwardBias

end StochAndSAA

/-! ### 2. Smooth & Kernel Estimators, Rescaled Kernel Measures, and Approximate Identities -/

section SmoothEstimators

variable {Θ E : Type*} [MeasurableSpace E] [Add E]

/-- Measure-smoothed sample objective $\frac{1}{N} \sum_{i=1}^N \int F(u, \xi_i + z)\,d\nu(z)$. -/
def smoothedSampleObjective (ν : Measure E) {N : ℕ} (ξ : Fin N → E) (F : Θ → E → ℝ) (u : Θ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, F u (ξ i + z) ∂ν

theorem smoothedSampleObjective_def (ν : Measure E) {N : ℕ} (ξ : Fin N → E) (F : Θ → E → ℝ)
    (u : Θ) : smoothedSampleObjective ν ξ F u = (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, F u (ξ i + z) ∂ν :=
  rfl

@[simp, grind =]
theorem smoothedSampleObjective_apply (ν : Measure E) {N : ℕ} (ξ : Fin N → E) (F : Θ → E → ℝ)
    (u : Θ) : smoothedSampleObjective ν ξ F u = (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, F u (ξ i + z) ∂ν :=
  rfl

/-- Optimal value $\theta_\nu^{(N)}$ of the measure-smoothed sample problem over $U$. -/
def smoothOptVal (ν : Measure E) {N : ℕ} (ξ : Fin N → E) (U : Set Θ) (F : Θ → E → ℝ) : ℝ :=
  sInf (smoothedSampleObjective ν ξ F '' U)

theorem smoothOptVal_def (ν : Measure E) {N : ℕ} (ξ : Fin N → E) (U : Set Θ) (F : Θ → E → ℝ) :
    smoothOptVal ν ξ U F = sInf (smoothedSampleObjective ν ξ F '' U) := rfl

/-- Optimal solution set $S_\nu^{(N)}$ of the measure-smoothed sample problem over $U$. -/
def smoothOptSet (ν : Measure E) {N : ℕ} (ξ : Fin N → E) (U : Set Θ) (F : Θ → E → ℝ) : Set Θ :=
  {u ∈ U | IsMinOn (smoothedSampleObjective ν ξ F) U u}

theorem smoothOptSet_def (ν : Measure E) {N : ℕ} (ξ : Fin N → E) (U : Set Θ) (F : Θ → E → ℝ) :
    smoothOptSet ν ξ U F = {u ∈ U | IsMinOn (smoothedSampleObjective ν ξ F) U u} := rfl

@[simp, grind =]
theorem mem_smoothOptSet_iff {ν : Measure E} {N : ℕ} {ξ : Fin N → E} {U : Set Θ} {F : Θ → E → ℝ}
    {u : Θ} :
    u ∈ smoothOptSet ν ξ U F ↔ u ∈ U ∧ IsMinOn (smoothedSampleObjective ν ξ F) U u := Iff.rfl

/-- Every minimizer in `smoothOptSet ν ξ U F` belongs to `U`. -/
theorem smoothOptSet_subset (ν : Measure E) {N : ℕ} (ξ : Fin N → E) (U : Set Θ) (F : Θ → E → ℝ) :
    smoothOptSet ν ξ U F ⊆ U := fun _ hu ↦ hu.1

/-- Under `BddBelow`, `smoothOptVal ν ξ U F ≤ smoothedSampleObjective ν ξ F u` for `u ∈ U`. -/
theorem smoothOptVal_le_smoothedSampleObjective {ν : Measure E} {N : ℕ} {ξ : Fin N → E}
    {U : Set Θ} {F : Θ → E → ℝ} (hbdd : BddBelow (smoothedSampleObjective ν ξ F '' U)) {u : Θ}
    (hu : u ∈ U) : smoothOptVal ν ξ U F ≤ smoothedSampleObjective ν ξ F u :=
  csInf_le hbdd ⟨u, hu, rfl⟩

/-- Any common lower bound for `smoothedSampleObjective ν ξ F` on nonempty `U` is
`≤ smoothOptVal`. -/
theorem le_smoothOptVal {ν : Measure E} {N : ℕ} {ξ : Fin N → E} {U : Set Θ} {F : Θ → E → ℝ}
    (hU : U.Nonempty) {c : ℝ} (hc : ∀ u ∈ U, c ≤ smoothedSampleObjective ν ξ F u) :
    c ≤ smoothOptVal ν ξ U F :=
  le_csInf (hU.image _) <| by rintro _ ⟨u, hu, rfl⟩; exact hc u hu

/-- If `u ∈ smoothOptSet ν ξ U F`, then `smoothedSampleObjective ν ξ F u = smoothOptVal ν ξ U F`. -/
theorem smoothedSampleObjective_eq_smoothOptVal_of_mem_smoothOptSet {ν : Measure E} {N : ℕ}
    {ξ : Fin N → E} {U : Set Θ} {F : Θ → E → ℝ} {u : Θ} (hu : u ∈ smoothOptSet ν ξ U F) :
    smoothedSampleObjective ν ξ F u = smoothOptVal ν ξ U F :=
  le_antisymm (le_smoothOptVal ⟨u, hu.1⟩ fun _ hv ↦ hu.2 hv)
    (smoothOptVal_le_smoothedSampleObjective ⟨_, by rintro _ ⟨_, hv, rfl⟩; exact hu.2 hv⟩ hu.1)

/-- Nonemptiness of `smoothOptSet` on nonempty compact `U` under `ContinuousOn`. -/
theorem smoothOptSet_nonempty_of_isCompact [TopologicalSpace Θ] {ν : Measure E} {N : ℕ}
    {ξ : Fin N → E} {U : Set Θ} {F : Θ → E → ℝ} (hK : IsCompact U) (hU : U.Nonempty)
    (hcont : ContinuousOn (smoothedSampleObjective ν ξ F) U) :
    (smoothOptSet ν ξ U F).Nonempty := hK.exists_isMinOn hU hcont

end SmoothEstimators

section SmoothDiracZero

variable {Θ E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [AddZeroClass E]

/-- Convolving the empirical distribution with $\delta_0$ recovers the SAA objective. -/
theorem smoothedSampleObjective_dirac_zero {N : ℕ} (ξ : Fin N → E) (F : Θ → E → ℝ) (u : Θ) :
    smoothedSampleObjective (Measure.dirac 0) ξ F u = saaObjective ξ F u := by
  simp [smoothedSampleObjective_apply, saaObjective_apply]

end SmoothDiracZero

section KernelEstimators

variable {Θ : Type*} {m : ℕ}

/-- Kernel-smoothed sample objective $\frac{1}{N} \sum_{i=1}^N \int_{\mathbb{R}^m}
F(u, \xi_i + h z) K(z)\,dz$ with kernel $K$ and bandwidth $h$. -/
def kernelSampleObjective (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (u : Θ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, F u (ξ i + h • z) * K z ∂volume

theorem kernelSampleObjective_def (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (u : Θ) :
    kernelSampleObjective K h ξ F u =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, F u (ξ i + h • z) * K z ∂volume := rfl

@[simp, grind =]
theorem kernelSampleObjective_apply (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (u : Θ) :
    kernelSampleObjective K h ξ F u =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, F u (ξ i + h • z) * K z ∂volume := rfl

/-- Optimal value $\theta_K^{(N)}$ of the kernel-smoothed problem over $U \subseteq \Theta$. -/
def kernelOptVal (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (U : Set Θ)
    (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) : ℝ := sInf (kernelSampleObjective K h ξ F '' U)

theorem kernelOptVal_def (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (U : Set Θ) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) :
    kernelOptVal K h ξ U F = sInf (kernelSampleObjective K h ξ F '' U) := rfl

/-- Optimal solution set $S_K^{(N)}$ of the kernel-smoothed problem over $U \subseteq \Theta$. -/
def kernelOptSet (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (U : Set Θ)
    (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) : Set Θ :=
  {u ∈ U | IsMinOn (kernelSampleObjective K h ξ F) U u}

theorem kernelOptSet_def (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (U : Set Θ) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) :
    kernelOptSet K h ξ U F = {u ∈ U | IsMinOn (kernelSampleObjective K h ξ F) U u} := rfl

@[simp, grind =]
theorem mem_kernelOptSet_iff {K : EuclideanSpace ℝ (Fin m) → ℝ} {h : ℝ} {N : ℕ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin m)} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {u : Θ} :
    u ∈ kernelOptSet K h ξ U F ↔ u ∈ U ∧ IsMinOn (kernelSampleObjective K h ξ F) U u := Iff.rfl

/-- Every minimizer in `kernelOptSet K h ξ U F` belongs to `U`. -/
theorem kernelOptSet_subset (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (U : Set Θ) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) :
    kernelOptSet K h ξ U F ⊆ U := fun _ hu ↦ hu.1

/-- Under `BddBelow`, `kernelOptVal K h ξ U F ≤ kernelSampleObjective K h ξ F u` for `u ∈ U`. -/
theorem kernelOptVal_le_kernelSampleObjective {K : EuclideanSpace ℝ (Fin m) → ℝ} {h : ℝ} {N : ℕ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin m)} {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbdd : BddBelow (kernelSampleObjective K h ξ F '' U)) {u : Θ} (hu : u ∈ U) :
    kernelOptVal K h ξ U F ≤ kernelSampleObjective K h ξ F u := csInf_le hbdd ⟨u, hu, rfl⟩

/-- Any common lower bound for `kernelSampleObjective K h ξ F` on nonempty `U` is
`≤ kernelOptVal`. -/
theorem le_kernelOptVal {K : EuclideanSpace ℝ (Fin m) → ℝ} {h : ℝ} {N : ℕ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin m)} {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hU : U.Nonempty) {c : ℝ} (hc : ∀ u ∈ U, c ≤ kernelSampleObjective K h ξ F u) :
    c ≤ kernelOptVal K h ξ U F :=
  le_csInf (hU.image _) <| by rintro _ ⟨u, hu, rfl⟩; exact hc u hu

/-- If `u ∈ kernelOptSet K h ξ U F`, then `kernelSampleObjective K h ξ F u = kernelOptVal`. -/
theorem kernelSampleObjective_eq_kernelOptVal_of_mem_kernelOptSet
    {K : EuclideanSpace ℝ (Fin m) → ℝ} {h : ℝ} {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin m)}
    {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {u : Θ}
    (hu : u ∈ kernelOptSet K h ξ U F) :
    kernelSampleObjective K h ξ F u = kernelOptVal K h ξ U F :=
  le_antisymm (le_kernelOptVal ⟨u, hu.1⟩ fun _ hv ↦ hu.2 hv)
    (kernelOptVal_le_kernelSampleObjective ⟨_, by rintro _ ⟨_, hv, rfl⟩; exact hu.2 hv⟩ hu.1)

/-- Nonemptiness of `kernelOptSet` on nonempty compact `U` under `ContinuousOn`. -/
theorem kernelOptSet_nonempty_of_isCompact [TopologicalSpace Θ]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} {h : ℝ} {N : ℕ} {ξ : Fin N → EuclideanSpace ℝ (Fin m)}
    {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} (hK : IsCompact U) (hU : U.Nonempty)
    (hcont : ContinuousOn (kernelSampleObjective K h ξ F) U) :
    (kernelOptSet K h ξ U F).Nonempty := hK.exists_isMinOn hU hcont

/-- Affine change of variables for Euclidean kernel integrals: for $h > 0$,
$\int_{\mathbb{R}^m} g(x + h z) K(z)\,dz = h^{-m} \int_{\mathbb{R}^m} g(y) K(h^{-1}(y - x))\,dy$. -/
theorem integral_add_smul_mul_eq_inv_pow_mul_integral (g K : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : 0 < h) :
    ∫ z, g (x + h • z) * K z ∂volume = (h ^ m)⁻¹ * ∫ y, g y * K (h⁻¹ • (y - x)) ∂volume := by
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ g (x + w) * K (h⁻¹ • w)
  calc
    ∫ z, g (x + h • z) * K z ∂volume
      = ∫ z, ψ (h • z) ∂volume :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by simp [ψ, inv_smul_smul₀ hh.ne'])
    _ = (h ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))⁻¹ • ∫ w, ψ w ∂volume :=
        Measure.integral_comp_smul_of_nonneg volume ψ h (hR := hh.le)
    _ = (h ^ m)⁻¹ * ∫ w, g (x + w) * K (h⁻¹ • w) ∂volume := by simp [ψ, smul_eq_mul]
    _ = (h ^ m)⁻¹ * ∫ y, g y * K (h⁻¹ • (y - x)) ∂volume := by
        congr 1
        simpa [add_sub_cancel_left] using
          integral_add_left_eq_self (μ := volume) (fun y ↦ g y * K (h⁻¹ • (y - x))) x

/-- Equivalence between the shifted-variable and convolution-density representations of the
kernel-smoothed sample objective for positive bandwidth $h > 0$. -/
theorem kernelSampleObjective_eq_inv_pow_sum_integral (K : EuclideanSpace ℝ (Fin m) → ℝ) {h : ℝ}
    (hh : 0 < h) {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin m))
    (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (u : Θ) :
    kernelSampleObjective K h ξ F u =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (h ^ m)⁻¹ * ∫ y, F u y * K (h⁻¹ • (y - ξ i)) ∂volume := by
  simp_rw [kernelSampleObjective_apply,
    integral_add_smul_mul_eq_inv_pow_mul_integral (F u) K _ hh]

/-- Rescaled kernel measure $d\nu_h(x) = h^{-m} K(x / h)\,dx$, defined cleanly for all $h \in
\mathbb{R}$ as the pushforward of `volume.withDensity (ENNReal.ofReal ∘ K)` along
$z \mapsto h z$. -/
def rescaledKernelMeasure (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  (volume.withDensity fun z ↦ ENNReal.ofReal (K z)).map fun z ↦ h • z

theorem rescaledKernelMeasure_def (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) :
    rescaledKernelMeasure K h =
      (volume.withDensity fun z ↦ ENNReal.ofReal (K z)).map fun z ↦ h • z := rfl

/-- At zero bandwidth $h = 0$, the rescaled kernel measure of a normalized nonnegative kernel
collapses to the Dirac point mass at $0$. -/
theorem rescaledKernelMeasure_zero {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_int_one : ∫ z, K z ∂volume = 1) :
    rescaledKernelMeasure K 0 = Measure.dirac 0 := by
  have hK_int : Integrable K volume := integrable_of_integral_eq_one hK_int_one
  have hprob : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (K z)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ hK_nonneg), hK_int_one,
      ENNReal.ofReal_one]⟩
  rw [rescaledKernelMeasure_def]
  have hzero : (fun z : EuclideanSpace ℝ (Fin m) ↦ (0 : ℝ) • z) = fun _ ↦ 0 := by ext; simp
  rw [hzero, Measure.map_const, measure_univ, one_smul]

end KernelEstimators

section RescaledKernelAPI

variable {Θ : Type*} {m : ℕ}

/-- If $K \ge 0$ and $\int K = 1$, then `rescaledKernelMeasure K h` is a Borel probability measure
for every $h \in \mathbb{R}$. -/
theorem isProbabilityMeasure_rescaledKernelMeasure {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int_one : ∫ z, K z ∂volume = 1) (h : ℝ) :
    IsProbabilityMeasure (rescaledKernelMeasure K h) := by
  have hK_int : Integrable K volume := integrable_of_integral_eq_one hK_int_one
  have hwd : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (K z)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ hK_nonneg), hK_int_one,
      ENNReal.ofReal_one]⟩
  rw [rescaledKernelMeasure_def]
  infer_instance

/-- Integrability transfer for `rescaledKernelMeasure`: for a nonnegative `AEMeasurable` kernel $K$
and `AEStronglyMeasurable` integrand $\varphi$, $\varphi$ is integrable under
`rescaledKernelMeasure K h` if and only if $z \mapsto \varphi(h z) K(z)$ is Lebesgue integrable. -/
theorem integrable_rescaledKernelMeasure_iff {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : AEMeasurable K volume) (h : ℝ)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : AEStronglyMeasurable φ (rescaledKernelMeasure K h)) :
    Integrable φ (rescaledKernelMeasure K h) ↔
      Integrable (fun z ↦ φ (h • z) * K z) volume := by
  have hsmul : AEMeasurable (fun z : EuclideanSpace ℝ (Fin m) ↦ h • z)
      (volume.withDensity fun z ↦ ENNReal.ofReal (K z)) :=
    (continuous_const_smul h).measurable.aemeasurable
  have hlt : ∀ᵐ z ∂volume, ENNReal.ofReal (K z) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [rescaledKernelMeasure_def, integrable_map_measure hφ hsmul,
    integrable_withDensity_iff_integrable_smul₀' hK_meas.ennreal_ofReal hlt]
  exact integrable_congr (ae_of_all _ fun z ↦ by
    simp [ENNReal.toReal_ofReal (hK_nonneg z), smul_eq_mul, mul_comm])

/-- Integral transfer formula for `rescaledKernelMeasure`: for $K \ge 0$ (`AEMeasurable`) and
$\varphi$ `AEStronglyMeasurable` under `rescaledKernelMeasure K h`,
$\int \varphi\,d\nu_h = \int \varphi(h z) K(z)\,dz$. -/
theorem integral_rescaledKernelMeasure {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : AEMeasurable K volume) (h : ℝ)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : AEStronglyMeasurable φ (rescaledKernelMeasure K h)) :
    ∫ x, φ x ∂rescaledKernelMeasure K h = ∫ z, φ (h • z) * K z ∂volume := by
  have hsmul : AEMeasurable (fun z : EuclideanSpace ℝ (Fin m) ↦ h • z)
      (volume.withDensity fun z ↦ ENNReal.ofReal (K z)) :=
    (continuous_const_smul h).measurable.aemeasurable
  have hlt : ∀ᵐ z ∂volume, ENNReal.ofReal (K z) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [rescaledKernelMeasure_def, integral_map hsmul hφ,
    integral_withDensity_eq_integral_toReal_smul₀ hK_meas.ennreal_ofReal hlt]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simp [ENNReal.toReal_ofReal (hK_nonneg z), smul_eq_mul, mul_comm])

/-- For nonzero bandwidth $h \ne 0$, $z \mapsto h z$ is a homeomorphism, so the integral transfer
formula holds unconditionally for every $\varphi : \mathbb{R}^m \to \mathbb{R}$. -/
theorem integral_rescaledKernelMeasure_of_ne_zero {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : AEMeasurable K volume) {h : ℝ} (hh : h ≠ 0)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ x, φ x ∂rescaledKernelMeasure K h = ∫ z, φ (h • z) * K z ∂volume := by
  let e : EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    (Homeomorph.smul (Units.mk0 h hh)).toMeasurableEquiv
  have hlt : ∀ᵐ z ∂volume, ENNReal.ofReal (K z) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ h • z) = e := rfl
  rw [rescaledKernelMeasure_def, heq, integral_map_equiv e φ,
    integral_withDensity_eq_integral_toReal_smul₀ hK_meas.ennreal_ofReal hlt]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simp [e, ENNReal.toReal_ofReal (hK_nonneg z), smul_eq_mul, mul_comm])

/-- Bridge between `smoothedSampleObjective (rescaledKernelMeasure K h)` and
`kernelSampleObjective K h` when $h \ne 0$. -/
theorem smoothedSampleObjective_rescaledKernelMeasure_eq_kernelSampleObjective_of_ne_zero
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_meas : AEMeasurable K volume) {h : ℝ} (hh : h ≠ 0) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (u : Θ) :
    smoothedSampleObjective (rescaledKernelMeasure K h) ξ F u =
      kernelSampleObjective K h ξ F u := by
  simp only [smoothedSampleObjective_apply, kernelSampleObjective_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    integral_rescaledKernelMeasure_of_ne_zero hK_nonneg hK_meas hh (fun z ↦ F u (ξ i + z)))

/-- Bridge between `smoothedSampleObjective (rescaledKernelMeasure K h)` and
`kernelSampleObjective K h` for arbitrary $h \in \mathbb{R}$ when $F(u, \cdot)$ is measurable. -/
theorem smoothedSampleObjective_rescaledKernelMeasure_eq_kernelSampleObjective
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_meas : AEMeasurable K volume) (h : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (u : Θ)
    (hFu : Measurable (F u)) :
    smoothedSampleObjective (rescaledKernelMeasure K h) ξ F u =
      kernelSampleObjective K h ξ F u := by
  simp only [smoothedSampleObjective_apply, kernelSampleObjective_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    integral_rescaledKernelMeasure hK_nonneg hK_meas h
      (hFu.comp (measurable_const_add (ξ i))).aestronglyMeasurable)

/-- Bridge between `smoothOptVal (rescaledKernelMeasure K h)` and `kernelOptVal K h` ($h \ne 0$). -/
theorem smoothOptVal_rescaledKernelMeasure_eq_kernelOptVal_of_ne_zero
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_meas : AEMeasurable K volume) {h : ℝ} (hh : h ≠ 0) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (U : Set Θ) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) :
    smoothOptVal (rescaledKernelMeasure K h) ξ U F = kernelOptVal K h ξ U F := by
  rw [smoothOptVal_def, kernelOptVal_def, show smoothedSampleObjective (rescaledKernelMeasure K h)
    ξ F = kernelSampleObjective K h ξ F from funext fun u ↦
      smoothedSampleObjective_rescaledKernelMeasure_eq_kernelSampleObjective_of_ne_zero hK_nonneg
        hK_meas hh ξ F u]

/-- Bridge between `smoothOptSet (rescaledKernelMeasure K h)` and `kernelOptSet K h` ($h \ne 0$). -/
theorem smoothOptSet_rescaledKernelMeasure_eq_kernelOptSet_of_ne_zero
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_meas : AEMeasurable K volume) {h : ℝ} (hh : h ≠ 0) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) (U : Set Θ) (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) :
    smoothOptSet (rescaledKernelMeasure K h) ξ U F = kernelOptSet K h ξ U F := by
  rw [smoothOptSet_def, kernelOptSet_def, show smoothedSampleObjective (rescaledKernelMeasure K h)
    ξ F = kernelSampleObjective K h ξ F from funext fun u ↦
      smoothedSampleObjective_rescaledKernelMeasure_eq_kernelSampleObjective_of_ne_zero hK_nonneg
        hK_meas hh ξ F u]

end RescaledKernelAPI

section CubeAndApproxIdentity

/-- Closed coordinate hypercube $[-a, a]^m \subseteq \mathbb{R}^m$ in `EuclideanSpace ℝ (Fin m)`. -/
def euclideanCube (m : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ j : Fin m, |x.ofLp j| ≤ a}

theorem euclideanCube_def (m : ℕ) (a : ℝ) :
    euclideanCube m a = {x | ∀ j : Fin m, |x.ofLp j| ≤ a} := rfl

@[simp, grind =]
theorem mem_euclideanCube_iff {m : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ euclideanCube m a ↔ ∀ j : Fin m, |x.ofLp j| ≤ a := Iff.rfl

/-- The coordinate cube `euclideanCube m a` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_euclideanCube (m : ℕ) (a : ℝ) : IsClosed (euclideanCube m a) := by
  have heq : euclideanCube m a = ⋂ j : Fin m, {x : EuclideanSpace ℝ (Fin m) | |x.ofLp j| ≤ a} := by
    ext; simp
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_le ((PiLp.continuous_apply 2 _ j).abs)
    continuous_const

/-- The coordinate cube `euclideanCube m a` is Borel measurable. -/
theorem measurableSet_euclideanCube (m : ℕ) (a : ℝ) : MeasurableSet (euclideanCube m a) :=
  (isClosed_euclideanCube m a).measurableSet

/-- Every vector of Euclidean norm at most $a$ belongs to `euclideanCube m a`. -/
theorem mem_euclideanCube_of_norm_le {m : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ a) : x ∈ euclideanCube m a :=
  fun j ↦ (Real.norm_eq_abs (x.ofLp j)).symm.trans_le ((PiLp.norm_apply_le x j).trans hx)

/-- Every vector in `euclideanCube m a` ($a \ge 0$) has Euclidean norm at most $\sqrt{m}\,a$. -/
theorem norm_le_sqrt_mul_of_mem_euclideanCube {m : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ euclideanCube m a) :
    ‖x‖ ≤ Real.sqrt m * a := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin m, ‖x.ofLp j‖ ^ 2 ≤ (m : ℝ) * a ^ 2 := by
    calc
      ∑ j : Fin m, ‖x.ofLp j‖ ^ 2 ≤ ∑ _j : Fin m, a ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
      _ = (m : ℝ) * a ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq ha])

/-- Monotonicity of `euclideanCube m a` in the half-width $a$. -/
theorem euclideanCube_mono {m : ℕ} {a b : ℝ} (hab : a ≤ b) :
    euclideanCube m a ⊆ euclideanCube m b := fun _ hx j ↦ (hx j).trans hab

/-- A sequence of Borel measures $\{\nu_N\}_{N \in \mathbb{N}}$ on $\mathbb{R}^m$ is a **proper
approximate convolution identity** if every $\nu_N$ is normalized ($\nu_N(\mathbb{R}^m) = 1$),
$\nu_N$ converges weakly to the Dirac point mass $\delta_0$ as $N \to \infty$, and for every
$a > 0$, $\lim_{N \to \infty} \nu_N(\mathbb{R}^m \setminus [-a, a]^m) = 0$. -/
def IsProperApproxConvIdentity {m : ℕ} (ν : ℕ → Measure (EuclideanSpace ℝ (Fin m))) : Prop :=
  (∀ N, IsProbabilityMeasure (ν N)) ∧
    (∀ g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ x, g x ∂ν N) atTop (𝓝 (g 0))) ∧
    (∀ a > 0, Tendsto (fun N ↦ (ν N).real (euclideanCube m a)ᶜ) atTop (𝓝 0))

theorem isProperApproxConvIdentity_def {m : ℕ}
    (ν : ℕ → Measure (EuclideanSpace ℝ (Fin m))) :
    IsProperApproxConvIdentity ν =
      ((∀ N, IsProbabilityMeasure (ν N)) ∧
        (∀ g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ,
          Tendsto (fun N ↦ ∫ x, g x ∂ν N) atTop (𝓝 (g 0))) ∧
        (∀ a > 0, Tendsto (fun N ↦ (ν N).real (euclideanCube m a)ᶜ) atTop (𝓝 0))) := rfl

@[simp, grind =]
theorem isProperApproxConvIdentity_iff {m : ℕ}
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin m))} :
    IsProperApproxConvIdentity ν ↔
      (∀ N, IsProbabilityMeasure (ν N)) ∧
        (∀ g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ,
          Tendsto (fun N ↦ ∫ x, g x ∂ν N) atTop (𝓝 (g 0))) ∧
        (∀ a > 0, Tendsto (fun N ↦ (ν N).real (euclideanCube m a)ᶜ) atTop (𝓝 0)) := Iff.rfl

/-- Characterization of `IsProperApproxConvIdentity` via bundled `ProbabilityMeasure` weak
convergence to `Measure.dirac 0`. -/
theorem isProperApproxConvIdentity_iff_tendsto_probabilityMeasure {m : ℕ}
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin m))} (hprob : ∀ N, IsProbabilityMeasure (ν N)) :
    IsProperApproxConvIdentity ν ↔
      Tendsto (fun N ↦ @Measure.toProbabilityMeasure _ _ (ν N) (hprob N))
        atTop (𝓝 (Measure.dirac 0).toProbabilityMeasure) := by
  rw [isProperApproxConvIdentity_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [Measure.coe_toProbabilityMeasure, integral_dirac]
  refine ⟨fun h ↦ h.2.1, fun hweak ↦ ⟨hprob, hweak, fun a ha ↦ ?_⟩⟩
  let c : ℝ → ℝ := fun t ↦ max 0 (min 1 (1 - |t| / a))
  have hc_cont : Continuous c :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const a)))
  have hc_nonneg : ∀ t, 0 ≤ c t := fun _ ↦ le_max_left _ _
  have hc_le_one : ∀ t, c t ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
  let φ_raw : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ ∏ j : Fin m, c (x.ofLp j)
  have hφ_cont : Continuous φ_raw := by fun_prop
  have hφ_nonneg : ∀ x, 0 ≤ φ_raw x :=
    fun x ↦ Finset.prod_nonneg fun j _ ↦ hc_nonneg (x.ofLp j)
  have hφ_le_one : ∀ x, φ_raw x ≤ 1 :=
    fun x ↦ Finset.prod_le_one₀ (fun j _ ↦ hc_nonneg (x.ofLp j)) (fun j _ ↦ hc_le_one (x.ofLp j))
  let φ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨φ_raw, hφ_cont⟩ 1 fun x y ↦ by
      rw [Real.dist_eq, ContinuousMap.coe_mk]
      exact abs_sub_le_iff.mpr ⟨by linarith [hφ_le_one x, hφ_nonneg y],
        by linarith [hφ_le_one y, hφ_nonneg x]⟩
  have hφ0 : φ 0 = 1 := by simp [φ, φ_raw, c]
  have hind_le : ∀ x : EuclideanSpace ℝ (Fin m),
      (euclideanCube m a)ᶜ.indicator (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) x ≤ 1 - φ x := by
    intro x
    by_cases hx : x ∈ euclideanCube m a
    · simpa [hx, φ] using hφ_le_one x
    · have hx' : x ∈ (euclideanCube m a)ᶜ := hx
      rw [indicator_of_mem hx']
      rw [mem_euclideanCube_iff] at hx
      push Not at hx
      obtain ⟨j₀, hj₀⟩ := hx
      have hcj₀ : c (x.ofLp j₀) = 0 :=
        max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ((one_le_div ha).mpr hj₀.le)))
      have hprod_zero : φ x = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) hcj₀
      linarith
  have hbound : ∀ N, (ν N).real (euclideanCube m a)ᶜ ≤ 1 - ∫ x, φ x ∂ν N := by
    intro N
    have hprobN : IsProbabilityMeasure (ν N) := hprob N
    have hmeas_compl : MeasurableSet (euclideanCube m a)ᶜ :=
      (measurableSet_euclideanCube m a).compl
    have hint_ind :
        Integrable ((euclideanCube m a)ᶜ.indicator (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)))
          (ν N) := (integrable_const (1 : ℝ)).indicator hmeas_compl
    have hint_φ : Integrable (fun x ↦ φ x) (ν N) := φ.integrable (μ := ν N)
    calc
      (ν N).real (euclideanCube m a)ᶜ
        = ∫ x, (euclideanCube m a)ᶜ.indicator (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) x ∂ν N :=
          (integral_indicator_one hmeas_compl).symm
      _ ≤ ∫ x, (1 - φ x) ∂ν N := integral_mono hint_ind ((integrable_const (1 : ℝ)).sub hint_φ)
          hind_le
      _ = (∫ _x, (1 : ℝ) ∂ν N) - ∫ x, φ x ∂ν N := integral_sub (integrable_const (1 : ℝ)) hint_φ
      _ = 1 - ∫ x, φ x ∂ν N := by simp
  have htend_rhs : Tendsto (fun N ↦ 1 - ∫ x, φ x ∂ν N) atTop (𝓝 0) := by
    simpa [hφ0] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hweak φ)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbound htend_rhs

/-- Rescaling a probability density kernel $K \ge 0$ ($\int_{\mathbb{R}^m} K = 1$) by bandwidths
$h_N \to 0$ yields a proper approximate convolution identity `rescaledKernelMeasure K (h N)`. -/
theorem isProperApproxConvIdentity_rescaledKernelMeasure
    {m : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_meas : AEStronglyMeasurable K volume) (hK_int_one : ∫ z, K z ∂volume = 1)
    {h : ℕ → ℝ} (hh_tendsto : Tendsto h atTop (𝓝 0)) :
    IsProperApproxConvIdentity (fun N ↦ rescaledKernelMeasure K (h N)) := by
  have hprob : ∀ N, IsProbabilityMeasure (rescaledKernelMeasure K (h N)) :=
    fun N ↦ isProbabilityMeasure_rescaledKernelMeasure hK_nonneg hK_int_one (h N)
  rw [isProperApproxConvIdentity_iff_tendsto_probabilityMeasure hprob,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  simp only [Measure.coe_toProbabilityMeasure, integral_dirac]
  have hK_int : Integrable K volume := integrable_of_integral_eq_one hK_int_one
  have heq : ∀ N, ∫ x, g x ∂rescaledKernelMeasure K (h N) = ∫ z, g (h N • z) * K z ∂volume :=
    fun N ↦ integral_rescaledKernelMeasure hK_nonneg hK_meas.aemeasurable (h N)
      g.continuous.aestronglyMeasurable
  simp_rw [heq]
  have hlim_zero : g 0 = ∫ z, g 0 * K z ∂volume := by
    rw [integral_const_mul, hK_int_one, mul_one]
  rw [hlim_zero]
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖g‖ * K z)
    (fun N ↦ ((g.continuous.comp (continuous_const_smul (h N))).aestronglyMeasurable).mul hK_meas)
    (hK_int.const_mul ‖g‖) (fun N ↦ ?_) ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg z)]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm (h N • z)) (hK_nonneg z)
  · filter_upwards with z
    have hsmul : Tendsto (fun N ↦ h N • z) atTop (𝓝 0) := by simpa using hh_tendsto.smul_const z
    exact ((g.continuous.tendsto 0).comp hsmul).mul_const (K z)

end CubeAndApproxIdentity

section ExcessDist

variable {Θ : Type*} [PseudoMetricSpace Θ]

/-- Excess set deviation $\mathsf{D}(A, B) = \sup_{x \in A} \inf_{y \in B} d(x, y)$ of $A$ from
$B$ ($0$ when $A = \emptyset$ or $B = \emptyset$ by Mathlib's totalized conventions). -/
def excessDist (A B : Set Θ) : ℝ := sSup ((fun x ↦ Metric.infDist x B) '' A)

theorem excessDist_def (A B : Set Θ) :
    excessDist A B = sSup ((fun x ↦ Metric.infDist x B) '' A) := rfl

@[simp]
theorem excessDist_empty_left (B : Set Θ) : excessDist (∅ : Set Θ) B = 0 := by simp [excessDist_def]

@[simp]
theorem excessDist_empty_right (A : Set Θ) : excessDist A (∅ : Set Θ) = 0 := by
  refine le_antisymm ?_ (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ Metric.infDist_nonneg)
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [excessDist_def]
  · refine csSup_le (hAne.image _) ?_; rintro _ ⟨_, _, rfl⟩; simp

/-- The excess set deviation `excessDist A B` is always nonnegative. -/
theorem excessDist_nonneg (A B : Set Θ) : 0 ≤ excessDist A B :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ Metric.infDist_nonneg

/-- On a compact set `A`, `Metric.infDist x B ≤ excessDist A B` for every `x ∈ A`. -/
theorem infDist_le_excessDist {A B : Set Θ} (hA : IsCompact A) {x : Θ} (hx : x ∈ A) :
    Metric.infDist x B ≤ excessDist A B :=
  le_csSup (hA.image (Metric.continuous_infDist_pt B)).bddAbove ⟨x, hx, rfl⟩

/-- On a nonempty compact set `A`, `excessDist A B ≤ c` iff `Metric.infDist x B ≤ c` on `A`. -/
theorem excessDist_le_iff {A B : Set Θ} (hA : IsCompact A) (hAne : A.Nonempty) {c : ℝ} :
    excessDist A B ≤ c ↔ ∀ x ∈ A, Metric.infDist x B ≤ c := by
  rw [excessDist_def, csSup_le_iff (hA.image (Metric.continuous_infDist_pt B)).bddAbove
    (hAne.image _)]; simp

end ExcessDist

end Papers.arxiv_2103_07553
end
