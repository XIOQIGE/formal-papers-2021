module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Numerical solution
   of the heat conduction problem with memory", arXiv:2111.14090 (v1),
   https://arxiv.org/abs/2111.14090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2111_14090.LocalEvolution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Single-Mode Memory Hierarchy and Higher-Order Evolution Equations

Formalization under standard Lean axioms of the single-exponential (`m = l = 1`) local evolution
system and the four classes of generalized heat conduction models in the first part of Section 5 of
Petr N. Vabishchevich, *"Numerical solution of the heat conduction problem with memory"*
(`arXiv:2111.14090v1`), over an arbitrary real inner product / Hilbert space `H`.

## Main declarations

* `Papers.arxiv_2111_14090.expSumKernel_fin_one`,
  `Papers.arxiv_2111_14090.IsSingleModeCauchySolution`,
  `Papers.arxiv_2111_14090.isSingleModeCauchySolution_iff_isLocalCauchySolution`,
  `Papers.arxiv_2111_14090.isVolterraCauchySolution_singleMode_iff`,
  `Papers.arxiv_2111_14090.singleMode_cauchy_stability`: single-exponential relaxation kernel,
  half-line Cauchy system for `(u, v, w)`, exact equivalence with `IsLocalCauchySolution` at
  `m = l = 1` and with the single-exponential Volterra problem, and composite energy stability.
* `Papers.arxiv_2111_14090.IsGlobalSingleModeSolution`,
  `Papers.arxiv_2111_14090.existsUnique_isGlobalSingleModeSolution`,
  `Papers.arxiv_2111_14090.IsGlobalSingleModeSolution.unique`,
  `Papers.arxiv_2111_14090.IsGlobalSingleModeSolution.contDiff`,
  `Papers.arxiv_2111_14090.IsGlobalSingleModeSolution.contDiff_infty`: global differentiable
  single-mode evolution system on `ℝ`, global existence and uniqueness on complete Hilbert spaces,
  and inductive higher-regularity bootstrap (`ContDiff ℝ k f → ContDiff ℝ (k + 1)`).
* `Papers.arxiv_2111_14090.IsGlobalSingleModeSolution.classical_heat_eq`,
  `Papers.arxiv_2111_14090.singleMode_classical_iff`,
  `Papers.arxiv_2111_14090.existsUnique_classical_heat_solution`: Class 1 (`α = 0, β = 0`)
  classical memoryless thermal conductivity equation `u' + A u = f` and its two-way equivalence with
  the decoupled single-mode system.
* `Papers.arxiv_2111_14090.fluxMemory_telegraph_eq`,
  `Papers.arxiv_2111_14090.fluxMemory_telegraph_iff`,
  `Papers.arxiv_2111_14090.existsUnique_fluxMemory_telegraph_solution`,
  `Papers.arxiv_2111_14090.not_classical_heat_of_fluxMemory`: Class 2 (`β = 0`) damped telegraph
  equation `u'' + (μ + A) u' + (μ + α) A u = f' + μ f` with initial velocity `u'(0) = f(0) - A u₀`,
  two-way equivalence via exponential-history reconstruction, global unique solvability, and
  structural separation from classical heat conduction when `α ≠ 0` and `A u₀ ≠ 0`.
* `Papers.arxiv_2111_14090.capacityMemoryInitialVel`,
  `Papers.arxiv_2111_14090.capacityMemory_telegraph_eq`,
  `Papers.arxiv_2111_14090.capacityMemory_telegraph_iff`,
  `Papers.arxiv_2111_14090.existsUnique_capacityMemory_telegraph_solution`,
  `Papers.arxiv_2111_14090.not_classical_heat_of_capacityMemory`: Class 3 (`α = 0`) heat-capacity
  memory telegraph equation `u'' + (β + ν + A) u' + ν A u = f' + ν f` with initial velocity
  `u₁ = f(0) - (β + A) u₀`, two-way equivalence, global unique solvability, and structural
  separation from classical heat conduction when `β ≠ 0` and `u₀ ≠ 0`.
* `Papers.arxiv_2111_14090.generalMemoryInitialAccel`,
  `Papers.arxiv_2111_14090.generalMemory_thirdOrder_eq`,
  `Papers.arxiv_2111_14090.generalMemory_thirdOrder_iff`,
  `Papers.arxiv_2111_14090.existsUnique_generalMemory_thirdOrder_solution`,
  `Papers.arxiv_2111_14090.exists_infiniteDimensional_singleMode_hierarchy_witness`: Class 4
  general third-order evolutionary equation with initial acceleration
  `u''(0) = f'(0) - (β + A) u₁ + (β ν - α A) u₀`, two-way transition between the third-order
  equation and the first-order system, global unique solvability, and an infinite-dimensional
  Hilbert-space witness inhabiting all four model classes simultaneously.

## Source correspondence

* Section 5 `\label{s:5}`, single-exponential kernels and Equations `\label{5.1}`--`\label{5.4}`
  (`arxiv.tex` lines 401--423): `expSumKernel_fin_one`, `IsSingleModeCauchySolution`,
  `isSingleModeCauchySolution_iff_isLocalCauchySolution`, `isVolterraCauchySolution_singleMode_iff`,
  `singleMode_cauchy_stability`, `IsGlobalSingleModeSolution`,
  `existsUnique_isGlobalSingleModeSolution`, `IsGlobalSingleModeSolution.contDiff`.
* Model Class 1 — Classical thermal conductivity (`arxiv.tex` lines 426--429):
  `IsSingleModeCauchySolution.classical_heat_eq`, `IsGlobalSingleModeSolution.classical_heat_eq`,
  `singleMode_classical_iff`, `existsUnique_classical_heat_solution`.
* Model Class 2 — Heat flux memory (`arxiv.tex` lines 430--439): `fluxMemory_telegraph_eq`,
  `isGlobalSingleModeSolution_of_fluxMemory_telegraph`, `fluxMemory_telegraph_iff`,
  `existsUnique_fluxMemory_telegraph_solution`, `not_classical_heat_on_Ioi_of_fluxMemory`,
  `not_classical_heat_of_fluxMemory`.
* Model Class 3 — Heat capacity memory (`arxiv.tex` lines 440--449): `capacityMemoryInitialVel`,
  `capacityMemory_telegraph_eq`, `isGlobalSingleModeSolution_of_capacityMemory_telegraph`,
  `capacityMemory_telegraph_iff`, `existsUnique_capacityMemory_telegraph_solution`,
  `not_classical_heat_of_capacityMemory`.
* Model Class 4 — General third-order evolutionary equation (`arxiv.tex` lines 450--466):
  `generalMemoryInitialAccel`, `generalMemory_thirdOrder_eq`,
  `isGlobalSingleModeSolution_of_generalMemory_thirdOrder`, `generalMemory_thirdOrder_iff`,
  `existsUnique_generalMemory_thirdOrder_solution`,
  `exists_infiniteDimensional_singleMode_hierarchy_witness`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2111_14090

/-! ### 1. Single-Exponential Kernel and Half-Line Single-Mode Cauchy System -/

section SingleModeCauchy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- With a single exponential mode (`m = 1`), `expSumKernel` reduces to `α * exp (-μ * t)`. -/
@[simp] theorem expSumKernel_fin_one (α μ : ℝ) (t : ℝ) :
    expSumKernel (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ μ) t = α * Real.exp (-μ * t) := by
  simp [expSumKernel_def]

/-- Function-level form of `expSumKernel_fin_one`. -/
theorem expSumKernel_fin_one_fun (α μ : ℝ) :
    expSumKernel (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ μ) = fun t ↦ α * Real.exp (-μ * t) :=
  funext (expSumKernel_fin_one α μ)

/-- Squared composite memory energy norm specialized to a single flux mode and single capacity
mode (`m = l = 1`). -/
@[simp] theorem memoryEnergyNormSq_fin_one (A : H →L[ℝ] H) (α β ν : ℝ) (u v w : H) :
    memoryEnergyNormSq A (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ ν)
      u (fun _ ↦ v) (fun _ ↦ w) =
      ‖u‖ ^ 2 + α * A.deformedNorm v ^ 2 + β * ν * ‖w‖ ^ 2 := by
  simp [memoryEnergyNormSq_def]

/-- Composite memory energy norm specialized to a single flux mode and single capacity mode
(`m = l = 1`). -/
@[simp] theorem memoryEnergyNorm_fin_one (A : H →L[ℝ] H) (α β ν : ℝ) (u v w : H) :
    memoryEnergyNorm A (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ ν)
      u (fun _ ↦ v) (fun _ ↦ w) =
      Real.sqrt (‖u‖ ^ 2 + α * A.deformedNorm v ^ 2 + β * ν * ‖w‖ ^ 2) := by
  rw [memoryEnergyNorm_def, memoryEnergyNormSq_fin_one]

/-- Classical solution on `[0, ∞)` of the single-exponential (`m = l = 1`) local evolution Cauchy
system for temperature `u` and auxiliary memory histories `v` and `w`. -/
def IsSingleModeCauchySolution (A : H →L[ℝ] H) (α μ β ν : ℝ)
    (u₀ : H) (f u v w : ℝ → H) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧ ContinuousOn w (Set.Ici 0) ∧
    (∀ t > 0, DifferentiableAt ℝ u t) ∧ (∀ t > 0, DifferentiableAt ℝ v t) ∧
    (∀ t > 0, DifferentiableAt ℝ w t) ∧
    (∀ t > 0, deriv v t + μ • v t - u t = 0) ∧
    (∀ t > 0, deriv w t + ν • w t - u t = 0) ∧
    (∀ t > 0, deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) = f t) ∧
    u 0 = u₀ ∧ v 0 = 0 ∧ w 0 = 0

/-- Definitional unfolding of `IsSingleModeCauchySolution`. -/
theorem isSingleModeCauchySolution_def (A : H →L[ℝ] H) (α μ β ν : ℝ)
    (u₀ : H) (f u v w : ℝ → H) :
    IsSingleModeCauchySolution A α μ β ν u₀ f u v w =
      (ContinuousOn u (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧ ContinuousOn w (Set.Ici 0) ∧
        (∀ t > 0, DifferentiableAt ℝ u t) ∧ (∀ t > 0, DifferentiableAt ℝ v t) ∧
        (∀ t > 0, DifferentiableAt ℝ w t) ∧
        (∀ t > 0, deriv v t + μ • v t - u t = 0) ∧
        (∀ t > 0, deriv w t + ν • w t - u t = 0) ∧
        (∀ t > 0, deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) = f t) ∧
        u 0 = u₀ ∧ v 0 = 0 ∧ w 0 = 0) := rfl

/-- Logical characterization of `IsSingleModeCauchySolution`. -/
theorem isSingleModeCauchySolution_iff {A : H →L[ℝ] H} {α μ β ν : ℝ}
    {u₀ : H} {f u v w : ℝ → H} :
    IsSingleModeCauchySolution A α μ β ν u₀ f u v w ↔
      ContinuousOn u (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧ ContinuousOn w (Set.Ici 0) ∧
        (∀ t > 0, DifferentiableAt ℝ u t) ∧ (∀ t > 0, DifferentiableAt ℝ v t) ∧
        (∀ t > 0, DifferentiableAt ℝ w t) ∧
        (∀ t > 0, deriv v t + μ • v t - u t = 0) ∧
        (∀ t > 0, deriv w t + ν • w t - u t = 0) ∧
        (∀ t > 0, deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) = f t) ∧
        u 0 = u₀ ∧ v 0 = 0 ∧ w 0 = 0 := Iff.rfl

/-- Exact equivalence between `IsSingleModeCauchySolution` and `IsLocalCauchySolution` with
`m = l = 1` modes. -/
theorem isSingleModeCauchySolution_iff_isLocalCauchySolution
    (A : H →L[ℝ] H) (α μ β ν : ℝ) (u₀ : H) (f u v w : ℝ → H) :
    IsSingleModeCauchySolution A α μ β ν u₀ f u v w ↔
      IsLocalCauchySolution A (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ μ)
        (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ ν) u₀ f u (fun _ ↦ v) (fun _ ↦ w) := by
  rw [isSingleModeCauchySolution_iff, isLocalCauchySolution_iff]
  simp

namespace IsSingleModeCauchySolution

variable {A : H →L[ℝ] H} {α μ β ν : ℝ} {u₀ : H} {f u v w : ℝ → H}

/-- Convert a single-mode Cauchy solution into the `Fin 1`-indexed `IsLocalCauchySolution`. -/
theorem toIsLocalCauchySolution (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) :
    IsLocalCauchySolution A (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ μ)
      (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ ν) u₀ f u (fun _ ↦ v) (fun _ ↦ w) :=
  (isSingleModeCauchySolution_iff_isLocalCauchySolution A α μ β ν u₀ f u v w).mp h

/-- Continuity of `u` on `[0, ∞)`. -/
theorem continuousOn_u (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) :
    ContinuousOn u (Set.Ici 0) := h.1
/-- Continuity of `v` on `[0, ∞)`. -/
theorem continuousOn_v (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) :
    ContinuousOn v (Set.Ici 0) := h.2.1
/-- Continuity of `w` on `[0, ∞)`. -/
theorem continuousOn_w (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) :
    ContinuousOn w (Set.Ici 0) := h.2.2.1
/-- Differentiability of `u` at `t > 0`. -/
theorem differentiableAt_u (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ u t := h.2.2.2.1 t ht
/-- Differentiability of `v` at `t > 0`. -/
theorem differentiableAt_v (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ v t := h.2.2.2.2.1 t ht
/-- Differentiability of `w` at `t > 0`. -/
theorem differentiableAt_w (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ w t := h.2.2.2.2.2.1 t ht
/-- Auxiliary heat-flux memory ODE `deriv v t + μ • v t - u t = 0` for `t > 0`. -/
theorem eq_v (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    deriv v t + μ • v t - u t = 0 := h.2.2.2.2.2.2.1 t ht
/-- Auxiliary heat-capacity memory ODE `deriv w t + ν • w t - u t = 0` for `t > 0`. -/
theorem eq_w (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    deriv w t + ν • w t - u t = 0 := h.2.2.2.2.2.2.2.1 t ht
/-- Primary single-mode evolution equation for `u` at `t > 0`. -/
theorem eq_u (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) = f t :=
  h.2.2.2.2.2.2.2.2.1 t ht
/-- Initial condition `u 0 = u₀`. -/
theorem init_u (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) : u 0 = u₀ :=
  h.2.2.2.2.2.2.2.2.2.1
/-- Homogeneous initial condition `v 0 = 0`. -/
theorem init_v (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) : v 0 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.1
/-- Homogeneous initial condition `w 0 = 0`. -/
theorem init_w (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) : w 0 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2

/-- Explicit `HasDerivAt` form of the `v` equation at `t > 0`. -/
theorem hasDerivAt_v (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    HasDerivAt v (u t - μ • v t) t :=
  h.toIsLocalCauchySolution.hasDerivAt_v 0 ht

/-- Explicit `HasDerivAt` form of the `w` equation at `t > 0`. -/
theorem hasDerivAt_w (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    HasDerivAt w (u t - ν • w t) t :=
  h.toIsLocalCauchySolution.hasDerivAt_w 0 ht

/-- Explicit `HasDerivAt` form of the `u` equation at `t > 0`. -/
theorem hasDerivAt_u (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 < t) :
    HasDerivAt u (f t - β • u t - A (u t) + (β * ν) • w t - α • A (v t)) t := by
  simpa using h.toIsLocalCauchySolution.hasDerivAt_u ht

/-- Every single-mode Cauchy solution on a complete Hilbert space satisfies
`v t = expHistoryIntegral μ u t` for all `t ≥ 0`. -/
theorem eq_expHistoryIntegral_v [CompleteSpace H]
    (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 ≤ t) :
    v t = expHistoryIntegral μ u t :=
  h.toIsLocalCauchySolution.eq_expHistoryIntegral_v 0 ht

/-- Every single-mode Cauchy solution on a complete Hilbert space satisfies
`w t = expHistoryIntegral ν u t` for all `t ≥ 0`. -/
theorem eq_expHistoryIntegral_w [CompleteSpace H]
    (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) {t : ℝ} (ht : 0 ≤ t) :
    w t = expHistoryIntegral ν u t :=
  h.toIsLocalCauchySolution.eq_expHistoryIntegral_w 0 ht

/-- Every single-mode Cauchy solution on a complete Hilbert space yields a solution of the
single-exponential Volterra integrodifferential Cauchy problem. -/
theorem isVolterraCauchySolution [CompleteSpace H]
    (h : IsSingleModeCauchySolution A α μ β ν u₀ f u v w) :
    IsVolterraCauchySolution A (fun t ↦ α * Real.exp (-μ * t))
      (fun t ↦ β * Real.exp (-ν * t)) u₀ f u := by
  rw [← expSumKernel_fin_one_fun α μ, ← expSumKernel_fin_one_fun β ν]
  exact h.toIsLocalCauchySolution.isVolterraCauchySolution

end IsSingleModeCauchySolution

/-- Two-way equivalence on a complete Hilbert space between the Volterra Cauchy problem with single
exponential kernels `α * exp (-μ t)` and `β * exp (-ν t)` and the single-mode Cauchy system with
exponential-history auxiliary functions. -/
theorem isVolterraCauchySolution_singleMode_iff [CompleteSpace H]
    (A : H →L[ℝ] H) (α μ β ν : ℝ) (u₀ : H) (f u : ℝ → H) :
    IsVolterraCauchySolution A (fun t ↦ α * Real.exp (-μ * t))
      (fun t ↦ β * Real.exp (-ν * t)) u₀ f u ↔
      IsSingleModeCauchySolution A α μ β ν u₀ f u
        (expHistoryIntegral μ u) (expHistoryIntegral ν u) := by
  rw [← expSumKernel_fin_one_fun α μ, ← expSumKernel_fin_one_fun β ν,
    isVolterraCauchySolution_expSumKernel_iff, isSingleModeCauchySolution_iff_isLocalCauchySolution]

/-- Existential two-way equivalence between the single-exponential Volterra Cauchy problem and the
single-mode local Cauchy system. -/
theorem isVolterraCauchySolution_singleMode_iff_exists [CompleteSpace H]
    (A : H →L[ℝ] H) (α μ β ν : ℝ) (u₀ : H) (f u : ℝ → H) :
    IsVolterraCauchySolution A (fun t ↦ α * Real.exp (-μ * t))
      (fun t ↦ β * Real.exp (-ν * t)) u₀ f u ↔
      ∃ v w : ℝ → H, IsSingleModeCauchySolution A α μ β ν u₀ f u v w :=
  ⟨fun h ↦ ⟨_, _, (isVolterraCauchySolution_singleMode_iff A α μ β ν u₀ f u).mp h⟩,
    fun ⟨_, _, h⟩ ↦ h.isVolterraCauchySolution⟩

/-- **A priori composite energy stability for the single-mode Cauchy system**: when `A` is positive
and `α, μ, β, ν > 0`, every solution `(u, v, w)` satisfies
`√(‖u(t)‖² + α ‖v(t)‖_A² + β ν ‖w(t)‖²) ≤ ‖u₀‖ + ∫₀ᵗ ‖f(s)‖ ds` for all `t ≥ 0`. -/
theorem singleMode_cauchy_stability {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ β ν : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hβ : 0 < β) (hν : 0 < ν)
    {u₀ : H} {f u v w : ℝ → H}
    (hsol : IsSingleModeCauchySolution A α μ β ν u₀ f u v w)
    {t : ℝ} (ht : 0 ≤ t) (hf : MeasureTheory.IntegrableOn (fun s ↦ ‖f s‖) (Set.Icc 0 t)) :
    Real.sqrt (‖u t‖ ^ 2 + α * A.deformedNorm (v t) ^ 2 + β * ν * ‖w t‖ ^ 2) ≤
      ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ := by
  rw [← memoryEnergyNorm_fin_one]
  exact local_cauchy_stability hA (fun _ ↦ hα) (fun _ ↦ hμ) (fun _ ↦ hβ) (fun _ ↦ hν)
    hsol.toIsLocalCauchySolution ht hf

/-- Component temperature bound `‖u(t)‖ ≤ ‖u₀‖ + ∫₀ᵗ ‖f(s)‖ ds` for the single-mode Cauchy
system under positive `A` and strictly positive memory parameters. -/
theorem singleMode_norm_solution_le {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ β ν : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hβ : 0 < β) (hν : 0 < ν)
    {u₀ : H} {f u v w : ℝ → H}
    (hsol : IsSingleModeCauchySolution A α μ β ν u₀ f u v w)
    {t : ℝ} (ht : 0 ≤ t) (hf : MeasureTheory.IntegrableOn (fun s ↦ ‖f s‖) (Set.Icc 0 t)) :
    ‖u t‖ ≤ ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ :=
  norm_solution_le_initial_add_integral hA (fun _ ↦ hα) (fun _ ↦ hμ) (fun _ ↦ hβ) (fun _ ↦ hν)
    hsol.toIsLocalCauchySolution ht hf

/-- Uniqueness on `[0, ∞)` of solutions to the single-mode Cauchy system when `A` is positive and
strictly positive on nonzero vectors, with `α, μ, β, ν > 0`. -/
theorem singleMode_cauchy_solution_unique {A : H →L[ℝ] H} (hA : A.IsPositive)
    (hA_pos : ∀ x : H, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ)
    {α μ β ν : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hβ : 0 < β) (hν : 0 < ν)
    {u₀ : H} {f u₁ u₂ v₁ v₂ w₁ w₂ : ℝ → H}
    (h₁ : IsSingleModeCauchySolution A α μ β ν u₀ f u₁ v₁ w₁)
    (h₂ : IsSingleModeCauchySolution A α μ β ν u₀ f u₂ v₂ w₂) {t : ℝ} (ht : 0 ≤ t) :
    u₁ t = u₂ t ∧ v₁ t = v₂ t ∧ w₁ t = w₂ t := by
  obtain ⟨hu, hv, hw⟩ := local_cauchy_solution_unique hA hA_pos
    (fun _ ↦ hα) (fun _ ↦ hμ) (fun _ ↦ hβ) (fun _ ↦ hν)
    h₁.toIsLocalCauchySolution h₂.toIsLocalCauchySolution ht
  exact ⟨hu, hv 0, hw 0⟩

end SingleModeCauchy

/-! ### 2. Global Single-Mode System, Integrating-Factor Uniqueness, and `C^k` Bootstrap -/

section GlobalSingleMode

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integrating-factor uniqueness on all of `ℝ`: any solution of `R'(t) = -μ • R(t)` with
`R(0) = 0` vanishes identically. -/
private theorem eq_zero_of_hasDerivAt_neg_smul {μ : ℝ} {R : ℝ → H}
    (hR0 : R 0 = 0) (hR : ∀ t, HasDerivAt R (-(μ • R t)) t) (t : ℝ) : R t = 0 := by
  let φ : ℝ → H := fun s ↦ Real.exp (μ * s) • R s
  have hφ (s : ℝ) : HasDerivAt φ 0 s := by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (μ * τ)) (Real.exp (μ * s) * μ) s :=
      (((hasDerivAt_id' s).const_mul μ).exp).congr_deriv (by ring)
    refine (hexp.smul (hR s)).congr_deriv ?_
    rw [smul_neg, ← mul_smul, mul_comm (Real.exp (μ * s)) μ, mul_smul, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt)
    (fun s ↦ (hφ s).deriv) t 0
  dsimp [φ] at hconst
  rw [hR0, smul_zero] at hconst
  exact (smul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero _)

private theorem contDiff_nat_succ_iff_deriv {g : ℝ → H} {m : ℕ} :
    ContDiff ℝ (m + 1 : ℕ) g ↔ Differentiable ℝ g ∧ ContDiff ℝ m (deriv g) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  simp

private theorem hasDerivAt_iteratedDeriv {g : ℝ → H} {m : ℕ} {n : ℕ∞ω}
    (hg : ContDiff ℝ n g) (hmn : (m : ℕ∞ω) < n) (t : ℝ) :
    HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t := by
  rw [iteratedDeriv_succ]
  exact (hg.differentiable_iteratedDeriv m hmn t).hasDerivAt

/-- Global differentiable solution on all of `ℝ` of the single-exponential (`m = l = 1`) local
evolution system, ensuring well-defined classical derivatives at `t = 0` for the higher-order
initial value reductions. -/
def IsGlobalSingleModeSolution (A : H →L[ℝ] H) (α μ β ν : ℝ)
    (u₀ : H) (f u v w : ℝ → H) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ w ∧
    (∀ t, deriv v t + μ • v t - u t = 0) ∧
    (∀ t, deriv w t + ν • w t - u t = 0) ∧
    (∀ t, deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) = f t) ∧
    u 0 = u₀ ∧ v 0 = 0 ∧ w 0 = 0

/-- Definitional unfolding of `IsGlobalSingleModeSolution`. -/
theorem isGlobalSingleModeSolution_def (A : H →L[ℝ] H) (α μ β ν : ℝ)
    (u₀ : H) (f u v w : ℝ → H) :
    IsGlobalSingleModeSolution A α μ β ν u₀ f u v w =
      (Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ w ∧
        (∀ t, deriv v t + μ • v t - u t = 0) ∧
        (∀ t, deriv w t + ν • w t - u t = 0) ∧
        (∀ t, deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) = f t) ∧
        u 0 = u₀ ∧ v 0 = 0 ∧ w 0 = 0) := rfl

/-- Logical characterization of `IsGlobalSingleModeSolution`. -/
theorem isGlobalSingleModeSolution_iff {A : H →L[ℝ] H} {α μ β ν : ℝ}
    {u₀ : H} {f u v w : ℝ → H} :
    IsGlobalSingleModeSolution A α μ β ν u₀ f u v w ↔
      Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ w ∧
        (∀ t, deriv v t + μ • v t - u t = 0) ∧
        (∀ t, deriv w t + ν • w t - u t = 0) ∧
        (∀ t, deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) = f t) ∧
        u 0 = u₀ ∧ v 0 = 0 ∧ w 0 = 0 := Iff.rfl

namespace IsGlobalSingleModeSolution

variable {A : H →L[ℝ] H} {α μ β ν : ℝ} {u₀ : H} {f u v w : ℝ → H}

/-- Global differentiability of `u`. -/
theorem differentiable_u (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) :
    Differentiable ℝ u := h.1
/-- Global differentiability of `v`. -/
theorem differentiable_v (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) :
    Differentiable ℝ v := h.2.1
/-- Global differentiability of `w`. -/
theorem differentiable_w (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) :
    Differentiable ℝ w := h.2.2.1
/-- Global continuity of `u`. -/
theorem continuous_u (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) :
    Continuous u := h.differentiable_u.continuous
/-- Global continuity of `v`. -/
theorem continuous_v (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) :
    Continuous v := h.differentiable_v.continuous
/-- Global continuity of `w`. -/
theorem continuous_w (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) :
    Continuous w := h.differentiable_w.continuous
/-- Auxiliary ODE `deriv v t + μ • v t - u t = 0` for all `t : ℝ`. -/
theorem eq_v (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    deriv v t + μ • v t - u t = 0 := h.2.2.2.1 t
/-- Auxiliary ODE `deriv w t + ν • w t - u t = 0` for all `t : ℝ`. -/
theorem eq_w (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    deriv w t + ν • w t - u t = 0 := h.2.2.2.2.1 t
/-- Primary evolution equation for `u` at all `t : ℝ`. -/
theorem eq_u (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) = f t := h.2.2.2.2.2.1 t
/-- Initial condition `u 0 = u₀`. -/
theorem init_u (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) : u 0 = u₀ :=
  h.2.2.2.2.2.2.1
/-- Homogeneous initial condition `v 0 = 0`. -/
theorem init_v (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) : v 0 = 0 :=
  h.2.2.2.2.2.2.2.1
/-- Homogeneous initial condition `w 0 = 0`. -/
theorem init_w (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) : w 0 = 0 :=
  h.2.2.2.2.2.2.2.2

/-- Explicit formula for `deriv v t` at any `t : ℝ`. -/
theorem deriv_v_eq (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    deriv v t = u t - μ • v t :=
  eq_of_sub_eq_zero <| by
    calc deriv v t - (u t - μ • v t) = deriv v t + μ • v t - u t := by abel
      _ = 0 := h.eq_v t

/-- Explicit formula for `deriv w t` at any `t : ℝ`. -/
theorem deriv_w_eq (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    deriv w t = u t - ν • w t :=
  eq_of_sub_eq_zero <| by
    calc deriv w t - (u t - ν • w t) = deriv w t + ν • w t - u t := by abel
      _ = 0 := h.eq_w t

/-- Explicit formula for `deriv u t` at any `t : ℝ`. -/
theorem deriv_u_eq (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    deriv u t = f t - β • u t - A (u t) + (β * ν) • w t - α • A (v t) :=
  eq_of_sub_eq_zero <| by
    calc deriv u t - (f t - β • u t - A (u t) + (β * ν) • w t - α • A (v t))
        = (deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t)) - f t := by abel
      _ = 0 := sub_eq_zero.mpr (h.eq_u t)

/-- Explicit `HasDerivAt` form of the `v` equation at any `t : ℝ`. -/
theorem hasDerivAt_v (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    HasDerivAt v (u t - μ • v t) t :=
  h.deriv_v_eq t ▸ (h.differentiable_v t).hasDerivAt

/-- Explicit `HasDerivAt` form of the `w` equation at any `t : ℝ`. -/
theorem hasDerivAt_w (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    HasDerivAt w (u t - ν • w t) t :=
  h.deriv_w_eq t ▸ (h.differentiable_w t).hasDerivAt

/-- Explicit `HasDerivAt` form of the `u` equation at any `t : ℝ`. -/
theorem hasDerivAt_u (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    HasDerivAt u (f t - β • u t - A (u t) + (β * ν) • w t - α • A (v t)) t :=
  h.deriv_u_eq t ▸ (h.differentiable_u t).hasDerivAt

/-- Constructor for `IsGlobalSingleModeSolution` from global `HasDerivAt` hypotheses on `ℝ`. -/
theorem of_hasDerivAt
    (hu : ∀ t, HasDerivAt u (f t - β • u t - A (u t) + (β * ν) • w t - α • A (v t)) t)
    (hv : ∀ t, HasDerivAt v (u t - μ • v t) t)
    (hw : ∀ t, HasDerivAt w (u t - ν • w t) t)
    (hu₀ : u 0 = u₀) (hv₀ : v 0 = 0) (hw₀ : w 0 = 0) :
    IsGlobalSingleModeSolution A α μ β ν u₀ f u v w :=
  ⟨fun t ↦ (hu t).differentiableAt, fun t ↦ (hv t).differentiableAt,
    fun t ↦ (hw t).differentiableAt,
    fun t ↦ by rw [(hv t).deriv]; abel,
    fun t ↦ by rw [(hw t).deriv]; abel,
    fun t ↦ by rw [(hu t).deriv]; abel, hu₀, hv₀, hw₀⟩

/-- Zero trajectory solves the homogeneous global single-mode system with zero initial datum. -/
theorem zero (A : H →L[ℝ] H) (α μ β ν : ℝ) :
    IsGlobalSingleModeSolution A α μ β ν 0 0 0 0 0 :=
  ⟨differentiable_const 0, differentiable_const 0, differentiable_const 0,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, rfl, rfl, rfl⟩

/-- Linearity of `IsGlobalSingleModeSolution` under subtraction of two trajectories. -/
theorem sub {u₁₀ u₂₀ : H} {f₁ f₂ u₁ u₂ v₁ v₂ w₁ w₂ : ℝ → H}
    (h₁ : IsGlobalSingleModeSolution A α μ β ν u₁₀ f₁ u₁ v₁ w₁)
    (h₂ : IsGlobalSingleModeSolution A α μ β ν u₂₀ f₂ u₂ v₂ w₂) :
    IsGlobalSingleModeSolution A α μ β ν (u₁₀ - u₂₀) (f₁ - f₂)
      (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) :=
  of_hasDerivAt
    (fun t ↦ ((h₁.hasDerivAt_u t).sub (h₂.hasDerivAt_u t)).congr_deriv
      (by simp only [Pi.sub_apply, smul_sub, map_sub]; abel))
    (fun t ↦ ((h₁.hasDerivAt_v t).sub (h₂.hasDerivAt_v t)).congr_deriv
      (by simp only [Pi.sub_apply, smul_sub]; abel))
    (fun t ↦ ((h₁.hasDerivAt_w t).sub (h₂.hasDerivAt_w t)).congr_deriv
      (by simp only [Pi.sub_apply, smul_sub]; abel))
    (by simp [h₁.init_u, h₂.init_u])
    (by simp [h₁.init_v, h₂.init_v])
    (by simp [h₁.init_w, h₂.init_w])

/-- Restriction of any global single-mode solution to the half-line `[0, ∞)` Cauchy problem. -/
theorem isSingleModeCauchySolution (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) :
    IsSingleModeCauchySolution A α μ β ν u₀ f u v w :=
  ⟨h.continuous_u.continuousOn, h.continuous_v.continuousOn, h.continuous_w.continuousOn,
    fun t _ ↦ h.differentiable_u t, fun t _ ↦ h.differentiable_v t,
    fun t _ ↦ h.differentiable_w t, fun t _ ↦ h.eq_v t, fun t _ ↦ h.eq_w t,
    fun t _ ↦ h.eq_u t, h.init_u, h.init_v, h.init_w⟩

/-- Global exponential-history representation `v t = expHistoryIntegral μ u t` for all `t : ℝ`. -/
theorem eq_expHistoryIntegral_v [CompleteSpace H]
    (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    v t = expHistoryIntegral μ u t := by
  refine sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg_smul (R := v - expHistoryIntegral μ u) (μ := μ)
    (by rw [Pi.sub_apply, h.init_v, expHistoryIntegral_zero, sub_zero]) (fun s ↦ ?_) t)
  exact ((h.hasDerivAt_v s).sub
    (hasDerivAt_expHistoryIntegral_of_continuous μ h.continuous_u s)).congr_deriv
    (by simp only [Pi.sub_apply, smul_sub]; abel)

/-- Global exponential-history representation `w t = expHistoryIntegral ν u t` for all `t : ℝ`. -/
theorem eq_expHistoryIntegral_w [CompleteSpace H]
    (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (t : ℝ) :
    w t = expHistoryIntegral ν u t := by
  refine sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg_smul (R := w - expHistoryIntegral ν u) (μ := ν)
    (by rw [Pi.sub_apply, h.init_w, expHistoryIntegral_zero, sub_zero]) (fun s ↦ ?_) t)
  exact ((h.hasDerivAt_w s).sub
    (hasDerivAt_expHistoryIntegral_of_continuous ν h.continuous_u s)).congr_deriv
    (by simp only [Pi.sub_apply, smul_sub]; abel)

private theorem contDiff_step {m : ℕ}
    (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w)
    (hf : ContDiff ℝ m f) (hu : ContDiff ℝ m u) (hv : ContDiff ℝ m v) (hw : ContDiff ℝ m w) :
    ContDiff ℝ (m + 1 : ℕ) u ∧ ContDiff ℝ (m + 1 : ℕ) v ∧ ContDiff ℝ (m + 1 : ℕ) w := by
  have hdv : deriv v = fun t ↦ u t - μ • v t := funext h.deriv_v_eq
  have hdw : deriv w = fun t ↦ u t - ν • w t := funext h.deriv_w_eq
  have hdu : deriv u = fun t ↦ f t - β • u t - A (u t) + (β * ν) • w t - α • A (v t) :=
    funext h.deriv_u_eq
  refine ⟨contDiff_nat_succ_iff_deriv.mpr ⟨h.differentiable_u, ?_⟩,
    contDiff_nat_succ_iff_deriv.mpr ⟨h.differentiable_v, ?_⟩,
    contDiff_nat_succ_iff_deriv.mpr ⟨h.differentiable_w, ?_⟩⟩
  · rw [hdu]
    exact (((hf.sub (hu.const_smul β)).sub (A.contDiff.comp hu)).add
      (hw.const_smul (β * ν))).sub ((A.contDiff.comp hv).const_smul α)
  · rw [hdv]; exact hu.sub (hv.const_smul μ)
  · rw [hdw]; exact hu.sub (hw.const_smul ν)

/-- **Regularity bootstrap for the global single-mode system**: if the forcing `f` is `C^k` on `ℝ`,
then `u`, `v`, and `w` are all `C^(k + 1)` on `ℝ`. -/
theorem contDiff {k : ℕ} (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w)
    (hf : ContDiff ℝ k f) :
    ContDiff ℝ (k + 1 : ℕ) u ∧ ContDiff ℝ (k + 1 : ℕ) v ∧ ContDiff ℝ (k + 1 : ℕ) w := by
  induction k with
  | zero =>
    exact h.contDiff_step hf (contDiff_zero.mpr h.continuous_u)
      (contDiff_zero.mpr h.continuous_v) (contDiff_zero.mpr h.continuous_w)
  | succ k ih =>
    obtain ⟨hu, hv, hw⟩ := ih hf.of_succ
    exact h.contDiff_step hf hu hv hw

/-- Smoothness bootstrap: if `f` is `C^∞` on `ℝ`, then `u`, `v`, and `w` are `C^∞` on `ℝ`. -/
theorem contDiff_infty (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ w :=
  ⟨_root_.contDiff_infty.mpr fun k ↦ ((h.contDiff (hf.of_le (by simp))).1).of_succ,
    _root_.contDiff_infty.mpr fun k ↦ ((h.contDiff (hf.of_le (by simp))).2.1).of_succ,
    _root_.contDiff_infty.mpr fun k ↦ ((h.contDiff (hf.of_le (by simp))).2.2).of_succ⟩

end IsGlobalSingleModeSolution

/-- **Global existence and uniqueness of solutions to the single-mode evolution system** on any
complete Hilbert space `H` with continuous forcing `f : ℝ → H`. -/
theorem existsUnique_isGlobalSingleModeSolution [CompleteSpace H]
    (A : H →L[ℝ] H) (α μ β ν : ℝ) (u₀ : H) {f : ℝ → H} (hf : Continuous f) :
    ∃! z : ℝ → H × H × H,
      IsGlobalSingleModeSolution A α μ β ν u₀ f
        (fun t ↦ (z t).1) (fun t ↦ (z t).2.1) (fun t ↦ (z t).2.2) := by
  obtain ⟨Z, ⟨hZ0, hZ_deriv⟩, hZ_uniq⟩ := existsUnique_global_local_system A
    (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ μ) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ ν) u₀ hf
  let z : ℝ → H × H × H := fun t ↦ ((Z t).1, ((Z t).2.1 0, (Z t).2.2 0))
  have hz_sol : IsGlobalSingleModeSolution A α μ β ν u₀ f
      (fun t ↦ (z t).1) (fun t ↦ (z t).2.1) (fun t ↦ (z t).2.2) :=
    IsGlobalSingleModeSolution.of_hasDerivAt
      (fun t ↦ by simpa [z] using (hZ_deriv t).1)
      (fun t ↦ by simpa [z] using (hZ_deriv t).2.1 0)
      (fun t ↦ by simpa [z] using (hZ_deriv t).2.2 0)
      (congrArg Prod.fst hZ0)
      (congrFun (congrArg (Prod.fst ∘ Prod.snd) hZ0) 0)
      (congrFun (congrArg (Prod.snd ∘ Prod.snd) hZ0) 0)
  refine ⟨z, hz_sol, fun y hy ↦ ?_⟩
  let Y : ℝ → H × (Fin 1 → H) × (Fin 1 → H) :=
    fun t ↦ ((y t).1, (fun _ ↦ (y t).2.1, fun _ ↦ (y t).2.2))
  have hY0 : Y 0 = (u₀, (0, 0)) := by
    ext <;> [exact hy.init_u; exact hy.init_v; exact hy.init_w]
  have hY : Y = Z := hZ_uniq Y ⟨hY0, fun t ↦
    ⟨by simpa [Y] using hy.hasDerivAt_u t,
      fun i ↦ by rw [Fin.eq_zero i]; simpa [Y] using hy.hasDerivAt_v t,
      fun j ↦ by rw [Fin.eq_zero j]; simpa [Y] using hy.hasDerivAt_w t⟩⟩
  ext t
  · change (Y t).1 = (Z t).1
    exact congrArg Prod.fst (congrFun hY t)
  · change (Y t).2.1 0 = (Z t).2.1 0
    exact congrFun (congrArg (Prod.fst ∘ Prod.snd) (congrFun hY t)) 0
  · change (Y t).2.2 0 = (Z t).2.2 0
    exact congrFun (congrArg (Prod.snd ∘ Prod.snd) (congrFun hY t)) 0

/-- Global existence of a solution triple `(u, v, w)` to `IsGlobalSingleModeSolution` on any
complete Hilbert space for continuous forcing `f`. -/
theorem exists_isGlobalSingleModeSolution [CompleteSpace H]
    (A : H →L[ℝ] H) (α μ β ν : ℝ) (u₀ : H) {f : ℝ → H} (hf : Continuous f) :
    ∃ u v w : ℝ → H, IsGlobalSingleModeSolution A α μ β ν u₀ f u v w := by
  obtain ⟨z, hz, _⟩ := existsUnique_isGlobalSingleModeSolution A α μ β ν u₀ hf
  exact ⟨fun t ↦ (z t).1, fun t ↦ (z t).2.1, fun t ↦ (z t).2.2, hz⟩

/-- Global uniqueness of solution triples `(u, v, w)` to `IsGlobalSingleModeSolution` on any
complete Hilbert space, with no regularity hypothesis needed on `f`. -/
theorem IsGlobalSingleModeSolution.unique [CompleteSpace H]
    {A : H →L[ℝ] H} {α μ β ν : ℝ} {u₀ : H} {f u₁ v₁ w₁ u₂ v₂ w₂ : ℝ → H}
    (h₁ : IsGlobalSingleModeSolution A α μ β ν u₀ f u₁ v₁ w₁)
    (h₂ : IsGlobalSingleModeSolution A α μ β ν u₀ f u₂ v₂ w₂) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  have hdiff : IsGlobalSingleModeSolution A α μ β ν 0 0
      (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) := by simpa only [sub_self] using h₁.sub h₂
  obtain ⟨z, _, huniq⟩ := existsUnique_isGlobalSingleModeSolution A α μ β ν 0
    (continuous_const : Continuous (0 : ℝ → H))
  have hz₁ := huniq (fun t ↦ ((u₁ - u₂) t, ((v₁ - v₂) t, (w₁ - w₂) t))) hdiff
  have hz₀ := huniq (fun _ ↦ (0, (0, 0))) (IsGlobalSingleModeSolution.zero A α μ β ν)
  have heq := hz₁.trans hz₀.symm
  refine ⟨funext fun t ↦ sub_eq_zero.mp (congrArg Prod.fst (congrFun heq t)),
    funext fun t ↦ sub_eq_zero.mp (congrArg (Prod.fst ∘ Prod.snd) (congrFun heq t)),
    funext fun t ↦ sub_eq_zero.mp (congrArg (Prod.snd ∘ Prod.snd) (congrFun heq t))⟩

end GlobalSingleMode

/-! ### 3. Model Class 1 (`α = 0, β = 0`): Classical Thermal Conductivity -/

section ClassicalThermalConductivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Half-line reduction in the classical memoryless regime (`α = 0, β = 0`): the temperature `u`
solves the standard evolution equation `deriv u t + A (u t) = f t` on `(0, ∞)` with `u 0 = u₀`. -/
theorem IsSingleModeCauchySolution.classical_heat_eq
    {A : H →L[ℝ] H} {μ ν : ℝ} {u₀ : H} {f u v w : ℝ → H}
    (h : IsSingleModeCauchySolution A 0 μ 0 ν u₀ f u v w) :
    ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ (∀ t > 0, DifferentiableAt ℝ u t) ∧
      ∀ t > 0, deriv u t + A (u t) = f t :=
  ⟨h.continuousOn_u, h.init_u, fun _ ht ↦ h.differentiableAt_u ht,
    fun t ht ↦ by simpa using h.eq_u ht⟩

/-- Global reduction in the classical memoryless regime (`α = 0, β = 0`): any global single-mode
solution satisfies `u 0 = u₀` and `deriv u t + A (u t) = f t` for all `t : ℝ`. -/
theorem IsGlobalSingleModeSolution.classical_heat_eq
    {A : H →L[ℝ] H} {μ ν : ℝ} {u₀ : H} {f u v w : ℝ → H}
    (h : IsGlobalSingleModeSolution A 0 μ 0 ν u₀ f u v w) :
    Differentiable ℝ u ∧ u 0 = u₀ ∧ ∀ t, deriv u t + A (u t) = f t :=
  ⟨h.differentiable_u, h.init_u, fun t ↦ by simpa using h.eq_u t⟩

/-- Converse reconstruction in the classical memoryless regime (`α = 0, β = 0`) on a complete
Hilbert space: any differentiable solution `u` of `deriv u t + A (u t) = f t` with `u 0 = u₀` lifts
via `expHistoryIntegral` to a global single-mode solution. -/
theorem isGlobalSingleModeSolution_of_classical_heat [CompleteSpace H]
    {A : H →L[ℝ] H} (μ ν : ℝ) {u₀ : H} {f u : ℝ → H}
    (hu : Differentiable ℝ u) (hu₀ : u 0 = u₀) (heq : ∀ t, deriv u t + A (u t) = f t) :
    IsGlobalSingleModeSolution A 0 μ 0 ν u₀ f u
      (expHistoryIntegral μ u) (expHistoryIntegral ν u) :=
  IsGlobalSingleModeSolution.of_hasDerivAt
    (fun t ↦ by
      have hd := (hu t).hasDerivAt
      have hdt : deriv u t = f t - (0 : ℝ) • u t - A (u t) + ((0 : ℝ) * ν) •
          expHistoryIntegral ν u t - (0 : ℝ) • A (expHistoryIntegral μ u t) := by
        simp only [zero_smul, zero_mul, sub_zero, add_zero]
        exact eq_sub_of_add_eq (heq t)
      rwa [hdt] at hd)
    (hasDerivAt_expHistoryIntegral_of_continuous μ hu.continuous)
    (hasDerivAt_expHistoryIntegral_of_continuous ν hu.continuous)
    hu₀ (expHistoryIntegral_zero μ u) (expHistoryIntegral_zero ν u)

/-- **Two-way equivalence for classical memoryless thermal conductivity (`α = 0, β = 0`)**: on a
complete Hilbert space, `u` extends to a global single-mode solution with `α = 0` and `β = 0` if
and only if `u` solves the memoryless heat conduction Cauchy problem `u' + A u = f`, `u(0) = u₀`. -/
theorem singleMode_classical_iff [CompleteSpace H]
    (A : H →L[ℝ] H) (μ ν : ℝ) (u₀ : H) (f u : ℝ → H) :
    (∃ v w, IsGlobalSingleModeSolution A 0 μ 0 ν u₀ f u v w) ↔
      Differentiable ℝ u ∧ u 0 = u₀ ∧ ∀ t, deriv u t + A (u t) = f t :=
  ⟨fun ⟨_, _, h⟩ ↦ h.classical_heat_eq,
    fun ⟨hu, hu₀, heq⟩ ↦ ⟨_, _, isGlobalSingleModeSolution_of_classical_heat μ ν hu hu₀ heq⟩⟩

/-- Global existence and uniqueness of classical solutions to the memoryless heat conduction Cauchy
problem `u' + A u = f`, `u(0) = u₀` on any complete Hilbert space for continuous forcing `f`. -/
theorem existsUnique_classical_heat_solution [CompleteSpace H]
    (A : H →L[ℝ] H) (u₀ : H) {f : ℝ → H} (hf : Continuous f) :
    ∃! u : ℝ → H, Differentiable ℝ u ∧ u 0 = u₀ ∧ ∀ t, deriv u t + A (u t) = f t := by
  obtain ⟨u, _, _, hsol⟩ := exists_isGlobalSingleModeSolution A 0 0 0 0 u₀ hf
  refine ⟨u, hsol.classical_heat_eq, fun y ⟨hy_diff, hy₀, hy_eq⟩ ↦ ?_⟩
  exact ((isGlobalSingleModeSolution_of_classical_heat 0 0 hy_diff hy₀ hy_eq).unique hsol).1

end ClassicalThermalConductivity

/-! ### 4. Model Class 2 (`β = 0`): Heat Flux Memory Telegraph Equation -/

section HeatFluxMemory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Forward elimination for heat-flux memory (`β = 0`)**: any global single-mode solution with
differentiable forcing `f` satisfies `u 0 = u₀`, `deriv u 0 = f 0 - A u₀`, and the second-order
damped telegraph equation `u'' + (μ + A) u' + (μ + α) A u = f' + μ f`. -/
theorem fluxMemory_telegraph_eq {A : H →L[ℝ] H} {α μ ν : ℝ} {u₀ : H} {f u v w : ℝ → H}
    (h : IsGlobalSingleModeSolution A α μ 0 ν u₀ f u v w) (hf : Differentiable ℝ f) :
    u 0 = u₀ ∧ deriv u 0 = f 0 - A u₀ ∧
      ∀ t, iteratedDeriv 2 u t + (μ • (1 : H →L[ℝ] H) + A) (deriv u t) +
        (μ + α) • A (u t) = deriv f t + μ • f t := by
  have hu0 : deriv u 0 = f 0 - A u₀ := by
    have heq0 := h.deriv_u_eq 0
    rw [h.init_u, h.init_v] at heq0
    simpa using heq0
  refine ⟨h.init_u, hu0, fun t ↦ ?_⟩
  have hd_Au : HasDerivAt (fun s ↦ A (u s)) (A (deriv u t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t (h.differentiable_u t).hasDerivAt
  have hd_Av : HasDerivAt (fun s ↦ α • A (v s)) (α • A (u t - μ • v t)) t :=
    (A.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt_v t)).const_smul α
  have hd_du : HasDerivAt (deriv u) (deriv f t - A (deriv u t) - α • A (u t - μ • v t)) t :=
    (((hf t).hasDerivAt.sub hd_Au).sub hd_Av).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun s ↦ by simpa [Pi.sub_apply] using h.deriv_u_eq s))
  have hu2 : iteratedDeriv 2 u t = deriv f t - A (deriv u t) - α • A (u t - μ • v t) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_du.deriv]
  have hAv_eq : α • A (v t) = f t - deriv u t - A (u t) := by
    have heqt : deriv u t + A (u t) + α • A (v t) = f t := by simpa using h.eq_u t
    exact eq_of_sub_eq_zero (by rw [← heqt]; abel)
  have hAv_smul : α • A (u t - μ • v t) = α • A (u t) - μ • (f t - deriv u t - A (u t)) := by
    rw [map_sub, map_smul, smul_sub, smul_comm α μ, hAv_eq]
  rw [hu2, hAv_smul]
  simp only [add_apply, smul_apply, one_apply_eq_self]
  match_scalars <;> ring1

/-- Converse reconstruction for heat-flux memory (`β = 0`) on a complete Hilbert space: any `C^2`
solution `u` of the heat-flux memory telegraph Cauchy problem reconstructs a global single-mode
solution via `v = expHistoryIntegral μ u` and `w = expHistoryIntegral ν u`. -/
theorem isGlobalSingleModeSolution_of_fluxMemory_telegraph [CompleteSpace H]
    {A : H →L[ℝ] H} {α μ ν : ℝ} {u₀ : H} {f u : ℝ → H}
    (hf : Differentiable ℝ f) (hu : ContDiff ℝ 2 u) (hu₀ : u 0 = u₀)
    (hdu₀ : deriv u 0 = f 0 - A u₀)
    (heq : ∀ t, iteratedDeriv 2 u t + (μ • (1 : H →L[ℝ] H) + A) (deriv u t) +
      (μ + α) • A (u t) = deriv f t + μ • f t) :
    IsGlobalSingleModeSolution A α μ 0 ν u₀ f u
      (expHistoryIntegral μ u) (expHistoryIntegral ν u) := by
  let v := expHistoryIntegral μ u
  let w := expHistoryIntegral ν u
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv_deriv := hasDerivAt_expHistoryIntegral_of_continuous μ hu_diff.continuous
  have hw_deriv := hasDerivAt_expHistoryIntegral_of_continuous ν hu_diff.continuous
  let R : ℝ → H := fun t ↦ deriv u t + A (u t) + α • A (v t) - f t
  have hR0 : R 0 = 0 := by
    dsimp [R, v]
    rw [hdu₀, hu₀, expHistoryIntegral_zero, map_zero, smul_zero, add_zero]
    abel
  have hR_deriv (t : ℝ) : HasDerivAt R (-(μ • R t)) t := by
    have hd_du : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
      simpa using hasDerivAt_iteratedDeriv (m := 1) hu (by norm_num) t
    have hd_Au : HasDerivAt (fun s ↦ A (u s)) (A (deriv u t)) t :=
      A.hasFDerivAt.comp_hasDerivAt t (hu_diff t).hasDerivAt
    have hd_Av : HasDerivAt (fun s ↦ α • A (v s)) (α • A (u t - μ • v t)) t :=
      (A.hasFDerivAt.comp_hasDerivAt t (hv_deriv t)).const_smul α
    refine (((hd_du.add hd_Au).add hd_Av).sub (hf t).hasDerivAt).congr_deriv ?_
    have hu2_eq : iteratedDeriv 2 u t = deriv f t + μ • f t -
        (μ • deriv u t + A (deriv u t)) - (μ + α) • A (u t) := by
      have ht := heq t
      rw [add_apply, smul_apply, one_apply_eq_self] at ht
      exact eq_of_sub_eq_zero (by rw [← ht]; abel)
    dsimp [R]
    rw [hu2_eq, map_sub, map_smul]
    match_scalars <;> ring1
  have hR_zero := eq_zero_of_hasDerivAt_neg_smul hR0 hR_deriv
  refine IsGlobalSingleModeSolution.of_hasDerivAt (fun t ↦ ?_) hv_deriv hw_deriv hu₀
    (expHistoryIntegral_zero μ u) (expHistoryIntegral_zero ν u)
  have hRt : deriv u t + A (u t) + α • A (v t) - f t = 0 := hR_zero t
  have hdu_t : deriv u t = f t - (0 : ℝ) • u t - A (u t) + ((0 : ℝ) * ν) • w t - α • A (v t) := by
    simp only [zero_smul, zero_mul, sub_zero, add_zero]
    exact eq_of_sub_eq_zero (by calc
      deriv u t - (f t - A (u t) - α • A (v t))
          = deriv u t + A (u t) + α • A (v t) - f t := by abel
      _ = 0 := hRt)
  exact hdu_t ▸ (hu_diff t).hasDerivAt

/-- **Two-way equivalence for heat-flux memory (`β = 0`)**: on a complete Hilbert space with `C^1`
forcing `f`, `u` extends to a global single-mode solution with `β = 0` if and only if `u` is `C^2`
and solves the damped telegraph equation with `u(0) = u₀` and `u'(0) = f(0) - A u₀`. -/
theorem fluxMemory_telegraph_iff [CompleteSpace H] (A : H →L[ℝ] H) (α μ ν : ℝ)
    (u₀ : H) {f : ℝ → H} (hf : ContDiff ℝ 1 f) (u : ℝ → H) :
    (∃ v w, IsGlobalSingleModeSolution A α μ 0 ν u₀ f u v w) ↔
      ContDiff ℝ 2 u ∧ u 0 = u₀ ∧ deriv u 0 = f 0 - A u₀ ∧
        ∀ t, iteratedDeriv 2 u t + (μ • (1 : H →L[ℝ] H) + A) (deriv u t) +
          (μ + α) • A (u t) = deriv f t + μ • f t := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  constructor
  · rintro ⟨v, w, h⟩
    have hf1 : ContDiff ℝ (1 : ℕ) f := by simpa using hf
    have hu2 : ContDiff ℝ 2 u := by simpa using (h.contDiff hf1).1
    obtain ⟨hu₀, hdu₀, heq⟩ := fluxMemory_telegraph_eq h hf_diff
    exact ⟨hu2, hu₀, hdu₀, heq⟩
  · rintro ⟨hu2, hu₀, hdu₀, heq⟩
    exact ⟨_, _, isGlobalSingleModeSolution_of_fluxMemory_telegraph hf_diff hu2 hu₀ hdu₀ heq⟩

/-- **Global existence and uniqueness for the heat-flux memory damped telegraph Cauchy problem** on
any complete Hilbert space with `C^1` forcing `f`. -/
theorem existsUnique_fluxMemory_telegraph_solution [CompleteSpace H]
    (A : H →L[ℝ] H) (α μ : ℝ) (u₀ : H) {f : ℝ → H} (hf : ContDiff ℝ 1 f) :
    ∃! u : ℝ → H, ContDiff ℝ 2 u ∧ u 0 = u₀ ∧ deriv u 0 = f 0 - A u₀ ∧
      ∀ t, iteratedDeriv 2 u t + (μ • (1 : H →L[ℝ] H) + A) (deriv u t) +
        (μ + α) • A (u t) = deriv f t + μ • f t := by
  obtain ⟨u, v, w, hsol⟩ := exists_isGlobalSingleModeSolution A α μ 0 0 u₀ hf.continuous
  refine ⟨u, (fluxMemory_telegraph_iff A α μ 0 u₀ hf u).mp ⟨v, w, hsol⟩, fun y hy ↦ ?_⟩
  obtain ⟨_, _, hysol⟩ := (fluxMemory_telegraph_iff A α μ 0 u₀ hf y).mpr hy
  exact (hysol.unique hsol).1

/-- Half-line structural separation from classical heat conduction: when `α ≠ 0` and `A u₀ ≠ 0`,
no homogeneous (`f = 0`) solution of the heat-flux memory Cauchy problem satisfies the classical
heat equation `deriv u t + A (u t) = 0` on `(0, ∞)`. -/
theorem not_classical_heat_on_Ioi_of_fluxMemory {A : H →L[ℝ] H} {α μ ν : ℝ} {u₀ : H}
    {u v w : ℝ → H}
    (h : IsSingleModeCauchySolution A α μ 0 ν u₀ 0 u v w)
    (hα : α ≠ 0) (hAu₀ : A u₀ ≠ 0) :
    ¬ ∀ t > 0, deriv u t + A (u t) = 0 := by
  intro hheat
  have hAv_zero : ∀ t > 0, A (v t) = 0 := fun t ht ↦ by
    have heq : (deriv u t + A (u t)) + α • A (v t) = 0 := by
      have hu := h.eq_u ht
      simp only [zero_smul, zero_mul, sub_zero, Pi.zero_apply] at hu
      calc (deriv u t + A (u t)) + α • A (v t)
          = deriv u t + 0 + A (u t) + α • A (v t) := by abel
        _ = 0 := hu
    rw [hheat t ht, zero_add] at heq
    exact (smul_eq_zero.mp heq).resolve_left hα
  have hAu_zero : ∀ t > 0, A (u t) = 0 := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s ↦ A (v s)) (A (u t - μ • v t)) t :=
      A.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt_v ht)
    have hev : (fun s ↦ A (v s)) =ᶠ[𝓝 t] (0 : ℝ → H) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hAv_zero s hs
    have hd0 : HasDerivAt (fun s ↦ A (v s)) 0 t :=
      (hasDerivAt_const t (0 : H)).congr_of_eventuallyEq hev
    have hdiff0 : A (u t - μ • v t) = 0 := hd1.unique hd0
    rw [map_sub, map_smul, hAv_zero t ht, smul_zero, sub_zero] at hdiff0
    exact hdiff0
  have hcont : ContinuousOn (fun s ↦ A (u s)) (Set.Ici 0) :=
    A.continuous.comp_continuousOn h.continuousOn_u
  have htend1 : Filter.Tendsto (fun s ↦ A (u s)) (𝓝[Set.Ioi 0] 0) (𝓝 (A u₀)) := by
    have hc0 := (hcont 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).mono Set.Ioi_subset_Ici_self
    simpa only [ContinuousWithinAt, h.init_u] using hc0
  have htend0 : Filter.Tendsto (fun s ↦ A (u s)) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs using (hAu_zero s hs).symm)
  have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioi]; exact (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
  exact hAu₀ (tendsto_nhds_unique htend1 htend0)

/-- Global structural separation from classical heat conduction: when `α ≠ 0` and `A u₀ ≠ 0`, the
homogeneous (`f = 0`) heat-flux memory solution never satisfies `∀ t, deriv u t + A (u t) = 0`. -/
theorem not_classical_heat_of_fluxMemory {A : H →L[ℝ] H} {α μ ν : ℝ} {u₀ : H}
    {u v w : ℝ → H}
    (h : IsGlobalSingleModeSolution A α μ 0 ν u₀ 0 u v w)
    (hα : α ≠ 0) (hAu₀ : A u₀ ≠ 0) :
    ¬ ∀ t, deriv u t + A (u t) = 0 := fun hheat ↦
  not_classical_heat_on_Ioi_of_fluxMemory h.isSingleModeCauchySolution hα hAu₀ fun t _ ↦ hheat t

end HeatFluxMemory

/-! ### 5. Model Class 3 (`α = 0`): Heat Capacity Memory Telegraph Equation -/

section HeatCapacityMemory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Initial temperature velocity `u₁ = f₀ - (β • 1 + A) u₀` induced by heat-capacity memory at
`t = 0`. -/
def capacityMemoryInitialVel (A : H →L[ℝ] H) (β : ℝ) (u₀ f₀ : H) : H :=
  f₀ - (β • (1 : H →L[ℝ] H) + A) u₀

/-- Definitional unfolding of `capacityMemoryInitialVel`. -/
theorem capacityMemoryInitialVel_def (A : H →L[ℝ] H) (β : ℝ) (u₀ f₀ : H) :
    capacityMemoryInitialVel A β u₀ f₀ = f₀ - (β • (1 : H →L[ℝ] H) + A) u₀ := rfl

/-- When `β = 0`, `capacityMemoryInitialVel` reduces to the heat-flux memory initial velocity
`f₀ - A u₀`. -/
@[simp, grind =] theorem capacityMemoryInitialVel_zero_beta (A : H →L[ℝ] H) (u₀ f₀ : H) :
    capacityMemoryInitialVel A 0 u₀ f₀ = f₀ - A u₀ := by
  simp [capacityMemoryInitialVel_def]

/-- At zero initial temperature and zero initial forcing, `capacityMemoryInitialVel` vanishes. -/
@[simp, grind =] theorem capacityMemoryInitialVel_zero (A : H →L[ℝ] H) (β : ℝ) :
    capacityMemoryInitialVel A β 0 0 = 0 := by
  simp [capacityMemoryInitialVel_def]

/-- **Forward elimination for heat-capacity memory (`α = 0`)**: any global single-mode solution
with differentiable forcing `f` satisfies `u 0 = u₀`,
`deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0)`, and the second-order telegraph equation
`u'' + (β + ν + A) u' + ν A u = f' + ν f`. -/
theorem capacityMemory_telegraph_eq {A : H →L[ℝ] H} {μ β ν : ℝ} {u₀ : H} {f u v w : ℝ → H}
    (h : IsGlobalSingleModeSolution A 0 μ β ν u₀ f u v w) (hf : Differentiable ℝ f) :
    u 0 = u₀ ∧ deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0) ∧
      ∀ t, iteratedDeriv 2 u t + ((β + ν) • (1 : H →L[ℝ] H) + A) (deriv u t) +
        ν • A (u t) = deriv f t + ν • f t := by
  have hdu0 : deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0) := by
    have heq0 := h.deriv_u_eq 0
    rw [h.init_u, h.init_w, capacityMemoryInitialVel_def, add_apply, smul_apply,
      one_apply_eq_self] at *
    simp only [zero_smul, smul_zero, add_zero, sub_zero] at heq0
    rw [heq0]; abel
  refine ⟨h.init_u, hdu0, fun t ↦ ?_⟩
  have hd_bu : HasDerivAt (fun s ↦ β • u s) (β • deriv u t) t :=
    ((h.differentiable_u t).hasDerivAt).const_smul β
  have hd_Au : HasDerivAt (fun s ↦ A (u s)) (A (deriv u t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t (h.differentiable_u t).hasDerivAt
  have hd_w : HasDerivAt (fun s ↦ (β * ν) • w s) ((β * ν) • (u t - ν • w t)) t :=
    (h.hasDerivAt_w t).const_smul (β * ν)
  have hd_du : HasDerivAt (deriv u)
      (deriv f t - β • deriv u t - A (deriv u t) + (β * ν) • (u t - ν • w t)) t :=
    ((((hf t).hasDerivAt.sub hd_bu).sub hd_Au).add hd_w).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun s ↦ by
        simpa [Pi.sub_apply, Pi.add_apply] using h.deriv_u_eq s))
  have hu2 : iteratedDeriv 2 u t =
      deriv f t - β • deriv u t - A (deriv u t) + (β * ν) • (u t - ν • w t) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_du.deriv]
  have hw_eq : (β * ν) • w t = deriv u t + β • u t + A (u t) - f t := by
    have heqt : deriv u t + β • u t + A (u t) - (β * ν) • w t = f t := by simpa using h.eq_u t
    exact eq_of_sub_eq_zero (by rw [← heqt]; abel)
  have hw_smul : (β * ν) • (u t - ν • w t) =
      (β * ν) • u t - ν • (deriv u t + β • u t + A (u t) - f t) := by
    rw [smul_sub, smul_comm (β * ν) ν, hw_eq]
  rw [hu2, hw_smul]
  simp only [add_apply, smul_apply, one_apply_eq_self]
  match_scalars <;> ring1

/-- Converse reconstruction for heat-capacity memory (`α = 0`) on a complete Hilbert space: any
`C^2` solution `u` of the heat-capacity memory telegraph Cauchy problem reconstructs a global
single-mode solution via `v = expHistoryIntegral μ u` and `w = expHistoryIntegral ν u`. -/
theorem isGlobalSingleModeSolution_of_capacityMemory_telegraph [CompleteSpace H]
    {A : H →L[ℝ] H} {μ β ν : ℝ} {u₀ : H} {f u : ℝ → H}
    (hf : Differentiable ℝ f) (hu : ContDiff ℝ 2 u) (hu₀ : u 0 = u₀)
    (hdu₀ : deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0))
    (heq : ∀ t, iteratedDeriv 2 u t + ((β + ν) • (1 : H →L[ℝ] H) + A) (deriv u t) +
      ν • A (u t) = deriv f t + ν • f t) :
    IsGlobalSingleModeSolution A 0 μ β ν u₀ f u
      (expHistoryIntegral μ u) (expHistoryIntegral ν u) := by
  let v := expHistoryIntegral μ u
  let w := expHistoryIntegral ν u
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv_deriv := hasDerivAt_expHistoryIntegral_of_continuous μ hu_diff.continuous
  have hw_deriv := hasDerivAt_expHistoryIntegral_of_continuous ν hu_diff.continuous
  let R : ℝ → H := fun t ↦ deriv u t + β • u t + A (u t) - (β * ν) • w t - f t
  have hR0 : R 0 = 0 := by
    dsimp [R, w]
    rw [hdu₀, hu₀, expHistoryIntegral_zero, smul_zero, sub_zero, capacityMemoryInitialVel_def,
      add_apply, smul_apply, one_apply_eq_self]
    abel
  have hR_deriv (t : ℝ) : HasDerivAt R (-(ν • R t)) t := by
    have hd_du : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
      simpa using hasDerivAt_iteratedDeriv (m := 1) hu (by norm_num) t
    have hd_bu : HasDerivAt (fun s ↦ β • u s) (β • deriv u t) t :=
      ((hu_diff t).hasDerivAt).const_smul β
    have hd_Au : HasDerivAt (fun s ↦ A (u s)) (A (deriv u t)) t :=
      A.hasFDerivAt.comp_hasDerivAt t (hu_diff t).hasDerivAt
    have hd_w : HasDerivAt (fun s ↦ (β * ν) • w s) ((β * ν) • (u t - ν • w t)) t :=
      (hw_deriv t).const_smul (β * ν)
    refine ((((hd_du.add hd_bu).add hd_Au).sub hd_w).sub (hf t).hasDerivAt).congr_deriv ?_
    have hu2_eq : iteratedDeriv 2 u t = deriv f t + ν • f t -
        ((β + ν) • deriv u t + A (deriv u t)) - ν • A (u t) := by
      have ht := heq t
      rw [add_apply, smul_apply, one_apply_eq_self] at ht
      exact eq_of_sub_eq_zero (by rw [← ht]; abel)
    dsimp [R]
    rw [hu2_eq]
    match_scalars <;> ring1
  have hR_zero := eq_zero_of_hasDerivAt_neg_smul hR0 hR_deriv
  refine IsGlobalSingleModeSolution.of_hasDerivAt (fun t ↦ ?_) hv_deriv hw_deriv hu₀
    (expHistoryIntegral_zero μ u) (expHistoryIntegral_zero ν u)
  have hRt : deriv u t + β • u t + A (u t) - (β * ν) • w t - f t = 0 := hR_zero t
  have hdu_t : deriv u t = f t - β • u t - A (u t) + (β * ν) • w t - (0 : ℝ) • A (v t) := by
    rw [zero_smul, sub_zero]
    exact eq_of_sub_eq_zero (by calc
      deriv u t - (f t - β • u t - A (u t) + (β * ν) • w t)
          = deriv u t + β • u t + A (u t) - (β * ν) • w t - f t := by abel
      _ = 0 := hRt)
  exact hdu_t ▸ (hu_diff t).hasDerivAt

/-- **Two-way equivalence for heat-capacity memory (`α = 0`)**: on a complete Hilbert space with
`C^1` forcing `f`, `u` extends to a global single-mode solution with `α = 0` if and only if `u` is
`C^2` and solves the capacity-memory telegraph equation with `u(0) = u₀` and
`u'(0) = capacityMemoryInitialVel A β u₀ (f 0)`. -/
theorem capacityMemory_telegraph_iff [CompleteSpace H] (A : H →L[ℝ] H) (μ β ν : ℝ)
    (u₀ : H) {f : ℝ → H} (hf : ContDiff ℝ 1 f) (u : ℝ → H) :
    (∃ v w, IsGlobalSingleModeSolution A 0 μ β ν u₀ f u v w) ↔
      ContDiff ℝ 2 u ∧ u 0 = u₀ ∧ deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0) ∧
        ∀ t, iteratedDeriv 2 u t + ((β + ν) • (1 : H →L[ℝ] H) + A) (deriv u t) +
          ν • A (u t) = deriv f t + ν • f t := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  constructor
  · rintro ⟨v, w, h⟩
    have hf1 : ContDiff ℝ (1 : ℕ) f := by simpa using hf
    have hu2 : ContDiff ℝ 2 u := by simpa using (h.contDiff hf1).1
    obtain ⟨hu₀, hdu₀, heq⟩ := capacityMemory_telegraph_eq h hf_diff
    exact ⟨hu2, hu₀, hdu₀, heq⟩
  · rintro ⟨hu2, hu₀, hdu₀, heq⟩
    exact ⟨_, _, isGlobalSingleModeSolution_of_capacityMemory_telegraph hf_diff hu2 hu₀ hdu₀ heq⟩

/-- **Global existence and uniqueness for the heat-capacity memory telegraph Cauchy problem** on any
complete Hilbert space with `C^1` forcing `f`. -/
theorem existsUnique_capacityMemory_telegraph_solution [CompleteSpace H]
    (A : H →L[ℝ] H) (β ν : ℝ) (u₀ : H) {f : ℝ → H} (hf : ContDiff ℝ 1 f) :
    ∃! u : ℝ → H, ContDiff ℝ 2 u ∧ u 0 = u₀ ∧
      deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0) ∧
      ∀ t, iteratedDeriv 2 u t + ((β + ν) • (1 : H →L[ℝ] H) + A) (deriv u t) +
        ν • A (u t) = deriv f t + ν • f t := by
  obtain ⟨u, v, w, hsol⟩ := exists_isGlobalSingleModeSolution A 0 0 β ν u₀ hf.continuous
  refine ⟨u, (capacityMemory_telegraph_iff A 0 β ν u₀ hf u).mp ⟨v, w, hsol⟩, fun y hy ↦ ?_⟩
  obtain ⟨_, _, hysol⟩ := (capacityMemory_telegraph_iff A 0 β ν u₀ hf y).mpr hy
  exact (hysol.unique hsol).1

/-- Structural separation from classical heat conduction under heat-capacity memory: when `β ≠ 0`
and `u₀ ≠ 0`, the homogeneous (`f = 0`) capacity-memory solution has an initial velocity jump
`-β • u₀` at `t = 0` and therefore cannot satisfy `∀ t, deriv u t + A (u t) = 0`. -/
theorem not_classical_heat_of_capacityMemory {A : H →L[ℝ] H} {μ β ν : ℝ} {u₀ : H}
    {u v w : ℝ → H}
    (h : IsGlobalSingleModeSolution A 0 μ β ν u₀ 0 u v w)
    (hβ : β ≠ 0) (hu₀ : u₀ ≠ 0) :
    ¬ ∀ t, deriv u t + A (u t) = 0 := by
  intro hheat
  have heq0 := h.eq_u 0
  rw [h.init_u, h.init_w] at heq0
  simp only [smul_zero, zero_smul, sub_zero, add_zero, Pi.zero_apply] at heq0
  have hh0 : deriv u 0 + A u₀ = 0 := h.init_u ▸ hheat 0
  have h0 : β • u₀ = 0 := by
    calc β • u₀ = (deriv u 0 + β • u₀ + A u₀) - (deriv u 0 + A u₀) := by abel
      _ = 0 - 0 := by rw [heq0, hh0]
      _ = 0 := sub_zero 0
  exact hu₀ ((smul_eq_zero.mp h0).resolve_left hβ)

end HeatCapacityMemory

/-! ### 6. Model Class 4 (General `α, β`): Third-Order Evolutionary Equation and Hierarchy -/

section GeneralThirdOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Initial temperature acceleration
`df₀ - (β • 1 + A) u₁ + ((β * ν) • 1 - α • A) u₀` for the general single-mode memory problem at
`t = 0`, where `u₁` denotes the initial velocity `u'(0)` and `df₀` denotes `f'(0)`. -/
def generalMemoryInitialAccel (A : H →L[ℝ] H) (α β ν : ℝ) (u₀ u₁ df₀ : H) : H :=
  df₀ - (β • (1 : H →L[ℝ] H) + A) u₁ + ((β * ν) • (1 : H →L[ℝ] H) - α • A) u₀

/-- Definitional unfolding of `generalMemoryInitialAccel`. -/
theorem generalMemoryInitialAccel_def (A : H →L[ℝ] H) (α β ν : ℝ) (u₀ u₁ df₀ : H) :
    generalMemoryInitialAccel A α β ν u₀ u₁ df₀ =
      df₀ - (β • (1 : H →L[ℝ] H) + A) u₁ + ((β * ν) • (1 : H →L[ℝ] H) - α • A) u₀ := rfl

/-- Without memory (`α = 0, β = 0`), `generalMemoryInitialAccel` reduces to `df₀ - A u₁`. -/
@[simp, grind =] theorem generalMemoryInitialAccel_zero_memory
    (A : H →L[ℝ] H) (ν : ℝ) (u₀ u₁ df₀ : H) :
    generalMemoryInitialAccel A 0 0 ν u₀ u₁ df₀ = df₀ - A u₁ := by
  simp [generalMemoryInitialAccel_def]

/-- At zero initial state, velocity, and forcing derivative, `generalMemoryInitialAccel`
vanishes. -/
@[simp, grind =] theorem generalMemoryInitialAccel_zero (A : H →L[ℝ] H) (α β ν : ℝ) :
    generalMemoryInitialAccel A α β ν 0 0 0 = 0 := by
  simp [generalMemoryInitialAccel_def]

/-- Specialization of `generalMemoryInitialAccel` to pure heat-flux memory (`β = 0`):
`df₀ - A u₁ - α • A u₀`, matching the heat-flux memory telegraph equation at `t = 0`. -/
theorem generalMemoryInitialAccel_fluxMemory (A : H →L[ℝ] H) (α ν : ℝ) (u₀ u₁ df₀ : H) :
    generalMemoryInitialAccel A α 0 ν u₀ u₁ df₀ = df₀ - A u₁ - α • A u₀ := by
  simp [generalMemoryInitialAccel_def, sub_eq_add_neg]

/-- Specialization of `generalMemoryInitialAccel` to pure heat-capacity memory (`α = 0`):
`df₀ - (β • 1 + A) u₁ + (β * ν) • u₀`, matching the heat-capacity memory telegraph equation at
`t = 0`. -/
theorem generalMemoryInitialAccel_capacityMemory (A : H →L[ℝ] H) (β ν : ℝ) (u₀ u₁ df₀ : H) :
    generalMemoryInitialAccel A 0 β ν u₀ u₁ df₀ =
      df₀ - (β • (1 : H →L[ℝ] H) + A) u₁ + (β * ν) • u₀ := by
  simp [generalMemoryInitialAccel_def]

private def generalPrimaryResidual (A : H →L[ℝ] H) (α β ν : ℝ)
    (f u v w : ℝ → H) (t : ℝ) : H :=
  deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) - f t

private def generalShiftedResidual (A : H →L[ℝ] H) (α μ β ν : ℝ)
    (f u v : ℝ → H) (t : ℝ) : H :=
  iteratedDeriv 2 u t + (ν + β) • deriv u t + A (deriv u t) + (ν + α) • A (u t) +
    (α * (ν - μ)) • A (v t) - deriv f t - ν • f t

private def generalThirdOrderResidual (A : H →L[ℝ] H) (α μ β ν : ℝ)
    (f u : ℝ → H) (t : ℝ) : H :=
  iteratedDeriv 3 u t + ((μ + ν + β) • (1 : H →L[ℝ] H) + A) (iteratedDeriv 2 u t) +
    ((μ + ν) • (β • (1 : H →L[ℝ] H) + A) + (ν * (μ - β)) • (1 : H →L[ℝ] H) + α • A) (deriv u t) +
    (ν * (μ + α)) • A (u t) -
    (iteratedDeriv 2 f t + (μ + ν) • deriv f t + (μ * ν) • f t)

/-- First operator-factorization step `(d/dt + ν) R = S`: eliminating `w` using
`w' = u - ν • w`. -/
private theorem hasDerivAt_generalPrimaryResidual
    {A : H →L[ℝ] H} {α μ β ν : ℝ} {f u v w : ℝ → H}
    (hf : Differentiable ℝ f) (hu : ContDiff ℝ 2 u)
    (hv : ∀ t, HasDerivAt v (u t - μ • v t) t)
    (hw : ∀ t, HasDerivAt w (u t - ν • w t) t) (t : ℝ) :
    HasDerivAt (generalPrimaryResidual A α β ν f u v w)
      (generalShiftedResidual A α μ β ν f u v t -
        ν • generalPrimaryResidual A α β ν f u v w t) t := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd_du : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    simpa using hasDerivAt_iteratedDeriv (m := 1) hu (by norm_num) t
  have hd_bu : HasDerivAt (fun s ↦ β • u s) (β • deriv u t) t :=
    ((hu_diff t).hasDerivAt).const_smul β
  have hd_Au : HasDerivAt (fun s ↦ A (u s)) (A (deriv u t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t (hu_diff t).hasDerivAt
  have hd_w : HasDerivAt (fun s ↦ (β * ν) • w s) ((β * ν) • (u t - ν • w t)) t :=
    (hw t).const_smul (β * ν)
  have hd_v : HasDerivAt (fun s ↦ α • A (v s)) (α • A (u t - μ • v t)) t :=
    (A.hasFDerivAt.comp_hasDerivAt t (hv t)).const_smul α
  refine (((((hd_du.add hd_bu).add hd_Au).sub hd_w).add hd_v).sub (hf t).hasDerivAt).congr_deriv ?_
  dsimp [generalPrimaryResidual, generalShiftedResidual]
  simp only [map_sub, map_smul]
  match_scalars <;> ring1

/-- Second operator-factorization step `(d/dt + μ) S = generalThirdOrderResidual`: eliminating `v`
using `v' = u - μ • v`. -/
private theorem hasDerivAt_generalShiftedResidual
    {A : H →L[ℝ] H} {α μ β ν : ℝ} {f u v : ℝ → H}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 3 u)
    (hv : ∀ t, HasDerivAt v (u t - μ • v t) t) (t : ℝ) :
    HasDerivAt (generalShiftedResidual A α μ β ν f u v)
      (generalThirdOrderResidual A α μ β ν f u t -
        μ • generalShiftedResidual A α μ β ν f u v t) t := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd_u2 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t :=
    hasDerivAt_iteratedDeriv (m := 2) hu (by norm_num) t
  have hd_du : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    simpa using hasDerivAt_iteratedDeriv (m := 1) hu2 (by norm_num) t
  have hd_sdu : HasDerivAt (fun s ↦ (ν + β) • deriv u s) ((ν + β) • iteratedDeriv 2 u t) t :=
    hd_du.const_smul (ν + β)
  have hd_Adu : HasDerivAt (fun s ↦ A (deriv u s)) (A (iteratedDeriv 2 u t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t hd_du
  have hd_sAu : HasDerivAt (fun s ↦ (ν + α) • A (u s)) ((ν + α) • A (deriv u t)) t :=
    (A.hasFDerivAt.comp_hasDerivAt t (hu_diff t).hasDerivAt).const_smul (ν + α)
  have hd_Av : HasDerivAt (fun s ↦ (α * (ν - μ)) • A (v s))
      ((α * (ν - μ)) • A (u t - μ • v t)) t :=
    (A.hasFDerivAt.comp_hasDerivAt t (hv t)).const_smul (α * (ν - μ))
  have hd_df : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
    simpa using hasDerivAt_iteratedDeriv (m := 1) hf (by norm_num) t
  have hd_sf : HasDerivAt (fun s ↦ ν • f s) (ν • deriv f t) t :=
    ((hf_diff t).hasDerivAt).const_smul ν
  refine ((((((hd_u2.add hd_sdu).add hd_Adu).add hd_sAu).add hd_Av).sub hd_df).sub
    hd_sf).congr_deriv ?_
  dsimp [generalShiftedResidual, generalThirdOrderResidual]
  simp only [add_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
  match_scalars <;> ring1

/-- **Forward elimination for the general single-mode memory system**: any global single-mode
solution with `C^2` forcing `f` satisfies `u(0) = u₀`,
`u'(0) = capacityMemoryInitialVel A β u₀ (f 0)`,
`u''(0) = generalMemoryInitialAccel A α β ν u₀ u'(0) (f'(0))`, and the third-order operator
evolutionary equation on all of `ℝ`. -/
theorem generalMemory_thirdOrder_eq {A : H →L[ℝ] H} {α μ β ν : ℝ} {u₀ : H} {f u v w : ℝ → H}
    (h : IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) (hf : ContDiff ℝ 2 f) :
    u 0 = u₀ ∧
      deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0) ∧
      iteratedDeriv 2 u 0 =
        generalMemoryInitialAccel A α β ν u₀
          (capacityMemoryInitialVel A β u₀ (f 0)) (deriv f 0) ∧
      ∀ t, iteratedDeriv 3 u t + ((μ + ν + β) • (1 : H →L[ℝ] H) + A) (iteratedDeriv 2 u t) +
        ((μ + ν) • (β • (1 : H →L[ℝ] H) + A) + (ν * (μ - β)) • (1 : H →L[ℝ] H) + α • A)
          (deriv u t) +
        (ν * (μ + α)) • A (u t) =
        iteratedDeriv 2 f t + (μ + ν) • deriv f t + (μ * ν) • f t := by
  have hf2 : ContDiff ℝ (2 : ℕ) f := by simpa using hf
  have hu3 : ContDiff ℝ 3 u := by simpa using (h.contDiff hf2).1
  have hu2 : ContDiff ℝ 2 u := hu3.of_le (by norm_num)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  let u₁ := capacityMemoryInitialVel A β u₀ (f 0)
  have hdu0 : deriv u 0 = u₁ := by
    have heq0 := h.deriv_u_eq 0
    rw [h.init_u, h.init_v, h.init_w] at heq0
    simp only [map_zero, smul_zero, add_zero, sub_zero] at heq0
    dsimp [u₁]
    rw [heq0, capacityMemoryInitialVel_def, add_apply, smul_apply, one_apply_eq_self]
    abel
  have hR_zero : generalPrimaryResidual A α β ν f u v w = 0 :=
    funext fun t ↦ sub_eq_zero.mpr (h.eq_u t)
  have hS_zero : ∀ t, generalShiftedResidual A α μ β ν f u v t = 0 := fun t ↦ by
    have hdR := hasDerivAt_generalPrimaryResidual (A := A) (α := α) (μ := μ) (β := β) (ν := ν)
      hf_diff hu2 h.hasDerivAt_v h.hasDerivAt_w t
    have hd0 : HasDerivAt (generalPrimaryResidual A α β ν f u v w) 0 t :=
      hR_zero ▸ hasDerivAt_const t (0 : H)
    have heq := hdR.unique hd0
    have hRt : generalPrimaryResidual A α β ν f u v w t = 0 := congrFun hR_zero t
    rw [hRt, smul_zero, sub_zero] at heq
    exact heq
  have hu20 : iteratedDeriv 2 u 0 = generalMemoryInitialAccel A α β ν u₀ u₁ (deriv f 0) := by
    have hS0 := hS_zero 0
    dsimp [generalShiftedResidual] at hS0
    rw [h.init_u, h.init_v, hdu0, map_zero, smul_zero, add_zero] at hS0
    have hνf0 : ν • f 0 = ν • (u₁ + β • u₀ + A u₀) := congrArg (ν • ·) (by
      dsimp [u₁]
      rw [capacityMemoryInitialVel_def, add_apply, smul_apply, one_apply_eq_self]
      abel)
    rw [hνf0] at hS0
    rw [generalMemoryInitialAccel_def]
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
    exact eq_of_sub_eq_zero (by
      rw [← hS0]
      match_scalars <;> ring1)
  refine ⟨h.init_u, hdu0, hu20, fun t ↦ ?_⟩
  have hdS := hasDerivAt_generalShiftedResidual (A := A) (α := α) (μ := μ) (β := β) (ν := ν)
    hf hu3 h.hasDerivAt_v t
  have hS_fun : generalShiftedResidual A α μ β ν f u v = 0 := funext hS_zero
  have hd0 : HasDerivAt (generalShiftedResidual A α μ β ν f u v) 0 t :=
    hS_fun ▸ hasDerivAt_const t (0 : H)
  have heq := hdS.unique hd0
  rw [hS_zero t, smul_zero, sub_zero] at heq
  exact sub_eq_zero.mp heq

/-- **Converse reconstruction for the general single-mode memory system**: on a complete Hilbert
space, any `C^3` solution `u` of the third-order operator evolutionary Cauchy problem with the
prescribed initial data `(u₀, u₁, u₂)` reconstructs a global solution of the first-order
single-mode system via `v = expHistoryIntegral μ u` and `w = expHistoryIntegral ν u`. -/
theorem isGlobalSingleModeSolution_of_generalMemory_thirdOrder [CompleteSpace H]
    {A : H →L[ℝ] H} {α μ β ν : ℝ} {u₀ : H} {f u : ℝ → H}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 3 u)
    (hu₀ : u 0 = u₀)
    (hdu₀ : deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0))
    (hu2₀ : iteratedDeriv 2 u 0 =
      generalMemoryInitialAccel A α β ν u₀
        (capacityMemoryInitialVel A β u₀ (f 0)) (deriv f 0))
    (heq : ∀ t, iteratedDeriv 3 u t + ((μ + ν + β) • (1 : H →L[ℝ] H) + A) (iteratedDeriv 2 u t) +
      ((μ + ν) • (β • (1 : H →L[ℝ] H) + A) + (ν * (μ - β)) • (1 : H →L[ℝ] H) + α • A)
        (deriv u t) +
      (ν * (μ + α)) • A (u t) =
      iteratedDeriv 2 f t + (μ + ν) • deriv f t + (μ * ν) • f t) :
    IsGlobalSingleModeSolution A α μ β ν u₀ f u
      (expHistoryIntegral μ u) (expHistoryIntegral ν u) := by
  let v := expHistoryIntegral μ u
  let w := expHistoryIntegral ν u
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hv_deriv := hasDerivAt_expHistoryIntegral_of_continuous μ hu_diff.continuous
  have hw_deriv := hasDerivAt_expHistoryIntegral_of_continuous ν hu_diff.continuous
  have hS0 : generalShiftedResidual A α μ β ν f u v 0 = 0 := by
    dsimp [generalShiftedResidual, v]
    rw [hu2₀, hdu₀, hu₀, expHistoryIntegral_zero, map_zero, smul_zero, add_zero,
      generalMemoryInitialAccel_def, capacityMemoryInitialVel_def]
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, map_add, map_sub, map_smul]
    match_scalars <;> ring1
  have hS_deriv (t : ℝ) : HasDerivAt (generalShiftedResidual A α μ β ν f u v)
      (-(μ • generalShiftedResidual A α μ β ν f u v t)) t := by
    refine (hasDerivAt_generalShiftedResidual (A := A) (α := α) (μ := μ) (β := β) (ν := ν)
      hf hu hv_deriv t).congr_deriv ?_
    have ht : generalThirdOrderResidual A α μ β ν f u t = 0 := sub_eq_zero.mpr (heq t)
    rw [ht, zero_sub]
  have hS_zero := eq_zero_of_hasDerivAt_neg_smul hS0 hS_deriv
  have hR0 : generalPrimaryResidual A α β ν f u v w 0 = 0 := by
    dsimp [generalPrimaryResidual, v, w]
    rw [hdu₀, hu₀, expHistoryIntegral_zero, expHistoryIntegral_zero, map_zero,
      capacityMemoryInitialVel_def]
    simp only [smul_zero, sub_zero, add_zero, add_apply, smul_apply, one_apply_eq_self]
    abel
  have hR_deriv (t : ℝ) : HasDerivAt (generalPrimaryResidual A α β ν f u v w)
      (-(ν • generalPrimaryResidual A α β ν f u v w t)) t := by
    refine (hasDerivAt_generalPrimaryResidual (A := A) (α := α) (μ := μ) (β := β) (ν := ν)
      hf_diff hu2 hv_deriv hw_deriv t).congr_deriv ?_
    rw [hS_zero t, zero_sub]
  have hR_zero := eq_zero_of_hasDerivAt_neg_smul hR0 hR_deriv
  refine IsGlobalSingleModeSolution.of_hasDerivAt (fun t ↦ ?_) hv_deriv hw_deriv hu₀
    (expHistoryIntegral_zero μ u) (expHistoryIntegral_zero ν u)
  have hRt := hR_zero t
  dsimp [generalPrimaryResidual] at hRt
  have hdu_t : deriv u t = f t - β • u t - A (u t) + (β * ν) • w t - α • A (v t) :=
    eq_of_sub_eq_zero (by calc
      deriv u t - (f t - β • u t - A (u t) + (β * ν) • w t - α • A (v t))
          = deriv u t + β • u t + A (u t) - (β * ν) • w t + α • A (v t) - f t := by abel
      _ = 0 := hRt)
  exact hdu_t ▸ (hu_diff t).hasDerivAt

/-- **Two-way equivalence for the general single-mode memory system**: on a complete Hilbert space
with `C^2` forcing `f`, `u` extends to a global solution of the first-order single-mode system if
and only if `u` is `C^3` and solves the third-order operator evolutionary Cauchy problem. -/
theorem generalMemory_thirdOrder_iff [CompleteSpace H] (A : H →L[ℝ] H) (α μ β ν : ℝ)
    (u₀ : H) {f : ℝ → H} (hf : ContDiff ℝ 2 f) (u : ℝ → H) :
    (∃ v w, IsGlobalSingleModeSolution A α μ β ν u₀ f u v w) ↔
      ContDiff ℝ 3 u ∧ u 0 = u₀ ∧
        deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0) ∧
        iteratedDeriv 2 u 0 =
          generalMemoryInitialAccel A α β ν u₀
            (capacityMemoryInitialVel A β u₀ (f 0)) (deriv f 0) ∧
        ∀ t, iteratedDeriv 3 u t + ((μ + ν + β) • (1 : H →L[ℝ] H) + A) (iteratedDeriv 2 u t) +
          ((μ + ν) • (β • (1 : H →L[ℝ] H) + A) + (ν * (μ - β)) • (1 : H →L[ℝ] H) + α • A)
            (deriv u t) +
          (ν * (μ + α)) • A (u t) =
          iteratedDeriv 2 f t + (μ + ν) • deriv f t + (μ * ν) • f t := by
  constructor
  · rintro ⟨v, w, h⟩
    have hf2 : ContDiff ℝ (2 : ℕ) f := by simpa using hf
    have hu3 : ContDiff ℝ 3 u := by simpa using (h.contDiff hf2).1
    obtain ⟨hu₀, hdu₀, hu2₀, heq⟩ := generalMemory_thirdOrder_eq h hf
    exact ⟨hu3, hu₀, hdu₀, hu2₀, heq⟩
  · rintro ⟨hu3, hu₀, hdu₀, hu2₀, heq⟩
    exact ⟨_, _,
      isGlobalSingleModeSolution_of_generalMemory_thirdOrder hf hu3 hu₀ hdu₀ hu2₀ heq⟩

/-- **Global existence and uniqueness for the general third-order operator evolutionary Cauchy
problem** on any complete Hilbert space with `C^2` forcing `f`. -/
theorem existsUnique_generalMemory_thirdOrder_solution [CompleteSpace H]
    (A : H →L[ℝ] H) (α μ β ν : ℝ) (u₀ : H) {f : ℝ → H} (hf : ContDiff ℝ 2 f) :
    ∃! u : ℝ → H, ContDiff ℝ 3 u ∧ u 0 = u₀ ∧
      deriv u 0 = capacityMemoryInitialVel A β u₀ (f 0) ∧
      iteratedDeriv 2 u 0 =
        generalMemoryInitialAccel A α β ν u₀
          (capacityMemoryInitialVel A β u₀ (f 0)) (deriv f 0) ∧
      ∀ t, iteratedDeriv 3 u t + ((μ + ν + β) • (1 : H →L[ℝ] H) + A) (iteratedDeriv 2 u t) +
        ((μ + ν) • (β • (1 : H →L[ℝ] H) + A) + (ν * (μ - β)) • (1 : H →L[ℝ] H) + α • A)
          (deriv u t) +
        (ν * (μ + α)) • A (u t) =
        iteratedDeriv 2 f t + (μ + ν) • deriv f t + (μ * ν) • f t := by
  obtain ⟨u, v, w, hsol⟩ := exists_isGlobalSingleModeSolution A α μ β ν u₀ hf.continuous
  refine ⟨u, (generalMemory_thirdOrder_iff A α μ β ν u₀ hf u).mp ⟨v, w, hsol⟩, fun y hy ↦ ?_⟩
  obtain ⟨_, _, hysol⟩ := (generalMemory_thirdOrder_iff A α μ β ν u₀ hf y).mpr hy
  exact (hysol.unique hsol).1

/-- Concrete infinite-dimensional Hilbert-space witness simultaneously inhabiting a non-scalar
strictly positive operator `A`, smooth trajectories for the classical, heat-flux memory,
heat-capacity memory, and general two-kernel single-mode regimes, the first-, second-, and
third-order operator equations, composite energy stability, and the structural separation of both
memory regimes from classical heat conduction. -/
theorem exists_infiniteDimensional_singleMode_hierarchy_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (e : ℕ → E) (A : E →L[ℝ] E)
      (α μ β ν : ℝ) (u₀ : E) (u₁ u₂ u₃ u₄ : ℝ → E),
      Orthonormal ℝ e ∧ IsStrictlyPositive A ∧ (∀ c : ℝ, A ≠ c • 1) ∧
      u₀ ≠ 0 ∧ A u₀ ≠ 0 ∧ 0 < α ∧ 0 < μ ∧ 0 < β ∧ 0 < ν ∧
      (Differentiable ℝ u₁ ∧ u₁ 0 = u₀ ∧ ∀ t, deriv u₁ t + A (u₁ t) = 0) ∧
      (ContDiff ℝ 2 u₂ ∧ u₂ 0 = u₀ ∧ deriv u₂ 0 = -A u₀ ∧
        (∀ t, iteratedDeriv 2 u₂ t + (μ • (1 : E →L[ℝ] E) + A) (deriv u₂ t) +
          (μ + α) • A (u₂ t) = 0) ∧
        ¬ ∀ t, deriv u₂ t + A (u₂ t) = 0) ∧
      (ContDiff ℝ 2 u₃ ∧ u₃ 0 = u₀ ∧
        deriv u₃ 0 = capacityMemoryInitialVel A β u₀ 0 ∧
        (∀ t, iteratedDeriv 2 u₃ t + ((β + ν) • (1 : E →L[ℝ] E) + A) (deriv u₃ t) +
          ν • A (u₃ t) = 0) ∧
        ¬ ∀ t, deriv u₃ t + A (u₃ t) = 0) ∧
      (ContDiff ℝ 3 u₄ ∧ u₄ 0 = u₀ ∧
        deriv u₄ 0 = capacityMemoryInitialVel A β u₀ 0 ∧
        iteratedDeriv 2 u₄ 0 =
          generalMemoryInitialAccel A α β ν u₀ (capacityMemoryInitialVel A β u₀ 0) 0 ∧
        (∀ t, iteratedDeriv 3 u₄ t + ((μ + ν + β) • (1 : E →L[ℝ] E) + A) (iteratedDeriv 2 u₄ t) +
          ((μ + ν) • (β • (1 : E →L[ℝ] E) + A) + (ν * (μ - β)) • (1 : E →L[ℝ] E) + α • A)
            (deriv u₄ t) +
          (ν * (μ + α)) • A (u₄ t) = 0) ∧
        ∀ t ≥ 0, ‖u₄ t‖ ≤ ‖u₀‖) := by
  obtain ⟨E, _, _, _, e, A, hA_fact, _, _, _, _, u₀, _, _, _, _,
    horth, hnonscalar, hu₀_ne, hnorm_u₀, _⟩ := exists_infiniteDimensional_local_cauchy_witness
  have hA_sp : IsStrictlyPositive A := hA_fact.out
  have hA_pos : A.IsPositive := isPositive_of_isStrictlyPositive hA_sp
  have hAu₀_ne : A u₀ ≠ 0 := fun h0 ↦ by
    rw [OperatorHilbertSpace.norm_eq_sqrt_inner, OperatorHilbertSpace.toVec_ofVec, h0,
      inner_zero_left, Real.sqrt_zero] at hnorm_u₀
    have hpos : (0 : ℝ) < Real.sqrt 7 := by positivity
    linarith
  have hf0_cont : Continuous (0 : ℝ → E) := continuous_const
  have hf0_c1 : ContDiff ℝ 1 (0 : ℝ → E) := contDiff_const
  have hf0_c2 : ContDiff ℝ 2 (0 : ℝ → E) := contDiff_const
  obtain ⟨u₁, _, _, hsol₁⟩ := exists_isGlobalSingleModeSolution A 0 1 0 4 u₀ hf0_cont
  obtain ⟨u₂, v₂, w₂, hsol₂⟩ := exists_isGlobalSingleModeSolution A 3 1 0 4 u₀ hf0_cont
  obtain ⟨u₃, v₃, w₃, hsol₃⟩ := exists_isGlobalSingleModeSolution A 0 1 2 4 u₀ hf0_cont
  obtain ⟨u₄, v₄, w₄, hsol₄⟩ := exists_isGlobalSingleModeSolution A 3 1 2 4 u₀ hf0_cont
  obtain ⟨hu₂_c2, hu₂_0, hdu₂_0, hu₂_eq⟩ :=
    (fluxMemory_telegraph_iff A 3 1 4 u₀ hf0_c1 u₂).mp ⟨v₂, w₂, hsol₂⟩
  obtain ⟨hu₃_c2, hu₃_0, hdu₃_0, hu₃_eq⟩ :=
    (capacityMemory_telegraph_iff A 1 2 4 u₀ hf0_c1 u₃).mp ⟨v₃, w₃, hsol₃⟩
  obtain ⟨hu₄_c3, hu₄_0, hdu₄_0, hdu₄_20, hu₄_eq⟩ :=
    (generalMemory_thirdOrder_iff A 3 1 2 4 u₀ hf0_c2 u₄).mp ⟨v₄, w₄, hsol₄⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, e, A, 3, 1, 2, 4,
    u₀, u₁, u₂, u₃, u₄, horth, hA_sp, hnonscalar, hu₀_ne, hAu₀_ne,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hsol₁.classical_heat_eq,
    ⟨hu₂_c2, hu₂_0, by simpa using hdu₂_0, fun t ↦ by simpa using hu₂_eq t,
      not_classical_heat_of_fluxMemory hsol₂ (by norm_num) hAu₀_ne⟩,
    ⟨hu₃_c2, hu₃_0, hdu₃_0, fun t ↦ by simpa using hu₃_eq t,
      not_classical_heat_of_capacityMemory hsol₃ (by norm_num) hu₀_ne⟩,
    ⟨hu₄_c3, hu₄_0, hdu₄_0, by simpa using hdu₄_20, fun t ↦ by simpa using hu₄_eq t,
      fun t ht ↦ ?_⟩⟩
  have hint0 : MeasureTheory.IntegrableOn (fun s ↦ ‖(0 : ℝ → E) s‖) (Set.Icc 0 t) := by
    simpa only [Pi.zero_apply, norm_zero] using MeasureTheory.integrableOn_zero
  have hst := singleMode_norm_solution_le hA_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsol₄.isSingleModeCauchySolution ht hint0
  simpa using hst

end GeneralThirdOrder

end Papers.arxiv_2111_14090
