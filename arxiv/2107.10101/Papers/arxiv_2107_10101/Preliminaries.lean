/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Vasquez-Beltran, B. Jayawardhana, R.
   Peletier, "Modeling and analysis of Duhem hysteresis operators with butterfly loops",
   arXiv:2107.10101v1, https://arxiv.org/abs/2107.10101. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DuhemHysteresis.Branches
public import PaperLib.Analysis.ODE.DuhemHysteresis.Periodic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminaries and Monotone Input Parameterizations for Duhem Hysteresis

This module formalizes Section II (``) and Section III.A
(`The Duhem operator with monotonic inputs`) of M. A. Vasquez-Beltran, B. Jayawardhana, and
R. Peletier, *Modeling and analysis of Duhem hysteresis operators with butterfly loops*
(`arXiv:2107.10101v1`):

1. **Shift, continuation, Duhem operator, and anhysteresis curve**:
   `rightShiftOp` ($\mathcal{S}_\tau$), `rightContinuationOp` ($\mathcal{R}_\tau$),
   `duhemOperator` ($\Phi$), `anhysteresisPlaneSet` ($\mathcal{A}$), Babuška vertical
   monotonicity predicates (`IsBabuskaMonotone`, `IsBabuskaStrictMonotone`,
   `IsBabuskaDivergent`), and the sign partition of $f_1(\upsilon, \gamma) - f_2(\upsilon, \gamma)$
   across $\mathcal{A}$.
2. **Input-parameterized monotone branches (`upParam`, `downParam`)**:
   parameterizations $\mathcal{Y}_{u_+}$ and $\mathcal{Y}_{u_-}$ on
   $[\upsilon_{\min}, \upsilon_{\max}]$, uniqueness of the parameterization from
   $Y_u(t, y_0) = \mathcal{Y}_u(u(t), y_0)$, and the integral formulas
   `` and ``.
3. **Non-intersection of monotone branch trajectories (``)**:
   weak order preservation (`non_intersecting_calYu_a`) and strict non-intersection
   (`non_intersecting_calYu_b_up`, `non_intersecting_calYu_b_down`).

## Source correspondence

* `main.tex`: Section II (``,
  ``, ``, ``,
  ``, ``) and Section III.A
  (``, ``, ``).

## Formalization notes

None in Section II or Section III.A.
-/

@[expose] public section

namespace Papers.arxiv_2107_10101

open DuhemHysteresis Filter Function MeasureTheory Set
open scoped Topology

section Preliminaries

/-- Right-shift operator `mathcal{S}_τ` (``). -/
def rightShiftOp (τ : ℝ) (v : ℝ → ℝ) : ℝ → ℝ := rightShift τ v

theorem rightShiftOp_def (τ : ℝ) (v : ℝ → ℝ) : rightShiftOp τ v = rightShift τ v := rfl

@[simp, grind =]
theorem rightShiftOp_apply (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    rightShiftOp τ v t = v (t + τ) := rfl

/-- Right-continuation operator `mathcal{R}_τ` (``). -/
noncomputable def rightContinuationOp (τ : ℝ) (v : ℝ → ℝ) : ℝ → ℝ := rightContinuation τ v

theorem rightContinuationOp_def (τ : ℝ) (v : ℝ → ℝ) :
    rightContinuationOp τ v = rightContinuation τ v := rfl

@[simp, grind =]
theorem rightContinuationOp_apply (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    rightContinuationOp τ v t = if t ≤ τ then v t else v τ := rfl

/-- Scalar Duhem hysteresis operator `Φ` (``). -/
noncomputable def duhemOperator (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) : ℝ → ℝ :=
  duhemOp f₁ f₂ u y₀

theorem duhemOperator_def (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (y₀ : ℝ) :
    duhemOperator f₁ f₂ u y₀ = duhemOp f₁ f₂ u y₀ := rfl

@[simp, grind =]
theorem duhemOperator_apply (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (y₀ t : ℝ) :
    duhemOperator f₁ f₂ u y₀ t = duhemOp f₁ f₂ u y₀ t := rfl

/-- Output signal `Y_u(t, y₀) := [Φ(u, y₀)](t)`. -/
noncomputable def outputMap (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t y₀ : ℝ) : ℝ :=
  duhemOp f₁ f₂ u y₀ t

theorem outputMap_def (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    outputMap f₁ f₂ u = fun t y₀ ↦ duhemOp f₁ f₂ u y₀ t := rfl

@[simp, grind =]
theorem outputMap_apply (f₁ f₂ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t y₀ : ℝ) :
    outputMap f₁ f₂ u t y₀ = duhemOp f₁ f₂ u y₀ t := rfl

/-- Rate-independence of `duhemOperator`: reparameterizing time by a nondecreasing
`LocallyACOnNonneg` map `φ` with `φ 0 = 0` commutes with `duhemOperator`. -/
theorem duhemOperator_comp_of_monotoneOn {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u φ : ℝ → ℝ} (hu : LocallyACOnNonneg u) (hφ : LocallyACOnNonneg φ)
    (hφ0 : φ 0 = 0) (hφ_mono : MonotoneOn φ (Ici 0)) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    duhemOperator f₁ f₂ (u ∘ φ) y₀ t = duhemOperator f₁ f₂ u y₀ (φ t) :=
  duhemOp_comp_of_monotoneOn hf₁ hf₂ hLip hμ₁ hμ₂ hu hφ hφ0 hφ_mono y₀ ht

/-- Semigroup property of `duhemOperator` (``):
`S_τ(Φ(u, y₀)) = Φ(S_τ(u), [S_τ(y)](0))` on `[0, ∞)` for `τ ≥ 0`. -/
theorem rightShift_duhemOperator {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    rightShiftOp τ (duhemOperator f₁ f₂ u y₀) t =
      duhemOperator f₁ f₂ (rightShiftOp τ u) (rightShiftOp τ (duhemOperator f₁ f₂ u y₀) 0) t := by
  simp only [rightShiftOp_apply, duhemOperator_apply, zero_add]
  exact rightShift_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀ hτ ht

/-- The anhysteresis curve `mathcal{A} = {(v, γ) ∈ ℝ² | γ = α(v)}`
(``). -/
def anhysteresisPlaneSet (α : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 = α p.1}

@[simp, grind =]
theorem mem_anhysteresisPlaneSet_iff (α : ℝ → ℝ) (v γ : ℝ) :
    (v, γ) ∈ anhysteresisPlaneSet α ↔ γ = α v := Iff.rfl

/-- Babuška monotonicity conditions (``,
``): `f₁(v, ·)` is nonincreasing and `f₂(v, ·)` is
nondecreasing for every `v ∈ ℝ`. -/
def IsBabuskaMonotone (f₁ f₂ : ℝ → ℝ → ℝ) : Prop :=
  (∀ v γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → f₁ v γ₂ ≤ f₁ v γ₁) ∧
    (∀ v γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → f₂ v γ₁ ≤ f₂ v γ₂)

@[simp, grind =]
theorem isBabuskaMonotone_iff (f₁ f₂ : ℝ → ℝ → ℝ) :
    IsBabuskaMonotone f₁ f₂ ↔
      (∀ v γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → f₁ v γ₂ ≤ f₁ v γ₁) ∧
        (∀ v γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → f₂ v γ₁ ≤ f₂ v γ₂) := Iff.rfl

/-- Strict Babuška vertical monotonicity (``,
``): `f₁(v, ·)` is strictly decreasing and `f₂(v, ·)`
is strictly increasing for every `v ∈ ℝ`. -/
def IsBabuskaStrictMonotone (f₁ f₂ : ℝ → ℝ → ℝ) : Prop :=
  (∀ v : ℝ, StrictAnti (f₁ v)) ∧ (∀ v : ℝ, StrictMono (f₂ v))

@[simp, grind =]
theorem isBabuskaStrictMonotone_iff (f₁ f₂ : ℝ → ℝ → ℝ) :
    IsBabuskaStrictMonotone f₁ f₂ ↔
      (∀ v : ℝ, StrictAnti (f₁ v)) ∧ (∀ v : ℝ, StrictMono (f₂ v)) := Iff.rfl

/-- Reversed strict Babuška vertical monotonicity (``,
``): `f₁(v, ·)` is strictly increasing and `f₂(v, ·)` is
strictly decreasing for every `v ∈ ℝ`. -/
def IsBabuskaDivergent (f₁ f₂ : ℝ → ℝ → ℝ) : Prop :=
  (∀ v : ℝ, StrictMono (f₁ v)) ∧ (∀ v : ℝ, StrictAnti (f₂ v))

@[simp, grind =]
theorem isBabuskaDivergent_iff (f₁ f₂ : ℝ → ℝ → ℝ) :
    IsBabuskaDivergent f₁ f₂ ↔ (∀ v : ℝ, StrictMono (f₁ v)) ∧ (∀ v : ℝ, StrictAnti (f₂ v)) :=
  Iff.rfl

theorem IsBabuskaStrictMonotone.isBabuskaMonotone {f₁ f₂ : ℝ → ℝ → ℝ}
    (hStrict : IsBabuskaStrictMonotone f₁ f₂) : IsBabuskaMonotone f₁ f₂ :=
  ⟨fun v _ _ h ↦ (hStrict.1 v).antitone h, fun v _ _ h ↦ (hStrict.2 v).monotone h⟩

/-- Every Babuška-monotone pair `(f₁, f₂)` satisfies `IsDuhemOneSidedLipschitz` with
zero rates `μ₁ = μ₂ = 0`. -/
theorem IsBabuskaMonotone.isDuhemOneSidedLipschitz {f₁ f₂ : ℝ → ℝ → ℝ}
    (hBab : IsBabuskaMonotone f₁ f₂) :
    IsDuhemOneSidedLipschitz f₁ f₂ (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun v γ₁ γ₂ ↦ ?_, fun v γ₁ γ₂ ↦ ?_⟩
  · simp only [zero_mul]
    rcases le_total γ₁ γ₂ with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hBab.1 v γ₁ γ₂ h))
        (sub_nonpos.mpr h)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hBab.1 v γ₂ γ₁ h))
        (sub_nonneg.mpr h)
  · simp only [neg_zero, zero_mul]
    rcases le_total γ₁ γ₂ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hBab.2 v γ₁ γ₂ h))
        (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hBab.2 v γ₂ γ₁ h)) (sub_nonneg.mpr h)

/-- Sign partition across the anhysteresis curve under Babuška monotonicity (convergent case):
`f₁(v, γ₁) - f₂(v, γ₁) ≤ 0` for `γ₁ ≥ α(v)`. -/
theorem sub_nonpos_of_anhysteresis_babuskaMono {f₁ f₂ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hα : IsAnhysteresisFunction f₁ f₂ α) (hBab : IsBabuskaMonotone f₁ f₂)
    {v γ₁ : ℝ} (hge : α v ≤ γ₁) :
    f₁ v γ₁ - f₂ v γ₁ ≤ 0 := by
  have h1 : f₁ v γ₁ ≤ f₁ v (α v) := hBab.1 v (α v) γ₁ hge
  have h2 : f₂ v (α v) ≤ f₂ v γ₁ := hBab.2 v (α v) γ₁ hge
  linarith [hα.2 v]

/-- Lower-region sign partition across the anhysteresis curve under Babuška monotonicity:
`0 ≤ f₁(v, γ₁) - f₂(v, γ₁)` for `γ₁ ≤ α(v)`. -/
theorem sub_nonneg_of_anhysteresis_babuskaMono {f₁ f₂ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hα : IsAnhysteresisFunction f₁ f₂ α) (hBab : IsBabuskaMonotone f₁ f₂)
    {v γ₁ : ℝ} (hle : γ₁ ≤ α v) :
    0 ≤ f₁ v γ₁ - f₂ v γ₁ := by
  have h1 : f₁ v (α v) ≤ f₁ v γ₁ := hBab.1 v γ₁ (α v) hle
  have h2 : f₂ v γ₁ ≤ f₂ v (α v) := hBab.2 v γ₁ (α v) hle
  linarith [hα.2 v]

/-- Upper-region sign partition across the anhysteresis curve under Babuška divergence:
`0 ≤ f₁(v, γ₁) - f₂(v, γ₁)` for `γ₁ ≥ α(v)`. -/
theorem sub_nonneg_of_anhysteresis_babuskaDiv {f₁ f₂ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hα : IsAnhysteresisFunction f₁ f₂ α) (hDiv : IsBabuskaDivergent f₁ f₂)
    {v γ₁ : ℝ} (hge : α v ≤ γ₁) :
    0 ≤ f₁ v γ₁ - f₂ v γ₁ := by
  have h1 : f₁ v (α v) ≤ f₁ v γ₁ := (hDiv.1 v).monotone hge
  have h2 : f₂ v γ₁ ≤ f₂ v (α v) := (hDiv.2 v).antitone hge
  linarith [hα.2 v]

/-- Lower-region sign partition across the anhysteresis curve under Babuška divergence:
`f₁(v, γ₁) - f₂(v, γ₁) ≤ 0` for `γ₁ ≤ α(v)`. -/
theorem sub_nonpos_of_anhysteresis_babuskaDiv {f₁ f₂ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hα : IsAnhysteresisFunction f₁ f₂ α) (hDiv : IsBabuskaDivergent f₁ f₂)
    {v γ₁ : ℝ} (hle : γ₁ ≤ α v) :
    f₁ v γ₁ - f₂ v γ₁ ≤ 0 := by
  have h1 : f₁ v γ₁ ≤ f₁ v (α v) := (hDiv.1 v).monotone hle
  have h2 : f₂ v (α v) ≤ f₂ v γ₁ := (hDiv.2 v).antitone hle
  linarith [hα.2 v]

end Preliminaries

section MonotoneInputs

/-- Input-parameterized ascending solution `mathcal{Y}_{u_+}(v, y₀)` on `[uPlus 0, uPlus τ₁]`. -/
noncomputable def upParam (f₁ f₂ : ℝ → ℝ → ℝ) (uPlus : ℝ → ℝ) (v y₀ : ℝ) : ℝ :=
  duhemUpBranch f₁ f₂ (uPlus 0) y₀ v

theorem upParam_def (f₁ f₂ : ℝ → ℝ → ℝ) (uPlus : ℝ → ℝ) :
    upParam f₁ f₂ uPlus = fun v y₀ ↦ duhemUpBranch f₁ f₂ (uPlus 0) y₀ v := rfl

@[simp, grind =]
theorem upParam_apply (f₁ f₂ : ℝ → ℝ → ℝ) (uPlus : ℝ → ℝ) (v y₀ : ℝ) :
    upParam f₁ f₂ uPlus v y₀ = duhemUpBranch f₁ f₂ (uPlus 0) y₀ v := rfl

/-- Input-parameterized descending solution `mathcal{Y}_{u_-}(v, y₀)` on
`[uMinus τ₂, uMinus 0]`. -/
noncomputable def downParam (f₁ f₂ : ℝ → ℝ → ℝ) (uMinus : ℝ → ℝ) (v y₀ : ℝ) : ℝ :=
  duhemDownBranch f₁ f₂ (uMinus 0) y₀ v

theorem downParam_def (f₁ f₂ : ℝ → ℝ → ℝ) (uMinus : ℝ → ℝ) :
    downParam f₁ f₂ uMinus = fun v y₀ ↦ duhemDownBranch f₁ f₂ (uMinus 0) y₀ v := rfl

@[simp, grind =]
theorem downParam_apply (f₁ f₂ : ℝ → ℝ → ℝ) (uMinus : ℝ → ℝ) (v y₀ : ℝ) :
    downParam f₁ f₂ uMinus v y₀ = duhemDownBranch f₁ f₂ (uMinus 0) y₀ v := rfl

/-- Defining relation `mathcal{Y}_{u_+}(u_+(t), y₀) = Y_{u_+}(t, y₀)` for every `t ∈ [0, τ₁]`. -/
theorem upParam_comp_eq_outputMap {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uPlus : ℝ → ℝ} (hu : LocallyACOnNonneg uPlus) {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hu_mono : MonotoneOn uPlus (Icc 0 τ₁)) (y₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 τ₁) :
    upParam f₁ f₂ uPlus (uPlus t) y₀ = outputMap f₁ f₂ uPlus t y₀ :=
  (duhemOp_eq_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₁ hu_mono y₀ ht).symm

/-- Defining relation `mathcal{Y}_{u_-}(u_-(t), y₀) = Y_{u_-}(t, y₀)` for every `t ∈ [0, τ₂]`. -/
theorem downParam_comp_eq_outputMap {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uMinus : ℝ → ℝ} (hu : LocallyACOnNonneg uMinus) {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂)
    (hu_anti : AntitoneOn uMinus (Icc 0 τ₂)) (y₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 τ₂) :
    downParam f₁ f₂ uMinus (uMinus t) y₀ = outputMap f₁ f₂ uMinus t y₀ :=
  (duhemOp_eq_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₂ hu_anti y₀ ht).symm

/-- Uniqueness of `upParam`: any function `Ycal` satisfying
`Ycal (uPlus t) y₀ = outputMap f₁ f₂ uPlus t y₀` on `[0, τ₁]` agrees with `upParam` on
`[uPlus 0, uPlus τ₁]`. -/
theorem eq_upParam_of_spec {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uPlus : ℝ → ℝ} (hu : LocallyACOnNonneg uPlus) {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hu_mono : MonotoneOn uPlus (Icc 0 τ₁)) {Ycal : ℝ → ℝ → ℝ}
    (hspec : ∀ t ∈ Icc 0 τ₁, ∀ y₀, Ycal (uPlus t) y₀ = outputMap f₁ f₂ uPlus t y₀)
    {v : ℝ} (hv : v ∈ Icc (uPlus 0) (uPlus τ₁)) (y₀ : ℝ) :
    Ycal v y₀ = upParam f₁ f₂ uPlus v y₀ := by
  have hu_cont : ContinuousOn uPlus (Icc 0 τ₁) := by
    simpa only [uIcc_of_le hτ₁] using (hu 0 τ₁ le_rfl hτ₁).continuousOn
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hτ₁ hu_cont hv
  exact (hspec t ht y₀).trans
    (upParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₁ hu_mono y₀ ht).symm

/-- Uniqueness of `downParam`: any function `Ycal` satisfying
`Ycal (uMinus t) y₀ = outputMap f₁ f₂ uMinus t y₀` on `[0, τ₂]` agrees with `downParam` on
`[uMinus τ₂, uMinus 0]`. -/
theorem eq_downParam_of_spec {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uMinus : ℝ → ℝ} (hu : LocallyACOnNonneg uMinus) {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂)
    (hu_anti : AntitoneOn uMinus (Icc 0 τ₂)) {Ycal : ℝ → ℝ → ℝ}
    (hspec : ∀ t ∈ Icc 0 τ₂, ∀ y₀, Ycal (uMinus t) y₀ = outputMap f₁ f₂ uMinus t y₀)
    {v : ℝ} (hv : v ∈ Icc (uMinus τ₂) (uMinus 0)) (y₀ : ℝ) :
    Ycal v y₀ = downParam f₁ f₂ uMinus v y₀ := by
  have hu_cont : ContinuousOn uMinus (Icc 0 τ₂) := by
    simpa only [uIcc_of_le hτ₂] using (hu 0 τ₂ le_rfl hτ₂).continuousOn
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hτ₂ hu_cont hv
  exact (hspec t ht y₀).trans
    (downParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₂ hu_anti y₀ ht).symm

/-- Integral representation for monotonically increasing inputs (``). -/
theorem outputMap_sub_eq_integral_upParam {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uPlus : ℝ → ℝ} (hu : LocallyACOnNonneg uPlus) {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hu_mono : MonotoneOn uPlus (Icc 0 τ₁)) (y₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 τ₁) :
    outputMap f₁ f₂ uPlus t y₀ - y₀ =
      ∫ v in (uPlus 0)..(uPlus t), f₁ v (upParam f₁ f₂ uPlus v y₀) := by
  rw [← upParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₁ hu_mono y₀ ht]
  have hle : uPlus 0 ≤ uPlus t := hu_mono (left_mem_Icc.mpr hτ₁) ht ht.1
  have hint := duhemUpBranch_eq_add_integral hf₁ hf₂ hLip hμ₁ hμ₂ (uPlus 0) y₀ hle
  simp only [upParam_apply]
  linarith

/-- Integral representation for monotonically decreasing inputs (``). -/
theorem outputMap_sub_eq_integral_downParam {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uMinus : ℝ → ℝ} (hu : LocallyACOnNonneg uMinus) {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂)
    (hu_anti : AntitoneOn uMinus (Icc 0 τ₂)) (y₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 τ₂) :
    outputMap f₁ f₂ uMinus t y₀ - y₀ =
      ∫ v in (uMinus 0)..(uMinus t), f₂ v (downParam f₁ f₂ uMinus v y₀) := by
  rw [← downParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₂ hu_anti y₀ ht]
  have hle : uMinus t ≤ uMinus 0 := hu_anti (left_mem_Icc.mpr hτ₂) ht ht.1
  have hint := duhemDownBranch_eq_sub_integral hf₁ hf₂ hLip hμ₁ hμ₂ (uMinus 0) y₀ hle
  simp only [downParam_apply]
  rw [intervalIntegral.integral_symm]
  linarith

/-- **Lemma 1 (``, Part a)**:
if `γₐ ≤ γ_b`, then for every `v ∈ [v_min, v_max]`,
`mathcal{Y}_{u_+}(v, γₐ) ≤ mathcal{Y}_{u_+}(v, γ_b)` and
`mathcal{Y}_{u_-}(v, γₐ) ≤ mathcal{Y}_{u_-}(v, γ_b)`. -/
theorem non_intersecting_calYu_a {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uPlus uMinus : ℝ → ℝ} {v_min v_max : ℝ}
    (huPlus0 : uPlus 0 = v_min) (huMinus0 : uMinus 0 = v_max)
    {γₐ γ_b : ℝ} (hγ : γₐ ≤ γ_b) {v : ℝ} (hv : v ∈ Icc v_min v_max) :
    upParam f₁ f₂ uPlus v γₐ ≤ upParam f₁ f₂ uPlus v γ_b ∧
      downParam f₁ f₂ uMinus v γₐ ≤ downParam f₁ f₂ uMinus v γ_b := by
  simp only [upParam_apply, downParam_apply, huPlus0, huMinus0]
  exact ⟨duhemUpBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv.1 hγ,
    duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv.2 hγ⟩

/-- **Lemma 1 (``, Part b for `mathcal{Y}_{u_+}`)**:
if `mathcal{Y}_{u_+}(v_max, γₐ) < mathcal{Y}_{u_+}(v_max, γ_b)`, then
`mathcal{Y}_{u_+}(v, γₐ) < mathcal{Y}_{u_+}(v, γ_b)` for every `v ∈ [v_min, v_max]`. -/
theorem non_intersecting_calYu_b_up {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uPlus : ℝ → ℝ} {v_min v_max : ℝ} (huPlus0 : uPlus 0 = v_min) {γₐ γ_b : ℝ}
    (hlt : upParam f₁ f₂ uPlus v_max γₐ < upParam f₁ f₂ uPlus v_max γ_b) :
    ∀ v ∈ Icc v_min v_max, upParam f₁ f₂ uPlus v γₐ < upParam f₁ f₂ uPlus v γ_b := by
  intro v hv
  simp only [upParam_apply, huPlus0] at hlt ⊢
  exact duhemUpBranch_lt_of_end_lt hf₁ hf₂ hLip hμ₁ hμ₂ (hv.1.trans hv.2) hlt v hv

/-- **Lemma 1 (``, Part b for `mathcal{Y}_{u_-}`)**:
if `mathcal{Y}_{u_-}(v_min, γₐ) < mathcal{Y}_{u_-}(v_min, γ_b)`, then
`mathcal{Y}_{u_-}(v, γₐ) < mathcal{Y}_{u_-}(v, γ_b)` for every `v ∈ [v_min, v_max]`. -/
theorem non_intersecting_calYu_b_down {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uMinus : ℝ → ℝ} {v_min v_max : ℝ} (huMinus0 : uMinus 0 = v_max) {γₐ γ_b : ℝ}
    (hlt : downParam f₁ f₂ uMinus v_min γₐ < downParam f₁ f₂ uMinus v_min γ_b) :
    ∀ v ∈ Icc v_min v_max, downParam f₁ f₂ uMinus v γₐ < downParam f₁ f₂ uMinus v γ_b := by
  intro v hv
  simp only [downParam_apply, huMinus0] at hlt ⊢
  exact duhemDownBranch_lt_of_end_lt hf₁ hf₂ hLip hμ₁ hμ₂ (hv.1.trans hv.2) hlt v hv

/-- Time-domain non-intersection for ascending monotone inputs on `[0, τ₁]`: if
`Y_{u_+}(τ₁, γₐ) < Y_{u_+}(τ₁, γ_b)`, then `Y_{u_+}(t, γₐ) < Y_{u_+}(t, γ_b)` for all
`t ∈ [0, τ₁]`. -/
theorem outputMap_lt_of_end_lt_up {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uPlus : ℝ → ℝ} (hu : LocallyACOnNonneg uPlus) {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hu_mono : MonotoneOn uPlus (Icc 0 τ₁)) {γₐ γ_b : ℝ}
    (hlt : outputMap f₁ f₂ uPlus τ₁ γₐ < outputMap f₁ f₂ uPlus τ₁ γ_b) :
    ∀ t ∈ Icc 0 τ₁, outputMap f₁ f₂ uPlus t γₐ < outputMap f₁ f₂ uPlus t γ_b := by
  intro t ht
  rw [← upParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₁ hu_mono γₐ
    (right_mem_Icc.mpr hτ₁),
    ← upParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₁ hu_mono γ_b
      (right_mem_Icc.mpr hτ₁)] at hlt
  rw [← upParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₁ hu_mono γₐ ht,
    ← upParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₁ hu_mono γ_b ht]
  exact non_intersecting_calYu_b_up hf₁ hf₂ hLip hμ₁ hμ₂ rfl hlt (uPlus t)
    ⟨hu_mono (left_mem_Icc.mpr hτ₁) ht ht.1, hu_mono ht (right_mem_Icc.mpr hτ₁) ht.2⟩

/-- Time-domain non-intersection for descending monotone inputs on `[0, τ₂]`: if
`Y_{u_-}(τ₂, γₐ) < Y_{u_-}(τ₂, γ_b)`, then `Y_{u_-}(t, γₐ) < Y_{u_-}(t, γ_b)` for all
`t ∈ [0, τ₂]`. -/
theorem outputMap_lt_of_end_lt_down {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {uMinus : ℝ → ℝ} (hu : LocallyACOnNonneg uMinus) {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂)
    (hu_anti : AntitoneOn uMinus (Icc 0 τ₂)) {γₐ γ_b : ℝ}
    (hlt : outputMap f₁ f₂ uMinus τ₂ γₐ < outputMap f₁ f₂ uMinus τ₂ γ_b) :
    ∀ t ∈ Icc 0 τ₂, outputMap f₁ f₂ uMinus t γₐ < outputMap f₁ f₂ uMinus t γ_b := by
  intro t ht
  rw [← downParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₂ hu_anti γₐ
    (right_mem_Icc.mpr hτ₂),
    ← downParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₂ hu_anti γ_b
      (right_mem_Icc.mpr hτ₂)] at hlt
  rw [← downParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₂ hu_anti γₐ ht,
    ← downParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ hu hτ₂ hu_anti γ_b ht]
  exact non_intersecting_calYu_b_down hf₁ hf₂ hLip hμ₁ hμ₂ rfl hlt (uMinus t)
    ⟨hu_anti ht (right_mem_Icc.mpr hτ₂) ht.2, hu_anti (left_mem_Icc.mpr hτ₂) ht ht.1⟩

end MonotoneInputs

end Papers.arxiv_2107_10101
