module

/- Source paper attribution (adapted work):
   Title: A derivative-free approach to optimal control problems with a piecewise constant
          Mayer cost function
   Authors: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin
   Source: arXiv:2112.00413 (v1, 2021-12-01), https://arxiv.org/abs/2112.00413
   Copyright © 2021 GERAD, Bouchet, Audet, Bourdin
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
            legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
     source preprint; no endorsement by the original authors or GERAD is implied. -/
public import Papers.arxiv_2112_00413.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 1 Continuous Bolza Motivation Problem

Formalization of the Section 1 continuous-time Bolza motivation problem `(P_Motiv)` with
truncated-distance Mayer cost `⌊‖x(T) - x_end‖⌋`, its concentric annular plateaus, same-plateau
Lagrange discrimination, and the Figure 1(b) plateau-vs-Lagrange trade-off and truncation
sensitivity results.

## Main declarations

- **Truncated-distance Mayer cost & Bolza problem**: `motivationMayerCost`,
  `motivationMayerCost_def`, `motivationMayerCost_apply`, `motivationMayerCost_nonneg`,
  `motivationBolzaProblem`, `motivationBolzaProblem_def`, `motivationBolzaProblem_bolzaObj`,
  `motivationBolzaProblem_isAdmissible_iff`, `bolzaObj_same_plateau_le_iff`,
  `bolzaObj_same_plateau_lt_iff`.
- **Annular plateaus**: `plateaus_motivationMayerCost_eq`,
  `plateaus_motivationMayerCost_eq_empty_of_neg`,
  `plateaus_motivationMayerCost_eq_empty_of_not_int`.
- **Figure 1(b) witnesses**: `fig1Target`, `fig1Lagrange`, `fig1PathCon`, `fig1LineTraj`,
  `fig1ConstCtrl`, `fig1_plateau_cost_comparison`,
  `fig1_constrained_optimality_and_truncation`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 1 ():
  `motivationMayerCost`, `motivationBolzaProblem`, `plateaus_motivationMayerCost_eq`,
  `plateaus_motivationMayerCost_eq_empty_of_neg`,
  `plateaus_motivationMayerCost_eq_empty_of_not_int`, `bolzaObj_same_plateau_le_iff`,
  `bolzaObj_same_plateau_lt_iff`.
- Figure 1: `fig1_plateau_cost_comparison`,
  `fig1_constrained_optimality_and_truncation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00413

open MeasureTheory Set
open scoped BigOperators

section Motivation

/-- Piecewise-constant truncated distance Mayer cost `⌊‖x - xEnd‖⌋` on `EuclideanSpace ℝ (Fin n)`.
-/
@[expose] noncomputable def motivationMayerCost (n : ℕ) (xEnd x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  (Int.floor ‖x - xEnd‖ : ℝ)

theorem motivationMayerCost_def (n : ℕ) (xEnd : EuclideanSpace ℝ (Fin n)) :
    motivationMayerCost n xEnd = fun x ↦ (Int.floor ‖x - xEnd‖ : ℝ) := rfl

@[simp, grind =] theorem motivationMayerCost_apply (n : ℕ) (xEnd x : EuclideanSpace ℝ (Fin n)) :
    motivationMayerCost n xEnd x = (Int.floor ‖x - xEnd‖ : ℝ) := rfl

/-- Nonnegativity of `motivationMayerCost`. -/
theorem motivationMayerCost_nonneg (n : ℕ) (xEnd x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ motivationMayerCost n xEnd x := by
  rw [motivationMayerCost_apply]
  exact_mod_cast Int.floor_nonneg.mpr (norm_nonneg _)

/-- Motivation continuous-time Bolza problem with Mayer cost `⌊‖x(T) - xEnd‖⌋`. -/
@[expose] noncomputable def motivationBolzaProblem {n m dc dT : ℕ} (T : ℝ)
    (x₀ xEnd : EuclideanSpace ℝ (Fin n))
    (lagrange : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (dynamics : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (pathCon : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin dc))
    (termCon : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dT)) :
    BolzaControlProblem n m {T} dc dT where
  horizon := T
  x₀ := x₀
  mayer xAt :=
    motivationMayerCost n xEnd (xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩)
  lagrange := lagrange
  dynamics := dynamics
  pathCon := pathCon
  termCon := termCon

section MotivationAPI

variable {n m dc dT : ℕ} (T : ℝ) (x₀ xEnd : EuclideanSpace ℝ (Fin n))
  (lagrange : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (dynamics : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (pathCon : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin dc))
  (termCon : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dT))

theorem motivationBolzaProblem_def :
    motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon =
      { horizon := T
        x₀ := x₀
        mayer := fun xAt ↦
          motivationMayerCost n xEnd (xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩)
        lagrange := lagrange
        dynamics := dynamics
        pathCon := pathCon
        termCon := termCon } := rfl

@[simp, grind =] theorem motivationBolzaProblem_horizon :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).horizon = T := rfl

@[simp, grind =] theorem motivationBolzaProblem_x₀ :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).x₀ = x₀ := rfl

@[simp, grind =] theorem motivationBolzaProblem_mayer
    (xAt : ↥(({T} : Finset ℝ) : Set ℝ) → EuclideanSpace ℝ (Fin n)) :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).mayer xAt =
      motivationMayerCost n xEnd (xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩) :=
  rfl

@[simp, grind =] theorem motivationBolzaProblem_lagrange :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).lagrange = lagrange :=
  rfl

@[simp, grind =] theorem motivationBolzaProblem_dynamics :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).dynamics = dynamics :=
  rfl

@[simp, grind =] theorem motivationBolzaProblem_pathCon :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).pathCon = pathCon := rfl

@[simp, grind =] theorem motivationBolzaProblem_termCon :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).termCon = termCon := rfl

/-- Evaluation of `BolzaControlProblem.bolzaObj` on `motivationBolzaProblem`. -/
theorem motivationBolzaProblem_bolzaObj (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).bolzaObj x u =
      motivationMayerCost n xEnd (x T) + ∫ t in (0 : ℝ)..T, lagrange t (x t) (u t) :=
  BolzaControlProblem.bolzaObj_apply _ x u

/-- Admissibility characterization for `motivationBolzaProblem`. -/
theorem motivationBolzaProblem_isAdmissible_iff (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).IsAdmissible x u ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
      MeasureTheory.MemLp u ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
        HasDerivAt x (dynamics t (x t) (u t)) t) ∧ x 0 = x₀ ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
        ∀ i : Fin dc, pathCon t (x t) (u t) i ≤ 0) ∧
      (∀ j : Fin dT, termCon (x T) j ≤ 0) :=
  BolzaControlProblem.isAdmissible_iff _ x u

/-- Two trajectories ending on the same Mayer plateau have Bolza objectives ordered identically to
their Lagrange integrals (`≤`). -/
theorem bolzaObj_same_plateau_le_iff {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} {v : ℝ}
    (hx₁ : x₁ T ∈ plateaus (motivationMayerCost n xEnd) v)
    (hx₂ : x₂ T ∈ plateaus (motivationMayerCost n xEnd) v) :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).bolzaObj x₁ u₁ ≤
        (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).bolzaObj x₂ u₂ ↔
      (∫ t in (0 : ℝ)..T, lagrange t (x₁ t) (u₁ t)) ≤
        ∫ t in (0 : ℝ)..T, lagrange t (x₂ t) (u₂ t) := by
  rw [motivationBolzaProblem_bolzaObj, motivationBolzaProblem_bolzaObj,
    (mem_plateaus_iff _ _).mp hx₁, (mem_plateaus_iff _ _).mp hx₂, add_le_add_iff_left]

/-- Two trajectories ending on the same Mayer plateau have Bolza objectives strictly ordered
identically to their Lagrange integrals (`<`). -/
theorem bolzaObj_same_plateau_lt_iff {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} {v : ℝ}
    (hx₁ : x₁ T ∈ plateaus (motivationMayerCost n xEnd) v)
    (hx₂ : x₂ T ∈ plateaus (motivationMayerCost n xEnd) v) :
    (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).bolzaObj x₁ u₁ <
        (motivationBolzaProblem T x₀ xEnd lagrange dynamics pathCon termCon).bolzaObj x₂ u₂ ↔
      (∫ t in (0 : ℝ)..T, lagrange t (x₁ t) (u₁ t)) <
        ∫ t in (0 : ℝ)..T, lagrange t (x₂ t) (u₂ t) := by
  rw [motivationBolzaProblem_bolzaObj, motivationBolzaProblem_bolzaObj,
    (mem_plateaus_iff _ _).mp hx₁, (mem_plateaus_iff _ _).mp hx₂, add_lt_add_iff_left]

end MotivationAPI

/-- For `k : ℤ` with `0 ≤ k`, the `k`-plateau of `motivationMayerCost n xEnd` is the concentric
annular shell `{x | (k : ℝ) ≤ ‖x - xEnd‖ ∧ ‖x - xEnd‖ < (k : ℝ) + 1}`. -/
theorem plateaus_motivationMayerCost_eq (n : ℕ) (xEnd : EuclideanSpace ℝ (Fin n)) {k : ℤ}
    (hk : 0 ≤ k) :
    plateaus (motivationMayerCost n xEnd) (k : ℝ) =
      {x | (k : ℝ) ≤ ‖x - xEnd‖ ∧ ‖x - xEnd‖ < (k : ℝ) + 1} := by
  lift k to ℕ using hk
  ext x
  rw [mem_plateaus_iff, motivationMayerCost_apply, Set.mem_ofPred_eq]
  have hcast : ((Int.floor ‖x - xEnd‖ : ℤ) : ℝ) = ((k : ℤ) : ℝ) ↔ Int.floor ‖x - xEnd‖ = k :=
    Int.cast_inj
  simpa only [Int.cast_natCast] using hcast.trans Int.floor_eq_iff

/-- Every negative level set of `motivationMayerCost n xEnd` is empty. -/
theorem plateaus_motivationMayerCost_eq_empty_of_neg (n : ℕ) (xEnd : EuclideanSpace ℝ (Fin n))
    {v : ℝ} (hv : v < 0) : plateaus (motivationMayerCost n xEnd) v = ∅ := by
  ext x
  rw [mem_plateaus_iff, Set.mem_empty_iff_false, iff_false]
  exact ne_of_gt (hv.trans_le (motivationMayerCost_nonneg n xEnd x))

/-- Every non-integer level set of `motivationMayerCost n xEnd` is empty. -/
theorem plateaus_motivationMayerCost_eq_empty_of_not_int (n : ℕ) (xEnd : EuclideanSpace ℝ (Fin n))
    {v : ℝ} (hv : ∀ k : ℤ, (k : ℝ) ≠ v) : plateaus (motivationMayerCost n xEnd) v = ∅ := by
  ext x
  rw [mem_plateaus_iff, motivationMayerCost_apply, Set.mem_empty_iff_false, iff_false]
  exact hv (Int.floor ‖x - xEnd‖)

/-- Target and initial state `(8, 8)` in the plateau-vs-Lagrange benchmark problem. -/
@[expose] noncomputable def fig1Target : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8, 8]

theorem fig1Target_def : fig1Target = WithLp.toLp 2 ![8, 8] := rfl

/-- Running Lagrange cost `1 / 4 + (1 / 2) * (5 / 4 - u 0) ^ 2 + u 1 ^ 2` for the
plateau-vs-Lagrange benchmark problem. -/
@[expose] noncomputable def fig1Lagrange (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 / 4 + (1 / 2) * (5 / 4 - u 0) ^ 2 + u 1 ^ 2

theorem fig1Lagrange_def :
    fig1Lagrange = fun _ _ u ↦ 1 / 4 + (1 / 2) * (5 / 4 - u 0) ^ 2 + u 1 ^ 2 := rfl

@[simp, grind =] theorem fig1Lagrange_apply (t : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    fig1Lagrange t x u = 1 / 4 + (1 / 2) * (5 / 4 - u 0) ^ 2 + u 1 ^ 2 := rfl

/-- Path inequality constraint `-u 0 ≤ 0` for the plateau-vs-Lagrange benchmark problem. -/
@[expose] noncomputable def fig1PathCon (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-u 0]

theorem fig1PathCon_def :
    fig1PathCon = fun _ _ u ↦ WithLp.toLp 2 ![-u 0] := rfl

@[simp, grind =] theorem fig1PathCon_apply (t : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    fig1PathCon t x u = WithLp.toLp 2 ![-u 0] := rfl

/-- Constant-velocity trajectory `(8 + c * t, 8)` for the plateau-vs-Lagrange benchmark. -/
@[expose] noncomputable def fig1LineTraj (c t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![8 + c * t, 8]

theorem fig1LineTraj_def (c : ℝ) :
    fig1LineTraj c = fun t ↦ WithLp.toLp 2 ![8 + c * t, 8] := rfl

@[simp, grind =] theorem fig1LineTraj_apply (c t : ℝ) :
    fig1LineTraj c t = WithLp.toLp 2 ![8 + c * t, 8] := rfl

/-- Constant control `(c, 0)` for the plateau-vs-Lagrange benchmark. -/
@[expose] noncomputable def fig1ConstCtrl (c _ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c, 0]

theorem fig1ConstCtrl_def (c : ℝ) :
    fig1ConstCtrl c = fun _ ↦ WithLp.toLp 2 ![c, 0] := rfl

@[simp, grind =] theorem fig1ConstCtrl_apply (c t : ℝ) :
    fig1ConstCtrl c t = WithLp.toLp 2 ![c, 0] := rfl

private noncomputable def fig1Proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0

private lemma fig1LineTraj_eq (c : ℝ) :
    fig1LineTraj c = fun t ↦ fig1Target + t • WithLp.toLp 2 ![c, 0] := by
  funext t
  ext i
  fin_cases i <;> simp [fig1LineTraj_apply, fig1Target_def, mul_comm]

private lemma fig1LineTraj_eval {dT : ℕ}
    (termCon : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin dT))
    {c : ℝ} (hc : 0 ≤ c) (hterm : ∀ j : Fin dT, termCon (fig1LineTraj c 1) j ≤ 0) :
    (motivationBolzaProblem 1 fig1Target fig1Target fig1Lagrange (fun _ _ u ↦ u)
      fig1PathCon termCon).IsAdmissible (fig1LineTraj c) (fig1ConstCtrl c) ∧
    IntervalIntegrable (fun t ↦ fig1Lagrange t (fig1LineTraj c t) (fig1ConstCtrl c t))
      volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, fig1Lagrange t (fig1LineTraj c t) (fig1ConstCtrl c t)) =
      1 / 4 + (1 / 2) * (5 / 4 - c) ^ 2 ∧ ‖fig1LineTraj c 1 - fig1Target‖ = c := by
  rw [motivationBolzaProblem_isAdmissible_iff]
  have hcd : ContDiff ℝ 1 (fig1LineTraj c) := by
    rw [fig1LineTraj_eq c]
    exact ContDiff.add contDiff_const (contDiff_id.smul contDiff_const)
  have hderiv : ∀ t : ℝ, HasDerivAt (fig1LineTraj c) (fig1ConstCtrl c t) t := fun t ↦ by
    rw [fig1LineTraj_eq c]
    simpa [fig1ConstCtrl_apply] using ((hasDerivAt_id t).smul_const
      (WithLp.toLp 2 ![c, 0])).const_add fig1Target
  have hx0 : fig1LineTraj c 0 = fig1Target := by
    ext i
    fin_cases i <;> simp [fig1LineTraj_apply, fig1Target_def]
  have hpath : ∀ t : ℝ, ∀ i : Fin 1, fig1PathCon t (fig1LineTraj c t) (fig1ConstCtrl c t) i ≤ 0 :=
    fun t i ↦ by fin_cases i; simp [hc]
  have hint_eq : (fun t ↦ fig1Lagrange t (fig1LineTraj c t) (fig1ConstCtrl c t)) =
      fun _ ↦ 1 / 4 + (1 / 2) * (5 / 4 - c) ^ 2 := by funext t; simp
  have hdiff : fig1LineTraj c 1 - fig1Target = WithLp.toLp 2 ![c, 0] := by
    ext i
    fin_cases i <;> simp [fig1LineTraj_apply, fig1Target_def]
  refine ⟨⟨hcd.contDiffOn.absolutelyContinuousOnInterval, MeasureTheory.memLp_top_const _,
    ae_of_all _ hderiv, hx0, ae_of_all _ hpath, hterm⟩, ?_, ?_, ?_⟩
  · rw [hint_eq]; exact intervalIntegrable_const
  · rw [hint_eq, intervalIntegral.integral_const, sub_zero, one_smul]
  · rw [hdiff, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq hc

/-- Plateau and Lagrange cost comparison (trivial terminal constraint): trajectory `A` ends on
plateau `0` with Lagrange cost `17 / 32`, trajectory `C` ends on plateau `1` with Lagrange cost
`1 / 4`, yet `A` achieves strictly smaller Bolza cost (`17 / 32 < 5 / 4`). -/
theorem fig1_plateau_cost_comparison :
    let P := motivationBolzaProblem (1 : ℝ) fig1Target fig1Target fig1Lagrange
      (fun _ _ u ↦ u) fig1PathCon (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
    let xA := fig1LineTraj (1 / 2); let uA := fig1ConstCtrl (1 / 2)
    let xC := fig1LineTraj (5 / 4); let uC := fig1ConstCtrl (5 / 4)
    P.IsAdmissible xA uA ∧ P.IsAdmissible xC uC ∧
      xA 1 ∈ plateaus (motivationMayerCost 2 fig1Target) 0 ∧
      xC 1 ∈ plateaus (motivationMayerCost 2 fig1Target) 1 ∧
      (∫ t in (0 : ℝ)..1, fig1Lagrange t (xC t) (uC t)) = 1 / 4 ∧
      (∫ t in (0 : ℝ)..1, fig1Lagrange t (xA t) (uA t)) = 17 / 32 ∧
      (∫ t in (0 : ℝ)..1, fig1Lagrange t (xC t) (uC t)) <
        (∫ t in (0 : ℝ)..1, fig1Lagrange t (xA t) (uA t)) ∧
      P.bolzaObj xA uA = 17 / 32 ∧ P.bolzaObj xC uC = 5 / 4 ∧
      P.bolzaObj xA uA < P.bolzaObj xC uC := by
  dsimp only
  obtain ⟨hAdmA, -, hIntA, hnormA⟩ := fig1LineTraj_eval (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
    (c := 1 / 2) (by norm_num) (fun _ ↦ by simp)
  obtain ⟨hAdmC, -, hIntC, hnormC⟩ := fig1LineTraj_eval (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
    (c := 5 / 4) (by norm_num) (fun _ ↦ by simp)
  have hplatA : fig1LineTraj (1 / 2) 1 ∈ plateaus (motivationMayerCost 2 fig1Target) 0 := by
    rw [mem_plateaus_iff, motivationMayerCost_apply, hnormA]
    norm_num [Int.floor_eq_iff]
  have hplatC : fig1LineTraj (5 / 4) 1 ∈ plateaus (motivationMayerCost 2 fig1Target) 1 := by
    rw [mem_plateaus_iff, motivationMayerCost_apply, hnormC]
    norm_num [Int.floor_eq_iff]
  have hIntA' : (∫ t in (0 : ℝ)..1, fig1Lagrange t (fig1LineTraj (1 / 2) t)
      (fig1ConstCtrl (1 / 2) t)) = 17 / 32 := by rw [hIntA]; norm_num
  have hIntC' : (∫ t in (0 : ℝ)..1, fig1Lagrange t (fig1LineTraj (5 / 4) t)
      (fig1ConstCtrl (5 / 4) t)) = 1 / 4 := by rw [hIntC]; norm_num
  have hobjA : (motivationBolzaProblem 1 fig1Target fig1Target fig1Lagrange (fun _ _ u ↦ u)
      fig1PathCon (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))).bolzaObj
      (fig1LineTraj (1 / 2)) (fig1ConstCtrl (1 / 2)) = 17 / 32 := by
    rw [motivationBolzaProblem_bolzaObj, (mem_plateaus_iff _ _).mp hplatA, hIntA']; norm_num
  have hobjC : (motivationBolzaProblem 1 fig1Target fig1Target fig1Lagrange (fun _ _ u ↦ u)
      fig1PathCon (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))).bolzaObj
      (fig1LineTraj (5 / 4)) (fig1ConstCtrl (5 / 4)) = 5 / 4 := by
    rw [motivationBolzaProblem_bolzaObj, (mem_plateaus_iff _ _).mp hplatC, hIntC']; norm_num
  exact ⟨hAdmA, hAdmC, hplatA, hplatC, hIntC', hIntA', by linarith, hobjA, hobjC, by linarith⟩

private lemma fig1_integral_coord_zero_eq {x u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 1)
    (hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 1), HasDerivAt x (u t) t) :
    (∫ t in (0 : ℝ)..1, u t 0) = x 1 0 - x 0 0 := by
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    LipschitzWith.of_dist_le_mul fun v w ↦ by
      simpa [Real.dist_eq, dist_eq_norm, one_mul] using PiLp.norm_apply_le (v - w) 0
  have hftc := (hlip.comp_absolutelyContinuousOnInterval hx_ac).integral_deriv_eq_sub
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hderiv
  have hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc 0 1),
      deriv (fun s ↦ x s 0) t = u t 0 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hderiv] with t ht hmem
    have hIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num)] at hmem; exact Set.Ioc_subset_Icc_self hmem
    exact (fig1Proj0.hasFDerivAt.comp_hasDerivAt t (ht hIcc)).deriv
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc] at hae
  exact (intervalIntegral.integral_congr_ae (by
    filter_upwards [hae] with t ht hmem using ht hmem)).symm.trans hftc

/-- Constrained optimality and truncation sensitivity: under `x(1)₀ ≤ 8 + 1 / 2`, trajectory `A`
is globally `IsOptimal` for `motivationBolzaProblem`, whereas the strictly closer trajectory `B` on
plateau `0` is admissible yet `¬ IsOptimal`; replacing `⌊‖x(1) - xEnd‖⌋` by the untruncated
distance `‖x(1) - xEnd‖` makes `B` strictly beat `A`, so `A` is no longer optimal. -/
theorem fig1_constrained_optimality_and_truncation :
    let termCon : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![x 0 - (8 + 1 / 2)]
    let P := motivationBolzaProblem (1 : ℝ) fig1Target fig1Target fig1Lagrange
      (fun _ _ u ↦ u) fig1PathCon termCon
    let Puntr : BolzaControlProblem 2 2 {1} 1 1 :=
      { horizon := 1, x₀ := fig1Target,
        mayer := fun xAt ↦ ‖xAt ⟨1, Finset.mem_singleton_self 1⟩ - fig1Target‖,
        lagrange := fig1Lagrange, dynamics := fun _ _ u ↦ u,
        pathCon := fig1PathCon, termCon := termCon }
    let xA := fig1LineTraj (1 / 2); let uA := fig1ConstCtrl (1 / 2)
    let xB := fig1LineTraj (1 / 4); let uB := fig1ConstCtrl (1 / 4)
    P.IsOptimal xA uA ∧ P.IsAdmissible xB uB ∧
      xB 1 ∈ plateaus (motivationMayerCost 2 fig1Target) 0 ∧
      ‖xB 1 - fig1Target‖ < ‖xA 1 - fig1Target‖ ∧ ¬ P.IsOptimal xB uB ∧
      Puntr.IsAdmissible xB uB ∧ Puntr.bolzaObj xB uB < Puntr.bolzaObj xA uA ∧
      ¬ Puntr.IsOptimal xA uA := by
  dsimp only
  let termCon : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 ![x 0 - (8 + 1 / 2)]
  let P := motivationBolzaProblem (1 : ℝ) fig1Target fig1Target fig1Lagrange
    (fun _ _ u ↦ u) fig1PathCon termCon
  let Puntr : BolzaControlProblem 2 2 {1} 1 1 :=
    { horizon := 1, x₀ := fig1Target,
      mayer := fun xAt ↦ ‖xAt ⟨1, Finset.mem_singleton_self 1⟩ - fig1Target‖,
      lagrange := fig1Lagrange, dynamics := fun _ _ u ↦ u,
      pathCon := fig1PathCon, termCon := termCon }
  obtain ⟨hAdmA, hIntA_ok, hIntA, hnormA⟩ := fig1LineTraj_eval termCon (c := 1 / 2)
    (by norm_num) (fun j ↦ by fin_cases j; simp [termCon])
  obtain ⟨hAdmB, hIntB_ok, hIntB, hnormB⟩ := fig1LineTraj_eval termCon (c := 1 / 4)
    (by norm_num) (fun j ↦ by fin_cases j; simp [termCon]; norm_num)
  have hplatA : fig1LineTraj (1 / 2) 1 ∈ plateaus (motivationMayerCost 2 fig1Target) 0 := by
    rw [mem_plateaus_iff, motivationMayerCost_apply, hnormA]; norm_num [Int.floor_eq_iff]
  have hplatB : fig1LineTraj (1 / 4) 1 ∈ plateaus (motivationMayerCost 2 fig1Target) 0 := by
    rw [mem_plateaus_iff, motivationMayerCost_apply, hnormB]; norm_num [Int.floor_eq_iff]
  have hIntA' : (∫ t in (0 : ℝ)..1, fig1Lagrange t (fig1LineTraj (1 / 2) t)
      (fig1ConstCtrl (1 / 2) t)) = 17 / 32 := by rw [hIntA]; norm_num
  have hIntB' : (∫ t in (0 : ℝ)..1, fig1Lagrange t (fig1LineTraj (1 / 4) t)
      (fig1ConstCtrl (1 / 4) t)) = 3 / 4 := by rw [hIntB]; norm_num
  have hobjA : P.bolzaObj (fig1LineTraj (1 / 2)) (fig1ConstCtrl (1 / 2)) = 17 / 32 := by
    rw [motivationBolzaProblem_bolzaObj, (mem_plateaus_iff _ _).mp hplatA, hIntA']; norm_num
  have hobjB : P.bolzaObj (fig1LineTraj (1 / 4)) (fig1ConstCtrl (1 / 4)) = 3 / 4 := by
    rw [motivationBolzaProblem_bolzaObj, (mem_plateaus_iff _ _).mp hplatB, hIntB']; norm_num
  have hoptA : P.IsOptimal (fig1LineTraj (1 / 2)) (fig1ConstCtrl (1 / 2)) := by
    rw [BolzaControlProblem.isOptimal_iff]
    refine ⟨hAdmA, hIntA_ok, fun x' u' hadm hint' ↦ ?_⟩
    rw [motivationBolzaProblem_isAdmissible_iff] at hadm
    rcases hadm with ⟨hx'_ac, hu'_lp, hderiv', hx'0, _, hterm'⟩
    have hmayer_nonneg := motivationMayerCost_nonneg 2 fig1Target (x' 1)
    have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
    have hu0_int : IntervalIntegrable (fun t ↦ u' t 0) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hIcc : IntegrableOn (fig1Proj0 ∘ u') (Set.Icc 0 1) volume :=
        memLp_one_iff_integrable.mp ((fig1Proj0.comp_memLp' hu'_lp).mono_exponent le_top)
      exact hIcc.mono_set Set.Ioc_subset_Icc_self
    have hint_lin : IntervalIntegrable (fun t ↦ (17 / 32 : ℝ) + (3 / 4) * (1 / 2 - u' t 0))
        volume 0 1 :=
      (intervalIntegrable_const (c := (17 / 32 : ℝ))).add
        (((intervalIntegrable_const (c := (1 / 2 : ℝ))).sub hu0_int).const_mul (3 / 4))
    have hint_mono := intervalIntegral.integral_mono zero_le_one hint_lin
      (by simpa only [P, motivationBolzaProblem_horizon, motivationBolzaProblem_lagrange] using
        hint')
      (fun t ↦ by
        have hsq : 0 ≤ (1 / 2) * (1 / 2 - u' t 0) ^ 2 + (u' t 1) ^ 2 := by positivity
        linarith [show fig1Lagrange t (x' t) (u' t) - (17 / 32 + (3 / 4) * (1 / 2 - u' t 0)) =
          (1 / 2) * (1 / 2 - u' t 0) ^ 2 + (u' t 1) ^ 2 by simp only [fig1Lagrange_apply]; ring])
    have heval_lin : (∫ t in (0 : ℝ)..1, (17 / 32 + (3 / 4) * (1 / 2 - u' t 0))) =
        17 / 32 + (3 / 4) * (1 / 2 - ∫ t in (0 : ℝ)..1, u' t 0) := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (17 / 32 : ℝ)))
          (((intervalIntegrable_const (c := (1 / 2 : ℝ))).sub hu0_int).const_mul (3 / 4)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 / 2 : ℝ))) hu0_int,
        intervalIntegral.integral_const]; simp
    have hcoord : (∫ t in (0 : ℝ)..1, u' t 0) = x' 1 0 - 8 := by
      rw [fig1_integral_coord_zero_eq hx'_ac hderiv', hx'0]; simp [fig1Target_def]
    have hterm0 : x' 1 0 ≤ 8 + 1 / 2 := by
      have ht0 := hterm' 0; simp only [termCon, Matrix.cons_val_fin_one] at ht0; linarith
    rw [heval_lin, hcoord] at hint_mono
    rw [hobjA, motivationBolzaProblem_bolzaObj]; linarith
  have hnot_optB : ¬ P.IsOptimal (fig1LineTraj (1 / 4)) (fig1ConstCtrl (1 / 4)) := fun hoptB ↦ by
    have hle := (BolzaControlProblem.isOptimal_iff P _ _).mp hoptB |>.2.2 _ _ hAdmA hIntA_ok
    linarith [hobjA, hobjB]
  have hPuntr_admB : Puntr.IsAdmissible (fig1LineTraj (1 / 4)) (fig1ConstCtrl (1 / 4)) :=
    (BolzaControlProblem.isAdmissible_iff _ _ _).mpr <|
      (motivationBolzaProblem_isAdmissible_iff 1 fig1Target fig1Target fig1Lagrange
        (fun _ _ u ↦ u) fig1PathCon termCon _ _).mp hAdmB
  have hPuntr_objA : Puntr.bolzaObj (fig1LineTraj (1 / 2)) (fig1ConstCtrl (1 / 2)) = 33 / 32 := by
    rw [BolzaControlProblem.bolzaObj_apply]; dsimp only [Puntr]; rw [hnormA, hIntA']; norm_num
  have hPuntr_objB : Puntr.bolzaObj (fig1LineTraj (1 / 4)) (fig1ConstCtrl (1 / 4)) = 1 := by
    rw [BolzaControlProblem.bolzaObj_apply]; dsimp only [Puntr]; rw [hnormB, hIntB']; norm_num
  have hPuntr_not_optA : ¬ Puntr.IsOptimal (fig1LineTraj (1 / 2)) (fig1ConstCtrl (1 / 2)) :=
    fun hopt ↦ by
      have hle := (BolzaControlProblem.isOptimal_iff Puntr _ _).mp hopt |>.2.2 _ _
        hPuntr_admB hIntB_ok
      linarith [hPuntr_objA, hPuntr_objB]
  exact ⟨hoptA, hAdmB, hplatB, by rw [hnormB, hnormA]; norm_num, hnot_optB,
    hPuntr_admB, by rw [hPuntr_objB, hPuntr_objA]; norm_num, hPuntr_not_optA⟩

end Motivation

end Papers.arxiv_2112_00413
