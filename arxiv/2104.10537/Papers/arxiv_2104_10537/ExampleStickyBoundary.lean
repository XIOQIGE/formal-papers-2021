module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10537.Examples

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sticky Boundary Example (`Section 6`, Figure `\ref{bildInBd}`)

This module formalizes Example 2 from Section 6 of `arXiv:2104.10537v1`
(`IBV_PGD_ArXiv18_04_21.tex`, lines 1562--1616, Figure `\ref{bildInBd}`) on canonical `Mathlib`
and `Papers.arxiv_2104_10537` carriers under standard Lean axioms.

Because setting $\rho_0(x) = 0$ for $x > 2$ violates the standing hypothesis $\rho_0 > 0$ (as
remarked at line 1562), we formalize an exact admissible realization with $\rho_0 \equiv 1$,
$u_0(y) = -2$ for $y \le 2$ and $u_0(y) = 2$ for $y > 2$, $\rho_b \equiv 1$, and $u_b \equiv 1$:
since $u_0(y) = 2$ ensures $F(y, x, t) > F(2, x, t)$ for all $y > 2$ whenever $0 \le x \le 2$
and $t \ge 0$, every potential and solution formula on $0 \le x \le 2$ coincides identically with
Figure `\ref{bildInBd}` while satisfying all eleven standing admissibility hypotheses.

## Main declarations

- `ex2Rho0`, `ex2U0`, `ex2Rhob`, `ex2Ub`, `ex2_admissible`: data definitions and admissibility.
- `ex2_initPotential_le_two`, `ex2_bdryPotential`, `ex2_combinedPotential_le_two`: exact
  potentials $F$, $G$, and $\mu = \min(F, G)$ on $0 \le x \le 2$.
- `ex2_boundary_dirac_early`, `ex2_boundary_dirac_mid`: boundary Dirac masses $3t\,\delta$
  ($0 < t \le 1$) and $(2 + t)\,\delta$ ($1 < t < 4 + 2\sqrt{3}$) with $m(0, t) = -t$.
- `ex2_interior_const_mass`: constant-mass corner $m = 2$, $q = -4$, $\rho = 0$ with
  rarefaction velocity $u(x, t) = (x - 2) / t$.
- `ex2_departure_curve`: sticky boundary Dirac mass departing along
  $t = x + 4 + 2\sqrt{3}\sqrt{x + 1}$ ($0 < x < 2$) with Dirac mass
  $(6 + 2\sqrt{3}\sqrt{x + 1})\,\delta$ and initial departure speed $(\sqrt{3} - 1) / 2 > 0$.
- `ex2_boundary_trace_late`: boundary restoration $u(0^+, t) = 1$, $\partial_x m(0^+, t) = 1$,
  $\rho(\{0\}, t) = 0$ for $t > 4 + 2\sqrt{3}$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`), lines
  1562--1616, Figure ``.

## Formalization Notes

- As explicitly noted at line 1562, choosing $\rho_0 = 0$ for $x > 2$ lies outside $\rho_0 > 0$;
  setting $u_0(y) = 2$ for $y > 2$ with $\rho_0 \equiv 1$ gives an exact admissible realization on
  $0 \le x \le 2$. Moreover, the interior TikZ annotation $u = q / m = -2$ at line 1604 is a
  heuristic ratio on $\rho = 0$, whereas Definition `\ref{d2}` assigns $(x - 2) / t$.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Data Definitions, Admissibility, and Exact Potentials (`\ref{bildInBd}`) -/

section Example2

/-- Initial density $\rho_0 \equiv 1$ for the admissible realization of Example 2 (`bildInBd`).
Since $u_0(y) = 2$ for $y > 2$ ensures $F(y, x, t) > F(2, x, t)$ for all $y > 2$ whenever
$0 \le x \le 2$ and $t \ge 0$, every potential and solution formula on $0 \le x \le 2$ coincides
identically with Figure `\ref{bildInBd}` while satisfying $\rho_0 > 0$. -/
def ex2Rho0 (_ : ℝ) : ℝ := 1

/-- Initial velocity $u_0(y) = -2$ for $y \le 2$ and $2$ for $y > 2$ in Example 2 (`bildInBd`).
-/
noncomputable def ex2U0 (y : ℝ) : ℝ := if y ≤ 2 then -2 else 2

/-- Boundary density $\rho_b \equiv 1$ for Example 2 (`bildInBd`). -/
def ex2Rhob (_ : ℝ) : ℝ := 1

/-- Boundary velocity $u_b \equiv 1$ for Example 2 (`bildInBd`). -/
def ex2Ub (_ : ℝ) : ℝ := 1

/-- All eleven standing initial and boundary data hypotheses hold for Example 2. -/
theorem ex2_admissible :
    Measurable ex2Rho0 ∧ Measurable ex2U0 ∧ (∀ x ≥ 0, 0 < ex2Rho0 x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ex2Rho0 '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (ex2U0 '' Set.Ici 0) ∧
      Measurable ex2Rhob ∧ Measurable ex2Ub ∧
      (∀ t ≥ 0, 0 < ex2Rhob t) ∧ (∀ t ≥ 0, 0 < ex2Ub t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ex2Rhob '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (ex2Ub '' Set.Ici 0) := by
  have hub : ex2Ub = fun η ↦ if η ≤ (0 : ℝ) then 1 else 1 := funext fun η ↦ by
    dsimp only [ex2Ub]; split_ifs <;> rfl
  exact admissible_piecewise_one 2 (-2) 2 0 1 1 zero_lt_one zero_lt_one rfl rfl rfl hub

private lemma ex2_initPotentialFun {x t y : ℝ} (hy : 0 ≤ y) :
    initPotentialFun ex2Rho0 ex2U0 y x t =
      if y ≤ 2 then y ^ 2 / 2 - (x + 2 * t) * y
      else y ^ 2 / 2 - (x - 2 * t) * y - 8 * t := by
  have h := initPotentialFun_piecewise_one (ρ₀ := ex2Rho0) (u₀ := ex2U0)
    (y₀ := 2) (v₁ := -2) (v₂ := 2) (x := x) (t := t) rfl rfl (by norm_num) hy
  rw [h]; split_ifs <;> ring

private lemma ex2_bdryPotentialFun {x t τ : ℝ} (hτ : 0 ≤ τ) :
    bdryPotentialFun ex2Rhob ex2Ub τ x t = τ ^ 2 / 2 - (t - x) * τ := by
  have hub : ex2Ub = fun η ↦ if η ≤ (0 : ℝ) then 1 else 1 := funext fun η ↦ by
    dsimp only [ex2Ub]; split_ifs <;> rfl
  have h := bdryPotentialFun_piecewise_one (ρ_b := ex2Rhob) (u_b := ex2Ub)
    (τ₀ := 0) (w₁ := 1) (w₂ := 1) (x := x) (t := t) rfl hub le_rfl hτ
  rw [h]; split_ifs <;> ring

/-- Exact minimum initial potential $F(x, t)$ in Example 2 (`bildInBd`) on $0 \le x \le 2$,
$t \ge 0$, matching Figure `\ref{bildInBd}` identically. -/
theorem ex2_initPotential_le_two {x t : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (ht : 0 ≤ t) :
    initPotential ex2Rho0 ex2U0 x t =
      if x + 2 * t ≤ 2 then -(2 * t + x) ^ 2 / 2 else 2 - 2 * (2 * t + x) := by
  have hadm := ex2_admissible
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
  · split_ifs with hxt
    · refine (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        (by linarith : 0 ≤ x + 2 * t) x t).trans_eq ?_
      rw [ex2_initPotentialFun (by linarith : 0 ≤ x + 2 * t), ite_eq_left hxt]; ring
    · refine (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        (by norm_num : (0 : ℝ) ≤ 2) x t).trans_eq ?_
      rw [ex2_initPotentialFun (by norm_num : (0 : ℝ) ≤ 2), ite_eq_left le_rfl]; ring
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [ex2_initPotentialFun hy]
    by_cases hy2 : y ≤ 2
    · rw [ite_eq_left hy2]
      split_ifs with hxt
      · nlinarith [quad_half_ge_at_vertex (a := x + 2 * t) (y := y)]
      · have hq := quad_half_ge_on_Iic_of_le (a := x + 2 * t) (y₀ := 2) (by linarith) hy2
        nlinarith
    · rw [ite_eq_right hy2]
      have hgt : 2 ^ 2 / 2 - (x + 2 * t) * 2 < y ^ 2 / 2 - (x - 2 * t) * y - 8 * t := by
        have hq := quad_half_lt_on_Ici_of_le (a := x - 2 * t) (y₀ := 2) (by linarith)
          (not_le.mp hy2)
        linarith
      split_ifs with hxt
      · have h2 : -(2 * t + x) ^ 2 / 2 ≤ 2 ^ 2 / 2 - (x + 2 * t) * 2 := by
          nlinarith [sq_nonneg (2 - (x + 2 * t))]
        linarith
      · linarith

/-- Exact minimum boundary potential $G(x, t)$ in Example 2 (`bildInBd`) for $x \ge 0$, $t \ge 0$.
-/
theorem ex2_bdryPotential {x t : ℝ} (hx : 0 ≤ x) :
    bdryPotential ex2Rhob ex2Ub x t =
      if x ≤ t then -(t - x) ^ 2 / 2 else 0 :=
  bdryPotential_const_one rfl rfl hx

private lemma ex2_bdry_minimizers {x t : ℝ} :
    (x ≤ t → tauMin ex2Rhob ex2Ub x t = t - x ∧ tauMax ex2Rhob ex2Ub x t = t - x) ∧
      (t < x → tauMin ex2Rhob ex2Ub x t = 0 ∧ tauMax ex2Rhob ex2Ub x t = 0) :=
  bdryMinimizers_const_one rfl rfl

private lemma ex2_init_minimizers_two {x t : ℝ} (hx2 : x ≤ 2) (ht : 0 ≤ t) (hlo : 2 ≤ x + 2 * t) :
    initPotential ex2Rho0 ex2U0 x t = initPotentialFun ex2Rho0 ex2U0 2 x t ∧
      yMin ex2Rho0 ex2U0 x t = 2 ∧ yMax ex2Rho0 ex2U0 x t = 2 :=
  initArgmin_eq_singleton_of_strict (ρ₀ := ex2Rho0) (u₀ := ex2U0) (x := x) (t := t)
    (y₀ := 2) (by norm_num) fun y hy hne ↦ by
    rw [ex2_initPotentialFun (by norm_num : (0 : ℝ) ≤ 2), ite_eq_left le_rfl,
      ex2_initPotentialFun hy]
    split_ifs with hy2
    · have hq := quad_half_lt_on_Iic_of_le (a := x + 2 * t) (y₀ := 2) hlo
        (lt_of_le_of_ne hy2 hne)
      linarith
    · have hq := quad_half_lt_on_Ici_of_le (a := x - 2 * t) (y₀ := 2) (by linarith)
        (not_le.mp hy2)
      linarith

/-- Exact combined potential $\mu(x, t) = \min(F(x, t), G(x, t))$ on $0 \le x \le 2$, $t \ge 0$
in Example 2 (`bildInBd`, left panel). -/
theorem ex2_combinedPotential_le_two {x t : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (ht : 0 ≤ t) :
    combinedPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub x t =
      if x + 2 * t ≤ 2 then -(2 * t + x) ^ 2 / 2
      else if t ≤ x + 4 + 2 * Real.sqrt 3 * Real.sqrt (x + 1) then 2 - 2 * (2 * t + x)
      else -(t - x) ^ 2 / 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqx : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hprod : (2 * Real.sqrt 3 * Real.sqrt (x + 1)) ^ 2 = 12 * (x + 1) := by
    nlinarith [hsq3, hsqx]
  rw [combinedPotential_apply, ex2_initPotential_le_two hx0 hx2 ht, ex2_bdryPotential hx0]
  by_cases h1 : x + 2 * t ≤ 2
  · rw [ite_eq_left h1, ite_eq_left h1]
    split_ifs with hxt
    · exact min_eq_left (by nlinarith [mul_nonneg (by linarith : 0 ≤ t + 2 * x) ht])
    · exact min_eq_left (by nlinarith [sq_nonneg (2 * t + x)])
  · rw [ite_eq_right h1, ite_eq_right h1]
    have hdiff : (2 - 2 * (2 * t + x)) - (-(t - x) ^ 2 / 2) =
        ((t - x - 4) ^ 2 - 12 * (x + 1)) / 2 := by ring
    by_cases h2 : t ≤ x + 4 + 2 * Real.sqrt 3 * Real.sqrt (x + 1)
    · rw [ite_eq_left h2]
      split_ifs with hxt
      · have h_nonneg : 0 ≤ 2 * Real.sqrt 3 * Real.sqrt (x + 1) := by positivity
        have h_lo : -(2 * Real.sqrt 3 * Real.sqrt (x + 1)) ≤ t - x - 4 := by
          have : 1 ≤ Real.sqrt (x + 1) := by
            have h1x : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
            nlinarith [sq_nonneg (Real.sqrt (x + 1) - 1), hsqx]
          have : (3 : ℝ) ≤ 2 * Real.sqrt 3 := by
            have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
            nlinarith [sq_nonneg (2 * Real.sqrt 3 - 3), hsq3]
          nlinarith [show x ≤ t from hxt]
        have hsq_le : (t - x - 4) ^ 2 ≤ (2 * Real.sqrt 3 * Real.sqrt (x + 1)) ^ 2 :=
          sq_le_sq' h_lo (by linarith)
        exact min_eq_left (by linarith [hdiff, hprod])
      · exact min_eq_left (by linarith)
    · rw [ite_eq_right h2]
      have hxt : x ≤ t := by
        have : 0 ≤ 2 * Real.sqrt 3 * Real.sqrt (x + 1) := by positivity
        linarith
      rw [ite_eq_left hxt]
      have hsq_lt : (2 * Real.sqrt 3 * Real.sqrt (x + 1)) ^ 2 < (t - x - 4) ^ 2 := by
        have : 0 ≤ 2 * Real.sqrt 3 * Real.sqrt (x + 1) := by positivity
        nlinarith [mul_pos (sub_pos.mpr (not_le.mp h2))
          (by linarith : 0 < (t - x - 4) + 2 * Real.sqrt 3 * Real.sqrt (x + 1))]
      exact min_eq_right (by linarith [hdiff, hprod])

/-- Boundary Dirac mass in Example 2 (`bildInBd`) for $0 < t \le 1$ at $x = 0$:
$F(0, t) = -2t^2 < -t^2 / 2 = G(0, t)$, $y^*(0, t) = 2t$, $m(0, t) = -t$, and
$\rho(\{0\}, t) = 3t$ (Figure `\ref{bildInBd}`, line 1595). -/
theorem ex2_boundary_dirac_early {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    initPotential ex2Rho0 ex2U0 0 t < bdryPotential ex2Rhob ex2Ub 0 t ∧
      yMax ex2Rho0 ex2U0 0 t = 2 * t ∧
      massPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub 0 t = -t ∧
      densityMeasure ex2_admissible.1 ex2_admissible.2.1 ex2_admissible.2.2.1
        ex2_admissible.2.2.2.1 ex2_admissible.2.2.2.2.1 ex2_admissible.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.2.2 t {0} = ENNReal.ofReal (3 * t) := by
  have hadm := ex2_admissible
  have hlt : initPotential ex2Rho0 ex2U0 0 t < bdryPotential ex2Rhob ex2Ub 0 t := by
    rw [ex2_initPotential_le_two le_rfl (by norm_num) ht0.le,
      ite_eq_left (by linarith : (0 : ℝ) + 2 * t ≤ 2),
      ex2_bdryPotential le_rfl, ite_eq_left ht0.le]
    nlinarith
  have hy := initArgmin_eq_singleton_of_strict (ρ₀ := ex2Rho0) (u₀ := ex2U0) (x := 0) (t := t)
    (by linarith : 0 ≤ 2 * t) fun y hy hne ↦ by
    rw [ex2_initPotentialFun (by linarith : 0 ≤ 2 * t), ite_eq_left (by linarith),
      ex2_initPotentialFun hy]
    split_ifs with hy2
    · have hq := quad_half_lt_at_vertex (a := 2 * t) (y := y) hne
      linarith
    · have hq := quad_half_lt_on_Ici_of_le (a := -2 * t) (y₀ := 2) (by linarith) (not_le.mp hy2)
      have h2 : -(2 * t) ^ 2 / 2 ≤ 2 ^ 2 / 2 - (0 + 2 * t) * 2 := by
        nlinarith [sq_nonneg (2 - 2 * t)]
      linarith
  have hm : massPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub 0 t = -t := by
    rw [massPotential_zero_eq ht0.le hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.2]
    have hcongr : (∫ η in (0 : ℝ)..t, ex2Rhob η * ex2Ub η) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex2Rhob, ex2Ub]; ring
    rw [hcongr, integral_const_one, sub_zero]
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {0} = ENNReal.ofReal (3 * t) := by
    rw [densityMeasure_singleton_zero_of_init_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      ht0.le hlt.le, hy.2.2]
    have hcongr1 : (∫ η in (0 : ℝ)..2 * t, ex2Rho0 η) = ∫ _ in (0 : ℝ)..2 * t, (1 : ℝ) := rfl
    have hcongr2 : (∫ η in (0 : ℝ)..t, ex2Rhob η * ex2Ub η) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex2Rhob, ex2Ub]; ring
    rw [hcongr1, hcongr2, integral_const_one, integral_const_one, sub_zero, sub_zero]
    ring_nf
  exact ⟨hlt, hy.2.2, hm, hρ⟩

/-- Boundary Dirac mass in Example 2 (`bildInBd`) for $1 < t < 4 + 2\sqrt{3}$ at $x = 0$:
$F(0, t) = 2 - 4t < -t^2 / 2 = G(0, t)$, $y^*(0, t) = 2$, $m(0, t) = -t$, and
$\rho(\{0\}, t) = 2 + t$ (Figure `\ref{bildInBd}`, lines 1596--1597). -/
theorem ex2_boundary_dirac_mid {t : ℝ} (ht1 : 1 < t) (ht_hi : t < 4 + 2 * Real.sqrt 3) :
    initPotential ex2Rho0 ex2U0 0 t < bdryPotential ex2Rhob ex2Ub 0 t ∧
      yMax ex2Rho0 ex2U0 0 t = 2 ∧
      massPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub 0 t = -t ∧
      densityMeasure ex2_admissible.1 ex2_admissible.2.1 ex2_admissible.2.2.1
        ex2_admissible.2.2.2.1 ex2_admissible.2.2.2.2.1 ex2_admissible.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.2.2 t {0} = ENNReal.ofReal (2 + t) := by
  have hadm := ex2_admissible
  have ht0 : 0 < t := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : initPotential ex2Rho0 ex2U0 0 t < bdryPotential ex2Rhob ex2Ub 0 t := by
    rw [ex2_initPotential_le_two le_rfl (by norm_num) ht0.le,
      ite_eq_right (by linarith : ¬ (0 : ℝ) + 2 * t ≤ 2),
      ex2_bdryPotential le_rfl, ite_eq_left ht0.le]
    have hdiff : (-(t - 0) ^ 2 / 2) - (2 - 2 * (2 * t + 0)) =
        (12 - (t - 4) ^ 2) / 2 := by ring
    have hbound : (t - 4) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      have : (3 : ℝ) ≤ 2 * Real.sqrt 3 := by nlinarith [sq_nonneg (2 * Real.sqrt 3 - 3), hsq3]
      nlinarith [sq_abs (t - 4)]
    linarith [hdiff, hsq3]
  have hy := ex2_init_minimizers_two (x := 0) (t := t) (by norm_num) ht0.le (by linarith)
  have hm : massPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub 0 t = -t := by
    rw [massPotential_zero_eq ht0.le hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.2]
    have hcongr : (∫ η in (0 : ℝ)..t, ex2Rhob η * ex2Ub η) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex2Rhob, ex2Ub]; ring
    rw [hcongr, integral_const_one, sub_zero]
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {0} = ENNReal.ofReal (2 + t) := by
    rw [densityMeasure_singleton_zero_of_init_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      ht0.le hlt.le, hy.2.2]
    have hcongr1 : (∫ η in (0 : ℝ)..2, ex2Rho0 η) = ∫ _ in (0 : ℝ)..2, (1 : ℝ) := rfl
    have hcongr2 : (∫ η in (0 : ℝ)..t, ex2Rhob η * ex2Ub η) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex2Rhob, ex2Ub]; ring
    rw [hcongr1, hcongr2, integral_const_one, integral_const_one, sub_zero, sub_zero]
  exact ⟨hlt, hy.2.2, hm, hρ⟩

/-- Interior constant-mass vacuum corner of Example 2 (`bildInBd`, lines 1603--1604): for
$0 < x < 2$ and $\max(0, 1 - x / 2) < t < x + 4 + 2\sqrt{3}\sqrt{x + 1}$ (i.e. $x + 2t > 2$),
$F(x, t) < G(x, t)$, $y_* = y^* = 2$, $m(x, t) = 2$, $q(x, t) = -4$, $\rho(\{x\}, t) = 0$, and
$u(x, t) = (x - 2) / t$. -/
theorem ex2_interior_const_mass {x t : ℝ} (hx0 : 0 < x) (hx2 : x < 2) (ht0 : 0 < t)
    (hlo : 2 < x + 2 * t) (hhi : t < x + 4 + 2 * Real.sqrt 3 * Real.sqrt (x + 1)) :
    initPotential ex2Rho0 ex2U0 x t < bdryPotential ex2Rhob ex2Ub x t ∧
      yMin ex2Rho0 ex2U0 x t = 2 ∧ yMax ex2Rho0 ex2U0 x t = 2 ∧
      massPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub x t = 2 ∧
      momentumPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub x t = -4 ∧
      velocity ex2Rho0 ex2U0 ex2Rhob ex2Ub x t = (x - 2) / t ∧
      densityMeasure ex2_admissible.1 ex2_admissible.2.1 ex2_admissible.2.2.1
        ex2_admissible.2.2.2.1 ex2_admissible.2.2.2.2.1 ex2_admissible.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.2.2 t {x} = 0 := by
  have hadm := ex2_admissible
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqx : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hprod : (2 * Real.sqrt 3 * Real.sqrt (x + 1)) ^ 2 = 12 * (x + 1) := by
    nlinarith [hsq3, hsqx]
  have hlt : initPotential ex2Rho0 ex2U0 x t < bdryPotential ex2Rhob ex2Ub x t := by
    rw [ex2_initPotential_le_two hx0.le hx2.le ht0.le, ite_eq_right hlo.not_ge,
      ex2_bdryPotential hx0.le]
    split_ifs with hxt
    · have hdiff : (-(t - x) ^ 2 / 2) - (2 - 2 * (2 * t + x)) =
          (12 * (x + 1) - (t - x - 4) ^ 2) / 2 := by ring
      have h_lo : -(2 * Real.sqrt 3 * Real.sqrt (x + 1)) < t - x - 4 := by
        have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have h1x : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
        have : (3 : ℝ) ≤ 2 * Real.sqrt 3 := by nlinarith [sq_nonneg (2 * Real.sqrt 3 - 3), hsq3]
        have : 1 ≤ Real.sqrt (x + 1) := by nlinarith [sq_nonneg (Real.sqrt (x + 1) - 1), hsqx]
        nlinarith [show x ≤ t from hxt]
      have hsq_lt : (t - x - 4) ^ 2 < (2 * Real.sqrt 3 * Real.sqrt (x + 1)) ^ 2 :=
        sq_lt_sq' h_lo (by linarith)
      linarith [hdiff, hprod]
    · linarith
  have hy := ex2_init_minimizers_two hx2.le ht0.le hlo.le
  have hm : massPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub x t = 2 := by
    rw [massPotential_of_pos_of_le hx0 hlt.le, hy.2.1]
    have hcongr : (∫ η in (0 : ℝ)..2, ex2Rho0 η) = ∫ _ in (0 : ℝ)..2, (1 : ℝ) := rfl
    rw [hcongr, integral_const_one, sub_zero]
  have hq : momentumPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub x t = -4 := by
    rw [momentumPotential_of_pos_of_le hx0 hlt.le, hy.2.1]
    have hcongr : (∫ η in (0 : ℝ)..2, ex2Rho0 η * ex2U0 η) = ∫ _ in (0 : ℝ)..2, (-2 : ℝ) := by
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hη
      dsimp only [ex2Rho0, ex2U0]
      rw [ite_eq_left hη.2]; ring
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hu : velocity ex2Rho0 ex2U0 ex2Rhob ex2Ub x t = (x - 2) / t := by
    rw [velocity_of_init_lt_of_not_yMin_lt hx0.ne' hlt (by linarith [hy.2.1, hy.2.2]), hy.2.1]
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} = 0 := by
    rw [densityMeasure_singleton_of_init_lt hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      hx0 ht0.le hlt, hy.2.1, hy.2.2, intervalIntegral.integral_same, ENNReal.ofReal_zero]
  exact ⟨hlt, hy.2.1, hy.2.2, hm, hq, hu, hρ⟩

/-- Sticky-boundary departure shock curve in Example 2 (`bildInBd`): for $0 < x < 2$ along
$t = x + 4 + 2\sqrt{3}\sqrt{x + 1}$, we have $F(x, t) = G(x, t)$, $y_* = y^* = 2$,
$\tau_* = \tau^* = t - x$, and the Dirac mass at $\{x\}$ is $6 + 2\sqrt{3}\sqrt{x + 1}$
(Figure `\ref{bildInBd}`, line 1591). Moreover, at the departure point $(0, 4 + 2\sqrt{3})$, the
Dirac mass velocity is $(\sqrt{3} - 1) / 2 > 0$. -/
theorem ex2_departure_curve :
    (∀ x : ℝ, 0 < x → x < 2 →
      let t := x + 4 + 2 * Real.sqrt 3 * Real.sqrt (x + 1)
      initPotential ex2Rho0 ex2U0 x t = bdryPotential ex2Rhob ex2Ub x t ∧
      yMin ex2Rho0 ex2U0 x t = 2 ∧ yMax ex2Rho0 ex2U0 x t = 2 ∧
      tauMin ex2Rhob ex2Ub x t = t - x ∧ tauMax ex2Rhob ex2Ub x t = t - x ∧
      densityMeasure ex2_admissible.1 ex2_admissible.2.1 ex2_admissible.2.2.1
        ex2_admissible.2.2.2.1 ex2_admissible.2.2.2.2.1 ex2_admissible.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.2.2 t {x} =
        ENNReal.ofReal (6 + 2 * Real.sqrt 3 * Real.sqrt (x + 1))) ∧
    (let t₀ := 4 + 2 * Real.sqrt 3
     velocity ex2Rho0 ex2U0 ex2Rhob ex2Ub 0 t₀ = (Real.sqrt 3 - 1) / 2 ∧
     0 < velocity ex2Rho0 ex2U0 ex2Rhob ex2Ub 0 t₀) := by
  have hadm := ex2_admissible
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3gt : 1 < Real.sqrt 3 := by
    nlinarith [sq_nonneg (Real.sqrt 3 - 1), hsq3, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have h3lt : Real.sqrt 3 < 2 := by
    nlinarith [sq_nonneg (Real.sqrt 3 - 2), hsq3, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  refine ⟨fun x hx0 hx2 ↦ ?_, ?_⟩
  · intro t
    have hsqx : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have hxt : x < t := by
      dsimp only [t]; linarith [show 0 ≤ 2 * Real.sqrt 3 * Real.sqrt (x + 1) from by positivity]
    have hx2t : 2 < x + 2 * t := by
      dsimp only [t]; linarith [show 0 ≤ 2 * Real.sqrt 3 * Real.sqrt (x + 1) from by positivity]
    have heq : initPotential ex2Rho0 ex2U0 x t = bdryPotential ex2Rhob ex2Ub x t := by
      rw [ex2_initPotential_le_two hx0.le hx2.le ht_pos.le, ite_eq_right hx2t.not_ge,
        ex2_bdryPotential hx0.le, ite_eq_left hxt.le]
      have hdiff : (2 - 2 * (2 * t + x)) - (-(t - x) ^ 2 / 2) =
          ((t - x - 4) ^ 2 - 12 * (x + 1)) / 2 := by ring
      have ht_sq : (t - x - 4) ^ 2 = 12 * (x + 1) := by
        dsimp only [t]
        nlinarith [hsq3, hsqx]
      linarith
    have hy := ex2_init_minimizers_two hx2.le ht_pos.le hx2t.le
    have hτ := ex2_bdry_minimizers.1 hxt.le
    have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} =
        ENNReal.ofReal (6 + 2 * Real.sqrt 3 * Real.sqrt (x + 1)) := by
      rw [densityMeasure_singleton_of_eq hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
        hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
        hx0 ht_pos.le heq, hy.2.2, hτ.2]
      have hcongr1 : (∫ η in (0 : ℝ)..2, ex2Rho0 η) = ∫ _ in (0 : ℝ)..2, (1 : ℝ) := rfl
      have hcongr2 : (∫ η in (0 : ℝ)..t - x, ex2Rhob η * ex2Ub η) =
          ∫ _ in (0 : ℝ)..t - x, (1 : ℝ) :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex2Rhob, ex2Ub]; ring
      rw [hcongr1, hcongr2, integral_const_one, integral_const_one, sub_zero, sub_zero]
      dsimp only [t]
      ring_nf
    exact ⟨heq, hy.2.1, hy.2.2, hτ.1, hτ.2, hρ⟩
  · intro t₀
    have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith
    have heq : initPotential ex2Rho0 ex2U0 0 t₀ = bdryPotential ex2Rhob ex2Ub 0 t₀ := by
      rw [ex2_initPotential_le_two le_rfl (by norm_num) ht₀_pos.le,
        ite_eq_right (by dsimp only [t₀]; linarith : ¬ (0 : ℝ) + 2 * t₀ ≤ 2),
        ex2_bdryPotential le_rfl, ite_eq_left ht₀_pos.le]
      dsimp only [t₀]; nlinarith [hsq3]
    have hy := ex2_init_minimizers_two (x := 0) (t := t₀) (by norm_num) ht₀_pos.le
      (by dsimp only [t₀]; linarith)
    have hu : velocity ex2Rho0 ex2U0 ex2Rhob ex2Ub 0 t₀ = (Real.sqrt 3 - 1) / 2 := by
      rw [velocity_zero_of_eq hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
        ht₀_pos heq, hy.2.2]
      have h1 : (∫ η in (0 : ℝ)..t₀, ex2Rhob η * ex2Ub η ^ 2) = t₀ := by
        have hcongr : (∫ η in (0 : ℝ)..t₀, ex2Rhob η * ex2Ub η ^ 2) =
            ∫ _ in (0 : ℝ)..t₀, (1 : ℝ) :=
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex2Rhob, ex2Ub]; ring
        rw [hcongr, integral_const_one, sub_zero]
      have h2 : (∫ η in (0 : ℝ)..2, ex2U0 η * ex2Rho0 η) = -4 := by
        have hcongr : (∫ η in (0 : ℝ)..2, ex2U0 η * ex2Rho0 η) = ∫ _ in (0 : ℝ)..2, (-2 : ℝ) := by
          refine intervalIntegral.integral_congr fun η hη ↦ ?_
          rw [Set.uIcc_of_le (by norm_num)] at hη
          dsimp only [ex2U0, ex2Rho0]; rw [ite_eq_left hη.2, mul_one]
        rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      have h3 : (∫ η in (0 : ℝ)..t₀, ex2Rhob η * ex2Ub η) = t₀ := by
        have hcongr : (∫ η in (0 : ℝ)..t₀, ex2Rhob η * ex2Ub η) = ∫ _ in (0 : ℝ)..t₀, (1 : ℝ) :=
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex2Rhob, ex2Ub]; ring
        rw [hcongr, integral_const_one, sub_zero]
      have h4 : (∫ η in (0 : ℝ)..2, ex2Rho0 η) = 2 := by
        have hcongr : (∫ η in (0 : ℝ)..2, ex2Rho0 η) = ∫ _ in (0 : ℝ)..2, (1 : ℝ) := rfl
        rw [hcongr, integral_const_one, sub_zero]
      rw [h1, h2, h3, h4]
      have hden : t₀ + 2 ≠ 0 := by dsimp only [t₀]; positivity
      rw [div_eq_iff hden]
      dsimp only [t₀]
      nlinarith [hsq3]
    exact ⟨hu, by nlinarith [h3gt]⟩

/-- Late-time boundary restoration in Example 2 (`bildInBd`): for $t > 4 + 2\sqrt{3}$,
$G(0, t) < F(0, t)$, the boundary Dirac mass vanishes ($\rho(\{0\}, t) = 0$), and the boundary
trace theorem yields $u(x, t) \to u_b(t) = 1$ and $\partial_x m(x, t) \to \rho_b(t) = 1$ as
$x \to 0^+$ (Figure `\ref{bildInBd}`, lines 1598, 1607--1608). -/
theorem ex2_boundary_trace_late {t : ℝ} (ht : 4 + 2 * Real.sqrt 3 < t) :
    bdryPotential ex2Rhob ex2Ub 0 t < initPotential ex2Rho0 ex2U0 0 t ∧
      densityMeasure ex2_admissible.1 ex2_admissible.2.1 ex2_admissible.2.2.1
        ex2_admissible.2.2.2.1 ex2_admissible.2.2.2.2.1 ex2_admissible.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.1 ex2_admissible.2.2.2.2.2.2.2.2.2.1
        ex2_admissible.2.2.2.2.2.2.2.2.2.2 t {0} = 0 ∧
      Tendsto (fun x ↦ velocity ex2Rho0 ex2U0 ex2Rhob ex2Ub x t) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x ↦ deriv (fun z ↦ massPotential ex2Rho0 ex2U0 ex2Rhob ex2Ub z t) x)
        (𝓝[>] 0) (𝓝 1) := by
  have hadm := ex2_admissible
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3le : (3 : ℝ) ≤ 2 * Real.sqrt 3 := by nlinarith [sq_nonneg (2 * Real.sqrt 3 - 3), hsq3]
  have ht0 : 0 < t := by linarith [Real.sqrt_nonneg 3]
  have hlt : bdryPotential ex2Rhob ex2Ub 0 t < initPotential ex2Rho0 ex2U0 0 t := by
    rw [ex2_bdryPotential le_rfl, ite_eq_left ht0.le,
      ex2_initPotential_le_two le_rfl (by norm_num) ht0.le,
      ite_eq_right (by linarith : ¬ (0 : ℝ) + 2 * t ≤ 2)]
    have hdiff : (2 - 2 * (2 * t + 0)) - (-(t - 0) ^ 2 / 2) =
        ((t - 4) ^ 2 - (2 * Real.sqrt 3) ^ 2) / 2 := by nlinarith [hsq3]
    have hsq_gt : (2 * Real.sqrt 3) ^ 2 < (t - 4) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr (by linarith : 2 * Real.sqrt 3 < t - 4))
        (by linarith : 0 < (t - 4) + 2 * Real.sqrt 3)]
    linarith
  have hρ0 : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {0} = 0 :=
    densityMeasure_singleton_zero_of_bdry_lt hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 ht0.le hlt
  have hub_c1 : ContDiffOn ℝ 1 ex2Ub (Set.Ici 0) :=
    (contDiff_const (c := (1 : ℝ))).contDiffOn
  have hρb_lip : LocallyLipschitzOn (Set.Ici 0) ex2Rhob :=
    (LipschitzWith.const 1).locallyLipschitz.locallyLipschitzOn
  have hu_lim := tendsto_velocity_nhdsGT_zero_of_contDiffOn_bdry hadm.1 hadm.2.1 hadm.2.2.1
    hadm.2.2.2.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
    hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
    ht0 hlt hub_c1 hρb_lip
  have hρ_lim := tendsto_deriv_massPotential_nhdsGT_zero hadm.1 hadm.2.1 hadm.2.2.1
    hadm.2.2.2.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
    hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
    ht0 hlt hub_c1 hρb_lip
  exact ⟨hlt, hρ0, hu_lim, hρ_lim⟩

end Example2

end Papers.arxiv_2104_10537
