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

/-!
# Two Merging Deltas Example (`Section 6`, Figure `\ref{fig:twoDel}`)

This module formalizes Example 3 from Section 6 of `arXiv:2104.10537v1`
(`IBV_PGD_ArXiv18_04_21.tex`, lines 1617--1731, Figure `\ref{fig:twoDel}`) on canonical `Mathlib`
and `Papers.arxiv_2104_10537` carriers under standard Lean axioms.

Data: $\rho_0 \equiv 1$, $\rho_b \equiv 1$, $u_0(y) = 1$ ($y \le 2$) and $-2$ ($y > 2$),
$u_b(\eta) = 1$ ($\eta \le 1$) and $2$ ($\eta > 1$). For $t > 0$, $G(0, t) < F(0, t)$ holds
everywhere along $x = 0$, restoring the smooth boundary data. Inside $(0, \infty)^2$, an initial
shock curve $t = -2x + 4$ ($3t\,\delta$) and a boundary shock curve $t = \tfrac{2}{3}x + 1$
($(t - 1)\,\delta$) merge at $(9/8, 7/4)$ into the shock curve $t = \tfrac{2x + 3}{8x - 6}$
($x = \tfrac{3}{4} + \tfrac{18}{32t - 8}$) carrying Dirac mass $(4t - 1)\,\delta$ and converging
to $x = 3/4$ as $t \to +\infty$.

## Main declarations

- `ex3Rho0`, `ex3U0`, `ex3Rhob`, `ex3Ub`, `ex3_admissible`: data definitions and admissibility.
- `ex3_initPotential`, `ex3_bdryPotential`: exact closed forms for $F(x, t)$ and $G(x, t)$.
- `ex3_init_shock_curve`: initial shock along $t = -2x + 4$ ($0 < t < 7/4$, $x = 2 - t/2$) with
  $F < G$ and Dirac mass $3t\,\delta$.
- `ex3_bdry_shock_curve`: boundary shock along $t = \tfrac{2}{3}x + 1$ ($1 < t < 7/4$,
  $x = \tfrac{3}{2}(t - 1)$) with $G < F$ and Dirac mass $(t - 1)\,\delta$.
- `ex3_merger_point_and_curve`: collision at $(9/8, 7/4)$ and merged shock curve
  $x = \tfrac{3}{4} + \tfrac{18}{32t - 8}$ ($t \ge 7/4$) with $F = G$, $\tau^* = t - x / 2$
  ($\tau_* = t - x = 5/8$ at $t = 7/4$, $\tau_* = t - x / 2$ for $t > 7/4$), and
  Dirac mass $(4t - 1)\,\delta$.
- `ex3_merged_shock_tendsto_three_quarters`: asymptotic limit $x(t) \to 3/4$ as $t \to +\infty$.
- `ex3_smooth_velocity_and_bdry_trace`: smooth region velocities ($u = 1$, $-2$, $2$) and boundary
  restoration $G(0, t) < F(0, t)$, $\rho(\{0\}, t) = 0$, $u(0^+, t) = u_b(t)$,
  $\partial_x m(0^+, t) = 1$ for $t \ne 1$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`), lines
  1617--1731, Figure ``.

## Formalization Notes

- In Figure `\ref{fig:twoDel}` (`IBV_PGD_ArXiv18_04_21.tex`, `arXiv:2104.10537v1`), the upper-left
  TikZ label (line 1631) prints $-\tfrac{(2t+6)^2-12t}{2}$ instead of
  $-\tfrac{(2t+x)^2-12t}{2}$ (which is printed correctly at line 1687); the upper-left solid line
  from $(2, 0)$ (lines 1627, 1632) is plotted straight to $(0, 4)$, whereas for $t > 4/3$
  ($x < t$) the zero-crossing of $F$ bends along $x + 2t = 2\sqrt{3t}$ to $(0, 3)$ while
  $t = -2x + 4$ on $4/3 < t < 7/4$ carries $\rho = 3t\,\delta$ as an $F = G$ shock; and the merged
  shock labels at lines 1682, 1684, and 1713 print $t = \tfrac{3x+2}{8x-6}$ and
  $x = 3/4 + 17/(32t - 12)$ (at $t = 7/4$, $25/22 \ne 9/8$) instead of $t = \tfrac{2x+3}{8x-6}$ and
  $x = 3/4 + 18/(32t - 8)$ (meeting $(9/8, 7/4)$).
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2104_10537

section Example3

/-- Initial density $\rho_0 \equiv 1$ for Example 3 (`fig:twoDel`). -/
def ex3Rho0 (_ : ℝ) : ℝ := 1

/-- Initial velocity $u_0(y) = 1$ for $y \le 2$ and $-2$ for $y > 2$ in Example 3 (`fig:twoDel`).
-/
noncomputable def ex3U0 (y : ℝ) : ℝ := if y ≤ 2 then 1 else -2

/-- Boundary density $\rho_b \equiv 1$ for Example 3 (`fig:twoDel`). -/
def ex3Rhob (_ : ℝ) : ℝ := 1

/-- Boundary velocity $u_b(\eta) = 1$ for $\eta \le 1$ and $2$ for $\eta > 1$ in Example 3
(`fig:twoDel`). -/
noncomputable def ex3Ub (η : ℝ) : ℝ := if η ≤ 1 then 1 else 2

/-- All eleven standing initial and boundary data hypotheses hold for Example 3. -/
theorem ex3_admissible :
    Measurable ex3Rho0 ∧ Measurable ex3U0 ∧ (∀ x ≥ 0, 0 < ex3Rho0 x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ex3Rho0 '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (ex3U0 '' Set.Ici 0) ∧
      Measurable ex3Rhob ∧ Measurable ex3Ub ∧
      (∀ t ≥ 0, 0 < ex3Rhob t) ∧ (∀ t ≥ 0, 0 < ex3Ub t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ex3Rhob '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (ex3Ub '' Set.Ici 0) :=
  admissible_piecewise_one 2 1 (-2) 1 1 2 zero_lt_one (by norm_num) rfl rfl rfl rfl

private lemma ex3_initPotentialFun {x t y : ℝ} (hy : 0 ≤ y) :
    initPotentialFun ex3Rho0 ex3U0 y x t =
      if y ≤ 2 then y ^ 2 / 2 - (x - t) * y else y ^ 2 / 2 - (x + 2 * t) * y + 6 * t := by
  have h := initPotentialFun_piecewise_one (ρ₀ := ex3Rho0) (u₀ := ex3U0)
    (y₀ := 2) (v₁ := 1) (v₂ := -2) (x := x) (t := t) rfl rfl (by norm_num) hy
  rw [h]; split_ifs <;> ring

private lemma ex3_bdryPotentialFun {x t τ : ℝ} (hτ : 0 ≤ τ) :
    bdryPotentialFun ex3Rhob ex3Ub τ x t =
      if τ ≤ 1 then τ ^ 2 / 2 - (t - x) * τ
      else 2 * τ ^ 2 - 2 * (2 * t - x) * τ + (3 * t - x - 3 / 2) := by
  have h := bdryPotentialFun_piecewise_one (ρ_b := ex3Rhob) (u_b := ex3Ub)
    (τ₀ := 1) (w₁ := 1) (w₂ := 2) (x := x) (t := t) rfl rfl (by norm_num) hτ
  rw [h]; split_ifs <;> ring

private lemma two_quad_ge_at_vertex {a τ : ℝ} : -(2 * a ^ 2) ≤ 2 * τ ^ 2 - 4 * a * τ := by
  nlinarith [sq_nonneg (τ - a)]

private lemma two_quad_lt_at_vertex {a τ : ℝ} (hne : τ ≠ a) :
    -(2 * a ^ 2) < 2 * τ ^ 2 - 4 * a * τ := by
  have h : 0 < (τ - a) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

private lemma two_quad_ge_on_Ici_of_le {a τ₀ τ : ℝ} (ha : a ≤ τ₀) (hτ : τ₀ ≤ τ) :
    2 * τ₀ ^ 2 - 4 * a * τ₀ ≤ 2 * τ ^ 2 - 4 * a * τ := by
  have h : (2 * τ ^ 2 - 4 * a * τ) - (2 * τ₀ ^ 2 - 4 * a * τ₀) =
      2 * (τ - τ₀) * (2 * (τ₀ - a) + (τ - τ₀)) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hτ) (by linarith : 0 ≤ 2 * (τ₀ - a) + (τ - τ₀))]

private lemma two_quad_lt_on_Ici_of_le {a τ₀ τ : ℝ} (ha : a ≤ τ₀) (hτ : τ₀ < τ) :
    2 * τ₀ ^ 2 - 4 * a * τ₀ < 2 * τ ^ 2 - 4 * a * τ := by
  have h : (2 * τ ^ 2 - 4 * a * τ) - (2 * τ₀ ^ 2 - 4 * a * τ₀) =
      2 * (τ - τ₀) * (2 * (τ₀ - a) + (τ - τ₀)) := by ring
  nlinarith [mul_pos (sub_pos.mpr hτ) (by linarith : 0 < 2 * (τ₀ - a) + (τ - τ₀))]

private lemma two_quad_ge_on_Iic_of_le {a τ₀ τ : ℝ} (ha : τ₀ ≤ a) (hτ : τ ≤ τ₀) :
    2 * τ₀ ^ 2 - 4 * a * τ₀ ≤ 2 * τ ^ 2 - 4 * a * τ := by
  have h : (2 * τ ^ 2 - 4 * a * τ) - (2 * τ₀ ^ 2 - 4 * a * τ₀) =
      2 * (τ₀ - τ) * (2 * (a - τ₀) + (τ₀ - τ)) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hτ) (by linarith : 0 ≤ 2 * (a - τ₀) + (τ₀ - τ))]

private lemma two_quad_lt_on_Iic_of_le {a τ₀ τ : ℝ} (ha : τ₀ ≤ a) (hτ : τ < τ₀) :
    2 * τ₀ ^ 2 - 4 * a * τ₀ < 2 * τ ^ 2 - 4 * a * τ := by
  have h : (2 * τ ^ 2 - 4 * a * τ) - (2 * τ₀ ^ 2 - 4 * a * τ₀) =
      2 * (τ₀ - τ) * (2 * (a - τ₀) + (τ₀ - τ)) := by ring
  nlinarith [mul_pos (sub_pos.mpr hτ) (by linarith : 0 < 2 * (a - τ₀) + (τ₀ - τ))]

private lemma ex3_init_piecewise_min {x t y : ℝ} (hy : 0 ≤ y) :
    min (if x ≤ t then 0
         else if x ≤ t + 2 then -(t - x) ^ 2 / 2
         else 2 + 2 * t - 2 * x)
        (if x + 2 * t ≤ 2 then 2 + 2 * t - 2 * x else -(2 * t + x) ^ 2 / 2 + 6 * t) ≤
      initPotentialFun ex3Rho0 ex3U0 y x t := by
  rw [ex3_initPotentialFun hy]
  by_cases hy2 : y ≤ 2
  · rw [ite_eq_left hy2]; refine (min_le_left _ _).trans ?_; split_ifs
    · exact (quad_half_ge_on_Ici_of_le (a := x - t) (y₀ := 0) (by linarith) hy).trans_eq'
        (by ring)
    · nlinarith [quad_half_ge_at_vertex (a := x - t) (y := y)]
    · nlinarith [quad_half_ge_on_Iic_of_le (a := x - t) (y₀ := 2) (by linarith) hy2]
  · rw [ite_eq_right hy2]; refine (min_le_right _ _).trans ?_; split_ifs
    · nlinarith [quad_half_ge_on_Ici_of_le (a := x + 2 * t) (y₀ := 2) (by linarith)
        (not_le.mp hy2).le]
    · nlinarith [quad_half_ge_at_vertex (a := x + 2 * t) (y := y)]

/-- Exact minimum initial potential $F(x, t)$ in Example 3 (`fig:twoDel`, upper left) for
$x \ge 0$, $t \ge 0$. -/
theorem ex3_initPotential {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    initPotential ex3Rho0 ex3U0 x t =
      if x ≤ t then
        if x + 2 * t ≤ 2 * Real.sqrt (3 * t) then 0 else -((2 * t + x) ^ 2 - 12 * t) / 2
      else if t ≤ -2 * x + 4 then -(t - x) ^ 2 / 2
      else -((2 * t + x) ^ 2 - 12 * t) / 2 := by
  have hadm := ex3_admissible
  have hsq : Real.sqrt (3 * t) ^ 2 = 3 * t := Real.sq_sqrt (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt (3 * t) := Real.sqrt_nonneg _
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
  · split_ifs with hxt hsqrt hline
    · exact (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        le_rfl x t).trans_eq (initPotentialFun_zero _ _ _ _)
    · have hgt := not_le.mp hsqrt
      have hpos : 0 < x + 2 * t + 2 * Real.sqrt (3 * t) := by
        linarith [Real.sqrt_pos.mpr (by linarith : 0 < 3 * t)]
      have hsq_lt : 12 * t < (x + 2 * t) ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hgt) hpos, hsq]
      have hgt2 : 2 < x + 2 * t := by nlinarith
      refine (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        (by linarith : 0 ≤ x + 2 * t) x t).trans_eq ?_
      rw [ex3_initPotentialFun (by linarith : 0 ≤ x + 2 * t),
        ite_eq_right (not_le.mpr hgt2)]; ring
    · refine (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        (by linarith : 0 ≤ x - t) x t).trans_eq ?_
      rw [ex3_initPotentialFun (by linarith : 0 ≤ x - t), ite_eq_left (by linarith)]; ring
    · have hgt2 : 2 < x + 2 * t := by linarith [not_le.mp hline, not_le.mp hxt]
      refine (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        (by linarith : 0 ≤ x + 2 * t) x t).trans_eq ?_
      rw [ex3_initPotentialFun (by linarith : 0 ≤ x + 2 * t),
        ite_eq_right (not_le.mpr hgt2)]; ring
  · rintro _ ⟨y, hy, rfl⟩
    refine le_trans ?_ (ex3_init_piecewise_min hy)
    by_cases hxt : x ≤ t
    · rw [ite_eq_left hxt, ite_eq_left hxt]
      by_cases hsqrt : x + 2 * t ≤ 2 * Real.sqrt (3 * t)
      · rw [ite_eq_left hsqrt]
        have hsq_le : (x + 2 * t) ^ 2 ≤ 12 * t := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt)
            (by linarith : 0 ≤ 2 * Real.sqrt (3 * t) + x + 2 * t), hsq]
        split_ifs
        · exact le_min le_rfl (by linarith)
        · exact le_min le_rfl (by linarith)
      · rw [ite_eq_right hsqrt]
        have hgt := not_le.mp hsqrt
        have hpos : 0 < 2 * t + x + 2 * Real.sqrt (3 * t) := by
          linarith [Real.sqrt_pos.mpr (by linarith : 0 < 3 * t)]
        have hsq_lt : 12 * t < (2 * t + x) ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hgt) hpos, hsq]
        have hgt2 : 2 < x + 2 * t := by nlinarith
        rw [ite_eq_right (not_le.mpr hgt2)]
        exact le_min (by linarith) (by ring_nf; exact le_rfl)
    · rw [ite_eq_right hxt, ite_eq_right hxt]
      have htx : t < x := not_le.mp hxt
      by_cases hline : t ≤ -2 * x + 4
      · rw [ite_eq_left hline]
        have hxlt2 : x ≤ t + 2 := by linarith
        rw [ite_eq_left hxlt2]
        split_ifs
        · exact le_min le_rfl (by nlinarith [sq_nonneg (x - t - 2)])
        · exact le_min le_rfl (by nlinarith [mul_nonneg ht (by linarith : 0 ≤ 4 - t - 2 * x)])
      · rw [ite_eq_right hline]
        have hgt := not_le.mp hline
        have hge2 : 2 ≤ x + 2 * t := by linarith
        rw [ite_eq_right (by linarith : ¬ x + 2 * t ≤ 2)]
        refine le_min ?_ (by ring_nf; exact le_rfl)
        split_ifs
        · nlinarith [mul_nonneg ht (by linarith : 0 ≤ t + 2 * x - 4)]
        · nlinarith [sq_nonneg (x + 2 * t - 2)]

private lemma ex3_bdry_piecewise_min {x t τ : ℝ} (hτ : 0 ≤ τ) :
    min (if t ≤ x then 0
         else if t ≤ x + 1 then -(t - x) ^ 2 / 2
         else 1 / 2 + x - t)
        (if 2 * t ≤ x + 2 then 1 / 2 + x - t
         else -((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2) ≤
      bdryPotentialFun ex3Rhob ex3Ub τ x t := by
  rw [ex3_bdryPotentialFun hτ]
  by_cases hτ1 : τ ≤ 1
  · rw [ite_eq_left hτ1]; refine (min_le_left _ _).trans ?_; split_ifs
    · exact (quad_half_ge_on_Ici_of_le (a := t - x) (y₀ := 0) (by linarith) hτ).trans_eq'
        (by ring)
    · nlinarith [quad_half_ge_at_vertex (a := t - x) (y := τ)]
    · nlinarith [quad_half_ge_on_Iic_of_le (a := t - x) (y₀ := 1) (by linarith) hτ1]
  · rw [ite_eq_right hτ1]; refine (min_le_right _ _).trans ?_; split_ifs
    · have hq := two_quad_ge_on_Ici_of_le (a := t - x / 2) (τ₀ := 1) (by linarith)
        (not_le.mp hτ1).le
      linarith
    · have hq := two_quad_ge_at_vertex (a := t - x / 2) (τ := τ)
      linarith

/-- Exact minimum boundary potential $G(x, t)$ in Example 3 (`fig:twoDel`, upper right) for
$x \ge 0$, $t \ge 0$. -/
theorem ex3_bdryPotential {x t : ℝ} (hx : 0 ≤ x) (_ht : 0 ≤ t) :
    bdryPotential ex3Rhob ex3Ub x t =
      if x ≤ 3 then
        if t ≤ x then 0
        else if t ≤ 2 / 3 * x + 1 then -(t - x) ^ 2 / 2
        else -((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2
      else if 4 * t ≤ 2 * x + 3 + Real.sqrt (4 * x - 3) then 0
      else -((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2 := by
  have hadm := ex3_admissible
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
  · split_ifs with hx3 htx hline hdisc
    · exact (bdryPotential_le hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.2 hx le_rfl t).trans_eq (bdryPotentialFun_zero _ _ _ _)
    · refine (bdryPotential_le hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.2 hx (by linarith : 0 ≤ t - x) t).trans_eq ?_
      rw [ex3_bdryPotentialFun (by linarith : 0 ≤ t - x), ite_eq_left (by linarith)]; ring
    · have h1 : 1 ≤ t - x / 2 := by linarith
      refine (bdryPotential_le hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.2 hx (by linarith : 0 ≤ t - x / 2) t).trans_eq ?_
      rw [ex3_bdryPotentialFun (by linarith : 0 ≤ t - x / 2)]; split_ifs <;> linarith
    · exact (bdryPotential_le hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.2 hx le_rfl t).trans_eq (bdryPotentialFun_zero _ _ _ _)
    · have hxgt : 3 < x := not_le.mp hx3
      have hsq : Real.sqrt (4 * x - 3) ^ 2 = 4 * x - 3 := Real.sq_sqrt (by linarith)
      have h3le : 3 ≤ Real.sqrt (4 * x - 3) := by
        nlinarith [sq_nonneg (Real.sqrt (4 * x - 3) - 3), hsq, Real.sqrt_nonneg (4 * x - 3)]
      have h1 : 1 ≤ t - x / 2 := by linarith
      refine (bdryPotential_le hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.2 hx (by linarith : 0 ≤ t - x / 2) t).trans_eq ?_
      rw [ex3_bdryPotentialFun (by linarith : 0 ≤ t - x / 2)]; split_ifs <;> linarith
  · rintro _ ⟨τ, hτ, rfl⟩
    refine le_trans ?_ (ex3_bdry_piecewise_min hτ)
    by_cases hx3 : x ≤ 3
    · rw [ite_eq_left hx3]
      by_cases htx : t ≤ x
      · rw [ite_eq_left htx, ite_eq_left htx]
        split_ifs
        · exact le_min le_rfl (by linarith)
        · refine le_min le_rfl ?_
          nlinarith [sq_nonneg (2 * t - x - 3 / 2), mul_nonneg (by linarith : 0 ≤ 3 - x)
            (by linarith : 0 ≤ x), mul_nonneg (by linarith : 0 ≤ x - t) (by linarith : 0 ≤ t + 1)]
      · rw [ite_eq_right htx, ite_eq_right htx]
        by_cases hline : t ≤ 2 / 3 * x + 1
        · rw [ite_eq_left hline]
          have htx1 : t ≤ x + 1 := by linarith
          rw [ite_eq_left htx1]
          have hfact : (-((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2) - (-(t - x) ^ 2 / 2) =
              (1 - t) * (3 * t - 2 * x - 3) / 2 := by ring
          split_ifs
          · exact le_min le_rfl (by nlinarith [sq_nonneg (t - x - 1)])
          · exact le_min le_rfl (by
              by_cases ht1 : t ≤ 1
              · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t)
                  (by linarith : 0 ≤ 2 * x + 3 - 3 * t)]
              · nlinarith [mul_nonneg (by linarith : 0 ≤ t - 1)
                  (by linarith : 0 ≤ 2 * x + 3 - 3 * t)])
        · rw [ite_eq_right hline]
          have hgt : 2 / 3 * x + 1 < t := not_le.mp hline
          have ht1 : 1 < t := by linarith
          have h2t : ¬ 2 * t ≤ x + 2 := by linarith
          rw [ite_eq_right h2t]
          have hfact : (-(t - x) ^ 2 / 2) - (-((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2) =
              (t - 1) * (3 * t - 2 * x - 3) / 2 := by ring
          refine le_min ?_ le_rfl
          split_ifs
          · nlinarith [mul_pos (sub_pos.mpr ht1) (by linarith : 0 < 3 * t - 2 * x - 3)]
          · nlinarith [sq_nonneg (2 * t - x - 2)]
    · rw [ite_eq_right hx3]
      have hxgt : 3 < x := not_le.mp hx3
      have hsq : Real.sqrt (4 * x - 3) ^ 2 = 4 * x - 3 := Real.sq_sqrt (by linarith)
      have h3lt : 3 < Real.sqrt (4 * x - 3) := by
        nlinarith [sq_nonneg (Real.sqrt (4 * x - 3) - 3), hsq, Real.sqrt_nonneg (4 * x - 3)]
      have hroot_lt : Real.sqrt (4 * x - 3) < 2 * x - 3 := by
        have hdiff_sq : Real.sqrt (4 * x - 3) ^ 2 < (2 * x - 3) ^ 2 := by
          nlinarith [mul_pos (by linarith : 0 < x - 3) (by linarith : 0 < x - 1), hsq]
        nlinarith [Real.sqrt_nonneg (4 * x - 3)]
      have hpoly_id : (2 * t - x) ^ 2 + 2 * x - 6 * t + 3 =
          (4 * t - (2 * x + 3)) ^ 2 / 4 - (4 * x - 3) / 4 := by ring
      by_cases hdisc : 4 * t ≤ 2 * x + 3 + Real.sqrt (4 * x - 3)
      · rw [ite_eq_left hdisc]
        have htx : t ≤ x := by linarith
        rw [ite_eq_left htx]
        by_cases h2t : 2 * t ≤ x + 2
        · rw [ite_eq_left h2t]
          exact le_min le_rfl (by linarith)
        · rw [ite_eq_right h2t]
          have hlo : 2 * x + 3 - Real.sqrt (4 * x - 3) ≤ 4 * t := by linarith
          have hsq_le : (4 * t - (2 * x + 3)) ^ 2 ≤ Real.sqrt (4 * x - 3) ^ 2 :=
            sq_le_sq' (by linarith) (by linarith)
          exact le_min le_rfl (by linarith [hpoly_id, hsq])
      · rw [ite_eq_right hdisc]
        have hgt4 := not_le.mp hdisc
        have h2t : ¬ 2 * t ≤ x + 2 := by nlinarith [h3lt]
        rw [ite_eq_right h2t]
        have hpos_sum : 0 < 4 * t - (2 * x + 3) + Real.sqrt (4 * x - 3) := by
          linarith [Real.sqrt_nonneg (4 * x - 3)]
        have hsq_gt : Real.sqrt (4 * x - 3) ^ 2 < (4 * t - (2 * x + 3)) ^ 2 := by
          nlinarith [mul_pos (sub_pos.mpr hgt4) hpos_sum]
        have hpos_poly : 0 < (2 * t - x) ^ 2 + 2 * x - 6 * t + 3 := by linarith [hpoly_id, hsq]
        refine le_min ?_ le_rfl
        split_ifs
        · linarith
        · have hfact : (-(t - x) ^ 2 / 2) - (-((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2) =
              (t - 1) * (3 * t - 2 * x - 3) / 2 := by ring
          nlinarith [mul_pos (by linarith : 0 < t - 1) (by linarith : 0 < 3 * t - 2 * x - 3)]
        · have hq : 2 * (t - x / 2 - 1) ^ 2 ≥ 0 := by positivity
          linarith

/-- Initial shock curve in Example 3 (`fig:twoDel`): for $0 < t < 7/4$ at $x = 2 - t / 2$
($t = -2x + 4$), the Dirac mass is $\rho(\{x\}, t) = 3t$ (Figure `\ref{fig:twoDel}`, lines 1632,
1725); on $0 < t < 4/3$ this is an $F < G$ initial shock ($y_* = x - t$, $y^* = x + 2t$), at
$t = 4/3$ it meets $F = G = 0$ ($y_* = 0$, $y^* = 4$, $\tau_* = \tau^* = 0$), and on
$4/3 < t < 7/4$ it continues along $t = -2x + 4$ as an $F = G$ shock ($y_* = y^* = x + 2t$,
$\tau_* = \tau^* = t - x$). -/
theorem ex3_init_shock_curve {t : ℝ} (ht0 : 0 < t) (ht74 : t < 7 / 4) :
    let x := 2 - t / 2
    (t < 4 / 3 →
      initPotential ex3Rho0 ex3U0 x t < bdryPotential ex3Rhob ex3Ub x t ∧
        yMin ex3Rho0 ex3U0 x t = x - t ∧ yMax ex3Rho0 ex3U0 x t = x + 2 * t) ∧
    (4 / 3 ≤ t →
      initPotential ex3Rho0 ex3U0 x t = bdryPotential ex3Rhob ex3Ub x t ∧
        yMin ex3Rho0 ex3U0 x t = (if t = 4 / 3 then 0 else x + 2 * t) ∧
        yMax ex3Rho0 ex3U0 x t = x + 2 * t ∧
        tauMin ex3Rhob ex3Ub x t = t - x ∧ tauMax ex3Rhob ex3Ub x t = t - x) ∧
    densityMeasure ex3_admissible.1 ex3_admissible.2.1 ex3_admissible.2.2.1
      ex3_admissible.2.2.2.1 ex3_admissible.2.2.2.2.1 ex3_admissible.2.2.2.2.2.1
      ex3_admissible.2.2.2.2.2.2.1 ex3_admissible.2.2.2.2.2.2.2.1
      ex3_admissible.2.2.2.2.2.2.2.2.1 ex3_admissible.2.2.2.2.2.2.2.2.2.1
      ex3_admissible.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (3 * t) := by
  intro x
  have hadm := ex3_admissible
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hx3 : x ≤ 3 := by dsimp only [x]; linarith
  have hline : t ≤ -2 * x + 4 := by dsimp only [x]; linarith
  have hsq : Real.sqrt (3 * t) ^ 2 = 3 * t := Real.sq_sqrt (by positivity)
  rcases lt_trichotomy t (4 / 3) with ht_lt | rfl | ht_gt
  · have hxt : ¬ x ≤ t := by dsimp only [x]; linarith
    have hlt : initPotential ex3Rho0 ex3U0 x t < bdryPotential ex3Rhob ex3Ub x t := by
      rw [ex3_initPotential hx0.le ht0.le, ex3_bdryPotential hx0.le ht0.le, ite_eq_left hx3,
        ite_eq_right hxt, ite_eq_left hline, ite_eq_left (by linarith : t ≤ x)]
      nlinarith [sq_pos_iff.mpr (by dsimp only [x]; linarith : t - x ≠ 0)]
    have hy := initArgmin_eq_pair_of_strict hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 (x := x) (t := t) (y₁ := x - t) (y₂ := x + 2 * t)
      (by dsimp only [x]; linarith) (by linarith)
      (by rw [ex3_initPotentialFun (by dsimp only [x]; linarith),
            ex3_initPotentialFun (by dsimp only [x]; linarith),
            ite_eq_left (by dsimp only [x]; linarith),
            ite_eq_right (by dsimp only [x]; linarith : ¬ x + 2 * t ≤ 2)]
          dsimp only [x]; ring)
      (fun y hy h1 h2 ↦ by
        rw [ex3_initPotentialFun (by dsimp only [x]; linarith),
          ite_eq_left (by dsimp only [x]; linarith), ex3_initPotentialFun hy]
        split_ifs
        · have hq := quad_half_lt_at_vertex (a := x - t) (y := y) h1
          linarith
        · have hq := quad_half_lt_at_vertex (a := x + 2 * t) (y := y) h2
          dsimp only [x] at *; linarith)
    have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (3 * t) := by
      rw [densityMeasure_singleton_of_init_lt hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
        hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
        hx0 ht0.le hlt, hy.2.1, hy.2.2,
        show (∫ η in x - t..x + 2 * t, ex3Rho0 η) = ∫ _ in x - t..x + 2 * t, (1 : ℝ) from rfl,
        integral_const_one]
      ring_nf
    exact ⟨fun _ ↦ ⟨hlt, hy.2⟩, fun hge ↦ False.elim (not_le_of_gt ht_lt hge), hρ⟩
  · have h4_sqrt : (0 : ℝ) + 2 * (4 / 3) ≤ 2 * Real.sqrt (3 * (4 / 3)) := by
      have hsq4 : Real.sqrt (3 * (4 / 3)) ^ 2 = 4 := by
        rw [show (3 : ℝ) * (4 / 3) = 4 by norm_num]; exact Real.sq_sqrt (by norm_num)
      have hpos4 : 0 < Real.sqrt (3 * (4 / 3)) := by positivity
      nlinarith [sq_nonneg (Real.sqrt (3 * (4 / 3)) - 2)]
    have heq : initPotential ex3Rho0 ex3U0 x (4 / 3) = bdryPotential ex3Rhob ex3Ub x (4 / 3) := by
      rw [ex3_initPotential hx0.le ht0.le, ite_eq_left (by dsimp only [x]; norm_num),
        ite_eq_left (by dsimp only [x]; nlinarith : x + 2 * (4 / 3) ≤ 2 * Real.sqrt (3 * (4 / 3))),
        ex3_bdryPotential hx0.le ht0.le, ite_eq_left hx3,
        ite_eq_left (by dsimp only [x]; norm_num)]
    have hy := initArgmin_eq_pair_of_strict hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 (x := x) (t := 4 / 3) (y₁ := 0) (y₂ := 4) le_rfl (by norm_num)
      (by rw [initPotentialFun_zero, ex3_initPotentialFun (by norm_num)]
          rw [ite_eq_right (by norm_num : ¬ (4 : ℝ) ≤ 2)]; dsimp only [x]; norm_num)
      (fun y hy h1 h2 ↦ by
        rw [initPotentialFun_zero, ex3_initPotentialFun hy]
        dsimp only [x]
        split_ifs
        · nlinarith [sq_pos_iff.mpr h1]
        · have hq := quad_half_lt_at_vertex (a := (4 : ℝ)) (y := y) h2
          linarith)
    have hτ := bdryArgmin_eq_singleton_of_strict (ρ_b := ex3Rhob) (u_b := ex3Ub) (x := x)
      (t := 4 / 3) le_rfl fun τ hτ hne ↦ by
      rw [bdryPotentialFun_zero, ex3_bdryPotentialFun hτ]
      dsimp only [x]
      split_ifs
      · nlinarith [sq_pos_iff.mpr hne]
      · nlinarith [sq_nonneg (τ - 1)]
    have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 (4 / 3) {x} =
        ENNReal.ofReal (3 * (4 / 3)) := by
      rw [densityMeasure_singleton_of_eq hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
        hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
        hx0 ht0.le heq, hy.2.2, hτ.2.2,
        show (∫ η in (0 : ℝ)..4, ex3Rho0 η) = ∫ _ in (0 : ℝ)..4, (1 : ℝ) from rfl,
        integral_const_one,
        show (∫ η in (0 : ℝ)..0, ex3Rhob η * ex3Ub η) = 0 from intervalIntegral.integral_same]
      norm_num
    refine ⟨fun hlt ↦ False.elim (lt_irrefl _ hlt), fun _ ↦ ⟨heq, ?_, ?_, ?_, ?_⟩, hρ⟩
    · rw [hy.2.1, ite_eq_left rfl]
    · rw [hy.2.2]; dsimp only [x]; norm_num
    · rw [hτ.2.1]; dsimp only [x]; norm_num
    · rw [hτ.2.2]; dsimp only [x]; norm_num
  · have hxt : x ≤ t := by dsimp only [x]; linarith
    have hx_gt_sqrt : ¬ x + 2 * t ≤ 2 * Real.sqrt (3 * t) := by
      intro hle
      have hsq_le : (x + 2 * t) ^ 2 ≤ 12 * t := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle)
          (by linarith [Real.sqrt_nonneg (3 * t)] : 0 ≤ 2 * Real.sqrt (3 * t) + x + 2 * t), hsq]
      have hdiff : (x + 2 * t) ^ 2 - 12 * t = (3 * t - 4) ^ 2 / 4 := by dsimp only [x]; ring
      nlinarith [sq_pos_iff.mpr (by linarith : 3 * t - 4 ≠ 0)]
    have heq : initPotential ex3Rho0 ex3U0 x t = bdryPotential ex3Rhob ex3Ub x t := by
      rw [ex3_initPotential hx0.le ht0.le, ite_eq_left hxt, ite_eq_right hx_gt_sqrt,
        ex3_bdryPotential hx0.le ht0.le, ite_eq_left hx3,
        ite_eq_right (by dsimp only [x]; linarith : ¬ t ≤ x),
        ite_eq_left (by dsimp only [x]; linarith : t ≤ 2 / 3 * x + 1)]
      dsimp only [x]; ring
    have hy := initArgmin_eq_singleton_of_strict (ρ₀ := ex3Rho0) (u₀ := ex3U0) (x := x) (t := t)
      (by dsimp only [x]; linarith : 0 ≤ x + 2 * t) fun y hy hne ↦ by
      rw [ex3_initPotentialFun (by dsimp only [x]; linarith : 0 ≤ x + 2 * t),
        ite_eq_right (by dsimp only [x]; linarith : ¬ x + 2 * t ≤ 2), ex3_initPotentialFun hy]
      split_ifs
      · have hmin : 0 ≤ y ^ 2 / 2 - (x - t) * y :=
          (quad_half_ge_on_Ici_of_le (a := x - t) (y₀ := 0) (by linarith) hy).trans_eq' (by ring)
        have hlt0 : -((2 * t + x) ^ 2 - 12 * t) / 2 < 0 := by
          have : (2 * t + x) ^ 2 - 12 * t = (3 * t - 4) ^ 2 / 4 := by dsimp only [x]; ring
          nlinarith [sq_pos_iff.mpr (by linarith : 3 * t - 4 ≠ 0)]
        dsimp only [x] at *; linarith
      · have hq := quad_half_lt_at_vertex (a := x + 2 * t) (y := y) hne
        dsimp only [x] at *; linarith
    have hτ := bdryArgmin_eq_singleton_of_strict (ρ_b := ex3Rhob) (u_b := ex3Ub) (x := x) (t := t)
      (by dsimp only [x]; linarith : 0 ≤ t - x) fun τ hτ hne ↦ by
      rw [ex3_bdryPotentialFun (by dsimp only [x]; linarith : 0 ≤ t - x),
        ite_eq_left (by dsimp only [x]; linarith : t - x ≤ 1), ex3_bdryPotentialFun hτ]
      split_ifs
      · have hq := quad_half_lt_at_vertex (a := t - x) (y := τ) hne
        linarith
      · have hq := two_quad_ge_at_vertex (a := t - x / 2) (τ := τ)
        have hlt1 : -(t - x) ^ 2 / 2 < -((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2 := by
          have hfac : -((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2 - (-(t - x) ^ 2 / 2) =
              (t - 1) * (7 - 4 * t) / 2 := by dsimp only [x]; ring
          have hpos : 0 < (t - 1) * (7 - 4 * t) :=
            mul_pos (by linarith : 0 < t - 1) (by linarith : 0 < 7 - 4 * t)
          linarith
        linarith
    have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (3 * t) := by
      rw [densityMeasure_singleton_of_eq hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
        hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
        hx0 ht0.le heq, hy.2.2, hτ.2.2,
        show (∫ η in (0 : ℝ)..x + 2 * t, ex3Rho0 η) = ∫ _ in (0 : ℝ)..x + 2 * t, (1 : ℝ) from rfl,
        integral_const_one, sub_zero,
        show (∫ η in (0 : ℝ)..t - x, ex3Rhob η * ex3Ub η) =
          ∫ η in (0 : ℝ)..t - x, if η ≤ 1 then (1 : ℝ) else 2 from
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex3Rhob, ex3Ub]; ring,
        integral_ite_le_zero (by norm_num) (by dsimp only [x]; linarith : 0 ≤ t - x),
        ite_eq_left (by dsimp only [x]; linarith : t - x ≤ 1)]
      dsimp only [x]; ring_nf
    exact ⟨fun hlt ↦ False.elim (not_lt.mpr ht_gt.le hlt),
      fun _ ↦ ⟨heq, by rw [hy.2.1, ite_eq_right ht_gt.ne'], hy.2.2, hτ.2.1, hτ.2.2⟩, hρ⟩

/-- Boundary shock curve in Example 3 (`fig:twoDel`): for $1 < t < 7/4$ at $x = 3 (t - 1) / 2$
($t = \tfrac{2}{3} x + 1$), $G(x, t) < F(x, t)$, $\tau_* = t - x$, $\tau^* = t - x / 2$, and
$\rho(\{x\}, t) = t - 1$ (Figure `\ref{fig:twoDel}`, lines 1659, 1726). -/
theorem ex3_bdry_shock_curve {t : ℝ} (ht1 : 1 < t) (ht74 : t < 7 / 4) :
    let x := 3 * (t - 1) / 2
    bdryPotential ex3Rhob ex3Ub x t < initPotential ex3Rho0 ex3U0 x t ∧
      tauMin ex3Rhob ex3Ub x t = t - x ∧
      tauMax ex3Rhob ex3Ub x t = t - x / 2 ∧
      densityMeasure ex3_admissible.1 ex3_admissible.2.1 ex3_admissible.2.2.1
        ex3_admissible.2.2.2.1 ex3_admissible.2.2.2.2.1 ex3_admissible.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.1 ex3_admissible.2.2.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.2.2.1 ex3_admissible.2.2.2.2.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (t - 1) := by
  intro x
  have hadm := ex3_admissible
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hx3 : x ≤ 3 := by dsimp only [x]; linarith
  have htx : x < t := by dsimp only [x]; linarith
  have hline : t ≤ 2 / 3 * x + 1 := by dsimp only [x]; linarith
  have hlt : bdryPotential ex3Rhob ex3Ub x t < initPotential ex3Rho0 ex3U0 x t := by
    rw [ex3_bdryPotential hx0.le (by linarith : 0 ≤ t), ite_eq_left hx3, ite_eq_right htx.not_ge,
      ite_eq_left hline, ex3_initPotential hx0.le (by linarith : 0 ≤ t), ite_eq_left htx.le]
    have hsq : Real.sqrt (3 * t) ^ 2 = 3 * t := Real.sq_sqrt (by positivity)
    by_cases hsqrt : x + 2 * t ≤ 2 * Real.sqrt (3 * t)
    · rw [ite_eq_left hsqrt]
      nlinarith [sq_pos_iff.mpr (by dsimp only [x]; linarith : t - x ≠ 0)]
    · rw [ite_eq_right hsqrt]
      have hdiff : -((2 * t + x) ^ 2 - 12 * t) / 2 - (-(t - x) ^ 2 / 2) =
          3 * t * (4 - t - 2 * x) / 2 := by ring
      have hpos : 0 < 4 - t - 2 * x := by dsimp only [x]; linarith
      nlinarith [mul_pos (by linarith : 0 < 3 * t) hpos, hsq]
  have hτ := bdryArgmin_eq_pair_of_strict hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
    hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
    hadm.2.2.2.2.2.2.2.2.2.2 (x := x) (t := t) hx0.le (by dsimp only [x]; linarith : 0 ≤ t - x)
    (by dsimp only [x]; linarith : t - x ≤ t - x / 2)
    (by rw [ex3_bdryPotentialFun (by dsimp only [x]; linarith),
          ex3_bdryPotentialFun (by dsimp only [x]; linarith),
          ite_eq_left (by dsimp only [x]; linarith),
          ite_eq_right (by dsimp only [x]; linarith : ¬ t - x / 2 ≤ 1)]
        dsimp only [x]; ring)
    (fun τ hτ h1 h2 ↦ by
      rw [ex3_bdryPotentialFun (by dsimp only [x]; linarith),
        ite_eq_left (by dsimp only [x]; linarith), ex3_bdryPotentialFun hτ]
      split_ifs with hτ1
      · have hq := quad_half_lt_at_vertex (a := t - x) (y := τ) h1
        linarith
      · have hq := two_quad_lt_at_vertex (a := t - x / 2) (τ := τ) h2
        dsimp only [x] at *; linarith)
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (t - 1) := by
    rw [densityMeasure_singleton_of_bdry_lt hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      hx0 (by linarith) hlt, hτ.2.1, hτ.2.2,
      show (∫ η in t - x..t - x / 2, ex3Rhob η * ex3Ub η) =
        ∫ η in t - x..t - x / 2, if η ≤ 1 then (1 : ℝ) else 2 from
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex3Rhob, ex3Ub]; ring,
      integral_ite_le_interval (by norm_num) (by dsimp only [x]; linarith)
        (by dsimp only [x]; linarith),
      ite_eq_right (by dsimp only [x]; linarith : ¬ t - x / 2 ≤ 1),
      ite_eq_left (by dsimp only [x]; linarith : t - x ≤ 1)]
    dsimp only [x]; ring_nf
  exact ⟨hlt, hτ.2.1, hτ.2.2, hρ⟩

/-- Merger point $(9/8, 7/4)$ and merged shock trajectory
$x(t) = \tfrac{3}{4} + \tfrac{18}{32t - 8}$ ($t = \tfrac{2x + 3}{8x - 6}$) for $t \ge 7/4$ in
Example 3 (`fig:twoDel`): $F(x, t) = G(x, t)$, $y_* = y^* = x + 2t$, $\tau^* = t - x / 2$
(with $\tau_* = t - x = 5/8$ at the triple junction $t = 7/4$ and $\tau_* = t - x / 2$ for
$t > 7/4$), and $\rho(\{x\}, t) = 4t - 1$. -/
theorem ex3_merger_point_and_curve {t : ℝ} (ht : 7 / 4 ≤ t) :
    let x : ℝ := 3 / 4 + 18 / (32 * t - 8)
    (t = 7 / 4 → x = 9 / 8) ∧
      t = (2 * x + 3) / (8 * x - 6) ∧
      initPotential ex3Rho0 ex3U0 x t = bdryPotential ex3Rhob ex3Ub x t ∧
      yMin ex3Rho0 ex3U0 x t = x + 2 * t ∧ yMax ex3Rho0 ex3U0 x t = x + 2 * t ∧
      tauMin ex3Rhob ex3Ub x t = (if t = 7 / 4 then t - x else t - x / 2) ∧
      tauMax ex3Rhob ex3Ub x t = t - x / 2 ∧
      densityMeasure ex3_admissible.1 ex3_admissible.2.1 ex3_admissible.2.2.1
        ex3_admissible.2.2.2.1 ex3_admissible.2.2.2.2.1 ex3_admissible.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.1 ex3_admissible.2.2.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.2.2.1 ex3_admissible.2.2.2.2.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (4 * t - 1) := by
  intro x
  have hadm := ex3_admissible
  have hden_pos : 0 < 32 * t - 8 := by linarith
  have hx_gt : 3 / 4 < x := by
    dsimp only [x]; linarith [div_pos (by norm_num : (0 : ℝ) < 18) hden_pos]
  have hx_le : x ≤ 9 / 8 := by
    dsimp only [x]
    have : 18 / (32 * t - 8) ≤ 3 / 8 := by rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
    linarith
  have ht_eq : t = (2 * x + 3) / (8 * x - 6) := by
    have hx6 : 8 * x - 6 ≠ 0 := by linarith
    rw [eq_div_iff hx6]; dsimp only [x]
    have hmul : (18 : ℝ) / (32 * t - 8) * (32 * t - 8) = 18 := div_mul_cancel₀ _ hden_pos.ne'
    have hden_eq : (32 * t - 8) * (8 * (3 / 4 + 18 / (32 * t - 8)) - 6) = 144 := by
      calc (32 * t - 8) * (8 * (3 / 4 + 18 / (32 * t - 8)) - 6)
          = 8 * ((32 * t - 8) * (18 / (32 * t - 8))) := by ring
        _ = 144 := by rw [mul_comm (32 * t - 8), hmul]; norm_num
    have h1 : t * (8 * (3 / 4 + 18 / (32 * t - 8)) - 6) * (32 * t - 8) = 144 * t := by
      calc t * (8 * (3 / 4 + 18 / (32 * t - 8)) - 6) * (32 * t - 8)
          = t * ((32 * t - 8) * (8 * (3 / 4 + 18 / (32 * t - 8)) - 6)) := by ring
        _ = 144 * t := by rw [hden_eq]; ring
    have h2 : (2 * (3 / 4 + 18 / (32 * t - 8)) + 3) * (32 * t - 8) = 144 * t := by
      calc (2 * (3 / 4 + 18 / (32 * t - 8)) + 3) * (32 * t - 8)
          = 9 / 2 * (32 * t - 8) + 2 * (18 / (32 * t - 8) * (32 * t - 8)) := by ring
        _ = 144 * t := by rw [hmul]; ring
    exact mul_right_cancel₀ hden_pos.ne' (h1.trans h2.symm)
  have h8xt : 8 * x * t - 6 * t - 2 * x - 3 = 0 := by
    have hmul := ht_eq
    rw [eq_div_iff (by linarith : 8 * x - 6 ≠ 0)] at hmul
    linarith
  have hsq : Real.sqrt (3 * t) ^ 2 = 3 * t := Real.sq_sqrt (by positivity)
  have hx_gt_sqrt : 2 * Real.sqrt (3 * t) < x + 2 * t := by
    have hpoly_pos : 0 < (2 * t - x) ^ 2 + 2 * x - 6 * t + 3 := by
      nlinarith [sq_nonneg (2 * t - x - 3 / 2)]
    have h12 : 12 * t < (x + 2 * t) ^ 2 := by nlinarith
    by_contra hle; push Not at hle
    have : (x + 2 * t) ^ 2 ≤ (2 * Real.sqrt (3 * t)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (by linarith [Real.sqrt_nonneg (3 * t)] : 0 ≤ x + 2 * t + 2 * Real.sqrt (3 * t))]
    linarith
  have heq : initPotential ex3Rho0 ex3U0 x t = bdryPotential ex3Rhob ex3Ub x t := by
    rw [ex3_initPotential (by linarith) (by linarith), ite_eq_left (by linarith : x ≤ t),
      ite_eq_right hx_gt_sqrt.not_ge,
      ex3_bdryPotential (by linarith) (by linarith), ite_eq_left (by linarith : x ≤ 3),
      ite_eq_right (by linarith : ¬ t ≤ x)]
    by_cases hteq : t = 7 / 4
    · subst hteq
      have hx98 : x = 9 / 8 := by dsimp only [x]; norm_num
      rw [hx98]; norm_num
    · have hbd_gt : 2 / 3 * x + 1 < t := by
        have ht_gt : 7 / 4 < t := lt_of_le_of_ne ht (Ne.symm hteq)
        linarith
      rw [ite_eq_right hbd_gt.not_ge]
      linarith
  have hy := initArgmin_eq_singleton_of_strict (ρ₀ := ex3Rho0) (u₀ := ex3U0) (x := x) (t := t)
    (by linarith : 0 ≤ x + 2 * t) fun y hy hne ↦ by
    rw [ex3_initPotentialFun (by linarith : 0 ≤ x + 2 * t),
      ite_eq_right (by linarith : ¬ x + 2 * t ≤ 2), ex3_initPotentialFun hy]
    split_ifs
    · have hF_neg : -((2 * t + x) ^ 2 - 12 * t) / 2 < 0 := by
        have hq : 12 * t < (2 * t + x) ^ 2 := by nlinarith [sq_nonneg (2 * t - x - 3 / 2)]
        linarith
      have hmin_ge : 0 ≤ y ^ 2 / 2 - (x - t) * y :=
        (quad_half_ge_on_Ici_of_le (a := x - t) (y₀ := 0) (by linarith) hy).trans_eq' (by ring)
      linarith
    · nlinarith [quad_half_lt_at_vertex (a := x + 2 * t) (y := y) hne]
  have hτ : tauMin ex3Rhob ex3Ub x t = (if t = 7 / 4 then t - x else t - x / 2) ∧
      tauMax ex3Rhob ex3Ub x t = t - x / 2 := by
    by_cases hteq : t = 7 / 4
    · have hx98 : x = 9 / 8 := by dsimp only [x]; rw [hteq]; norm_num
      have hpair := bdryArgmin_eq_pair_of_strict hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
        hadm.2.2.2.2.2.2.2.2.2.2 (x := x) (t := t) (by linarith : 0 ≤ x) (by linarith : 0 ≤ t - x)
        (by linarith : t - x ≤ t - x / 2)
        (by rw [ex3_bdryPotentialFun (by linarith), ex3_bdryPotentialFun (by linarith),
              ite_eq_left (by rw [hteq, hx98]; norm_num),
              ite_eq_right (by rw [hteq, hx98]; norm_num : ¬ t - x / 2 ≤ 1)]
            rw [hteq, hx98]; norm_num)
        (fun τ hτ h1 h2 ↦ by
          rw [ex3_bdryPotentialFun (by linarith),
            ite_eq_left (by rw [hteq, hx98]; norm_num), ex3_bdryPotentialFun hτ]
          split_ifs with hτ1
          · have hq := quad_half_lt_at_vertex (a := t - x) (y := τ) h1
            linarith
          · have hq := two_quad_lt_at_vertex (a := t - x / 2) (τ := τ) h2
            rw [hteq, hx98] at *; linarith)
      rw [ite_eq_left hteq]
      exact ⟨hpair.2.1, hpair.2.2⟩
    · have ht_gt : 7 / 4 < t := lt_of_le_of_ne ht (Ne.symm hteq)
      have hlt_x : 2 * x + 3 < 3 * t := by
        have hlim : 8 * x ≤ 9 := by linarith
        nlinarith [mul_pos (sub_pos.mpr ht_gt) (by norm_num : (0 : ℝ) < 12)]
      have hsing := bdryArgmin_eq_singleton_of_strict (ρ_b := ex3Rhob) (u_b := ex3Ub)
        (x := x) (t := t) (by linarith : 0 ≤ t - x / 2) fun τ hτ hne ↦ by
        rw [ex3_bdryPotentialFun (by linarith : 0 ≤ t - x / 2),
          ite_eq_right (by linarith : ¬ t - x / 2 ≤ 1), ex3_bdryPotentialFun hτ]
        split_ifs
        · have hG_lt : -((2 * t - x) ^ 2 + 2 * x - 6 * t + 3) / 2 < -(t - x) ^ 2 / 2 := by
            have hpos : 0 < (t - 1) * (3 * t - 2 * x - 3) :=
              mul_pos (by linarith : 0 < t - 1) (by linarith : 0 < 3 * t - 2 * x - 3)
            linarith
          have hmin_ge : -(t - x) ^ 2 / 2 ≤ τ ^ 2 / 2 - (t - x) * τ := by
            nlinarith [quad_half_ge_at_vertex (a := t - x) (y := τ)]
          linarith
        · have hq := two_quad_lt_at_vertex (a := t - x / 2) (τ := τ) hne
          linarith
      rw [ite_eq_right hteq]
      exact ⟨hsing.2.1, hsing.2.2⟩
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (4 * t - 1) := by
    rw [densityMeasure_singleton_of_eq hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      (by linarith) (by linarith) heq, hy.2.2, hτ.2,
      show (∫ η in (0 : ℝ)..x + 2 * t, ex3Rho0 η) = ∫ _ in (0 : ℝ)..x + 2 * t, (1 : ℝ) from rfl,
      integral_const_one, sub_zero,
      show (∫ η in (0 : ℝ)..t - x / 2, ex3Rhob η * ex3Ub η) =
        ∫ η in (0 : ℝ)..t - x / 2, if η ≤ 1 then (1 : ℝ) else 2 from
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex3Rhob, ex3Ub]; ring,
      integral_ite_le_zero (by norm_num) (by linarith : 0 ≤ t - x / 2),
      ite_eq_right (by linarith : ¬ t - x / 2 ≤ 1)]
    ring_nf
  exact ⟨fun ht74 ↦ by dsimp only [x]; rw [ht74]; norm_num, ht_eq, heq,
    hy.2.1, hy.2.2, hτ.1, hτ.2, hρ⟩

/-- Asymptotic limit of the merged shock trajectory in Example 3 (`fig:twoDel`, caption at line
1730): $x(t) = 3/4 + 18/(32t - 8) \to 3/4$ as $t \to +\infty$. -/
theorem ex3_merged_shock_tendsto_three_quarters :
    Tendsto (fun t : ℝ ↦ 3 / 4 + 18 / (32 * t - 8)) atTop (𝓝 (3 / 4)) := by
  have hden : Tendsto (fun t : ℝ ↦ 32 * t - 8) atTop atTop :=
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 32)).atTop_add (tendsto_const_nhds))
  have hdiv : Tendsto (fun t : ℝ ↦ (18 : ℝ) / (32 * t - 8)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using tendsto_const_nhds.add hdiv

/-- Boundary restoration in Example 3 (`fig:twoDel`): for every $t > 0$, $G(0, t) < F(0, t)$
and $\rho(\{0\}, t) = 0$; at $t \ne 1$, $u(0^+, t) = u_b(t)$ and
$\partial_x m(0^+, t) = 1$. -/
theorem ex3_smooth_velocity_and_bdry_trace {t : ℝ} (ht0 : 0 < t) :
    bdryPotential ex3Rhob ex3Ub 0 t < initPotential ex3Rho0 ex3U0 0 t ∧
      densityMeasure ex3_admissible.1 ex3_admissible.2.1 ex3_admissible.2.2.1
        ex3_admissible.2.2.2.1 ex3_admissible.2.2.2.2.1 ex3_admissible.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.1 ex3_admissible.2.2.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.2.2.1 ex3_admissible.2.2.2.2.2.2.2.2.2.1
        ex3_admissible.2.2.2.2.2.2.2.2.2.2 t {0} = 0 ∧
      (t ≠ 1 →
        Tendsto (fun x ↦ velocity ex3Rho0 ex3U0 ex3Rhob ex3Ub x t) (𝓝[>] 0) (𝓝 (ex3Ub t)) ∧
        Tendsto (fun x ↦ deriv (fun z ↦ massPotential ex3Rho0 ex3U0 ex3Rhob ex3Ub z t) x)
          (𝓝[>] 0) (𝓝 1)) := by
  have hadm := ex3_admissible
  have hlt0 : bdryPotential ex3Rhob ex3Ub 0 t < initPotential ex3Rho0 ex3U0 0 t := by
    rw [ex3_initPotential le_rfl ht0.le, ite_eq_left ht0.le,
      ex3_bdryPotential le_rfl ht0.le, ite_eq_left (by norm_num : (0 : ℝ) ≤ 3),
      ite_eq_right ht0.not_ge]
    have hF0 : (if (0 : ℝ) + 2 * t ≤ 2 * Real.sqrt (3 * t) then 0
        else -((2 * t + 0) ^ 2 - 12 * t) / 2) =
        if t ≤ 3 then 0 else -((2 * t) ^ 2 - 12 * t) / 2 := by
      have hsq : Real.sqrt (3 * t) ^ 2 = 3 * t := Real.sq_sqrt (by positivity)
      by_cases ht3 : t ≤ 3
      · have hle : 0 + 2 * t ≤ 2 * Real.sqrt (3 * t) := by
          by_contra hgt; push Not at hgt
          nlinarith [mul_pos (sub_pos.mpr hgt)
            (by linarith [Real.sqrt_nonneg (3 * t)] : 0 < 0 + 2 * t + 2 * Real.sqrt (3 * t)), hsq]
        rw [ite_eq_left hle, ite_eq_left ht3]
      · have hgt : ¬ 0 + 2 * t ≤ 2 * Real.sqrt (3 * t) := by
          intro hle
          have hsq_le : (2 * t) ^ 2 ≤ 12 * t := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hle)
              (by linarith [Real.sqrt_nonneg (3 * t)] : 0 ≤ 2 * Real.sqrt (3 * t) + 0 + 2 * t),
              hsq]
          nlinarith [not_le.mp ht3]
        rw [ite_eq_right hgt, ite_eq_right ht3]; ring_nf
    rw [hF0]
    by_cases ht1 : t ≤ 1
    · rw [ite_eq_left (by linarith : t ≤ 2 / 3 * (0 : ℝ) + 1), ite_eq_left (by linarith : t ≤ 3)]
      nlinarith [sq_pos_iff.mpr ht0.ne']
    · have ht1_gt : 1 < t := not_le.mp ht1
      rw [ite_eq_right (by linarith : ¬ t ≤ 2 / 3 * (0 : ℝ) + 1)]
      by_cases ht3 : t ≤ 3
      · rw [ite_eq_left ht3]
        have hpos : 0 < (2 * t) ^ 2 - 6 * t + 3 := by nlinarith [sq_nonneg (t - 3 / 2)]
        linarith
      · rw [ite_eq_right ht3]; linarith
  have hρ0 : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {0} = 0 :=
    densityMeasure_singleton_zero_of_bdry_lt hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 ht0.le hlt0
  refine ⟨hlt0, hρ0, fun hne ↦ ?_⟩
  have hu_lim : Tendsto (fun x ↦ velocity ex3Rho0 ex3U0 ex3Rhob ex3Ub x t) (𝓝[>] 0)
      (𝓝 (ex3Ub t)) := by
    have hd1 : HasDerivAt (fun τ ↦ ∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η)
        (ex3Rhob t * ex3Ub t) t := by
      rcases ne_iff_lt_or_gt.mp hne with htlt | htgt
      · have hcongr : (fun τ ↦ ∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η) =ᶠ[𝓝 t] id := by
          filter_upwards [Ioo_mem_nhds ht0 htlt] with τ hτ
          rw [show (∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η) =
              ∫ η in (0 : ℝ)..τ, if η ≤ 1 then (1 : ℝ) else 2 from
              intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex3Rhob, ex3Ub]; ring,
            integral_ite_le_zero (by norm_num) hτ.1.le, ite_eq_left hτ.2.le]
          dsimp only [id]; ring
        have hderiv := (hasDerivAt_id t).congr_of_eventuallyEq hcongr
        exact hderiv.congr_deriv (by
          dsimp only [ex3Rhob, ex3Ub]; rw [ite_eq_left htlt.le, mul_one])
      · have hd' : HasDerivAt (fun τ : ℝ ↦ 2 * τ - 1) 2 t :=
          (hasDerivAt_const_mul (2 : ℝ) (x := t)).sub_const 1
        have hcongr : (fun τ ↦ ∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η) =ᶠ[𝓝 t]
            fun τ ↦ 2 * τ - 1 := by
          filter_upwards [Ioi_mem_nhds htgt] with τ hτ
          have hτ0 : (0 : ℝ) ≤ τ := by have : (1 : ℝ) < τ := hτ; linarith
          rw [show (∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η) =
              ∫ η in (0 : ℝ)..τ, if η ≤ 1 then (1 : ℝ) else 2 from
              intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex3Rhob, ex3Ub]; ring,
            integral_ite_le_zero (by norm_num) hτ0, ite_eq_right (not_le_of_gt hτ)]
          ring
        exact (hd'.congr_of_eventuallyEq hcongr).congr_deriv (by
          dsimp only [ex3Rhob, ex3Ub]; rw [ite_eq_right (not_le_of_gt htgt)]; ring)
    have hd2 : HasDerivAt (fun τ ↦ ∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η ^ 2)
        (ex3Rhob t * ex3Ub t ^ 2) t := by
      rcases ne_iff_lt_or_gt.mp hne with htlt | htgt
      · have hcongr : (fun τ ↦ ∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η ^ 2) =ᶠ[𝓝 t] id := by
          filter_upwards [Ioo_mem_nhds ht0 htlt] with τ hτ
          rw [show (∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η ^ 2) =
              ∫ η in (0 : ℝ)..τ, if η ≤ 1 then (1 : ℝ) else 4 from
              intervalIntegral.integral_congr fun _ _ ↦ by
                dsimp only [ex3Rhob, ex3Ub]; split_ifs <;> ring,
            integral_ite_le_zero (by norm_num) hτ.1.le, ite_eq_left hτ.2.le]
          dsimp only [id]; ring
        exact ((hasDerivAt_id t).congr_of_eventuallyEq hcongr).congr_deriv (by
          dsimp only [ex3Rhob, ex3Ub]; rw [ite_eq_left htlt.le]; ring)
      · have hd' : HasDerivAt (fun τ : ℝ ↦ 4 * τ - 3) 4 t :=
          (hasDerivAt_const_mul (4 : ℝ) (x := t)).sub_const 3
        have hcongr : (fun τ ↦ ∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η ^ 2) =ᶠ[𝓝 t]
            fun τ ↦ 4 * τ - 3 := by
          filter_upwards [Ioi_mem_nhds htgt] with τ hτ
          have hτ0 : (0 : ℝ) ≤ τ := by have : (1 : ℝ) < τ := hτ; linarith
          rw [show (∫ η in (0 : ℝ)..τ, ex3Rhob η * ex3Ub η ^ 2) =
              ∫ η in (0 : ℝ)..τ, if η ≤ 1 then (1 : ℝ) else 4 from
              intervalIntegral.integral_congr fun _ _ ↦ by
                dsimp only [ex3Rhob, ex3Ub]; split_ifs <;> ring,
            integral_ite_le_zero (by norm_num) hτ0, ite_eq_right (not_le_of_gt hτ)]
          ring
        exact (hd'.congr_of_eventuallyEq hcongr).congr_deriv (by
          dsimp only [ex3Rhob, ex3Ub]; rw [ite_eq_right (not_le_of_gt htgt)]; ring)
    exact tendsto_velocity_nhdsGT_zero_of_hasDerivAt_bdry hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      ht0 hlt0 hd1 hd2
  have hρ_lim : Tendsto (fun x ↦ deriv (fun z ↦ massPotential ex3Rho0 ex3U0 ex3Rhob ex3Ub z t) x)
      (𝓝[>] 0) (𝓝 1) := by
    rcases ne_iff_lt_or_gt.mp hne with htlt | htgt
    · have hm_eq : ∀ᶠ z in 𝓝[>] 0,
          HasDerivAt (fun w ↦ massPotential ex3Rho0 ex3U0 ex3Rhob ex3Ub w t) 1 z := by
        have hδ : 0 < min (t / 2) ((1 - t) / 2) := by positivity
        filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
        have hd_loc : ∀ w ∈ Set.Ioo 0 (min (t / 2) ((1 - t) / 2)),
            massPotential ex3Rho0 ex3U0 ex3Rhob ex3Ub w t = w - t := fun w hw ↦ by
          have hw0 : 0 ≤ w := hw.1.le
          have hwt : w < t := hw.2.trans_le ((min_le_left _ _).trans (by linarith))
          have hwt1 : t - w ≤ 1 := by linarith [hw.1]
          have hlt_w : bdryPotential ex3Rhob ex3Ub w t < initPotential ex3Rho0 ex3U0 w t := by
            rw [ex3_bdryPotential hw0 ht0.le, ite_eq_left (by linarith : w ≤ 3),
              ite_eq_right hwt.not_ge, ite_eq_left (by linarith : t ≤ 2 / 3 * w + 1),
              ex3_initPotential hw0 ht0.le, ite_eq_left hwt.le]
            have hsq : Real.sqrt (3 * t) ^ 2 = 3 * t := Real.sq_sqrt (by positivity)
            split_ifs with hsqrt
            · nlinarith [sq_pos_iff.mpr (by linarith : t - w ≠ 0)]
            · exfalso
              have hw12 : w < 1 / 2 := hw.2.trans_le ((min_le_right _ _).trans (by linarith))
              have hsq_le : (w + 2 * t) ^ 2 ≤ 12 * t := by nlinarith
              have hgt := not_le.mp hsqrt
              nlinarith [mul_pos (sub_pos.mpr hgt)
                (by linarith [Real.sqrt_nonneg (3 * t)] : 0 < w + 2 * t + 2 * Real.sqrt (3 * t)),
                hsq]
          have hτ := bdryArgmin_eq_singleton_of_strict (ρ_b := ex3Rhob) (u_b := ex3Ub)
            (x := w) (t := t) (τ₀ := t - w) (by linarith) fun τ hτ hne' ↦ by
            rw [ex3_bdryPotentialFun (by linarith : 0 ≤ t - w), ite_eq_left hwt1,
              ex3_bdryPotentialFun hτ]
            split_ifs with hτ1
            · have hq := quad_half_lt_at_vertex (a := t - w) (y := τ) hne'
              linarith
            · have hq := two_quad_lt_on_Ici_of_le (a := t - w / 2) (τ₀ := 1)
                (by have := hw.1; linarith) (not_le.mp hτ1)
              have hq1 : -(t - w) ^ 2 / 2 < 1 / 2 + w - t := by
                have : (t - w - 1) ^ 2 > 0 := sq_pos_iff.mpr (by linarith)
                linarith
              linarith
          rw [massPotential_of_bdry_lt hw0 hlt_w, hτ.2.1,
            show (∫ η in (0 : ℝ)..t - w, ex3Rhob η * ex3Ub η) =
              ∫ η in (0 : ℝ)..t - w, if η ≤ 1 then (1 : ℝ) else 2 from
              intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex3Rhob, ex3Ub]; ring,
            integral_ite_le_zero (by norm_num) (by linarith : 0 ≤ t - w), ite_eq_left hwt1]
          ring
        have hd_id : HasDerivAt (fun w : ℝ ↦ w - t) 1 z := by
          have := (hasDerivAt_id z).sub_const t
          exact this.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq rfl)
        exact hd_id.congr_of_eventuallyEq
          ((Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2)) fun w hw ↦ hd_loc w hw)
      exact tendsto_const_nhds.congr' (hm_eq.mono fun z hz ↦ hz.deriv.symm)
    · have hm_eq : ∀ᶠ z in 𝓝[>] 0,
          HasDerivAt (fun w ↦ massPotential ex3Rho0 ex3U0 ex3Rhob ex3Ub w t) 1 z := by
        have hδ : 0 < min (1 / 2 : ℝ) (min (3 / 8 : ℝ) ((t - 1) / 2)) := by
          have : 0 < t - 1 := sub_pos.mpr htgt
          positivity
        filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
        have hd_loc : ∀ w ∈ Set.Ioo 0 (min (1 / 2 : ℝ) (min (3 / 8 : ℝ) ((t - 1) / 2))),
            massPotential ex3Rho0 ex3U0 ex3Rhob ex3Ub w t = w - (2 * t - 1) := fun w hw ↦ by
          have hw0 : 0 ≤ w := hw.1.le
          have hw38 : w < 3 / 8 := hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hw12 : w < 1 / 2 := hw.2.trans_le (min_le_left _ _)
          have hwt1 : w < (t - 1) / 2 :=
            hw.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          have htx : ¬ t ≤ w := by linarith
          have hbl : ¬ t ≤ 2 / 3 * w + 1 := by linarith
          have hlt_w : bdryPotential ex3Rhob ex3Ub w t < initPotential ex3Rho0 ex3U0 w t := by
            rw [ex3_bdryPotential hw0 ht0.le, ite_eq_left (by linarith : w ≤ 3),
              ite_eq_right htx, ite_eq_right hbl, ex3_initPotential hw0 ht0.le,
              ite_eq_left (by linarith : w ≤ t)]
            split_ifs with hsqrt
            · have hpos : 0 < (2 * t - w) ^ 2 + 2 * w - 6 * t + 3 := by
                nlinarith [sq_nonneg (t - 3 / 2)]
              linarith
            · have : 0 < (6 * t - 2 * w - 3) - 8 * w * t := by
                nlinarith [mul_pos (by linarith : 0 < 3 / 4 - w) (by linarith : 0 < 8 * t)]
              linarith
          have hw2_1 : 1 < t - w / 2 := by linarith
          have hτ := bdryArgmin_eq_singleton_of_strict (ρ_b := ex3Rhob) (u_b := ex3Ub)
            (x := w) (t := t) (τ₀ := t - w / 2) (by linarith) fun τ hτ hne' ↦ by
            rw [ex3_bdryPotentialFun (by linarith : 0 ≤ t - w / 2), ite_eq_right hw2_1.not_ge,
              ex3_bdryPotentialFun hτ]
            split_ifs with hτ1
            · have hq1 := quad_half_ge_at_vertex (a := t - w) (y := τ)
              have hfact : -((2 * t - w) ^ 2 + 2 * w - 6 * t + 3) / 2 < -(t - w) ^ 2 / 2 := by
                have : 0 < (t - 1) * (3 * t - 2 * w - 3) :=
                  mul_pos (sub_pos.mpr htgt) (by linarith)
                linarith
              linarith
            · have hq := two_quad_lt_at_vertex (a := t - w / 2) (τ := τ) hne'
              linarith
          rw [massPotential_of_bdry_lt hw0 hlt_w, hτ.2.1,
            show (∫ η in (0 : ℝ)..t - w / 2, ex3Rhob η * ex3Ub η) =
              ∫ η in (0 : ℝ)..t - w / 2, if η ≤ 1 then (1 : ℝ) else 2 from
              intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex3Rhob, ex3Ub]; ring,
            integral_ite_le_zero (by norm_num) (by linarith : 0 ≤ t - w / 2),
            ite_eq_right hw2_1.not_ge]
          ring
        have hd_id : HasDerivAt (fun w : ℝ ↦ w - (2 * t - 1)) 1 z := by
          have := (hasDerivAt_id z).sub_const (2 * t - 1)
          exact this.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq rfl)
        exact hd_id.congr_of_eventuallyEq
          ((Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2)) fun w hw ↦ hd_loc w hw)
      exact tendsto_const_nhds.congr' (hm_eq.mono fun z hz ↦ hz.deriv.symm)
  exact ⟨hu_lim, hρ_lim⟩

end Example3

end Papers.arxiv_2104_10537
