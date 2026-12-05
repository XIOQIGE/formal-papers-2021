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

public import Papers.arxiv_2104_10537.BoundaryTrace
public import Papers.arxiv_2104_10537.EqualPotentialSet
public import Papers.arxiv_2104_10537.MassConservation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Examples (`Section 6`)

This module formalizes all three explicit examples from Section 6 of `arXiv:2104.10537v1`
(`IBV_PGD_ArXiv18_04_21.tex`, lines 1478--1731) on canonical `Mathlib` and
`Papers.arxiv_2104_10537` carriers under standard Lean axioms:

1. **Example 1 (`\ref{fig:raref}`, lines 1479--1560)**: constant unit densities $\rho_0 \equiv 1$,
   $\rho_b \equiv 1$, boundary velocity $u_b \equiv 1$, and initial velocity jumping down at
   $y = 2$ from $2$ to $-2$. We verify all eleven standing admissibility hypotheses, exact formulas
   for $F$, $G$, $\mu$, the rarefaction fan on $t < x < \min(2t, -2t + 4\sqrt{t})$ ($0 < t < 16/9$),
   the three smooth regions, the three-segment shock trajectory ($x = 2$ on $(0, 1)$,
   $x = -2t + 4\sqrt{t}$ on $(1, 16/9)$, $x = -t / 2 + 8 / 3$ on $(16/9, 16/3)$) with Dirac masses
   $4t\,\delta$, $4\sqrt{t}\,\delta$, and $3t\,\delta$, and the boundary Dirac mass $3t\,\delta$
   ($m(0, t) = -t$) for $t > 16/3$.
2. **Example 2 (`\ref{bildInBd}`, lines 1562--1616, formalized in `ExampleStickyBoundary.lean`)**:
   sticky boundary Dirac mass departing $x = 0$ with nonzero speed $(\sqrt{3} - 1) / 2 > 0$ along
   $t = x + 4 + 2\sqrt{3}\sqrt{x + 1}$ ($0 \le x \le 2$), returning to $u(0^+, t) = 1$,
   $\partial_x m(0^+, t) = 1$ for $t > 4 + 2\sqrt{3}$, using an exact admissible realization with
   $\rho_0 \equiv 1$ and $u_0(y) = -2$ ($y \le 2$), $u_0(y) = 2$ ($y > 2$).
3. **Example 3 (`\ref{fig:twoDel}`, lines 1617--1731, formalized in `ExampleTwoDeltas.lean`)**:
   $\rho_0 \equiv 1$, $\rho_b \equiv 1$, $u_0(y) = 1$ ($y \le 2$) / $-2$ ($y > 2$), and
   $u_b(\eta) = 1$ ($\eta \le 1$) / $2$ ($\eta > 1$), producing $G(0, t) < F(0, t)$ for all $t > 0$,
   an initial shock along $t = -2x + 4$ ($3t\,\delta$) and a boundary shock along
   $t = \tfrac{2}{3}x + 1$ ($(t - 1)\,\delta$) merging at $(9/8, 7/4)$ into the shock curve
   $t = (2x + 3) / (8x - 6)$ ($x = 3/4 + 18 / (32t - 8)$) with Dirac mass $(4t - 1)\,\delta$
   converging to $x = 3/4$ as $t \to +\infty$.

## Main declarations

- Shared helpers: `admissible_piecewise_one`, `initPotentialFun_piecewise_one`,
  `bdryPotentialFun_piecewise_one`, `quad_half_ge_at_vertex`, `quad_half_lt_at_vertex`,
  `quad_half_ge_on_Ici_of_le`, `quad_half_lt_on_Ici_of_le`, `quad_half_ge_on_Iic_of_le`,
  `quad_half_lt_on_Iic_of_le`, `initArgmin_eq_singleton_of_strict`,
  `initArgmin_eq_pair_of_strict`, `bdryArgmin_eq_singleton_of_strict`,
  `bdryArgmin_eq_pair_of_strict`, `integral_const_one`, `integral_ite_le_zero`,
  `integral_ite_le_interval`, `bdryPotential_const_one`, `bdryMinimizers_const_one`.
- `ex1Rho0`, `ex1U0`, `ex1Rhob`, `ex1Ub`, `ex1_admissible`, `ex1_initPotential`,
  `ex1_bdryPotential`, `ex1_combinedPotential`, `ex1_rarefaction`, `ex1_smooth_regions`,
  `ex1_shock_seg1`, `ex1_shock_seg2`, `ex1_shock_seg3`, `ex1_boundary_dirac`.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Figure `` (lines 1479--1560): `ex1_*` declarations.
  - Figure `` (lines 1562--1616): formalized in `ExampleStickyBoundary.lean`.
  - Figure `` (lines 1617--1731): formalized in `ExampleTwoDeltas.lean`.

## Formalization Notes

- In Figure `\ref{fig:twoDel}` (`IBV_PGD_ArXiv18_04_21.tex`, `arXiv:2104.10537v1`), the upper-left
  TikZ label (line 1631) prints $-\tfrac{(2t+6)^2-12t}{2}$ instead of
  $-\tfrac{(2t+x)^2-12t}{2}$ (printed correctly at line 1687), and the merged shock labels at
  lines 1682, 1684, and 1713 print $t = \tfrac{3x+2}{8x-6}$ and $x = 3/4 + 17/(32t - 12)$ (at
  $t = 7/4$, $3/4 + 17/(56 - 12) = 25/22 \ne 9/8$) instead of $t = \tfrac{2x+3}{8x-6}$ and
  $x = 3/4 + 18/(32t - 8)$ (meeting $(9/8, 7/4)$). Note also the line 1562 remark on
  $\rho_0 = 0$ ($x > 2$) in Figure `\ref{bildInBd}` and the heuristic label $u = q/m = -2$
  at line 1604 on $\rho = 0$.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2104_10537

/-! ### 0. Shared Calculus and Piecewise-Quadratic Minimization Helpers -/

section ExampleHelpers

private lemma integral_affine_ex (a b c₁ c₀ : ℝ) :
    (∫ η in a..b, (c₁ * η + c₀)) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  have hderiv : ∀ η ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ c₁ / 2 * s ^ 2 + c₀ * s) (c₁ * η + c₀) η := fun η _ ↦ by
    have h := (((hasDerivAt_id η).mul (hasDerivAt_id η)).const_mul (c₁ / 2)).add
      ((hasDerivAt_id η).const_mul c₀)
    exact (h.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext s; simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun η : ℝ ↦ c₁ * η + c₀).intervalIntegrable a b)]
  ring

private lemma isBounded_const_Icc (c : ℝ) :
    ∀ R ≥ 0, Bornology.IsBounded ((fun _ : ℝ ↦ c) '' Set.Icc 0 R) := fun _ _ ↦
  isBounded_iff_forall_norm_le.mpr ⟨|c|, by rintro _ ⟨_, _, rfl⟩; simp [Real.norm_eq_abs]⟩

private lemma isBounded_const_Ici (c : ℝ) :
    Bornology.IsBounded ((fun _ : ℝ ↦ c) '' Set.Ici 0) :=
  isBounded_iff_forall_norm_le.mpr ⟨|c|, by rintro _ ⟨_, _, rfl⟩; simp [Real.norm_eq_abs]⟩

private lemma isBounded_ite_Ici (p : ℝ → Prop) [DecidablePred p] (a b : ℝ) :
    Bornology.IsBounded ((fun η ↦ if p η then a else b) '' Set.Ici 0) :=
  isBounded_iff_forall_norm_le.mpr ⟨max |a| |b|, by
    rintro _ ⟨_, _, rfl⟩; dsimp only; split_ifs <;> simp [Real.norm_eq_abs]⟩

/-- Admissibility helper for constant-density, two-valued piecewise-constant velocity data. -/
theorem admissible_piecewise_one {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
    (y₀ v₁ v₂ τ₀ w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hρ₀ : ρ₀ = fun _ ↦ 1) (hu₀ : u₀ = fun η ↦ if η ≤ y₀ then v₁ else v₂)
    (hρb : ρ_b = fun _ ↦ 1) (hub : u_b = fun η ↦ if η ≤ τ₀ then w₁ else w₂) :
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧
      (∀ t ≥ 0, 0 < ρ_b t) ∧ (∀ t ≥ 0, 0 < u_b t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) := by
  subst hρ₀ hu₀ hρb hub
  refine ⟨measurable_const, Measurable.ite measurableSet_Iic measurable_const measurable_const,
    fun _ _ ↦ zero_lt_one, isBounded_const_Icc 1, isBounded_ite_Ici _ v₁ v₂,
    measurable_const, Measurable.ite measurableSet_Iic measurable_const measurable_const,
    fun _ _ ↦ zero_lt_one, fun t _ ↦ by dsimp only; split_ifs <;> assumption,
    isBounded_const_Icc 1, isBounded_ite_Ici _ w₁ w₂⟩

/-- Piecewise-quadratic evaluation of `initPotentialFun` for $\rho_0 \equiv 1$ and two-valued
piecewise constant $u_0$. -/
theorem initPotentialFun_piecewise_one {ρ₀ u₀ : ℝ → ℝ} {y₀ v₁ v₂ x t y : ℝ}
    (hρ₀ : ρ₀ = fun _ ↦ 1) (hu₀ : u₀ = fun η ↦ if η ≤ y₀ then v₁ else v₂)
    (hy₀ : 0 ≤ y₀) (hy : 0 ≤ y) :
    initPotentialFun ρ₀ u₀ y x t =
      if y ≤ y₀ then y ^ 2 / 2 + (t * v₁ - x) * y
      else (y₀ ^ 2 / 2 + (t * v₁ - x) * y₀) +
        ((y ^ 2 - y₀ ^ 2) / 2 + (t * v₂ - x) * (y - y₀)) := by
  subst hρ₀ hu₀
  have hle : ∀ z ∈ Set.Icc (0 : ℝ) y₀,
      initPotentialFun (fun _ ↦ 1) (fun η ↦ if η ≤ y₀ then v₁ else v₂) z x t =
        z ^ 2 / 2 + (t * v₁ - x) * z := fun z hz ↦ by
    rw [initPotentialFun_apply, intervalIntegral.integral_of_le hz.1]
    have hcongr : (∫ η in Set.Ioc 0 z,
          (t * (if η ≤ y₀ then v₁ else v₂) + η - x) * (1 : ℝ)) =
        ∫ η in Set.Ioc 0 z, (1 * η + (t * v₁ - x)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ by
        rw [ite_eq_left (hη.2.trans hz.2)]; ring
    rw [hcongr, ← intervalIntegral.integral_of_le hz.1, integral_affine_ex]; ring
  split_ifs with hyy₀
  · exact hle y ⟨hy, hyy₀⟩
  · push Not at hyy₀
    have hsub := initPotentialFun_sub_eq_intervalIntegral
      (ρ₀ := fun _ ↦ 1) (u₀ := fun η ↦ if η ≤ y₀ then v₁ else v₂) measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const) (isBounded_const_Icc 1)
      (isBounded_ite_Ici _ v₁ v₂) hy₀ hy x t
    have hy₀_val := hle y₀ ⟨hy₀, le_rfl⟩
    have hcongr : (∫ η in y₀..y, (t * (if η ≤ y₀ then v₁ else v₂) + η - x) * (1 : ℝ)) =
        ∫ η in y₀..y, (1 * η + (t * v₂ - x)) := by
      rw [intervalIntegral.integral_of_le hyy₀.le, intervalIntegral.integral_of_le hyy₀.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      rw [ite_eq_right (not_le.mpr hη.1)]; ring
    rw [hcongr, integral_affine_ex] at hsub
    linarith

/-- Piecewise-quadratic evaluation of `bdryPotentialFun` for $\rho_b \equiv 1$ and two-valued
piecewise constant $u_b$. -/
theorem bdryPotentialFun_piecewise_one {ρ_b u_b : ℝ → ℝ} {τ₀ w₁ w₂ x t τ : ℝ}
    (hρb : ρ_b = fun _ ↦ 1) (hub : u_b = fun η ↦ if η ≤ τ₀ then w₁ else w₂)
    (hτ₀ : 0 ≤ τ₀) (hτ : 0 ≤ τ) :
    bdryPotentialFun ρ_b u_b τ x t =
      if τ ≤ τ₀ then w₁ ^ 2 * τ ^ 2 / 2 + (w₁ * x - w₁ ^ 2 * t) * τ
      else (w₁ ^ 2 * τ₀ ^ 2 / 2 + (w₁ * x - w₁ ^ 2 * t) * τ₀) +
        (w₂ ^ 2 * (τ ^ 2 - τ₀ ^ 2) / 2 + (w₂ * x - w₂ ^ 2 * t) * (τ - τ₀)) := by
  subst hρb hub
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) τ₀,
      bdryPotentialFun (fun _ ↦ 1) (fun η ↦ if η ≤ τ₀ then w₁ else w₂) s x t =
        w₁ ^ 2 * s ^ 2 / 2 + (w₁ * x - w₁ ^ 2 * t) * s := fun s hs ↦ by
    rw [bdryPotentialFun_apply, intervalIntegral.integral_of_le hs.1]
    have hcongr : (∫ η in Set.Ioc 0 s,
          (x - (if η ≤ τ₀ then w₁ else w₂) * (t - η)) * (1 : ℝ) *
            (if η ≤ τ₀ then w₁ else w₂)) =
        ∫ η in Set.Ioc 0 s, (w₁ ^ 2 * η + (w₁ * x - w₁ ^ 2 * t)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ by
        rw [ite_eq_left (hη.2.trans hs.2)]; ring
    rw [hcongr, ← intervalIntegral.integral_of_le hs.1, integral_affine_ex]; ring
  split_ifs with hττ₀
  · exact hle τ ⟨hτ, hττ₀⟩
  · push Not at hττ₀
    have hsub := bdryPotentialFun_sub_eq_intervalIntegral
      (ρ_b := fun _ ↦ 1) (u_b := fun η ↦ if η ≤ τ₀ then w₁ else w₂)
      measurable_const (Measurable.ite measurableSet_Iic measurable_const measurable_const)
      (isBounded_const_Icc 1) (isBounded_ite_Ici _ w₁ w₂) hτ₀ hτ x t
    have hτ₀_val := hle τ₀ ⟨hτ₀, le_rfl⟩
    have hcongr : (∫ η in τ₀..τ,
          (x - (if η ≤ τ₀ then w₁ else w₂) * (t - η)) * (1 : ℝ) *
            (if η ≤ τ₀ then w₁ else w₂)) =
        ∫ η in τ₀..τ, (w₂ ^ 2 * η + (w₂ * x - w₂ ^ 2 * t)) := by
      rw [intervalIntegral.integral_of_le hττ₀.le, intervalIntegral.integral_of_le hττ₀.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      rw [ite_eq_right (not_le.mpr hη.1)]; ring
    rw [hcongr, integral_affine_ex] at hsub
    linarith

/-- Helper bound `-(a ^ 2 / 2) ≤ y ^ 2 / 2 - a * y`. -/
theorem quad_half_ge_at_vertex {a y : ℝ} : -(a ^ 2 / 2) ≤ y ^ 2 / 2 - a * y := by
  nlinarith [sq_nonneg (y - a)]

/-- Strict helper bound `-(a ^ 2 / 2) < y ^ 2 / 2 - a * y` for `y ≠ a`. -/
theorem quad_half_lt_at_vertex {a y : ℝ} (hne : y ≠ a) :
    -(a ^ 2 / 2) < y ^ 2 / 2 - a * y := by
  have h : 0 < (y - a) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- Monotone helper bound for `a ≤ y₀ ≤ y`. -/
theorem quad_half_ge_on_Ici_of_le {a y₀ y : ℝ} (ha : a ≤ y₀) (hy : y₀ ≤ y) :
    y₀ ^ 2 / 2 - a * y₀ ≤ y ^ 2 / 2 - a * y := by
  have h : (y ^ 2 / 2 - a * y) - (y₀ ^ 2 / 2 - a * y₀) =
      (y - y₀) * ((y₀ - a) + (y - y₀) / 2) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ (y₀ - a) + (y - y₀) / 2)]

/-- Strict monotone helper bound for `a ≤ y₀ < y`. -/
theorem quad_half_lt_on_Ici_of_le {a y₀ y : ℝ} (ha : a ≤ y₀) (hy : y₀ < y) :
    y₀ ^ 2 / 2 - a * y₀ < y ^ 2 / 2 - a * y := by
  have h : (y ^ 2 / 2 - a * y) - (y₀ ^ 2 / 2 - a * y₀) =
      (y - y₀) * ((y₀ - a) + (y - y₀) / 2) := by ring
  nlinarith [mul_pos (sub_pos.mpr hy) (by linarith : 0 < (y₀ - a) + (y - y₀) / 2)]

/-- Monotone helper bound for `y ≤ y₀ ≤ a`. -/
theorem quad_half_ge_on_Iic_of_le {a y₀ y : ℝ} (ha : y₀ ≤ a) (hy : y ≤ y₀) :
    y₀ ^ 2 / 2 - a * y₀ ≤ y ^ 2 / 2 - a * y := by
  have h : (y ^ 2 / 2 - a * y) - (y₀ ^ 2 / 2 - a * y₀) =
      (y₀ - y) * ((a - y₀) + (y₀ - y) / 2) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ (a - y₀) + (y₀ - y) / 2)]

/-- Strict monotone helper bound for `y < y₀ ≤ a`. -/
theorem quad_half_lt_on_Iic_of_le {a y₀ y : ℝ} (ha : y₀ ≤ a) (hy : y < y₀) :
    y₀ ^ 2 / 2 - a * y₀ < y ^ 2 / 2 - a * y := by
  have h : (y ^ 2 / 2 - a * y) - (y₀ ^ 2 / 2 - a * y₀) =
      (y₀ - y) * ((a - y₀) + (y₀ - y) / 2) := by ring
  nlinarith [mul_pos (sub_pos.mpr hy) (by linarith : 0 < (a - y₀) + (y₀ - y) / 2)]

/-- Strict unique minimizer helper for `initPotential`, `yMin`, and `yMax`. -/
theorem initArgmin_eq_singleton_of_strict {ρ₀ u₀ : ℝ → ℝ} {x t y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (hstrict : ∀ y ≥ 0, y ≠ y₀ → initPotentialFun ρ₀ u₀ y₀ x t < initPotentialFun ρ₀ u₀ y x t) :
    initPotential ρ₀ u₀ x t = initPotentialFun ρ₀ u₀ y₀ x t ∧
      yMin ρ₀ u₀ x t = y₀ ∧ yMax ρ₀ u₀ x t = y₀ := by
  have hval : initPotential ρ₀ u₀ x t = initPotentialFun ρ₀ u₀ y₀ x t := by
    refine IsLeast.csInf_eq ⟨⟨y₀, hy₀, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    by_cases hne : y = y₀
    · subst hne; exact le_rfl
    · exact (hstrict y hy hne).le
  have harg : initArgmin ρ₀ u₀ x t = {y₀} := by
    ext y; simp only [mem_initArgmin_iff, Set.mem_singleton_iff, hval]
    refine ⟨fun ⟨hy, heq⟩ ↦ by_contra fun hne ↦ (hstrict y hy hne).ne' heq, ?_⟩
    rintro rfl; exact ⟨hy₀, rfl⟩
  exact ⟨hval, by rw [yMin_def, harg, csInf_singleton], by rw [yMax_def, harg, csSup_singleton]⟩

/-- Strict two-point minimizer helper for `initPotential`, `yMin`, and `yMax`. -/
theorem initArgmin_eq_pair_of_strict {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀) (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
    {x t y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₁₂ : y₁ ≤ y₂)
    (heq : initPotentialFun ρ₀ u₀ y₁ x t = initPotentialFun ρ₀ u₀ y₂ x t)
    (hstrict : ∀ y ≥ 0, y ≠ y₁ → y ≠ y₂ →
      initPotentialFun ρ₀ u₀ y₁ x t < initPotentialFun ρ₀ u₀ y x t) :
    initPotential ρ₀ u₀ x t = initPotentialFun ρ₀ u₀ y₁ x t ∧
      yMin ρ₀ u₀ x t = y₁ ∧ yMax ρ₀ u₀ x t = y₂ := by
  have hval : initPotential ρ₀ u₀ x t = initPotentialFun ρ₀ u₀ y₁ x t := by
    refine IsLeast.csInf_eq ⟨⟨y₁, hy₁, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    by_cases h1 : y = y₁
    · subst h1; exact le_rfl
    · by_cases h2 : y = y₂
      · subst h2; exact heq.le
      · exact (hstrict y hy h1 h2).le
  have hm₁ : y₁ ∈ initArgmin ρ₀ u₀ x t := ⟨hy₁, hval.symm⟩
  have hm₂ : y₂ ∈ initArgmin ρ₀ u₀ x t := ⟨hy₁.trans hy₁₂, heq.symm.trans hval.symm⟩
  have hsub : ∀ y ∈ initArgmin ρ₀ u₀ x t, y = y₁ ∨ y = y₂ := fun y ⟨hy0, hyeq⟩ ↦
    by_contra fun hnot ↦ by
      push Not at hnot; exact (hstrict y hy0 hnot.1 hnot.2).ne' (hyeq.trans hval)
  refine ⟨hval, le_antisymm (yMin_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hm₁) (le_csInf ⟨y₁, hm₁⟩ fun y hy ↦ by
        rcases hsub y hy with rfl | rfl <;> [exact le_rfl; exact hy₁₂]),
    le_antisymm (csSup_le ⟨y₁, hm₁⟩ fun y hy ↦ by
        rcases hsub y hy with rfl | rfl <;> [exact hy₁₂; exact le_rfl])
      (le_yMax_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hm₂)⟩

/-- Strict unique minimizer helper for `bdryPotential`, `tauMin`, and `tauMax`. -/
theorem bdryArgmin_eq_singleton_of_strict {ρ_b u_b : ℝ → ℝ} {x t τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hstrict : ∀ τ ≥ 0, τ ≠ τ₀ →
      bdryPotentialFun ρ_b u_b τ₀ x t < bdryPotentialFun ρ_b u_b τ x t) :
    bdryPotential ρ_b u_b x t = bdryPotentialFun ρ_b u_b τ₀ x t ∧
      tauMin ρ_b u_b x t = τ₀ ∧ tauMax ρ_b u_b x t = τ₀ := by
  have hval : bdryPotential ρ_b u_b x t = bdryPotentialFun ρ_b u_b τ₀ x t := by
    refine IsLeast.csInf_eq ⟨⟨τ₀, hτ₀, rfl⟩, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases hne : τ = τ₀
    · subst hne; exact le_rfl
    · exact (hstrict τ hτ hne).le
  have harg : bdryArgmin ρ_b u_b x t = {τ₀} := by
    ext τ; simp only [mem_bdryArgmin_iff, Set.mem_singleton_iff, hval]
    refine ⟨fun ⟨hτ, heq⟩ ↦ by_contra fun hne ↦ (hstrict τ hτ hne).ne' heq, ?_⟩
    rintro rfl; exact ⟨hτ₀, rfl⟩
  exact ⟨hval, by rw [tauMin_def, harg, csInf_singleton], by rw [tauMax_def, harg, csSup_singleton]⟩

/-- Strict two-point minimizer helper for `bdryPotential`, `tauMin`, and `tauMax`. -/
theorem bdryArgmin_eq_pair_of_strict {ρ_b u_b : ℝ → ℝ}
    (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
    (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
    (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
    (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
    {x t τ₁ τ₂ : ℝ} (hx : 0 ≤ x) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (heq : bdryPotentialFun ρ_b u_b τ₁ x t = bdryPotentialFun ρ_b u_b τ₂ x t)
    (hstrict : ∀ τ ≥ 0, τ ≠ τ₁ → τ ≠ τ₂ →
      bdryPotentialFun ρ_b u_b τ₁ x t < bdryPotentialFun ρ_b u_b τ x t) :
    bdryPotential ρ_b u_b x t = bdryPotentialFun ρ_b u_b τ₁ x t ∧
      tauMin ρ_b u_b x t = τ₁ ∧ tauMax ρ_b u_b x t = τ₂ := by
  have hval : bdryPotential ρ_b u_b x t = bdryPotentialFun ρ_b u_b τ₁ x t := by
    refine IsLeast.csInf_eq ⟨⟨τ₁, hτ₁, rfl⟩, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases h1 : τ = τ₁
    · subst h1; exact le_rfl
    · by_cases h2 : τ = τ₂
      · subst h2; exact heq.le
      · exact (hstrict τ hτ h1 h2).le
  have hm₁ : τ₁ ∈ bdryArgmin ρ_b u_b x t := ⟨hτ₁, hval.symm⟩
  have hm₂ : τ₂ ∈ bdryArgmin ρ_b u_b x t := ⟨hτ₁.trans hτ₁₂, heq.symm.trans hval.symm⟩
  have hsub : ∀ τ ∈ bdryArgmin ρ_b u_b x t, τ = τ₁ ∨ τ = τ₂ := fun τ ⟨hτ0, hτeq⟩ ↦
    by_contra fun hnot ↦ by
      push Not at hnot; exact (hstrict τ hτ0 hnot.1 hnot.2).ne' (hτeq.trans hval)
  refine ⟨hval, le_antisymm (tauMin_le_of_mem_bdryArgmin hm₁) (le_csInf ⟨τ₁, hm₁⟩ fun τ hτ ↦ by
        rcases hsub τ hτ with rfl | rfl <;> [exact le_rfl; exact hτ₁₂]),
    le_antisymm (csSup_le ⟨τ₁, hm₁⟩ fun τ hτ ↦ by
        rcases hsub τ hτ with rfl | rfl <;> [exact hτ₁₂; exact le_rfl])
      (le_tauMax_of_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hm₂)⟩

/-- Integral of constant `1` on `[a, b]`. -/
theorem integral_const_one (a b : ℝ) : (∫ _ in a..b, (1 : ℝ)) = b - a := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Integral of a two-step function from `0` to `y ≥ 0`. -/
theorem integral_ite_le_zero {y₀ v₁ v₂ y : ℝ} (hy₀ : 0 ≤ y₀) (hy : 0 ≤ y) :
    (∫ η in (0 : ℝ)..y, if η ≤ y₀ then v₁ else v₂) =
      if y ≤ y₀ then v₁ * y else v₁ * y₀ + v₂ * (y - y₀) := by
  split_ifs with hyy₀
  · rw [intervalIntegral.integral_of_le hy]
    have hcongr : (∫ η in Set.Ioc 0 y, if η ≤ y₀ then v₁ else v₂) =
        ∫ _ in Set.Ioc 0 y, v₁ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦
        ite_eq_left (hη.2.trans hyy₀)
    rw [hcongr, ← intervalIntegral.integral_of_le hy, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm]
  · push Not at hyy₀
    have hint : IntervalIntegrable (fun η ↦ if η ≤ y₀ then v₁ else v₂) volume 0 y := by
      refine (intervalIntegrable_const (c := max |v₁| |v₂|)).mono_fun'
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η ↦ ?_)
      simp only [Real.norm_eq_abs]; split_ifs <;> simp
    have h1 : (∫ η in (0 : ℝ)..y₀, if η ≤ y₀ then v₁ else v₂) = v₁ * y₀ := by
      rw [intervalIntegral.integral_of_le hy₀]
      have hcongr : (∫ η in Set.Ioc 0 y₀, if η ≤ y₀ then v₁ else v₂) =
          ∫ _ in Set.Ioc 0 y₀, v₁ :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ite_eq_left hη.2
      rw [hcongr, ← intervalIntegral.integral_of_le hy₀, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_comm]
    have h2 : (∫ η in y₀..y, if η ≤ y₀ then v₁ else v₂) = v₂ * (y - y₀) := by
      rw [intervalIntegral.integral_of_le hyy₀.le]
      have hcongr : (∫ η in Set.Ioc y₀ y, if η ≤ y₀ then v₁ else v₂) =
          ∫ _ in Set.Ioc y₀ y, v₂ :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦
          ite_eq_right (not_le.mpr hη.1)
      rw [hcongr, ← intervalIntegral.integral_of_le hyy₀.le, intervalIntegral.integral_const,
        smul_eq_mul, mul_comm]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hy₀, hyy₀.le⟩))))
      (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hy₀, hyy₀.le⟩))))
    linarith

/-- Integral of a two-step function over `[a, b]` with `0 ≤ a ≤ b`. -/
theorem integral_ite_le_interval {y₀ w₁ w₂ a b : ℝ} (hy₀ : 0 ≤ y₀) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    (∫ η in a..b, if η ≤ y₀ then w₁ else w₂) =
      (if b ≤ y₀ then w₁ * b else w₁ * y₀ + w₂ * (b - y₀)) -
        (if a ≤ y₀ then w₁ * a else w₁ * y₀ + w₂ * (a - y₀)) := by
  have hint : ∀ z ≥ 0, IntervalIntegrable (fun η ↦ if η ≤ y₀ then w₁ else w₂) volume 0 z :=
    fun _ _ ↦ (intervalIntegrable_const (c := max |w₁| |w₂|)).mono_fun'
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by simp only [Real.norm_eq_abs]; split_ifs <;> simp)
  rw [← intervalIntegral.integral_interval_sub_left (hint b (ha.trans hab)) (hint a ha),
    integral_ite_le_zero hy₀ (ha.trans hab), integral_ite_le_zero hy₀ ha]

private lemma bdryPotentialFun_const_one {ρ_b u_b : ℝ → ℝ}
    (hρb : ρ_b = fun _ ↦ 1) (hub : u_b = fun _ ↦ 1) {x t τ : ℝ} (hτ : 0 ≤ τ) :
    bdryPotentialFun ρ_b u_b τ x t = τ ^ 2 / 2 - (t - x) * τ := by
  subst hρb hub
  have h := bdryPotentialFun_piecewise_one (ρ_b := fun _ ↦ 1)
    (u_b := fun η ↦ if η ≤ (0 : ℝ) then 1 else 1) (x := x) (t := t) rfl rfl le_rfl hτ
  have heq : (fun η : ℝ ↦ if η ≤ (0 : ℝ) then (1 : ℝ) else 1) = fun _ ↦ 1 := by
    ext η; split_ifs <;> rfl
  rw [heq] at h; rw [h]; split_ifs <;> ring

/-- Exact `bdryPotential` for constant unit boundary data $\rho_b \equiv 1$, $u_b \equiv 1$. -/
theorem bdryPotential_const_one {ρ_b u_b : ℝ → ℝ}
    (hρb : ρ_b = fun _ ↦ 1) (hub : u_b = fun _ ↦ 1) {x t : ℝ} (hx : 0 ≤ x) :
    bdryPotential ρ_b u_b x t = if x ≤ t then -(t - x) ^ 2 / 2 else 0 := by
  subst hρb hub
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
  · split_ifs with hxt
    · refine (bdryPotential_le measurable_const measurable_const (fun _ _ ↦ zero_lt_one)
        (fun _ _ ↦ zero_lt_one) (isBounded_const_Icc 1) (isBounded_const_Ici 1) hx
        (by linarith : 0 ≤ t - x) t).trans_eq ?_
      rw [bdryPotentialFun_const_one rfl rfl (by linarith : 0 ≤ t - x)]; ring
    · exact bdryPotential_nonpos measurable_const measurable_const (fun _ _ ↦ zero_lt_one)
        (fun _ _ ↦ zero_lt_one) (isBounded_const_Icc 1) (isBounded_const_Ici 1) hx t
  · rintro _ ⟨τ, hτ, rfl⟩
    dsimp only
    rw [bdryPotentialFun_const_one rfl rfl hτ]
    split_ifs with hxt
    · nlinarith [quad_half_ge_at_vertex (a := t - x) (y := τ)]
    · exact (quad_half_ge_on_Ici_of_le (a := t - x) (y₀ := 0) (by linarith) hτ).trans_eq'
        (by ring)

/-- Exact `tauMin` and `tauMax` for constant unit boundary data $\rho_b \equiv 1$, $u_b \equiv 1$.
-/
theorem bdryMinimizers_const_one {ρ_b u_b : ℝ → ℝ}
    (hρb : ρ_b = fun _ ↦ 1) (hub : u_b = fun _ ↦ 1) {x t : ℝ} :
    (x ≤ t → tauMin ρ_b u_b x t = t - x ∧ tauMax ρ_b u_b x t = t - x) ∧
    (t < x → tauMin ρ_b u_b x t = 0 ∧ tauMax ρ_b u_b x t = 0) := by
  subst hρb hub
  refine ⟨fun hxt ↦ (bdryArgmin_eq_singleton_of_strict (by linarith : 0 ≤ t - x) fun τ hτ hne ↦ ?_
      ).2,
    fun htx ↦ (bdryArgmin_eq_singleton_of_strict le_rfl fun τ hτ hne ↦ ?_).2⟩
  · rw [bdryPotentialFun_const_one rfl rfl (by linarith : 0 ≤ t - x),
      bdryPotentialFun_const_one rfl rfl hτ]
    have hq := quad_half_lt_at_vertex (a := t - x) (y := τ) hne
    linarith
  · rw [bdryPotentialFun_const_one rfl rfl le_rfl, bdryPotentialFun_const_one rfl rfl hτ]
    exact (quad_half_lt_on_Ici_of_le (a := t - x) (y₀ := 0) (by linarith)
      (lt_of_le_of_ne hτ hne.symm)).trans_eq' (by ring)

end ExampleHelpers

/-! ### 1. Example 1 (`\ref{fig:raref}`, lines 1479--1560) -/

section Example1

/-- Initial density $\rho_0 \equiv 1$ for Example 1 (`fig:raref`). -/
def ex1Rho0 (_ : ℝ) : ℝ := 1

/-- Initial velocity $u_0(y) = 2$ for $y \le 2$ and $-2$ for $y > 2$ in Example 1 (`fig:raref`).
-/
noncomputable def ex1U0 (y : ℝ) : ℝ := if y ≤ 2 then 2 else -2

/-- Boundary density $\rho_b \equiv 1$ for Example 1 (`fig:raref`). -/
def ex1Rhob (_ : ℝ) : ℝ := 1

/-- Boundary velocity $u_b \equiv 1$ for Example 1 (`fig:raref`). -/
def ex1Ub (_ : ℝ) : ℝ := 1

/-- All eleven standing initial and boundary data hypotheses hold for Example 1. -/
theorem ex1_admissible :
    Measurable ex1Rho0 ∧ Measurable ex1U0 ∧ (∀ x ≥ 0, 0 < ex1Rho0 x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ex1Rho0 '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (ex1U0 '' Set.Ici 0) ∧
      Measurable ex1Rhob ∧ Measurable ex1Ub ∧
      (∀ t ≥ 0, 0 < ex1Rhob t) ∧ (∀ t ≥ 0, 0 < ex1Ub t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ex1Rhob '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (ex1Ub '' Set.Ici 0) := by
  have hub : ex1Ub = fun η ↦ if η ≤ (0 : ℝ) then 1 else 1 := funext fun η ↦ by
    dsimp only [ex1Ub]; split_ifs <;> rfl
  exact admissible_piecewise_one 2 2 (-2) 0 1 1 zero_lt_one zero_lt_one rfl rfl rfl hub

private lemma ex1_initPotentialFun {x t y : ℝ} (hy : 0 ≤ y) :
    initPotentialFun ex1Rho0 ex1U0 y x t =
      if y ≤ 2 then y ^ 2 / 2 - (x - 2 * t) * y else y ^ 2 / 2 - (x + 2 * t) * y + 8 * t := by
  have h := initPotentialFun_piecewise_one (ρ₀ := ex1Rho0) (u₀ := ex1U0)
    (y₀ := 2) (v₁ := 2) (v₂ := -2) (x := x) (t := t) rfl rfl (by norm_num) hy
  rw [h]; split_ifs <;> ring

private lemma ex1_init_piecewise_min {x t y : ℝ} (hy : 0 ≤ y) :
    min (if x ≤ 2 * t then 0
         else if x ≤ 2 * t + 2 then -(2 * t - x) ^ 2 / 2
         else 2 + 4 * t - 2 * x)
        (if x + 2 * t ≤ 2 then 2 + 4 * t - 2 * x else -(2 * t + x) ^ 2 / 2 + 8 * t) ≤
      initPotentialFun ex1Rho0 ex1U0 y x t := by
  rw [ex1_initPotentialFun hy]
  by_cases hy2 : y ≤ 2
  · rw [ite_eq_left hy2]; refine (min_le_left _ _).trans ?_; split_ifs
    · exact (quad_half_ge_on_Ici_of_le (a := x - 2 * t) (y₀ := 0) (by linarith) hy).trans_eq'
        (by ring)
    · nlinarith [quad_half_ge_at_vertex (a := x - 2 * t) (y := y)]
    · nlinarith [quad_half_ge_on_Iic_of_le (a := x - 2 * t) (y₀ := 2) (by linarith) hy2]
  · rw [ite_eq_right hy2]; refine (min_le_right _ _).trans ?_; split_ifs
    · nlinarith [quad_half_ge_on_Ici_of_le (a := x + 2 * t) (y₀ := 2) (by linarith)
        (not_le.mp hy2).le]
    · nlinarith [quad_half_ge_at_vertex (a := x + 2 * t) (y := y)]

/-- Exact minimum initial potential $F(x, t)$ in Example 1 (`fig:raref`) for $t > 0$. -/
theorem ex1_initPotential {x t : ℝ} (ht : 0 < t) :
    initPotential ex1Rho0 ex1U0 x t =
      if t ≤ 1 then
        if x ≤ 2 * t then 0 else if x ≤ 2 then -(2 * t - x) ^ 2 / 2
        else -(2 * t + x) ^ 2 / 2 + 8 * t
      else
        if x ≤ -2 * t + 4 * Real.sqrt t then 0 else -(2 * t + x) ^ 2 / 2 + 8 * t := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hadm := ex1_admissible
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
  · split_ifs
    · exact (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1 le_rfl
        x t).trans_eq (initPotentialFun_zero _ _ _ _)
    · refine (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        (by linarith : 0 ≤ x - 2 * t) x t).trans_eq ?_
      rw [ex1_initPotentialFun (by linarith : 0 ≤ x - 2 * t), ite_eq_left (by linarith)]; ring
    · refine (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        (by linarith : 0 ≤ x + 2 * t) x t).trans_eq ?_
      rw [ex1_initPotentialFun (by linarith : 0 ≤ x + 2 * t),
        ite_eq_right (by linarith : ¬ x + 2 * t ≤ 2)]; ring
    · exact (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1 le_rfl
        x t).trans_eq (initPotentialFun_zero _ _ _ _)
    · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      refine (initPotential_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
        (by nlinarith [sq_nonneg (Real.sqrt t - 1), hsq] : 0 ≤ x + 2 * t) x t).trans_eq ?_
      rw [ex1_initPotentialFun (by nlinarith [sq_nonneg (Real.sqrt t - 1), hsq] : 0 ≤ x + 2 * t),
        ite_eq_right (by nlinarith [sq_nonneg (Real.sqrt t - 1), hsq] : ¬ x + 2 * t ≤ 2)]; ring
  · rintro _ ⟨y, hy, rfl⟩
    refine le_trans ?_ (ex1_init_piecewise_min hy)
    by_cases ht1 : t ≤ 1
    · rw [ite_eq_left ht1]
      by_cases hxt : x ≤ 2 * t
      · rw [ite_eq_left hxt, ite_eq_left hxt]
        split_ifs
        · exact le_min le_rfl (by linarith)
        · exact le_min le_rfl (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)])
      · rw [ite_eq_right hxt, ite_eq_right hxt]
        by_cases hx2 : x ≤ 2
        · rw [ite_eq_left hx2]; split_ifs
          · exact le_min le_rfl (by nlinarith [sq_nonneg (x - 2 * t - 2)])
          · exact le_min le_rfl (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hx2)])
          · exact le_min (by nlinarith [sq_nonneg (x - 2 * t - 2)])
              (by nlinarith [sq_nonneg (x - 2 * t - 2)])
          · exact le_min (by nlinarith [sq_nonneg (x - 2 * t - 2)])
              (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hx2)])
        · rw [ite_eq_right hx2]; split_ifs <;> try (exfalso; linarith)
          · exact le_min (by nlinarith [mul_nonneg ht.le (by linarith : 0 ≤ x - 2)]) le_rfl
          · exact le_min (by nlinarith [sq_nonneg (x + 2 * t - 2)]) le_rfl
    · rw [ite_eq_right ht1]
      have hsqrt1 : 1 < Real.sqrt t := by
        nlinarith [sq_nonneg (Real.sqrt t - 1), hsq, ht1, Real.sqrt_pos.mpr ht]
      have h4sqrt : 4 * Real.sqrt t < 4 * t := by nlinarith [sq_nonneg (Real.sqrt t - 1), hsq]
      by_cases hsqrt : x ≤ -2 * t + 4 * Real.sqrt t
      · rw [ite_eq_left hsqrt, ite_eq_left (by linarith : x ≤ 2 * t)]; split_ifs
        · exact le_min le_rfl (by linarith)
        · have hbound : (2 * t + x) ^ 2 ≤ (4 * Real.sqrt t) ^ 2 :=
            sq_le_sq' (by linarith) (by linarith)
          exact le_min le_rfl (by nlinarith [hsq])
      · rw [ite_eq_right hsqrt, ite_eq_right (by linarith : ¬ x + 2 * t ≤ 2)]
        have hbound : (4 * Real.sqrt t) ^ 2 ≤ (2 * t + x) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        refine le_min ?_ le_rfl
        split_ifs
        · nlinarith [hsq]
        · nlinarith [mul_nonneg ht.le (by linarith : 0 ≤ x - 2)]
        · nlinarith [sq_nonneg (x + 2 * t - 2)]

/-- Exact minimum boundary potential $G(x, t)$ in Example 1 (`fig:raref`) for $x \ge 0$. -/
theorem ex1_bdryPotential {x t : ℝ} (hx : 0 ≤ x) :
    bdryPotential ex1Rhob ex1Ub x t = if x ≤ t then -(t - x) ^ 2 / 2 else 0 :=
  bdryPotential_const_one rfl rfl hx

/-- Exact combined potential $\mu(x, t) = \min(F(x, t), G(x, t))$ across all regions of
Example 1 (`fig:raref`, left panel) for $x \ge 0$, $t > 0$. -/
theorem ex1_combinedPotential {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    combinedPotential ex1Rho0 ex1U0 ex1Rhob ex1Ub x t =
      if t ≤ 1 then
        if x ≤ t then -(t - x) ^ 2 / 2
        else if x ≤ 2 * t then 0
        else if x ≤ 2 then -(2 * t - x) ^ 2 / 2 else -(2 * t + x) ^ 2 / 2 + 8 * t
      else if t ≤ 16 / 9 then
        if x ≤ t then -(t - x) ^ 2 / 2
        else if x ≤ -2 * t + 4 * Real.sqrt t then 0 else -(2 * t + x) ^ 2 / 2 + 8 * t
      else if t ≤ 16 / 3 then
        if x ≤ -t / 2 + 8 / 3 then -(t - x) ^ 2 / 2 else -(2 * t + x) ^ 2 / 2 + 8 * t
      else -(2 * t + x) ^ 2 / 2 + 8 * t := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [combinedPotential_apply, ex1_initPotential ht, ex1_bdryPotential hx]
  by_cases ht1 : t ≤ 1
  · rw [ite_eq_left ht1, ite_eq_left ht1]
    by_cases hxt : x ≤ t
    · rw [ite_eq_left hxt, ite_eq_left (by linarith : x ≤ 2 * t), ite_eq_left hxt]
      exact min_eq_right (by nlinarith [sq_nonneg (t - x)])
    · rw [ite_eq_right hxt, ite_eq_right hxt]
      split_ifs with hx2t hx2
      · exact min_self 0
      · exact min_eq_left (by nlinarith [sq_nonneg (2 * t - x)])
      · have h0 : 0 ≤ x - 2 := by linarith
        exact min_eq_left (by nlinarith [sq_nonneg (x + 2 * t - 2), mul_nonneg ht.le h0])
  · rw [ite_eq_right ht1, ite_eq_right ht1]
    have hsqrt1 : 1 < Real.sqrt t := by
      nlinarith [sq_nonneg (Real.sqrt t - 1), hsq, ht1, Real.sqrt_pos.mpr ht]
    by_cases ht16 : t ≤ 16 / 9
    · rw [ite_eq_left ht16]
      have h43 : Real.sqrt t ≤ 4 / 3 := by nlinarith [sq_nonneg (Real.sqrt t + 4 / 3), hsq]
      have h_ord : t ≤ -2 * t + 4 * Real.sqrt t := by
        nlinarith [sq_nonneg (3 * Real.sqrt t - 4), hsq]
      by_cases hxt : x ≤ t
      · rw [ite_eq_left hxt, ite_eq_left (hxt.trans h_ord), ite_eq_left hxt]
        exact min_eq_right (by nlinarith [sq_nonneg (t - x)])
      · rw [ite_eq_right hxt, ite_eq_right hxt]
        split_ifs with hsqrt
        · exact min_self 0
        · have hbound : (4 * Real.sqrt t) ^ 2 ≤ (2 * t + x) ^ 2 :=
            sq_le_sq' (by linarith) (by linarith)
          exact min_eq_left (by nlinarith [hsq])
    · rw [ite_eq_right ht16]
      have h43 : 4 / 3 < Real.sqrt t := by
        nlinarith [sq_nonneg (Real.sqrt t - 4 / 3), hsq, ht16, Real.sqrt_pos.mpr ht]
      have h_ord : -2 * t + 4 * Real.sqrt t < t := by
        nlinarith [sq_nonneg (3 * Real.sqrt t - 4), hsq]
      have h_ord2 : -2 * t + 4 * Real.sqrt t < -t / 2 + 8 / 3 := by
        nlinarith [sq_nonneg (3 * Real.sqrt t - 4), hsq]
      have hd : (-(t - x) ^ 2 / 2) - (-(2 * t + x) ^ 2 / 2 + 8 * t) =
          3 * t * (t / 2 + x - 8 / 3) := by ring
      by_cases ht53 : t ≤ 16 / 3
      · rw [ite_eq_left ht53]
        by_cases hline : x ≤ -t / 2 + 8 / 3
        · rw [ite_eq_left hline, ite_eq_left (by linarith : x ≤ t)]
          split_ifs
          · exact min_eq_right (by nlinarith [sq_nonneg (t - x)])
          · exact min_eq_right
              (by linarith [mul_nonneg ht.le (by linarith : 0 ≤ -t / 2 + 8 / 3 - x)])
        · rw [ite_eq_right hline, ite_eq_right (by linarith : ¬ x ≤ -2 * t + 4 * Real.sqrt t)]
          split_ifs
          · exact min_eq_left
              (by linarith [mul_nonneg ht.le (by linarith : 0 ≤ x - (-t / 2 + 8 / 3))])
          · have hbound : (4 * Real.sqrt t) ^ 2 ≤ (2 * t + x) ^ 2 :=
              sq_le_sq' (by linarith) (by linarith)
            exact min_eq_left (by nlinarith [hsq])
      · rw [ite_eq_right ht53]
        have h2 : 2 < Real.sqrt t := by
          nlinarith [sq_nonneg (Real.sqrt t - 2), hsq, ht53, Real.sqrt_pos.mpr ht]
        rw [ite_eq_right (by nlinarith [hsq] : ¬ x ≤ -2 * t + 4 * Real.sqrt t)]
        split_ifs
        · exact min_eq_left (by linarith [mul_nonneg ht.le (by linarith : 0 ≤ x + t / 2 - 8 / 3)])
        · have hbound : (4 * Real.sqrt t) ^ 2 ≤ (2 * t + x) ^ 2 :=
            sq_le_sq' (by linarith) (by linarith)
          exact min_eq_left (by nlinarith [hsq])

/-- In Example 1 (`fig:raref`), on the rarefaction fan $t < x < \min(2t, -2t + 4\sqrt{t})$ for
$0 < t < 16/9$, both potentials vanish ($x \in I(t)$), $y_* = y^* = \tau_* = \tau^* = 0$,
$m(x, t) = 0$, $u(x, t) = x / t$, and the density measure assigns zero mass to $\{x\}$. -/
theorem ex1_rarefaction {x t : ℝ} (ht : 0 < t) (ht16 : t < 16 / 9) (hxt : t < x)
    (hx_hi : if t ≤ 1 then x < 2 * t else x < -2 * t + 4 * Real.sqrt t) :
    x ∈ equalPotentialSet ex1Rho0 ex1U0 ex1Rhob ex1Ub t ∧
      initPotential ex1Rho0 ex1U0 x t = 0 ∧ bdryPotential ex1Rhob ex1Ub x t = 0 ∧
      yMin ex1Rho0 ex1U0 x t = 0 ∧ yMax ex1Rho0 ex1U0 x t = 0 ∧
      tauMin ex1Rhob ex1Ub x t = 0 ∧ tauMax ex1Rhob ex1Ub x t = 0 ∧
      massPotential ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = 0 ∧
      velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = x / t ∧
      densityMeasure ex1_admissible.1 ex1_admissible.2.1 ex1_admissible.2.2.1
        ex1_admissible.2.2.2.1 ex1_admissible.2.2.2.2.1 ex1_admissible.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.2.2 t {x} = 0 := by
  have hadm := ex1_admissible
  have hx0 : 0 ≤ x := ht.le.trans hxt.le
  have hF0 : initPotential ex1Rho0 ex1U0 x t = 0 := by
    rw [ex1_initPotential ht]
    split_ifs at hx_hi with ht1 <;> [rw [ite_eq_left ht1, ite_eq_left hx_hi.le];
      rw [ite_eq_right ht1, ite_eq_left hx_hi.le]]
  have hG0 : bdryPotential ex1Rhob ex1Ub x t = 0 := by
    rw [ex1_bdryPotential hx0, ite_eq_right hxt.not_ge]
  have hy_eq : yMin ex1Rho0 ex1U0 x t = 0 ∧ yMax ex1Rho0 ex1U0 x t = 0 :=
    (initArgmin_eq_singleton_of_strict le_rfl fun y hy hne ↦ by
      rw [initPotentialFun_zero, ex1_initPotentialFun hy]
      have hy_pos : 0 < y := lt_of_le_of_ne hy hne.symm
      by_cases ht1 : t ≤ 1
      · rw [ite_eq_left ht1] at hx_hi
        split_ifs
        · exact (quad_half_lt_on_Ici_of_le (a := x - 2 * t) (y₀ := 0) (by linarith)
            hy_pos).trans_eq' (by ring)
        · have h1 : (2 * t + x) ^ 2 < 16 * t := by nlinarith
          nlinarith [sq_nonneg (y - (x + 2 * t))]
      · rw [ite_eq_right ht1] at hx_hi
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hsqrt1 : 1 < Real.sqrt t := by
          nlinarith [sq_nonneg (Real.sqrt t - 1), hsq, ht1, Real.sqrt_pos.mpr ht]
        have hx2t : x < 2 * t := by nlinarith [sq_nonneg (Real.sqrt t - 1), hsq]
        split_ifs
        · exact (quad_half_lt_on_Ici_of_le (a := x - 2 * t) (y₀ := 0) (by linarith)
            hy_pos).trans_eq' (by ring)
        · have hbound : (2 * t + x) ^ 2 < (4 * Real.sqrt t) ^ 2 := by
            nlinarith [mul_pos (sub_pos.mpr hx_hi)
              (by linarith [Real.sqrt_pos.mpr ht] : 0 < 2 * t + x + 4 * Real.sqrt t)]
          nlinarith [sq_nonneg (y - (x + 2 * t)), hsq]).2
  have hτ_eq := (bdryMinimizers_const_one (ρ_b := ex1Rhob) (u_b := ex1Ub) rfl rfl).2 hxt
  have hm0 : massPotential ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = 0 := by
    rw [massPotential_of_pos_of_le (ht.trans hxt) (by rw [hF0, hG0]), hy_eq.1]; simp
  have hu : velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = x / t :=
    velocity_of_eq_of_zero (ht.trans hxt).ne' (hF0.trans hG0.symm) hy_eq.2 hτ_eq.2
  have hρ0 : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} = 0 := by
    rw [densityMeasure_singleton_of_eq hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      (ht.trans hxt) ht.le (hF0.trans hG0.symm), hy_eq.2, hτ_eq.2]; simp
  exact ⟨mem_equalPotentialSet_iff.mpr ⟨hx0, hF0.trans hG0.symm⟩,
    hF0, hG0, hy_eq.1, hy_eq.2, hτ_eq.1, hτ_eq.2, hm0, hu, hρ0⟩

/-- In Example 1 (`fig:raref`), the three smooth regions carry exact linear mass potentials and
constant velocities: (1) $m = x - t$, $u = 1$; (2) $m = x - 2t$, $u = 2$; (3) $m = x + 2t$,
$u = -2$. -/
theorem ex1_smooth_regions {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ((x < t ∧ x < -t / 2 + 8 / 3) →
      bdryPotential ex1Rhob ex1Ub x t < initPotential ex1Rho0 ex1U0 x t ∧
      massPotential ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = x - t ∧
      velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = 1) ∧
    ((t < 1 ∧ 2 * t < x ∧ x < 2) →
      initPotential ex1Rho0 ex1U0 x t < bdryPotential ex1Rhob ex1Ub x t ∧
      massPotential ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = x - 2 * t ∧
      velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = 2) ∧
    (((if t ≤ 1 then 2 else if t ≤ 16 / 9 then -2 * t + 4 * Real.sqrt t
       else if t ≤ 16 / 3 then -t / 2 + 8 / 3 else 0) < x) →
      initPotential ex1Rho0 ex1U0 x t < bdryPotential ex1Rhob ex1Ub x t ∧
      massPotential ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = x + 2 * t ∧
      velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = -2) := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  refine ⟨fun ⟨hxt, hline⟩ ↦ ?_, fun ⟨ht1, hx2t, hx2⟩ ↦ ?_, fun hright ↦ ?_⟩
  · have hlt : bdryPotential ex1Rhob ex1Ub x t < initPotential ex1Rho0 ex1U0 x t := by
      rw [ex1_bdryPotential hx.le, ite_eq_left hxt.le, ex1_initPotential ht]
      by_cases ht1 : t ≤ 1
      · rw [ite_eq_left ht1, ite_eq_left (by linarith : x ≤ 2 * t)]
        nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hxt.ne)]
      · rw [ite_eq_right ht1]; split_ifs
        · nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hxt.ne)]
        · have hd : (-(2 * t + x) ^ 2 / 2 + 8 * t) - (-(t - x) ^ 2 / 2) =
              3 * t * (-t / 2 + 8 / 3 - x) := by ring
          nlinarith [mul_pos ht (sub_pos.mpr hline)]
    have hτ := (bdryMinimizers_const_one (ρ_b := ex1Rhob) (u_b := ex1Ub) rfl rfl).1 hxt.le
    refine ⟨hlt, ?_, ?_⟩
    · rw [massPotential_of_bdry_lt hx.le hlt, hτ.1,
        show (∫ η in (0 : ℝ)..t - x, ex1Rhob η * ex1Ub η) = ∫ _ in (0 : ℝ)..t - x, (1 : ℝ) from
          intervalIntegral.integral_congr fun _ _ ↦ mul_one 1,
        integral_const_one]; ring
    · rw [velocity_of_bdry_lt_of_not_tauMin_lt hx.ne' hlt (by linarith [hτ.1, hτ.2]), hτ.1,
        show t - (t - x) = x by ring, div_self hx.ne']
  · have hlt : initPotential ex1Rho0 ex1U0 x t < bdryPotential ex1Rhob ex1Ub x t := by
      rw [ex1_initPotential ht, ite_eq_left ht1.le, ite_eq_right hx2t.not_ge,
        ite_eq_left hx2.le, ex1_bdryPotential hx.le, ite_eq_right (by linarith : ¬ x ≤ t)]
      nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr (by linarith : 2 * t - x ≠ 0))]
    have hy := initArgmin_eq_singleton_of_strict (ρ₀ := ex1Rho0) (u₀ := ex1U0) (x := x) (t := t)
      (by linarith : 0 ≤ x - 2 * t) fun y hy hne ↦ by
      rw [ex1_initPotentialFun (by linarith : 0 ≤ x - 2 * t), ite_eq_left (by linarith),
        ex1_initPotentialFun hy]
      split_ifs
      · nlinarith [quad_half_lt_at_vertex (a := x - 2 * t) (y := y) hne]
      · have hq := quad_half_ge_at_vertex (a := x + 2 * t) (y := y)
        have hgap : (x - 2 * t) ^ 2 / 2 - ((x + 2 * t) ^ 2 / 2 - 8 * t) = 4 * t * (2 - x) := by
          ring
        linarith [mul_pos ht (sub_pos.mpr hx2)]
    refine ⟨hlt, ?_, ?_⟩
    · rw [massPotential_of_pos_of_le hx hlt.le, hy.2.1,
        show (∫ η in (0 : ℝ)..x - 2 * t, ex1Rho0 η) = ∫ _ in (0 : ℝ)..x - 2 * t, (1 : ℝ) from rfl,
        integral_const_one, sub_zero]
    · rw [velocity_of_init_lt_of_not_yMin_lt hx.ne' hlt (by linarith [hy.2.1, hy.2.2]), hy.2.1,
        show x - (x - 2 * t) = 2 * t by ring, mul_div_cancel_right₀ 2 ht.ne']
  · have h_aux : 2 < x + 2 * t ∧ -2 * t + 4 * Real.sqrt t < x ∧
        -(2 * t + x) ^ 2 / 2 + 8 * t < 0 ∧
        (-(2 * t + x) ^ 2 / 2 + 8 * t < if x ≤ t then -(t - x) ^ 2 / 2 else 0) := by
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hdiff_F : ∀ a : ℝ, a ^ 2 < (2 * t + x) ^ 2 → a ^ 2 = 16 * t →
          -(2 * t + x) ^ 2 / 2 + 8 * t < 0 := fun a h1 h2 ↦ by linarith
      split_ifs at hright with ht1 ht16 ht53
      · have h2x : 2 < x := hright
        have hlt0 : -(2 * t + x) ^ 2 / 2 + 8 * t < 0 := by nlinarith [mul_pos (sub_pos.mpr h2x) ht]
        refine ⟨by linarith, by nlinarith [sq_nonneg (Real.sqrt t - 1), hsq], hlt0, ?_⟩
        split_ifs
        · nlinarith [mul_pos ht (sub_pos.mpr h2x)]
        · exact hlt0
      · have hsqrt1 : 1 < Real.sqrt t := by nlinarith [sq_nonneg (Real.sqrt t - 1), hsq, ht1]
        have h43 : Real.sqrt t ≤ 4 / 3 := by nlinarith [sq_nonneg (Real.sqrt t + 4 / 3), hsq]
        have h_xt : t < x := by nlinarith [sq_nonneg (3 * Real.sqrt t - 4), hsq]
        have hbound : (4 * Real.sqrt t) ^ 2 < (2 * t + x) ^ 2 := by
          nlinarith [mul_pos (sub_pos.mpr hright) (by linarith : 0 < 2 * t + x + 4 * Real.sqrt t)]
        have hlt0 := hdiff_F (4 * Real.sqrt t) hbound (by nlinarith [hsq])
        refine ⟨by nlinarith [hsq], hright, hlt0, ?_⟩
        rw [ite_eq_right h_xt.not_ge]; exact hlt0
      · have h43 : 4 / 3 < Real.sqrt t := by nlinarith [sq_nonneg (Real.sqrt t - 4 / 3), hsq, ht16]
        have h_ord : -2 * t + 4 * Real.sqrt t < -t / 2 + 8 / 3 := by
          nlinarith [sq_nonneg (3 * Real.sqrt t - 4), hsq]
        have hbound : (4 * Real.sqrt t) ^ 2 < (2 * t + x) ^ 2 := by
          nlinarith [mul_pos (by linarith : 0 < x - (-2 * t + 4 * Real.sqrt t))
            (by linarith : 0 < 2 * t + x + 4 * Real.sqrt t)]
        have hlt0 := hdiff_F (4 * Real.sqrt t) hbound (by nlinarith [hsq])
        refine ⟨by linarith, by linarith, hlt0, ?_⟩
        split_ifs
        · have hd : (-(t - x) ^ 2 / 2) - (-(2 * t + x) ^ 2 / 2 + 8 * t) =
              3 * t * (t / 2 + x - 8 / 3) := by ring
          nlinarith [mul_pos ht (by linarith : 0 < x - (-t / 2 + 8 / 3))]
        · exact hlt0
      · have h2 : 2 < Real.sqrt t := by nlinarith [sq_nonneg (Real.sqrt t - 2), hsq, ht53]
        have h_ord : -2 * t + 4 * Real.sqrt t < 0 := by nlinarith [hsq]
        have hbound : (4 * Real.sqrt t) ^ 2 < (2 * t + x) ^ 2 := by
          nlinarith [mul_pos (by linarith : 0 < x - (-2 * t + 4 * Real.sqrt t))
            (by linarith : 0 < 2 * t + x + 4 * Real.sqrt t)]
        have hlt0 := hdiff_F (4 * Real.sqrt t) hbound (by nlinarith [hsq])
        refine ⟨by linarith, by linarith, hlt0, ?_⟩
        split_ifs
        · have hd : (-(t - x) ^ 2 / 2) - (-(2 * t + x) ^ 2 / 2 + 8 * t) =
              3 * t * (t / 2 + x - 8 / 3) := by ring
          nlinarith [mul_pos ht (by linarith : 0 < x + t / 2 - 8 / 3)]
        · exact hlt0
    have hlt : initPotential ex1Rho0 ex1U0 x t < bdryPotential ex1Rhob ex1Ub x t := by
      rw [ex1_initPotential ht, ex1_bdryPotential hx.le]
      by_cases ht1 : t ≤ 1
      · rw [ite_eq_left ht1] at hright
        rw [ite_eq_left ht1, ite_eq_right (by linarith : ¬ x ≤ 2 * t), ite_eq_right hright.not_ge]
        exact h_aux.2.2.2
      · rw [ite_eq_right ht1, ite_eq_right h_aux.2.1.not_ge]; exact h_aux.2.2.2
    have hy := initArgmin_eq_singleton_of_strict (ρ₀ := ex1Rho0) (u₀ := ex1U0) (x := x) (t := t)
      (by linarith : 0 ≤ x + 2 * t) fun y hy hne ↦ by
      rw [ex1_initPotentialFun (by linarith : 0 ≤ x + 2 * t), ite_eq_right (by linarith),
        ex1_initPotentialFun hy]
      split_ifs with hy2
      · by_cases hx2t : x ≤ 2 * t
        · have h0 : 0 ≤ y ^ 2 / 2 - (x - 2 * t) * y := by
            have := quad_half_ge_on_Ici_of_le (a := x - 2 * t) (y₀ := 0) (by linarith) hy
            linarith
          linarith [h_aux.2.2.1]
        · have hq := quad_half_ge_at_vertex (a := x - 2 * t) (y := y)
          have hx2 : 2 < x := by
            by_cases ht1 : t ≤ 1
            · rw [ite_eq_left ht1] at hright; exact hright
            · linarith
          have h16 : (x - 2 * t) ^ 2 < (x + 2 * t) ^ 2 - 16 * t := by
            nlinarith [mul_pos ht (sub_pos.mpr hx2)]
          linarith
      · nlinarith [quad_half_lt_at_vertex (a := x + 2 * t) (y := y) hne]
    refine ⟨hlt, ?_, ?_⟩
    · rw [massPotential_of_pos_of_le hx hlt.le, hy.2.1,
        show (∫ η in (0 : ℝ)..x + 2 * t, ex1Rho0 η) = ∫ _ in (0 : ℝ)..x + 2 * t, (1 : ℝ) from rfl,
        integral_const_one, sub_zero]
    · rw [velocity_of_init_lt_of_not_yMin_lt hx.ne' hlt (by linarith [hy.2.1, hy.2.2]), hy.2.1,
        show x - (x + 2 * t) = -2 * t by ring, mul_div_cancel_right₀ (-2) ht.ne']

/-- First shock segment of Example 1 (`fig:raref`): for $0 < t < 1$ at $x = 2$,
$F(2, t) < G(2, t)$, $y_* = 2 - 2t$, $y^* = 2 + 2t$, $u(2, t) = 0$, and $\rho(\{2\}, t) = 4t$. -/
theorem ex1_shock_seg1 {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    initPotential ex1Rho0 ex1U0 2 t < bdryPotential ex1Rhob ex1Ub 2 t ∧
      yMin ex1Rho0 ex1U0 2 t = 2 - 2 * t ∧ yMax ex1Rho0 ex1U0 2 t = 2 + 2 * t ∧
      velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub 2 t = 0 ∧
      densityMeasure ex1_admissible.1 ex1_admissible.2.1 ex1_admissible.2.2.1
        ex1_admissible.2.2.2.1 ex1_admissible.2.2.2.2.1 ex1_admissible.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.2.2 t {2} = ENNReal.ofReal (4 * t) := by
  have hadm := ex1_admissible
  have hlt : initPotential ex1Rho0 ex1U0 2 t < bdryPotential ex1Rhob ex1Ub 2 t := by
    rw [ex1_initPotential ht, ite_eq_left ht1.le, ite_eq_right (by linarith : ¬ 2 ≤ 2 * t),
      ite_eq_left le_rfl, ex1_bdryPotential (by norm_num : (0 : ℝ) ≤ 2),
      ite_eq_right (by linarith : ¬ 2 ≤ t)]
    nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr (by linarith : 2 * t - 2 ≠ 0))]
  have hy := initArgmin_eq_pair_of_strict hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
    hadm.2.2.2.2.1 (x := 2) (t := t) (y₁ := 2 - 2 * t) (y₂ := 2 + 2 * t)
    (by linarith) (by linarith)
    (by rw [ex1_initPotentialFun (by linarith), ex1_initPotentialFun (by linarith),
      ite_eq_left (by linarith), ite_eq_right (by linarith : ¬ 2 + 2 * t ≤ 2)]; ring)
    (fun y hy h1 h2 ↦ by
      rw [ex1_initPotentialFun (by linarith), ite_eq_left (by linarith), ex1_initPotentialFun hy]
      split_ifs
      · nlinarith [quad_half_lt_at_vertex (a := 2 - 2 * t) (y := y) h1]
      · nlinarith [quad_half_lt_at_vertex (a := 2 + 2 * t) (y := y) h2])
  have hu : velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub 2 t = 0 := by
    have hnum : (∫ η in 2 - 2 * t..2 + 2 * t, ex1U0 η * ex1Rho0 η) = 0 := by
      rw [show (∫ η in 2 - 2 * t..2 + 2 * t, ex1U0 η * ex1Rho0 η) =
          ∫ η in 2 - 2 * t..2 + 2 * t, if η ≤ 2 then (2 : ℝ) else -2 from
          intervalIntegral.integral_congr fun _ _ ↦ mul_one _,
        integral_ite_le_interval (by norm_num) (by linarith) (by linarith),
        ite_eq_right (by linarith : ¬ 2 + 2 * t ≤ 2), ite_eq_left (by linarith : 2 - 2 * t ≤ 2)]
      ring
    rw [velocity_of_init_lt_of_yMin_lt (by norm_num) hlt (by linarith [hy.2.1, hy.2.2]),
      hy.2.1, hy.2.2, hnum, zero_div]
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {2} = ENNReal.ofReal (4 * t) := by
    rw [densityMeasure_singleton_of_init_lt hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      (by norm_num) ht.le hlt, hy.2.1, hy.2.2,
      show (∫ η in 2 - 2 * t..2 + 2 * t, ex1Rho0 η) = ∫ _ in 2 - 2 * t..2 + 2 * t, (1 : ℝ) from
        rfl, integral_const_one]
    ring_nf
  exact ⟨hlt, hy.2.1, hy.2.2, hu, hρ⟩

/-- Second shock segment of Example 1 (`fig:raref`): for $1 < t < 16/9$ along
$x = -2t + 4\sqrt{t}$, $F = G = 0$, $y_* = 0 < 4\sqrt{t} = y^*$, $\tau_* = \tau^* = 0$, and
$\rho(\{x\}, t) = 4\sqrt{t}$. -/
theorem ex1_shock_seg2 {t : ℝ} (ht1 : 1 < t) (ht16 : t < 16 / 9) :
    let x := -2 * t + 4 * Real.sqrt t
    initPotential ex1Rho0 ex1U0 x t = 0 ∧ bdryPotential ex1Rhob ex1Ub x t = 0 ∧
      yMin ex1Rho0 ex1U0 x t = 0 ∧ yMax ex1Rho0 ex1U0 x t = 4 * Real.sqrt t ∧
      tauMin ex1Rhob ex1Ub x t = 0 ∧ tauMax ex1Rhob ex1Ub x t = 0 ∧
      densityMeasure ex1_admissible.1 ex1_admissible.2.1 ex1_admissible.2.2.1
        ex1_admissible.2.2.2.1 ex1_admissible.2.2.2.2.1 ex1_admissible.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (4 * Real.sqrt t) := by
  intro x
  have hadm := ex1_admissible
  have ht : 0 < t := by linarith
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt1 : 1 < Real.sqrt t := by nlinarith [sq_nonneg (Real.sqrt t - 1), hsq]
  have h43 : Real.sqrt t < 4 / 3 := by nlinarith [sq_nonneg (Real.sqrt t + 4 / 3), hsq]
  have hx_gt_t : t < x := by nlinarith [sq_nonneg (3 * Real.sqrt t - 4), hsq]
  have hx0 : 0 < x := ht.trans hx_gt_t
  have hF0 : initPotential ex1Rho0 ex1U0 x t = 0 := by
    rw [ex1_initPotential ht, ite_eq_right ht1.not_ge, ite_eq_left le_rfl]
  have hG0 : bdryPotential ex1Rhob ex1Ub x t = 0 := by
    rw [ex1_bdryPotential hx0.le, ite_eq_right hx_gt_t.not_ge]
  have hy := initArgmin_eq_pair_of_strict hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
    hadm.2.2.2.2.1 (x := x) (t := t) (y₁ := 0) (y₂ := 4 * Real.sqrt t)
    le_rfl (by positivity)
    (by rw [initPotentialFun_zero, ex1_initPotentialFun (by positivity),
        ite_eq_right (by linarith : ¬ 4 * Real.sqrt t ≤ 2)]; nlinarith [hsq])
    (fun y hy h1 h2 ↦ by
      rw [initPotentialFun_zero, ex1_initPotentialFun hy]
      split_ifs
      · exact (quad_half_lt_on_Ici_of_le (a := x - 2 * t) (y₀ := 0) (by
          nlinarith [sq_nonneg (Real.sqrt t - 1), hsq]) (lt_of_le_of_ne hy h1.symm)).trans_eq'
          (by ring)
      · have hq := quad_half_lt_at_vertex (a := x + 2 * t) (y := y) (by
          dsimp only [x]; intro heq; apply h2; linarith)
        nlinarith [hsq])
  have hτ := (bdryMinimizers_const_one (ρ_b := ex1Rhob) (u_b := ex1Ub) rfl rfl).2 hx_gt_t
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} =
      ENNReal.ofReal (4 * Real.sqrt t) := by
    rw [densityMeasure_singleton_of_eq hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      hx0 ht.le (hF0.trans hG0.symm), hy.2.2, hτ.2, intervalIntegral.integral_same, add_zero,
      show (∫ η in (0 : ℝ)..4 * Real.sqrt t, ex1Rho0 η) =
        ∫ _ in (0 : ℝ)..4 * Real.sqrt t, (1 : ℝ) from rfl, integral_const_one, sub_zero]
  exact ⟨hF0, hG0, hy.2.1, hy.2.2, hτ.1, hτ.2, hρ⟩

/-- Third shock segment of Example 1 (`fig:raref`): for $16/9 < t < 16/3$ along
$x = -t / 2 + 8 / 3$, $F = G < 0$, $u = -1 / 2$, and $\rho(\{x\}, t) = 3t$. -/
theorem ex1_shock_seg3 {t : ℝ} (ht16 : 16 / 9 < t) (ht53 : t < 16 / 3) :
    let x := -t / 2 + 8 / 3
    initPotential ex1Rho0 ex1U0 x t = bdryPotential ex1Rhob ex1Ub x t ∧
      yMin ex1Rho0 ex1U0 x t = x + 2 * t ∧ yMax ex1Rho0 ex1U0 x t = x + 2 * t ∧
      tauMin ex1Rhob ex1Ub x t = t - x ∧ tauMax ex1Rhob ex1Ub x t = t - x ∧
      velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = -1 / 2 ∧
      densityMeasure ex1_admissible.1 ex1_admissible.2.1 ex1_admissible.2.2.1
        ex1_admissible.2.2.2.1 ex1_admissible.2.2.2.2.1 ex1_admissible.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (3 * t) := by
  intro x
  have hadm := ex1_admissible
  have ht : 0 < t := by linarith
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h43 : 4 / 3 < Real.sqrt t := by
    nlinarith [sq_nonneg (Real.sqrt t - 4 / 3), hsq, Real.sqrt_pos.mpr ht]
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hxt : x < t := by dsimp only [x]; linarith
  have hx_gt : -2 * t + 4 * Real.sqrt t < x := by
    dsimp only [x]; nlinarith [sq_nonneg (3 * Real.sqrt t - 4), hsq]
  have heq : initPotential ex1Rho0 ex1U0 x t = bdryPotential ex1Rhob ex1Ub x t := by
    rw [ex1_initPotential ht, ite_eq_right (by linarith), ite_eq_right hx_gt.not_ge,
      ex1_bdryPotential hx0.le, ite_eq_left hxt.le]
    dsimp only [x]; ring
  have hy := initArgmin_eq_singleton_of_strict (ρ₀ := ex1Rho0) (u₀ := ex1U0) (x := x) (t := t)
    (y₀ := x + 2 * t) (by dsimp only [x]; linarith) fun y hy hne ↦ by
    rw [ex1_initPotentialFun (by dsimp only [x]; linarith),
      ite_eq_right (by dsimp only [x]; linarith : ¬ x + 2 * t ≤ 2), ex1_initPotentialFun hy]
    split_ifs
    · have hF_neg : -(2 * t + x) ^ 2 / 2 + 8 * t < 0 := by
        have : (4 * Real.sqrt t) ^ 2 < (2 * t + x) ^ 2 := by
          nlinarith [mul_pos (sub_pos.mpr hx_gt)
            (by linarith [Real.sqrt_pos.mpr ht] : 0 < 2 * t + x + 4 * Real.sqrt t)]
        nlinarith [hsq]
      have h0le : 0 ≤ y ^ 2 / 2 - (x - 2 * t) * y := by
        have :=
          quad_half_ge_on_Ici_of_le (a := x - 2 * t) (y₀ := 0) (by dsimp only [x]; linarith) hy
        linarith
      nlinarith
    · nlinarith [quad_half_lt_at_vertex (a := x + 2 * t) (y := y) hne]
  have hτ := (bdryMinimizers_const_one (ρ_b := ex1Rhob) (u_b := ex1Ub) rfl rfl).1 hxt.le
  have hu : velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub x t = -1 / 2 := by
    have hnum1 : (∫ η in (0 : ℝ)..t - x, ex1Rhob η * ex1Ub η ^ 2) = t - x := by
      rw [show (∫ η in (0 : ℝ)..t - x, ex1Rhob η * ex1Ub η ^ 2) =
          ∫ _ in (0 : ℝ)..t - x, (1 : ℝ) from
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ex1Rhob, ex1Ub]; ring,
        integral_const_one, sub_zero]
    have hden1 : (∫ η in (0 : ℝ)..t - x, ex1Rhob η * ex1Ub η) = t - x := by
      rw [show (∫ η in (0 : ℝ)..t - x, ex1Rhob η * ex1Ub η) =
          ∫ _ in (0 : ℝ)..t - x, (1 : ℝ) from
          intervalIntegral.integral_congr fun _ _ ↦ mul_one 1,
        integral_const_one, sub_zero]
    have hnum2 : (∫ η in (0 : ℝ)..x + 2 * t, ex1U0 η * ex1Rho0 η) =
        8 - 2 * (x + 2 * t) := by
      rw [show (∫ η in (0 : ℝ)..x + 2 * t, ex1U0 η * ex1Rho0 η) =
          ∫ η in (0 : ℝ)..x + 2 * t, if η ≤ 2 then (2 : ℝ) else -2 from
          intervalIntegral.integral_congr fun _ _ ↦ mul_one _,
        integral_ite_le_zero (by norm_num) (by dsimp only [x]; linarith),
        ite_eq_right (by dsimp only [x]; linarith : ¬ x + 2 * t ≤ 2)]
      ring
    have hden2 : (∫ η in (0 : ℝ)..x + 2 * t, ex1Rho0 η) = x + 2 * t := by
      rw [show (∫ η in (0 : ℝ)..x + 2 * t, ex1Rho0 η) = ∫ _ in (0 : ℝ)..x + 2 * t, (1 : ℝ) from
          rfl,
        integral_const_one, sub_zero]
    rw [velocity_of_eq_of_ne hx0.ne' heq (Or.inl (by dsimp only [x]; linarith [hy.2.2])),
      hy.2.2, hτ.2, hnum1, hden1, hnum2, hden2]
    dsimp only [x]
    have hden : (t - (-t / 2 + 8 / 3)) + (-t / 2 + 8 / 3 + 2 * t) = 3 * t := by ring
    rw [div_eq_iff (by linarith : (t - (-t / 2 + 8 / 3)) + (-t / 2 + 8 / 3 + 2 * t) ≠ 0)]
    linarith
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {x} = ENNReal.ofReal (3 * t) := by
    rw [densityMeasure_singleton_of_eq hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2
      hx0 ht.le heq, hy.2.2, hτ.2,
      show (∫ η in (0 : ℝ)..x + 2 * t, ex1Rho0 η) = ∫ _ in (0 : ℝ)..x + 2 * t, (1 : ℝ) from rfl,
      show (∫ η in (0 : ℝ)..t - x, ex1Rhob η * ex1Ub η) = ∫ _ in (0 : ℝ)..t - x, (1 : ℝ) from
        intervalIntegral.integral_congr fun _ _ ↦ mul_one 1,
      integral_const_one, integral_const_one, sub_zero, sub_zero]
    ring_nf
  exact ⟨heq, hy.2.1, hy.2.2, hτ.1, hτ.2, hu, hρ⟩

/-- Boundary Dirac mass regime in Example 1 (`fig:raref`): for $t > 16/3$ at $x = 0$,
$F(0, t) < G(0, t)$, $y^*(0, t) = 2t$, $m(0, t) = -t$, $u(0, t) = 0$, and $\rho(\{0\}, t) = 3t$. -/
theorem ex1_boundary_dirac {t : ℝ} (ht53 : 16 / 3 < t) :
    initPotential ex1Rho0 ex1U0 0 t < bdryPotential ex1Rhob ex1Ub 0 t ∧
      yMax ex1Rho0 ex1U0 0 t = 2 * t ∧
      massPotential ex1Rho0 ex1U0 ex1Rhob ex1Ub 0 t = -t ∧
      velocity ex1Rho0 ex1U0 ex1Rhob ex1Ub 0 t = 0 ∧
      densityMeasure ex1_admissible.1 ex1_admissible.2.1 ex1_admissible.2.2.1
        ex1_admissible.2.2.2.1 ex1_admissible.2.2.2.2.1 ex1_admissible.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.1 ex1_admissible.2.2.2.2.2.2.2.2.2.1
        ex1_admissible.2.2.2.2.2.2.2.2.2.2 t {0} = ENNReal.ofReal (3 * t) := by
  have hadm := ex1_admissible
  have ht : 0 < t := by linarith
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h2 : 2 < Real.sqrt t := by
    nlinarith [sq_nonneg (Real.sqrt t - 2), hsq, ht53, Real.sqrt_pos.mpr ht]
  have hlt : initPotential ex1Rho0 ex1U0 0 t < bdryPotential ex1Rhob ex1Ub 0 t := by
    rw [ex1_initPotential ht, ite_eq_right (by linarith),
      ite_eq_right (by nlinarith [hsq] : ¬ (0 : ℝ) ≤ -2 * t + 4 * Real.sqrt t),
      ex1_bdryPotential le_rfl, ite_eq_left ht.le]
    nlinarith
  have hy := initArgmin_eq_singleton_of_strict (ρ₀ := ex1Rho0) (u₀ := ex1U0) (x := 0) (t := t)
    (y₀ := 2 * t) (by linarith) fun y hy hne ↦ by
    rw [ex1_initPotentialFun (by linarith : 0 ≤ 2 * t), ite_eq_right (by linarith : ¬ 2 * t ≤ 2),
      ex1_initPotentialFun hy]
    split_ifs
    · have hF_neg : -(2 * t) ^ 2 / 2 + 8 * t < 0 := by nlinarith
      have h0le : 0 ≤ y ^ 2 / 2 - (0 - 2 * t) * y := by
        have := quad_half_ge_on_Ici_of_le (a := -2 * t) (y₀ := 0) (by linarith) hy
        linarith
      nlinarith
    · nlinarith [quad_half_lt_at_vertex (a := 2 * t) (y := y) hne]
  have hm : massPotential ex1Rho0 ex1U0 ex1Rhob ex1Ub 0 t = -t := by
    rw [massPotential_zero_eq ht.le hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.2,
      show (∫ η in (0 : ℝ)..t, ex1Rhob η * ex1Ub η) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) from
        intervalIntegral.integral_congr fun _ _ ↦ mul_one 1, integral_const_one, sub_zero]
  have hρ : densityMeasure hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 t {0} = ENNReal.ofReal (3 * t) := by
    rw [densityMeasure_singleton_zero_of_init_le hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.1
      hadm.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2.2.2.2 ht.le hlt.le,
      hy.2.2,
      show (∫ η in (0 : ℝ)..2 * t, ex1Rho0 η) = ∫ _ in (0 : ℝ)..2 * t, (1 : ℝ) from rfl,
      show (∫ η in (0 : ℝ)..t, ex1Rhob η * ex1Ub η) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) from
        intervalIntegral.integral_congr fun _ _ ↦ mul_one 1,
      integral_const_one, integral_const_one, sub_zero, sub_zero]
    ring_nf
  exact ⟨hlt, hy.2.2, hm, velocity_zero_of_init_lt hlt, hρ⟩

end Example1

end Papers.arxiv_2104_10537
