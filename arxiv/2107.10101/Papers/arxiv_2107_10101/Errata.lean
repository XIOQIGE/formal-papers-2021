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

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2107_10101.BoucWen
public import Papers.arxiv_2107_10101.ButterflySystem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Source Discrepancies and Sharpness Counterexamples for `arXiv:2107.10101v1`

This module formalizes counterexamples, inconsistency proofs, and sharpness witnesses on canonical
Duhem hysteresis carriers for `main.tex` (`arXiv:2107.10101v1`),
proved under standard Lean axioms:

1. **Divergence corollary and superlinear Bouc--Wen parameters
   (``, lines 663--672; Bouc--Wen divergence conditions,
   lines 773--778)**:
   * Even when $(f_1, f_2)$ is continuous, globally one-sided Lipschitz, admits an anhysteresis
     curve $\alpha$, and satisfies the reversed Babuška monotonicity conditions
     `\eqref{eq:f1_monotonic_divergent}`--`\eqref{eq:f2_monotonic_divergent}`, the unstable
     Poincaré fixed point $\gamma_0 = 0$ produces constant (hence bounded and convergent)
     sequences $\gamma_n = \zeta_n = 0$ (`erratum1a_sequences_divergent_fixedPoint`).
   * For the Bouc--Wen model (`boucWenF₁`, `boucWenF₂`) with $n = 2, \alpha = 0, \beta = 0,
     \zeta = -1$ (satisfying both divergence inequalities $\beta + \zeta = -1 < 0$ and
     $\beta - \zeta = 1 > 0$, hence `IsBabuskaDivergent`), $f_1(\upsilon, \gamma) = \gamma|\gamma|$
     fails the global one-sided Lipschitz well-posedness condition of lines 229--232
     (`erratum1b_boucWen_not_oneSidedLipschitz`).
2. **Outbounded level-set crossing lemma (``, Lemma IV.2,
   lines 911--928, Eqs. (30)--(31))**:
   * Equation (30) (`(f₁ v₁ γ - f₁ v₂ γ) * (v₁ - v₂) < 0`) is logically inconsistent with
     `f₁ v (c₁ v) = 0`, `StrictAnti (f₁ v)`, and `Monotone c₁` from Lemma IV.1
     (`erratum2a_eq30_inconsistent`).
   * Part 2 of Lemma IV.2 fails for the canonical affine butterfly system
     $c_1(\upsilon) = \upsilon$, $c_2(\upsilon) = -\upsilon$,
     $f_1(\upsilon, \gamma) = \upsilon - \gamma$,
     $f_2(\upsilon, \gamma) = \gamma + \upsilon$: at $\upsilon_a = 1$,
     $\gamma_a = c_1(1) = 1 > -1 = c_2(1)$ and
     $(f_2(\upsilon_1, \gamma) - f_2(\upsilon_2, \gamma))(\upsilon_1 - \upsilon_2) > 0$, yet
     $\mathcal{Y}_2(\upsilon_b; 1, 1) = 3e^{\upsilon_b - 1} - \upsilon_b - 1 >
     \upsilon_b = c_1(\upsilon_b)$ for all $\upsilon_b > 1$
     (`erratum2b_part2_reversed_inequality`).
   * Even after reversing the sign of Eq. (30), boundedness of $f_1, f_2$ prevents crossing: for
     $c_1(\upsilon) = 4\upsilon$, $c_2(\upsilon) = -4\upsilon$,
     $f_1(\upsilon, \gamma) = \arctan(4\upsilon - \gamma)$,
     $f_2(\upsilon, \gamma) = \arctan(\gamma + 4\upsilon)$, all monotonicity hypotheses hold and
     $c_1(-1) < c_2(-1)$, yet $\mathcal{Y}_1(\upsilon_b; -1, -4) < c_2(\upsilon_b)$ for all
     $\upsilon_b < -1$ (`erratum2c_bounded_fields_no_crossing`).
3. **Sharpness counterexample for Proposition IV.3 without repaired Eq. (30)
   (``, lines 1036--1053)**:
   * With $c_1(\upsilon) = \mathrm{arsinh}(\upsilon)$, $c_2(\upsilon) = -\arctan(\upsilon)$,
     $f_1(\upsilon, \gamma) = (c_1(\upsilon) - \gamma) / (1000(1 + e^{\upsilon}))$, and
     $f_2(\upsilon, \gamma) = (1 + e^{\upsilon})(\gamma - c_2(\upsilon))$, the system satisfies
     `IsDuhemButterflySystem`, `StrictMono c₁`, `StrictAnti c₂`, `c₁ 0 = c₂ 0`, admits a
     continuous anhysteresis curve, and satisfies both repaired level-set crossing conclusions of
     Lemma IV.2 (`erratum3_repaired_crossings`), yet omits repaired Eq. (30)
     (`∀ γ, StrictMono (fun v ↦ f₁ v γ)`). Because $c_2$ is bounded below by $-\pi/2$, for
     $\upsilon_{a+} = -3 < 0$ we have $\mathcal{Y}_1(\upsilon; -3, c_1(-3)) < -\pi/2$ for all
     $\upsilon \ge -3$, so $\mathcal{Y}_1(\cdot; -3, c_1(-3))$ never intersects
     $\mathcal{Y}_2(\cdot; \upsilon_{a-}, c_2(\upsilon_{a-}))$ at any
     $\upsilon_{\max} > \upsilon_{a-}$ (`erratum3_butterflySystem_and_anhysteresis`,
     `erratum3_repaired_crossings`, `erratum3_upBranch_lt_neg_pi_div_two`,
     `erratum3_no_butterfly_orbit`). Thus Proposition IV.3 cannot be proved from the crossing
     conclusions of Lemma IV.2 alone without either repaired Eq. (30) (under which Proposition IV.3
     holds without unboundedness of $c_2$) or unboundedness below of $c_2$.
4. **Sign discrepancy in multi-loop counterexample (`Eq. (41)`, line 1198)**:
   * With $c_2(\upsilon) = -8\sin(6\pi\upsilon - \pi/8)$ (Eq. (39)), the expanded formula in
     Eq. (41) writes $8\sin(6\pi\upsilon - \pi/8) - \gamma$ instead of
     $-(c_2(\upsilon) - \gamma) = 8\sin(6\pi\upsilon - \pi/8) + \gamma$, reversing the vertical
     monotonicity sign required by Eq. (17) of Proposition III.6
     (`erratum4_multiloop_sign_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2107_10101

open DuhemHysteresis Filter Function MeasureTheory Set

section Helpers

private lemma abs_arctan_sub_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun t ↦ 1 / (1 + t ^ 2)) hxy Real.continuous_arctan.continuousOn
      fun t _ ↦ Real.hasDerivAt_arctan t
    have hpos : 0 < y - x := sub_pos.mpr hxy
    rw [eq_div_iff hpos.ne'] at hslope
    have hle1 : 1 / (1 + ξ ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg ξ]) (by positivity)
    have hnn : 0 ≤ Real.arctan y - Real.arctan x := by
      rw [← hslope]
      exact mul_nonneg (by positivity) hpos.le
    have hle : Real.arctan y - Real.arctan x ≤ y - x := by
      rw [← hslope]
      exact (mul_le_mul_of_nonneg_right hle1 hpos.le).trans_eq (one_mul _)
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_pos hpos]
    exact hle
  · simp only [sub_self, abs_zero, le_rfl]
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun t ↦ 1 / (1 + t ^ 2)) hyx Real.continuous_arctan.continuousOn
      fun t _ ↦ Real.hasDerivAt_arctan t
    have hpos : 0 < x - y := sub_pos.mpr hyx
    rw [eq_div_iff hpos.ne'] at hslope
    have hle1 : 1 / (1 + ξ ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg ξ]) (by positivity)
    have hnn : 0 ≤ Real.arctan x - Real.arctan y := by
      rw [← hslope]
      exact mul_nonneg (by positivity) hpos.le
    have hle : Real.arctan x - Real.arctan y ≤ x - y := by
      rw [← hslope]
      exact (mul_le_mul_of_nonneg_right hle1 hpos.le).trans_eq (one_mul _)
    rw [abs_of_nonneg hnn, abs_of_pos hpos]
    exact hle

private lemma arsinh_sub_bounds {x y : ℝ} (hxy : x < y) :
    0 < Real.arsinh y - Real.arsinh x ∧ Real.arsinh y - Real.arsinh x ≤ y - x := by
  have hd : ∀ t : ℝ, HasDerivAt Real.arsinh (√(1 + t ^ 2))⁻¹ t := fun t ↦ by
    have h : HasDerivAt Real.arsinh ((√(1 + t ^ 2))⁻¹ • 1) t := (hasDerivAt_id t).arsinh
    simpa only [smul_eq_mul, mul_one] using h
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.arsinh
    (fun t ↦ (√(1 + t ^ 2))⁻¹) hxy Real.continuous_arsinh.continuousOn fun t _ ↦ hd t
  have hpos : 0 < y - x := sub_pos.mpr hxy
  rw [eq_div_iff hpos.ne'] at hslope
  have hsqrt_ge : 1 ≤ √(1 + ξ ^ 2) :=
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + ξ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
  have hinv_pos : 0 < (√(1 + ξ ^ 2))⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hsqrt_ge)
  have hinv_le : (√(1 + ξ ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
  refine ⟨?_, ?_⟩
  · rw [← hslope]
    exact mul_pos hinv_pos hpos
  · rw [← hslope]
    exact (mul_le_mul_of_nonneg_right hinv_le hpos.le).trans_eq (one_mul _)

private lemma arctan_sub_bounds {x y : ℝ} (hxy : x < y) :
    0 < Real.arctan y - Real.arctan x ∧ Real.arctan y - Real.arctan x ≤ y - x := by
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
    (fun t ↦ 1 / (1 + t ^ 2)) hxy Real.continuous_arctan.continuousOn
    fun t _ ↦ Real.hasDerivAt_arctan t
  have hpos : 0 < y - x := sub_pos.mpr hxy
  rw [eq_div_iff hpos.ne'] at hslope
  have hinv_pos : 0 < 1 / (1 + ξ ^ 2) := by positivity
  have hinv_le : 1 / (1 + ξ ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [sq_nonneg ξ]) (by positivity)
  refine ⟨?_, ?_⟩
  · rw [← hslope]
    exact mul_pos hinv_pos hpos
  · rw [← hslope]
    exact (mul_le_mul_of_nonneg_right hinv_le hpos.le).trans_eq (one_mul _)

private lemma arsinh_neg_three_lt : Real.arsinh (-3) < -7 / 4 := by
  have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h_eighth : Real.exp (1 / 8) ≤ 8 / 7 := by
    have hle : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by
      linarith [Real.add_one_le_exp (-1 / 8)]
    rw [show (1 / 8 : ℝ) = -(-1 / 8) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hle).trans_eq (by norm_num)
  have h_exp74 : Real.exp (7 / 4) < 6.06 := by
    have heq : (7 / 4 : ℝ) = 1 + (6 : ℕ) * (1 / 8) := by norm_num
    rw [heq, Real.exp_add, Real.exp_nat_mul]
    have hpow : Real.exp (1 / 8) ^ 6 ≤ (8 / 7 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h_eighth 6
    have hmul1 : Real.exp 1 * Real.exp (1 / 8) ^ 6 < 2.7182818286 * Real.exp (1 / 8) ^ 6 :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have hmul2 : (2.7182818286 : ℝ) * Real.exp (1 / 8) ^ 6 ≤ 2.7182818286 * (8 / 7 : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  have h_sinh : Real.sinh (7 / 4) < 3 := by
    rw [Real.sinh_eq, Real.exp_neg]
    set E := Real.exp (7 / 4)
    have hE_pos : 0 < E := Real.exp_pos _
    have hinv : (6.06 : ℝ)⁻¹ < E⁻¹ := inv_strictAnti₀ hE_pos h_exp74
    linarith
  have h_arsinh : 7 / 4 < Real.arsinh 3 := by
    calc (7 / 4 : ℝ) = Real.arsinh (Real.sinh (7 / 4)) := (Real.arsinh_sinh (7 / 4)).symm
      _ < Real.arsinh 3 := Real.arsinh_strictMono h_sinh
  rw [Real.arsinh_neg]
  linarith

private lemma erratum3_isButterflySystem :
    let c₁ : ℝ → ℝ := fun v ↦ Real.arsinh v
    let c₂ : ℝ → ℝ := fun v ↦ -Real.arctan v
    let f₁ : ℝ → ℝ → ℝ := fun v γ ↦ (c₁ v - γ) / (1000 * (1 + Real.exp v))
    let f₂ : ℝ → ℝ → ℝ := fun v γ ↦ (1 + Real.exp v) * (γ - c₂ v)
    IsDuhemButterflySystem f₁ f₂ c₁ c₂ := by
  intro c₁ c₂ f₁ f₂
  refine (isDuhemButterflySystem_iff f₁ f₂ c₁ c₂).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.div ?_ ?_ fun p ↦ ?_
    · exact (Real.continuous_arsinh.comp continuous_fst).sub continuous_snd
    · exact continuous_const.mul (continuous_const.add (Real.continuous_exp.comp continuous_fst))
    · have hexp : 0 < Real.exp p.1 := Real.exp_pos p.1
      positivity
  · exact (continuous_const.add (Real.continuous_exp.comp continuous_fst)).mul
      (continuous_snd.sub (Real.continuous_arctan.comp continuous_fst).neg)
  · refine ⟨fun v γ₁ γ₂ hγ ↦ ?_, fun v γ₁ γ₂ hγ ↦ ?_⟩
    · have hpos : 0 < 1000 * (1 + Real.exp v) := by
        have hexp : 0 < Real.exp v := Real.exp_pos v
        positivity
      exact div_lt_div_of_pos_right (sub_lt_sub_left hγ (c₁ v)) hpos
    · have hpos : 0 < 1 + Real.exp v := by linarith [Real.exp_pos v]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hγ (c₂ v)) hpos
  · refine ⟨fun _ ↦ 1, fun v ↦ 1 + Real.exp v, continuous_const,
      continuous_const.add Real.continuous_exp, ⟨fun v γ₁ γ₂ ↦ ?_, fun v γ₁ γ₂ ↦ ?_⟩⟩
    · dsimp only [f₁]
      have hden : 1 ≤ 1000 * (1 + Real.exp v) := by linarith [Real.exp_pos v]
      have hdiv : (γ₁ - γ₂) ^ 2 / (1000 * (1 + Real.exp v)) ≤ (γ₁ - γ₂) ^ 2 :=
        div_le_self (sq_nonneg _) hden
      have heq : ((c₁ v - γ₁) / (1000 * (1 + Real.exp v)) -
          (c₁ v - γ₂) / (1000 * (1 + Real.exp v))) * (γ₁ - γ₂) =
          -((γ₁ - γ₂) ^ 2 / (1000 * (1 + Real.exp v))) := by
        ring
      rw [heq]
      linarith
    · dsimp only [f₂]
      have heq : ((1 + Real.exp v) * (γ₁ - c₂ v) - (1 + Real.exp v) * (γ₂ - c₂ v)) *
          (γ₁ - γ₂) = (1 + Real.exp v) * (γ₁ - γ₂) ^ 2 := by
        ring
      rw [heq]
  · exact Real.continuous_arsinh
  · exact Real.continuous_arctan.neg
  · exact fun x y hxy ↦ by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (sub_pos.mp (arsinh_sub_bounds hlt).1)
  · exact fun x y hxy ↦ by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact neg_le_neg (le_of_lt (sub_pos.mp (arctan_sub_bounds hlt).1))
  · exact fun v ↦ by simp only [f₁, sub_self, zero_div]
  · exact fun v ↦ by simp only [f₂, sub_self, mul_zero]

end Helpers

/-! ### Erratum 1: Divergence Corollary and Bouc--Wen Conditions -/

section Erratum1

/-- Counterexample to the divergence corollary under reversed Babuška monotonicity:
for `f₁ v γ = γ` and `f₂ v γ = -γ`, all regularity, anhysteresis, and reversed Babuška
monotonicity hypotheses hold, yet at the unstable fixed point `γ₀ = 0`, both Poincaré sequences
vanish identically and remain bounded. -/
theorem erratum1a_sequences_divergent_fixedPoint :
    let f₁ : ℝ → ℝ → ℝ := fun _ γ ↦ γ
    let f₂ : ℝ → ℝ → ℝ := fun _ γ ↦ -γ
    let α : ℝ → ℝ := fun _ ↦ 0
    Continuous (Function.uncurry f₁) ∧
    Continuous (Function.uncurry f₂) ∧
    IsDuhemOneSidedLipschitz f₁ f₂ (fun _ ↦ 1) (fun _ ↦ 1) ∧
    IsAnhysteresisFunction f₁ f₂ α ∧
    IsBabuskaDivergent f₁ f₂ ∧
    (∀ n : ℕ, poincareGamma f₁ f₂ (-1) 1 0 n = 0 ∧ poincareZeta f₁ f₂ (-1) 1 0 n = 0) ∧
    Bornology.IsBounded (Set.range (poincareGamma f₁ f₂ (-1) 1 0)) ∧
    Bornology.IsBounded (Set.range (poincareZeta f₁ f₂ (-1) 1 0)) ∧
    ¬ (∀ γ₀ : ℝ, ¬ Bornology.IsBounded (Set.range (poincareGamma f₁ f₂ (-1) 1 γ₀)) ∧
        ¬ Bornology.IsBounded (Set.range (poincareZeta f₁ f₂ (-1) 1 γ₀))) := by
  intro f₁ f₂ α
  have hf₁ : Continuous (Function.uncurry f₁) := continuous_snd
  have hf₂ : Continuous (Function.uncurry f₂) := continuous_snd.neg
  have hLip : IsDuhemOneSidedLipschitz f₁ f₂ (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine (isDuhemOneSidedLipschitz_iff f₁ f₂ _ _).mpr ⟨fun v γ₁ γ₂ ↦ ?_, fun v γ₁ γ₂ ↦ ?_⟩
    · simp only [f₁, one_mul]
      nlinarith
    · simp only [f₂]
      nlinarith
  have hBack : IsDuhemBackwardLipschitz f₁ f₂ (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine (isDuhemBackwardLipschitz_iff f₁ f₂ _ _).mpr ⟨fun v γ₁ γ₂ ↦ ?_, fun v γ₁ γ₂ ↦ ?_⟩
    · simp only [f₁]
      nlinarith
    · simp only [f₂, one_mul]
      nlinarith
  have hα : IsAnhysteresisFunction f₁ f₂ α :=
    ⟨continuous_const, fun v ↦ by simp only [f₁, f₂, α, neg_zero]⟩
  have hDiv : IsBabuskaDivergent f₁ f₂ :=
    ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ neg_lt_neg h⟩
  have hup0 : duhemUpBranch f₁ f₂ (-1) 0 1 = 0 := by
    have heq := eqOn_Ici_duhemUpBranch_of_hasDerivAt hf₁ hf₂ hLip continuous_const
      continuous_const (v₀ := (-1 : ℝ)) (γ₀ := (0 : ℝ)) (γ := fun _ ↦ (0 : ℝ))
      continuousOn_const rfl fun v _ ↦ by simpa only [f₁] using hasDerivAt_const v (0 : ℝ)
    exact (heq (by norm_num : (1 : ℝ) ∈ Ici (-1))).symm
  have hdown0 : duhemDownBranch f₁ f₂ 1 0 (-1) = 0 := by
    have heq := eq_globalDownBranch_of_hasDerivAt hf₁ hf₂ hLip continuous_const continuous_const
      hBack continuous_const continuous_const (v₀ := (1 : ℝ)) (ζ₀ := (0 : ℝ))
      (ζ := fun _ ↦ (0 : ℝ))
      (fun v ↦ by simpa only [f₂, neg_zero] using hasDerivAt_const v (0 : ℝ)) rfl (-1)
    rw [globalDownBranch_of_ge f₁ f₂ 0 (by norm_num : (-1 : ℝ) ≤ 1)] at heq
    exact heq.symm
  have hseq : ∀ n : ℕ,
      poincareGamma f₁ f₂ (-1) 1 0 n = 0 ∧ poincareZeta f₁ f₂ (-1) 1 0 n = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨poincareGamma_zero f₁ f₂ (-1) 1 0, ?_⟩
      rw [poincareZeta_eq, poincareGamma_zero, hup0]
    | succ n ih =>
      have hγ : poincareGamma f₁ f₂ (-1) 1 0 (n + 1) = 0 := by
        rw [poincareGamma_succ, ih.2, hdown0]
      refine ⟨hγ, ?_⟩
      rw [poincareZeta_eq, hγ, hup0]
  have hbdd_γ : Bornology.IsBounded (Set.range (poincareGamma f₁ f₂ (-1) 1 0)) :=
    Bornology.isBounded_singleton.subset (Set.range_subset_iff.mpr fun n ↦ (hseq n).1)
  have hbdd_ζ : Bornology.IsBounded (Set.range (poincareZeta f₁ f₂ (-1) 1 0)) :=
    Bornology.isBounded_singleton.subset (Set.range_subset_iff.mpr fun n ↦ (hseq n).2)
  refine ⟨hf₁, hf₂, hLip, hα, hDiv, hseq, hbdd_γ, hbdd_ζ, ?_⟩
  intro hall
  exact (hall 0).1 hbdd_γ

/-- Failure of the global one-sided Lipschitz condition for superlinear Bouc--Wen parameters:
for quadratic exponent `n = 2` with `α = 0`, `β = 0`, `ζ = -1`, both divergence inequalities
`β + ζ < 0` and `0 < β - ζ` hold (hence `IsBabuskaDivergent`), yet `boucWenF₁ 0 0 (-1) 2` admits
no global one-sided Lipschitz bound `μ₁ : ℝ → ℝ`. -/
theorem erratum1b_boucWen_not_oneSidedLipschitz :
    (0 : ℝ) + (-1) < 0 ∧
    0 < (0 : ℝ) - (-1) ∧
    IsBabuskaDivergent (boucWenF₁ 0 0 (-1) 2) (boucWenF₂ 0 0 (-1) 2) ∧
    ¬ ∃ μ₁ : ℝ → ℝ, ∀ v γ₁ γ₂ : ℝ,
      (boucWenF₁ 0 0 (-1) 2 v γ₁ - boucWenF₁ 0 0 (-1) 2 v γ₂) * (γ₁ - γ₂) ≤
        μ₁ v * (γ₁ - γ₂) ^ 2 := by
  refine ⟨by norm_num, by norm_num,
    boucWen_isBabuskaDivergent 0 0 (-1) 2 (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rintro ⟨μ₁, hμ₁⟩
  set γ₁ : ℝ := |μ₁ 0| + 1
  have hγ₁_pos : 0 < γ₁ := by positivity
  have hf_γ₁ : boucWenF₁ 0 0 (-1) 2 0 γ₁ = γ₁ ^ 2 := by
    rw [boucWenF₁_apply]
    have hpow : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hpow, Real.rpow_one, abs_of_pos hγ₁_pos]
    ring
  have hf_0 : boucWenF₁ 0 0 (-1) 2 0 0 = 0 := by
    rw [boucWenF₁_apply]
    simp only [abs_zero, zero_mul, sub_zero, mul_zero]
  have h := hμ₁ 0 γ₁ 0
  rw [hf_γ₁, hf_0, sub_zero, sub_zero] at h
  have hpos1 : 0 < γ₁ - μ₁ 0 := by
    have hle : μ₁ 0 ≤ |μ₁ 0| := le_abs_self _
    linarith
  have hpos2 : 0 < γ₁ ^ 2 := sq_pos_of_pos hγ₁_pos
  have hprod : 0 < (γ₁ - μ₁ 0) * γ₁ ^ 2 := mul_pos hpos1 hpos2
  nlinarith

end Erratum1

/-! ### Erratum 2: Outbounded Level-Set Crossing Lemma -/

section Erratum2

/-- Logical inconsistency of Eq. (30) (``) in Lemma IV.2:
`f₁ v (c₁ v) = 0`, `StrictAnti (f₁ v)`, and `Monotone c₁` imply
`0 ≤ (f₁ 1 (c₁ 0) - f₁ 0 (c₁ 0)) * (1 - 0)`, refuting global strict negativity. -/
theorem erratum2a_eq30_inconsistent (f₁ : ℝ → ℝ → ℝ) (c₁ : ℝ → ℝ)
    (hzero : ∀ v : ℝ, f₁ v (c₁ v) = 0)
    (hanti : ∀ v : ℝ, StrictAnti (f₁ v))
    (hmono : Monotone c₁) :
    ¬ (∀ v₁ v₂ γ : ℝ, v₁ ≠ v₂ → (f₁ v₁ γ - f₁ v₂ γ) * (v₁ - v₂) < 0) := by
  intro hneg
  have hc : c₁ 0 ≤ c₁ 1 := hmono zero_le_one
  have hf : f₁ 1 (c₁ 1) ≤ f₁ 1 (c₁ 0) := (hanti 1).antitone hc
  rw [hzero 1] at hf
  have hlt := hneg 1 0 (c₁ 0) one_ne_zero
  rw [hzero 0] at hlt
  linarith

/-- Counterexample to the descending branch claim of the outbounded crossing lemma: for the
canonical affine butterfly system `c₁ v = v`, `c₂ v = -v`, `f₁ v γ = v - γ`, `f₂ v γ = γ + v`,
all system and monotonicity hypotheses hold and `c₁ 1 > c₂ 1`, yet the explicit descending
trajectory `globalDownBranch f₁ f₂ 1 1 v = 3 * Real.exp (v - 1) - v - 1` stays strictly above
`c₁ v` for all `v > 1`. -/
theorem erratum2b_part2_reversed_inequality :
    let c₁ : ℝ → ℝ := fun v ↦ v
    let c₂ : ℝ → ℝ := fun v ↦ -v
    let f₁ : ℝ → ℝ → ℝ := fun v γ ↦ v - γ
    let f₂ : ℝ → ℝ → ℝ := fun v γ ↦ γ + v
    IsDuhemButterflySystem f₁ f₂ c₁ c₂ ∧
    (∀ v₁ v₂ γ : ℝ, v₁ ≠ v₂ → (f₂ v₁ γ - f₂ v₂ γ) * (v₁ - v₂) > 0) ∧
    c₁ 1 > c₂ 1 ∧
    (∀ v_b : ℝ, 1 < v_b → globalDownBranch f₁ f₂ 1 1 v_b ≠ c₁ v_b) := by
  intro c₁ c₂ f₁ f₂
  have hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂ :=
    (isDuhemButterflySystem_iff f₁ f₂ c₁ c₂).mpr
      ⟨continuous_fst.sub continuous_snd, continuous_snd.add continuous_fst,
       ⟨fun v _ _ h ↦ sub_lt_sub_left h v, fun v _ _ h ↦ add_lt_add_left h v⟩,
       ⟨fun _ ↦ 1, fun _ ↦ 1, continuous_const, continuous_const,
        ⟨fun v γ₁ γ₂ ↦ by dsimp only [f₁]; nlinarith,
         fun v γ₁ γ₂ ↦ by dsimp only [f₂]; nlinarith⟩⟩,
       continuous_id, continuous_neg, monotone_id, fun _ _ hxy ↦ neg_le_neg hxy,
       fun v ↦ sub_self v, fun v ↦ neg_add_cancel v⟩
  refine ⟨hSys, fun v₁ v₂ γ hne ↦ ?_, by norm_num, fun v_b hv_b ↦ ?_⟩
  · have heq : (f₂ v₁ γ - f₂ v₂ γ) * (v₁ - v₂) = (v₁ - v₂) ^ 2 := by
      dsimp only [f₂]
      ring
    rw [heq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  · obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
    let ζ : ℝ → ℝ := fun v ↦ 3 * Real.exp (v - 1) - v - 1
    have hderiv : ∀ v : ℝ, HasDerivAt ζ (f₂ v (ζ v)) v := fun v ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t - 1)) (Real.exp (v - 1) * 1) v :=
        ((hasDerivAt_id v).sub_const 1).exp
      exact (((hexp.const_mul 3).sub (hasDerivAt_id v)).sub_const 1).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp only [ζ, Pi.sub_apply, id_eq]) |>.congr_deriv
        (by dsimp only [f₂, ζ]; ring)
    have hinit : ζ 1 = 1 := by
      dsimp only [ζ]
      simp only [sub_self, Real.exp_zero, mul_one]
      norm_num
    have hsol : ζ v_b = globalDownBranch f₁ f₂ 1 1 v_b :=
      eq_globalDownBranch_of_hasDerivAt hSys.hf₁ hSys.hf₂ hSys.isDuhemOneSidedLipschitz
        continuous_const continuous_const hBack hν₁ hν₂ hderiv hinit v_b
    have hexp_le : v_b ≤ Real.exp (v_b - 1) := by
      linarith [Real.add_one_le_exp (v_b - 1)]
    have hgt : c₁ v_b < globalDownBranch f₁ f₂ 1 1 v_b := by
      rw [← hsol]
      dsimp only [c₁, ζ]
      linarith
    exact hgt.ne'

/-- Counterexample showing bounded vector fields prevent reverse-direction crossing even with
corrected first-variable monotonicity signs: for `c₁ v = 4 * v`, `c₂ v = -4 * v`,
`f₁ v γ = Real.arctan (4 * v - γ)`, `f₂ v γ = Real.arctan (γ + 4 * v)`, all butterfly and
strict-monotonicity hypotheses hold and `c₁ (-1) < c₂ (-1)`, yet
`globalUpBranch f₁ f₂ (-1) (-4) v_b < c₂ v_b` for all `v_b < -1`. -/
theorem erratum2c_bounded_fields_no_crossing :
    let c₁ : ℝ → ℝ := fun v ↦ 4 * v
    let c₂ : ℝ → ℝ := fun v ↦ -4 * v
    let f₁ : ℝ → ℝ → ℝ := fun v γ ↦ Real.arctan (4 * v - γ)
    let f₂ : ℝ → ℝ → ℝ := fun v γ ↦ Real.arctan (γ + 4 * v)
    IsDuhemButterflySystem f₁ f₂ c₁ c₂ ∧
    (∀ v₁ v₂ γ : ℝ, v₁ ≠ v₂ → (f₁ v₁ γ - f₁ v₂ γ) * (v₁ - v₂) > 0) ∧
    (∀ v₁ v₂ γ : ℝ, v₁ ≠ v₂ → (f₂ v₁ γ - f₂ v₂ γ) * (v₁ - v₂) > 0) ∧
    c₁ (-1) < c₂ (-1) ∧
    (∀ v_b : ℝ, v_b < -1 → globalUpBranch f₁ f₂ (-1) (-4) v_b < c₂ v_b) := by
  intro c₁ c₂ f₁ f₂
  have hf₁ : Continuous (Function.uncurry f₁) :=
    Real.continuous_arctan.comp ((continuous_const.mul continuous_fst).sub continuous_snd)
  have hf₂ : Continuous (Function.uncurry f₂) :=
    Real.continuous_arctan.comp (continuous_snd.add (continuous_const.mul continuous_fst))
  have hStrict : IsBabuskaStrictMonotone f₁ f₂ := by
    refine ⟨fun v γ₁ γ₂ hγ ↦ ?_, fun v γ₁ γ₂ hγ ↦ ?_⟩
    · exact Real.arctan_strictMono (sub_lt_sub_left hγ (4 * v))
    · exact Real.arctan_strictMono (by linarith)
  have hBack : IsDuhemBackwardLipschitz f₁ f₂ (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine (isDuhemBackwardLipschitz_iff f₁ f₂ _ _).mpr ⟨fun v γ₁ γ₂ ↦ ?_, fun v γ₁ γ₂ ↦ ?_⟩
    · have habs : |f₁ v γ₁ - f₁ v γ₂| ≤ |γ₁ - γ₂| := by
        calc |Real.arctan (4 * v - γ₁) - Real.arctan (4 * v - γ₂)|
          _ ≤ |(4 * v - γ₁) - (4 * v - γ₂)| := abs_arctan_sub_le _ _
          _ = |γ₁ - γ₂| := by rw [show (4 * v - γ₁) - (4 * v - γ₂) = -(γ₁ - γ₂) by ring, abs_neg]
      have hmul : -(γ₁ - γ₂) ^ 2 ≤ (f₁ v γ₁ - f₁ v γ₂) * (γ₁ - γ₂) := by
        have h1 : -(|f₁ v γ₁ - f₁ v γ₂| * |γ₁ - γ₂|) ≤ (f₁ v γ₁ - f₁ v γ₂) * (γ₁ - γ₂) := by
          rw [← abs_mul]
          exact neg_abs_le _
        have h2 : |f₁ v γ₁ - f₁ v γ₂| * |γ₁ - γ₂| ≤ (γ₁ - γ₂) ^ 2 := by
          calc |f₁ v γ₁ - f₁ v γ₂| * |γ₁ - γ₂|
            _ ≤ |γ₁ - γ₂| * |γ₁ - γ₂| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
            _ = (γ₁ - γ₂) ^ 2 := by rw [← sq, sq_abs]
        linarith
      linarith
    · have habs : |f₂ v γ₁ - f₂ v γ₂| ≤ |γ₁ - γ₂| := by
        calc |Real.arctan (γ₁ + 4 * v) - Real.arctan (γ₂ + 4 * v)|
          _ ≤ |(γ₁ + 4 * v) - (γ₂ + 4 * v)| := abs_arctan_sub_le _ _
          _ = |γ₁ - γ₂| := by rw [show (γ₁ + 4 * v) - (γ₂ + 4 * v) = γ₁ - γ₂ by ring]
      have hmul : (f₂ v γ₁ - f₂ v γ₂) * (γ₁ - γ₂) ≤ (γ₁ - γ₂) ^ 2 := by
        have h1 : (f₂ v γ₁ - f₂ v γ₂) * (γ₁ - γ₂) ≤ |f₂ v γ₁ - f₂ v γ₂| * |γ₁ - γ₂| := by
          rw [← abs_mul]
          exact le_abs_self _
        have h2 : |f₂ v γ₁ - f₂ v γ₂| * |γ₁ - γ₂| ≤ (γ₁ - γ₂) ^ 2 := by
          calc |f₂ v γ₁ - f₂ v γ₂| * |γ₁ - γ₂|
            _ ≤ |γ₁ - γ₂| * |γ₁ - γ₂| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
            _ = (γ₁ - γ₂) ^ 2 := by rw [← sq, sq_abs]
        exact h1.trans h2
      linarith
  have hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂ :=
    (isDuhemButterflySystem_iff f₁ f₂ c₁ c₂).mpr
      ⟨hf₁, hf₂, hStrict, ⟨fun _ ↦ 1, fun _ ↦ 1, continuous_const, continuous_const, hBack⟩,
       continuous_const.mul continuous_id, continuous_const.mul continuous_id,
       monotone_id.const_mul (by norm_num : (0 : ℝ) ≤ 4),
       fun _ _ hxy ↦ by dsimp only [c₂]; linarith,
       fun v ↦ by simp only [f₁, c₁, sub_self, Real.arctan_zero],
       fun v ↦ by
         dsimp only [f₂, c₂]
         rw [show -4 * v + 4 * v = 0 by ring, Real.arctan_zero]⟩
  refine ⟨hSys, fun v₁ v₂ γ hne ↦ ?_, fun v₁ v₂ γ hne ↦ ?_, by norm_num, fun v_b hv_b ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (Real.arctan_strictMono (sub_lt_sub_right (by linarith) γ)))
        (sub_neg.mpr hlt)
    · exact mul_pos
        (sub_pos.mpr (Real.arctan_strictMono (sub_lt_sub_right (by linarith) γ)))
        (sub_pos.mpr hgt)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (Real.arctan_strictMono (by linarith)))
        (sub_neg.mpr hlt)
    · exact mul_pos
        (sub_pos.mpr (Real.arctan_strictMono (by linarith)))
        (sub_pos.mpr hgt)
  · set γ := globalUpBranch f₁ f₂ (-1) (-4)
    have hγ_cont : Continuous γ :=
      continuous_globalUpBranch hf₁ hf₂ hSys.isDuhemOneSidedLipschitz continuous_const
        continuous_const hBack continuous_const continuous_const (-1) (-4)
    have hsub := globalUpBranch_sub_eq_integral hf₁ hf₂ hSys.isDuhemOneSidedLipschitz
      continuous_const continuous_const hBack continuous_const continuous_const (-1) (-4) v_b (-1)
    have hself : γ (-1) = -4 := globalUpBranch_self f₁ f₂ (-1) (-4)
    have hint_le : ∫ s in v_b..(-1), -f₁ s (γ s) ≤ ∫ _ in v_b..(-1), (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hv_b.le
        ((hf₁.comp (continuous_id.prodMk hγ_cont)).neg.intervalIntegrable v_b (-1))
        (continuous_const.intervalIntegrable v_b (-1)) fun s _ ↦ ?_
      have habs : |f₁ s (γ s)| < Real.pi / 2 := Real.abs_arctan_lt_pi_div_two _
      have hpi : Real.pi < 4 := Real.pi_lt_four
      linarith [(abs_lt.mp habs).1]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    dsimp only [γ] at hsub hself hint_le
    dsimp only [c₂]
    linarith

end Erratum2

/-! ### Item 3: Sharpness Counterexample for Proposition IV.3 Without Repaired Eq. (30) -/

section Erratum3

/-- Sharpness counterexample setup: `c₁ v = Real.arsinh v`, `c₂ v = -Real.arctan v`,
`f₁ v γ = (c₁ v - γ) / (1000 * (1 + Real.exp v))`, `f₂ v γ = (1 + Real.exp v) * (γ - c₂ v)`
satisfies `IsDuhemButterflySystem`, `StrictMono c₁`, `StrictAnti c₂`, `c₁ 0 = c₂ 0`, and admits
a continuous anhysteresis curve, while omitting `∀ γ, StrictMono (fun v ↦ f₁ v γ)`. -/
theorem erratum3_butterflySystem_and_anhysteresis :
    let c₁ : ℝ → ℝ := fun v ↦ Real.arsinh v
    let c₂ : ℝ → ℝ := fun v ↦ -Real.arctan v
    let f₁ : ℝ → ℝ → ℝ := fun v γ ↦ (c₁ v - γ) / (1000 * (1 + Real.exp v))
    let f₂ : ℝ → ℝ → ℝ := fun v γ ↦ (1 + Real.exp v) * (γ - c₂ v)
    IsDuhemButterflySystem f₁ f₂ c₁ c₂ ∧
    StrictMono c₁ ∧
    StrictAnti c₂ ∧
    c₁ 0 = c₂ 0 ∧
    ∃ α : ℝ → ℝ, IsAnhysteresisFunction f₁ f₂ α := by
  intro c₁ c₂ f₁ f₂
  refine ⟨erratum3_isButterflySystem, ?_, ?_, ?_, ?_⟩
  · exact fun x y hxy ↦ sub_pos.mp (arsinh_sub_bounds hxy).1
  · exact fun x y hxy ↦ neg_lt_neg (sub_pos.mp (arctan_sub_bounds hxy).1)
  · simp only [c₁, c₂, Real.arsinh_zero, Real.arctan_zero, neg_zero]
  · refine ⟨fun v ↦ (c₁ v - 1000 * (1 + Real.exp v) ^ 2 * Real.arctan v) /
        (1 + 1000 * (1 + Real.exp v) ^ 2), ?_, fun v ↦ ?_⟩
    · refine Continuous.div ?_ ?_ fun v ↦ ?_
      · dsimp only [c₁]
        exact Real.continuous_arsinh.sub (by fun_prop)
      · fun_prop
      · have hexp : 0 < Real.exp v := Real.exp_pos v
        positivity
    · dsimp only [f₁, f₂, c₁, c₂]
      have hE : 1 + Real.exp v ≠ 0 := by linarith [Real.exp_pos v]
      have hD : 1 + 1000 * (1 + Real.exp v) ^ 2 ≠ 0 := by positivity
      field_simp
      ring

/-- Both repaired level-set crossing conclusions hold for the `arsinh`/`arctan` system even
without `∀ γ, StrictMono (fun v ↦ f₁ v γ)`: every ascending branch from `(v_a, c₁ v_a)` with
`v_a < 0` crosses `c₂` at some `v_b < v_a`, and every descending branch from `(v_a, c₂ v_a)` with
`v_a > 0` crosses `c₁` at some `v_b > v_a`. -/
theorem erratum3_repaired_crossings :
    let c₁ : ℝ → ℝ := fun v ↦ Real.arsinh v
    let c₂ : ℝ → ℝ := fun v ↦ -Real.arctan v
    let f₁ : ℝ → ℝ → ℝ := fun v γ ↦ (c₁ v - γ) / (1000 * (1 + Real.exp v))
    let f₂ : ℝ → ℝ → ℝ := fun v γ ↦ (1 + Real.exp v) * (γ - c₂ v)
    (∀ v_a : ℝ, v_a < 0 →
      ∃ v_b : ℝ, v_b < v_a ∧ globalUpBranch f₁ f₂ v_a (c₁ v_a) v_b = c₂ v_b) ∧
    (∀ v_a : ℝ, 0 < v_a →
      ∃ v_b : ℝ, v_a < v_b ∧ globalDownBranch f₁ f₂ v_a (c₂ v_a) v_b = c₁ v_b) := by
  intro c₁ c₂ f₁ f₂
  have hSys := erratum3_isButterflySystem
  have hc₁_strict : StrictMono c₁ := fun x y hxy ↦ sub_pos.mp (arsinh_sub_bounds hxy).1
  have hc₂_strict : StrictAnti c₂ :=
    fun x y hxy ↦ neg_lt_neg (sub_pos.mp (arctan_sub_bounds hxy).1)
  have h0 : c₁ 0 = c₂ 0 := by simp only [c₁, c₂, Real.arsinh_zero, Real.arctan_zero, neg_zero]
  refine ⟨fun v_a hva ↦ ?_, fun v_a hva ↦ ?_⟩
  · have h_below : c₁ v_a < c₂ v_a := (hc₁_strict hva).trans (h0 ▸ hc₂_strict hva)
    refine exists_lt_globalUpBranch_eq_levelCurve hSys h_below ?_
    rw [tendsto_atBot_atTop]
    intro M
    set δ : ℝ := (c₁ v_a - c₁ (v_a - 1)) / 2000
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr (hc₁_strict (by linarith))) (by norm_num)
    set B : ℝ := -Real.pi / 2 - Real.arctan v_a
    refine ⟨min (v_a - 1) ((v_a - 1) - (M - B) / δ), fun v hv ↦ ?_⟩
    have hv1 : v ≤ v_a - 1 := hv.trans (min_le_left _ _)
    have hv2 : v ≤ (v_a - 1) - (M - B) / δ := hv.trans (min_le_right _ _)
    have hf1_cont : Continuous (fun s : ℝ ↦ -f₁ s (c₁ v_a)) :=
      (hSys.hf₁.comp (continuous_id.prodMk continuous_const)).neg
    have hsplit : ∫ s in v..v_a, (-f₁ s (c₁ v_a)) =
        (∫ s in v..(v_a - 1), (-f₁ s (c₁ v_a))) + ∫ s in (v_a - 1)..v_a, (-f₁ s (c₁ v_a)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf1_cont.intervalIntegrable v (v_a - 1))
        (hf1_cont.intervalIntegrable (v_a - 1) v_a)).symm
    have hpart2 : 0 ≤ ∫ s in (v_a - 1)..v_a, (-f₁ s (c₁ v_a)) := by
      refine intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ ?_
      have hcs : c₁ s ≤ c₁ v_a := hc₁_strict.monotone hs.2
      have hden : 0 < 1000 * (1 + Real.exp s) := by
        have hexp : 0 < Real.exp s := Real.exp_pos s
        positivity
      rw [show -f₁ s (c₁ v_a) = (c₁ v_a - c₁ s) / (1000 * (1 + Real.exp s)) by
        dsimp only [f₁]; ring]
      exact div_nonneg (sub_nonneg.mpr hcs) hden.le
    have hpart1 : ((v_a - 1) - v) * δ ≤ ∫ s in v..(v_a - 1), (-f₁ s (c₁ v_a)) := by
      have hconst := intervalIntegral.integral_mono_on hv1
        ((continuous_const (y := δ)).intervalIntegrable (μ := volume) v (v_a - 1))
        (hf1_cont.intervalIntegrable v (v_a - 1)) fun s hs ↦ ?_
      · simpa only [intervalIntegral.integral_const, smul_eq_mul] using hconst
      · have hs_neg : s ≤ 0 := by linarith [hs.2, hva]
        have hexp : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs_neg
        have hden_pos : 0 < 1000 * (1 + Real.exp s) := by
          have hes : 0 < Real.exp s := Real.exp_pos s
          positivity
        have hden_le : 1000 * (1 + Real.exp s) ≤ 2000 := by linarith
        have hnum : c₁ v_a - c₁ (v_a - 1) ≤ c₁ v_a - c₁ s :=
          sub_le_sub_left (hc₁_strict.monotone hs.2) _
        rw [show -f₁ s (c₁ v_a) = (c₁ v_a - c₁ s) / (1000 * (1 + Real.exp s)) by
          dsimp only [f₁]; ring]
        exact (div_le_div_of_nonneg_right hnum (by norm_num)).trans
          (div_le_div_of_nonneg_left
            (sub_nonneg.mpr (hc₁_strict (hs.2.trans_lt (sub_one_lt v_a))).le)
            hden_pos hden_le)
    have hmul_ge : M - B ≤ ((v_a - 1) - v) * δ := by
      have hdiv_le : (M - B) / δ ≤ (v_a - 1) - v := by linarith
      exact (div_le_iff₀ hδ_pos).mp hdiv_le
    have hc2_ge : B ≤ c₂ v_a - c₂ v := by
      have habs := Real.abs_arctan_lt_pi_div_two v
      dsimp only [c₂, B]
      linarith [(abs_lt.mp habs).1]
    rw [intervalIntegral.integral_neg] at hsplit
    dsimp only [c₁, c₂, f₁] at hsplit hpart2 hpart1 hc2_ge ⊢
    linarith
  · have h_below : c₂ v_a < c₁ v_a := (hc₂_strict hva).trans (h0 ▸ hc₁_strict hva)
    refine exists_gt_globalDownBranch_eq_levelCurve hSys h_below ?_
    rw [tendsto_atTop_atTop]
    intro M
    set δ : ℝ := c₂ v_a - c₂ (v_a + 1)
    have hδ_pos : 0 < δ := sub_pos.mpr (hc₂_strict (by linarith))
    set S₀ : ℝ := max (v_a + 1) (2 / δ)
    refine ⟨max S₀ (M - v_a + 2 * S₀), fun v hv ↦ ?_⟩
    have hvS : S₀ ≤ v := (le_max_left _ _).trans hv
    have hvM : M - v_a + 2 * S₀ ≤ v := (le_max_right _ _).trans hv
    have hvaS : v_a ≤ S₀ := by linarith [le_max_left (v_a + 1) (2 / δ)]
    have hf2_cont : Continuous (fun s : ℝ ↦ f₂ s (c₂ v_a)) :=
      hSys.hf₂.comp (continuous_id.prodMk continuous_const)
    have hsplit : ∫ s in v_a..v, f₂ s (c₂ v_a) =
        (∫ s in v_a..S₀, f₂ s (c₂ v_a)) + ∫ s in S₀..v, f₂ s (c₂ v_a) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf2_cont.intervalIntegrable v_a S₀)
        (hf2_cont.intervalIntegrable S₀ v)).symm
    have hpart1 : 0 ≤ ∫ s in v_a..S₀, f₂ s (c₂ v_a) := by
      refine intervalIntegral.integral_nonneg hvaS fun s hs ↦ ?_
      have hexp : 0 < 1 + Real.exp s := by linarith [Real.exp_pos s]
      exact mul_nonneg hexp.le (sub_nonneg.mpr (hc₂_strict.antitone hs.1))
    have hpart2 : 2 * (v - S₀) ≤ ∫ s in S₀..v, f₂ s (c₂ v_a) := by
      have hconst := intervalIntegral.integral_mono_on hvS
        ((continuous_const (y := (2 : ℝ))).intervalIntegrable (μ := volume) S₀ v)
        (hf2_cont.intervalIntegrable S₀ v) fun s hs ↦ ?_
      · simpa only [intervalIntegral.integral_const, smul_eq_mul,
          mul_comm (v - S₀) 2] using hconst
      · have hs1 : v_a + 1 ≤ s := (le_max_left (v_a + 1) (2 / δ)).trans hs.1
        have hs2 : 2 / δ ≤ s := (le_max_right (v_a + 1) (2 / δ)).trans hs.1
        have hdiff : δ ≤ c₂ v_a - c₂ s := sub_le_sub_left (hc₂_strict.antitone hs1) _
        have hexp : 2 / δ ≤ 1 + Real.exp s := by
          linarith [Real.add_one_le_exp s]
        calc (2 : ℝ) = (2 / δ) * δ := (div_mul_cancel₀ 2 hδ_pos.ne').symm
          _ ≤ (1 + Real.exp s) * (c₂ v_a - c₂ s) :=
              mul_le_mul hexp hdiff hδ_pos.le (by linarith [Real.exp_pos s])
    have hc1_le : c₁ v - c₁ v_a ≤ v - v_a := by
      rcases eq_or_lt_of_le (hvaS.trans hvS) with heq | hlt
      · simp only [heq, sub_self, le_rfl]
      · exact (arsinh_sub_bounds hlt).2
    dsimp only [c₁, c₂, f₂] at hsplit hpart1 hpart2 hc1_le ⊢
    linarith

/-- Forward trapping of the ascending branch from `(-3, c₁ (-3))` strictly below `-Real.pi / 2`
for all `v ≥ -3`, reflecting that `c₂` is bounded below by `-Real.pi / 2` and `f₁` lacks
first-variable strict monotonicity. -/
theorem erratum3_upBranch_lt_neg_pi_div_two :
    let c₁ : ℝ → ℝ := fun v ↦ Real.arsinh v
    let c₂ : ℝ → ℝ := fun v ↦ -Real.arctan v
    let f₁ : ℝ → ℝ → ℝ := fun v γ ↦ (c₁ v - γ) / (1000 * (1 + Real.exp v))
    let f₂ : ℝ → ℝ → ℝ := fun v γ ↦ (1 + Real.exp v) * (γ - c₂ v)
    ∀ v : ℝ, -3 ≤ v → globalUpBranch f₁ f₂ (-3) (c₁ (-3)) v < -Real.pi / 2 := by
  intro c₁ c₂ f₁ f₂ v hv
  have hSys := erratum3_isButterflySystem
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  set γ : ℝ → ℝ := globalUpBranch f₁ f₂ (-3) (c₁ (-3))
  have hγ_cont : Continuous γ :=
    continuous_globalUpBranch hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ (-3) (c₁ (-3))
  have hsub := globalUpBranch_sub_eq_integral hSys.hf₁ hSys.hf₂ hLip continuous_const
    continuous_const hBack hν₁ hν₂ (-3) (c₁ (-3)) (-3) v
  have hself : γ (-3) = c₁ (-3) := globalUpBranch_self f₁ f₂ (-3) (c₁ (-3))
  let g : ℝ → ℝ := fun s ↦ (s + 5) * Real.exp (-s) / 1000
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hint_le : ∫ s in (-3)..v, f₁ s (γ s) ≤ ∫ s in (-3)..v, g s := by
    refine intervalIntegral.integral_mono_on hv
      ((hSys.hf₁.comp (continuous_id.prodMk hγ_cont)).intervalIntegrable (-3) v)
      (hg_cont.intervalIntegrable (-3) v) fun s hs ↦ ?_
    have hγs_le : γ s ≤ c₁ s := globalUpBranch_le_levelCurve hSys le_rfl s hs.1
    have hγs_ge : c₁ (-3) ≤ γ s := by
      have hsub_s := globalUpBranch_sub_eq_integral hSys.hf₁ hSys.hf₂ hLip continuous_const
        continuous_const hBack hν₁ hν₂ (-3) (c₁ (-3)) (-3) s
      have hint_nn : 0 ≤ ∫ r in (-3)..s, f₁ r (γ r) := by
        refine intervalIntegral.integral_nonneg hs.1 fun r hr ↦ ?_
        have hγr_le : γ r ≤ c₁ r := globalUpBranch_le_levelCurve hSys le_rfl r hr.1
        have hden : 0 < 1000 * (1 + Real.exp r) := by
          have hexp : 0 < Real.exp r := Real.exp_pos r
          positivity
        exact div_nonneg (sub_nonneg.mpr hγr_le) hden.le
      dsimp only [γ] at hsub_s hself hint_nn
      linarith
    have hc1_le : c₁ s - c₁ (-3) ≤ s + 3 := by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, sub_self]
        linarith
      · exact (arsinh_sub_bounds hlt).2.trans_eq (by ring)
    have hnum_nn : 0 ≤ c₁ s - γ s := sub_nonneg.mpr hγs_le
    have hnum_le : c₁ s - γ s ≤ s + 5 := by linarith
    have hexp_pos : 0 < 1000 * Real.exp s := by positivity
    have hexp_le : 1000 * Real.exp s ≤ 1000 * (1 + Real.exp s) := by linarith
    calc f₁ s (γ s)
      _ = (c₁ s - γ s) / (1000 * (1 + Real.exp s)) := rfl
      _ ≤ (s + 5) / (1000 * (1 + Real.exp s)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (s + 5) / (1000 * Real.exp s) :=
          div_le_div_of_nonneg_left (by linarith [hs.1]) hexp_pos hexp_le
      _ = g s := by
          dsimp only [g]
          rw [Real.exp_neg]
          ring
  let F : ℝ → ℝ := fun s ↦ -(s + 6) * Real.exp (-s) / 1000
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (g s) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 6)) (-1) s := ((hasDerivAt_id s).add_const 6).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-s) * (-1)) s :=
      (hasDerivAt_neg s).exp
    have h3 : HasDerivAt F
        (((-1) * Real.exp (-s) + -(s + 6) * (Real.exp (-s) * (-1))) / 1000) s :=
      (h1.mul h2).div_const 1000
    have heq : ((-1) * Real.exp (-s) + -(s + 6) * (Real.exp (-s) * (-1))) / 1000 = g s := by
      dsimp only [g]
      ring
    exact (heq ▸ h3 : HasDerivAt F (g s) s)
  have hint_g : ∫ s in (-3)..v, g s = F v - F (-3) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
      (hg_cont.intervalIntegrable (-3) v)
  have hFv_pos : 0 < (v + 6) * Real.exp (-v) / 1000 := by
    have hv6 : 0 < v + 6 := by linarith
    have hexp : 0 < Real.exp (-v) := Real.exp_pos (-v)
    positivity
  have hexp3_lt : Real.exp 3 < 27 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    exact (pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
  have hint_bound : ∫ s in (-3)..v, g s < 81 / 1000 := by
    rw [hint_g]
    have hF3 : F (-3) = -3 * Real.exp 3 / 1000 := by
      dsimp only [F]
      ring_nf
    have hFv : F v = -((v + 6) * Real.exp (-v) / 1000) := by
      dsimp only [F]
      ring
    rw [hF3, hFv]
    linarith
  have hc1_3 : c₁ (-3) < -7 / 4 := arsinh_neg_three_lt
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  dsimp only [γ] at hsub hself hint_le
  linarith

/-- Sharpness obstruction to closing a butterfly periodic orbit when
`∀ γ, StrictMono (fun v ↦ f₁ v γ)` is omitted and `c₂` is bounded below: for `v_{a+} = -3 < 0`,
`globalUpBranch f₁ f₂ (-3) (c₁ (-3)) v_max < -Real.pi / 2` while
`-Real.pi / 2 < c₂ v_{a-} ≤ globalDownBranch f₁ f₂ v_{a-} (c₂ v_{a-}) v_max`, so no
`v_{a-}, v_min, v_x, v_max` with `v_min < -3 < v_x < v_{a-} < v_max` can close a butterfly loop
from the crossing conclusions alone. -/
theorem erratum3_no_butterfly_orbit :
    let c₁ : ℝ → ℝ := fun v ↦ Real.arsinh v
    let c₂ : ℝ → ℝ := fun v ↦ -Real.arctan v
    let f₁ : ℝ → ℝ → ℝ := fun v γ ↦ (c₁ v - γ) / (1000 * (1 + Real.exp v))
    let f₂ : ℝ → ℝ → ℝ := fun v γ ↦ (1 + Real.exp v) * (γ - c₂ v)
    ∀ v_a_minus v_min v_x v_max : ℝ,
      v_min < -3 ∧ -3 < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max →
      globalUpBranch f₁ f₂ (-3) (c₁ (-3)) v_max ≠
        globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus) v_max := by
  intro c₁ c₂ f₁ f₂ v_a_minus v_min v_x v_max hord
  have hSys := erratum3_isButterflySystem
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  have hv_max_gt : v_a_minus < v_max := hord.2.2.2
  have hv_max_ge : -3 ≤ v_max := (hord.2.1.trans (hord.2.2.1.trans hv_max_gt)).le
  have hup_lt : globalUpBranch f₁ f₂ (-3) (c₁ (-3)) v_max < -Real.pi / 2 :=
    erratum3_upBranch_lt_neg_pi_div_two v_max hv_max_ge
  set ζ : ℝ → ℝ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
  have hge_c₂ : ∀ s : ℝ, v_a_minus ≤ s → c₂ s ≤ ζ s := by
    intro s hs
    by_contra! hlt
    rcases eq_or_lt_of_le hs with rfl | hlt_s
    · simp only [ζ, globalDownBranch_self] at hlt
      exact absurd rfl hlt.ne
    · have htrans := globalDownBranch_trans hSys.hf₁ hSys.hf₂ hLip continuous_const
        continuous_const hBack hν₁ hν₂ v_a_minus (c₂ v_a_minus) s v_a_minus
      rw [globalDownBranch_self] at htrans
      have hc2_le : -Real.arctan s ≤ -Real.arctan v_a_minus := hSys.hc₂_anti hlt_s.le
      have hlt' : ζ s < -Real.arctan s := hlt
      have hbar := globalDownBranch_lt_levelCurve hSys hlt_s hlt'.le (hlt'.trans_le hc2_le)
      dsimp only [ζ, c₁, c₂, f₁, f₂] at htrans hbar
      linarith
  have hsub := globalDownBranch_sub_eq_integral hSys.hf₁ hSys.hf₂ hLip continuous_const
    continuous_const hBack hν₁ hν₂ v_a_minus (c₂ v_a_minus) v_a_minus v_max
  have hint_nn : 0 ≤ ∫ s in v_a_minus..v_max, f₂ s (ζ s) := by
    refine intervalIntegral.integral_nonneg hv_max_gt.le fun s hs ↦ ?_
    rw [← hSys.hzero₂ s]
    exact (hSys.hStrict.2 s).monotone (hge_c₂ s hs.1)
  have hself : ζ v_a_minus = c₂ v_a_minus := globalDownBranch_self f₁ f₂ v_a_minus (c₂ v_a_minus)
  have hc2_gt : -Real.pi / 2 < c₂ v_a_minus := by
    dsimp only [c₂]
    linarith [Real.arctan_lt_pi_div_two v_a_minus]
  dsimp only [ζ, c₁, c₂, f₁, f₂] at hsub hself hint_nn hc2_gt hup_lt ⊢
  exact ne_of_lt (by linarith)

end Erratum3

/-! ### Erratum 4: Sign Discrepancy in Multi-Loop Counterexample -/

section Erratum4

/-- Sign discrepancy in the multi-loop counterexample:
for `c₂ v = -8 * Real.sin (6 * Real.pi * v - Real.pi / 8)`, the true negation
`-(c₂ v - γ)` equals `8 * Real.sin (6 * Real.pi * v - Real.pi / 8) + γ`, whereas the printed
formula `f₂_err v γ = 8 * Real.sin (6 * Real.pi * v - Real.pi / 8) - γ` disagrees whenever
`γ ≠ 0` and has negative vertical derivative slope. -/
theorem erratum4_multiloop_sign_discrepancy :
    let c₂ : ℝ → ℝ := fun v ↦ -8 * Real.sin (6 * Real.pi * v - Real.pi / 8)
    let f₂_err : ℝ → ℝ → ℝ := fun v γ ↦ 8 * Real.sin (6 * Real.pi * v - Real.pi / 8) - γ
    (∀ v γ : ℝ, -(c₂ v - γ) = 8 * Real.sin (6 * Real.pi * v - Real.pi / 8) + γ) ∧
    (∀ v γ : ℝ, γ ≠ 0 → f₂_err v γ ≠ -(c₂ v - γ)) ∧
    (∀ v γ₁ γ₂ : ℝ, γ₁ ≠ γ₂ → (f₂_err v γ₁ - f₂_err v γ₂) * (γ₁ - γ₂) < 0) := by
  intro c₂ f₂_err
  refine ⟨fun v γ ↦ ?_, fun v γ hγ heq ↦ ?_, fun v γ₁ γ₂ hne ↦ ?_⟩
  · dsimp only [c₂]
    ring
  · dsimp only [c₂, f₂_err] at heq
    exact hγ (by linarith)
  · have heq : (f₂_err v γ₁ - f₂_err v γ₂) * (γ₁ - γ₂) = -(γ₁ - γ₂) ^ 2 := by
      dsimp only [f₂_err]
      ring
    rw [heq]
    exact neg_neg_iff_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

end Erratum4

end Papers.arxiv_2107_10101
