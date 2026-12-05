module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Chen, Bao-Feng Feng, "General
   bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions",
   arXiv:2111.05718 (v1), https://arxiv.org/abs/2111.05718. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05718.Defs
public import Papers.arxiv_2111_05718.DarkDynamics
public import Papers.arxiv_2111_05718.DarkDynamicsAdvanced
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2111_05718.Bilinearization
import Papers.arxiv_2111_05718.DarkReduction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Dark Soliton Limit and Two-Dark Soliton Expansions

This module formalizes the second half of Section 4.2 of Chen and Feng (`arXiv:2111.05718v1`,
`MTDarkBright20211108.tex:1139-1195`):
1. Algebraic dark soliton (`a₁ → 0`) limit, `η₁₀` shift counterexample and repair, and direct
   verification of `IsMTSolution` (`MTDarkBright20211108.tex:1139-1160`).
2. Two-dark soliton (`N = 2`) tau-function expansion and non-existence of dark bound states
   (`MTDarkBright20211108.tex:1170-1195`).
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix Filter
open scoped Asymptotics Topology

/-! ### 3. Algebraic dark soliton (`a₁ → 0`) and `η₁₀` shift repair -/

/-- Critical imaginary parameter `b₁` for the algebraic dark soliton
(`MTDarkBright20211108.tex:1159`). -/
noncomputable def darkAlgebraicB (σ ρ₁ ρ₂ α : ℝ) : ℝ :=
  α * (1 + σ * ρ₁ * ρ₂ + Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂)))

@[simp]
theorem darkAlgebraicB_apply (σ ρ₁ ρ₂ α : ℝ) :
    darkAlgebraicB σ ρ₁ ρ₂ α =
      α * (1 + σ * ρ₁ * ρ₂ + Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) := by rfl

/-- Moving coordinate `η̂₁` for the algebraic dark soliton (`MTDarkBright20211108.tex:1148`). -/
noncomputable def darkAlgebraicEtaHat (σ ρ₁ ρ₂ α b₁ x₀ x t : ℝ) : ℝ :=
  (ρ₂ / (α * ρ₁)) * x - ((1 + σ * ρ₁ * ρ₂) * α * ρ₁ / (ρ₂ * b₁ ^ 2)) * t + x₀

@[simp]
theorem darkAlgebraicEtaHat_apply (σ ρ₁ ρ₂ α b₁ x₀ x t : ℝ) :
    darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t =
      (ρ₂ / (α * ρ₁)) * x - ((1 + σ * ρ₁ * ρ₂) * α * ρ₁ / (ρ₂ * b₁ ^ 2)) * t + x₀ := by rfl

/-- Algebraic dark soliton component `u` (`MTDarkBright20211108.tex:1152-1153`). -/
noncomputable def darkAlgebraicU (σ ρ₁ ρ₂ α b₁ x₀ x t : ℝ) : ℂ :=
  let ηHat := darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t
  (ρ₁ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t *
    (((ηHat : ℂ) + (I / (2 * (b₁ : ℂ))) * (((α : ℂ) + (b₁ : ℂ)) / ((α : ℂ) - (b₁ : ℂ)))) /
      ((ηHat : ℂ) + I / (2 * (b₁ : ℂ))))

@[simp]
theorem darkAlgebraicU_apply (σ ρ₁ ρ₂ α b₁ x₀ x t : ℝ) :
    darkAlgebraicU σ ρ₁ ρ₂ α b₁ x₀ x t =
      let ηHat := darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t
      (ρ₁ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t *
        (((ηHat : ℂ) + (I / (2 * (b₁ : ℂ))) * (((α : ℂ) + (b₁ : ℂ)) / ((α : ℂ) - (b₁ : ℂ)))) /
          ((ηHat : ℂ) + I / (2 * (b₁ : ℂ)))) := by rfl

/-- Algebraic dark soliton component `v` (`MTDarkBright20211108.tex:1156-1157`). -/
noncomputable def darkAlgebraicV (σ ρ₁ ρ₂ α b₁ x₀ x t : ℝ) : ℂ :=
  let ηHat := darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t
  let r : ℂ := 1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)
  (ρ₂ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t *
    (((ηHat : ℂ) + (I / (2 * (b₁ : ℂ))) *
        (((α : ℂ) * r + (b₁ : ℂ)) / ((α : ℂ) * r - (b₁ : ℂ)))) /
      ((ηHat : ℂ) - I / (2 * (b₁ : ℂ))))

@[simp]
theorem darkAlgebraicV_apply (σ ρ₁ ρ₂ α b₁ x₀ x t : ℝ) :
    darkAlgebraicV σ ρ₁ ρ₂ α b₁ x₀ x t =
      let ηHat := darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t
      let r : ℂ := 1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)
      (ρ₂ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t *
        (((ηHat : ℂ) + (I / (2 * (b₁ : ℂ))) *
            (((α : ℂ) * r + (b₁ : ℂ)) / ((α : ℂ) * r - (b₁ : ℂ)))) /
          ((ηHat : ℂ) - I / (2 * (b₁ : ℂ)))) := by rfl

/-- Counterexample refuting the literal printed `η₁₀ = x₀ - δ'` (`MTDarkBright20211108.tex:1148`):
for `σ = ρ₁ = ρ₂ = α = 1`, `b₁ = 2 + √2`, `x₀ = 1`, `x = t = 0`, `f(a₁) → 1 - exp(2) ≠ 0`
as `a₁ → 0⁺`, so `f(a₁)` is neither `O(a₁)` nor `1 - (1 + 2 a₁ (η̂₁ - i/(2 b₁))) + O(a₁²)`. -/
theorem darkAlgebraic_eta10_literal_counterexample :
    let σ : ℝ := 1
    let ρ₁ : ℝ := 1
    let ρ₂ : ℝ := 1
    let α : ℝ := 1
    let b₁ : ℝ := darkAlgebraicB σ ρ₁ ρ₂ α
    let x₀ : ℝ := 1
    let fLit : ℝ → ℂ := fun a₁ ↦
      multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
        (fun _ ↦ ((x₀ - darkDeltaPrime a₁ b₁ : ℝ) : ℂ)) 0 0
    let fApprox : ℝ → ℂ := fun a₁ ↦
      1 - ((Real.sign a₁ * Real.sign b₁ : ℝ) : ℂ) *
        (1 + 2 * (a₁ : ℂ) * ((darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ 0 0 : ℝ) -
          I / (2 * (b₁ : ℂ))))
    Tendsto fLit (𝓝[>] 0) (𝓝 (1 - (Real.exp 2 : ℂ))) ∧
    (1 - (Real.exp 2 : ℂ) ≠ 0) ∧
    ¬ (fLit =O[𝓝[>] 0] id) ∧
    ¬ ((fun a₁ ↦ fLit a₁ - fApprox a₁) =O[𝓝[>] 0] (fun a₁ : ℝ ↦ a₁ ^ 2)) := by
  intro σ ρ₁ ρ₂ α b₁ x₀ fLit fApprox
  have hb₁_pos : 0 < b₁ := by
    have : b₁ = 2 + Real.sqrt 2 := by dsimp [b₁, darkAlgebraicB, σ, ρ₁, ρ₂, α]; ring_nf
    rw [this]; positivity
  have hev : ∀ᶠ a₁ : ℝ in 𝓝[>] 0, fLit a₁ =
      1 + ((Real.exp 2 : ℝ) : ℂ) * ((-(b₁ : ℂ) + I * (a₁ : ℂ)) /
        ((Real.sqrt (a₁ ^ 2 + b₁ ^ 2) : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with a₁ (ha₁ : 0 < a₁)
    dsimp only [fLit]
    rw [darkOneF_eq]
    have hsp : star ((a₁ : ℂ) + I * (b₁ : ℂ)) = (a₁ : ℂ) - I * (b₁ : ℂ) := by
      change (starRingEnd ℂ) _ = _; simp [conj_ofReal, conj_I]; ring
    have hxi : multiDarkXi σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ))
        ((x₀ - darkDeltaPrime a₁ b₁ : ℝ) : ℂ) 0 0 +
        star (multiDarkXi σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ))
          ((x₀ - darkDeltaPrime a₁ b₁ : ℝ) : ℂ) 0 0) =
        ((2 - 2 * darkDeltaPrime a₁ b₁ : ℝ) : ℂ) := by
      simp only [multiDarkXi_apply, ofReal_zero, mul_zero, zero_div, sub_zero, zero_add]
      change _ + (starRingEnd ℂ) _ = _
      simp only [conj_ofReal, x₀]; push_cast; ring
    have hexp_d : Real.exp (2 - 2 * darkDeltaPrime a₁ b₁) =
        Real.exp 2 * (2 * a₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) := by
      rw [sub_eq_add_neg, Real.exp_add, darkDeltaPrime_apply,
        show -(2 * (1 / 4 * Real.log ((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)))) =
          Real.log (((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2))⁻¹ ^ ((1 : ℝ) / 2)) by
            rw [Real.log_rpow (inv_pos.mpr (by positivity)), Real.log_inv]; ring,
        Real.exp_log (by positivity), ← Real.sqrt_eq_rpow, inv_div,
        Real.sqrt_div (by positivity),
        show 4 * a₁ ^ 2 = (2 * a₁) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁.ne'
    have hrt_c : ((Real.sqrt (a₁ ^ 2 + b₁ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hadd : ((a₁ : ℂ) + I * (b₁ : ℂ)) + ((a₁ : ℂ) - I * (b₁ : ℂ)) = 2 * (a₁ : ℂ) := by ring
    rw [hxi, ← Complex.ofReal_exp, hexp_d, hsp, hadd]
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  have hlim_ratio : Tendsto (fun a₁ : ℝ ↦
      (-(b₁ : ℂ) + I * (a₁ : ℂ)) / ((Real.sqrt (a₁ ^ 2 + b₁ ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-1)) := by
    have hnum : Tendsto (fun a₁ : ℝ ↦ -(b₁ : ℂ) + I * (a₁ : ℂ)) (𝓝[>] 0) (𝓝 (-(b₁ : ℂ))) := by
      have hc : Continuous (fun a₁ : ℝ ↦ -(b₁ : ℂ) + I * (a₁ : ℂ)) :=
        continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hden_r : Tendsto (fun a₁ : ℝ ↦ Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) (𝓝[>] 0) (𝓝 b₁) := by
      have hc : Continuous (fun a₁ : ℝ ↦ Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) :=
        ((continuous_pow 2).add continuous_const).sqrt
      have h0 : Real.sqrt (b₁ ^ 2) = b₁ := Real.sqrt_sq hb₁_pos.le
      simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hdiv := hnum.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hden_r)
      (ofReal_ne_zero.mpr hb₁_pos.ne')
    rwa [neg_div, div_self (ofReal_ne_zero.mpr hb₁_pos.ne')] at hdiv
  have hlim_lit : Tendsto fLit (𝓝[>] 0) (𝓝 (1 - (Real.exp 2 : ℂ))) := by
    rw [tendsto_congr' hev]
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_ratio)
  have hne0 : 1 - (Real.exp 2 : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [sub_re, one_re, ofReal_re, zero_re, sub_eq_zero] at hr
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨hlim_lit, hne0, ?_, ?_⟩
  · intro hbig
    exact hne0 (tendsto_nhds_unique hlim_lit
      (hbig.trans_tendsto (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)))
  · intro hbig
    have hlim_app : Tendsto fApprox (𝓝[>] 0) (𝓝 0) := by
      have hev_app : ∀ᶠ a₁ : ℝ in 𝓝[>] 0, fApprox a₁ =
          -2 * (a₁ : ℂ) * ((darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ 0 0 : ℝ) -
            I / (2 * (b₁ : ℂ))) := by
        filter_upwards [self_mem_nhdsWithin] with a₁ (ha₁ : 0 < a₁)
        dsimp [fApprox]
        rw [Real.sign_of_pos ha₁, Real.sign_of_pos hb₁_pos]
        push_cast; ring
      rw [tendsto_congr' hev_app]
      have hc : Continuous (fun a₁ : ℝ ↦ -2 * (a₁ : ℂ) *
          ((darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ 0 0 : ℝ) - I / (2 * (b₁ : ℂ)))) :=
        (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_diff : Tendsto (fun a₁ ↦ fLit a₁ - fApprox a₁)
        (𝓝[>] 0) (𝓝 (1 - (Real.exp 2 : ℂ))) := by
      simpa using hlim_lit.sub hlim_app
    have hsq_lim : Tendsto (fun a₁ : ℝ ↦ a₁ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    exact hne0 (tendsto_nhds_unique hlim_diff (hbig.trans_tendsto hsq_lim))

private lemma norm_inv_sqrt_one_add_sq_sub_one (u : ℝ) :
    ‖((1 / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) - 1‖ ≤ u ^ 2 := by
  have h1 : 1 ≤ Real.sqrt (1 + u ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  have hpos : 0 < Real.sqrt (1 + u ^ 2) := by linarith
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hid : 1 / Real.sqrt (1 + u ^ 2) - 1 =
      -(u ^ 2 / (Real.sqrt (1 + u ^ 2) * (1 + Real.sqrt (1 + u ^ 2)))) := by
    have hne : Real.sqrt (1 + u ^ 2) ≠ 0 := hpos.ne'
    have hne2 : 1 + Real.sqrt (1 + u ^ 2) ≠ 0 := by linarith
    field_simp; linarith
  rw [hid, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_self (sq_nonneg u) (by nlinarith)

private lemma norm_cayley_pos_sub_linear {d : ℝ} (hd : d ≠ 0) (a : ℝ) :
    ‖((a : ℂ) + I * (d : ℂ)) / ((a : ℂ) - I * (d : ℂ)) -
      (-1 + 2 * I * ((a / d : ℝ) : ℂ))‖ ≤ (2 / d ^ 2) * a ^ 2 := by
  have hden : (a : ℂ) - I * (d : ℂ) ≠ 0 := fun h ↦
    hd (by simpa using congrArg Complex.im h)
  have hdc : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd
  have hid : ((a : ℂ) + I * (d : ℂ)) / ((a : ℂ) - I * (d : ℂ)) -
      (-1 + 2 * I * ((a / d : ℝ) : ℂ)) =
      (-2 * I * (a : ℂ) ^ 2) / ((d : ℂ) * ((a : ℂ) - I * (d : ℂ))) := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [hid, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
    mul_one, Complex.norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  have hnorm_den : |d| * |d| ≤ |d| * ‖(a : ℂ) - I * (d : ℂ)‖ := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg d)
    have hns : Complex.normSq ((a : ℂ) - I * (d : ℂ)) = a ^ 2 + d ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
      ring
    have hsq_le : |d| ^ 2 ≤ ‖(a : ℂ) - I * (d : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hns, sq_abs]
      linarith [sq_nonneg a]
    exact (sq_le_sq₀ (abs_nonneg d) (norm_nonneg _)).mp hsq_le
  calc 2 * a ^ 2 / (|d| * ‖(a : ℂ) - I * (d : ℂ)‖)
      ≤ 2 * a ^ 2 / (|d| * |d|) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hnorm_den
    _ = (2 / d ^ 2) * a ^ 2 := by rw [← sq, sq_abs]; ring

private lemma algebraic_prod_bigO (P E : ℝ → ℂ) (b₁ : ℝ) (c : ℂ) (ηHat K_P K_E δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hP0 : P 0 = 0)
    (hP : ∀ a₁ : ℝ, a₁ ≠ 0 → |a₁| < δ → ‖P a₁ - (-1 - 2 * (a₁ : ℂ) * c)‖ ≤ K_P * a₁ ^ 2)
    (hE : ∀ a₁ : ℝ, a₁ ≠ 0 → |a₁| < δ → ‖E a₁ - (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ))‖ ≤ K_E * a₁ ^ 2) :
    (fun a₁ : ℝ ↦ 1 + ((Real.sign a₁ * Real.sign b₁ : ℝ) : ℂ) * P a₁ * E a₁ -
      (1 - ((Real.sign a₁ * Real.sign b₁ : ℝ) : ℂ) *
        (1 + 2 * (a₁ : ℂ) * ((ηHat : ℂ) + c)))) =O[𝓝 0] (fun a₁ : ℝ ↦ a₁ ^ 2) := by
  have hKP : 0 ≤ K_P := by
    have h := hP (δ / 2) (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h) (by positivity)
  have hKE : 0 ≤ K_E := by
    have h := hE (δ / 2) (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h) (by positivity)
  set K_tot : ℝ := 4 * ‖c‖ * |ηHat| + K_P * (1 + 2 * |ηHat|) + (1 + 2 * ‖c‖) * K_E + K_P * K_E
  refine Asymptotics.isBigO_iff.mpr ⟨K_tot, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ0, fun a₁ ha₁ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ha₁
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a₁)]
  rcases eq_or_ne a₁ 0 with rfl | ha₁_ne
  · simp [hP0]
  · set s : ℂ := ((Real.sign a₁ * Real.sign b₁ : ℝ) : ℂ)
    have hs_norm : ‖s‖ ≤ 1 := by
      dsimp [s]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have habs_sign : ∀ r : ℝ, |Real.sign r| ≤ 1 := fun r ↦ by
        rcases lt_trichotomy r 0 with h | rfl | h
        · simp [Real.sign_of_neg h]
        · simp
        · simp [Real.sign_of_pos h]
      nlinarith [habs_sign a₁, habs_sign b₁, abs_nonneg (Real.sign a₁), abs_nonneg (Real.sign b₁)]
    set R_P := P a₁ - (-1 - 2 * (a₁ : ℂ) * c)
    set R_E := E a₁ - (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ))
    have hid : 1 + s * P a₁ * E a₁ - (1 - s * (1 + 2 * (a₁ : ℂ) * ((ηHat : ℂ) + c))) =
        s * (-4 * c * (ηHat : ℂ) * (a₁ : ℂ) ^ 2 + R_P * (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ)) -
          (1 + 2 * (a₁ : ℂ) * c) * R_E + R_P * R_E) := by
      have hP_eq : P a₁ = -1 - 2 * (a₁ : ℂ) * c + R_P := by dsimp [R_P]; ring
      have hE_eq : E a₁ = 1 + 2 * (a₁ : ℂ) * (ηHat : ℂ) + R_E := by dsimp [R_E]; ring
      rw [hP_eq, hE_eq]; ring
    have ha1 : |a₁| ≤ 1 := (lt_of_lt_of_le ha₁ hδ1).le
    have ha_sq1 : a₁ ^ 2 ≤ 1 := by nlinarith [abs_nonneg a₁, sq_abs a₁]
    have hRP : ‖R_P‖ ≤ K_P * a₁ ^ 2 := hP a₁ ha₁_ne ha₁
    have hRE : ‖R_E‖ ≤ K_E * a₁ ^ 2 := hE a₁ ha₁_ne ha₁
    have h1 : ‖-4 * c * (ηHat : ℂ) * (a₁ : ℂ) ^ 2‖ ≤ 4 * ‖c‖ * |ηHat| * a₁ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ‖R_P * (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ))‖ ≤ K_P * (1 + 2 * |ηHat|) * a₁ ^ 2 := by
      have hb : ‖1 + 2 * (a₁ : ℂ) * (ηHat : ℂ)‖ ≤ 1 + 2 * |ηHat| := by
        calc ‖1 + 2 * (a₁ : ℂ) * (ηHat : ℂ)‖
            ≤ ‖(1 : ℂ)‖ + ‖2 * (a₁ : ℂ) * (ηHat : ℂ)‖ := norm_add_le _ _
          _ = 1 + 2 * |a₁| * |ηHat| := by
              rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 + 2 * |ηHat| := by nlinarith [abs_nonneg ηHat]
      rw [norm_mul]
      calc ‖R_P‖ * ‖1 + 2 * (a₁ : ℂ) * (ηHat : ℂ)‖
          ≤ (K_P * a₁ ^ 2) * (1 + 2 * |ηHat|) :=
            mul_le_mul hRP hb (norm_nonneg _) (by positivity)
        _ = K_P * (1 + 2 * |ηHat|) * a₁ ^ 2 := by ring
    have h3 : ‖(1 + 2 * (a₁ : ℂ) * c) * R_E‖ ≤ (1 + 2 * ‖c‖) * K_E * a₁ ^ 2 := by
      have hb : ‖1 + 2 * (a₁ : ℂ) * c‖ ≤ 1 + 2 * ‖c‖ := by
        calc ‖1 + 2 * (a₁ : ℂ) * c‖
            ≤ ‖(1 : ℂ)‖ + ‖2 * (a₁ : ℂ) * c‖ := norm_add_le _ _
          _ = 1 + 2 * |a₁| * ‖c‖ := by
              rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs]
          _ ≤ 1 + 2 * ‖c‖ := by nlinarith [norm_nonneg c]
      rw [norm_mul]
      calc ‖1 + 2 * (a₁ : ℂ) * c‖ * ‖R_E‖
          ≤ (1 + 2 * ‖c‖) * (K_E * a₁ ^ 2) :=
            mul_le_mul hb hRE (norm_nonneg _) (by positivity)
        _ = (1 + 2 * ‖c‖) * K_E * a₁ ^ 2 := by ring
    have h4 : ‖R_P * R_E‖ ≤ K_P * K_E * a₁ ^ 2 := by
      rw [norm_mul]
      calc ‖R_P‖ * ‖R_E‖
          ≤ (K_P * a₁ ^ 2) * (K_E * a₁ ^ 2) :=
            mul_le_mul hRP hRE (norm_nonneg _) (by positivity)
        _ = K_P * K_E * a₁ ^ 2 * a₁ ^ 2 := by ring
        _ ≤ K_P * K_E * a₁ ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left ha_sq1 (by positivity)
        _ = K_P * K_E * a₁ ^ 2 := by ring
    rw [hid, norm_mul]
    calc ‖s‖ * ‖-4 * c * (ηHat : ℂ) * (a₁ : ℂ) ^ 2 + R_P * (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ)) -
          (1 + 2 * (a₁ : ℂ) * c) * R_E + R_P * R_E‖
        ≤ 1 * (‖-4 * c * (ηHat : ℂ) * (a₁ : ℂ) ^ 2 + R_P * (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ)) -
            (1 + 2 * (a₁ : ℂ) * c) * R_E‖ + ‖R_P * R_E‖) :=
          mul_le_mul hs_norm (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖-4 * c * (ηHat : ℂ) * (a₁ : ℂ) ^ 2 + R_P * (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ))‖ +
            ‖(1 + 2 * (a₁ : ℂ) * c) * R_E‖ + ‖R_P * R_E‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ 1 * (‖-4 * c * (ηHat : ℂ) * (a₁ : ℂ) ^ 2‖ +
            ‖R_P * (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ))‖ +
            ‖(1 + 2 * (a₁ : ℂ) * c) * R_E‖ + ‖R_P * R_E‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ K_tot * a₁ ^ 2 := by
          dsimp [K_tot]; linarith

private lemma algebraic_exp_bound (σ ρ₁ ρ₂ α b₁ x₀ x t : ℝ) (hb₁ : b₁ ≠ 0) :
    let ηHat := darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t
    let ηtilde : ℝ → ℝ := fun a₁ ↦
      (ρ₂ / (α * ρ₁)) * (x - darkVelocity σ ρ₁ ρ₂ α a₁ b₁ * t) + x₀
    let E : ℝ → ℂ := fun a₁ ↦ ((Real.exp (2 * a₁ * ηtilde a₁) : ℝ) : ℂ)
    let M_κ : ℝ := |α * ρ₁ * (1 + σ * ρ₁ * ρ₂) * t| / (|ρ₂| * b₁ ^ 4)
    let B : ℝ := |ηHat| + M_κ
    let K_E : ℝ := 4 * B ^ 2 + 2 * M_κ
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ a₁ : ℝ, |a₁| < δ → ‖E a₁ - (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ))‖ ≤ K_E * a₁ ^ 2 := by
  intro ηHat ηtilde E M_κ B K_E
  have hB : 0 ≤ B := by positivity
  refine ⟨min 1 (if B = 0 then 1 else 1 / (2 * B)), ?_, min_le_left _ _, fun a₁ ha₁ ↦ ?_⟩
  · split_ifs <;> positivity
  · have ha1 : |a₁| ≤ 1 := (lt_of_lt_of_le ha₁ (min_le_left _ _)).le
    have hdiff_eta : |ηtilde a₁ - ηHat| ≤ M_κ * a₁ ^ 2 := by
      by_cases hρ₁ : ρ₁ = 0
      · have h0 : ηtilde a₁ - ηHat = 0 := by
          simp [ηtilde, ηHat, darkAlgebraicEtaHat_apply, darkVelocity_apply, hρ₁]
        rw [h0, abs_zero]; positivity
      by_cases hρ₂ : ρ₂ = 0
      · have h0 : ηtilde a₁ - ηHat = 0 := by
          simp [ηtilde, ηHat, darkAlgebraicEtaHat_apply, darkVelocity_apply, hρ₂]
        rw [h0, abs_zero]; positivity
      by_cases hα : α = 0
      · have h0 : ηtilde a₁ - ηHat = 0 := by
          simp [ηtilde, ηHat, darkAlgebraicEtaHat_apply, darkVelocity_apply, hα]
        rw [h0, abs_zero]; positivity
      simp only [ηtilde, ηHat, darkAlgebraicEtaHat_apply, darkVelocity_apply]
      have hid : (ρ₂ / (α * ρ₁)) *
          (x - α ^ 2 * ρ₁ ^ 2 * (1 + σ * ρ₁ * ρ₂) / (ρ₂ ^ 2 * (a₁ ^ 2 + b₁ ^ 2)) * t) + x₀ -
          ((ρ₂ / (α * ρ₁)) * x - (1 + σ * ρ₁ * ρ₂) * α * ρ₁ / (ρ₂ * b₁ ^ 2) * t + x₀) =
          (α * ρ₁ * (1 + σ * ρ₁ * ρ₂) * t) / (ρ₂ * b₁ ^ 2 * (a₁ ^ 2 + b₁ ^ 2)) * a₁ ^ 2 := by
        have h1 : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
        field_simp; ring
      have hden_abs : |ρ₂ * b₁ ^ 2 * (a₁ ^ 2 + b₁ ^ 2)| = |ρ₂| * b₁ ^ 2 * (a₁ ^ 2 + b₁ ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (sq_pos_iff.mpr hb₁),
          abs_of_pos (by positivity : 0 < a₁ ^ 2 + b₁ ^ 2)]
      rw [hid, abs_mul, abs_div, hden_abs, abs_of_nonneg (sq_nonneg a₁)]
      have hden_le : |ρ₂| * b₁ ^ 4 ≤ |ρ₂| * b₁ ^ 2 * (a₁ ^ 2 + b₁ ^ 2) := by
        have h1 : b₁ ^ 2 ≤ a₁ ^ 2 + b₁ ^ 2 := by linarith [sq_nonneg a₁]
        have h2 : 0 ≤ |ρ₂| * b₁ ^ 2 := by positivity
        calc |ρ₂| * b₁ ^ 4 = (|ρ₂| * b₁ ^ 2) * b₁ ^ 2 := by ring
          _ ≤ (|ρ₂| * b₁ ^ 2) * (a₁ ^ 2 + b₁ ^ 2) := mul_le_mul_of_nonneg_left h1 h2
      have hnum_nn : 0 ≤ |α * ρ₁ * (1 + σ * ρ₁ * ρ₂) * t| := abs_nonneg _
      have hden_pos : 0 < |ρ₂| * b₁ ^ 4 := by positivity
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hnum_nn hden_pos hden_le) (sq_nonneg a₁)
    have hsq1 : a₁ ^ 2 ≤ 1 := by nlinarith [abs_nonneg a₁, sq_abs a₁]
    have heta_bound : |ηtilde a₁| ≤ B := by
      have h1 : |ηtilde a₁| - |ηHat| ≤ |ηtilde a₁ - ηHat| := abs_sub_abs_le_abs_sub _ _
      have h2 : M_κ * a₁ ^ 2 ≤ M_κ := by nlinarith [show 0 ≤ M_κ by positivity]
      dsimp [B]; linarith
    have hw_bound : |2 * a₁ * ηtilde a₁| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      have ha_b : |a₁| < (if B = 0 then 1 else 1 / (2 * B)) :=
        lt_of_lt_of_le ha₁ (min_le_right _ _)
      by_cases hB0 : B = 0
      · have heta0 : |ηtilde a₁| = 0 := le_antisymm (by linarith) (abs_nonneg _)
        rw [heta0, mul_zero]; norm_num
      · simp only [hB0, ↓reduceIte] at ha_b
        have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
        have h1 : |a₁| * (2 * B) < 1 := (lt_div_iff₀ (by positivity)).mp ha_b
        calc 2 * |a₁| * |ηtilde a₁|
            ≤ 2 * |a₁| * B := by gcongr
          _ = |a₁| * (2 * B) := by ring
          _ ≤ 1 := h1.le
    have hexp_tay := Real.abs_exp_sub_one_sub_id_le hw_bound
    have hr_bound : |Real.exp (2 * a₁ * ηtilde a₁) - (1 + 2 * a₁ * ηHat)| ≤ K_E * a₁ ^ 2 := by
      have hid : Real.exp (2 * a₁ * ηtilde a₁) - (1 + 2 * a₁ * ηHat) =
          (Real.exp (2 * a₁ * ηtilde a₁) - 1 - 2 * a₁ * ηtilde a₁) +
            2 * a₁ * (ηtilde a₁ - ηHat) := by ring
      have h1 : |2 * a₁ * (ηtilde a₁ - ηHat)| ≤ 2 * M_κ * a₁ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        calc 2 * |a₁| * |ηtilde a₁ - ηHat|
            ≤ 2 * 1 * (M_κ * a₁ ^ 2) :=
              mul_le_mul (by linarith) hdiff_eta (abs_nonneg _) (by positivity)
          _ = 2 * M_κ * a₁ ^ 2 := by ring
      have h2 : (2 * a₁ * ηtilde a₁) ^ 2 ≤ 4 * B ^ 2 * a₁ ^ 2 := by
        have hsq : ηtilde a₁ ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
        calc (2 * a₁ * ηtilde a₁) ^ 2 = 4 * a₁ ^ 2 * ηtilde a₁ ^ 2 := by ring
          _ ≤ 4 * a₁ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 * B ^ 2 * a₁ ^ 2 := by ring
      rw [hid]
      calc |Real.exp (2 * a₁ * ηtilde a₁) - 1 - 2 * a₁ * ηtilde a₁ + 2 * a₁ * (ηtilde a₁ - ηHat)|
          ≤ |Real.exp (2 * a₁ * ηtilde a₁) - 1 - 2 * a₁ * ηtilde a₁| +
            |2 * a₁ * (ηtilde a₁ - ηHat)| := abs_add_le _ _
        _ ≤ (2 * a₁ * ηtilde a₁) ^ 2 + 2 * M_κ * a₁ ^ 2 := add_le_add hexp_tay h1
        _ ≤ 4 * B ^ 2 * a₁ ^ 2 + 2 * M_κ * a₁ ^ 2 := add_le_add h2 le_rfl
        _ = K_E * a₁ ^ 2 := by dsimp [K_E]; ring
    have hrew : E a₁ - (1 + 2 * (a₁ : ℂ) * (ηHat : ℂ)) =
        ((Real.exp (2 * a₁ * ηtilde a₁) - (1 + 2 * a₁ * ηHat) : ℝ) : ℂ) := by
      dsimp [E]; push_cast; ring
    rw [hrew, Complex.norm_real, Real.norm_eq_abs]
    exact hr_bound

/-- `O(a₁^2)` asymptotic expansion of `multiDarkF 1`, `multiDarkG 1`, and `multiDarkH 1`
as `a₁ → 0` with repaired `η₁₀(a₁) = a₁ x₀ - δ'` (`MTDarkBright20211108.tex:1142-1148`). -/
theorem darkAlgebraic_asymptotic_expansion {σ ρ₁ ρ₂ α b₁ : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0)
    (hb₁ : b₁ ≠ 0) (hbα : b₁ ≠ α) (hbr : b₁ ≠ α * (1 + σ * ρ₁ * ρ₂))
    (x₀ θ₁₀ x t : ℝ) :
    let p₁ : ℝ → ℂ := fun a₁ ↦ (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℝ → ℂ := fun a₁ ↦ ((a₁ * x₀ - darkDeltaPrime a₁ b₁ : ℝ) : ℂ) + I * (θ₁₀ : ℂ)
    let ηHat := darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t
    let sgnProd : ℝ → ℂ := fun a₁ ↦ ((Real.sign a₁ * Real.sign b₁ : ℝ) : ℂ)
    ((fun a₁ ↦ multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t -
      (1 - sgnProd a₁ * (1 + 2 * (a₁ : ℂ) * ((ηHat : ℂ) - I / (2 * (b₁ : ℂ)))))) =O[𝓝 0]
        fun a₁ : ℝ ↦ a₁ ^ 2) ∧
    ((fun a₁ ↦ multiDarkG 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t -
      (1 - sgnProd a₁ * (1 + 2 * (a₁ : ℂ) *
        ((ηHat : ℂ) + (I / (2 * (b₁ : ℂ))) * (((α : ℂ) + (b₁ : ℂ)) / ((α : ℂ) - (b₁ : ℂ)))))))
        =O[𝓝 0] fun a₁ : ℝ ↦ a₁ ^ 2) ∧
    ((fun a₁ ↦ multiDarkH 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t -
      (1 - sgnProd a₁ * (1 + 2 * (a₁ : ℂ) *
        ((ηHat : ℂ) + (I / (2 * (b₁ : ℂ))) *
          (((α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) + (b₁ : ℂ)) /
            ((α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) - (b₁ : ℂ)))))))
        =O[𝓝 0] fun a₁ : ℝ ↦ a₁ ^ 2) := by
  intro p₁ ξ₁₀ ηHat sgnProd
  obtain ⟨δE, hδE0, hδE1, hE_bound⟩ := algebraic_exp_bound σ ρ₁ ρ₂ α b₁ x₀ x t hb₁
  set δ := min δE |b₁|
  have hδ0 : 0 < δ := lt_min hδE0 (abs_pos.mpr hb₁)
  have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) hδE1
  have hδ_b : δ ≤ |b₁| := min_le_right _ _
  have hsgn_b : Real.sign b₁ * b₁ = |b₁| := by
    rcases lt_or_gt_of_ne hb₁ with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  have hsgn_b2 : Real.sign b₁ ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero b₁ hb₁ with h | h <;> simp [h]
  have hrt_factor : ∀ a₁ : ℝ,
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) = |b₁| * Real.sqrt (1 + (a₁ / b₁) ^ 2) := fun a₁ ↦ by
    rw [show a₁ ^ 2 + b₁ ^ 2 = b₁ ^ 2 * (1 + (a₁ / b₁) ^ 2) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  have hexp_split : ∀ a₁ : ℝ, a₁ ≠ 0 →
      Complex.exp (multiDarkXi σ ρ₁ ρ₂ α (p₁ a₁) (ξ₁₀ a₁) x t +
        star (multiDarkXi σ ρ₁ ρ₂ α (p₁ a₁) (ξ₁₀ a₁) x t)) =
      ((2 * |a₁| / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) : ℝ) : ℂ) *
        ((Real.exp (2 * a₁ * ((ρ₂ / (α * ρ₁)) *
          (x - darkVelocity σ ρ₁ ρ₂ α a₁ b₁ * t) + x₀)) : ℝ) : ℂ) := fun a₁ ha₁ ↦ by
    have hxi := multiDarkXi_add_star (σ := σ) hρ₁ hρ₂ hα (by positivity : a₁ ^ 2 + b₁ ^ 2 ≠ 0)
      (a₁ * x₀ - darkDeltaPrime a₁ b₁) θ₁₀ x t
    have heta : 2 * darkEta σ ρ₁ ρ₂ α a₁ b₁ (a₁ * x₀ - darkDeltaPrime a₁ b₁) x t =
        2 * a₁ * ((ρ₂ / (α * ρ₁)) * (x - darkVelocity σ ρ₁ ρ₂ α a₁ b₁ * t) + x₀) -
          2 * darkDeltaPrime a₁ b₁ := by
      simp only [darkEta_apply]; ring
    have hexp_d : Real.exp (-2 * darkDeltaPrime a₁ b₁) =
        2 * |a₁| / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by
      rw [darkDeltaPrime_apply,
        show -2 * (1 / 4 * Real.log ((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2))) =
          Real.log (((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2))⁻¹ ^ ((1 : ℝ) / 2)) by
            rw [Real.log_rpow (inv_pos.mpr (by positivity)), Real.log_inv]; ring,
        Real.exp_log (by positivity), ← Real.sqrt_eq_rpow,
        inv_div, Real.sqrt_div (by positivity),
        show 4 * a₁ ^ 2 = (2 * |a₁|) ^ 2 by rw [mul_pow, sq_abs]; ring,
        Real.sqrt_sq (by positivity)]
    rw [hxi, heta, ← Complex.ofReal_exp, sub_eq_add_neg, Real.exp_add, ← neg_mul, hexp_d]
    push_cast; ring
  have hP1_plus : ∀ a₁ : ℝ, a₁ ≠ 0 →
      (I * star (p₁ a₁) / (p₁ a₁ + star (p₁ a₁))) *
        ((2 * |a₁| / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) : ℝ) : ℂ) =
      sgnProd a₁ * ((1 + I * ((a₁ / b₁ : ℝ) : ℂ)) *
        ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ)) := fun a₁ ha₁ ↦ by
    have hsp : star (p₁ a₁) = (a₁ : ℂ) - I * (b₁ : ℂ) := by
      change (starRingEnd ℂ) _ = _; simp [p₁, conj_ofReal, conj_I]; ring
    have hadd : p₁ a₁ + star (p₁ a₁) = 2 * (a₁ : ℂ) := by rw [hsp]; dsimp [p₁]; ring
    have hsgn_a : Real.sign a₁ * a₁ = |a₁| := by
      rcases lt_or_gt_of_ne ha₁ with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
    rw [hadd, hsp, hrt_factor]
    set rt := Real.sqrt (1 + (a₁ / b₁) ^ 2)
    have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁
    have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁
    have habs_b : ((|b₁| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr hb₁)
    have hrt_c : (rt : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : (Real.sign a₁ : ℂ) * (a₁ : ℂ) = ((|a₁| : ℝ) : ℂ) := by exact_mod_cast hsgn_a
    have h2 : (Real.sign b₁ : ℂ) * (b₁ : ℂ) = ((|b₁| : ℝ) : ℂ) := by exact_mod_cast hsgn_b
    have h3 : (Real.sign b₁ : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn_b2
    dsimp [sgnProd, p₁]; push_cast; field_simp; rw [← h1, ← h2]
    ring_nf; rw [I_sq, h3]; ring
  have hP1_minus : ∀ a₁ : ℝ, a₁ ≠ 0 →
      (I * p₁ a₁ / (p₁ a₁ + star (p₁ a₁))) *
        ((2 * |a₁| / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) : ℝ) : ℂ) =
      sgnProd a₁ * ((-(1 - I * ((a₁ / b₁ : ℝ) : ℂ))) *
        ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ)) := fun a₁ ha₁ ↦ by
    have hsp : star (p₁ a₁) = (a₁ : ℂ) - I * (b₁ : ℂ) := by
      change (starRingEnd ℂ) _ = _; simp [p₁, conj_ofReal, conj_I]; ring
    have hadd : p₁ a₁ + star (p₁ a₁) = 2 * (a₁ : ℂ) := by rw [hsp]; dsimp [p₁]; ring
    have hsgn_a : Real.sign a₁ * a₁ = |a₁| := by
      rcases lt_or_gt_of_ne ha₁ with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
    rw [hadd, hrt_factor]
    set rt := Real.sqrt (1 + (a₁ / b₁) ^ 2)
    have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁
    have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁
    have habs_b : ((|b₁| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr hb₁)
    have hrt_c : (rt : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : (Real.sign a₁ : ℂ) * (a₁ : ℂ) = ((|a₁| : ℝ) : ℂ) := by exact_mod_cast hsgn_a
    have h2 : (Real.sign b₁ : ℂ) * (b₁ : ℂ) = ((|b₁| : ℝ) : ℂ) := by exact_mod_cast hsgn_b
    have h3 : (Real.sign b₁ : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn_b2
    dsimp [sgnProd, p₁]; push_cast; field_simp; rw [← h1, ← h2]
    ring_nf; rw [I_sq, h3]; ring
  have hP1_bound : ∀ a₁ : ℝ, |a₁| < δ →
      ‖(1 + I * ((a₁ / b₁ : ℝ) : ℂ)) * ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ) -
        (1 + I * ((a₁ / b₁ : ℝ) : ℂ))‖ ≤ (2 / b₁ ^ 2) * a₁ ^ 2 := fun a₁ ha₁ ↦ by
    set R1 : ℂ := ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ) - 1
    set L1 : ℂ := 1 + I * ((a₁ / b₁ : ℝ) : ℂ)
    have hid : L1 * ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ) - L1 = L1 * R1 := by
      dsimp [L1, R1]; ring
    have hab_le : |a₁ / b₁| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hb₁)]
      exact (lt_of_lt_of_le ha₁ hδ_b).le
    have hn1 : ‖L1‖ ≤ 2 := by
      calc ‖L1‖
          ≤ ‖(1 : ℂ)‖ + ‖I * ((a₁ / b₁ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = 1 + |a₁ / b₁| := by
            rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 := by linarith
    rw [hid, norm_mul]
    calc ‖L1‖ * ‖R1‖
        ≤ 2 * (a₁ / b₁) ^ 2 :=
          mul_le_mul hn1 (norm_inv_sqrt_one_add_sq_sub_one (a₁ / b₁)) (norm_nonneg _) (by norm_num)
      _ = (2 / b₁ ^ 2) * a₁ ^ 2 := by ring
  have hgh_general : ∀ γ : ℝ, b₁ ≠ γ →
      (fun a₁ ↦ 1 + (I * star (p₁ a₁) / (p₁ a₁ + star (p₁ a₁))) *
          ((p₁ a₁ - I * (γ : ℂ)) / (star (p₁ a₁) + I * (γ : ℂ))) *
          Complex.exp (multiDarkXi σ ρ₁ ρ₂ α (p₁ a₁) (ξ₁₀ a₁) x t +
            star (multiDarkXi σ ρ₁ ρ₂ α (p₁ a₁) (ξ₁₀ a₁) x t)) -
        (1 - sgnProd a₁ * (1 + 2 * (a₁ : ℂ) *
          ((ηHat : ℂ) + (I / (2 * (b₁ : ℂ))) * (((γ : ℂ) + (b₁ : ℂ)) / ((γ : ℂ) - (b₁ : ℂ)))))))
        =O[𝓝 0] (fun a₁ : ℝ ↦ a₁ ^ 2) := by
    intro γ hbγ
    set d := b₁ - γ
    have hd : d ≠ 0 := sub_ne_zero.mpr hbγ
    set P : ℝ → ℂ := fun a₁ ↦ if a₁ = 0 then 0 else
      ((1 + I * ((a₁ / b₁ : ℝ) : ℂ)) * ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ)) *
        (((a₁ : ℂ) + I * (d : ℂ)) / ((a₁ : ℂ) - I * (d : ℂ)))
    set c : ℂ := (I / (2 * (b₁ : ℂ))) * (((γ : ℂ) + (b₁ : ℂ)) / ((γ : ℂ) - (b₁ : ℂ)))
    set K1 : ℝ := 2 / b₁ ^ 2
    set K2 : ℝ := 2 / d ^ 2
    set K_P : ℝ := K1 * (1 + 2 / |d|) + 2 * K2 + K1 * K2 + 2 / (|b₁| * |d|)
    have hP_bound : ∀ a₁ : ℝ, a₁ ≠ 0 → |a₁| < δ →
        ‖P a₁ - (-1 - 2 * (a₁ : ℂ) * c)‖ ≤ K_P * a₁ ^ 2 := fun a₁ ha₁_ne ha₁ ↦ by
      simp only [P, ha₁_ne, ↓reduceIte]
      set P1 : ℂ := (1 + I * ((a₁ / b₁ : ℝ) : ℂ)) * ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ)
      set L1 : ℂ := 1 + I * ((a₁ / b₁ : ℝ) : ℂ)
      set P2 : ℂ := ((a₁ : ℂ) + I * (d : ℂ)) / ((a₁ : ℂ) - I * (d : ℂ))
      set L2 : ℂ := -1 + 2 * I * ((a₁ / d : ℝ) : ℂ)
      have hid : P1 * P2 - (-1 - 2 * (a₁ : ℂ) * c) =
          (P1 - L1) * L2 + L1 * (P2 - L2) + (P1 - L1) * (P2 - L2) +
            (L1 * L2 - (-1 - 2 * (a₁ : ℂ) * c)) := by ring
      have hL1L2 : L1 * L2 - (-1 - 2 * (a₁ : ℂ) * c) =
          -2 * ((a₁ ^ 2 / (b₁ * d) : ℝ) : ℂ) := by
        have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁
        have hdc1 : (b₁ : ℂ) - (γ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hbγ)
        have hdc2 : (γ : ℂ) - (b₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hbγ.symm)
        dsimp [L1, L2, c, d]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
      have ha_le1 : |a₁| ≤ 1 := (lt_of_lt_of_le ha₁ hδ1).le
      have hab_le : |a₁ / b₁| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr hb₁)]
        exact (lt_of_lt_of_le ha₁ hδ_b).le
      have hL1_b : ‖L1‖ ≤ 2 := by
        calc ‖L1‖
            ≤ ‖(1 : ℂ)‖ + ‖I * ((a₁ / b₁ : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = 1 + |a₁ / b₁| := by
              rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 := by linarith
      have hL2_b : ‖L2‖ ≤ 1 + 2 / |d| := by
        calc ‖L2‖
            ≤ ‖(-1 : ℂ)‖ + ‖2 * I * ((a₁ / d : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = 1 + 2 * (|a₁| / |d|) := by
              rw [norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
          _ ≤ 1 + 2 * (1 / |d|) := by gcongr
          _ = 1 + 2 / |d| := by ring
      have hR1 : ‖P1 - L1‖ ≤ K1 * a₁ ^ 2 := hP1_bound a₁ ha₁
      have hR2 : ‖P2 - L2‖ ≤ K2 * a₁ ^ 2 := norm_cayley_pos_sub_linear hd a₁
      have ha_sq1 : a₁ ^ 2 ≤ 1 := by nlinarith [abs_nonneg a₁, sq_abs a₁]
      have hT1 : ‖(P1 - L1) * L2‖ ≤ K1 * (1 + 2 / |d|) * a₁ ^ 2 := by
        rw [norm_mul]
        calc ‖P1 - L1‖ * ‖L2‖
            ≤ (K1 * a₁ ^ 2) * (1 + 2 / |d|) := mul_le_mul hR1 hL2_b (norm_nonneg _) (by positivity)
          _ = K1 * (1 + 2 / |d|) * a₁ ^ 2 := by ring
      have hT2 : ‖L1 * (P2 - L2)‖ ≤ 2 * K2 * a₁ ^ 2 := by
        rw [norm_mul]
        calc ‖L1‖ * ‖P2 - L2‖
            ≤ 2 * (K2 * a₁ ^ 2) := mul_le_mul hL1_b hR2 (norm_nonneg _) (by positivity)
          _ = 2 * K2 * a₁ ^ 2 := by ring
      have hT3 : ‖(P1 - L1) * (P2 - L2)‖ ≤ K1 * K2 * a₁ ^ 2 := by
        rw [norm_mul]
        calc ‖P1 - L1‖ * ‖P2 - L2‖
            ≤ (K1 * a₁ ^ 2) * (K2 * a₁ ^ 2) := mul_le_mul hR1 hR2 (norm_nonneg _) (by positivity)
          _ = K1 * K2 * a₁ ^ 2 * a₁ ^ 2 := by ring
          _ ≤ K1 * K2 * a₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left ha_sq1 (by positivity)
          _ = K1 * K2 * a₁ ^ 2 := by ring
      have hT4 : ‖L1 * L2 - (-1 - 2 * (a₁ : ℂ) * c)‖ ≤ (2 / (|b₁| * |d|)) * a₁ ^ 2 := by
        rw [hL1L2, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_pow, sq_abs, abs_mul]
        ring_nf; rfl
      rw [hid]
      calc ‖(P1 - L1) * L2 + L1 * (P2 - L2) + (P1 - L1) * (P2 - L2) +
            (L1 * L2 - (-1 - 2 * (a₁ : ℂ) * c))‖
          ≤ ‖(P1 - L1) * L2 + L1 * (P2 - L2) + (P1 - L1) * (P2 - L2)‖ +
            ‖L1 * L2 - (-1 - 2 * (a₁ : ℂ) * c)‖ := norm_add_le _ _
        _ ≤ ‖(P1 - L1) * L2 + L1 * (P2 - L2)‖ + ‖(P1 - L1) * (P2 - L2)‖ +
            ‖L1 * L2 - (-1 - 2 * (a₁ : ℂ) * c)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖(P1 - L1) * L2‖ + ‖L1 * (P2 - L2)‖ + ‖(P1 - L1) * (P2 - L2)‖ +
            ‖L1 * L2 - (-1 - 2 * (a₁ : ℂ) * c)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ K_P * a₁ ^ 2 := by dsimp [K_P]; linarith
    have hbig := algebraic_prod_bigO P _ b₁ c ηHat K_P _ δ hδ0 hδ1 (by simp [P]) hP_bound
      (fun a₁ _ ha₁ ↦ hE_bound a₁ (lt_of_lt_of_le ha₁ (min_le_left _ _)))
    refine hbig.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with a₁
    rcases eq_or_ne a₁ 0 with rfl | ha₁_ne
    · have hp0 : p₁ 0 + star (p₁ 0) = 0 := by
        change ((0 : ℂ) + I * (b₁ : ℂ)) + (starRingEnd ℂ) ((0 : ℂ) + I * (b₁ : ℂ)) = 0
        simp [conj_ofReal, conj_I]
      rw [hp0]; simp [sgnProd]
    · have hcay : (p₁ a₁ - I * (γ : ℂ)) / (star (p₁ a₁) + I * (γ : ℂ)) =
          ((a₁ : ℂ) + I * (d : ℂ)) / ((a₁ : ℂ) - I * (d : ℂ)) := by
        have hsp : star (p₁ a₁) = (a₁ : ℂ) - I * (b₁ : ℂ) := by
          change (starRingEnd ℂ) _ = _; simp [p₁, conj_ofReal, conj_I]; ring
        rw [hsp]; dsimp [p₁, d]; push_cast; ring_nf
      rw [hexp_split a₁ ha₁_ne, hcay]
      have hreord : (I * star (p₁ a₁) / (p₁ a₁ + star (p₁ a₁))) *
          (((a₁ : ℂ) + I * (d : ℂ)) / ((a₁ : ℂ) - I * (d : ℂ))) *
          (((2 * |a₁| / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) : ℝ) : ℂ) *
            ((Real.exp (2 * a₁ * ((ρ₂ / (α * ρ₁)) *
              (x - darkVelocity σ ρ₁ ρ₂ α a₁ b₁ * t) + x₀)) : ℝ) : ℂ)) =
          ((I * star (p₁ a₁) / (p₁ a₁ + star (p₁ a₁))) *
            ((2 * |a₁| / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) : ℝ) : ℂ)) *
          (((a₁ : ℂ) + I * (d : ℂ)) / ((a₁ : ℂ) - I * (d : ℂ))) *
          ((Real.exp (2 * a₁ * ((ρ₂ / (α * ρ₁)) *
            (x - darkVelocity σ ρ₁ ρ₂ α a₁ b₁ * t) + x₀)) : ℝ) : ℂ) := by ring
      rw [hreord, hP1_plus a₁ ha₁_ne]
      simp only [P, sgnProd, ha₁_ne, ↓reduceIte]
      ring
  refine ⟨?_, ?_, ?_⟩
  · set P_f : ℝ → ℂ := fun a₁ ↦ if a₁ = 0 then 0 else
      (-(1 - I * ((a₁ / b₁ : ℝ) : ℂ))) * ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ)
    set c_f : ℂ := -I / (2 * (b₁ : ℂ))
    have hPf_bound : ∀ a₁ : ℝ, a₁ ≠ 0 → |a₁| < δ →
        ‖P_f a₁ - (-1 - 2 * (a₁ : ℂ) * c_f)‖ ≤ (2 / b₁ ^ 2) * a₁ ^ 2 := fun a₁ ha₁_ne ha₁ ↦ by
      simp only [P_f, ha₁_ne, ↓reduceIte]
      have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁
      have hid : (-(1 - I * ((a₁ / b₁ : ℝ) : ℂ))) * ((1 / Real.sqrt (1 + (a₁ / b₁) ^ 2) : ℝ) : ℂ) -
          (-1 - 2 * (a₁ : ℂ) * c_f) =
          -((1 + I * (((-a₁) / b₁ : ℝ) : ℂ)) *
            ((1 / Real.sqrt (1 + ((-a₁) / b₁) ^ 2) : ℝ) : ℂ) -
            (1 + I * (((-a₁) / b₁ : ℝ) : ℂ))) := by
        dsimp [c_f]; push_cast; field_simp; ring
      rw [hid, norm_neg]
      have h := hP1_bound (-a₁) (by rwa [abs_neg])
      rwa [neg_sq] at h
    have hbig := algebraic_prod_bigO P_f _ b₁ c_f ηHat (2 / b₁ ^ 2) _ δ hδ0 hδ1
      (by simp [P_f]) hPf_bound
      (fun a₁ _ ha₁ ↦ hE_bound a₁ (lt_of_lt_of_le ha₁ (min_le_left _ _)))
    refine hbig.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with a₁
    rw [darkOneF_eq]
    rcases eq_or_ne a₁ 0 with rfl | ha₁_ne
    · have hp0 : p₁ 0 + star (p₁ 0) = 0 := by
        change ((0 : ℂ) + I * (b₁ : ℂ)) + (starRingEnd ℂ) ((0 : ℂ) + I * (b₁ : ℂ)) = 0
        simp [conj_ofReal, conj_I]
      rw [hp0]; simp [sgnProd]
    · rw [hexp_split a₁ ha₁_ne, ← mul_assoc, hP1_minus a₁ ha₁_ne]
      simp only [P_f, sgnProd, c_f, ha₁_ne, ↓reduceIte]
      ring
  · simpa only [darkOneG_eq] using hgh_general α hbα
  · have hcast : I * ((α * (1 + σ * ρ₁ * ρ₂) : ℝ) : ℂ) =
        I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) := by push_cast; ring
    have h := hgh_general (α * (1 + σ * ρ₁ * ρ₂)) hbr
    refine h.congr' (Eventually.of_forall fun a₁ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [darkOneH_eq, hcast]
    push_cast; ring

/-- Convergence of the `1`-dark soliton `(u, v)` to the algebraic dark soliton
`(darkAlgebraicU, darkAlgebraicV)` as `a₁ → 0` with `0 < a₁ * b₁`
(`MTDarkBright20211108.tex:1149-1158`). -/
theorem darkAlgebraic_tendsto {σ ρ₁ ρ₂ α b₁ : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0)
    (hb₁ : b₁ ≠ 0) (hbα : b₁ ≠ α) (hbr : b₁ ≠ α * (1 + σ * ρ₁ * ρ₂))
    (x₀ θ₁₀ x t : ℝ) :
    let p₁ : ℝ → ℂ := fun a₁ ↦ (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℝ → ℂ := fun a₁ ↦ ((a₁ * x₀ - darkDeltaPrime a₁ b₁ : ℝ) : ℂ) + I * (θ₁₀ : ℂ)
    Tendsto (fun a₁ ↦ multiDarkU 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t)
      (𝓝[{a₁ : ℝ | 0 < a₁ * b₁}] 0) (𝓝 (darkAlgebraicU σ ρ₁ ρ₂ α b₁ x₀ x t)) ∧
    Tendsto (fun a₁ ↦ multiDarkV 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t)
      (𝓝[{a₁ : ℝ | 0 < a₁ * b₁}] 0) (𝓝 (darkAlgebraicV σ ρ₁ ρ₂ α b₁ x₀ x t)) := by
  intro p₁ ξ₁₀
  obtain ⟨hF, hG, hH⟩ :=
    darkAlgebraic_asymptotic_expansion hρ₁ hρ₂ hα hb₁ hbα hbr x₀ θ₁₀ x t
  dsimp only at hF hG hH
  set ηHat := darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t
  set zF : ℂ := (ηHat : ℂ) - I / (2 * (b₁ : ℂ))
  set zG : ℂ := (ηHat : ℂ) +
    (I / (2 * (b₁ : ℂ))) * (((α : ℂ) + (b₁ : ℂ)) / ((α : ℂ) - (b₁ : ℂ)))
  set zH : ℂ := (ηHat : ℂ) + (I / (2 * (b₁ : ℂ))) *
    (((α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) + (b₁ : ℂ)) /
      ((α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) - (b₁ : ℂ)))
  let l := 𝓝[{a₁ : ℝ | 0 < a₁ * b₁}] (0 : ℝ)
  have h_id_lim : Tendsto (fun a₁ : ℝ ↦ (a₁ : ℂ)) l (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_ratio_lim : ∀ (num : ℝ → ℂ) (z : ℂ),
      ((fun a₁ ↦ num a₁ - (1 - ((Real.sign a₁ * Real.sign b₁ : ℝ) : ℂ) *
        (1 + 2 * (a₁ : ℂ) * z))) =O[𝓝 0] (fun a₁ : ℝ ↦ a₁ ^ 2)) →
      Tendsto (fun a₁ ↦ num a₁ / (-2 * (a₁ : ℂ))) l (𝓝 z) := by
    intro num z hbig
    have hbig_l := hbig.mono (nhdsWithin_le_nhds (s := {a₁ : ℝ | 0 < a₁ * b₁}))
    have hev : ∀ᶠ a₁ : ℝ in l, num a₁ / (-2 * (a₁ : ℂ)) - z =
        (num a₁ - (1 - ((Real.sign a₁ * Real.sign b₁ : ℝ) : ℂ) *
          (1 + 2 * (a₁ : ℂ) * z))) / (-2 * (a₁ : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with a₁ (ha₁ : 0 < a₁ * b₁)
      have ha₁_ne : a₁ ≠ 0 := left_ne_zero_of_mul ha₁.ne'
      have hsgn : Real.sign a₁ * Real.sign b₁ = 1 := by
        rcases lt_or_gt_of_ne hb₁ with hb | hb
        · have ha : a₁ < 0 := neg_of_mul_pos_left ha₁ hb.le
          rw [Real.sign_of_neg ha, Real.sign_of_neg hb]; ring
        · have ha : 0 < a₁ := pos_of_mul_pos_left ha₁ hb.le
          rw [Real.sign_of_pos ha, Real.sign_of_pos hb, one_mul]
      rw [hsgn]
      have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁_ne
      push_cast; field_simp; ring
    have hdiv_big : (fun a₁ : ℝ ↦ (num a₁ - (1 - ((Real.sign a₁ * Real.sign b₁ : ℝ) : ℂ) *
        (1 + 2 * (a₁ : ℂ) * z))) / (-2 * (a₁ : ℂ))) =O[l] (fun a₁ : ℝ ↦ a₁) := by
      have h_id_big : (fun a₁ : ℝ ↦ (-2 * (a₁ : ℂ))⁻¹) =O[l] (fun a₁ : ℝ ↦ a₁⁻¹) := by
        refine Asymptotics.isBigO_iff.mpr ⟨1 / 2, Eventually.of_forall fun a₁ ↦ ?_⟩
        rw [norm_inv, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, mul_inv]
        ring_nf; rfl
      have hmul := hbig_l.mul h_id_big
      refine hmul.congr' (Eventually.of_forall fun a₁ ↦ div_eq_mul_inv _ _) ?_
      filter_upwards [self_mem_nhdsWithin] with a₁ (ha₁ : 0 < a₁ * b₁)
      have ha₁_ne : a₁ ≠ 0 := left_ne_zero_of_mul ha₁.ne'
      field_simp
    have ht0 : Tendsto (fun a₁ : ℝ ↦ num a₁ / (-2 * (a₁ : ℂ)) - z) l (𝓝 0) :=
      (tendsto_congr' hev).mpr (hdiv_big.trans_tendsto
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    simpa using ht0.add_const z
  have hF_lim := h_ratio_lim _ zF hF
  have hG_lim := h_ratio_lim _ zG hG
  have hH_lim := h_ratio_lim _ zH hH
  have hFStar_lim : Tendsto (fun a₁ ↦
      multiDarkFStar 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t / (-2 * (a₁ : ℂ)))
      l (𝓝 (star zF)) := by
    have hconj : Tendsto (fun a₁ : ℝ ↦ star (multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁)
        (fun _ ↦ ξ₁₀ a₁) x t / (-2 * (a₁ : ℂ)))) l (𝓝 (star zF)) :=
      continuous_star.continuousAt.tendsto.comp hF_lim
    refine hconj.congr' (Eventually.of_forall fun a₁ ↦ ?_)
    dsimp only
    rw [star_div₀, ← multiDarkFStar_eq_star_multiDarkF]
    congr 1
    change (starRingEnd ℂ) (-2 * (a₁ : ℂ)) = -2 * (a₁ : ℂ)
    simp [conj_ofReal, map_ofNat]
  have hzF_ne : zF ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁
    have him' : (zF).im = -1 / (2 * b₁) := by
      dsimp [zF]; rw [show I / (2 * (b₁ : ℂ)) = ((1 / (2 * b₁) : ℝ) : ℂ) * I by
        push_cast; field_simp]
      simp; ring
    rw [him', zero_im] at him
    rcases div_eq_zero_iff.mp him with h1 | h2
    · linarith
    · exact hb₁ (by linarith)
  have hzFStar_ne : star zF ≠ 0 := star_ne_zero.mpr hzF_ne
  constructor
  · have hevU : ∀ᶠ a₁ : ℝ in l,
        multiDarkU 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t =
        (ρ₁ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t *
          ((multiDarkG 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t / (-2 * (a₁ : ℂ))) /
            (multiDarkFStar 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t /
              (-2 * (a₁ : ℂ)))) := by
      filter_upwards [self_mem_nhdsWithin] with a₁ (ha₁ : 0 < a₁ * b₁)
      have ha₁c : (-2 * (a₁ : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (left_ne_zero_of_mul ha₁.ne'))
      rw [multiDarkU_apply, div_div_div_cancel_right₀ ha₁c]; ring
    rw [tendsto_congr' hevU]
    have hdiv := hG_lim.div hFStar_lim hzFStar_ne
    have hmul := (tendsto_const_nhds (x := (ρ₁ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t)).mul hdiv
    have hstar_zF : star zF = (ηHat : ℂ) + I / (2 * (b₁ : ℂ)) := by
      change (starRingEnd ℂ) ((ηHat : ℂ) - I / (2 * (b₁ : ℂ))) = _
      simp [conj_ofReal, conj_I, map_ofNat, sub_eq_add_neg]; ring
    rwa [hstar_zF, ← darkAlgebraicU_apply] at hmul
  · have hevV : ∀ᶠ a₁ : ℝ in l,
        multiDarkV 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t =
        (ρ₂ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t *
          ((multiDarkH 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t / (-2 * (a₁ : ℂ))) /
            (multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁ a₁) (fun _ ↦ ξ₁₀ a₁) x t /
              (-2 * (a₁ : ℂ)))) := by
      filter_upwards [self_mem_nhdsWithin] with a₁ (ha₁ : 0 < a₁ * b₁)
      have ha₁c : (-2 * (a₁ : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (left_ne_zero_of_mul ha₁.ne'))
      rw [multiDarkV_apply, div_div_div_cancel_right₀ ha₁c]; ring
    rw [tendsto_congr' hevV]
    have hdiv := hH_lim.div hF_lim hzF_ne
    have hmul := (tendsto_const_nhds (x := (ρ₂ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t)).mul hdiv
    rwa [← darkAlgebraicV_apply] at hmul

/-- Direct verification that the algebraic dark soliton `(darkAlgebraicU, darkAlgebraicV)`
solves the massive Thirring model `IsMTSolution σ` (`MTDarkBright20211108.tex:1150-1159`). -/
theorem darkAlgebraic_isMTSolution {σ ρ₁ ρ₂ α : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0)
    (hdisc : 0 < σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂)) (x₀ : ℝ) :
    let b₁ := darkAlgebraicB σ ρ₁ ρ₂ α
    IsMTSolution σ (darkAlgebraicU σ ρ₁ ρ₂ α b₁ x₀) (darkAlgebraicV σ ρ₁ ρ₂ α b₁ x₀) := by
  intro b₁
  set s := σ * ρ₁ * ρ₂
  set r := 1 + s
  have hrt_pos : 0 < Real.sqrt (s * r) := Real.sqrt_pos.mpr hdisc
  have hrt_sq : Real.sqrt (s * r) ^ 2 = s * r := Real.sq_sqrt hdisc.le
  have hb_sub_r : b₁ - α * r = α * Real.sqrt (s * r) := by
    dsimp [b₁, darkAlgebraicB, s, r]; ring
  have hb_quad : (b₁ - α * r) ^ 2 = s * r * α ^ 2 := by
    rw [hb_sub_r, mul_pow, hrt_sq]; ring
  have hr_ne : r ≠ 0 := fun h ↦ by rw [h, mul_zero] at hdisc; exact lt_irrefl 0 hdisc
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_mul] at hdisc; exact lt_irrefl 0 hdisc
  have hb₁_ne : b₁ ≠ 0 := by
    have h2b : b₁ ^ 2 = α * r * (2 * b₁ - α) := by
      have hsr : s * r = r ^ 2 - r := by dsimp [r]; ring
      rw [hsr] at hb_quad
      linear_combination hb_quad
    intro h
    rw [h, zero_pow two_ne_zero, mul_zero, zero_sub] at h2b
    have h1 : α ^ 2 * r = 0 := by linear_combination h2b
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hα (sq_eq_zero_iff.mp h2)
    · exact hr_ne h2
  have hbα : b₁ ≠ α := by
    intro h
    have hb_sub_a : b₁ - α = α * (s + Real.sqrt (s * r)) := by
      dsimp [b₁, darkAlgebraicB, s, r]; ring
    rw [h, sub_self] at hb_sub_a
    rcases mul_eq_zero.mp hb_sub_a.symm with h1 | h1
    · exact hα h1
    · have hsq : Real.sqrt (s * r) ^ 2 = (-s) ^ 2 := by rw [show Real.sqrt (s * r) = -s by linarith]
      rw [hrt_sq, neg_sq] at hsq
      have h1' : s = 0 := by dsimp [r] at hsq; linarith
      exact hs_ne h1'
  have hbr : b₁ ≠ α * r := fun h ↦ by
    rw [h, sub_self] at hb_sub_r
    rcases mul_eq_zero.mp hb_sub_r.symm with h1 | h1
    · exact hα h1
    · exact hrt_pos.ne' h1
  set c_x : ℝ := ρ₂ / (α * ρ₁)
  set c_t : ℝ := -((1 + σ * ρ₁ * ρ₂) * α * ρ₁ / (ρ₂ * b₁ ^ 2))
  set k_g : ℂ := (I / (2 * (b₁ : ℂ))) * (((α : ℂ) + (b₁ : ℂ)) / ((α : ℂ) - (b₁ : ℂ)))
  set k_h : ℂ := (I / (2 * (b₁ : ℂ))) *
    (((α : ℂ) * (r : ℂ) + (b₁ : ℂ)) / ((α : ℂ) * (r : ℂ) - (b₁ : ℂ)))
  let fAlg : ℝ → ℝ → ℂ := fun x t ↦
    (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t : ℂ) - I / (2 * (b₁ : ℂ))
  let gAlg : ℝ → ℝ → ℂ := fun x t ↦
    (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t : ℂ) + k_g
  let hAlg : ℝ → ℝ → ℂ := fun x t ↦
    (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t : ℂ) + k_h
  have heta_dx : ∀ x t : ℝ,
      HasDerivAt (fun s ↦ (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ s t : ℂ)) (c_x : ℂ) x := by
    intro x t
    have h1 : HasDerivAt (fun s : ℝ ↦ c_x * s + (c_t * t + x₀)) c_x x := by
      simpa using ((hasDerivAt_id x).const_mul c_x).add_const (c_t * t + x₀)
    convert h1.ofReal_comp using 1
    ext s'; congr 1; simp only [darkAlgebraicEtaHat_apply, c_x, c_t]; ring
  have heta_dt : ∀ x t : ℝ,
      HasDerivAt (fun s ↦ (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x s : ℂ)) (c_t : ℂ) t := by
    intro x t
    have h1 : HasDerivAt (fun s : ℝ ↦ c_t * s + (c_x * x + x₀)) c_t t := by
      simpa using ((hasDerivAt_id t).const_mul c_t).add_const (c_x * x + x₀)
    convert h1.ofReal_comp using 1
    ext s'; congr 1; simp only [darkAlgebraicEtaHat_apply, c_x, c_t]; ring
  have hfx : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ fAlg s t) x := fun x t ↦
    ((heta_dx x t).sub_const _).differentiableAt
  have hft : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ fAlg x s) t := fun x t ↦
    ((heta_dt x t).sub_const _).differentiableAt
  have hgx : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ gAlg s t) x := fun x t ↦
    ((heta_dx x t).add_const _).differentiableAt
  have hht : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ hAlg x s) t := fun x t ↦
    ((heta_dt x t).add_const _).differentiableAt
  have hf0 : ∀ x t : ℝ, fAlg x t ≠ 0 := fun x t h ↦ by
    have him := congrArg Complex.im h
    have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁_ne
    have him' : (fAlg x t).im = -1 / (2 * b₁) := by
      dsimp [fAlg]
      rw [show I / (2 * (b₁ : ℂ)) = ((1 / (2 * b₁) : ℝ) : ℂ) * I by push_cast; field_simp]
      simp; ring
    rw [him', zero_im] at him
    rcases div_eq_zero_iff.mp him with h1 | h2
    · linarith
    · exact hb₁_ne (by linarith)
  have hbl : IsMTDarkBilinear σ ρ₁ ρ₂ fAlg gAlg hAlg := by
    intro x t
    have hfstar_all : ∀ s u : ℝ, star (fAlg s u) =
        (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ s u : ℂ) + I / (2 * (b₁ : ℂ)) := fun s u ↦ by
      change (starRingEnd ℂ) ((darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ s u : ℂ) -
        I / (2 * (b₁ : ℂ))) = _
      simp [conj_ofReal, conj_I, map_ofNat, sub_eq_add_neg]; ring
    have hdfx : deriv (fun s ↦ fAlg s t) x = (c_x : ℂ) := ((heta_dx x t).sub_const _).deriv
    have hdgx : deriv (fun s ↦ gAlg s t) x = (c_x : ℂ) := ((heta_dx x t).add_const _).deriv
    have hdft : deriv (fun s ↦ fAlg x s) t = (c_t : ℂ) := ((heta_dt x t).sub_const _).deriv
    have hdht : deriv (fun s ↦ hAlg x s) t = (c_t : ℂ) := ((heta_dt x t).add_const _).deriv
    have hdfsx : deriv (fun s ↦ star (fAlg s t)) x = (c_x : ℂ) := by
      rw [show (fun s ↦ star (fAlg s t)) =
          fun s ↦ (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ s t : ℂ) + I / (2 * (b₁ : ℂ)) from
        funext fun s ↦ hfstar_all s t]
      exact ((heta_dx x t).add_const _).deriv
    have hdfst : deriv (fun s ↦ star (fAlg x s)) t = (c_t : ℂ) := by
      rw [show (fun s ↦ star (fAlg x s)) =
          fun s ↦ (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x s : ℂ) + I / (2 * (b₁ : ℂ)) from
        funext fun s ↦ hfstar_all x s]
      exact ((heta_dt x t).add_const _).deriv
    have hfstar : star (fAlg x t) =
        (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t : ℂ) + I / (2 * (b₁ : ℂ)) := hfstar_all x t
    have hkg_star : star k_g = -k_g := by
      change (starRingEnd ℂ) ((I / (2 * (b₁ : ℂ))) *
        (((α : ℂ) + (b₁ : ℂ)) / ((α : ℂ) - (b₁ : ℂ)))) = _
      simp [conj_ofReal, conj_I, map_ofNat]; ring
    have hkh_star : star k_h = -k_h := by
      change (starRingEnd ℂ) ((I / (2 * (b₁ : ℂ))) *
        (((α : ℂ) * (r : ℂ) + (b₁ : ℂ)) / ((α : ℂ) * (r : ℂ) - (b₁ : ℂ)))) = _
      simp [conj_ofReal, conj_I, map_ofNat]; ring
    have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁_ne
    have hρ₁c : (ρ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ₁
    have hρ₂c : (ρ₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ₂
    have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα
    have habc : (α : ℂ) - (b₁ : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hbα.symm
    have harbc : (α : ℂ) * (r : ℂ) - (b₁ : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hbr.symm
    have hquad_c : ((b₁ : ℂ) - (α : ℂ) * (r : ℂ)) ^ 2 =
        (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ) * (r : ℂ) * (α : ℂ) ^ 2 := by
      exact_mod_cast hb_quad
    have hcx_c : (c_x : ℂ) = (ρ₂ : ℂ) / ((α : ℂ) * (ρ₁ : ℂ)) := by dsimp [c_x]; push_cast; ring
    have hct_c : (c_t : ℂ) = -((α : ℂ) * (r : ℂ) * (ρ₁ : ℂ) /
        ((ρ₂ : ℂ) * (b₁ : ℂ) ^ 2)) := by dsimp [c_t, r, s]; push_cast; ring
    have hrc : (r : ℂ) = 1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ) := by dsimp [r, s]; push_cast; ring
    have hquad_r : ((b₁ : ℂ) - (α : ℂ) * (r : ℂ)) ^ 2 =
        ((r : ℂ) - 1) * (r : ℂ) * (α : ℂ) ^ 2 := by
      rw [hquad_c, hrc]; ring
    simp only [bilinearD₁_apply, bilinearD₂_apply, hdfx, hdgx, hdft, hdht, hdfsx, hdfst]
    set η := (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t : ℂ)
    have hf_eq : fAlg x t = η - I / (2 * (b₁ : ℂ)) := rfl
    have hg_eq : gAlg x t = η + k_g := rfl
    have hh_eq : hAlg x t = η + k_h := rfl
    rw [hfstar, hf_eq, hg_eq, hh_eq]
    have hη : I / (b₁ : ℂ) - k_g + k_h = 0 := by
      dsimp [k_g, k_h]; field_simp [hb₁c, habc, harbc]
      linear_combination 2 * I * hquad_r
    have hsum_khg : k_g + k_h = (I / (b₁ : ℂ)) *
        (((α : ℂ) ^ 2 * (r : ℂ) - (b₁ : ℂ) ^ 2) /
          (((α : ℂ) - (b₁ : ℂ)) * ((α : ℂ) * (r : ℂ) - (b₁ : ℂ)))) := by
      dsimp [k_g, k_h]; field_simp [hb₁c, habc, harbc]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hconst : I * (c_x : ℂ) * (-I / (2 * (b₁ : ℂ)) - k_g) +
          ((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (k_g + k_h) * (I / (2 * (b₁ : ℂ))) = 0 := by
        have h1 : -I / (2 * (b₁ : ℂ)) - k_g =
            -I * (α : ℂ) / ((b₁ : ℂ) * ((α : ℂ) - (b₁ : ℂ))) := by
          dsimp [k_g]; field_simp [hb₁c, habc]; ring
        rw [h1, hsum_khg, hcx_c]; field_simp [hb₁c, hρ₁c, hαc, habc, harbc]
        ring_nf; rw [I_sq]; linear_combination -(ρ₂ : ℂ) * hquad_r
      linear_combination ((ρ₂ : ℂ) / (ρ₁ : ℂ)) * η * hη + hconst
    · have hhs : star (η + k_h) = η - k_h := by
        rw [star_add, hkh_star]; change (starRingEnd ℂ) η + -k_h = _; simp [η, conj_ofReal]
        ring
      have hkh2 : k_h ^ 2 = -(1 / (4 * (b₁ : ℂ) ^ 2)) *
          (((α : ℂ) * (r : ℂ) + (b₁ : ℂ)) / ((α : ℂ) * (r : ℂ) - (b₁ : ℂ))) ^ 2 := by
        dsimp [k_h]; field_simp [hb₁c, harbc]; ring_nf; rw [I_sq]; ring
      have hsimp : I * ((c_x : ℂ) * (η + I / (2 * (b₁ : ℂ))) -
            (η - I / (2 * (b₁ : ℂ))) * (c_x : ℂ)) -
          (σ : ℂ) * (ρ₂ : ℂ) ^ 2 * (η - I / (2 * (b₁ : ℂ))) * (η + I / (2 * (b₁ : ℂ))) =
          -(c_x : ℂ) / (b₁ : ℂ) -
            (σ : ℂ) * (ρ₂ : ℂ) ^ 2 * (η ^ 2 + 1 / (4 * (b₁ : ℂ) ^ 2)) := by
        field_simp [hb₁c]; ring_nf; rw [I_sq]; ring
      rw [hhs, hsimp, show -(σ : ℂ) * (ρ₂ : ℂ) ^ 2 * (η + k_h) * (η - k_h) =
          -(σ : ℂ) * (ρ₂ : ℂ) ^ 2 * (η ^ 2 - k_h ^ 2) by ring, hkh2, hcx_c]
      field_simp [hb₁c, hρ₁c, hαc, harbc]
      linear_combination -4 * (b₁ : ℂ) * hquad_c
    · have hconst : I * (c_t : ℂ) * (I / (2 * (b₁ : ℂ)) - k_h) -
          ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (k_g + k_h) * (I / (2 * (b₁ : ℂ))) = 0 := by
        have h1 : I / (2 * (b₁ : ℂ)) - k_h = -I / ((α : ℂ) * (r : ℂ) - (b₁ : ℂ)) := by
          dsimp [k_h]; field_simp [hb₁c, harbc]; ring
        rw [h1, hsum_khg, hct_c]; field_simp [hb₁c, hρ₂c, habc, harbc]
        ring_nf; rw [I_sq]; linear_combination -(ρ₁ : ℂ) * hquad_r
      linear_combination -((ρ₁ : ℂ) / (ρ₂ : ℂ)) * η * hη + hconst
    · have hgs : star (η + k_g) = η - k_g := by
        rw [star_add, hkg_star]; change (starRingEnd ℂ) η + -k_g = _; simp [η, conj_ofReal]
        ring
      have hkg2 : k_g ^ 2 = -(1 / (4 * (b₁ : ℂ) ^ 2)) *
          (((α : ℂ) + (b₁ : ℂ)) / ((α : ℂ) - (b₁ : ℂ))) ^ 2 := by
        dsimp [k_g]; field_simp [hb₁c, habc]; ring_nf; rw [I_sq]; ring
      have hsimp : I * ((c_t : ℂ) * (η - I / (2 * (b₁ : ℂ))) -
            (η + I / (2 * (b₁ : ℂ))) * (c_t : ℂ)) -
          (σ : ℂ) * (ρ₁ : ℂ) ^ 2 * (η + I / (2 * (b₁ : ℂ))) * (η - I / (2 * (b₁ : ℂ))) =
          (c_t : ℂ) / (b₁ : ℂ) -
            (σ : ℂ) * (ρ₁ : ℂ) ^ 2 * (η ^ 2 + 1 / (4 * (b₁ : ℂ) ^ 2)) := by
        field_simp [hb₁c]; ring_nf; rw [I_sq]; ring
      rw [hgs, hsimp, show -(σ : ℂ) * (ρ₁ : ℂ) ^ 2 * (η + k_g) * (η - k_g) =
          -(σ : ℂ) * (ρ₁ : ℂ) ^ 2 * (η ^ 2 - k_g ^ 2) by ring, hkg2, hct_c]
      field_simp [hb₁c, hρ₂c, habc]
      linear_combination -4 * (α : ℂ) * hquad_r - 4 * (α : ℂ) * (b₁ : ℂ) ^ 2 * hrc
  have hsol := proposition2_mt_dark_bilinearization hρ₁ hρ₂ hfx hft hgx hht hf0 hbl
  have hu_eq : (fun x t ↦ (ρ₁ : ℂ) * (gAlg x t / star (fAlg x t)) *
      multiDarkPhase σ ρ₁ ρ₂ x t) = darkAlgebraicU σ ρ₁ ρ₂ α b₁ x₀ := by
    ext x t
    have hfstar : star (fAlg x t) =
        (darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t : ℂ) + I / (2 * (b₁ : ℂ)) := by
      change (starRingEnd ℂ) ((darkAlgebraicEtaHat σ ρ₁ ρ₂ α b₁ x₀ x t : ℂ) -
        I / (2 * (b₁ : ℂ))) = _
      simp [conj_ofReal, conj_I, map_ofNat, sub_eq_add_neg]
      ring
    rw [darkAlgebraicU_apply, hfstar]
    dsimp [gAlg, k_g]; ring
  have hv_eq : (fun x t ↦ (ρ₂ : ℂ) * (hAlg x t / fAlg x t) *
      multiDarkPhase σ ρ₁ ρ₂ x t) = darkAlgebraicV σ ρ₁ ρ₂ α b₁ x₀ := by
    ext x t
    rw [darkAlgebraicV_apply]
    dsimp [hAlg, fAlg, k_h, r, s]
    push_cast
    ring
  rwa [hu_eq, hv_eq] at hsol

/-! ### 4. Two-dark soliton (`N = 2`) expansion and non-existence of dark bound states -/

/-- Factor `d_{ii^*} = i p_i / (p_i + p_i^*)` in the `2`-dark soliton tau functions
(`MTDarkBright20211108.tex:1184`). -/
noncomputable def darkTwoD (p : ℂ) : ℂ :=
  I * p / (p + star p)

@[simp]
theorem darkTwoD_apply (p : ℂ) : darkTwoD p = I * p / (p + star p) := by rfl

/-- Factor `K_i = -(p_i - i α) / (p_i^* + i α)` in the `2`-dark soliton tau function `g`
(`MTDarkBright20211108.tex:1185`). -/
noncomputable def darkTwoK (α : ℝ) (p : ℂ) : ℂ :=
  -(p - I * (α : ℂ)) / (star p + I * (α : ℂ))

@[simp]
theorem darkTwoK_apply (α : ℝ) (p : ℂ) :
    darkTwoK α p = -(p - I * (α : ℂ)) / (star p + I * (α : ℂ)) := by rfl

/-- Factor `H_i = -(p_i - i α (1 + σ ρ₁ ρ₂)) / (p_i^* + i α (1 + σ ρ₁ ρ₂))` in `h`
(`MTDarkBright20211108.tex:1186`). -/
noncomputable def darkTwoH (σ ρ₁ ρ₂ α : ℝ) (p : ℂ) : ℂ :=
  -(p - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
    (star p + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))

@[simp]
theorem darkTwoH_apply (σ ρ₁ ρ₂ α : ℝ) (p : ℂ) :
    darkTwoH σ ρ₁ ρ₂ α p =
      -(p - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
        (star p + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) := by rfl

/-- Two-soliton phase-shift interaction factor `Ω_{12} = |p₁ - p₂|^2 / |p₁ + p₂^*|^2`
(`MTDarkBright20211108.tex:1187`). -/
noncomputable def darkTwoOmega (p₁ p₂ : ℂ) : ℂ :=
  (Complex.normSq (p₁ - p₂) : ℂ) / (Complex.normSq (p₁ + star p₂) : ℂ)

@[simp]
theorem darkTwoOmega_apply (p₁ p₂ : ℂ) :
    darkTwoOmega p₁ p₂ = (Complex.normSq (p₁ - p₂) : ℂ) / (Complex.normSq (p₁ + star p₂) : ℂ) := by
  rfl

private lemma darkTwoOmega_cauchy (p₁ p₂ : ℂ)
    (h00 : p₁ + star p₁ ≠ 0) (h11 : p₂ + star p₂ ≠ 0)
    (h01 : p₁ + star p₂ ≠ 0) (h10 : p₂ + star p₁ ≠ 0) :
    1 / ((p₁ + star p₁) * (p₂ + star p₂)) - 1 / ((p₁ + star p₂) * (p₂ + star p₁)) =
      (1 / ((p₁ + star p₁) * (p₂ + star p₂))) * darkTwoOmega p₁ p₂ := by
  have hnum : ((Complex.normSq (p₁ - p₂) : ℝ) : ℂ) = (p₁ - p₂) * (star p₁ - star p₂) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    change (p₁ - p₂) * (starRingEnd ℂ) (p₁ - p₂) = _
    simp only [map_sub]; rfl
  have hden : ((Complex.normSq (p₁ + star p₂) : ℝ) : ℂ) = (p₁ + star p₂) * (p₂ + star p₁) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    change (p₁ + star p₂) * (starRingEnd ℂ) (p₁ + star p₂) = _
    simp only [map_add, ← Complex.star_def, star_star]
    ring
  have hden_ne : (p₁ + star p₂) * (p₂ + star p₁) ≠ 0 := mul_ne_zero h01 h10
  rw [darkTwoOmega_apply, hnum, hden]
  field_simp
  ring

/-- Two-dark soliton tau function `f` expansion (`MTDarkBright20211108.tex:1174`). -/
theorem darkTwoSoliton_f_eq (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin 2 → ℂ)
    (hpp : ∀ i j : Fin 2, p i + star (p j) ≠ 0) (x t : ℝ) :
    let ξ₁ := multiDarkXi σ ρ₁ ρ₂ α (p 0) (ξ₀ 0) x t
    let ξ₂ := multiDarkXi σ ρ₁ ρ₂ α (p 1) (ξ₀ 1) x t
    multiDarkF 2 σ ρ₁ ρ₂ α p ξ₀ x t =
      1 + darkTwoD (p 0) * Complex.exp (ξ₁ + star ξ₁) +
        darkTwoD (p 1) * Complex.exp (ξ₂ + star ξ₂) +
        darkTwoD (p 0) * darkTwoD (p 1) * darkTwoOmega (p 0) (p 1) *
          Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
  intro ξ₁ ξ₂
  rw [multiDarkF_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_add]
  change (1 + (I * p 0 / (p 0 + star (p 0))) * Complex.exp (ξ₁ + star ξ₁)) *
      (1 + (I * p 1 / (p 1 + star (p 1))) * Complex.exp (ξ₂ + star ξ₂)) -
      ((I * p 0 / (p 0 + star (p 1))) * Complex.exp (ξ₁ + star ξ₂)) *
      ((I * p 1 / (p 1 + star (p 0))) * Complex.exp (ξ₂ + star ξ₁)) = _
  have hexp : Complex.exp (ξ₁ + star ξ₁) * Complex.exp (ξ₂ + star ξ₂) =
      Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp' : Complex.exp (ξ₁ + star ξ₂) * Complex.exp (ξ₂ + star ξ₁) =
      Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hc := darkTwoOmega_cauchy (p 0) (p 1) (hpp 0 0) (hpp 1 1) (hpp 0 1) (hpp 1 0)
  have h00 := hpp 0 0
  have h11 := hpp 1 1
  have h01 := hpp 0 1
  have h10 := hpp 1 0
  have hcoef : (I * p 0 / (p 0 + star (p 0))) * (I * p 1 / (p 1 + star (p 1))) -
      (I * p 0 / (p 0 + star (p 1))) * (I * p 1 / (p 1 + star (p 0))) =
      darkTwoD (p 0) * darkTwoD (p 1) * darkTwoOmega (p 0) (p 1) := by
    rw [darkTwoD_apply, darkTwoD_apply]
    calc (I * p 0 / (p 0 + star (p 0))) * (I * p 1 / (p 1 + star (p 1))) -
          (I * p 0 / (p 0 + star (p 1))) * (I * p 1 / (p 1 + star (p 0)))
        = (I * p 0) * (I * p 1) *
            (1 / ((p 0 + star (p 0)) * (p 1 + star (p 1))) -
              1 / ((p 0 + star (p 1)) * (p 1 + star (p 0)))) := by field_simp
      _ = (I * p 0) * (I * p 1) *
            ((1 / ((p 0 + star (p 0)) * (p 1 + star (p 1)))) * darkTwoOmega (p 0) (p 1)) := by
          rw [hc]
      _ = (I * p 0 / (p 0 + star (p 0))) * (I * p 1 / (p 1 + star (p 1))) *
            darkTwoOmega (p 0) (p 1) := by field_simp
  calc (1 + (I * p 0 / (p 0 + star (p 0))) * Complex.exp (ξ₁ + star ξ₁)) *
        (1 + (I * p 1 / (p 1 + star (p 1))) * Complex.exp (ξ₂ + star ξ₂)) -
        ((I * p 0 / (p 0 + star (p 1))) * Complex.exp (ξ₁ + star ξ₂)) *
        ((I * p 1 / (p 1 + star (p 0))) * Complex.exp (ξ₂ + star ξ₁))
      = 1 + (I * p 0 / (p 0 + star (p 0))) * Complex.exp (ξ₁ + star ξ₁) +
          (I * p 1 / (p 1 + star (p 1))) * Complex.exp (ξ₂ + star ξ₂) +
          ((I * p 0 / (p 0 + star (p 0))) * (I * p 1 / (p 1 + star (p 1))) -
            (I * p 0 / (p 0 + star (p 1))) * (I * p 1 / (p 1 + star (p 0)))) *
          Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
        linear_combination ((I * p 0 / (p 0 + star (p 0))) * (I * p 1 / (p 1 + star (p 1)))) *
          hexp - ((I * p 0 / (p 0 + star (p 1))) * (I * p 1 / (p 1 + star (p 0)))) * hexp'
    _ = _ := by rw [hcoef, darkTwoD_apply, darkTwoD_apply]

private lemma darkTwo_gh_det (σ ρ₁ ρ₂ α γ : ℝ) (p ξ₀ : Fin 2 → ℂ)
    (hpp : ∀ i j : Fin 2, p i + star (p j) ≠ 0) (x t : ℝ) :
    let ξ₁ := multiDarkXi σ ρ₁ ρ₂ α (p 0) (ξ₀ 0) x t
    let ξ₂ := multiDarkXi σ ρ₁ ρ₂ α (p 1) (ξ₀ 1) x t
    let K : Fin 2 → ℂ := fun i ↦ -(p i - I * (γ : ℂ)) / (star (p i) + I * (γ : ℂ))
    (Matrix.of fun i j : Fin 2 ↦
      (if i = j then (1 : ℂ) else 0) +
        (-I * star (p j) / (p i + star (p j))) *
          (-(p i - I * (γ : ℂ)) / (star (p j) + I * (γ : ℂ))) *
          Complex.exp (multiDarkXi σ ρ₁ ρ₂ α (p i) (ξ₀ i) x t +
            star (multiDarkXi σ ρ₁ ρ₂ α (p j) (ξ₀ j) x t))).det =
      1 + star (darkTwoD (p 0)) * K 0 * Complex.exp (ξ₁ + star ξ₁) +
        star (darkTwoD (p 1)) * K 1 * Complex.exp (ξ₂ + star ξ₂) +
        star (darkTwoD (p 0)) * star (darkTwoD (p 1)) * K 0 * K 1 *
          darkTwoOmega (p 0) (p 1) * Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
  intro ξ₁ ξ₂ K
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_add]
  have hd_star : ∀ i : Fin 2, star (darkTwoD (p i)) = -I * star (p i) / (p i + star (p i)) := by
    intro i
    change (starRingEnd ℂ) (I * p i / (p i + star (p i))) = _
    simp only [map_div₀, map_mul, map_add, conj_I, ← Complex.star_def, star_star]
    ring
  have hexp : Complex.exp (ξ₁ + star ξ₁) * Complex.exp (ξ₂ + star ξ₂) =
      Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp' : Complex.exp (ξ₁ + star ξ₂) * Complex.exp (ξ₂ + star ξ₁) =
      Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hc := darkTwoOmega_cauchy (p 0) (p 1) (hpp 0 0) (hpp 1 1) (hpp 0 1) (hpp 1 0)
  have hcoef :
      ((-I * star (p 0) / (p 0 + star (p 0))) * (-(p 0 - I * (γ : ℂ)) / (star (p 0) +
        I * (γ : ℂ)))) *
        ((-I * star (p 1) / (p 1 + star (p 1))) *
          (-(p 1 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ)))) -
      ((-I * star (p 1) / (p 0 + star (p 1))) * (-(p 0 - I * (γ : ℂ)) / (star (p 1) +
        I * (γ : ℂ)))) *
        ((-I * star (p 0) / (p 1 + star (p 0))) *
          (-(p 1 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ)))) =
      star (darkTwoD (p 0)) * star (darkTwoD (p 1)) * K 0 * K 1 * darkTwoOmega (p 0) (p 1) := by
    rw [hd_star 0, hd_star 1]
    dsimp [K]
    calc _ = (-I * star (p 0)) * (-I * star (p 1)) *
            (-(p 0 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ))) *
            (-(p 1 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ))) *
            (1 / ((p 0 + star (p 0)) * (p 1 + star (p 1))) -
              1 / ((p 0 + star (p 1)) * (p 1 + star (p 0)))) := by
          simp only [Complex.star_def, div_eq_mul_inv, mul_inv]; ring
      _ = (-I * star (p 0)) * (-I * star (p 1)) *
            (-(p 0 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ))) *
            (-(p 1 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ))) *
            ((1 / ((p 0 + star (p 0)) * (p 1 + star (p 1)))) * darkTwoOmega (p 0) (p 1)) := by
          rw [hc]
      _ = _ := by simp only [Complex.star_def, div_eq_mul_inv, mul_inv]; ring
  change (1 + (-I * star (p 0) / (p 0 + star (p 0))) *
        (-(p 0 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ))) * Complex.exp (ξ₁ + star ξ₁)) *
      (1 + (-I * star (p 1) / (p 1 + star (p 1))) *
        (-(p 1 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ))) * Complex.exp (ξ₂ + star ξ₂)) -
      ((-I * star (p 1) / (p 0 + star (p 1))) *
        (-(p 0 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ))) * Complex.exp (ξ₁ + star ξ₂)) *
      ((-I * star (p 0) / (p 1 + star (p 0))) *
        (-(p 1 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ))) * Complex.exp (ξ₂ + star ξ₁)) = _
  calc _ = 1 + (-I * star (p 0) / (p 0 + star (p 0))) *
          (-(p 0 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ))) * Complex.exp (ξ₁ + star ξ₁) +
          (-I * star (p 1) / (p 1 + star (p 1))) *
          (-(p 1 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ))) * Complex.exp (ξ₂ + star ξ₂) +
          (((-I * star (p 0) / (p 0 + star (p 0))) *
              (-(p 0 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ)))) *
            ((-I * star (p 1) / (p 1 + star (p 1))) *
              (-(p 1 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ)))) -
          ((-I * star (p 1) / (p 0 + star (p 1))) *
              (-(p 0 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ)))) *
            ((-I * star (p 0) / (p 1 + star (p 0))) *
              (-(p 1 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ))))) *
          Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
        linear_combination (((-I * star (p 0) / (p 0 + star (p 0))) *
          (-(p 0 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ)))) *
          ((-I * star (p 1) / (p 1 + star (p 1))) *
          (-(p 1 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ))))) * hexp -
          (((-I * star (p 1) / (p 0 + star (p 1))) *
          (-(p 0 - I * (γ : ℂ)) / (star (p 1) + I * (γ : ℂ)))) *
          ((-I * star (p 0) / (p 1 + star (p 0))) *
          (-(p 1 - I * (γ : ℂ)) / (star (p 0) + I * (γ : ℂ))))) * hexp'
    _ = _ := by rw [hcoef, hd_star 0, hd_star 1]

/-- Two-dark soliton tau function `g` expansion (`MTDarkBright20211108.tex:1177`). -/
theorem darkTwoSoliton_g_eq (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin 2 → ℂ)
    (hpp : ∀ i j : Fin 2, p i + star (p j) ≠ 0) (x t : ℝ) :
    let ξ₁ := multiDarkXi σ ρ₁ ρ₂ α (p 0) (ξ₀ 0) x t
    let ξ₂ := multiDarkXi σ ρ₁ ρ₂ α (p 1) (ξ₀ 1) x t
    multiDarkG 2 σ ρ₁ ρ₂ α p ξ₀ x t =
      1 + star (darkTwoD (p 0)) * darkTwoK α (p 0) * Complex.exp (ξ₁ + star ξ₁) +
        star (darkTwoD (p 1)) * darkTwoK α (p 1) * Complex.exp (ξ₂ + star ξ₂) +
        star (darkTwoD (p 0)) * star (darkTwoD (p 1)) * darkTwoK α (p 0) * darkTwoK α (p 1) *
          darkTwoOmega (p 0) (p 1) * Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
  rw [multiDarkG_def]
  exact darkTwo_gh_det σ ρ₁ ρ₂ α α p ξ₀ hpp x t

/-- Two-dark soliton tau function `h` expansion (`MTDarkBright20211108.tex:1180`). -/
theorem darkTwoSoliton_h_eq (σ ρ₁ ρ₂ α : ℝ) (p ξ₀ : Fin 2 → ℂ)
    (hpp : ∀ i j : Fin 2, p i + star (p j) ≠ 0) (x t : ℝ) :
    let ξ₁ := multiDarkXi σ ρ₁ ρ₂ α (p 0) (ξ₀ 0) x t
    let ξ₂ := multiDarkXi σ ρ₁ ρ₂ α (p 1) (ξ₀ 1) x t
    multiDarkH 2 σ ρ₁ ρ₂ α p ξ₀ x t =
      1 + star (darkTwoD (p 0)) * darkTwoH σ ρ₁ ρ₂ α (p 0) * Complex.exp (ξ₁ + star ξ₁) +
        star (darkTwoD (p 1)) * darkTwoH σ ρ₁ ρ₂ α (p 1) * Complex.exp (ξ₂ + star ξ₂) +
        star (darkTwoD (p 0)) * star (darkTwoD (p 1)) * darkTwoH σ ρ₁ ρ₂ α (p 0) *
          darkTwoH σ ρ₁ ρ₂ α (p 1) * darkTwoOmega (p 0) (p 1) *
          Complex.exp (ξ₁ + ξ₂ + star ξ₁ + star ξ₂) := by
  have hcast : I * ((α * (1 + σ * ρ₁ * ρ₂) : ℝ) : ℂ) =
      I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) := by push_cast; ring
  have h := darkTwo_gh_det σ ρ₁ ρ₂ α (α * (1 + σ * ρ₁ * ρ₂)) p ξ₀ hpp x t
  simp only [multiDarkH_def, darkTwoH_apply, ← hcast]
  exact h

/-- Non-existence of dark bound states (`MTDarkBright20211108.tex:1193-1195`):
two dark solitons satisfying `DarkConstraint` with equal velocities `κ₁ = κ₂` and
non-degenerate denominators `p₁ + p₂^* ≠ 0` must have identical spectral parameters `p₁ = p₂`. -/
theorem darkTwoSoliton_no_bound_state {σ ρ₁ ρ₂ α a₁ b₁ a₂ b₂ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0)
    (hr : 1 + σ * ρ₁ * ρ₂ ≠ 0)
    (hdc₁ : DarkConstraint σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ)))
    (hdc₂ : DarkConstraint σ ρ₁ ρ₂ α ((a₂ : ℂ) + I * (b₂ : ℂ)))
    (hvel : darkVelocity σ ρ₁ ρ₂ α a₁ b₁ = darkVelocity σ ρ₁ ρ₂ α a₂ b₂)
    (hnd : ((a₁ : ℂ) + I * (b₁ : ℂ)) + star ((a₂ : ℂ) + I * (b₂ : ℂ)) ≠ 0) :
    ((a₁ : ℂ) + I * (b₁ : ℂ)) = ((a₂ : ℂ) + I * (b₂ : ℂ)) := by
  have hre₁ := (darkConstraint_re_im hσ).mp hdc₁
  have hre₂ := (darkConstraint_re_im hσ).mp hdc₂
  have hne0 : ∀ a b : ℝ, a ^ 2 + (b - α * (1 + σ * ρ₁ * ρ₂)) ^ 2 =
      σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂) * α ^ 2 → a ^ 2 + b ^ 2 ≠ 0 := by
    intro a b h h0
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [ha0, hb0] at h
    have hzero : α ^ 2 * (1 + σ * ρ₁ * ρ₂) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hzero with h1 | h1
    · exact hα (sq_eq_zero_iff.mp h1)
    · exact hr h1
  have hab₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := hne0 a₁ b₁ hre₁
  have hab₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0 := hne0 a₂ b₂ hre₂
  have hsum_eq : a₁ ^ 2 + b₁ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := by
    simp only [darkVelocity_apply] at hvel
    have hnum_ne : α ^ 2 * ρ₁ ^ 2 * (1 + σ * ρ₁ * ρ₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hρ₁)) hr
    field_simp at hvel
    exact mul_left_cancel₀ hr (by linear_combination -hvel)
  have hb_eq : b₁ = b₂ := by
    have hdiff : 2 * α * (1 + σ * ρ₁ * ρ₂) * (b₁ - b₂) = 0 := by
      linear_combination -(hre₁ - hre₂) + hsum_eq
    have hpre : 2 * α * (1 + σ * ρ₁ * ρ₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hα) hr
    exact sub_eq_zero.mp (mul_eq_zero.mp hdiff |>.resolve_left hpre)
  have ha_sq : a₁ ^ 2 = a₂ ^ 2 := by linear_combination hsum_eq - (b₁ + b₂) * hb_eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq with rfl | rfl
  · rw [hb_eq]
  · exfalso
    apply hnd
    rw [hb_eq]
    change (((-a₂ : ℝ) : ℂ) + I * (b₂ : ℂ)) + (starRingEnd ℂ) ((a₂ : ℂ) + I * (b₂ : ℂ)) = 0
    simp [conj_ofReal, conj_I]
    ring

end Papers.arxiv_2111_05718
