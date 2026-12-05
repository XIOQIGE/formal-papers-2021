module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_06253.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_06253.ContainerFamily
import Papers.arxiv_2108_06253.RobustFreiman
import Papers.arxiv_2108_06253.StructureBounds

/-!
# Quantitative and Asymptotic Approximate Structure of Sets with Bounded Sumset

This module formalizes the main structural theorems of Campos, Coulson, Serra, and Wötzel
(`arXiv:2108.06253`) under standard Lean axioms: the quantitative container-based approximate
structure theorem (`thm_approximatestructure`) and the asymptotic structure theorem
(`thm_easymain_structure`).

## Main declarations

* `Papers.«arxiv-2108.06253».thm_approximatestructure`: quantitative approximate arithmetic
  progression covering for typical pairs `(X₁, X₂)` in `boundedSumsetPairs [n] [n] s₁ s₂ m`.
* `Papers.«arxiv-2108.06253».thm_easymain_structure`: asymptotic approximate arithmetic
  progression covering for `c * s₂ ≤ s₁ ≤ s₂ ≤ n` and `s₁ + s₂ ≤ m = o(s₂^2 / (log n)^3)`.

## Source correspondence

* `main.tex:127-130, 771-774` — `\label{thm:easymain_structure}`: `thm_easymain_structure`.
* `main.tex:759-763, 789-850` — `\label{thm:approximatestructure}`: `thm_approximatestructure`.

## Formalization notes

In `arXiv:2108.06253`, Theorem 1.1 (`main.tex:127-130`, `\label{thm:easymain_structure}`) and
Theorem 4.1 (`main.tex:759-763`, `\label{thm:approximatestructure}`) omit the progression-fit
condition `s₂ * m ≤ (s₁ + s₂) * n` needed to embed the baseline arithmetic progressions of
lengths `s₁ * m / (s₁ + s₂)` and `s₂ * m / (s₁ + s₂)` into `[n]`, and Theorem 4.1 omits `α ≤ 1`
(which is used in `main.tex:819, 837`). Both `thm_approximatestructure` and
`thm_easymain_structure` incorporate these repaired hypotheses, whose necessity is established on
genuine `Finset ℤ` carriers in `Papers.«arxiv-2108.06253».StructureCounterexamples`.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

/-! ### Quantitative container parameter bounds and algebraic identities -/

private lemma log_two_gt_half_as : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 2))
    (by nlinarith [Real.exp_pos (1 / 2)] : Real.exp (1 / 2) < 2)

private lemma approx_param_bounds {s₁ s₂ n m : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂)
    (hfit : s₂ * m ≤ (s₁ + s₂) * n)
    (hm_lo : (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) < 2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 *
      ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3) :
    58 < Real.log (n : ℝ) ∧ s₁ + s₂ ≤ m ∧
      (2 : ℝ) ^ 120 < (s₁ : ℝ) ∧
      Real.log (n : ℝ) ≤ (s₂ : ℝ) ∧
      (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) := by
  have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs_le : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
  have hS_pos : (0 : ℝ) < (s₁ : ℝ) + (s₂ : ℝ) := by linarith only [hs₁_pos, hs_le]
  have hm_gt_S : (s₁ : ℝ) + (s₂ : ℝ) < (m : ℝ) := by nlinarith only [hm_lo, hα₀, hS_pos]
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hlog0 : Real.log (n : ℝ) = 0 := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
    rw [hlog0, inv_zero, zero_pow (by decide), mul_zero] at hm_hi
    linarith only [hm_gt_S, hm_hi, hS_pos]
  have hlog_half : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    log_two_gt_half_as.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_half]
  have hα12 : α ^ 12 ≤ 1 := pow_le_one₀ hα₀.le hα₁
  have hS_inv10 : ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10 ≤ 2⁻¹ ^ 10 * (s₁ : ℝ)⁻¹ ^ 10 := by
    have h1 : 2 * (s₁ : ℝ) ≤ (s₁ : ℝ) + (s₂ : ℝ) := by linarith only [hs_le]
    have h2 : ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ≤ (2 * (s₁ : ℝ))⁻¹ := inv_anti₀ (by positivity) h1
    calc ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10
        ≤ (2 * (s₁ : ℝ))⁻¹ ^ 10 := pow_le_pow_left₀ (by positivity) h2 10
      _ = 2⁻¹ ^ 10 * (s₁ : ℝ)⁻¹ ^ 10 := by rw [mul_inv, mul_pow]
  have hm_hi_simp : (m : ℝ) < 2⁻¹ ^ 118 * (s₁ : ℝ) ^ 2 * (Real.log (n : ℝ))⁻¹ ^ 3 := by
    have h1 : 2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 * ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10 *
          (Real.log (n : ℝ))⁻¹ ^ 3 ≤
        2⁻¹ ^ 108 * 1 * (s₁ : ℝ) ^ 12 * (2⁻¹ ^ 10 * (s₁ : ℝ)⁻¹ ^ 10) *
          (Real.log (n : ℝ))⁻¹ ^ 3 := by gcongr
    have h2 : 2⁻¹ ^ 108 * 1 * (s₁ : ℝ) ^ 12 * (2⁻¹ ^ 10 * (s₁ : ℝ)⁻¹ ^ 10) *
          (Real.log (n : ℝ))⁻¹ ^ 3 =
        2⁻¹ ^ 118 * (s₁ : ℝ) ^ 2 * (Real.log (n : ℝ))⁻¹ ^ 3 := by
      have hs₁_ne : (s₁ : ℝ) ≠ 0 := hs₁_pos.ne'
      field_simp
    linarith only [hm_hi, h1, h2]
  have hs₁_big : 2 ^ 119 * (Real.log (n : ℝ)) ^ 3 < (s₁ : ℝ) := by
    have h2s₁_lt_m : 2 * (s₁ : ℝ) < (m : ℝ) := by linarith only [hs_le, hm_gt_S]
    have hlt : 2 * (s₁ : ℝ) < 2⁻¹ ^ 118 * (s₁ : ℝ) ^ 2 * (Real.log (n : ℝ))⁻¹ ^ 3 :=
      h2s₁_lt_m.trans hm_hi_simp
    have hmul := mul_lt_mul_of_pos_right hlt
      (show 0 < 2 ^ 118 * (Real.log (n : ℝ)) ^ 3 / (s₁ : ℝ) by positivity)
    have hl : 2 * (s₁ : ℝ) * (2 ^ 118 * (Real.log (n : ℝ)) ^ 3 / (s₁ : ℝ)) =
        2 ^ 119 * (Real.log (n : ℝ)) ^ 3 := by
      have hs₁_ne : (s₁ : ℝ) ≠ 0 := hs₁_pos.ne'
      field_simp
    have hr : 2⁻¹ ^ 118 * (s₁ : ℝ) ^ 2 * (Real.log (n : ℝ))⁻¹ ^ 3 *
          (2 ^ 118 * (Real.log (n : ℝ)) ^ 3 / (s₁ : ℝ)) = (s₁ : ℝ) := by
      have hs₁_ne : (s₁ : ℝ) ≠ 0 := hs₁_pos.ne'
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
      field_simp
    linarith only [hmul, hl, hr]
  have hs₁_116 : (2 : ℝ) ^ 116 < (s₁ : ℝ) := by
    have hcube : (1 / 8 : ℝ) < (Real.log (n : ℝ)) ^ 3 := by
      have := pow_lt_pow_left₀ hlog_half (by norm_num) (by decide : 3 ≠ 0)
      linarith only [this, show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    nlinarith only [hs₁_big, hcube]
  have hsm_nat : s₁ + s₂ ≤ m := by exact_mod_cast hm_gt_S.le
  have hs₂_le_n : s₂ ≤ n := by
    have hmul_le : s₂ * (s₁ + s₂) ≤ (s₁ + s₂) * n :=
      (Nat.mul_le_mul_left s₂ hsm_nat).trans hfit
    rw [mul_comm (s₁ + s₂) n] at hmul_le
    exact Nat.le_of_mul_le_mul_right hmul_le (by omega)
  have hlog_58 : 58 < Real.log (n : ℝ) := by
    have hn_big : (2 : ℝ) ^ 116 < (n : ℝ) :=
      hs₁_116.trans_le (by exact_mod_cast hs.trans hs₂_le_n)
    have h1 : Real.log ((2 : ℝ) ^ 116) < Real.log (n : ℝ) :=
      Real.log_lt_log (by positivity) hn_big
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    nlinarith only [h1, log_two_gt_half_as]
  have hs₁_120 : (2 : ℝ) ^ 120 < (s₁ : ℝ) := by
    have hcube : (2 : ℝ) ^ 3 < (Real.log (n : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ (by linarith only [hlog_58]) (by norm_num) (by decide : 3 ≠ 0)
    nlinarith only [hs₁_big, hcube]
  have hlog_le_s₂ : Real.log (n : ℝ) ≤ (s₂ : ℝ) := by
    have hpow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      have hsq : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog_58]
      nlinarith only [hlog_58, hsq]
    have hpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ 3 := pow_nonneg hlog_pos.le 3
    linarith only [hpow, hpow_nn, hs₁_big, hs_le]
  have hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have hinv : (Real.log (n : ℝ))⁻¹ ^ 3 ≤ Real.log (n : ℝ) := by
      have h1 : (Real.log (n : ℝ))⁻¹ ≤ 1 :=
        (inv_le_one₀ hlog_pos).mpr (by linarith only [hlog_58])
      have h2 : (Real.log (n : ℝ))⁻¹ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      linarith only [h2, hlog_58]
    have h3 : 2⁻¹ ^ 118 * (s₁ : ℝ) ^ 2 * (Real.log (n : ℝ))⁻¹ ^ 3 ≤
        (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) := by
      calc 2⁻¹ ^ 118 * (s₁ : ℝ) ^ 2 * (Real.log (n : ℝ))⁻¹ ^ 3
          ≤ 1 * (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) := by gcongr; norm_num
        _ = (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
    exact hm_hi_simp.le.trans h3
  exact ⟨hlog_58, hsm_nat, hs₁_120, hlog_le_s₂, hm_ub⟩

private lemma approx_eps_identities {s₁ s₂ m n : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂)
    (hlog_58 : 58 < Real.log (n : ℝ)) (hs₁_120 : (2 : ℝ) ^ 120 < (s₁ : ℝ))
    (hs₁_lo : 2 ^ 10 * α⁻¹ * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((11 : ℝ) / 12) *
      Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (s₁ : ℝ))
    (hm_lo : (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) < 2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 *
      ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3) :
    let S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
    let L : ℝ := Real.log (n : ℝ)
    let Q : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * Real.sqrt L
    let ε : ℝ := 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * Real.sqrt L
    0 < ε ∧ ε * S = 2 ^ 8 * Q ∧
      2 ^ 20 * (ε / 2)⁻¹ ^ 2 * Real.sqrt (m : ℝ) * L ^ ((3 : ℝ) / 2) = 2 ^ 6 * Q ∧
      4 * Real.sqrt ε * (m : ℝ) =
        2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * S ^ (-(1 : ℝ) / 6) * L ^ ((1 : ℝ) / 4) ∧
      ε < 2⁻¹ ^ 10 * α ^ 2 * ((s₁ : ℝ) / S) ^ 2 ∧
      ε ≤ 2⁻¹ ^ 8 * ((s₁ : ℝ) / S) ^ 2 ∧
      ε ≤ 1 ∧ 2 / L ≤ 1 - ε ∧ S ≤ (1 - ε / 2) * (m : ℝ) ∧
      2 ^ 100 ≤ Q ∧ 16 ≤ α * ε * (m : ℝ) := by
  intro S L Q ε
  have hs₁_r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
  have hS_pos : 0 < S := by dsimp [S]; linarith only [hs₁_r, hs_r]
  have hS_ge2 : (2 : ℝ) ≤ S := by dsimp [S]; linarith only [hs₁_r, hs_r]
  have hS_big : (2 : ℝ) ^ (120 : ℕ) ≤ S := by dsimp [S]; linarith only [hs₁_120, hs_r]
  have hm_ge_S : S ≤ (m : ℝ) := by nlinarith only [hm_lo, hα₀, hS_pos]
  have hm_pos : (0 : ℝ) < (m : ℝ) := hS_pos.trans_le hm_ge_S
  have hL_pos : 0 < L := by dsimp [L]; linarith only [hlog_58]
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hεS : ε * S = 2 ^ 8 * Q := by
    have hS_pow : S ^ (-(1 : ℝ) / 3) * S = S ^ ((2 : ℝ) / 3) := by
      conv_lhs => rhs; rw [← Real.rpow_one S]
      rw [← Real.rpow_add hS_pos]
      norm_num
    calc ε * S
        = 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * (S ^ (-(1 : ℝ) / 3) * S) * Real.sqrt L := by
          dsimp [ε]; ring
      _ = 2 ^ 8 * Q := by rw [hS_pow]; dsimp [Q]; ring
  have hcont_exp :
      2 ^ 20 * (ε / 2)⁻¹ ^ 2 * Real.sqrt (m : ℝ) * L ^ ((3 : ℝ) / 2) = 2 ^ 6 * Q := by
    have hm_sq : ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (m : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hS_sq : (S ^ (-(1 : ℝ) / 3)) ^ 2 = S ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; norm_num
    have hL_sq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL_pos.le
    have hε2_sq : (ε / 2) ^ 2 = 2 ^ 14 * (m : ℝ) ^ ((1 : ℝ) / 3) * S ^ (-(2 : ℝ) / 3) * L := by
      calc (ε / 2) ^ 2
          = (2 ^ 7 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * Real.sqrt L) ^ 2 := by
            dsimp [ε]; ring
        _ = 2 ^ 14 * ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 * (S ^ (-(1 : ℝ) / 3)) ^ 2 *
              (Real.sqrt L) ^ 2 := by ring
        _ = 2 ^ 14 * (m : ℝ) ^ ((1 : ℝ) / 3) * S ^ (-(2 : ℝ) / 3) * L := by
            rw [hm_sq, hS_sq, hL_sq]
    have hm_comb : ((m : ℝ) ^ ((1 : ℝ) / 3))⁻¹ * Real.sqrt (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_neg hm_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; norm_num
    have hS_comb : (S ^ (-(2 : ℝ) / 3))⁻¹ = S ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_neg hS_pos.le]; norm_num
    have hL_comb : L⁻¹ * L ^ ((3 : ℝ) / 2) = Real.sqrt L := by
      conv_lhs => lhs; rw [← Real.rpow_neg_one L]
      rw [← Real.rpow_add hL_pos, Real.sqrt_eq_rpow]
      norm_num
    rw [inv_pow, hε2_sq, mul_inv, mul_inv, mul_inv]
    calc 2 ^ 20 * ((2 ^ 14)⁻¹ * ((m : ℝ) ^ ((1 : ℝ) / 3))⁻¹ *
            (S ^ (-(2 : ℝ) / 3))⁻¹ * L⁻¹) * Real.sqrt (m : ℝ) * L ^ ((3 : ℝ) / 2)
        = (2 ^ 20 * (2 ^ 14)⁻¹) * (((m : ℝ) ^ ((1 : ℝ) / 3))⁻¹ * Real.sqrt (m : ℝ)) *
            (S ^ (-(2 : ℝ) / 3))⁻¹ * (L⁻¹ * L ^ ((3 : ℝ) / 2)) := by ring
      _ = 2 ^ 6 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * Real.sqrt L := by
          rw [hm_comb, hS_comb, hL_comb]; norm_num
      _ = 2 ^ 6 * Q := by dsimp [Q]; ring
  have hsqrt_eps : 4 * Real.sqrt ε * (m : ℝ) =
      2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * S ^ (-(1 : ℝ) / 6) * L ^ ((1 : ℝ) / 4) := by
    let δ₀ : ℝ := 2 ^ 4 * (m : ℝ) ^ ((1 : ℝ) / 12) * S ^ (-(1 : ℝ) / 6) * L ^ ((1 : ℝ) / 4)
    have hδ₀_sq : δ₀ ^ 2 = ε := by
      have hm_sq : ((m : ℝ) ^ ((1 : ℝ) / 12)) ^ 2 = (m : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hS_sq : (S ^ (-(1 : ℝ) / 6)) ^ 2 = S ^ (-(1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; norm_num
      have hL_sq : (L ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, Real.sqrt_eq_rpow]; norm_num
      calc δ₀ ^ 2
          = 2 ^ 8 * ((m : ℝ) ^ ((1 : ℝ) / 12)) ^ 2 * (S ^ (-(1 : ℝ) / 6)) ^ 2 *
              (L ^ ((1 : ℝ) / 4)) ^ 2 := by dsimp [δ₀]; ring
        _ = ε := by rw [hm_sq, hS_sq, hL_sq]
    have hrt : Real.sqrt ε = δ₀ := by
      rw [← hδ₀_sq, Real.sqrt_sq (by dsimp [δ₀]; positivity)]
    have hm_comb : (m : ℝ) ^ ((1 : ℝ) / 12) * (m : ℝ) = (m : ℝ) ^ ((13 : ℝ) / 12) := by
      conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]; norm_num
    rw [hrt]
    calc 4 * δ₀ * (m : ℝ)
        = 2 ^ 6 * ((m : ℝ) ^ ((1 : ℝ) / 12) * (m : ℝ)) * S ^ (-(1 : ℝ) / 6) *
            L ^ ((1 : ℝ) / 4) := by dsimp [δ₀]; ring
      _ = 2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * S ^ (-(1 : ℝ) / 6) * L ^ ((1 : ℝ) / 4) := by
          rw [hm_comb]
  have hε_hi_strict : ε < 2⁻¹ ^ 10 * α ^ 2 * ((s₁ : ℝ) / S) ^ 2 := by
    have hm6 : ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hS6 : (S ^ (-(1 : ℝ) / 3)) ^ 6 = S⁻¹ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
        show (-(1 : ℝ) / 3) * ((6 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hS_pos.le, Real.rpow_natCast, inv_pow]
    have hL6 : (Real.sqrt L) ^ 6 = L ^ 3 := by
      calc (Real.sqrt L) ^ 6 = ((Real.sqrt L) ^ 2) ^ 3 := by ring
        _ = L ^ 3 := by rw [Real.sq_sqrt hL_pos.le]
    have hε6 : ε ^ 6 = 2 ^ 48 * (m : ℝ) * S⁻¹ ^ 2 * L ^ 3 := by
      calc ε ^ 6
          = 2 ^ 48 * ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 * (S ^ (-(1 : ℝ) / 3)) ^ 6 *
              (Real.sqrt L) ^ 6 := by dsimp [ε]; ring
        _ = 2 ^ 48 * (m : ℝ) * S⁻¹ ^ 2 * L ^ 3 := by rw [hm6, hS6, hL6]
    have hrhs6 : (2⁻¹ ^ 10 * α ^ 2 * ((s₁ : ℝ) / S) ^ 2) ^ 6 =
        2 ^ 48 * (2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 * S⁻¹ ^ 10 * L⁻¹ ^ 3) *
          S⁻¹ ^ 2 * L ^ 3 := by
      have hL_ne : L ≠ 0 := hL_pos.ne'
      have hS_ne : S ≠ 0 := hS_pos.ne'
      field_simp
    have hpow6 : ε ^ 6 < (2⁻¹ ^ 10 * α ^ 2 * ((s₁ : ℝ) / S) ^ 2) ^ 6 := by
      rw [hε6, hrhs6]
      have hmul := mul_lt_mul_of_pos_left hm_hi (by positivity : (0 : ℝ) < 2 ^ 48)
      have hmul2 := mul_lt_mul_of_pos_right hmul (by positivity : (0 : ℝ) < S⁻¹ ^ 2 * L ^ 3)
      linarith only [hmul2]
    exact lt_of_pow_lt_pow_left₀ 6 (by positivity) hpow6
  have hε_hi_28 : ε ≤ 2⁻¹ ^ 8 * ((s₁ : ℝ) / S) ^ 2 := by
    have hα_sq : α ^ 2 ≤ 1 := pow_le_one₀ hα₀.le hα₁
    have h1 : (2⁻¹ : ℝ) ^ 10 * α ^ 2 ≤ 2⁻¹ ^ 8 * 1 := by
      have h2 : (2⁻¹ : ℝ) ^ 10 ≤ 2⁻¹ ^ 8 := by norm_num
      nlinarith only [hα_sq, h2]
    exact hε_hi_strict.le.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) (sq_nonneg _))
  have hsS_le_half : (s₁ : ℝ) / S ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num)]
    dsimp [S]; linarith only [hs_r]
  have hε_le_αhalf : ε ≤ α / 2 := by
    have hsq : ((s₁ : ℝ) / S) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsS_le_half 2
    have hα_sq : α ^ 2 ≤ α := by nlinarith only [hα₀, hα₁]
    have h1 : 2⁻¹ ^ 10 * α ^ 2 * ((s₁ : ℝ) / S) ^ 2 ≤ 2⁻¹ ^ 10 * α * (1 / 2) ^ 2 := by gcongr
    nlinarith only [hε_hi_strict, h1, hα₀]
  have hε_le_one : ε ≤ 1 := by linarith only [hε_le_αhalf, hα₁]
  have hlog_ε : 2 / L ≤ 1 - ε := by
    have h1 : 2 / L < 2 / 58 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog_58
    linarith only [h1, hε_le_αhalf, hα₁]
  have hsm_half : S ≤ (1 - ε / 2) * (m : ℝ) := by
    have h1 : 1 ≤ (1 - ε / 2) * (1 + α) := by
      have h2 : ε ≤ α := by linarith only [hε_le_αhalf, hα₀]
      nlinarith only [hα₀, hα₁, hε_pos, hε_le_αhalf, h2]
    calc S = 1 * S := (one_mul S).symm
      _ ≤ ((1 - ε / 2) * (1 + α)) * S := mul_le_mul_of_nonneg_right h1 hS_pos.le
      _ = (1 - ε / 2) * ((1 + α) * S) := by ring
      _ ≤ (1 - ε / 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hm_lo (by linarith only [hε_le_one])
  have hQ_ge : 2 ^ 100 ≤ Q := by
    have hm120 : (2 : ℝ) ^ (120 : ℕ) ≤ (m : ℝ) := hS_big.trans hm_ge_S
    have hm_rpow : (2 : ℝ) ^ (20 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 6) := by
      calc (2 : ℝ) ^ (20 : ℝ)
          = ((2 : ℝ) ^ ((120 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (m : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity)
            (by rw [Real.rpow_natCast]; exact hm120) (by norm_num)
    have hS_rpow : (2 : ℝ) ^ (80 : ℝ) ≤ S ^ ((2 : ℝ) / 3) := by
      calc (2 : ℝ) ^ (80 : ℝ)
          = ((2 : ℝ) ^ ((120 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ S ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity)
            (by rw [Real.rpow_natCast]; exact hS_big) (by norm_num)
    have hsqrt_ge1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by linarith only [hlog_58])
    have h2_100 : (2 : ℝ) ^ 100 = (2 : ℝ) ^ (20 : ℝ) * (2 : ℝ) ^ (80 : ℝ) * 1 := by
      rw [mul_one, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; norm_num
    rw [h2_100]
    exact mul_le_mul (mul_le_mul hm_rpow hS_rpow (by positivity) (by positivity))
      hsqrt_ge1 (by positivity) (by positivity)
  have h16_αεm : 16 ≤ α * ε * (m : ℝ) := by
    have hs₁_le_S : (s₁ : ℝ) ≤ S := by dsimp [S]; linarith only [hs_r]
    have hS_split : S ^ ((11 : ℝ) / 12) * S ^ ((1 : ℝ) / 12) = S := by
      rw [← Real.rpow_add hS_pos]; norm_num
    have h1 : 2 ^ 10 * α⁻¹ * L ^ ((1 : ℝ) / 4) ≤ S ^ ((1 : ℝ) / 12) := by
      have hS11_pos : 0 < S ^ ((11 : ℝ) / 12) := Real.rpow_pos_of_pos hS_pos _
      have hle : S ^ ((11 : ℝ) / 12) * (2 ^ 10 * α⁻¹ * L ^ ((1 : ℝ) / 4)) ≤
          S ^ ((11 : ℝ) / 12) * S ^ ((1 : ℝ) / 12) := by
        rw [hS_split]
        calc S ^ ((11 : ℝ) / 12) * (2 ^ 10 * α⁻¹ * L ^ ((1 : ℝ) / 4))
            = 2 ^ 10 * α⁻¹ * S ^ ((11 : ℝ) / 12) * L ^ ((1 : ℝ) / 4) := by ring
          _ ≤ (s₁ : ℝ) := hs₁_lo
          _ ≤ S := hs₁_le_S
      exact le_of_mul_le_mul_left hle hS11_pos
    have hα_lb : 2 ^ 10 * L ^ ((1 : ℝ) / 4) * S ^ (-(1 : ℝ) / 12) ≤ α := by
      have h2 : 2 ^ 10 * L ^ ((1 : ℝ) / 4) ≤ α * S ^ ((1 : ℝ) / 12) := by
        have hm := mul_le_mul_of_nonneg_left h1 hα₀.le
        have hl : α * (2 ^ 10 * α⁻¹ * L ^ ((1 : ℝ) / 4)) = 2 ^ 10 * L ^ ((1 : ℝ) / 4) := by
          field_simp [hα₀.ne']
        linarith only [hm, hl]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hS_pos.le (-(1 : ℝ) / 12))
      have hS_cancel : S ^ ((1 : ℝ) / 12) * S ^ (-(1 : ℝ) / 12) = 1 := by
        rw [← Real.rpow_add hS_pos]; norm_num
      calc 2 ^ 10 * L ^ ((1 : ℝ) / 4) * S ^ (-(1 : ℝ) / 12)
          ≤ α * S ^ ((1 : ℝ) / 12) * S ^ (-(1 : ℝ) / 12) := h3
        _ = α * (S ^ ((1 : ℝ) / 12) * S ^ (-(1 : ℝ) / 12)) := by ring
        _ = α := by rw [hS_cancel, mul_one]
    have hm76 : S ^ ((7 : ℝ) / 6) ≤ (m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) := by
      have h1 : (m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) = (m : ℝ) ^ ((7 : ℝ) / 6) := by
        conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_pos]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow hS_pos.le hm_ge_S (by norm_num)
    have hS34 : S ^ (-(1 : ℝ) / 12) * (S ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3)) =
        S ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]; norm_num
    have hL34 : L ^ ((1 : ℝ) / 4) * Real.sqrt L = L ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    have hS_ge1 : 1 ≤ S ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith only [hS_ge2]) (by norm_num)
    have hL_ge1 : 1 ≤ L ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith only [hlog_58]) (by norm_num)
    calc (16 : ℝ) ≤ 2 ^ 18 * 1 * 1 := by norm_num
      _ ≤ 2 ^ 18 * S ^ ((3 : ℝ) / 4) * L ^ ((3 : ℝ) / 4) := by gcongr
      _ = (2 ^ 10 * L ^ ((1 : ℝ) / 4) * S ^ (-(1 : ℝ) / 12)) *
            (2 ^ 8 * S ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * Real.sqrt L) := by
          rw [← hS34, ← hL34]; ring
      _ ≤ α * (2 ^ 8 * ((m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ)) *
            S ^ (-(1 : ℝ) / 3) * Real.sqrt L) := by gcongr
      _ = α * ε * (m : ℝ) := by dsimp [ε]; ring
  exact ⟨hε_pos, hεS, hcont_exp, hsqrt_eps, hε_hi_strict, hε_hi_28, hε_le_one, hlog_ε,
    hsm_half, hQ_ge, h16_αεm⟩

private lemma rprod_nonneg {s₁ s₂ m : ℕ} {ε : ℝ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1) (hεm : 2 ≤ ε * (m : ℝ))
    (hsm : (s₁ : ℝ) + (s₂ : ℝ) ≤ (1 - ε / 2) * (m : ℝ)) :
    0 ≤ Ring.choose ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
      Ring.choose ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  have ha0 := card_type_a_subsets_le (A₁ := ∅) (A₂ := ∅) hs₁ hs₂ hε_nn hε_le hεm hsm
    (by
      simp only [card_empty, CharP.cast_eq_zero, add_zero]
      exact mul_nonneg (by linarith only [hε_le]) (Nat.cast_nonneg m))
  rw [card_product, card_powersetCard, card_powersetCard, card_empty,
    Nat.choose_eq_zero_of_lt (by omega : 0 < s₁), zero_mul, Nat.cast_zero, mul_assoc] at ha0
  exact nonneg_of_mul_nonneg_right ha0 (Real.exp_pos _)

/-! ### Main quantitative approximate structure theorem -/

private lemma approx_container_bad_le {s₁ s₂ m n : ℕ} {α : ℝ}
    {P : Finset ℤ × Finset ℤ → Prop}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) (hsm : s₁ + s₂ ≤ m)
    (hm_lo : (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ))
    (hε_pos : 0 < 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
      Real.sqrt (Real.log (n : ℝ)))
    (hε_hi_28 : 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ)) ≤
      2⁻¹ ^ 8 * ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ^ 2)
    (hε_hi_210 : 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ)) ≤
      2⁻¹ ^ 10 * α ^ 2 * ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ^ 2)
    (hε_le_one : 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
      Real.sqrt (Real.log (n : ℝ)) ≤ 1)
    (hlog_ε : 2 / Real.log (n : ℝ) ≤
      1 - 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ)))
    (hsm_half : (s₁ : ℝ) + (s₂ : ℝ) ≤
      (1 - 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ)) / 2) * (m : ℝ))
    (hQ_ge : 2 ^ 100 ≤ (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) *
      Real.sqrt (Real.log (n : ℝ)))
    (h16_αεm : 16 ≤ α * (2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) *
      ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))) * (m : ℝ))
    (hεS : (2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ))) * ((s₁ : ℝ) + (s₂ : ℝ)) =
      2 ^ 8 * ((m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ))))
    (hP_intro : ∀ (X : Finset ℤ × Finset ℤ) (d : ℤ) (P₁ P₂ : Finset ℤ),
      IsIntArithProg d P₁ → IsIntArithProg d P₂ →
      (#P₁ : ℝ) ≤ ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 4 * Real.sqrt
        (2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
          Real.sqrt (Real.log (n : ℝ)))) * (m : ℝ) →
      (#P₂ : ℝ) ≤ ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 4 * Real.sqrt
        (2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
          Real.sqrt (Real.log (n : ℝ)))) * (m : ℝ) →
      (#(X.1 \ P₁) : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
        ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) →
      (#(X.2 \ P₂) : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
        ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) →
      P X)
    {T : Finset ℤ × Finset ℤ × Finset ℤ}
    (hTs1 : s₁ ≤ #T.1) (hTs2 : s₂ ≤ #T.2.1) (hTm : #T.2.2 ≤ m)
    (hTstr : max (#T.1 : ℝ) (#T.2.1 : ℝ) ≤ (m : ℝ) / Real.log (n : ℝ) ∨
      (#((T.1 ×ˢ T.2.1).filter (fun p ↦ p.1 + p.2 ∉ T.2.2)) : ℝ) ≤
        (2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) *
          Real.sqrt (Real.log (n : ℝ)) / 2) ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ)) :
    (#(@Finset.filter (Finset ℤ × Finset ℤ) (fun X ↦ ¬ P X) (Classical.decPred _)
        (T.1.powersetCard s₁ ×ˢ T.2.1.powersetCard s₂)) : ℝ) ≤
      Real.exp (-(128 * ((m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) *
          Real.sqrt (Real.log (n : ℝ))))) *
        Ring.choose ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
        Ring.choose ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  classical
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  set Q : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))
  set ε : ℝ := 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))
  have hs₂ : 1 ≤ s₂ := hs₁.trans hs
  have hm_pos_nat : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hQ_pos : 0 < Q := by dsimp [Q]; linarith only [hQ_ge]
  have hεm_ge8 : 8 ≤ ε * (m : ℝ) := by
    have h1 : α * (ε * (m : ℝ)) ≤ 1 * (ε * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hα₁ (by positivity)
    linarith only [h16_αεm, h1]
  have hcont : max (#T.1 : ℝ) (#T.2.1 : ℝ) ≤ (m : ℝ) / Real.log (n : ℝ) ∨
      (#((T.1 ×ˢ T.2.1).filter (fun p ↦ p.1 + p.2 ∉ T.2.2)) : ℝ) <
        ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ) := by
    rcases hTstr with hmax | hbad
    · exact Or.inl hmax
    · right
      have hT1_pos : (0 : ℝ) < (#T.1 : ℝ) := by exact_mod_cast hs₁.trans hTs1
      have hT2_pos : (0 : ℝ) < (#T.2.1 : ℝ) := by exact_mod_cast hs₂.trans hTs2
      have h1 : (ε / 2) ^ 2 < ε ^ 2 := by nlinarith only [hε_pos]
      have hlt : (ε / 2) ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ) < ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h1 hT1_pos) hT2_pos
      exact hbad.trans_lt hlt
  obtain ⟨hsum_ub, htri⟩ := container_triple_trichotomy hs₁ hs hε_pos hε_hi_28
    ((div_le_iff₀ hε_pos).mpr (by linarith only [hεm_ge8])) hlog_ε (card_pos.mp (hs₁.trans hTs1))
    (card_pos.mp (hs₂.trans hTs2)) hTm hcont
  have hexp_eq : Real.exp (-(ε / 2) * S) = Real.exp (-(128 * Q)) := by
    congr 1; linarith only [hεS]
  let BadT := @Finset.filter (Finset ℤ × Finset ℤ) (fun X ↦ ¬ P X) (Classical.decPred _)
    (T.1.powersetCard s₁ ×ˢ T.2.1.powersetCard s₂)
  have hsub_all : BadT ⊆ T.1.powersetCard s₁ ×ˢ T.2.1.powersetCard s₂ :=
    @Finset.filter_subset _ (fun X ↦ ¬ P X) (Classical.decPred _) _
  by_cases hcase_a : (#T.1 : ℝ) + (#T.2.1 : ℝ) ≤ (1 - ε) * (m : ℝ)
  · have ha := card_type_a_subsets_le hs₁ hs₂ hε_pos.le hε_le_one (by linarith only [hεm_ge8])
      hsm_half hcase_a
    rw [hexp_eq] at ha
    exact (Nat.cast_le.mpr (card_le_card hsub_all)).trans ha
  by_cases hcase_b : ((s₁ : ℝ) / S + 2 * Real.sqrt ε) * (m : ℝ) < (#T.1 : ℝ) ∨
      ((s₂ : ℝ) / S + 2 * Real.sqrt ε) * (m : ℝ) < (#T.2.1 : ℝ)
  · have hε_lo : 2 ^ 10 / (m : ℝ) ^ 2 ≤ ε := by
      rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
      have h16_εm : 16 ≤ ε * (m : ℝ) := by
        have h1 : α * (ε * (m : ℝ)) ≤ 1 * (ε * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hα₁ (by positivity)
        linarith only [h16_αεm, h1]
      have hε_ub : ε ≤ 2⁻¹ ^ 10 := by
        have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
        have hhalf : (s₁ : ℝ) / S ≤ 1 / 2 :=
          (div_le_iff₀ hS_pos).mpr (by dsimp [S]; linarith only [hs_r])
        have hsq : ((s₁ : ℝ) / S) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have : 0 ≤ (s₁ : ℝ) / S := by positivity
          nlinarith only [hhalf, this]
        calc ε ≤ 2⁻¹ ^ 8 * ((s₁ : ℝ) / S) ^ 2 := hε_hi_28
          _ ≤ 2⁻¹ ^ 8 * (1 / 2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2⁻¹ ^ 10 := by norm_num
      have hm2 : (2 ^ 14 : ℝ) ≤ (m : ℝ) := by nlinarith only [h16_εm, hε_ub, hm_pos]
      have h1 : (16 : ℝ) * (2 ^ 14 : ℝ) ≤ (ε * (m : ℝ)) * (m : ℝ) :=
        mul_le_mul h16_εm hm2 (by positivity) (by positivity)
      linarith only [h1]
    have hε_αm : 16 / (α * (m : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hα₀ hm_pos)]
      linarith only [h16_αεm]
    have hε_hi : ε ≤ α ^ 2 * min ((s₁ : ℝ) ^ 2) ((s₂ : ℝ) ^ 2) / (2 ^ 10 * S ^ 2) := by
      have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
      rw [min_eq_left (pow_le_pow_left₀ (Nat.cast_nonneg s₁) hs_r 2)]
      refine hε_hi_210.trans_eq ?_
      rw [inv_pow]
      field_simp
    have hb := card_type_b_subsets_le hs₁ hs₂ hm_pos_nat hα₀ hα₁ hm_lo hε_lo hε_αm hε_hi
      hsum_ub hcase_b
    rw [hexp_eq] at hb
    exact (Nat.cast_le.mpr (card_le_card hsub_all)).trans hb
  have hcase_c : ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
      IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
      (#P₁ : ℝ) ≤ ((s₁ : ℝ) / S + 4 * Real.sqrt ε) * (m : ℝ) ∧
      (#P₂ : ℝ) ≤ ((s₂ : ℝ) / S + 4 * Real.sqrt ε) * (m : ℝ) ∧
      (#(T.1 \ P₁) : ℝ) ≤ ε * (#T.1 : ℝ) ∧
      (#(T.2.1 \ P₂) : ℝ) ≤ ε * (#T.2.1 : ℝ) := by
    rcases htri with ha | hb | hc
    · exact absurd ha hcase_a
    · exact absurd hb hcase_b
    · exact hc
  push Not at hcase_a hcase_b
  obtain ⟨d, P₁, P₂, hP₁_ap, hP₂_ap, hP₁_len, hP₂_len, hsd₁, hsd₂⟩ := hcase_c
  let k : ℕ := ⌊2 ^ 11 * α⁻¹ * Q⌋₊ + 1
  have hsub_out : BadT ⊆
      (T.1.powersetCard s₁ ×ˢ T.2.1.powersetCard s₂).filter
        (fun X ↦ k ≤ #(X.1 \ P₁) ∨ k ≤ #(X.2 \ P₂)) := by
    intro X hX
    rw [@Finset.mem_filter _ (fun X ↦ ¬ P X) (Classical.decPred _)] at hX
    rw [mem_filter]
    refine ⟨hX.1, ?_⟩
    by_contra hnot
    push Not at hnot
    have hT1_le : (#(X.1 \ P₁) : ℝ) ≤ 2 ^ 11 * α⁻¹ * Q :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hnot.1)).trans (Nat.floor_le (by positivity))
    have hT2_le : (#(X.2 \ P₂) : ℝ) ≤ 2 ^ 11 * α⁻¹ * Q :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hnot.2)).trans (Nat.floor_le (by positivity))
    exact hX.2 (hP_intro X d P₁ P₂ hP₁_ap hP₂_ap
      (hP₁_len.trans_eq (by dsimp only [S, ε]))
      (hP₂_len.trans_eq (by dsimp only [S, ε]))
      (hT1_le.trans_eq (by dsimp only [Q, S]; ring))
      (hT2_le.trans_eq (by dsimp only [Q, S]; ring)))
  have hk_cond : 8 * α⁻¹ * ε * S ≤ (k : ℝ) := by
    have heq : 8 * α⁻¹ * ε * S = 2 ^ 11 * α⁻¹ * Q := by
      calc 8 * α⁻¹ * ε * S = 8 * α⁻¹ * (ε * S) := by ring
        _ = 8 * α⁻¹ * (2 ^ 8 * Q) := by rw [hεS]
        _ = 2 ^ 11 * α⁻¹ * Q := by ring
    rw [heq]
    have hk_r : (k : ℝ) = (⌊2 ^ 11 * α⁻¹ * Q⌋₊ : ℝ) + 1 := by dsimp [k]; push_cast; rfl
    linarith [Nat.lt_floor_add_one (2 ^ 11 * α⁻¹ * Q)]
  have h1_le_αinv : 1 ≤ α⁻¹ := (one_le_inv₀ hα₀).mpr hα₁
  have h6 : 6 ≤ α⁻¹ * ε * S := by
    have h1 : 2 ^ 8 * Q ≤ α⁻¹ * (2 ^ 8 * Q) := le_mul_of_one_le_left (by positivity) h1_le_αinv
    have h2 : α⁻¹ * ε * S = α⁻¹ * (ε * S) := by ring
    rw [h2, hεS]; linarith only [h1, hQ_ge]
  have hc := card_type_c_outlier_subsets_le hs₁ hs hsm hα₀ hα₁ hε_pos hε_hi_28
    (by linarith only [hεm_ge8]) hk_cond h6 hsum_ub hcase_a.le hcase_b.1 hcase_b.2 hsd₁ hsd₂
  have hexp_c : Real.exp (-(α⁻¹ * ε * S)) ≤ Real.exp (-(128 * Q)) := by
    apply Real.exp_le_exp.mpr
    have h1 : 2 ^ 8 * Q ≤ α⁻¹ * (2 ^ 8 * Q) := le_mul_of_one_le_left (by positivity) h1_le_αinv
    have h2 : α⁻¹ * ε * S = α⁻¹ * (ε * S) := by ring
    rw [h2, hεS]; linarith only [h1, hQ_pos]
  have hbase_nn := rprod_nonneg hs₁ hs₂ hε_pos.le hε_le_one (by linarith only [hεm_ge8]) hsm_half
  calc (#BadT : ℝ)
      ≤ (#((T.1.powersetCard s₁ ×ˢ T.2.1.powersetCard s₂).filter
          (fun X ↦ k ≤ #(X.1 \ P₁) ∨ k ≤ #(X.2 \ P₂))) : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub_out)
    _ ≤ Real.exp (-(α⁻¹ * ε * S)) *
          Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ := hc
    _ = Real.exp (-(α⁻¹ * ε * S)) *
          (Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
            Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂) := by ring
    _ ≤ Real.exp (-(128 * Q)) *
          (Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
            Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂) :=
          mul_le_mul_of_nonneg_right hexp_c hbase_nn
    _ = Real.exp (-(128 * Q)) *
          Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ := by ring

/-- Quantitative approximate structure theorem for pairs `(X₁, X₂)` of subsets of `[n]` of
sizes `s₁ ≤ s₂` with `|X₁ + X₂| ≤ m`: outside an exponentially small exception set of density at
most `exp (-32 * m^(1/6) * (s₁ + s₂)^(2/3) * sqrt (log n))`, both `X₁` and `X₂` have small
outlier subsets `T₁, T₂` outside arithmetic progressions `P₁, P₂` with a common positive
difference and lengths
`s_i * m / (s₁ + s₂) + 2^6 * m^(13/12) * (s₁ + s₂)^(-1/6) * (log n)^(1/4)`. -/
theorem thm_approximatestructure {s₁ s₂ n m : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂)
    (hfit : s₂ * m ≤ (s₁ + s₂) * n)
    (hs₁_lo : 2 ^ 10 * α⁻¹ * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((11 : ℝ) / 12) *
      Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (s₁ : ℝ))
    (hm_lo : (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) < 2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 *
      ((s₁ : ℝ) + (s₂ : ℝ))⁻¹ ^ 10 * (Real.log (n : ℝ))⁻¹ ^ 3) :
    (1 - Real.exp (-(2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) *
      ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))))) *
      (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) ≤
    (#(@Finset.filter (Finset ℤ × Finset ℤ)
        (fun X ↦ ∃ (d : ℤ) (P₁ P₂ T₁ T₂ : Finset ℤ),
          IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
          T₁ ⊆ X.1 ∧ T₂ ⊆ X.2 ∧
          (#T₁ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
            ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
          (#T₂ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
            ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
          (#P₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
            2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
              Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
          (#P₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
            2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
              Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
          X.1 \ T₁ ⊆ P₁ ∧ X.2 \ T₂ ⊆ P₂)
        (Classical.decPred _)
        (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) : ℝ) := by
  classical
  obtain ⟨hlog_58, hsm_nat, hs₁_120, hlog_le_s₂, hm_ub⟩ :=
    approx_param_bounds hα₀ hα₁ hs₁ hs hfit hm_lo hm_hi
  obtain ⟨hε_pos, hεS, hcont_exp, hsqrt_eps, hε_hi_strict, hε_hi_28, hε_le_one, hlog_ε,
      hsm_half, hQ_ge, h16_αεm⟩ :=
    approx_eps_identities hα₀ hα₁ hs₁ hs hlog_58 hs₁_120 hs₁_lo hm_lo hm_hi
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  set Q : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))
  set ε : ℝ := 2 ^ 8 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))
  obtain ⟨𝒜, h𝒜_card, h𝒜_cov, h𝒜_str⟩ := thm_containerfamily_add (F₁ := natInterval n)
    (F₂ := natInterval n) (ε := ε / 2) (by linarith only [hε_pos]) hlog_le_s₂ hs
    (by omega : s₂ ≤ m) hm_ub (card_natInterval n) (card_natInterval n)
  rw [hcont_exp] at h𝒜_card
  let B := boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m
  let P : Finset ℤ × Finset ℤ → Prop := fun X ↦
    ∃ (d : ℤ) (P₁ P₂ T₁ T₂ : Finset ℤ),
      IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
      T₁ ⊆ X.1 ∧ T₂ ⊆ X.2 ∧
      (#T₁ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
        ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
      (#T₂ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
        ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
      (#P₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
        2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
          Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      (#P₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
        2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
          Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      X.1 \ T₁ ⊆ P₁ ∧ X.2 \ T₂ ⊆ P₂
  let G := @Finset.filter (Finset ℤ × Finset ℤ) P (Classical.decPred _) B
  let 𝒜_good := 𝒜.filter (fun T ↦ s₁ ≤ #T.1 ∧ s₂ ≤ #T.2.1 ∧ #T.2.2 ≤ m)
  let Bad : Finset ℤ × Finset ℤ × Finset ℤ → Finset (Finset ℤ × Finset ℤ) :=
    fun T ↦ @Finset.filter (Finset ℤ × Finset ℤ) (fun X ↦ ¬ P X) (Classical.decPred _)
      (T.1.powersetCard s₁ ×ˢ T.2.1.powersetCard s₂)
  have hBG_sub : B \ G ⊆ 𝒜_good.biUnion Bad := by
    intro X hX
    obtain ⟨hXB, hnG⟩ := mem_sdiff.mp hX
    have hnP : ¬ P X := fun hPX ↦
      hnG ((@Finset.mem_filter _ P (Classical.decPred _) B X).mpr ⟨hXB, hPX⟩)
    obtain ⟨hX1_sub, hX1_card, hX2_sub, hX2_card, hX_sum⟩ := mem_boundedSumsetPairs_iff.mp hXB
    obtain ⟨T, hT_mem, hT1, hT2, hT3⟩ :=
      h𝒜_cov hX1_sub hX1_card hX2_sub hX2_card hX_sum
    have hT_good : T ∈ 𝒜_good := mem_filter.mpr ⟨hT_mem,
      hX1_card ▸ card_le_card hT1, hX2_card ▸ card_le_card hT2,
      (card_le_card hT3).trans hX_sum⟩
    refine mem_biUnion.mpr ⟨T, hT_good,
      (@Finset.mem_filter _ (fun X ↦ ¬ P X) (Classical.decPred _) _ _).mpr ⟨mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨hT1, hX1_card⟩, mem_powersetCard.mpr ⟨hT2, hX2_card⟩⟩, hnP⟩⟩
  have hP_intro : ∀ (X : Finset ℤ × Finset ℤ) (d : ℤ) (P₁ P₂ : Finset ℤ),
      IsIntArithProg d P₁ → IsIntArithProg d P₂ →
      (#P₁ : ℝ) ≤ ((s₁ : ℝ) / S + 4 * Real.sqrt ε) * (m : ℝ) →
      (#P₂ : ℝ) ≤ ((s₂ : ℝ) / S + 4 * Real.sqrt ε) * (m : ℝ) →
      (#(X.1 \ P₁) : ℝ) ≤ 2 ^ 11 * α⁻¹ * Q → (#(X.2 \ P₂) : ℝ) ≤ 2 ^ 11 * α⁻¹ * Q →
      P X := by
    intro X d P₁ P₂ hP₁_ap hP₂_ap hP₁_len hP₂_len hT₁ hT₂
    have hP₁_ub : (#P₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / S +
        2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * S ^ (-(1 : ℝ) / 6) *
          Real.log (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have heq : ((s₁ : ℝ) / S + 4 * Real.sqrt ε) * (m : ℝ) =
          (s₁ : ℝ) * (m : ℝ) / S + 4 * Real.sqrt ε * (m : ℝ) := by ring
      linarith only [hP₁_len, heq, hsqrt_eps]
    have hP₂_ub : (#P₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / S +
        2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * S ^ (-(1 : ℝ) / 6) *
          Real.log (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have heq : ((s₂ : ℝ) / S + 4 * Real.sqrt ε) * (m : ℝ) =
          (s₂ : ℝ) * (m : ℝ) / S + 4 * Real.sqrt ε * (m : ℝ) := by ring
      linarith only [hP₂_len, heq, hsqrt_eps]
    refine ⟨d, P₁, P₂, X.1 \ P₁, X.2 \ P₂, hP₁_ap, hP₂_ap, sdiff_subset, sdiff_subset,
      hT₁.trans_eq (by dsimp only [Q, S]; ring), hT₂.trans_eq (by dsimp only [Q, S]; ring),
      hP₁_ub, hP₂_ub, ?_, ?_⟩ <;>
    · intro x hx
      rw [mem_sdiff] at hx
      by_contra hnx
      exact hx.2 (mem_sdiff.mpr ⟨hx.1, hnx⟩)
  set Rprod : ℝ := Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
    Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂
  have hterm : ∀ T ∈ 𝒜_good, (#(Bad T) : ℝ) ≤ Real.exp (-(128 * Q)) * Rprod := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨hT_mem, hTs1, hTs2, hTm⟩ := hT
    obtain ⟨_, _, _, hTstr⟩ := h𝒜_str T hT_mem
    exact (approx_container_bad_le (P := P) hα₀ hα₁ hs₁ hs hsm_nat hm_lo hε_pos hε_hi_28
      hε_hi_strict.le hε_le_one hlog_ε hsm_half hQ_ge h16_αεm hεS
      (fun X d P₁ P₂ h1 h2 hp1 hp2 ht1 ht2 ↦ hP_intro X d P₁ P₂ h1 h2
        (hp1.trans_eq (by dsimp only [S, ε]))
        (hp2.trans_eq (by dsimp only [S, ε]))
        (ht1.trans_eq (by dsimp only [Q, S]; ring))
        (ht2.trans_eq (by dsimp only [Q, S]; ring)))
      hTs1 hTs2 hTm hTstr).trans_eq (mul_assoc _ _ _)
  have hBG_sum : (#(B \ G) : ℝ) ≤ (#𝒜_good : ℝ) * (Real.exp (-(128 * Q)) * Rprod) := by
    have h1 : (#(B \ G) : ℝ) ≤ ∑ T ∈ 𝒜_good, (#(Bad T) : ℝ) := by
      exact_mod_cast (card_le_card hBG_sub).trans card_biUnion_le
    calc (#(B \ G) : ℝ)
        ≤ ∑ T ∈ 𝒜_good, (#(Bad T) : ℝ) := h1
      _ ≤ ∑ _T ∈ 𝒜_good, (Real.exp (-(128 * Q)) * Rprod) := sum_le_sum hterm
      _ = (#𝒜_good : ℝ) * (Real.exp (-(128 * Q)) * Rprod) := by
          rw [sum_const, nsmul_eq_mul]
  have hRprod_nn : 0 ≤ Rprod := rprod_nonneg hs₁ (hs₁.trans hs) hε_pos.le hε_le_one
    (by
      have h1 : α * (ε * (m : ℝ)) ≤ 1 * (ε * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hα₁ (by positivity)
      linarith only [h16_αεm, h1])
    hsm_half
  have h𝒜_good_le : (#𝒜_good : ℝ) ≤ Real.exp (64 * Q) :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (h𝒜_card.trans_eq (by congr 1; norm_num))
  have hRprod_le_B : Rprod ≤ (#B : ℝ) :=
    card_boundedSumsetPairs_ge_ringChoose hs₁ hs hsm_nat hfit
  have hQ_nn : 0 ≤ Q := by linarith only [hQ_ge]
  have hBG_le : (#(B \ G) : ℝ) ≤ Real.exp (-(2 ^ 5 * Q)) * (#B : ℝ) := by
    calc (#(B \ G) : ℝ)
        ≤ (#𝒜_good : ℝ) * (Real.exp (-(128 * Q)) * Rprod) := hBG_sum
      _ ≤ Real.exp (64 * Q) * (Real.exp (-(128 * Q)) * Rprod) :=
          mul_le_mul_of_nonneg_right h𝒜_good_le (mul_nonneg (Real.exp_nonneg _) hRprod_nn)
      _ = (Real.exp (64 * Q) * Real.exp (-(128 * Q))) * Rprod := by ring
      _ = Real.exp (-(64 * Q)) * Rprod := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(2 ^ 5 * Q)) * Rprod :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hQ_nn])) hRprod_nn
      _ ≤ Real.exp (-(2 ^ 5 * Q)) * (#B : ℝ) :=
          mul_le_mul_of_nonneg_left hRprod_le_B (Real.exp_nonneg _)
  have hpart : (#G : ℝ) + (#(B \ G) : ℝ) = (#B : ℝ) := by
    exact_mod_cast
      (add_comm (#G) (#(B \ G))).trans (card_sdiff_add_card_eq_card (filter_subset P B))
  rw [show 2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) =
      2 ^ 5 * Q by dsimp [Q]; ring]
  change (1 - Real.exp (-(2 ^ 5 * Q))) * (#B : ℝ) ≤ (#G : ℝ)
  linarith only [hBG_le, hpart]

/-! ### Asymptotic approximate structure theorem -/

private lemma easymain_small_m {c' δ ε α d₀ ε₀ : ℝ} {n s₂ s₁ m : ℕ}
    (hc'_pos : 0 < c') (hc'_le : c' ≤ 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ < 1 / 2) (hd₀_eq : Real.sqrt ε₀ = d₀)
    (hd₀_ε : d₀ ≤ ε) (hd₀_c : d₀ ≤ ε * c' / 10) (hd₀_52 : d₀ ≤ c' / 52)
    (hα_c : α ≤ ε * c' / 4) (hα_8 : α ≤ c' / 8)
    (hs₁_ge3 : 3 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂_M : 2 / d₀ ≤ (s₂ : ℝ))
    (hc'_s : c' * (s₂ : ℝ) ≤ (s₁ : ℝ)) (hsm : s₁ + s₂ ≤ m)
    (hm_lt : (m : ℝ) < (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ))) :
    (1 - δ) * (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) ≤
    (#(@Finset.filter (Finset ℤ × Finset ℤ)
        (fun X ↦ ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
          IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
          (#P₁ : ℝ) ≤ (1 + ε) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
          (#P₂ : ℝ) ≤ (1 + ε) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
          (#(X.1 \ P₁) : ℝ) ≤ ε * (s₁ : ℝ) ∧
          (#(X.2 \ P₂) : ℝ) ≤ ε * (s₂ : ℝ))
        (Classical.decPred _)
        (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) : ℝ) := by
  let P : Finset ℤ × Finset ℤ → Prop := fun X ↦
    ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
      IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
      (#P₁ : ℝ) ≤ (1 + ε) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
      (#P₂ : ℝ) ≤ (1 + ε) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
      (#(X.1 \ P₁) : ℝ) ≤ ε * (s₁ : ℝ) ∧ (#(X.2 \ P₂) : ℝ) ≤ ε * (s₂ : ℝ)
  let B := boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m
  have hall : ∀ X ∈ B, P X := by
    intro X hX
    obtain ⟨_, hX1_card, _, hX2_card, hX_sum⟩ := mem_boundedSumsetPairs_iff.mp hX
    have hN : 3 ≤ min #X.1 #X.2 := by
      rw [hX1_card, hX2_card]; exact le_min hs₁_ge3 (hs₁_ge3.trans hs)
    have hM : 2 / Real.sqrt ε₀ ≤ (max #X.1 #X.2 : ℝ) := by
      rw [hX1_card, hX2_card, hd₀_eq]
      exact hs₂_M.trans (by exact_mod_cast le_max_right s₁ s₂)
    have hΓ_card : (1 - ε₀) * (#X.1 : ℝ) * (#X.2 : ℝ) ≤ (#(X.1 ×ˢ X.2) : ℝ) := by
      rw [card_product, Nat.cast_mul]
      have hprod_nn : 0 ≤ (#X.1 : ℝ) * (#X.2 : ℝ) := by positivity
      nlinarith only [hε₀_pos, hprod_nn]
    have hs₁_r : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg s₁
    have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
    have hS_pos : (0 : ℝ) < (s₁ : ℝ) + (s₂ : ℝ) := by
      have : (3 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁_ge3
      linarith only [this, hs_r]
    have hsm_r : ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hsm
    have hm_r : (#(X.1 + X.2) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hX_sum
    have hα_nn : 0 ≤ α := by nlinarith only [hm_lt, hS_pos, hsm_r]
    have hr : (#(restrictedSumset (X.1 ×ˢ X.2)) : ℝ) - (#X.1 : ℝ) - (#X.2 : ℝ) <
        (min #X.1 #X.2 : ℝ) / 2 - 13 * Real.sqrt ε₀ * (max #X.1 #X.2 : ℝ) := by
      rw [restrictedSumset_product, hX1_card, hX2_card, hd₀_eq,
        min_eq_left hs_r, max_eq_right hs_r]
      have hlhs : (#(X.1 + X.2) : ℝ) - (s₁ : ℝ) - (s₂ : ℝ) < α * ((s₁ : ℝ) + (s₂ : ℝ)) := by
        linarith only [hm_r, hm_lt]
      have hα_bd : α * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (c' / 4) * (s₂ : ℝ) := by
        have h1 : α * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (c' / 8) * (2 * (s₂ : ℝ)) := by
          calc α * ((s₁ : ℝ) + (s₂ : ℝ))
              ≤ (c' / 8) * ((s₁ : ℝ) + (s₂ : ℝ)) := mul_le_mul_of_nonneg_right hα_8 hS_pos.le
            _ ≤ (c' / 8) * (2 * (s₂ : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith only [hs_r]) (by positivity)
        linarith only [h1]
      have hrhs : (c' / 4) * (s₂ : ℝ) ≤ (s₁ : ℝ) / 2 - 13 * d₀ * (s₂ : ℝ) := by
        have hs₂_nn : 0 ≤ (s₂ : ℝ) := Nat.cast_nonneg s₂
        have h1 : 13 * d₀ * (s₂ : ℝ) ≤ (c' / 4) * (s₂ : ℝ) := by nlinarith only [hd₀_52, hs₂_nn]
        linarith only [hc'_s, h1]
      linarith only [hlhs, hα_bd, hrhs]
    obtain ⟨d, P₁, P₂, hP₁_ap, hP₂_ap, hP₁_len, hP₂_len, hP₁_int, hP₂_int⟩ :=
      prop_freiman3k4robust hε₀_pos hε₀_half hN hM Subset.rfl hΓ_card hr
    rw [restrictedSumset_product] at hP₁_len hP₂_len
    rw [hX1_card, hX2_card, hd₀_eq, max_eq_right hs_r] at hP₁_len hP₂_len
    rw [hX1_card, hd₀_eq] at hP₁_int
    rw [hX2_card, hd₀_eq] at hP₂_int
    have hr_ub : (#(X.1 + X.2) : ℝ) - (s₁ : ℝ) - (s₂ : ℝ) ≤ 2 * α * (s₂ : ℝ) := by
      have h1 : α * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ 2 * α * (s₂ : ℝ) := by
        calc α * ((s₁ : ℝ) + (s₂ : ℝ))
            ≤ α * (2 * (s₂ : ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hs_r]) hα_nn
          _ = 2 * α * (s₂ : ℝ) := by ring
      linarith only [hm_r, hm_lt, h1]
    have hs₂_nn : (0 : ℝ) ≤ (s₂ : ℝ) := Nat.cast_nonneg s₂
    have h2α_s₂ : 2 * α * (s₂ : ℝ) ≤ (ε / 2) * (s₁ : ℝ) := by
      calc 2 * α * (s₂ : ℝ)
          ≤ 2 * (ε * c' / 4) * (s₂ : ℝ) := by gcongr
        _ = (ε / 2) * (c' * (s₂ : ℝ)) := by ring
        _ ≤ (ε / 2) * (s₁ : ℝ) := mul_le_mul_of_nonneg_left hc'_s (by positivity)
    have h5d₀_s₂ : 5 * d₀ * (s₂ : ℝ) ≤ (ε / 2) * (s₁ : ℝ) := by
      calc 5 * d₀ * (s₂ : ℝ)
          ≤ 5 * (ε * c' / 10) * (s₂ : ℝ) := by gcongr
        _ = (ε / 2) * (c' * (s₂ : ℝ)) := by ring
        _ ≤ (ε / 2) * (s₁ : ℝ) := mul_le_mul_of_nonneg_left hc'_s (by positivity)
    have hm_div_ge1 : 1 ≤ (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) := (one_le_div hS_pos).mpr hsm_r
    have hP₁_ub : (#P₁ : ℝ) ≤ (1 + ε) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) := by
      have h1 : (#P₁ : ℝ) ≤ (1 + ε) * (s₁ : ℝ) := by
        linarith only [hP₁_len, hr_ub, h2α_s₂, h5d₀_s₂]
      have h2 : (s₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) := by
        calc (s₁ : ℝ) = (s₁ : ℝ) * 1 := (mul_one _).symm
          _ ≤ (s₁ : ℝ) * ((m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) :=
              mul_le_mul_of_nonneg_left hm_div_ge1 hs₁_r
          _ = (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) := (mul_div_assoc _ _ _).symm
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hP₂_ub : (#P₂ : ℝ) ≤ (1 + ε) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) := by
      have h2α2 : 2 * α * (s₂ : ℝ) ≤ (ε / 2) * (s₂ : ℝ) := by
        have h1 : 2 * (ε * c' / 4) ≤ ε / 2 := by nlinarith only [hε, hc'_le]
        exact mul_le_mul_of_nonneg_right (by linarith only [hα_c, h1]) hs₂_nn
      have h5d2 : 5 * d₀ * (s₂ : ℝ) ≤ (ε / 2) * (s₂ : ℝ) := by
        have h1 : 5 * (ε * c' / 10) ≤ ε / 2 := by nlinarith only [hε, hc'_le]
        exact mul_le_mul_of_nonneg_right (by linarith only [hd₀_c, h1]) hs₂_nn
      have h1 : (#P₂ : ℝ) ≤ (1 + ε) * (s₂ : ℝ) := by
        linarith only [hP₂_len, hr_ub, h2α2, h5d2]
      have h2 : (s₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) := by
        calc (s₂ : ℝ) = (s₂ : ℝ) * 1 := (mul_one _).symm
          _ ≤ (s₂ : ℝ) * ((m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) :=
              mul_le_mul_of_nonneg_left hm_div_ge1 hs₂_nn
          _ = (s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) := (mul_div_assoc _ _ _).symm
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hsd₁ : (#(X.1 \ P₁) : ℝ) ≤ ε * (s₁ : ℝ) := by
      have hp := card_inter_add_card_sdiff X.1 P₁
      rw [inter_comm, hX1_card] at hp
      have hp_r : (#(P₁ ∩ X.1) : ℝ) + (#(X.1 \ P₁) : ℝ) = (s₁ : ℝ) := by exact_mod_cast hp
      have hd_r : d₀ * (s₁ : ℝ) ≤ ε * (s₁ : ℝ) := mul_le_mul_of_nonneg_right hd₀_ε hs₁_r
      linarith only [hp_r, hP₁_int, hd_r]
    have hsd₂ : (#(X.2 \ P₂) : ℝ) ≤ ε * (s₂ : ℝ) := by
      have hp := card_inter_add_card_sdiff X.2 P₂
      rw [inter_comm, hX2_card] at hp
      have hp_r : (#(P₂ ∩ X.2) : ℝ) + (#(X.2 \ P₂) : ℝ) = (s₂ : ℝ) := by exact_mod_cast hp
      have hd_r : d₀ * (s₂ : ℝ) ≤ ε * (s₂ : ℝ) := mul_le_mul_of_nonneg_right hd₀_ε hs₂_nn
      linarith only [hp_r, hP₂_int, hd_r]
    exact ⟨d, P₁, P₂, hP₁_ap, hP₂_ap, hP₁_ub, hP₂_ub, hsd₁, hsd₂⟩
  let G := @Finset.filter (Finset ℤ × Finset ℤ) P (Classical.decPred _) B
  have hfeq : G = B := @Finset.filter_true_of_mem _ P (Classical.decPred _) B hall
  change (1 - δ) * (#B : ℝ) ≤ (#G : ℝ)
  rw [hfeq]
  have hB_nn : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
  nlinarith only [hδ, hB_nn]

private lemma easymain_large_m {c' δ ε α u η B_thr : ℝ} {n s₂ s₁ m : ℕ}
    (hc'_pos : 0 < c') (hc'_le : c' ≤ 1) (hδ : 0 < δ) (hε : 0 < ε) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hu_pos : 0 < u) (hu_eq : u = 2⁻¹ ^ 12 * min ε 1 * α * c')
    (hη_eq : η = u ^ 12) (hη_pos : 0 < η)
    (hB_ge1 : 1 ≤ B_thr) (hB_δ : δ⁻¹ ≤ B_thr)
    (hlog_ge1 : 1 ≤ Real.log (n : ℝ)) (hB6_le : B_thr ^ 6 ≤ (s₂ : ℝ))
    (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) (hc'_s : c' * (s₂ : ℝ) ≤ (s₁ : ℝ))
    (hm_lo : (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ))
    (hm_eta : (m : ℝ) ≤ η * (s₂ : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3)
    (hfit : s₂ * m ≤ (s₁ + s₂) * n) :
    (1 - δ) * (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) ≤
    (#(@Finset.filter (Finset ℤ × Finset ℤ)
        (fun X ↦ ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
          IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
          (#P₁ : ℝ) ≤ (1 + ε) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
          (#P₂ : ℝ) ≤ (1 + ε) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
          (#(X.1 \ P₁) : ℝ) ≤ ε * (s₁ : ℝ) ∧
          (#(X.2 \ P₂) : ℝ) ≤ ε * (s₂ : ℝ))
        (Classical.decPred _)
        (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) : ℝ) := by
  let S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  let L : ℝ := Real.log (n : ℝ)
  have hs₁_r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := by linarith only [hs₁_r, hs_r]
  have hS_pos : 0 < S := by dsimp [S]; linarith only [hs₁_r, hs_r]
  have hS_ge2 : (2 : ℝ) ≤ S := by dsimp [S]; linarith only [hs₁_r, hs_r]
  have hS_le_2s₂ : S ≤ 2 * (s₂ : ℝ) := by dsimp [S]; linarith only [hs_r]
  have hs₂_le_S : (s₂ : ℝ) ≤ S := by dsimp [S]; linarith only [hs₁_r]
  have hS_le_m : S ≤ (m : ℝ) := by nlinarith only [hm_lo, hα₀, hS_pos]
  have hm_pos : (0 : ℝ) < (m : ℝ) := hS_pos.trans_le hS_le_m
  have hL_pos : 0 < L := by dsimp [L]; linarith only [hlog_ge1]
  have hmL3_le : (m : ℝ) * L ^ 3 ≤ η * (s₂ : ℝ) ^ 2 :=
    (le_div_iff₀ (pow_pos hL_pos 3)).mp hm_eta
  have hL3_le : L ^ 3 ≤ η * (s₂ : ℝ) := by
    have h1 : (s₂ : ℝ) * L ^ 3 ≤ (m : ℝ) * L ^ 3 :=
      mul_le_mul_of_nonneg_right (hs₂_le_S.trans hS_le_m) (pow_nonneg hL_pos.le 3)
    have h2 : (s₂ : ℝ) * L ^ 3 ≤ (s₂ : ℝ) * (η * (s₂ : ℝ)) :=
      (h1.trans hmL3_le).trans_eq (by ring)
    exact le_of_mul_le_mul_left h2 hs₂_pos
  have hη_12 : η ^ ((1 : ℝ) / 12) = u := by
    rw [hη_eq, ← Real.rpow_natCast u 12, ← Real.rpow_mul hu_pos.le]; norm_num
  have hη_6 : η ^ ((1 : ℝ) / 6) = u ^ 2 := by
    rw [hη_eq, ← Real.rpow_natCast u 12, ← Real.rpow_mul hu_pos.le]; norm_num
  have hL_rpow4 : L ^ ((1 : ℝ) / 4) ≤ u * (s₂ : ℝ) ^ ((1 : ℝ) / 12) := by
    have h1 : L ^ ((1 : ℝ) / 4) = (L ^ (3 : ℕ)) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_mul hL_pos.le]; norm_num
    rw [h1]
    calc (L ^ 3) ^ ((1 : ℝ) / 12)
        ≤ (η * (s₂ : ℝ)) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow (pow_nonneg hL_pos.le 3) hL3_le (by norm_num)
      _ = η ^ ((1 : ℝ) / 12) * (s₂ : ℝ) ^ ((1 : ℝ) / 12) :=
          Real.mul_rpow hη_pos.le hs₂_pos.le
      _ = u * (s₂ : ℝ) ^ ((1 : ℝ) / 12) := by rw [hη_12]
  have hs₁_lo : 2 ^ 10 * α⁻¹ * S ^ ((11 : ℝ) / 12) * L ^ ((1 : ℝ) / 4) ≤ (s₁ : ℝ) := by
    have hS11 : S ^ ((11 : ℝ) / 12) ≤ 2 * (s₂ : ℝ) ^ ((11 : ℝ) / 12) := by
      calc S ^ ((11 : ℝ) / 12)
          ≤ (2 * (s₂ : ℝ)) ^ ((11 : ℝ) / 12) :=
            Real.rpow_le_rpow hS_pos.le hS_le_2s₂ (by norm_num)
        _ = (2 : ℝ) ^ ((11 : ℝ) / 12) * (s₂ : ℝ) ^ ((11 : ℝ) / 12) :=
            Real.mul_rpow (by norm_num) hs₂_pos.le
        _ ≤ 2 * (s₂ : ℝ) ^ ((11 : ℝ) / 12) := by
            gcongr
            calc (2 : ℝ) ^ ((11 : ℝ) / 12) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hs₂_split : (s₂ : ℝ) ^ ((11 : ℝ) / 12) * (s₂ : ℝ) ^ ((1 : ℝ) / 12) = (s₂ : ℝ) := by
      rw [← Real.rpow_add hs₂_pos]; norm_num
    have hcoeff : 2 ^ 11 * α⁻¹ * u ≤ c' := by
      rw [hu_eq]
      have hmin : min ε 1 ≤ 1 := min_le_right _ _
      have h1 : 2 ^ 11 * α⁻¹ * (2⁻¹ ^ 12 * min ε 1 * α * c') = (1 / 2) * min ε 1 * c' := by
        field_simp [hα₀.ne']
      rw [h1]
      nlinarith only [hmin, hc'_pos]
    calc 2 ^ 10 * α⁻¹ * S ^ ((11 : ℝ) / 12) * L ^ ((1 : ℝ) / 4)
        ≤ 2 ^ 10 * α⁻¹ * (2 * (s₂ : ℝ) ^ ((11 : ℝ) / 12)) *
            (u * (s₂ : ℝ) ^ ((1 : ℝ) / 12)) := by gcongr
      _ = (2 ^ 11 * α⁻¹ * u) * ((s₂ : ℝ) ^ ((11 : ℝ) / 12) * (s₂ : ℝ) ^ ((1 : ℝ) / 12)) := by
          ring
      _ = (2 ^ 11 * α⁻¹ * u) * (s₂ : ℝ) := by rw [hs₂_split]
      _ ≤ c' * (s₂ : ℝ) := mul_le_mul_of_nonneg_right hcoeff hs₂_pos.le
      _ ≤ (s₁ : ℝ) := hc'_s
  have hm_hi : (m : ℝ) < 2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 * S⁻¹ ^ 10 * L⁻¹ ^ 3 := by
    have hη_lt : η < 2⁻¹ ^ 118 * α ^ 12 * c' ^ 12 := by
      rw [hη_eq, hu_eq]
      have hmin : min ε 1 ≤ 1 := min_le_right _ _
      have hmin_pos : 0 < min ε 1 := lt_min hε (by norm_num)
      have h1 : (2⁻¹ ^ 12 * min ε 1 * α * c') ^ 12 ≤ (2⁻¹ ^ 12 * 1 * α * c') ^ 12 := by gcongr
      have h2 : (2⁻¹ ^ 12 * 1 * α * c') ^ 12 = 2⁻¹ ^ 144 * α ^ 12 * c' ^ 12 := by ring
      have h3 : (2⁻¹ : ℝ) ^ 144 < (2⁻¹ : ℝ) ^ 118 := by norm_num
      have h4 : (2⁻¹ : ℝ) ^ 144 * (α ^ 12 * c' ^ 12) < (2⁻¹ : ℝ) ^ 118 * (α ^ 12 * c' ^ 12) :=
        mul_lt_mul_of_pos_right h3 (by positivity)
      linarith only [h1, h2, h4]
    have hs₁_12 : (c' * (s₂ : ℝ)) ^ 12 ≤ (s₁ : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by positivity) hc'_s 12
    have hS_inv10 : (2 * (s₂ : ℝ))⁻¹ ^ 10 ≤ S⁻¹ ^ 10 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hS_pos hS_le_2s₂) 10
    have hmain_lt : η * (s₂ : ℝ) ^ 2 / L ^ 3 <
        (2⁻¹ ^ 118 * α ^ 12 * c' ^ 12) * (s₂ : ℝ) ^ 2 / L ^ 3 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hη_lt (sq_pos_of_pos hs₂_pos))
        (pow_pos hL_pos 3)
    have hrhs_le : (2⁻¹ ^ 118 * α ^ 12 * c' ^ 12) * (s₂ : ℝ) ^ 2 / L ^ 3 ≤
        2⁻¹ ^ 108 * α ^ 12 * (s₁ : ℝ) ^ 12 * S⁻¹ ^ 10 * L⁻¹ ^ 3 := by
      have heq1 : (2⁻¹ ^ 118 * α ^ 12 * c' ^ 12) * (s₂ : ℝ) ^ 2 / L ^ 3 =
          2⁻¹ ^ 108 * α ^ 12 * (c' * (s₂ : ℝ)) ^ 12 * (2 * (s₂ : ℝ))⁻¹ ^ 10 * L⁻¹ ^ 3 := by
        have hs₂_ne : (s₂ : ℝ) ≠ 0 := hs₂_pos.ne'
        have hL_ne : L ≠ 0 := hL_pos.ne'
        field_simp
      rw [heq1]
      gcongr
    exact (hm_eta.trans_lt hmain_lt).trans_le hrhs_le
  have happrox := thm_approximatestructure hα₀ hα₁ hs₁ hs hfit hs₁_lo hm_lo hm_hi
  have hmL_sqrt : (m : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt L ≤ u ^ 2 * (s₂ : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt L = ((m : ℝ) * L ^ 3) ^ ((1 : ℝ) / 6) := by
      rw [Real.mul_rpow hm_pos.le (pow_nonneg hL_pos.le 3), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast L 3, ← Real.rpow_mul hL_pos.le]; norm_num
    have h2 : (η * (s₂ : ℝ) ^ 2) ^ ((1 : ℝ) / 6) = u ^ 2 * (s₂ : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.mul_rpow hη_pos.le (sq_nonneg (s₂ : ℝ)), hη_6,
        ← Real.rpow_natCast (s₂ : ℝ) 2, ← Real.rpow_mul hs₂_pos.le]; norm_num
    rw [h1, ← h2]
    exact Real.rpow_le_rpow (by positivity) hmL3_le (by norm_num)
  have hmL_fourth :
      (m : ℝ) ^ ((1 : ℝ) / 12) * L ^ ((1 : ℝ) / 4) ≤ u * (s₂ : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 12) * L ^ ((1 : ℝ) / 4) =
        ((m : ℝ) * L ^ 3) ^ ((1 : ℝ) / 12) := by
      rw [Real.mul_rpow hm_pos.le (pow_nonneg hL_pos.le 3), ← Real.rpow_natCast L 3,
        ← Real.rpow_mul hL_pos.le]; norm_num
    have h2 : (η * (s₂ : ℝ) ^ 2) ^ ((1 : ℝ) / 12) = u * (s₂ : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [Real.mul_rpow hη_pos.le (sq_nonneg (s₂ : ℝ)), hη_12,
        ← Real.rpow_natCast (s₂ : ℝ) 2, ← Real.rpow_mul hs₂_pos.le]; norm_num
    rw [h1, ← h2]
    exact Real.rpow_le_rpow (by positivity) hmL3_le (by norm_num)
  have hT_err : 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * Real.sqrt L ≤
      ε * (s₁ : ℝ) := by
    have hS23 : S ^ ((2 : ℝ) / 3) ≤ 2 * (s₂ : ℝ) ^ ((2 : ℝ) / 3) := by
      calc S ^ ((2 : ℝ) / 3)
          ≤ (2 * (s₂ : ℝ)) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow hS_pos.le hS_le_2s₂ (by norm_num)
        _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (s₂ : ℝ) ^ ((2 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) hs₂_pos.le
        _ ≤ 2 * (s₂ : ℝ) ^ ((2 : ℝ) / 3) := by
            gcongr
            calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hs₂_split : (s₂ : ℝ) ^ ((1 : ℝ) / 3) * (s₂ : ℝ) ^ ((2 : ℝ) / 3) = (s₂ : ℝ) := by
      rw [← Real.rpow_add hs₂_pos]; norm_num
    have hcoeff : 2 ^ 12 * α⁻¹ * u ^ 2 ≤ ε * c' := by
      rw [hu_eq]
      have hmin0 : 0 ≤ min ε 1 := le_min hε.le zero_le_one
      have hmin1 : min ε 1 ≤ 1 := min_le_right _ _
      have hminε : min ε 1 ≤ ε := min_le_left _ _
      have hmin_sq : (min ε 1) ^ 2 ≤ ε := by nlinarith only [hmin0, hmin1, hminε]
      have h1 : 2 ^ 12 * α⁻¹ * (2⁻¹ ^ 12 * min ε 1 * α * c') ^ 2 =
          2⁻¹ ^ 12 * (min ε 1) ^ 2 * α * c' * c' := by
        field_simp [hα₀.ne']
      rw [h1]
      have h2 : 2⁻¹ ^ 12 * (min ε 1) ^ 2 * α * c' * c' ≤ 1 * ε * 1 * 1 * c' := by
        gcongr; norm_num
      linarith only [h2]
    calc 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * Real.sqrt L
        = 2 ^ 11 * α⁻¹ * ((m : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt L) * S ^ ((2 : ℝ) / 3) := by ring
      _ ≤ 2 ^ 11 * α⁻¹ * (u ^ 2 * (s₂ : ℝ) ^ ((1 : ℝ) / 3)) * (2 * (s₂ : ℝ) ^ ((2 : ℝ) / 3)) := by
          gcongr
      _ = (2 ^ 12 * α⁻¹ * u ^ 2) * ((s₂ : ℝ) ^ ((1 : ℝ) / 3) * (s₂ : ℝ) ^ ((2 : ℝ) / 3)) := by
          ring
      _ = (2 ^ 12 * α⁻¹ * u ^ 2) * (s₂ : ℝ) := by rw [hs₂_split]
      _ ≤ (ε * c') * (s₂ : ℝ) := mul_le_mul_of_nonneg_right hcoeff hs₂_pos.le
      _ = ε * (c' * (s₂ : ℝ)) := by ring
      _ ≤ ε * (s₁ : ℝ) := mul_le_mul_of_nonneg_left hc'_s hε.le
  have hP_err : 2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * S ^ (-(1 : ℝ) / 6) * L ^ ((1 : ℝ) / 4) ≤
      ε * ((s₁ : ℝ) * (m : ℝ) / S) := by
    have hm_split : (m : ℝ) ^ ((13 : ℝ) / 12) = (m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
      conv_lhs => rw [show (13 : ℝ) / 12 = 1 + (1 : ℝ) / 12 by norm_num]
      rw [Real.rpow_add hm_pos, Real.rpow_one]
    have hsS_cancel : (s₂ : ℝ) ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 6) ≤ 1 := by
      have h1 : (s₂ : ℝ) ^ ((1 : ℝ) / 6) ≤ S ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow hs₂_pos.le hs₂_le_S (by norm_num)
      have h2 : S ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 6) = 1 := by
        rw [← Real.rpow_add hS_pos]; norm_num
      nlinarith only [h1, h2, Real.rpow_nonneg hS_pos.le (-(1 : ℝ) / 6)]
    have hm_rel : (m : ℝ) ≤ 2 * c'⁻¹ * ((s₁ : ℝ) * (m : ℝ) / S) := by
      have hS_ub : S ≤ 2 * c'⁻¹ * (s₁ : ℝ) := by
        have h1 : (s₂ : ℝ) ≤ c'⁻¹ * (s₁ : ℝ) := by
          have := mul_le_mul_of_nonneg_left hc'_s (inv_nonneg.mpr hc'_pos.le)
          have hcancel : c'⁻¹ * (c' * (s₂ : ℝ)) = (s₂ : ℝ) := by field_simp [hc'_pos.ne']
          linarith only [this, hcancel]
        linarith only [hS_le_2s₂, h1]
      calc (m : ℝ) = S * ((m : ℝ) / S) := by field_simp [hS_pos.ne']
        _ ≤ (2 * c'⁻¹ * (s₁ : ℝ)) * ((m : ℝ) / S) :=
            mul_le_mul_of_nonneg_right hS_ub (by positivity)
        _ = 2 * c'⁻¹ * ((s₁ : ℝ) * (m : ℝ) / S) := by ring
    have hcoeff : 2 ^ 7 * c'⁻¹ * u ≤ ε := by
      rw [hu_eq]
      have hmin : min ε 1 ≤ ε := min_le_left _ _
      have h1 : 2 ^ 7 * c'⁻¹ * (2⁻¹ ^ 12 * min ε 1 * α * c') =
          2⁻¹ ^ 5 * min ε 1 * α := by
        field_simp [hc'_pos.ne']
      rw [h1]
      have h2 : 2⁻¹ ^ 5 * min ε 1 * α ≤ 1 * ε * 1 := by gcongr; norm_num
      linarith only [h2]
    calc 2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * S ^ (-(1 : ℝ) / 6) * L ^ ((1 : ℝ) / 4)
        = 2 ^ 6 * (m : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 12) * L ^ ((1 : ℝ) / 4)) *
            S ^ (-(1 : ℝ) / 6) := by rw [hm_split]; ring
      _ ≤ 2 ^ 6 * (m : ℝ) * (u * (s₂ : ℝ) ^ ((1 : ℝ) / 6)) * S ^ (-(1 : ℝ) / 6) := by gcongr
      _ = 2 ^ 6 * u * (m : ℝ) * ((s₂ : ℝ) ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 6)) := by ring
      _ ≤ 2 ^ 6 * u * (m : ℝ) * 1 := by gcongr
      _ = 2 ^ 6 * u * (m : ℝ) := by ring
      _ ≤ 2 ^ 6 * u * (2 * c'⁻¹ * ((s₁ : ℝ) * (m : ℝ) / S)) := by gcongr
      _ = (2 ^ 7 * c'⁻¹ * u) * ((s₁ : ℝ) * (m : ℝ) / S) := by ring
      _ ≤ ε * ((s₁ : ℝ) * (m : ℝ) / S) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hprob_exp : Real.exp (-(2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) *
      Real.sqrt L)) ≤ δ := by
    have hm_B : B_thr ≤ (m : ℝ) ^ ((1 : ℝ) / 6) := by
      have hm6 : B_thr ^ 6 ≤ (m : ℝ) := hB6_le.trans (hs₂_le_S.trans hS_le_m)
      have hB_rpow : B_thr = (B_thr ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_natCast B_thr 6, ← Real.rpow_mul (by linarith only [hB_ge1])]; norm_num
      rw [hB_rpow]
      exact Real.rpow_le_rpow (by positivity) hm6 (by norm_num)
    have hS_ge1 : 1 ≤ S ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith only [hS_ge2]) (by norm_num)
    have hL_ge1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hlog_ge1
    have hexp_ge_B : B_thr ≤ 2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) *
        Real.sqrt L := by
      have h1 : B_thr ≤ 2 ^ 5 * B_thr * 1 * 1 := by linarith only [hB_ge1]
      exact h1.trans (by gcongr)
    have hB_exp : Real.exp (-B_thr) ≤ δ := by
      have h1 : δ⁻¹ ≤ Real.exp B_thr := by linarith [Real.add_one_le_exp B_thr, hB_δ]
      rw [Real.exp_neg]
      calc (Real.exp B_thr)⁻¹ ≤ (δ⁻¹)⁻¹ := inv_anti₀ (by positivity) h1
        _ = δ := inv_inv δ
    exact (Real.exp_le_exp.mpr (by linarith only [hexp_ge_B])).trans hB_exp
  dsimp only [S, L] at hprob_exp
  let B := boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m
  let G₁ := @Finset.filter (Finset ℤ × Finset ℤ)
    (fun X ↦ ∃ (d : ℤ) (P₁ P₂ T₁ T₂ : Finset ℤ),
      IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
      T₁ ⊆ X.1 ∧ T₂ ⊆ X.2 ∧
      (#T₁ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
        ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
      (#T₂ : ℝ) ≤ 2 ^ 11 * α⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 6) *
        ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ∧
      (#P₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
        2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
          Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      (#P₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) +
        2 ^ 6 * (m : ℝ) ^ ((13 : ℝ) / 12) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 6) *
          Real.log (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      X.1 \ T₁ ⊆ P₁ ∧ X.2 \ T₂ ⊆ P₂)
    (Classical.decPred _) B
  let G₂ := @Finset.filter (Finset ℤ × Finset ℤ)
    (fun X ↦ ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
      IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
      (#P₁ : ℝ) ≤ (1 + ε) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
      (#P₂ : ℝ) ≤ (1 + ε) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
      (#(X.1 \ P₁) : ℝ) ≤ ε * (s₁ : ℝ) ∧ (#(X.2 \ P₂) : ℝ) ≤ ε * (s₂ : ℝ))
    (Classical.decPred _) B
  have hfilt_sub : G₁ ⊆ G₂ := by
    intro X hX
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hX ⊢
    rcases hX with ⟨hXB, d, P₁, P₂, T₁, T₂, hP₁_ap, hP₂_ap, _, _, hT₁, hT₂,
      hP₁_len, hP₂_len, hc₁, hc₂⟩
    refine ⟨hXB, d, P₁, P₂, hP₁_ap, hP₂_ap, ?_, ?_, ?_, ?_⟩
    · have h1 : (s₁ : ℝ) * (m : ℝ) / S + ε * ((s₁ : ℝ) * (m : ℝ) / S) =
          (1 + ε) * ((s₁ : ℝ) * (m : ℝ) / S) := by ring
      linarith only [hP₁_len, hP_err, h1]
    · have h2 : ε * ((s₁ : ℝ) * (m : ℝ) / S) ≤ ε * ((s₂ : ℝ) * (m : ℝ) / S) := by gcongr
      have h3 : (s₂ : ℝ) * (m : ℝ) / S + ε * ((s₂ : ℝ) * (m : ℝ) / S) =
          (1 + ε) * ((s₂ : ℝ) * (m : ℝ) / S) := by ring
      linarith only [hP₂_len, hP_err, h2, h3]
    · have hsd₁ : X.1 \ P₁ ⊆ T₁ := fun x hx ↦ by
        rw [mem_sdiff] at hx; by_contra hnx; exact hx.2 (hc₁ (mem_sdiff.mpr ⟨hx.1, hnx⟩))
      exact (Nat.cast_le.mpr (card_le_card hsd₁)).trans (hT₁.trans hT_err)
    · have hsd₂ : X.2 \ P₂ ⊆ T₂ := fun x hx ↦ by
        rw [mem_sdiff] at hx; by_contra hnx; exact hx.2 (hc₂ (mem_sdiff.mpr ⟨hx.1, hnx⟩))
      have hes : ε * (s₁ : ℝ) ≤ ε * (s₂ : ℝ) := mul_le_mul_of_nonneg_left hs_r hε.le
      exact (Nat.cast_le.mpr (card_le_card hsd₂)).trans (hT₂.trans (hT_err.trans hes))
  have hcard_le : (#G₁ : ℝ) ≤ (#G₂ : ℝ) := by exact_mod_cast card_le_card hfilt_sub
  have h1 : (1 - δ) * (#B : ℝ) ≤ (1 - Real.exp (-(2 ^ 5 * (m : ℝ) ^ ((1 : ℝ) / 6) *
      ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))))) * (#B : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hprob_exp]) (Nat.cast_nonneg _)
  change (1 - δ) * (#B : ℝ) ≤ (#G₂ : ℝ)
  exact h1.trans (happrox.trans hcard_le)

/-- Asymptotic approximate structure theorem for pairs `(X₁, X₂)` of subsets of `[n]` with
`c * s₂ ≤ s₁ ≤ s₂ ≤ n` and `s₁ + s₂ ≤ m ≤ η * s₂^2 / (log n)^3`: all but at most a `δ`-fraction
of pairs in `boundedSumsetPairs [n] [n] s₁ s₂ m` are `(1 - ε)`-covered by arithmetic progressions
`P₁, P₂` with a common positive difference and lengths at most `(1 + ε) * s_i * m / (s₁ + s₂)`. -/
theorem thm_easymain_structure :
    ∀ (c δ ε : ℝ), 0 < c → 0 < δ → 0 < ε →
    ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧
    ∀ {n s₂ s₁ m : ℕ},
      N₀ ≤ n → 1 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ n → c * (s₂ : ℝ) ≤ (s₁ : ℝ) →
      s₁ + s₂ ≤ m → (m : ℝ) ≤ η * (s₂ : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 →
      s₂ * m ≤ (s₁ + s₂) * n →
      (1 - δ) * (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) ≤
      (#(@Finset.filter (Finset ℤ × Finset ℤ)
          (fun X ↦ ∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
            IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
            (#P₁ : ℝ) ≤ (1 + ε) * ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
            (#P₂ : ℝ) ≤ (1 + ε) * ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ∧
            (#(X.1 \ P₁) : ℝ) ≤ ε * (s₁ : ℝ) ∧
            (#(X.2 \ P₂) : ℝ) ≤ ε * (s₂ : ℝ))
          (Classical.decPred _)
          (boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)) : ℝ) := by
  intro c δ ε hc hδ hε
  let c' : ℝ := min c 1
  have hc'_pos : 0 < c' := lt_min hc (by norm_num)
  have hc'_le : c' ≤ 1 := min_le_right c 1
  have hc'_c : c' ≤ c := min_le_left c 1
  let d₀ : ℝ := min ε (min (ε * c' / 10) (min (c' / 52) (1 / 4)))
  have hd₀_pos : 0 < d₀ :=
    lt_min hε (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hd₀_ε : d₀ ≤ ε := min_le_left _ _
  have hd₀_c : d₀ ≤ ε * c' / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₀_52 : d₀ ≤ c' / 52 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₀_4 : d₀ ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let ε₀ : ℝ := d₀ ^ 2
  have hε₀_pos : 0 < ε₀ := sq_pos_of_pos hd₀_pos
  have hε₀_half : ε₀ < 1 / 2 := by
    have : ε₀ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hd₀_pos.le hd₀_4 2
    linarith only [this]
  have hd₀_eq : Real.sqrt ε₀ = d₀ := Real.sqrt_sq hd₀_pos.le
  let α : ℝ := min 1 (min (ε * c' / 4) (c' / 8))
  have hα_pos : 0 < α := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_c : α ≤ ε * c' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_8 : α ≤ c' / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let u : ℝ := 2⁻¹ ^ 12 * min ε 1 * α * c'
  have hu_pos : 0 < u := by
    have : 0 < min ε 1 := lt_min hε (by norm_num)
    dsimp [u]; positivity
  have hu_le1 : u ≤ 1 := by
    have hmin : min ε 1 ≤ 1 := min_le_right _ _
    have h1 : 2⁻¹ ^ 12 * min ε 1 * α * c' ≤ 2⁻¹ ^ 12 * 1 * 1 * 1 := by gcongr
    change u ≤ 2⁻¹ ^ 12 * 1 * 1 * 1 at h1
    linarith only [h1]
  let η : ℝ := u ^ 12
  have hη_pos : 0 < η := pow_pos hu_pos 12
  have hη_le1 : η ≤ 1 := pow_le_one₀ hu_pos.le hu_le1
  let B_thr : ℝ := max 1 δ⁻¹
  have hB_ge1 : 1 ≤ B_thr := le_max_left _ _
  have hB_δ : δ⁻¹ ≤ B_thr := le_max_right _ _
  let K₀ : ℝ := max 1 (max (3 / c') (max (2 / d₀) (B_thr ^ 2)))
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  have hK₀_c : 3 / c' ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀_d : 2 / d₀ ≤ K₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK₀_B : B_thr ^ 2 ≤ K₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let N₀ : ℕ := Nat.max 3 ⌈Real.exp K₀⌉₊
  refine ⟨η, N₀, hη_pos, ?_⟩
  intro n s₂ s₁ m hn_ge hs₁ hs _ hc_s hsm hm_eta hfit
  have hlog_ge_K₀ : K₀ ≤ Real.log (n : ℝ) := by
    have hceil : Real.exp K₀ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈Real.exp K₀⌉₊).trans hn_ge)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos K₀) hceil
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := hK₀_ge1.trans hlog_ge_K₀
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_ge1]
  have hc'_s : c' * (s₂ : ℝ) ≤ (s₁ : ℝ) :=
    (mul_le_mul_of_nonneg_right hc'_c (Nat.cast_nonneg s₂)).trans hc_s
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast hs₁.trans hs
  have hK₀3_le_s₂ : K₀ ^ 3 ≤ (s₂ : ℝ) := by
    have h1 : (s₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : s₂ ≤ m)
    have h2 : (s₂ : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ η * (s₂ : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right h1 (pow_nonneg hlog_pos.le 3)).trans
        ((le_div_iff₀ (pow_pos hlog_pos 3)).mp hm_eta)
    have h3 : (Real.log (n : ℝ)) ^ 3 ≤ η * (s₂ : ℝ) :=
      le_of_mul_le_mul_left (h2.trans_eq (by ring)) hs₂_pos
    have h4 : K₀ ^ 3 ≤ (Real.log (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hlog_ge_K₀ 3
    have h5 : η * (s₂ : ℝ) ≤ 1 * (s₂ : ℝ) := mul_le_mul_of_nonneg_right hη_le1 hs₂_pos.le
    linarith only [h3, h4, h5]
  have hK₀_le_s₂ : K₀ ≤ (s₂ : ℝ) := by
    have h1 : K₀ ≤ K₀ ^ 3 := by
      have := pow_le_pow_right₀ hK₀_ge1 (by decide : 1 ≤ 3)
      rwa [pow_one] at this
    exact h1.trans hK₀3_le_s₂
  have hs₁_ge3 : 3 ≤ s₁ := by
    have h1 : (3 : ℝ) ≤ (s₁ : ℝ) := by
      calc (3 : ℝ) = c' * (3 / c') := by field_simp [hc'_pos.ne']
        _ ≤ c' * K₀ := mul_le_mul_of_nonneg_left hK₀_c hc'_pos.le
        _ ≤ c' * (s₂ : ℝ) := mul_le_mul_of_nonneg_left hK₀_le_s₂ hc'_pos.le
        _ ≤ (s₁ : ℝ) := hc'_s
    exact_mod_cast h1
  have hs₂_M : 2 / d₀ ≤ (s₂ : ℝ) := hK₀_d.trans hK₀_le_s₂
  have hB6_le : B_thr ^ 6 ≤ (s₂ : ℝ) := by
    have h1 : B_thr ^ 6 = (B_thr ^ 2) ^ 3 := by ring
    rw [h1]
    exact (pow_le_pow_left₀ (by positivity) hK₀_B 3).trans hK₀3_le_s₂
  by_cases hm_lt : (m : ℝ) < (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ))
  · exact easymain_small_m hc'_pos hc'_le hδ hε hε₀_pos hε₀_half hd₀_eq hd₀_ε hd₀_c hd₀_52
      hα_c hα_8 hs₁_ge3 hs hs₂_M hc'_s hsm hm_lt
  · push Not at hm_lt
    exact easymain_large_m hc'_pos hc'_le hδ hε hα_pos hα_le1 hu_pos rfl rfl hη_pos
      hB_ge1 hB_δ hlog_ge1 hB6_le hs₁ hs hc'_s hm_lt hm_eta hfit

end Papers.arxiv_2108_06253
