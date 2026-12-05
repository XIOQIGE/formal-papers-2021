module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "Closed-form expressions,
   generating function and Mehler-Heine type formula for the associated Meixner polynomials and
   some applications", arXiv:2103.08367 (v1), https://arxiv.org/abs/2103.08367. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedMeixner
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2103_08367.MehlerHeineQuadForm

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Asymptotic Lemmas for Associated Meixner Polynomials

Formalization of the hypergeometric and Gamma asymptotic lemmas `(4.4)`-`(4.8)` of Khalid Ahbli,
*Closed-form expressions, generating function and Mehler-Heine type formula for the associated
Meixner polynomials and some applications* (`arXiv:2103.08367v1`), under standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Finset Filter Hypergeometric Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2103_08367

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_ne_zero_of_int {w : ℂ} (hw : ∀ k : ℤ, w - (k : ℂ) ≠ 0)
    (n : ℕ) : (ascPochhammer ℂ n).eval w ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, h0⟩
  exact hw (-(k : ℤ)) (by push_cast; linear_combination h0)

private lemma one_sub_ne_zero_of_norm_lt_one {c : ℂ} (hc : ‖c‖ < 1) : 1 - c ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hc)

private lemma norm_ascPochhammer_eval_le (a : ℂ) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval a‖ ≤ (ascPochhammer ℝ k).eval ‖a‖ := by
  have hnn : ∀ m : ℕ, 0 ≤ (ascPochhammer ℝ m).eval ‖a‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (hnn k)
    exact (norm_add_le a (k : ℂ)).trans_eq (by simp)

private lemma tendsto_natCast_cpow_mul_pow_atTop {c : ℂ} (hc : ‖c‖ < 1) (s : ℂ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) ^ s * c ^ (n + 1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let K : ℕ := Nat.ceil (max s.re 0)
  have hsK : s.re ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hsumK : Summable (fun n : ℕ ↦ (n : ℝ) ^ K * ‖c‖ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one K (by simpa using hc)
  have hlimK : Tendsto (fun n : ℕ ↦ ‖c‖ * ((n : ℝ) ^ K * ‖c‖ ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsumK.tendsto_atTop_zero.const_mul ‖c‖
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlimK
  refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [norm_mul, norm_pow, pow_succ', Complex.norm_natCast_cpow_of_pos hn]
  have hrpow : (n : ℝ) ^ s.re ≤ (n : ℝ) ^ K := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn1 hsK
  calc (n : ℝ) ^ s.re * (‖c‖ * ‖c‖ ^ n)
      = ‖c‖ * ((n : ℝ) ^ s.re * ‖c‖ ^ n) := by ring
    _ ≤ ‖c‖ * ((n : ℝ) ^ K * ‖c‖ ^ n) := by gcongr

private lemma eventually_ascPochhammer_eq_Gamma_mul_inv (a : ℂ) :
    ∀ᶠ n : ℕ in atTop,
      (ascPochhammer ℂ n).eval a = Complex.Gamma (a + n) * (Complex.Gamma a)⁻¹ := by
  refine eventually_atTop.mpr ⟨Nat.ceil ‖a‖ + 1, fun n hn ↦ ?_⟩
  by_cases ha : ∀ k : ℕ, a + (k : ℂ) ≠ 0
  · have han : Complex.Gamma (a + n) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have h1 : (1 : ℝ) ≤ (n : ℝ) - ‖a‖ := by
        have : (Nat.ceil ‖a‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.le_ceil ‖a‖]
      have hare : -‖a‖ ≤ a.re := neg_le_of_abs_le (Complex.abs_re_le_norm a)
      simp only [Complex.add_re, Complex.natCast_re]; linarith
    have hgam := Complex.Gamma_add_nat_div_Gamma_eq (n := n) a
      (fun k h0 ↦ ha k (by linear_combination h0))
    field_simp [han]
    exact hgam.symm
  · push Not at ha
    obtain ⟨m, hm⟩ := ha
    have ham : a = -(m : ℂ) := by linear_combination hm
    have hm_le : (m : ℝ) ≤ ‖a‖ := by
      have h := congrArg norm ham
      rw [norm_neg, Complex.norm_natCast] at h
      exact h.symm.le
    have hmn : m < n := by
      have h1 : (Nat.ceil ‖a‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (m : ℝ) < (n : ℝ) := by linarith [Nat.le_ceil ‖a‖]
      exact Nat.cast_lt.mp h2
    have hpoch : (ascPochhammer ℂ n).eval a = 0 :=
      (ascPochhammer_eval_eq_zero_iff n a).mpr ⟨m, hmn, by rw [ham, neg_neg]⟩
    rw [hpoch, ham, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]


/-! ### Section 2: Asymptotic Lemmas (`(4.4)`-`(4.8)`, `main.tex:585-622`) -/

section AsymptoticLemmas

/-- **Asymptotic `(4.4)` (`main.tex:585-592`)**: for `‖ε‖ ≤ 1` and `‖z‖ < 1`,
`₂F₁(a + ε n, b; e + n | z) → (1 - ε z) ^ (-b)` as `n → ∞`. -/
theorem tendsto_ordinaryHypergeometric_shift_large_param (a b e ε z : ℂ)
    (hε : ‖ε‖ ≤ 1) (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ ↦ ordinaryHypergeometric (a + ε * n) b (e + n) z) atTop
      (𝓝 ((1 - ε * z) ^ (-b))) := by
  have hεz : ‖ε * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hε (norm_nonneg z)).trans_lt (by simpa using hz)
  have hsum_lim : HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval b / (k ! : ℂ) * (ε * z) ^ k)
      ((1 - ε * z) ^ (-b)) := Complex.hasSum_one_sub_cpow_neg b hεz
  rw [← hsum_lim.tsum_eq]
  simp_rw [fun n : ℕ ↦
    (hasSum_ordinaryHypergeometric (a + ε * (n : ℂ)) b (e + (n : ℂ)) hz).tsum_eq.symm]
  let bound : ℕ → ℝ := fun k ↦
    ordinaryHypergeometricCoefficient (1 + ‖a‖ + ‖e‖) ‖b‖ (1 : ℝ) k * ‖z‖ ^ k
  have hbound_sum : Summable bound :=
    (hasSum_ordinaryHypergeometric (1 + ‖a‖ + ‖e‖) ‖b‖ (1 : ℝ) (by simpa using hz)).summable
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_def, norm_inv, Complex.norm_natCast] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hterm : ∀ k : ℕ, Tendsto
      (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (a + ε * n) b (e + n) k * z ^ k)
      atTop (𝓝 ((ascPochhammer ℂ k).eval b / (k ! : ℂ) * (ε * z) ^ k)) := by
    intro k
    have hratio : Tendsto
        (fun n : ℕ ↦ (ascPochhammer ℂ k).eval (a + ε * n) / (ascPochhammer ℂ k).eval (e + n))
        atTop (𝓝 (ε ^ k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        simp_rw [ascPochhammer_succ_eval, mul_div_mul_comm]
        refine ih.mul ?_
        have hstep : ∀ᶠ n : ℕ in atTop,
            (a + ε * (n : ℂ) + (k : ℂ)) / (e + (n : ℂ) + (k : ℂ)) =
              ((a + k) * (n : ℂ)⁻¹ + ε) / ((e + k) * (n : ℂ)⁻¹ + 1) := by
          refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]; ring
        have hlim_step : Tendsto
            (fun n : ℕ ↦ ((a + k) * (n : ℂ)⁻¹ + ε) / ((e + k) * (n : ℂ)⁻¹ + 1))
            atTop (𝓝 (((a + k) * 0 + ε) / ((e + k) * 0 + 1))) :=
          ((tendsto_const_nhds.mul hinv_nat).add tendsto_const_nhds).div
            ((tendsto_const_nhds.mul hinv_nat).add tendsto_const_nhds) (by norm_num)
        rw [mul_zero, zero_add, mul_zero, zero_add, div_one] at hlim_step
        exact Tendsto.congr' (EventuallyEq.symm hstep) hlim_step
    have hcoeff : Tendsto
        (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (a + ε * n) b (e + n) k * z ^ k)
        atTop (𝓝 (ε ^ k * ((ascPochhammer ℂ k).eval b / (k ! : ℂ) * z ^ k))) := by
      have hrew : ∀ n : ℕ, ordinaryHypergeometricCoefficient (a + ε * n) b (e + n) k * z ^ k =
          ((ascPochhammer ℂ k).eval (a + ε * n) / (ascPochhammer ℂ k).eval (e + n)) *
            ((ascPochhammer ℂ k).eval b / (k ! : ℂ) * z ^ k) := fun n ↦ by
        rw [ordinaryHypergeometricCoefficient]; ring
      simp_rw [hrew]
      exact hratio.mul tendsto_const_nhds
    rw [show ε ^ k * ((ascPochhammer ℂ k).eval b / (k ! : ℂ) * z ^ k) =
        (ascPochhammer ℂ k).eval b / (k ! : ℂ) * (ε * z) ^ k by
      rw [mul_pow]; ring] at hcoeff
    exact hcoeff
  refine tendsto_tsum_of_dominated_convergence hbound_sum hterm ?_
  refine eventually_atTop.mpr ⟨Nat.ceil (‖e‖ + 1), fun n hn k ↦ ?_⟩
  have hn_ge : ‖e‖ + 1 ≤ (n : ℝ) := (Nat.le_ceil (‖e‖ + 1)).trans (Nat.cast_le.mpr hn)
  have hpoch_ratio : ‖(ascPochhammer ℂ k).eval (a + ε * n) / (ascPochhammer ℂ k).eval (e + n)‖ ≤
      (ascPochhammer ℝ k).eval (1 + ‖a‖ + ‖e‖) / (k ! : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul,
        ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
        mul_comm ((k + 1 : ℕ) : ℝ) (k ! : ℝ), mul_div_mul_comm]
      refine mul_le_mul ih ?_ (norm_nonneg _) ((norm_nonneg _).trans ih)
      rw [norm_div]
      have hden_ge : ((k + 1 : ℕ) : ℝ) ≤ ‖e + (n : ℂ) + (k : ℂ)‖ := by
        have htri : ‖((n + k : ℕ) : ℂ)‖ - ‖e‖ ≤ ‖e + (n : ℂ) + (k : ℂ)‖ := by
          have := norm_sub_norm_le ((n + k : ℕ) : ℂ) (-e)
          simpa [sub_neg_eq_add, add_comm, add_left_comm, add_assoc] using this
        rw [Complex.norm_natCast, Nat.cast_add] at htri
        push_cast; linarith
      have hnum_le : ‖a + ε * (n : ℂ) + (k : ℂ)‖ ≤ ‖a‖ + (n : ℝ) + (k : ℝ) := by
        calc ‖a + ε * (n : ℂ) + (k : ℂ)‖
            ≤ ‖a + ε * (n : ℂ)‖ + ‖(k : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖a‖ + ‖ε * (n : ℂ)‖) + (k : ℝ) := by
              rw [Complex.norm_natCast]; gcongr; exact norm_add_le _ _
          _ ≤ ‖a‖ + (n : ℝ) + (k : ℝ) := by
              rw [norm_mul, Complex.norm_natCast]
              nlinarith [norm_nonneg (n : ℂ)]
      have hfrac : (‖a‖ + (n : ℝ) + (k : ℝ)) / ‖e + (n : ℂ) + (k : ℂ)‖ ≤
          (1 + ‖a‖ + ‖e‖ + (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ‖e + (n : ℂ) + (k : ℂ)‖ := hpos1.trans_le hden_ge
        rw [div_le_div_iff₀ hpos2 hpos1]
        have htri : (n : ℝ) - ‖e‖ + (k : ℝ) ≤ ‖e + (n : ℂ) + (k : ℂ)‖ := by
          have := norm_sub_norm_le ((n + k : ℕ) : ℂ) (-e)
          have heq : ((n + k : ℕ) : ℂ) + e = e + (n : ℂ) + (k : ℂ) := by push_cast; ring
          rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast, Nat.cast_add, heq] at this
          linarith
        have h1 : (1 + ‖a‖ + ‖e‖ + (k : ℝ)) * ((n : ℝ) - ‖e‖ + (k : ℝ)) ≤
            (1 + ‖a‖ + ‖e‖ + (k : ℝ)) * ‖e + (n : ℂ) + (k : ℂ)‖ :=
          mul_le_mul_of_nonneg_left htri (by positivity)
        have h2 : (‖a‖ + (n : ℝ) + (k : ℝ)) * ((k + 1 : ℕ) : ℝ) ≤
            (1 + ‖a‖ + ‖e‖ + (k : ℝ)) * ((n : ℝ) - ‖e‖ + (k : ℝ)) := by
          push_cast; nlinarith [norm_nonneg a, norm_nonneg e]
        exact h2.trans h1
      exact (div_le_div_of_nonneg_right hnum_le (norm_nonneg _)).trans hfrac
  dsimp only [bound]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  rw [show ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (a + ε * ↑n) * (ascPochhammer ℂ k).eval b *
        ((ascPochhammer ℂ k).eval (e + ↑n))⁻¹) * z ^ k =
      ((ascPochhammer ℂ k).eval (a + ε * ↑n) / (ascPochhammer ℂ k).eval (e + ↑n)) *
        ((ascPochhammer ℂ k).eval b / (k ! : ℂ)) * z ^ k by ring]
  simp only [norm_mul, norm_pow]
  have hb_le : ‖(ascPochhammer ℂ k).eval b / (k ! : ℂ)‖ ≤
      (ascPochhammer ℝ k).eval ‖b‖ / (k ! : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_ascPochhammer_eval_le b k) (by positivity)
  calc ‖(ascPochhammer ℂ k).eval (a + ε * ↑n) / (ascPochhammer ℂ k).eval (e + ↑n)‖ *
        ‖(ascPochhammer ℂ k).eval b / (k ! : ℂ)‖ * ‖z‖ ^ k
      ≤ ((ascPochhammer ℝ k).eval (1 + ‖a‖ + ‖e‖) / (k ! : ℝ)) *
          ((ascPochhammer ℝ k).eval ‖b‖ / (k ! : ℝ)) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hpoch_ratio hb_le (norm_nonneg _) ((norm_nonneg _).trans hpoch_ratio))
          (by positivity)
    _ = ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 + ‖a‖ + ‖e‖) *
          (ascPochhammer ℝ k).eval ‖b‖ * (k ! : ℝ)⁻¹) * ‖z‖ ^ k := by ring

private lemma tendsto_ordinaryHypergeometric_sub_large_param (a b e z : ℂ) (hz : ‖z‖ < 1)
    (he : ∀ r : ℤ, e + (r : ℂ) ≠ 0) :
    Tendsto (fun n : ℕ ↦ ordinaryHypergeometric (a - n) b (e - n) z) atTop
      (𝓝 ((1 - z) ^ (-b))) := by
  have hsum_lim : HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval b / (k ! : ℂ) * z ^ k)
      ((1 - z) ^ (-b)) := Complex.hasSum_one_sub_cpow_neg b hz
  rw [← hsum_lim.tsum_eq]
  simp_rw [fun n : ℕ ↦
    (hasSum_ordinaryHypergeometric (a - (n : ℂ)) b (e - (n : ℂ)) hz).tsum_eq.symm]
  let r₀ : ℝ := (‖z‖ + 1) / 2
  have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; linarith
  let η : ℝ := if z = 0 then 1 else (r₀ - ‖z‖) / ‖z‖
  have hη_pos : 0 < η := by
    dsimp only [η]; split_ifs with hz0
    · norm_num
    · exact div_pos (by dsimp only [r₀]; linarith) (norm_pos_iff.mpr hz0)
  have hηz_le : (1 + η) * ‖z‖ ≤ r₀ := by
    dsimp only [η]; split_ifs with hz0
    · rw [hz0, norm_zero, mul_zero]; dsimp only [r₀]; positivity
    · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      field_simp [hzn]; dsimp only [r₀]; linarith
  have hηz_lt : ‖(1 + η) * ‖z‖‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact hηz_le.trans_lt hr₀_lt
  let N₀ : ℕ := Nat.ceil ((‖a‖ + (1 + η) * ‖e‖) / η + 1)
  have hN₀_pos : 0 < N₀ := Nat.ceil_pos.mpr (by positivity)
  let S₀ : Finset ℤ := Finset.Ioo (-(N₀ : ℤ)) (N₀ : ℤ)
  have h0S₀ : (0 : ℤ) ∈ S₀ := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  let δ : ℝ := min 1 (S₀.inf' ⟨0, h0S₀⟩ fun r ↦ ‖e + (r : ℂ)‖)
  have hδ_pos : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun r _ ↦
    norm_pos_iff.mpr (he r))
  let C₀ : ℝ := max 1 ((‖a‖ + (N₀ : ℝ)) / δ)
  have hC₀_ge : 1 ≤ C₀ := le_max_left _ _
  let bound : ℕ → ℝ := fun k ↦
    C₀ ^ S₀.card * (ordinaryHypergeometricCoefficient ‖b‖ (1 : ℝ) (1 : ℝ) k *
      ((1 + η) * ‖z‖) ^ k)
  have hbound_sum : Summable bound :=
    ((hasSum_ordinaryHypergeometric ‖b‖ (1 : ℝ) (1 : ℝ) hηz_lt).summable).mul_left
      (C₀ ^ S₀.card)
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_def, norm_inv, Complex.norm_natCast] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hterm : ∀ k : ℕ, Tendsto
      (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (a - n) b (e - n) k * z ^ k)
      atTop (𝓝 ((ascPochhammer ℂ k).eval b / (k ! : ℂ) * z ^ k)) := by
    intro k
    have hratio : Tendsto
        (fun n : ℕ ↦ (ascPochhammer ℂ k).eval (a - n) / (ascPochhammer ℂ k).eval (e - n))
        atTop (𝓝 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← mul_one (1 : ℂ)]
        simp_rw [ascPochhammer_succ_eval, mul_div_mul_comm]
        refine ih.mul ?_
        have hstep : ∀ᶠ n : ℕ in atTop,
            (a - (n : ℂ) + (k : ℂ)) / (e - (n : ℂ) + (k : ℂ)) =
              ((a + k) * (n : ℂ)⁻¹ - 1) / ((e + k) * (n : ℂ)⁻¹ - 1) := by
          refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]; ring
        have hlim_step : Tendsto
            (fun n : ℕ ↦ ((a + k) * (n : ℂ)⁻¹ - 1) / ((e + k) * (n : ℂ)⁻¹ - 1))
            atTop (𝓝 (((a + k) * 0 - 1) / ((e + k) * 0 - 1))) :=
          ((tendsto_const_nhds.mul hinv_nat).sub tendsto_const_nhds).div
            ((tendsto_const_nhds.mul hinv_nat).sub tendsto_const_nhds) (by norm_num)
        rw [show (((a + k) * 0 - 1) / ((e + k) * 0 - 1)) = 1 by simp] at hlim_step
        exact Tendsto.congr' (EventuallyEq.symm hstep) hlim_step
    have hrew : ∀ n : ℕ, ordinaryHypergeometricCoefficient (a - n) b (e - n) k * z ^ k =
        ((ascPochhammer ℂ k).eval (a - n) / (ascPochhammer ℂ k).eval (e - n)) *
          ((ascPochhammer ℂ k).eval b / (k ! : ℂ) * z ^ k) := fun n ↦ by
      rw [ordinaryHypergeometricCoefficient]; ring
    simp_rw [hrew]
    simpa using hratio.mul tendsto_const_nhds
  refine tendsto_tsum_of_dominated_convergence hbound_sum hterm ?_
  refine Eventually.of_forall fun n k ↦ ?_
  let f_ratio : ℤ → ℝ := fun m ↦ ‖a + (m : ℂ)‖ / ‖e + (m : ℂ)‖
  have hratio_le : ∀ m : ℤ, f_ratio m ≤ if m ∈ S₀ then C₀ else 1 + η := by
    intro m
    have hm_norm : ‖(m : ℂ)‖ = (m.natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    split_ifs with hm
    · refine le_trans ?_ (le_max_right 1 _)
      have hm_abs : (m.natAbs : ℝ) ≤ (N₀ : ℝ) := by
        rw [Finset.mem_Ioo] at hm
        have h1 : m.natAbs ≤ N₀ := by omega
        exact_mod_cast h1
      have hnum : ‖a + (m : ℂ)‖ ≤ ‖a‖ + (N₀ : ℝ) := by
        calc ‖a + (m : ℂ)‖ ≤ ‖a‖ + ‖(m : ℂ)‖ := norm_add_le _ _
          _ = ‖a‖ + (m.natAbs : ℝ) := by rw [hm_norm]
          _ ≤ ‖a‖ + (N₀ : ℝ) := by gcongr
      have hden : δ ≤ ‖e + (m : ℂ)‖ := (min_le_right _ _).trans (Finset.inf'_le _ hm)
      exact div_le_div₀ (by positivity) hnum hδ_pos hden
    · have hm_ge : (N₀ : ℝ) ≤ (m.natAbs : ℝ) := by
        rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hm
        have h1 : N₀ ≤ m.natAbs := by omega
        exact_mod_cast h1
      have hm_ge' : (‖a‖ + (1 + η) * ‖e‖) / η + 1 ≤ (m.natAbs : ℝ) :=
        (Nat.le_ceil _).trans hm_ge
      have he_le : ‖e‖ ≤ (‖a‖ + (1 + η) * ‖e‖) / η :=
        (le_div_iff₀ hη_pos).mpr (by nlinarith [norm_nonneg a, norm_nonneg e])
      have hden_pos : 0 < (m.natAbs : ℝ) - ‖e‖ := by linarith
      have htri : (m.natAbs : ℝ) - ‖e‖ ≤ ‖e + (m : ℂ)‖ := by
        have := norm_sub_norm_le (m : ℂ) (-e)
        rw [sub_neg_eq_add, norm_neg, add_comm, hm_norm] at this
        exact this
      have hnum : ‖a + (m : ℂ)‖ ≤ (m.natAbs : ℝ) + ‖a‖ := by
        calc ‖a + (m : ℂ)‖ ≤ ‖a‖ + ‖(m : ℂ)‖ := norm_add_le _ _
          _ = (m.natAbs : ℝ) + ‖a‖ := by rw [hm_norm, add_comm]
      dsimp only [f_ratio]
      rw [div_le_iff₀ (hden_pos.trans_le htri)]
      have h1 : (1 + η) * ((m.natAbs : ℝ) - ‖e‖) ≤ (1 + η) * ‖e + (m : ℂ)‖ :=
        mul_le_mul_of_nonneg_left htri (by positivity)
      have h1' : (m.natAbs : ℝ) + η * (m.natAbs : ℝ) - (1 + η) * ‖e‖ ≤
          (1 + η) * ‖e + (m : ℂ)‖ := by
        linarith [h1, show (1 + η) * ((m.natAbs : ℝ) - ‖e‖) =
          (m.natAbs : ℝ) + η * (m.natAbs : ℝ) - (1 + η) * ‖e‖ by ring]
      have hmul_η : ‖a‖ + (1 + η) * ‖e‖ ≤ η * (m.natAbs : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp
          (by linarith : (‖a‖ + (1 + η) * ‖e‖) / η ≤ (m.natAbs : ℝ))
        linarith
      linarith
  have hpoch_prod : ‖(ascPochhammer ℂ k).eval (a - n) / (ascPochhammer ℂ k).eval (e - n)‖ =
      ∏ j ∈ range k, f_ratio ((j : ℤ) - n) := by
    clear hratio_le
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul,
        prod_range_succ, ih, norm_div]
      dsimp only [f_ratio]
      simp only [Int.cast_sub, Int.cast_natCast]
      rw [show a - (n : ℂ) + (m : ℂ) = a + ((m : ℂ) - (n : ℂ)) by ring,
        show e - (n : ℂ) + (m : ℂ) = e + ((m : ℂ) - (n : ℂ)) by ring]
  have hprod_le : ∏ j ∈ range k, f_ratio ((j : ℤ) - n) ≤ C₀ ^ S₀.card * (1 + η) ^ k := by
    classical
    let p : ℕ → Prop := fun j ↦ ((j : ℤ) - n) ∈ S₀
    rw [← Finset.prod_filter_mul_prod_filter_not (range k) p]
    have h1 : ∏ j ∈ (range k).filter p, f_ratio ((j : ℤ) - n) ≤ C₀ ^ S₀.card := by
      calc ∏ j ∈ (range k).filter p, f_ratio ((j : ℤ) - n)
          ≤ ∏ _j ∈ (range k).filter p, C₀ := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp only [f_ratio]; positivity)
              fun j hj ↦ ?_
            have hpj : ((j : ℤ) - n) ∈ S₀ := (Finset.mem_filter.mp hj).2
            simpa [hpj] using hratio_le ((j : ℤ) - n)
        _ = C₀ ^ ((range k).filter p).card := Finset.prod_const _
        _ ≤ C₀ ^ S₀.card := by
            refine pow_le_pow_right₀ hC₀_ge (Finset.card_le_card_of_injOn (fun j ↦ (j : ℤ) - n)
              (fun j hj ↦ (Finset.mem_filter.mp hj).2) fun i _ j _ hij ↦
              Nat.cast_injective (by linear_combination hij))
    have h2 : ∏ j ∈ (range k).filter (fun j ↦ ¬ p j), f_ratio ((j : ℤ) - n) ≤ (1 + η) ^ k := by
      calc ∏ j ∈ (range k).filter (fun j ↦ ¬ p j), f_ratio ((j : ℤ) - n)
          ≤ ∏ _j ∈ (range k).filter (fun j ↦ ¬ p j), (1 + η) := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp only [f_ratio]; positivity)
              fun j hj ↦ ?_
            have hpj : ((j : ℤ) - n) ∉ S₀ := (Finset.mem_filter.mp hj).2
            simpa [hpj] using hratio_le ((j : ℤ) - n)
        _ = (1 + η) ^ ((range k).filter (fun j ↦ ¬ p j)).card := Finset.prod_const _
        _ ≤ (1 + η) ^ k :=
            pow_le_pow_right₀ (by linarith) (by simpa using Finset.card_filter_le (range k) _)
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ ↦ by dsimp only [f_ratio]; positivity)
      (by positivity)
  dsimp only [bound]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  rw [show ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (a - ↑n) * (ascPochhammer ℂ k).eval b *
        ((ascPochhammer ℂ k).eval (e - ↑n))⁻¹) * z ^ k =
      ((ascPochhammer ℂ k).eval (a - ↑n) / (ascPochhammer ℂ k).eval (e - ↑n)) *
        ((ascPochhammer ℂ k).eval b / (k ! : ℂ)) * z ^ k by ring]
  simp only [norm_mul, norm_pow, mul_pow]
  rw [hpoch_prod, norm_div, Complex.norm_natCast]
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  calc (∏ j ∈ range k, f_ratio ((j : ℤ) - n)) *
        (‖(ascPochhammer ℂ k).eval b‖ / (k ! : ℝ)) * ‖z‖ ^ k
      ≤ (C₀ ^ S₀.card * (1 + η) ^ k) * ((ascPochhammer ℝ k).eval ‖b‖ / (k ! : ℝ)) * ‖z‖ ^ k := by
        gcongr
        exact norm_ascPochhammer_eval_le b k
    _ = C₀ ^ S₀.card * (((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval ‖b‖ * (k ! : ℝ) *
          (k ! : ℝ)⁻¹) * ((1 + η) ^ k * ‖z‖ ^ k)) := by
        field_simp [hfac_ne]

/-- **Ratio of shifted Gamma functions (`(4.5)`, `main.tex:593-596`)**:
`Γ(n + a) / (Γ(n + b) * n ^ (a - b)) → 1` as `n → ∞`. -/
theorem tendsto_Gamma_ratio_natCast (a b : ℂ) :
    Tendsto (fun n : ℕ ↦ Complex.Gamma (n + a) / (Complex.Gamma (n + b) * (n : ℂ) ^ (a - b)))
      atTop (𝓝 1) := by
  have ha : (fun n : ℕ ↦ Complex.Gamma ((n : ℂ) + a)) ~[atTop]
      fun n : ℕ ↦ (n : ℂ) ^ (a - 1) * (n ! : ℂ) :=
    (Complex.isEquivalent_Gamma_natCast_add_one_add (a - 1)).congr_left
      (Eventually.of_forall fun n ↦ by
        dsimp only
        rw [show (n : ℂ) + 1 + (a - 1) = (n : ℂ) + a by ring])
  have hb : (fun n : ℕ ↦ Complex.Gamma ((n : ℂ) + b)) ~[atTop]
      fun n : ℕ ↦ (n : ℂ) ^ (b - 1) * (n ! : ℂ) :=
    (Complex.isEquivalent_Gamma_natCast_add_one_add (b - 1)).congr_left
      (Eventually.of_forall fun n ↦ by
        dsimp only
        rw [show (n : ℂ) + 1 + (b - 1) = (n : ℂ) + b by ring])
  have hdiv : (fun n : ℕ ↦ Complex.Gamma (n + a) / Complex.Gamma (n + b)) ~[atTop]
      fun n : ℕ ↦ (n : ℂ) ^ (a - b) := by
    refine (ha.div hb).congr_right (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_ne : n ≠ 0 := by omega
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ hfac, ← Complex.cpow_sub _ _ hn0]
    congr 1; ring
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℂ) ^ (a - b) ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun n hn ↦
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))⟩
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hdiv
  refine ht.congr fun n ↦ ?_
  simp only [Pi.div_apply, div_div]

/-- **Asymptotic `(4.6)` (first formula, `main.tex:599`)**: `F_{n+1}(c) → (1 - c) ^ (-1 - x)` for
`‖c‖ < 1` and `γ - x ∉ ℤ`. -/
theorem tendsto_paperFn_succ (β : ℂ) {c : ℂ} (hc : ‖c‖ < 1) (γ x : ℂ)
    (hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0) :
    Tendsto (fun n : ℕ ↦ paperFn β γ x (n + 1) c) atTop (𝓝 ((1 - c) ^ (-1 - x))) := by
  have hrew : ∀ n : ℕ, paperFn β γ x (n + 1) c =
      ordinaryHypergeometric ((1 - β - γ) - n) (x + 1) ((1 + x - γ) - n) c := fun n ↦ by
    rw [paperFn_apply, ordinaryHypergeometric_symm,
      show 2 - β - γ - ((n + 1 : ℕ) : ℂ) = (1 - β - γ) - n by push_cast; ring,
      show 2 + x - γ - ((n + 1 : ℕ) : ℂ) = (1 + x - γ) - n by push_cast; ring]
  simp_rw [hrew]
  have he : ∀ r : ℤ, (1 + x - γ) + (r : ℂ) ≠ 0 := fun r h0 ↦
    hγx (1 + r) (by push_cast; linear_combination -h0)
  simpa only [show -(x + 1) = -1 - x by ring] using
    tendsto_ordinaryHypergeometric_sub_large_param (1 - β - γ) (x + 1) (1 + x - γ) c hc he

/-- **Asymptotic `(4.6)` (second formula, `main.tex:599`)**:
`G_{n+1}(c) → (1 - c) ^ (x + β - 1)` for `‖c‖ < 1`. -/
theorem tendsto_paperGn_succ (β : ℂ) {c : ℂ} (hc : ‖c‖ < 1) (γ x : ℂ) :
    Tendsto (fun n : ℕ ↦ paperGn β γ x (n + 1) c) atTop (𝓝 ((1 - c) ^ (x + β - 1))) := by
  have hrew : ∀ n : ℕ, paperGn β γ x (n + 1) c =
      ordinaryHypergeometric ((γ + 1) + 1 * (n : ℂ)) (1 - β - x) ((γ - x + 1) + (n : ℂ)) c :=
    fun n ↦ by
      rw [paperGn_apply,
        show γ + ((n + 1 : ℕ) : ℂ) = (γ + 1) + 1 * (n : ℂ) by push_cast; ring,
        show γ - x + ((n + 1 : ℕ) : ℂ) = (γ - x + 1) + (n : ℂ) by push_cast; ring]
  simp_rw [hrew]
  simpa only [one_mul, show -(1 - β - x) = x + β - 1 by ring] using
    tendsto_ordinaryHypergeometric_shift_large_param (γ + 1) (1 - β - x) (γ - x + 1) 1 c
      (by norm_num) hc

/-- **Scaled Mehler-Heine asymptotic `(4.8)` (`\eqref{asym_meixner}`, `main.tex:606-622`)**: for
`c ≠ 0`, `‖c‖ < 1`, and `γ - x ∉ ℤ`,
`c ^ n / (γ - x)_n * M_n(x; β, c, γ) → (1 - c) ^ (-β - x) * ₂F₁(γ, 1 - β - x; γ - x | c)`.
(Note: in the subleading `O(n ^ (2x + β) * c ^ (n + 1))` remainder term at `main.tex:614`,
the factor `Γ(γ - x) * Γ(γ - x - 1) / (Γ(γ) * Γ(γ + β - 1))` from `(4.7)` was omitted in
print, though that remainder still vanishes as `n → ∞` when `‖c‖ < 1`.) -/
theorem tendsto_assocMeixner_scaled_asymptotic (β : ℂ) {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1)
    (γ x : ℂ) (hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ c ^ n / (ascPochhammer ℂ n).eval (γ - x) * (assocMeixner β c γ n).eval x)
      atTop (𝓝 ((1 - c) ^ (-β - x) * ordinaryHypergeometric γ (1 - β - x) (γ - x) c)) := by
  have hrew : ∀ n : ℕ,
      c ^ n / (ascPochhammer ℂ n).eval (γ - x) * (assocMeixner β c γ n).eval x =
        (1 - c) ^ (1 - β) * paperFn β γ x (n + 1) c * paperGn β γ x 0 c -
          (1 - c) ^ (1 - β) *
            ((ascPochhammer ℂ (n + 1)).eval γ * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
              ((ascPochhammer ℂ n).eval (γ - x) * (ascPochhammer ℂ (n + 2)).eval (γ - x - 1))) *
            c ^ (n + 1) * paperFn β γ x 0 c * paperGn β γ x (n + 1) c := by
    intro n
    rw [eval_assocMeixner_eq_HR_AMP β hc0 hc1 γ x hγx n, inv_pow]
    have hpoch : (ascPochhammer ℂ n).eval (γ - x) ≠ 0 := ascPochhammer_eval_ne_zero_of_int hγx n
    field_simp [hc0, pow_ne_zero n hc0, hpoch]
    ring
  simp_rw [hrew]
  have hterm1 : Tendsto
      (fun n : ℕ ↦ (1 - c) ^ (1 - β) * paperFn β γ x (n + 1) c * paperGn β γ x 0 c)
      atTop (𝓝 ((1 - c) ^ (-β - x) * ordinaryHypergeometric γ (1 - β - x) (γ - x) c)) := by
    have hcp : (1 - c) ^ (1 - β) * (1 - c) ^ (-1 - x) * paperGn β γ x 0 c =
        (1 - c) ^ (-β - x) * ordinaryHypergeometric γ (1 - β - x) (γ - x) c := by
      rw [← Complex.cpow_add _ _ (one_sub_ne_zero_of_norm_lt_one hc1), paperGn_apply]
      simp only [Nat.cast_zero, add_zero]
      congr 2; ring
    rw [← hcp]
    exact (tendsto_const_nhds.mul (tendsto_paperFn_succ β hc1 γ x hγx)).mul tendsto_const_nhds
  have hratio_eq : (fun n : ℕ ↦
      ((ascPochhammer ℂ (n + 1)).eval γ * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
        ((ascPochhammer ℂ n).eval (γ - x) * (ascPochhammer ℂ (n + 2)).eval (γ - x - 1))) *
        c ^ (n + 1)) =ᶠ[atTop] fun n : ℕ ↦
      (Complex.Gamma (γ - x) * Complex.Gamma (γ - x - 1) *
          (Complex.Gamma γ)⁻¹ * (Complex.Gamma (γ + β - 1))⁻¹) *
        (Complex.Gamma (n + 1 + γ) / (Complex.Gamma (n + γ - x) * (n : ℂ) ^ (1 + x))) *
        (Complex.Gamma (n + γ + β) / (Complex.Gamma (n + 1 + γ - x) * (n : ℂ) ^ (x + β - 1))) *
        ((n : ℂ) ^ (2 * x + β) * c ^ (n + 1)) := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_ascPochhammer_eq_Gamma_mul_inv γ)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (eventually_ascPochhammer_eq_Gamma_mul_inv (γ + β - 1))
    refine eventually_atTop.mpr ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    dsimp only
    have hn1 := hN₁ (n + 1) (by omega)
    have hn2 := hN₂ (n + 1) (by omega)
    have hγx_ne : ∀ k : ℕ, (γ - x) + (k : ℂ) ≠ 0 := fun k h0 ↦
      hγx (-(k : ℤ)) (by push_cast; linear_combination h0)
    have hγx1_ne : ∀ k : ℕ, (γ - x - 1) + (k : ℂ) ≠ 0 := fun k h0 ↦
      hγx (1 - (k : ℤ)) (by push_cast; linear_combination h0)
    have hp1 : (ascPochhammer ℂ n).eval (γ - x) =
        Complex.Gamma (n + γ - x) / Complex.Gamma (γ - x) := by
      have h := (Complex.Gamma_add_nat_div_Gamma_eq (n := n) (γ - x)
        (fun k h0 ↦ hγx_ne k (by linear_combination h0))).symm
      rwa [add_comm, ← add_sub_assoc] at h
    have hp2 : (ascPochhammer ℂ (n + 2)).eval (γ - x - 1) =
        Complex.Gamma (n + 1 + γ - x) / Complex.Gamma (γ - x - 1) := by
      have h := (Complex.Gamma_add_nat_div_Gamma_eq (n := n + 2) (γ - x - 1)
        (fun k h0 ↦ hγx1_ne k (by linear_combination h0))).symm
      rwa [show (γ - x - 1) + ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 1 + γ - x by push_cast; ring] at h
    have hgn0 : Complex.Gamma (n + γ - x) ≠ 0 := Complex.Gamma_ne_zero (fun k h0 ↦
      hγx (-((n + k : ℕ) : ℤ)) (by push_cast; linear_combination h0))
    have hgn1 : Complex.Gamma (n + 1 + γ - x) ≠ 0 := Complex.Gamma_ne_zero (fun k h0 ↦
      hγx (-((n + 1 + k : ℕ) : ℤ)) (by push_cast; linear_combination h0))
    have hgx0 : Complex.Gamma (γ - x) ≠ 0 :=
      Complex.Gamma_ne_zero (fun k h0 ↦ hγx_ne k (by linear_combination h0))
    have hgx1 : Complex.Gamma (γ - x - 1) ≠ 0 :=
      Complex.Gamma_ne_zero (fun k h0 ↦ hγx1_ne k (by linear_combination h0))
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow1 : (n : ℂ) ^ (1 + x) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)
    have hpow2 : (n : ℂ) ^ (x + β - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)
    have hpow_mul : (n : ℂ) ^ (1 + x) * (n : ℂ) ^ (x + β - 1) = (n : ℂ) ^ (x * 2 + β) := by
      rw [← Complex.cpow_add _ _ hn0]; congr 1; ring
    rw [show γ + ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 + γ by push_cast; ring] at hn1
    rw [show (γ + β - 1) + ((n + 1 : ℕ) : ℂ) = (n : ℂ) + γ + β by push_cast; ring] at hn2
    rw [hn1, hn2, hp1, hp2]
    field_simp [hgn0, hgn1, hgx0, hgx1, hpow1, hpow2]
    rw [← hpow_mul]; ring
  have hterm2_coeff : Tendsto (fun n : ℕ ↦
      ((ascPochhammer ℂ (n + 1)).eval γ * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
        ((ascPochhammer ℂ n).eval (γ - x) * (ascPochhammer ℂ (n + 2)).eval (γ - x - 1))) *
        c ^ (n + 1)) atTop (𝓝 0) := by
    refine Tendsto.congr' hratio_eq.symm ?_
    have hr1 : Tendsto (fun n : ℕ ↦
        Complex.Gamma (n + 1 + γ) / (Complex.Gamma (n + γ - x) * (n : ℂ) ^ (1 + x)))
        atTop (𝓝 1) := by
      refine (tendsto_Gamma_ratio_natCast (1 + γ) (γ - x)).congr fun n ↦ ?_
      rw [show (n : ℂ) + (1 + γ) = (n : ℂ) + 1 + γ by ring,
        show (n : ℂ) + (γ - x) = (n : ℂ) + γ - x by ring,
        show (1 + γ) - (γ - x) = 1 + x by ring]
    have hr2 : Tendsto (fun n : ℕ ↦
        Complex.Gamma (n + γ + β) / (Complex.Gamma (n + 1 + γ - x) * (n : ℂ) ^ (x + β - 1)))
        atTop (𝓝 1) := by
      refine (tendsto_Gamma_ratio_natCast (γ + β) (1 + γ - x)).congr fun n ↦ ?_
      rw [show (n : ℂ) + (γ + β) = (n : ℂ) + γ + β by ring,
        show (n : ℂ) + (1 + γ - x) = (n : ℂ) + 1 + γ - x by ring,
        show (γ + β) - (1 + γ - x) = x + β - 1 by ring]
    have hlim : Tendsto (fun n : ℕ ↦
        (Complex.Gamma (γ - x) * Complex.Gamma (γ - x - 1) *
            (Complex.Gamma γ)⁻¹ * (Complex.Gamma (γ + β - 1))⁻¹) *
          (Complex.Gamma (n + 1 + γ) / (Complex.Gamma (n + γ - x) * (n : ℂ) ^ (1 + x))) *
          (Complex.Gamma (n + γ + β) / (Complex.Gamma (n + 1 + γ - x) * (n : ℂ) ^ (x + β - 1))) *
          ((n : ℂ) ^ (2 * x + β) * c ^ (n + 1))) atTop
        (𝓝 ((Complex.Gamma (γ - x) * Complex.Gamma (γ - x - 1) *
            (Complex.Gamma γ)⁻¹ * (Complex.Gamma (γ + β - 1))⁻¹) * 1 * 1 * 0)) :=
      ((tendsto_const_nhds.mul hr1).mul hr2).mul (tendsto_natCast_cpow_mul_pow_atTop hc1 _)
    simpa using hlim
  have hterm2 : Tendsto (fun n : ℕ ↦
      (1 - c) ^ (1 - β) *
        ((ascPochhammer ℂ (n + 1)).eval γ * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
          ((ascPochhammer ℂ n).eval (γ - x) * (ascPochhammer ℂ (n + 2)).eval (γ - x - 1))) *
        c ^ (n + 1) * paperFn β γ x 0 c * paperGn β γ x (n + 1) c) atTop (𝓝 0) := by
    have hrew2 : ∀ n : ℕ,
        (1 - c) ^ (1 - β) *
          ((ascPochhammer ℂ (n + 1)).eval γ * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
            ((ascPochhammer ℂ n).eval (γ - x) * (ascPochhammer ℂ (n + 2)).eval (γ - x - 1))) *
          c ^ (n + 1) * paperFn β γ x 0 c * paperGn β γ x (n + 1) c =
        (1 - c) ^ (1 - β) * paperFn β γ x 0 c *
          (((ascPochhammer ℂ (n + 1)).eval γ * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
            ((ascPochhammer ℂ n).eval (γ - x) * (ascPochhammer ℂ (n + 2)).eval (γ - x - 1))) *
            c ^ (n + 1)) * paperGn β γ x (n + 1) c := fun n ↦ by ring
    simp_rw [hrew2]
    simpa using ((tendsto_const_nhds.mul hterm2_coeff).mul (tendsto_paperGn_succ β hc1 γ x))
  simpa using hterm1.sub hterm2

end AsymptoticLemmas

end Papers.arxiv_2103_08367

end
