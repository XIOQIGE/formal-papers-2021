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
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Papers.arxiv_2103_08367.MehlerHeineBase

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth

/-!
# Mehler-Heine Asymptotics for Associated Meixner Polynomials

Formalization of Theorem 4.1 (`(4.9)-(4.10)`, `main.tex:624-639`, proof `main.tex:987-1017`),
Dominici's classical Meixner specialization (`γ = 0`, `(4.10)`), and a pole counterexample at
`γ - x ∈ ℤ_{≤ 0}` refuting the unregularized Theorem 4.1 at poles, for Khalid Ahbli,
*Closed-form expressions, generating function and Mehler-Heine type formula for the associated
Meixner polynomials and some applications* (`arXiv:2103.08367v1`), under standard Lean axioms.
-/

public section

noncomputable section

open Finset Filter Hypergeometric Polynomial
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

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

private lemma norm_ascPochhammer_eval_le (a : ℂ) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval a‖ ≤ (ascPochhammer ℝ k).eval ‖a‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (ascPochhammer_eval_nonneg (norm_nonneg a) k)
    exact (norm_add_le a (k : ℂ)).trans_eq (by simp)

private lemma norm_ascPochhammer_eval_le_of_le {a : ℂ} {A : ℝ} (hA : ‖a‖ ≤ A) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval a‖ ≤ (ascPochhammer ℝ k).eval A := by
  refine (norm_ascPochhammer_eval_le a k).trans ?_
  have h0 : 0 ≤ A := (norm_nonneg a).trans hA
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by gcongr) (by positivity) (ascPochhammer_eval_nonneg h0 k)

private lemma ascPochhammer_natCast_succ_div_factorial_le (R k : ℕ) :
    (ascPochhammer ℝ k).eval ((R + 1 : ℕ) : ℝ) / (k ! : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ R := by
  induction R with
  | zero =>
    rw [Nat.zero_add, Nat.cast_one, ascPochhammer_eval_one,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), pow_zero]
  | succ R ih =>
    have h1 : ((R + 1 : ℕ) : ℝ) * (ascPochhammer ℝ k).eval ((R + 2 : ℕ) : ℝ) =
        (ascPochhammer ℝ k).eval ((R + 1 : ℕ) : ℝ) * ((R + 1 + k : ℕ) : ℝ) := by
      have hL := congrArg (eval ((R + 1 : ℕ) : ℝ)) (ascPochhammer_succ_left ℝ k)
      have hR := congrArg (eval ((R + 1 : ℕ) : ℝ)) (ascPochhammer_succ_right ℝ k)
      simp only [eval_mul, eval_add, eval_X, eval_natCast, eval_comp, eval_one] at hL hR
      have hR2 : ((R + 1 : ℕ) : ℝ) + 1 = ((R + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hR2] at hL
      rw [← hL, hR]; push_cast; ring
    have hRpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hkpos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdiv : (ascPochhammer ℝ k).eval ((R + 2 : ℕ) : ℝ) / (k ! : ℝ) =
        (((R + 1 + k : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ)) *
          ((ascPochhammer ℝ k).eval ((R + 1 : ℕ) : ℝ) / (k ! : ℝ)) := by
      field_simp [hRpos.ne', hkpos.ne']
      linear_combination h1
    rw [hdiv, pow_succ']
    refine mul_le_mul ?_ ih
      (div_nonneg (ascPochhammer_eval_nonneg (Nat.cast_nonneg _) k) (Nat.cast_nonneg _))
      (by positivity)
    rw [div_le_iff₀ hRpos]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) R, Nat.cast_nonneg (α := ℝ) k]

private lemma norm_ascPochhammer_le_factorial_mul_pow (a : ℂ) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval a‖ ≤ (k ! : ℝ) * ((k + 1 : ℕ) : ℝ) ^ Nat.ceil ‖a‖ := by
  have h1 : ‖a‖ ≤ ((Nat.ceil ‖a‖ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil ‖a‖]
  have h2 := (norm_ascPochhammer_eval_le_of_le h1 k).trans
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (ascPochhammer_natCast_succ_div_factorial_le (Nat.ceil ‖a‖) k))
  rwa [mul_comm] at h2

private lemma factorial_div_factorial_sub_le (n K : ℕ) :
    (n ! : ℝ) / ((n - K)! : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ K := by
  by_cases hKn : K ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hKn
    rw [Nat.add_sub_cancel_right]
    clear hKn
    induction K with
    | zero =>
      rw [add_zero, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), pow_zero]
    | succ K ih =>
      rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc, pow_succ']
      have h1 : (((m + K + 1 : ℕ) : ℝ)) ≤ ((m + (K + 1) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      calc (((m + K + 1 : ℕ) : ℝ)) * (((m + K)! : ℝ) / (m ! : ℝ))
          ≤ ((m + (K + 1) + 1 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ) ^ K := by
            gcongr
        _ ≤ ((m + (K + 1) + 1 : ℕ) : ℝ) * ((m + (K + 1) + 1 : ℕ) : ℝ) ^ K := by
            gcongr
  · push Not at hKn
    have hsub : n - K = 0 := Nat.sub_eq_zero_of_le hKn.le
    rw [hsub, Nat.factorial_zero, Nat.cast_one, div_one]
    have hnK : n ≤ K := hKn.le
    calc (n ! : ℝ) ≤ (n ^ n : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
          gcongr; exact_mod_cast Nat.le_succ n
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ K := by
          exact pow_le_pow_right₀ (by push_cast; linarith) hnK

private lemma norm_prod_sub_one_le {k : ℕ} {z : ℕ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ∀ j ∈ range k, ‖z j - 1‖ ≤ δ) :
    ‖∏ j ∈ range k, z j - 1‖ ≤ (1 + δ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_succ]
    have hk1 : 0 ≤ (1 + δ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hzk : ‖z k - 1‖ ≤ δ := hz k (mem_range.mpr (Nat.lt_succ_self k))
    have hzk_norm : ‖z k‖ ≤ 1 + δ := by
      calc ‖z k‖ = ‖1 + (z k - 1)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖z k - 1‖ := norm_add_le _ _
        _ ≤ 1 + δ := by rw [norm_one]; linarith
    have hid : (∏ j ∈ range k, z j) * z k - 1 =
        (∏ j ∈ range k, z j - 1) * z k + (z k - 1) := by ring
    rw [hid]
    calc ‖(∏ j ∈ range k, z j - 1) * z k + (z k - 1)‖
        ≤ ‖(∏ j ∈ range k, z j - 1) * z k‖ + ‖z k - 1‖ := norm_add_le _ _
      _ = ‖∏ j ∈ range k, z j - 1‖ * ‖z k‖ + ‖z k - 1‖ := by rw [norm_mul]
      _ ≤ ((1 + δ) ^ k - 1) * (1 + δ) + δ :=
          add_le_add (mul_le_mul (ih fun j hj ↦ hz j (mem_range.mpr
            (Nat.lt_trans (mem_range.mp hj) (Nat.lt_succ_self k))))
            hzk_norm (norm_nonneg _) (by positivity)) hzk
      _ = (1 + δ) ^ k * (1 + δ) - 1 := by ring

private lemma differentiable_inv_Gamma : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfun : (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) =
      fun s : ℂ ↦ 2 * (2 * Real.pi : ℂ) ^ (-s) * (Complex.Gammaℂ s)⁻¹ := by
    ext s
    have hne : 2 * (2 * Real.pi : ℂ) ^ (-s) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2pi]
      exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
    rw [Complex.Gammaℂ_def, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hfun]
  exact (((differentiable_id.neg).const_cpow (Or.inl h2pi)).const_mul 2).mul
    Complex.differentiable_Gammaℂ_inv

private lemma norm_inv_Gamma_le_of_norm_le {s : ℂ} {M : ℝ} (hM : 0 ≤ M) (hs : ‖s‖ ≤ M) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ Real.exp (2 * M * Real.log (1 + M) + 10 * M) := by
  refine (Complex.norm_inv_Gamma_le s).trans (Real.exp_le_exp.mpr ?_)
  have hlog : Real.log (1 + ‖s‖) ≤ Real.log (1 + M) :=
    Real.log_le_log (by linarith [norm_nonneg s]) (by linarith)
  have hlog_nn : 0 ≤ Real.log (1 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
  have hmul : 2 * ‖s‖ * Real.log (1 + ‖s‖) ≤ 2 * M * Real.log (1 + M) :=
    mul_le_mul (by linarith) hlog hlog_nn (by positivity)
  linarith

private lemma norm_inv_Gamma_add_nat_le_of_norm_le {w : ℂ} {W : ℝ} (hW : 0 ≤ W) (hw : ‖w‖ ≤ W)
    (k : ℕ) :
    let K₀ : ℕ := Nat.ceil (W + 1)
    let CΓ : ℝ := Real.exp (2 * (W + K₀) * Real.log (1 + (W + K₀)) + 10 * (W + K₀))
    ‖(Complex.Gamma (w + k))⁻¹‖ ≤ CΓ / ((k - K₀)! : ℝ) := by
  intro K₀ CΓ
  by_cases hk : k < K₀
  · have hsub : k - K₀ = 0 := Nat.sub_eq_zero_of_le hk.le
    rw [hsub, Nat.factorial_zero, Nat.cast_one, div_one]
    have hnorm : ‖w + (k : ℂ)‖ ≤ W + K₀ := by
      calc ‖w + (k : ℂ)‖ ≤ ‖w‖ + ‖(k : ℂ)‖ := norm_add_le _ _
        _ ≤ W + K₀ := by rw [Complex.norm_natCast]; gcongr
    exact norm_inv_Gamma_le_of_norm_le (by positivity) hnorm
  · push Not at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel_right]
    have hre : 1 ≤ (w + (K₀ : ℂ)).re := by
      have hle : W + 1 ≤ K₀ := Nat.le_ceil (W + 1)
      have hare : -W ≤ w.re := neg_le_of_abs_le ((Complex.abs_re_le_norm w).trans hw)
      simp only [Complex.add_re, Complex.natCast_re]; linarith
    have hnorm : ‖w + (K₀ : ℂ)‖ ≤ W + K₀ := by
      calc ‖w + (K₀ : ℂ)‖ ≤ ‖w‖ + ‖(K₀ : ℂ)‖ := norm_add_le _ _
        _ ≤ W + K₀ := by rw [Complex.norm_natCast]; gcongr
    have hstep := Complex.norm_inv_Gamma_add_natCast_le hre m
    have heq : w + ((m + K₀ : ℕ) : ℂ) = w + (K₀ : ℂ) + (m : ℂ) := by push_cast; ring
    rw [heq]
    exact hstep.trans (div_le_div_of_nonneg_right
      (norm_inv_Gamma_le_of_norm_le (by positivity) hnorm) (Nat.cast_nonneg _))

private lemma tendstoUniformlyOn_tsum_of_dominated {S : Set ℂ} {f : ℕ → ℂ → ℕ → ℂ}
    {g : ℂ → ℕ → ℂ} {bound : ℕ → ℝ} (hbound : Summable bound)
    (hterm : ∀ k : ℕ, TendstoUniformlyOn (fun n w ↦ f n w k) (fun w ↦ g w k) atTop S)
    (hle : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S, ∀ k : ℕ, ‖f n w k‖ ≤ bound k) :
    TendstoUniformlyOn (fun n w ↦ ∑' k : ℕ, f n w k) (fun w ↦ ∑' k : ℕ, g w k) atTop S := by
  have hg_le : ∀ w ∈ S, ∀ k : ℕ, ‖g w k‖ ≤ bound k := by
    intro w hw k
    exact le_of_tendsto (tendsto_norm.comp ((hterm k).tendsto_at hw))
      (hle.mono fun n hn ↦ hn w hw k)
  have hg_sum : ∀ w ∈ S, Summable (fun k : ℕ ↦ g w k) := fun w hw ↦
    (hbound.of_norm_bounded (fun k ↦ (norm_norm (g w k)).symm ▸ hg_le w hw k)).of_norm
  have hf_sum : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S, Summable (fun k : ℕ ↦ f n w k) :=
    hle.mono fun n hn w hw ↦
      (hbound.of_norm_bounded (fun k ↦ (norm_norm (f n w k)).symm ▸ hn w hw k)).of_norm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∑' k : ℕ, bound (k + K) < ε / 4 := by
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, bound k) atTop (𝓝 (∑' k : ℕ, bound k)) :=
      hbound.hasSum.tendsto_sum_nat
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by positivity)
    refine ⟨K, ?_⟩
    have hsplit := hbound.sum_add_tsum_nat_add K
    have hK' := hK K le_rfl
    rw [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] at hK'
    have htail_eq : (∑' k : ℕ, bound k) - (∑ k ∈ range K, bound k) = ∑' k : ℕ, bound (k + K) := by
      linarith [hsplit]
    rw [htail_eq] at hK'
    exact (le_abs_self _).trans_lt hK'
  have hfin : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S, ∀ k ∈ range K,
      dist (g w k) (f n w k) < ε / (4 * (K + 1)) := by
    have hall : ∀ k ∈ range K, ∀ᶠ n : ℕ in atTop, ∀ w ∈ S,
        dist (g w k) (f n w k) < ε / (4 * (K + 1)) := fun k _ ↦
      Metric.tendstoUniformlyOn_iff.mp (hterm k) (ε / (4 * (K + 1))) (by positivity)
    rw [← eventually_all_finset] at hall
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall
    exact eventually_atTop.mpr ⟨N, fun n hn w hw k hk ↦ hN n hn k hk w hw⟩
  filter_upwards [hle, hf_sum, hfin] with n hn_le hn_sum hn_fin w hw
  rw [dist_eq_norm, norm_sub_rev]
  have hsub_sum : Summable (fun k : ℕ ↦ f n w k - g w k) := (hn_sum w hw).sub (hg_sum w hw)
  rw [← (hn_sum w hw).tsum_sub (hg_sum w hw), ← hsub_sum.sum_add_tsum_nat_add K]
  have hhead : ‖∑ k ∈ range K, (f n w k - g w k)‖ ≤ ε / 4 := by
    calc ‖∑ k ∈ range K, (f n w k - g w k)‖
        ≤ ∑ k ∈ range K, ‖f n w k - g w k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range K, ε / (4 * ((K : ℝ) + 1)) := by
          refine sum_le_sum fun k hk ↦ ?_
          rw [← dist_eq_norm, dist_comm]
          exact (hn_fin w hw k hk).le
      _ = (K : ℝ) * (ε / (4 * ((K : ℝ) + 1))) := by simp
      _ ≤ ε / 4 := by
          have hK1 : (0 : ℝ) < 4 * ((K : ℝ) + 1) := by positivity
          rw [← mul_div_assoc, div_le_div_iff₀ hK1 (by norm_num)]
          nlinarith
  have htail_sum : Summable (fun k : ℕ ↦ 2 * bound (k + K)) :=
    ((summable_nat_add_iff K).mpr hbound).mul_left 2
  have htail : ‖∑' k : ℕ, (f n w (k + K) - g w (k + K))‖ ≤ ε / 2 := by
    calc ‖∑' k : ℕ, (f n w (k + K) - g w (k + K))‖
        ≤ ∑' k : ℕ, ‖f n w (k + K) - g w (k + K)‖ :=
          norm_tsum_le_tsum_norm (hsub_sum.comp_injective (add_left_injective K)).norm
      _ ≤ ∑' k : ℕ, 2 * bound (k + K) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_)
            (hsub_sum.comp_injective (add_left_injective K)).norm htail_sum
          calc ‖f n w (k + K) - g w (k + K)‖
              ≤ ‖f n w (k + K)‖ + ‖g w (k + K)‖ := norm_sub_le _ _
            _ ≤ bound (k + K) + bound (k + K) := add_le_add (hn_le w hw _) (hg_le w hw _)
            _ = 2 * bound (k + K) := by ring
      _ = 2 * ∑' k : ℕ, bound (k + K) := tsum_mul_left
      _ ≤ 2 * (ε / 4) := by gcongr
      _ = ε / 2 := by ring
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ f a)
    rw [mul_one] at hmul
    exact h1.trans hmul

private lemma tendstoUniformlyOn_ordinaryHypergeometric_sub_large_param
    (S : Set ℂ) (a b e : ℂ → ℂ) (z : ℂ) (hz : ‖z‖ < 1) (A B E δ : ℝ) (hδ : 0 < δ)
    (ha : ∀ w ∈ S, ‖a w‖ ≤ A) (hb : ∀ w ∈ S, ‖b w‖ ≤ B) (he_bd : ∀ w ∈ S, ‖e w‖ ≤ E)
    (he_sep : ∀ w ∈ S, ∀ r : ℤ, δ ≤ ‖e w + (r : ℂ)‖) :
    TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) ↦ ordinaryHypergeometric (a w - n) (b w) (e w - n) z)
      (fun w ↦ (1 - z) ^ (-b w)) atTop S := by
  let A' : ℝ := max A 0
  let B' : ℝ := max B 0
  let E' : ℝ := max E 0
  have hA'0 : 0 ≤ A' := le_max_right _ _
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hE'0 : 0 ≤ E' := le_max_right _ _
  have ha' : ∀ w ∈ S, ‖a w‖ ≤ A' := fun w hw ↦ (ha w hw).trans (le_max_left _ _)
  have hb' : ∀ w ∈ S, ‖b w‖ ≤ B' := fun w hw ↦ (hb w hw).trans (le_max_left _ _)
  have he' : ∀ w ∈ S, ‖e w‖ ≤ E' := fun w hw ↦ (he_bd w hw).trans (le_max_left _ _)
  let r₀ : ℝ := (‖z‖ + 1) / 2
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hzr₀ : ‖z‖ < r₀ := by dsimp [r₀]; linarith
  let η : ℝ := if z = 0 then 1 else (r₀ - ‖z‖) / ‖z‖
  have hη_pos : 0 < η := by
    dsimp [η]; split_ifs with hz0
    · norm_num
    · exact div_pos (by linarith) (norm_pos_iff.mpr hz0)
  have hηz_le : (1 + η) * ‖z‖ ≤ r₀ := by
    dsimp [η]; split_ifs with hz0
    · rw [hz0, norm_zero, mul_zero]; positivity
    · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      field_simp [hzn]; linarith
  have hηz_lt : ‖(1 + η) * ‖z‖‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hηz_le.trans_lt hr₀_lt
  let N₀ : ℕ := Nat.ceil ((A' + (1 + η) * E') / η + 1)
  have hN₀_pos : 0 < N₀ := Nat.ceil_pos.mpr (by positivity)
  let S₀ : Finset ℤ := Finset.Ioo (-(N₀ : ℤ)) (N₀ : ℤ)
  let C₀ : ℝ := max 1 ((A' + (N₀ : ℝ)) / δ)
  have hC₀_ge : 1 ≤ C₀ := le_max_left _ _
  let bound : ℕ → ℝ := fun k ↦
    C₀ ^ S₀.card * (ordinaryHypergeometricCoefficient B' (1 : ℝ) (1 : ℝ) k *
      ((1 + η) * ‖z‖) ^ k)
  have hbound_sum : Summable bound :=
    ((hasSum_ordinaryHypergeometric B' (1 : ℝ) (1 : ℝ) hηz_lt).summable).mul_left
      (C₀ ^ S₀.card)
  have hsum_eq : ∀ (n : ℕ) (w : ℂ), ordinaryHypergeometric (a w - n) (b w) (e w - n) z =
      ∑' k : ℕ, ordinaryHypergeometricCoefficient (a w - n) (b w) (e w - n) k * z ^ k :=
    fun n w ↦ (hasSum_ordinaryHypergeometric (a w - n) (b w) (e w - n) hz).tsum_eq.symm
  have hlim_eq : ∀ w : ℂ, (1 - z) ^ (-b w) =
      ∑' k : ℕ, (ascPochhammer ℂ k).eval (b w) / (k ! : ℂ) * z ^ k :=
    fun w ↦ (Complex.hasSum_one_sub_cpow_neg (b w) hz).tsum_eq.symm
  simp_rw [hsum_eq, hlim_eq]
  refine tendstoUniformlyOn_tsum_of_dominated hbound_sum ?_ ?_
  · intro k
    have hrew : ∀ (n : ℕ) (w : ℂ),
        (ascPochhammer ℂ k).eval (a w - n) / (ascPochhammer ℂ k).eval (e w - n) =
          ∏ j ∈ range k, ((a w - (n : ℂ) + (j : ℂ)) / (e w - (n : ℂ) + (j : ℂ))) := by
      intro n w
      induction k with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, prod_range_succ, ih]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let M_b : ℝ := (ascPochhammer ℝ k).eval B' / (k ! : ℝ) * ‖z‖ ^ k + 1
    have hMb_pos : 0 < M_b :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (div_nonneg (ascPochhammer_eval_nonneg hB'0 k) (Nat.cast_nonneg _))
          (pow_nonneg (norm_nonneg _) _))
        zero_lt_one
    let N₁ : ℕ := Nat.ceil (E' + (k : ℝ) + 2)
    have htend_err : Tendsto (fun n : ℕ ↦
        ((1 + (A' + E') / ((n : ℝ) - (E' + (k : ℝ)))) ^ k - 1) * M_b) atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ (A' + E') / ((n : ℝ) - (E' + (k : ℝ)))) atTop (𝓝 0) := by
        have hsub_top : Tendsto (fun n : ℕ ↦ (n : ℝ) - (E' + (k : ℝ))) atTop atTop := by
          simpa only [sub_eq_add_neg] using
            tendsto_atTop_add_const_right atTop (-(E' + (k : ℝ))) tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hsub_top
      have hpow0 : Tendsto (fun n : ℕ ↦
          (1 + (A' + E') / ((n : ℝ) - (E' + (k : ℝ)))) ^ k - 1) atTop
          (𝓝 (((1 : ℝ) + 0) ^ k - 1)) :=
        ((tendsto_const_nhds.add hdiv0).pow k).sub_const 1
      rw [add_zero, one_pow, sub_self] at hpow0
      have herr := hpow0.mul_const M_b
      rwa [zero_mul] at herr
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend_err ε hε
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn w hw ↦ ?_⟩
    have hn1 : E' + (k : ℝ) + 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn.trans' (le_max_left _ _)))
    have hn2 := hN₂ n (hn.trans' (le_max_right _ _))
    rw [dist_zero_right, Real.norm_of_nonneg (by
      have hden_pos : 0 < (n : ℝ) - (E' + (k : ℝ)) := by linarith
      have hbase : 1 ≤ 1 + (A' + E') / ((n : ℝ) - (E' + (k : ℝ))) :=
        le_add_of_nonneg_right (div_nonneg (by positivity) hden_pos.le)
      exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hbase)) hMb_pos.le)] at hn2
    let δₙ : ℝ := (A' + E') / ((n : ℝ) - (E' + (k : ℝ)))
    have hδₙ_nn : 0 ≤ δₙ := div_nonneg (by positivity) (by linarith)
    have hprod_diff : ‖(ascPochhammer ℂ k).eval (a w - n) / (ascPochhammer ℂ k).eval (e w - n) -
        1‖ ≤ (1 + δₙ) ^ k - 1 := by
      rw [hrew n w]
      refine norm_prod_sub_one_le hδₙ_nn fun j hj ↦ ?_
      have hjk : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (mem_range.mp hj)
      have hden_ge : (n : ℝ) - (E' + (k : ℝ)) ≤ ‖e w - (n : ℂ) + (j : ℂ)‖ := by
        have htri : ‖((n : ℂ) - (j : ℂ))‖ - ‖e w‖ ≤ ‖e w - (n : ℂ) + (j : ℂ)‖ := by
          have h1 := norm_sub_norm_le ((n : ℂ) - (j : ℂ)) (e w)
          have heq : ((n : ℂ) - (j : ℂ)) - e w = -(e w - (n : ℂ) + (j : ℂ)) := by ring
          rwa [heq, norm_neg] at h1
        have hnj : ‖((n : ℂ) - (j : ℂ))‖ = (n : ℝ) - (j : ℝ) := by
          have hjn : j ≤ n := by
            have : (j : ℝ) ≤ (n : ℝ) := by linarith
            exact Nat.cast_le.mp this
          rw [← Nat.cast_sub hjn, Complex.norm_natCast, Nat.cast_sub hjn]
        rw [hnj] at htri
        linarith [he' w hw]
      have hden_pos : 0 < (n : ℝ) - (E' + (k : ℝ)) := by linarith
      have hne : e w - (n : ℂ) + (j : ℂ) ≠ 0 :=
        norm_pos_iff.mp (hden_pos.trans_le hden_ge)
      rw [show (a w - (n : ℂ) + (j : ℂ)) / (e w - (n : ℂ) + (j : ℂ)) - 1 =
          (a w - e w) / (e w - (n : ℂ) + (j : ℂ)) by field_simp [hne]; ring, norm_div]
      have hnum_le : ‖a w - e w‖ ≤ A' + E' :=
        (norm_sub_le _ _).trans (add_le_add (ha' w hw) (he' w hw))
      exact div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    have hcoeff_b : ‖(ascPochhammer ℂ k).eval (b w) / (k ! : ℂ) * z ^ k‖ ≤ M_b := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have := norm_ascPochhammer_eval_le_of_le (hb' w hw) k
      have hle : ‖(ascPochhammer ℂ k).eval (b w)‖ / (k ! : ℝ) * ‖z‖ ^ k ≤
          (ascPochhammer ℝ k).eval B' / (k ! : ℝ) * ‖z‖ ^ k := by gcongr
      linarith
    rw [dist_eq_norm, norm_sub_rev]
    have hterm_eq : ordinaryHypergeometricCoefficient (a w - n) (b w) (e w - n) k * z ^ k -
        (ascPochhammer ℂ k).eval (b w) / (k ! : ℂ) * z ^ k =
        ((ascPochhammer ℂ k).eval (a w - n) / (ascPochhammer ℂ k).eval (e w - n) - 1) *
          ((ascPochhammer ℂ k).eval (b w) / (k ! : ℂ) * z ^ k) := by
      rw [ordinaryHypergeometricCoefficient]; ring
    rw [hterm_eq, norm_mul]
    exact (mul_le_mul hprod_diff hcoeff_b (norm_nonneg _)
      (sub_nonneg.mpr (one_le_pow₀ (by linarith)))).trans_lt hn2
  · refine Eventually.of_forall fun n w hw k ↦ ?_
    let f_ratio : ℤ → ℝ := fun m ↦ ‖a w + (m : ℂ)‖ / ‖e w + (m : ℂ)‖
    have hratio_le : ∀ m : ℤ, f_ratio m ≤ if m ∈ S₀ then C₀ else 1 + η := by
      intro m
      split_ifs with hm
      · refine le_trans ?_ (le_max_right 1 _)
        have hm_abs : |(m : ℝ)| ≤ (N₀ : ℝ) := by
          rw [Finset.mem_Ioo] at hm
          exact_mod_cast (abs_lt.mpr hm).le
        have hnum : ‖a w + (m : ℂ)‖ ≤ A' + (N₀ : ℝ) := by
          calc ‖a w + (m : ℂ)‖ ≤ ‖a w‖ + ‖(m : ℂ)‖ := norm_add_le _ _
            _ ≤ A' + (N₀ : ℝ) := by rw [Complex.norm_intCast]; exact add_le_add (ha' w hw) hm_abs
        exact div_le_div₀ (by positivity) hnum hδ (he_sep w hw m)
      · have hm_ge : (N₀ : ℝ) ≤ |(m : ℝ)| := by
          rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hm
          have h1 : (N₀ : ℤ) ≤ |m| := le_abs.mpr (hm.symm.imp id fun h ↦ by omega)
          exact_mod_cast h1
        have hN₀_ge : (A' + (1 + η) * E') / η + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
        have hE'_le : E' ≤ (A' + (1 + η) * E') / η := by rw [le_div_iff₀ hη_pos]; nlinarith
        have hden_pos : 0 < |(m : ℝ)| - E' := by linarith
        have htri : |(m : ℝ)| - E' ≤ ‖e w + (m : ℂ)‖ := by
          have h1 := norm_sub_norm_le (m : ℂ) (-e w)
          have heq : (m : ℂ) - -e w = e w + (m : ℂ) := by ring
          rw [norm_neg, heq, Complex.norm_intCast] at h1
          linarith [he' w hw]
        have hnum : ‖a w + (m : ℂ)‖ ≤ |(m : ℝ)| + A' := by
          calc ‖a w + (m : ℂ)‖ ≤ ‖a w‖ + ‖(m : ℂ)‖ := norm_add_le _ _
            _ ≤ A' + |(m : ℝ)| := by rw [Complex.norm_intCast]; linarith [ha' w hw]
            _ = |(m : ℝ)| + A' := add_comm _ _
        have hpos_ew : 0 < ‖e w + (m : ℂ)‖ := hden_pos.trans_le htri
        dsimp only [f_ratio]
        rw [div_le_iff₀ hpos_ew]
        have h1 : (1 + η) * (|(m : ℝ)| - E') ≤ (1 + η) * ‖e w + (m : ℂ)‖ :=
          mul_le_mul_of_nonneg_left htri (by positivity)
        have h2 : |(m : ℝ)| + A' ≤ (1 + η) * (|(m : ℝ)| - E') := by
          have hmul_η : A' + (1 + η) * E' ≤ η * |(m : ℝ)| := by
            have := (div_le_iff₀ hη_pos).mp (by linarith : (A' + (1 + η) * E') / η ≤ |(m : ℝ)|)
            linarith
          linarith
        exact hnum.trans (h2.trans h1)
    have hpoch_prod : ‖(ascPochhammer ℂ k).eval (a w - n) / (ascPochhammer ℂ k).eval (e w - n)‖ =
        ∏ j ∈ range k, f_ratio ((j : ℤ) - n) := by
      clear hratio_le
      induction k with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul,
          prod_range_succ, ih, norm_div]
        dsimp only [f_ratio]
        have h1 : a w - (n : ℂ) + (m : ℂ) = a w + (((m : ℤ) - n : ℤ) : ℂ) := by push_cast; ring
        have h2 : e w - (n : ℂ) + (m : ℂ) = e w + (((m : ℤ) - n : ℤ) : ℂ) := by push_cast; ring
        rw [h1, h2]
    have hprod_le : ∏ j ∈ range k, f_ratio ((j : ℤ) - n) ≤ C₀ ^ S₀.card * (1 + η) ^ k := by
      classical
      let p : ℕ → Prop := fun j ↦ ((j : ℤ) - n) ∈ S₀
      rw [← Finset.prod_filter_mul_prod_filter_not (range k) p]
      have h1 : ∏ j ∈ (range k).filter p, f_ratio ((j : ℤ) - n) ≤ C₀ ^ S₀.card := by
        calc ∏ j ∈ (range k).filter p, f_ratio ((j : ℤ) - n)
            ≤ ∏ _j ∈ (range k).filter p, C₀ := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp only [f_ratio]; positivity)
                fun j hj ↦ ?_
              have hpj := (Finset.mem_filter.mp hj).2
              simpa [p, hpj] using hratio_le ((j : ℤ) - n)
          _ = C₀ ^ ((range k).filter p).card := by simp only [Finset.prod_const]
          _ ≤ C₀ ^ S₀.card := by
              refine pow_le_pow_right₀ hC₀_ge ?_
              refine Finset.card_le_card_of_injOn (fun j ↦ (j : ℤ) - n)
                (fun j hj ↦ (Finset.mem_filter.mp hj).2) fun i _ j _ hij ↦ ?_
              exact Nat.cast_injective (by linear_combination hij)
      have h2 : ∏ j ∈ (range k).filter (fun j ↦ ¬ p j), f_ratio ((j : ℤ) - n) ≤ (1 + η) ^ k := by
        calc ∏ j ∈ (range k).filter (fun j ↦ ¬ p j), f_ratio ((j : ℤ) - n)
            ≤ ∏ _j ∈ (range k).filter (fun j ↦ ¬ p j), (1 + η) := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp only [f_ratio]; positivity)
                fun j hj ↦ ?_
              have hpj := (Finset.mem_filter.mp hj).2
              simpa [p, hpj] using hratio_le ((j : ℤ) - n)
          _ = (1 + η) ^ ((range k).filter (fun j ↦ ¬ p j)).card := by simp only [Finset.prod_const]
          _ ≤ (1 + η) ^ k := by
              refine pow_le_pow_right₀ (by linarith) ?_
              simpa using Finset.card_filter_le (range k) (fun j ↦ ¬ p j)
      exact mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ ↦ by dsimp only [f_ratio]; positivity)
        (by positivity)
    dsimp only [bound]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    rw [show ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (a w - n) *
          (ascPochhammer ℂ k).eval (b w) * ((ascPochhammer ℂ k).eval (e w - n))⁻¹) * z ^ k =
        ((ascPochhammer ℂ k).eval (a w - n) / (ascPochhammer ℂ k).eval (e w - n)) *
          ((ascPochhammer ℂ k).eval (b w) / (k ! : ℂ)) * z ^ k by ring,
      norm_mul, norm_mul, hpoch_prod, norm_div, norm_pow, Complex.norm_natCast, mul_pow]
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc (∏ j ∈ range k, f_ratio ((j : ℤ) - n)) *
          (‖(ascPochhammer ℂ k).eval (b w)‖ / (k ! : ℝ)) * ‖z‖ ^ k
        ≤ (C₀ ^ S₀.card * (1 + η) ^ k) * ((ascPochhammer ℝ k).eval B' / (k ! : ℝ)) * ‖z‖ ^ k := by
          gcongr
          exact norm_ascPochhammer_eval_le_of_le (hb' w hw) k
      _ = C₀ ^ S₀.card * (((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval B' * (k ! : ℝ) *
            (k ! : ℝ)⁻¹) * ((1 + η) ^ k * ‖z‖ ^ k)) := by
          field_simp [hfac_ne]

/-! ### Section 3: Theorem 4.1 (`(4.9)-(4.10)`, `main.tex:624-639`), Regularized Form,
  and Erratum -/

section Theorem41

private lemma tendsto_assocMeixner_mehlerHeine_of_forall_int_ne (β : ℂ) {c : ℂ} (hc0 : c ≠ 0)
    (hc1 : ‖c‖ < 1) (γ x : ℂ) (hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ c ^ n / Complex.Gamma (n + γ - x) * (assocMeixner β c γ n).eval x)
      atTop
      (𝓝 ((1 - c) ^ (-β - x) * Complex.regularizedHGFun {γ, 1 - β - x} {γ - x} c)) := by
  have hγx_nat : ∀ k : ℕ, (γ - x) + (k : ℂ) ≠ 0 := fun k h0 ↦
    hγx (-(k : ℤ)) (by push_cast; linear_combination h0)
  have hgx_ne : Complex.Gamma (γ - x) ≠ 0 :=
    Complex.Gamma_ne_zero (fun k h0 ↦ hγx_nat k (by linear_combination h0))
  have hrew : ∀ n : ℕ,
      c ^ n / Complex.Gamma (n + γ - x) * (assocMeixner β c γ n).eval x =
        (Complex.Gamma (γ - x))⁻¹ *
          (c ^ n / (ascPochhammer ℂ n).eval (γ - x) * (assocMeixner β c γ n).eval x) := by
    intro n
    have hgam : Complex.Gamma (n + γ - x) =
        (ascPochhammer ℂ n).eval (γ - x) * Complex.Gamma (γ - x) := by
      have := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (γ - x)
        (fun k h0 ↦ hγx_nat k (by linear_combination h0))
      rw [div_eq_iff hgx_ne, add_comm, ← add_sub_assoc] at this
      exact this
    rw [hgam]; ring
  simp_rw [hrew]
  have hreg : (Complex.Gamma (γ - x))⁻¹ *
      ((1 - c) ^ (-β - x) * ordinaryHypergeometric γ (1 - β - x) (γ - x) c) =
      (1 - c) ^ (-β - x) * Complex.regularizedHGFun {γ, 1 - β - x} {γ - x} c := by
    have hdiv := Complex.ordinaryHypergeometric_div_Gamma_eq (a := γ) (b := 1 - β - x)
      (c := γ - x) (z := c) (fun k h0 ↦ hγx_nat k (by linear_combination h0))
    rw [Complex.regularizedGaussHGFun, Complex.regularizedGaussHGFunSeries,
      ← Complex.regularizedHGFun] at hdiv
    calc (Complex.Gamma (γ - x))⁻¹ *
          ((1 - c) ^ (-β - x) * ordinaryHypergeometric γ (1 - β - x) (γ - x) c)
        = (1 - c) ^ (-β - x) *
            (ordinaryHypergeometric γ (1 - β - x) (γ - x) c / Complex.Gamma (γ - x)) := by ring
      _ = (1 - c) ^ (-β - x) * Complex.regularizedHGFun {γ, 1 - β - x} {γ - x} c := by
          rw [hdiv]
  rw [← hreg]
  exact tendsto_const_nhds.mul (tendsto_assocMeixner_scaled_asymptotic β hc0 hc1 γ x hγx)

private lemma norm_ordinaryHypergeometric_le_of_sep (a b e z : ℂ) (hz : ‖z‖ < 1)
    (A B δ : ℝ) (hδ : 0 < δ) (K₁ : ℕ) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (he_sep : ∀ j : ℕ, δ ≤ ‖e + (j : ℂ)‖)
    (he_large : ∀ j : ℕ, K₁ ≤ j → 1 + ((j - K₁ : ℕ) : ℝ) ≤ ‖e + (j : ℂ)‖) :
    ‖ordinaryHypergeometric a b e z‖ ≤
      (max 1 ((max A 0 + (K₁ : ℝ)) / δ)) ^ K₁ *
        ordinaryHypergeometric (1 + max A 0 + (K₁ : ℝ)) (max B 0) (1 : ℝ) ‖z‖ := by
  let A' : ℝ := max A 0
  let B' : ℝ := max B 0
  have hA'0 : 0 ≤ A' := le_max_right _ _
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have ha' : ‖a‖ ≤ A' := ha.trans (le_max_left _ _)
  have hb' : ‖b‖ ≤ B' := hb.trans (le_max_left _ _)
  let Q : ℝ := max 1 ((A' + (K₁ : ℝ)) / δ)
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hnz : ‖‖z‖‖ < 1 := by rw [Real.norm_of_nonneg (norm_nonneg z)]; exact hz
  have hsum_z := (hasSum_ordinaryHypergeometric a b e hz).summable
  have hsum_M := (hasSum_ordinaryHypergeometric (1 + A' + (K₁ : ℝ)) B' (1 : ℝ) hnz).summable
  rw [(hasSum_ordinaryHypergeometric a b e hz).tsum_eq.symm,
    (hasSum_ordinaryHypergeometric (1 + A' + (K₁ : ℝ)) B' (1 : ℝ) hnz).tsum_eq.symm,
    ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hsum_z.norm).trans
    (Summable.tsum_le_tsum (fun k ↦ ?_) hsum_z.norm (hsum_M.mul_left (Q ^ K₁)))
  have hpoch_le : ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval e‖ ≤
      Q ^ K₁ * ((ascPochhammer ℝ k).eval (1 + A' + (K₁ : ℝ)) / (k ! : ℝ)) := by
    let f : ℕ → ℝ := fun j ↦ ‖a + (j : ℂ)‖ / ‖e + (j : ℂ)‖
    have hprod_eq : ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval e‖ =
        ∏ j ∈ range k, f j := by
      clear hsum_z hsum_M
      induction k with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul,
          prod_range_succ, ih, norm_div]
    have hrhs_eq : (ascPochhammer ℝ k).eval (1 + A' + (K₁ : ℝ)) / (k ! : ℝ) =
        ∏ j ∈ range k, ((1 + A' + (K₁ : ℝ) + (j : ℝ)) / (1 + (j : ℝ))) := by
      clear hsum_z hsum_M hprod_eq
      induction k with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
          mul_comm ((m + 1 : ℕ) : ℝ) (m ! : ℝ), mul_div_mul_comm, prod_range_succ, ih]
        congr 1; push_cast; ring
    rw [hprod_eq, hrhs_eq]
    let m₀ : ℕ := min k K₁
    have hm₀_k : m₀ ≤ k := min_le_left k K₁
    have hm₀_K : m₀ ≤ K₁ := min_le_right k K₁
    have hk_eq : k = m₀ + (k - m₀) := (Nat.add_sub_of_le hm₀_k).symm
    conv_lhs => rw [hk_eq, Finset.prod_range_add]
    have hhead : ∏ j ∈ range m₀, f j ≤ Q ^ K₁ := by
      calc ∏ j ∈ range m₀, f j
          ≤ ∏ _j ∈ range m₀, Q := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp only [f]; positivity) fun j hj ↦ ?_
            have hjK : j < K₁ := (mem_range.mp hj).trans_le hm₀_K
            refine le_trans ?_ (le_max_right 1 _)
            have hnum : ‖a + (j : ℂ)‖ ≤ A' + (K₁ : ℝ) := by
              have hjK' : (j : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hjK.le
              calc ‖a + (j : ℂ)‖ ≤ ‖a‖ + ‖(j : ℂ)‖ := norm_add_le _ _
                _ ≤ A' + (K₁ : ℝ) := by rw [Complex.norm_natCast]; linarith [ha']
            exact div_le_div₀ (by positivity) hnum hδ (he_sep j)
        _ = Q ^ m₀ := by simp only [Finset.prod_const, Finset.card_range]
        _ ≤ Q ^ K₁ := pow_le_pow_right₀ hQ1 hm₀_K
    have htail : ∏ i ∈ range (k - m₀), f (m₀ + i) ≤
        ∏ j ∈ range k, ((1 + A' + (K₁ : ℝ) + (j : ℝ)) / (1 + (j : ℝ))) := by
      have h1 : ∏ i ∈ range (k - m₀), f (m₀ + i) ≤
          ∏ i ∈ range (k - m₀), ((1 + A' + (K₁ : ℝ) + (i : ℝ)) / (1 + (i : ℝ))) := by
        by_cases hk_le : k ≤ K₁
        · have hsub0 : k - m₀ = 0 := by omega
          simp [hsub0]
        · push Not at hk_le
          have hm₀_eq : m₀ = K₁ := min_eq_right hk_le.le
          refine Finset.prod_le_prod₀ (fun i _ ↦ by dsimp only [f]; positivity) fun i _ ↦ ?_
          have hge : K₁ ≤ m₀ + i := by omega
          have hden : 1 + (i : ℝ) ≤ ‖e + ((m₀ + i : ℕ) : ℂ)‖ := by
            have := he_large (m₀ + i) hge
            rwa [show m₀ + i - K₁ = i by omega] at this
          have hnum : ‖a + ((m₀ + i : ℕ) : ℂ)‖ ≤ A' + (K₁ : ℝ) + (i : ℝ) := by
            calc ‖a + ((m₀ + i : ℕ) : ℂ)‖ ≤ ‖a‖ + ‖((m₀ + i : ℕ) : ℂ)‖ := norm_add_le _ _
              _ ≤ A' + (K₁ : ℝ) + (i : ℝ) := by
                  rw [Complex.norm_natCast, hm₀_eq, Nat.cast_add]; linarith
          have hpos : (0 : ℝ) < 1 + (i : ℝ) := by positivity
          refine (div_le_div₀ (by positivity) hnum hpos hden).trans ?_
          rw [div_le_div_iff₀ hpos hpos]; nlinarith
      have h2 : ∏ i ∈ range (k - m₀), ((1 + A' + (K₁ : ℝ) + (i : ℝ)) / (1 + (i : ℝ))) ≤
          ∏ j ∈ range k, ((1 + A' + (K₁ : ℝ) + (j : ℝ)) / (1 + (j : ℝ))) := by
        have hk_eq' : k = (k - m₀) + m₀ := (Nat.sub_add_cancel hm₀_k).symm
        conv_rhs => rw [hk_eq', Finset.prod_range_add]
        have h1le : 1 ≤ ∏ i ∈ range m₀,
            ((1 + A' + (K₁ : ℝ) + ((k - m₀ + i : ℕ) : ℝ)) /
              (1 + ((k - m₀ + i : ℕ) : ℝ))) :=
          one_le_prod_real _ _ fun i _ ↦ by
            rw [one_le_div (by positivity)]; linarith
        have hmul := mul_le_mul_of_nonneg_left h1le
          (Finset.prod_nonneg fun i _ ↦ by positivity :
            0 ≤ ∏ i ∈ range (k - m₀), ((1 + A' + (K₁ : ℝ) + (i : ℝ)) / (1 + (i : ℝ))))
        rwa [mul_one] at hmul
      exact h1.trans h2
    exact mul_le_mul hhead htail (Finset.prod_nonneg fun i _ ↦ by dsimp only [f]; positivity)
      (by positivity)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  rw [show ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        ((ascPochhammer ℂ k).eval e)⁻¹) * z ^ k =
      ((ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval e) *
        ((ascPochhammer ℂ k).eval b / (k ! : ℂ)) * z ^ k by ring,
    norm_mul, norm_mul, norm_pow]
  have h1 : ‖(ascPochhammer ℂ k).eval b / (k ! : ℂ)‖ ≤
      (ascPochhammer ℝ k).eval B' / (k ! : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    gcongr
    exact norm_ascPochhammer_eval_le_of_le hb' k
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpos_rhs :
      0 ≤ Q ^ K₁ * ((ascPochhammer ℝ k).eval (1 + A' + (K₁ : ℝ)) / (k ! : ℝ)) :=
    mul_nonneg (by positivity) (div_nonneg (ascPochhammer_eval_nonneg (by positivity) k)
      (Nat.cast_nonneg _))
  calc ‖(ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval e‖ *
        ‖(ascPochhammer ℂ k).eval b / (k ! : ℂ)‖ * ‖z‖ ^ k
      ≤ (Q ^ K₁ * ((ascPochhammer ℝ k).eval (1 + A' + (K₁ : ℝ)) / (k ! : ℝ))) *
          ((ascPochhammer ℝ k).eval B' / (k ! : ℝ)) * ‖z‖ ^ k := by
        gcongr
    _ = Q ^ K₁ * (((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 + A' + (K₁ : ℝ)) *
          (ascPochhammer ℝ k).eval B' * (k ! : ℝ)⁻¹) * ‖z‖ ^ k) := by
        field_simp [hfac_ne]

private lemma hasSum_regularizedHGFun (a b : Multiset ℂ) {z : ℂ}
    (hz : z ∈ Metric.eball 0 (Complex.regularizedHGFunSeries a b).radius) :
    HasSum (fun k : ℕ ↦ z ^ k * Complex.regularizedHGFunCoeff a b k)
      (Complex.regularizedHGFun a b z) := by
  rw [Complex.regularizedHGFun]
  refine ((Complex.regularizedHGFunSeries a b).hasSum hz).congr_fun fun k ↦ ?_
  rw [Complex.regularizedHGFunSeries]
  simp [smul_eq_mul]

private lemma regularizedHGFun_assocMeixner_ball_bound (β γ x : ℂ) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧
      (∀ w ∈ Metric.ball x 1, ∀ k : ℕ,
        ‖(c : ℂ) ^ k * Complex.regularizedHGFunCoeff {γ, 1 - β - w} {γ - w} k‖ ≤ u k) ∧
      DifferentiableOn ℂ (fun w ↦ Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c)
        (Metric.ball x 1) := by
  let W : ℝ := ‖γ‖ + ‖x‖ + 1
  let K₀ : ℕ := Nat.ceil (W + 1)
  let CΓ : ℝ := Real.exp (2 * (W + K₀) * Real.log (1 + (W + K₀)) + 10 * (W + K₀))
  let R₁ : ℕ := Nat.ceil ‖γ‖
  let R₂ : ℕ := Nat.ceil (1 + ‖β‖ + ‖x‖ + 1)
  let u : ℕ → ℝ := fun k ↦ CΓ * ((k + 1 : ℕ) : ℝ) ^ (K₀ + R₁ + R₂) * c ^ k
  have hc_norm : ‖c‖ < 1 := by rw [Real.norm_of_nonneg hc0.le]; exact hc1
  have hsum_u : Summable u := by
    have hsum := summable_pow_mul_geometric_of_norm_lt_one (K₀ + R₁ + R₂) hc_norm
    have hshift := (summable_nat_add_iff 1).mpr hsum
    refine (hshift.mul_left (CΓ * c⁻¹)).congr fun k ↦ ?_
    dsimp only [u]; rw [pow_succ]; field_simp [hc0.ne']
  have hle : ∀ w ∈ Metric.ball x 1, ∀ k : ℕ,
      ‖(c : ℂ) ^ k * Complex.regularizedHGFunCoeff {γ, 1 - β - w} {γ - w} k‖ ≤ u k := by
    intro w hw k
    have hw_norm : ‖w‖ ≤ ‖x‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      calc ‖w‖ = ‖x + (w - x)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖w - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by linarith
    have hgw_norm : ‖γ - w‖ ≤ W := (norm_sub_le _ _).trans (by dsimp [W]; linarith)
    have hgam := norm_inv_Gamma_add_nat_le_of_norm_le (by positivity : 0 ≤ W) hgw_norm k
    dsimp only at hgam
    have hp1 := norm_ascPochhammer_le_factorial_mul_pow γ k
    have h1bw : ‖1 - β - w‖ ≤ 1 + ‖β‖ + ‖x‖ + 1 := by
      calc ‖1 - β - w‖ ≤ ‖(1 : ℂ) - β‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖β‖) + (‖x‖ + 1) := add_le_add (norm_sub_le _ _) hw_norm
        _ = 1 + ‖β‖ + ‖x‖ + 1 := by rw [norm_one]; ring
    have hp2 : ‖(ascPochhammer ℂ k).eval (1 - β - w)‖ ≤
        (k ! : ℝ) * ((k + 1 : ℕ) : ℝ) ^ R₂ := by
      refine (norm_ascPochhammer_le_factorial_mul_pow (1 - β - w) k).trans ?_
      have hR2 : Nat.ceil ‖1 - β - w‖ ≤ R₂ := Nat.ceil_mono h1bw
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 hR2) (Nat.cast_nonneg _)
    have hfac := factorial_div_factorial_sub_le k K₀
    have hcoeff_eq : Complex.regularizedHGFunCoeff {γ, 1 - β - w} {γ - w} k =
        (ascPochhammer ℂ k).eval γ * (ascPochhammer ℂ k).eval (1 - β - w) /
          (k ! : ℂ) * (Complex.Gamma (γ - w + k))⁻¹ := by
      simp only [Complex.regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
      ring
    rw [hcoeff_eq, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc0.le, Complex.norm_natCast]
    have hCΓ_nn : 0 ≤ CΓ := Real.exp_pos _ |>.le
    calc c ^ k * (‖(ascPochhammer ℂ k).eval γ‖ * ‖(ascPochhammer ℂ k).eval (1 - β - w)‖ /
          (k ! : ℝ) * ‖(Complex.Gamma (γ - w + k))⁻¹‖)
        ≤ c ^ k * (((k ! : ℝ) * ((k + 1 : ℕ) : ℝ) ^ R₁) *
            ((k ! : ℝ) * ((k + 1 : ℕ) : ℝ) ^ R₂) / (k ! : ℝ) * (CΓ / ((k - K₀)! : ℝ))) := by
          gcongr
      _ = CΓ * ((k ! : ℝ) / ((k - K₀)! : ℝ)) *
            (((k + 1 : ℕ) : ℝ) ^ R₁ * ((k + 1 : ℕ) : ℝ) ^ R₂) * c ^ k := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      _ ≤ CΓ * ((k + 1 : ℕ) : ℝ) ^ K₀ * ((k + 1 : ℕ) : ℝ) ^ (R₁ + R₂) * c ^ k := by
          rw [← pow_add]
          gcongr
      _ = u k := by dsimp only [u]; rw [mul_assoc CΓ, ← pow_add, ← add_assoc]
  have hdiff : DifferentiableOn ℂ
      (fun w ↦ Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c) (Metric.ball x 1) := by
    have htsum : ∀ w ∈ Metric.ball x 1,
        Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c =
          ∑' k : ℕ, (c : ℂ) ^ k * Complex.regularizedHGFunCoeff {γ, 1 - β - w} {γ - w} k := by
      intro w _
      have hmem : (c : ℂ) ∈ Metric.eball 0
          (Complex.regularizedHGFunSeries {γ, 1 - β - w} {γ - w}).radius := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        have hlt : ENNReal.ofReal ‖(c : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]
          exact ENNReal.ofReal_lt_one.mpr hc1
        exact hlt.trans_le (Complex.radius_regularizedHGFunSeries_ge_one (by simp))
      exact (hasSum_regularizedHGFun {γ, 1 - β - w} {γ - w} hmem).tsum_eq.symm
    refine (Complex.differentiableOn_tsum_of_summable_norm hsum_u (fun k ↦ ?_)
      Metric.isOpen_ball (fun k w hw ↦ hle w hw k)).congr htsum
    have hfun : (fun w : ℂ ↦ (c : ℂ) ^ k *
        Complex.regularizedHGFunCoeff {γ, 1 - β - w} {γ - w} k) =
        fun w : ℂ ↦ (c : ℂ) ^ k * ((ascPochhammer ℂ k).eval γ *
          (ascPochhammer ℂ k).eval (1 - β - w) / (k ! : ℂ) *
          (Complex.Gamma (γ - w + k))⁻¹) := by
      ext w
      simp only [Complex.regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
      ring
    rw [hfun]
    have hp_diff : Differentiable ℂ (fun w : ℂ ↦ (ascPochhammer ℂ k).eval (1 - β - w)) :=
      (ascPochhammer ℂ k).differentiable.comp ((differentiable_const (1 - β)).sub differentiable_id)
    have hg_diff : Differentiable ℂ (fun w : ℂ ↦ (Complex.Gamma (γ - w + k))⁻¹) :=
      differentiable_inv_Gamma.comp (((differentiable_const γ).sub differentiable_id).add
        (differentiable_const _))
    exact Differentiable.differentiableOn
      ((((hp_diff.const_mul _).div_const _).mul hg_diff).const_mul _)
  exact ⟨u, hsum_u, hle, hdiff⟩

/-- **Theorem 4.1 (regularized form, `(4.9)`, `main.tex:624-634`)**: for `0 < c < 1` and **all**
`β, γ, x : ℂ` (including poles `γ - x ∈ ℤ_{≤ 0}`),
`c ^ n / Γ(n + γ - x) * M_n(x; β, c, γ) → (1 - c) ^ (-β - x) * ₂F̃₁(γ, 1 - β - x; γ - x | c)`. -/
theorem tendsto_assocMeixner_mehlerHeine_regularized (β : ℂ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (γ x : ℂ) :
    Tendsto
      (fun n : ℕ ↦ (c : ℂ) ^ n / Complex.Gamma (n + γ - x) * (assocMeixner β c γ n).eval x)
      atTop
      (𝓝 ((1 - (c : ℂ)) ^ (-β - x) * Complex.regularizedHGFun {γ, 1 - β - x} {γ - x} c)) := by
  have hc0' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hc1' : ‖(c : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]; exact hc1
  by_cases hγx : ∀ k : ℤ, γ - x - (k : ℂ) ≠ 0
  · exact tendsto_assocMeixner_mehlerHeine_of_forall_int_ne β hc0' hc1' γ x hγx
  · push Not at hγx
    obtain ⟨k₀, hk₀⟩ := hγx
    have hγx_eq : γ - x = (k₀ : ℂ) := sub_eq_zero.mp hk₀
    let S : Set ℂ := Metric.sphere x (1 / 4)
    have hS_ball : S ⊆ Metric.ball x 1 := Metric.sphere_subset_ball (by norm_num)
    have hS_norm : ∀ w ∈ S, ‖w‖ ≤ ‖x‖ + 1 / 4 := by
      intro w hw
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      calc ‖w‖ = ‖x + (w - x)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖w - x‖ := norm_add_le _ _
        _ = ‖x‖ + 1 / 4 := by rw [hw]
    have hS_sep : ∀ w ∈ S, ∀ k : ℤ, (1 / 4 : ℝ) ≤ ‖γ - w - (k : ℂ)‖ := by
      intro w hw k
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      have hid : γ - w - (k : ℂ) = ((k₀ - k : ℤ) : ℂ) - (w - x) := by
        push_cast; linear_combination hγx_eq
      rw [hid]
      by_cases hk : k = k₀
      · subst hk
        rw [sub_self, Int.cast_zero, zero_sub, norm_neg, hw]
      · have h1 : (1 : ℝ) ≤ ‖((k₀ - k : ℤ) : ℂ)‖ := by
          rw [Complex.norm_intCast]
          have : (1 : ℤ) ≤ |(k₀ - k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
          exact_mod_cast this
        have htri := norm_sub_norm_le ((k₀ - k : ℤ) : ℂ) (w - x)
        linarith
    have hS_int_ne : ∀ w ∈ S, ∀ k : ℤ, γ - w - (k : ℂ) ≠ 0 := fun w hw k ↦
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hS_sep w hw k))
    obtain ⟨u, hsum_u, hu_le, hreg_diff⟩ := regularizedHGFun_assocMeixner_ball_bound β γ x hc0 hc1
    have hreg_bd : ∀ w ∈ S, ‖Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c‖ ≤
      ∑' k : ℕ, u k := by
      intro w hw
      have hmem : (c : ℂ) ∈ Metric.eball 0
          (Complex.regularizedHGFunSeries {γ, 1 - β - w} {γ - w}).radius := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_one.mpr hc1').trans_le
          (Complex.radius_regularizedHGFunSeries_ge_one (by simp))
      have hsum_w := hasSum_regularizedHGFun {γ, 1 - β - w} {γ - w} hmem
      rw [← hsum_w.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsum_w.summable.norm).trans
        (Summable.tsum_le_tsum (hu_le w (hS_ball hw)) hsum_w.summable.norm hsum_u)
    let f : ℕ → ℂ → ℂ := fun n w ↦
      (c : ℂ) ^ n / Complex.Gamma (n + γ - w) * (assocMeixner β c γ n).eval w
    let g : ℂ → ℂ := fun w ↦
      (1 - (c : ℂ)) ^ (-β - w) * Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c
    have hf_unif : TendstoUniformlyOn f g atTop S := by
      let term1 : ℕ → ℂ → ℂ := fun n w ↦
        (1 - (c : ℂ)) ^ (1 - β) * paperFn β γ w (n + 1) c *
          Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c
      let term2 : ℕ → ℂ → ℂ := fun n w ↦
        (1 - (c : ℂ)) ^ (1 - β) * (c : ℂ) ^ (n + 1) *
          ((ascPochhammer ℂ (n + 1)).eval γ * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) /
            (Complex.Gamma (n + γ - w) * (ascPochhammer ℂ (n + 2)).eval (γ - w - 1))) *
          paperFn β γ w 0 c * paperGn β γ w (n + 1) c
      have hf_eq : ∀ (n : ℕ) (w : ℂ), w ∈ S → f n w = term1 n w - term2 n w := by
        intro n w hw
        have hw_int := hS_int_ne w hw
        have hγw_nat : ∀ k : ℕ, (γ - w) + (k : ℂ) ≠ 0 := fun k h0 ↦
          hw_int (-(k : ℤ)) (by push_cast; linear_combination h0)
        have hgw_ne : Complex.Gamma (γ - w) ≠ 0 :=
          Complex.Gamma_ne_zero (fun k h0 ↦ hγw_nat k (by linear_combination h0))
        have hgam_n : Complex.Gamma (n + γ - w) =
            (ascPochhammer ℂ n).eval (γ - w) * Complex.Gamma (γ - w) := by
          have := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (γ - w)
            (fun k h0 ↦ hγw_nat k (by linear_combination h0))
          rw [div_eq_iff hgw_ne, add_comm, ← add_sub_assoc] at this
          exact this
        have hreg_w : paperGn β γ w 0 c / Complex.Gamma (γ - w) =
            Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c := by
          have := Complex.ordinaryHypergeometric_div_Gamma_eq (a := γ) (b := 1 - β - w)
            (c := γ - w) (z := (c : ℂ)) (fun k h0 ↦ hγw_nat k (by linear_combination h0))
          rw [Complex.regularizedGaussHGFun, Complex.regularizedGaussHGFunSeries,
            ← Complex.regularizedHGFun] at this
          rw [paperGn_apply]
          simp only [Nat.cast_zero, add_zero]
          exact this
        dsimp only [f, term1, term2]
        rw [eval_assocMeixner_eq_HR_AMP β hc0' hc1' γ w hw_int n, hgam_n, ← hreg_w, inv_pow]
        have hpoch_ne : (ascPochhammer ℂ n).eval (γ - w) ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_int hw_int n
        field_simp [hc0', pow_ne_zero n hc0', hgw_ne, hpoch_ne]
        ring
      have hterm1_unif : TendstoUniformlyOn term1 g atTop S := by
        have hF_unif : TendstoUniformlyOn (fun (n : ℕ) (w : ℂ) ↦ paperFn β γ w (n + 1) c)
            (fun w ↦ (1 - (c : ℂ)) ^ (-1 - w)) atTop S := by
          have hrew : ∀ (n : ℕ) (w : ℂ), paperFn β γ w (n + 1) (c : ℂ) =
              ordinaryHypergeometric ((1 - β - γ) - n) (w + 1) ((1 + w - γ) - n) (c : ℂ) := by
            intro n w
            rw [paperFn_apply, ordinaryHypergeometric_symm,
              show 2 - β - γ - ((n + 1 : ℕ) : ℂ) = (1 - β - γ) - n by push_cast; ring,
              show 2 + w - γ - ((n + 1 : ℕ) : ℂ) = (1 + w - γ) - n by push_cast; ring,
              add_comm w 1]
          simp_rw [hrew]
          have hu := tendstoUniformlyOn_ordinaryHypergeometric_sub_large_param S
            (fun _ ↦ 1 - β - γ) (fun w ↦ w + 1) (fun w ↦ 1 + w - γ) c hc1'
            ‖1 - β - γ‖ (‖x‖ + 1 / 4 + 1) (1 + (‖x‖ + 1 / 4) + ‖γ‖) (1 / 4) (by norm_num)
            (fun _ _ ↦ le_rfl)
            (fun w hw ↦ (norm_add_le w 1).trans (by rw [norm_one]; linarith [hS_norm w hw]))
            (fun w hw ↦ by
              calc ‖1 + w - γ‖ ≤ ‖(1 : ℂ) + w‖ + ‖γ‖ := norm_sub_le _ _
                _ ≤ (‖(1 : ℂ)‖ + ‖w‖) + ‖γ‖ := by gcongr; exact norm_add_le _ _
                _ ≤ 1 + (‖x‖ + 1 / 4) + ‖γ‖ := by rw [norm_one]; linarith [hS_norm w hw])
            (fun w hw r ↦ by
              have := hS_sep w hw (1 + r)
              have hid : 1 + w - γ + (r : ℂ) = -(γ - w - ((1 + r : ℤ) : ℂ)) := by
                push_cast; ring
              rwa [hid, norm_neg])
          refine hu.congr_right fun w _ ↦
            congrArg (fun e : ℂ ↦ (1 - (c : ℂ)) ^ e) (by ring)
        rw [Metric.tendstoUniformlyOn_iff] at hF_unif ⊢
        intro ε hε
        have hu_nn : 0 ≤ ∑' k : ℕ, u k :=
          tsum_nonneg fun k ↦ (norm_nonneg _).trans (hu_le x (Metric.mem_ball_self zero_lt_one) k)
        let M₁ : ℝ := ‖(1 - (c : ℂ)) ^ (1 - β)‖ * (∑' k : ℕ, u k) + 1
        have hM₁_pos : 0 < M₁ := by positivity
        filter_upwards [hF_unif (ε / M₁) (by positivity)] with n hn w hw
        have hg_eq : g w = (1 - (c : ℂ)) ^ (1 - β) * (1 - (c : ℂ)) ^ (-1 - w) *
            Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c := by
          dsimp only [g]
          rw [← Complex.cpow_add _ _ (one_sub_ne_zero_of_norm_lt_one hc1')]
          congr 2; ring
        rw [dist_eq_norm, hg_eq]
        dsimp only [term1]
        have hdiff_eq : (1 - (c : ℂ)) ^ (1 - β) * (1 - (c : ℂ)) ^ (-1 - w) *
            Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c -
            (1 - (c : ℂ)) ^ (1 - β) * paperFn β γ w (n + 1) c *
              Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c =
            (1 - (c : ℂ)) ^ (1 - β) *
              Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c *
              ((1 - (c : ℂ)) ^ (-1 - w) - paperFn β γ w (n + 1) c) := by ring
        rw [hdiff_eq, norm_mul, norm_mul]
        have h1 : ‖(1 - (c : ℂ)) ^ (1 - β)‖ *
            ‖Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c‖ ≤ M₁ := by
          have := mul_le_mul_of_nonneg_left (hreg_bd w hw) (norm_nonneg ((1 - (c : ℂ)) ^ (1 - β)))
          linarith
        have h2 := hn w hw
        rw [dist_eq_norm] at h2
        calc ‖(1 - (c : ℂ)) ^ (1 - β)‖ * ‖Complex.regularizedHGFun {γ, 1 - β - w} {γ - w} c‖ *
              ‖(1 - (c : ℂ)) ^ (-1 - w) - paperFn β γ w (n + 1) c‖
            ≤ M₁ * ‖(1 - (c : ℂ)) ^ (-1 - w) - paperFn β γ w (n + 1) c‖ := by gcongr
          _ < M₁ * (ε / M₁) := mul_lt_mul_of_pos_left h2 hM₁_pos
          _ = ε := mul_div_cancel₀ ε hM₁_pos.ne'
      have hterm2_unif : TendstoUniformlyOn term2 (fun _ ↦ 0) atTop S := by
        let K₁ : ℕ := Nat.ceil (‖γ‖ + ‖x‖ + 2)
        have hK₁_ge : ‖γ‖ + ‖x‖ + 2 ≤ (K₁ : ℝ) := Nat.le_ceil _
        let M_F0 : ℝ := (max 1 ((1 + (‖x‖ + 1 / 4) + ‖2 - β - γ‖ + (K₁ : ℝ)) / (1 / 4))) ^ K₁ *
          ordinaryHypergeometric (1 + (1 + (‖x‖ + 1 / 4) + ‖2 - β - γ‖) + (K₁ : ℝ))
            ‖2 - β - γ‖ (1 : ℝ) c
        have hF0_bd : ∀ w ∈ S, ‖paperFn β γ w 0 c‖ ≤ M_F0 := by
          intro w hw
          rw [paperFn_apply]; simp only [Nat.cast_zero, sub_zero]
          refine (norm_ordinaryHypergeometric_le_of_sep (w + 1) (2 - β - γ) (2 + w - γ) c hc1'
            (1 + (‖x‖ + 1 / 4) + ‖2 - β - γ‖) ‖2 - β - γ‖ (1 / 4) (by norm_num) K₁
            ((norm_add_le w 1).trans (by rw [norm_one]; linarith [hS_norm w hw, norm_nonneg (2 - β -
              γ)]))
            le_rfl
            (fun j ↦ by
              have := hS_sep w hw (2 + (j : ℤ))
              have hid : 2 + w - γ + (j : ℂ) = -(γ - w - ((2 + (j : ℤ) : ℤ) : ℂ)) := by
                push_cast; ring
              rwa [hid, norm_neg])
            (fun j hj ↦ by
              have htri : ‖((2 + j : ℕ) : ℂ)‖ - ‖γ - w‖ ≤ ‖2 + w - γ + (j : ℂ)‖ := by
                have := norm_sub_norm_le ((2 + j : ℕ) : ℂ) (γ - w)
                simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
              have hgw : ‖γ - w‖ ≤ ‖γ‖ + ‖x‖ + 1 / 4 := by
                have := hS_norm w hw
                have := norm_sub_le γ w
                linarith
              rw [Complex.norm_natCast, Nat.cast_add] at htri
              have hsub : ((j - K₁ : ℕ) : ℝ) = (j : ℝ) - (K₁ : ℝ) := Nat.cast_sub hj
              linarith)).trans ?_
          rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]
          have hA0 : 0 ≤ 1 + (‖x‖ + 1 / 4) + ‖2 - β - γ‖ := by positivity
          rw [max_eq_left hA0, max_eq_left (norm_nonneg _)]
        let C_G : ℝ := ‖γ‖ + ‖x‖ + 1 / 4
        let A_G : ℝ := (‖γ‖ + C_G) * ((K₁ : ℝ) + 1 + C_G)
        let Q_G : ℝ := max 1 ((K₁ + ‖γ‖) / (1 / 4))
        have hQ_G1 : 1 ≤ Q_G := le_max_left _ _
        let M_G : ℝ := Q_G ^ K₁ *
          ordinaryHypergeometric (1 + A_G) (1 + ‖β‖ + ‖x‖ + 1 / 4) (1 : ℝ) c
        have hc_real : ‖c‖ < 1 := by rw [Real.norm_of_nonneg hc0.le]; exact hc1
        have hG_bd : ∀ (n : ℕ) (w : ℂ), w ∈ S → ‖paperGn β γ w (n + 1) c‖ ≤ M_G := by
          intro n w hw
          rw [paperGn_apply]
          have hsum_z := (hasSum_ordinaryHypergeometric (γ + ((n + 1 : ℕ) : ℂ)) (1 - β - w)
            (γ - w + ((n + 1 : ℕ) : ℂ)) hc1').summable
          have hsum_M := (hasSum_ordinaryHypergeometric (1 + A_G) (1 + ‖β‖ + ‖x‖ + 1 / 4)
            (1 : ℝ) hc_real).summable
          dsimp only [M_G]
          rw [(hasSum_ordinaryHypergeometric (γ + ((n + 1 : ℕ) : ℂ)) (1 - β - w)
              (γ - w + ((n + 1 : ℕ) : ℂ)) hc1').tsum_eq.symm,
            (hasSum_ordinaryHypergeometric (1 + A_G) (1 + ‖β‖ + ‖x‖ + 1 / 4) (1 : ℝ)
              hc_real).tsum_eq.symm, ← tsum_mul_left]
          refine (norm_tsum_le_tsum_norm hsum_z.norm).trans
            (Summable.tsum_le_tsum (fun k ↦ ?_) hsum_z.norm (hsum_M.mul_left (Q_G ^ K₁)))
          let fG : ℕ → ℝ := fun j ↦
            ‖γ + ((n + 1 : ℕ) : ℂ) + (j : ℂ)‖ / ‖γ - w + ((n + 1 : ℕ) : ℂ) + (j : ℂ)‖
          have hprod_eq : ‖(ascPochhammer ℂ k).eval (γ + ((n + 1 : ℕ) : ℂ)) /
              (ascPochhammer ℂ k).eval (γ - w + ((n + 1 : ℕ) : ℂ))‖ = ∏ j ∈ range k, fG j := by
            clear hsum_z hsum_M
            induction k with
            | zero => simp
            | succ m ih =>
              rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul,
                prod_range_succ, ih, norm_div]
          have hrhs_eq : (ascPochhammer ℝ k).eval (1 + A_G) / (k ! : ℝ) =
              ∏ j ∈ range k, ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ))) := by
            clear hsum_z hsum_M hprod_eq
            induction k with
            | zero => simp
            | succ m ih =>
              rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
                mul_comm ((m + 1 : ℕ) : ℝ) (m ! : ℝ), mul_div_mul_comm, prod_range_succ, ih]
              congr 1; push_cast; ring
          have hpoch_le : ∏ j ∈ range k, fG j ≤
              Q_G ^ K₁ * ∏ j ∈ range k, ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ))) := by
            classical
            let p : ℕ → Prop := fun j ↦ n + 1 + j < K₁
            rw [← Finset.prod_filter_mul_prod_filter_not (range k) p]
            have h1 : ∏ j ∈ (range k).filter p, fG j ≤ Q_G ^ K₁ := by
              calc ∏ j ∈ (range k).filter p, fG j
                  ≤ ∏ _j ∈ (range k).filter p, Q_G := by
                    refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp only [fG]; positivity)
                      fun j hj ↦ ?_
                    have hpj : n + 1 + j < K₁ := (Finset.mem_filter.mp hj).2
                    refine le_trans ?_ (le_max_right 1 _)
                    have hnum : ‖γ + ((n + 1 : ℕ) : ℂ) + (j : ℂ)‖ ≤ (K₁ : ℝ) + ‖γ‖ := by
                      calc ‖γ + ((n + 1 : ℕ) : ℂ) + (j : ℂ)‖
                          ≤ ‖γ‖ + ‖((n + 1 + j : ℕ) : ℂ)‖ := by
                              rw [add_assoc, ← Nat.cast_add]; exact norm_add_le _ _
                        _ ≤ (K₁ : ℝ) + ‖γ‖ := by
                            rw [Complex.norm_natCast]
                            have : ((n + 1 + j : ℕ) : ℝ) ≤ K₁ := by exact_mod_cast hpj.le
                            linarith
                    have hden : (1 / 4 : ℝ) ≤ ‖γ - w + ((n + 1 : ℕ) : ℂ) + (j : ℂ)‖ := by
                      have := hS_sep w hw (-((n + 1 + j : ℕ) : ℤ))
                      convert this using 2; push_cast; ring
                    exact div_le_div₀ (by positivity) hnum (by norm_num) hden
                _ = Q_G ^ ((range k).filter p).card := by simp only [Finset.prod_const]
                _ ≤ Q_G ^ K₁ := by
                    refine pow_le_pow_right₀ hQ_G1 ?_
                    refine (Finset.card_le_card_of_injOn (fun j ↦ n + 1 + j)
                      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                      fun i _ j _ hij ↦ by dsimp only at hij; omega).trans_eq
                      (Finset.card_range K₁)
            have h2 : ∏ j ∈ (range k).filter (fun j ↦ ¬ p j), fG j ≤
                ∏ j ∈ range k, ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ))) := by
              calc ∏ j ∈ (range k).filter (fun j ↦ ¬ p j), fG j
                  ≤ ∏ j ∈ (range k).filter (fun j ↦ ¬ p j),
                      ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ))) := by
                    refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp only [fG]; positivity)
                      fun j hj ↦ ?_
                    have hpj : K₁ ≤ n + 1 + j := Nat.not_lt.mp (Finset.mem_filter.mp hj).2
                    have hgw : ‖γ - w‖ ≤ C_G := by
                      dsimp only [C_G]
                      have := hS_norm w hw
                      have := norm_sub_le γ w
                      linarith
                    have htri : (n : ℝ) + 1 + (j : ℝ) - C_G ≤
                        ‖γ - w + ((n + 1 : ℕ) : ℂ) + (j : ℂ)‖ := by
                      have h1 := norm_sub_norm_le ((n + 1 + j : ℕ) : ℂ) (-(γ - w))
                      have heq : ((n + 1 + j : ℕ) : ℂ) - -(γ - w) =
                          γ - w + ((n + 1 : ℕ) : ℂ) + (j : ℂ) := by push_cast; ring
                      rw [norm_neg, heq, Complex.norm_natCast, Nat.cast_add, Nat.cast_add,
                        Nat.cast_one] at h1
                      linarith
                    have hnum_le : ‖γ + ((n + 1 : ℕ) : ℂ) + (j : ℂ)‖ ≤
                        (n : ℝ) + 1 + (j : ℝ) + ‖γ‖ := by
                      calc ‖γ + ((n + 1 : ℕ) : ℂ) + (j : ℂ)‖
                          ≤ ‖γ‖ + ‖((n + 1 + j : ℕ) : ℂ)‖ := by
                              rw [add_assoc, ← Nat.cast_add]; exact norm_add_le _ _
                        _ = (n : ℝ) + 1 + (j : ℝ) + ‖γ‖ := by
                            rw [Complex.norm_natCast, Nat.cast_add, Nat.cast_add,
                              Nat.cast_one]; ring
                    have hK₁' : (K₁ : ℝ) ≤ (n : ℝ) + 1 + (j : ℝ) := by exact_mod_cast hpj
                    have hCG_nn : 0 ≤ C_G := by dsimp only [C_G]; positivity
                    have hden_pos : 0 < (n : ℝ) + 1 + (j : ℝ) - C_G := by
                      dsimp only [C_G] at htri ⊢
                      linarith
                    have hpos1 : (0 : ℝ) < 1 + (j : ℝ) := by positivity
                    refine (div_le_div₀ (by positivity) hnum_le hden_pos htri).trans ?_
                    rw [div_le_div_iff₀ hden_pos hpos1]
                    have hkey : 1 + (j : ℝ) ≤
                        ((K₁ : ℝ) + 1 + C_G) * ((n : ℝ) + 1 + (j : ℝ) - C_G) := by
                      by_cases hjK : j ≤ K₁
                      · have hjK' : (j : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hjK
                        have hsub1 : (1 : ℝ) ≤ (n : ℝ) + 1 + (j : ℝ) - C_G := by
                          dsimp only [C_G]; linarith
                        nlinarith
                      · have hKj' : (K₁ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hjK
                        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                        have h1j : (1 : ℝ) + (j : ℝ) - C_G ≤ (n : ℝ) + 1 + (j : ℝ) - C_G := by
                          linarith
                        have h2j : (1 : ℝ) ≤ 1 + (j : ℝ) - C_G := by
                          dsimp only [C_G]; linarith
                        nlinarith
                    have hmul_key : (‖γ‖ + C_G) * (1 + (j : ℝ)) ≤
                        A_G * ((n : ℝ) + 1 + (j : ℝ) - C_G) := by
                      dsimp only [A_G]
                      rw [mul_assoc]
                      exact mul_le_mul_of_nonneg_left hkey (by positivity)
                    linarith
                _ ≤ ∏ j ∈ range k, ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ))) := by
                    have hsplit : (∏ j ∈ (range k).filter (fun j ↦ ¬ p j),
                          ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ)))) *
                        (∏ j ∈ (range k).filter p,
                          ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ)))) =
                        ∏ j ∈ range k, ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ))) := by
                      rw [mul_comm]
                      exact Finset.prod_filter_mul_prod_filter_not (range k) p
                        (f := fun j ↦ (1 + A_G + (j : ℝ)) / (1 + (j : ℝ)))
                    rw [← hsplit]
                    have hAG_nn : 0 ≤ A_G := by dsimp only [A_G, C_G]; positivity
                    have h1le : 1 ≤ ∏ j ∈ (range k).filter p,
                        ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ))) :=
                      one_le_prod_real _ _ fun j _ ↦ by
                        rw [one_le_div (by positivity)]; linarith
                    have hmul := mul_le_mul_of_nonneg_left h1le
                      (Finset.prod_nonneg fun j _ ↦ by dsimp only [A_G, C_G]; positivity :
                        0 ≤ ∏ j ∈ (range k).filter (fun j ↦ ¬ p j),
                          ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ))))
                    rwa [mul_one] at hmul
            exact mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ ↦ by dsimp only [fG]; positivity)
              (by positivity)
          simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
          rw [show ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (γ + ↑(n + 1)) *
                (ascPochhammer ℂ k).eval (1 - β - w) *
                ((ascPochhammer ℂ k).eval (γ - w + ↑(n + 1)))⁻¹) * (c : ℂ) ^ k =
              ((ascPochhammer ℂ k).eval (γ + ↑(n + 1)) /
                (ascPochhammer ℂ k).eval (γ - w + ↑(n + 1))) *
                ((ascPochhammer ℂ k).eval (1 - β - w) / (k ! : ℂ)) * (c : ℂ) ^ k by ring,
            norm_mul, norm_mul, hprod_eq, norm_div, norm_pow, Complex.norm_natCast,
            Complex.norm_real, Real.norm_of_nonneg hc0.le]
          have h1bw : ‖1 - β - w‖ ≤ 1 + ‖β‖ + ‖x‖ + 1 / 4 := by
            calc ‖1 - β - w‖ ≤ ‖(1 : ℂ) - β‖ + ‖w‖ := norm_sub_le _ _
              _ ≤ (‖(1 : ℂ)‖ + ‖β‖) + (‖x‖ + 1 / 4) := add_le_add (norm_sub_le _ _) (hS_norm w hw)
              _ = 1 + ‖β‖ + ‖x‖ + 1 / 4 := by rw [norm_one]; ring
          have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          calc (∏ j ∈ range k, fG j) * (‖(ascPochhammer ℂ k).eval (1 - β - w)‖ / (k ! : ℝ)) * c ^ k
              ≤ (Q_G ^ K₁ * ∏ j ∈ range k, ((1 + A_G + (j : ℝ)) / (1 + (j : ℝ)))) *
                  ((ascPochhammer ℝ k).eval (1 + ‖β‖ + ‖x‖ + 1 / 4) / (k ! : ℝ)) * c ^ k := by
                gcongr
                exact norm_ascPochhammer_eval_le_of_le h1bw k
            _ = Q_G ^ K₁ * (((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 + A_G) *
                  (ascPochhammer ℝ k).eval (1 + ‖β‖ + ‖x‖ + 1 / 4) * (k ! : ℝ)⁻¹) * c ^ k) := by
                rw [← hrhs_eq]; field_simp [hfac_ne]
        let W : ℝ := ‖γ‖ + ‖x‖ + 1
        let K₀ : ℕ := Nat.ceil (W + 1)
        let CΓ : ℝ := Real.exp (2 * (W + K₀) * Real.log (1 + (W + K₀)) + 10 * (W + K₀))
        let R₁ : ℕ := Nat.ceil ‖γ‖
        let R₂ : ℕ := Nat.ceil ‖γ + β - 1‖
        let C_tot : ℝ := ‖(1 - (c : ℂ)) ^ (1 - β)‖ * CΓ * 4 ^ (K₁ + 1) * max M_F0 0 * max M_G 0
        let P : ℕ := R₁ + R₂ + (K₀ + 1) + K₁
        have hdom : Tendsto (fun n : ℕ ↦ C_tot * ((n + 2 : ℕ) : ℝ) ^ P * c ^ (n +
          1)) atTop (𝓝 0) := by
          have hsum := summable_pow_mul_geometric_of_norm_lt_one P hc_real
          have hshift := (summable_nat_add_iff 2).mpr hsum
          have hlim := hshift.tendsto_atTop_zero.const_mul (C_tot * c⁻¹)
          rw [mul_zero] at hlim
          refine Tendsto.congr' (eventually_atTop.mpr ⟨2, fun n _ ↦ ?_⟩) hlim
          rw [pow_succ]; field_simp [hc0.ne']
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdom ε hε
        refine eventually_atTop.mpr ⟨max (max K₀ K₁) N₂, fun n hn w hw ↦ ?_⟩
        have hnK₀ : K₀ ≤ n := (le_max_left K₀ K₁).trans (hn.trans' (le_max_left _ _))
        have hnK₁ : K₁ ≤ n := (le_max_right K₀ K₁).trans (hn.trans' (le_max_left _ _))
        have hnN₂ := hN₂ n (hn.trans' (le_max_right _ _))
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hnN₂
        have hgw_norm : ‖γ - w‖ ≤ W :=
          (norm_sub_le _ _).trans (by dsimp [W]; linarith [hS_norm w hw])
        have hgam := norm_inv_Gamma_add_nat_le_of_norm_le (by positivity : 0 ≤ W) hgw_norm n
        dsimp only at hgam
        have hp1 := norm_ascPochhammer_le_factorial_mul_pow γ (n + 1)
        have hp2 := norm_ascPochhammer_le_factorial_mul_pow (γ + β - 1) (n + 1)
        have hden_poch : (1 / 4 : ℝ) ^ (K₁ + 1) * ((n + 1 - K₁)! : ℝ) ≤
            ‖(ascPochhammer ℂ (n + 2)).eval (γ - w - 1)‖ := by
          have hprod : (ascPochhammer ℂ (n + 2)).eval (γ - w - 1) =
              ∏ j ∈ range (n + 2), (γ - w - 1 + (j : ℂ)) := by
            clear hgam hp1 hp2 hnN₂
            induction (n + 2) with
            | zero => simp
            | succ m ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]
          rw [hprod, Complex.norm_prod]
          have hn2_eq : n + 2 = (K₁ + 1) + (n + 1 - K₁) := by omega
          conv_rhs => rw [hn2_eq, Finset.prod_range_add]
          have hhead : (1 / 4 : ℝ) ^ (K₁ + 1) ≤
              ∏ j ∈ range (K₁ + 1), ‖γ - w - 1 + (j : ℂ)‖ := by
            have hconst : (∏ _j ∈ range (K₁ + 1), (1 / 4 : ℝ)) = (1 / 4 : ℝ) ^ (K₁ + 1) := by
              simp
            rw [← hconst]
            refine Finset.prod_le_prod₀ (fun (_ : ℕ) _ ↦ by norm_num) fun j _ ↦ ?_
            have := hS_sep w hw (1 - (j : ℤ))
            convert this using 2; push_cast; ring
          have htail : ((n + 1 - K₁)! : ℝ) ≤
              ∏ i ∈ range (n + 1 - K₁), ‖γ - w - 1 + ((K₁ + 1 + i : ℕ) : ℂ)‖ := by
            have hfac_eq : ((n + 1 - K₁)! : ℝ) =
                ∏ i ∈ range (n + 1 - K₁), ((i + 1 : ℕ) : ℝ) := by
              clear hgam hp1 hp2 hnN₂
              induction (n + 1 - K₁) with
              | zero => simp
              | succ m ih => rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, prod_range_succ, ih]
            rw [hfac_eq]
            refine Finset.prod_le_prod₀ (fun (_ : ℕ) _ ↦ by positivity) fun i _ ↦ ?_
            have htri : ‖((K₁ + i : ℕ) : ℂ)‖ - ‖γ - w‖ ≤
                ‖γ - w - 1 + ((K₁ + 1 + i : ℕ) : ℂ)‖ := by
              have h1 := norm_sub_norm_le ((K₁ + i : ℕ) : ℂ) (-(γ - w))
              have heq : ((K₁ + i : ℕ) : ℂ) - -(γ - w) =
                  γ - w - 1 + ((K₁ + 1 + i : ℕ) : ℂ) := by
                push_cast; ring
              rwa [norm_neg, heq] at h1
            have hgw : ‖γ - w‖ ≤ ‖γ‖ + ‖x‖ + 1 / 4 := by
              have := hS_norm w hw
              have := norm_sub_le γ w
              linarith
            rw [Complex.norm_natCast] at htri
            push_cast at htri ⊢
            linarith
          exact mul_le_mul hhead htail (by positivity) (by positivity)
        have hfac1 : ((n + 1)! : ℝ) / ((n - K₀)! : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (K₀ + 1) := by
          have hsub : n - K₀ = (n + 1) - (K₀ + 1) := by omega
          rw [hsub]
          exact factorial_div_factorial_sub_le (n + 1) (K₀ + 1)
        have hfac2 : ((n + 1)! : ℝ) / ((n + 1 - K₁)! : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ K₁ :=
          factorial_div_factorial_sub_le (n + 1) K₁
        have h4pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (K₁ + 1) := by positivity
        have hden_pos : 0 < ‖Complex.Gamma (n + γ - w)‖ *
            ‖(ascPochhammer ℂ (n + 2)).eval (γ - w - 1)‖ := by
          refine mul_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero fun k h0 ↦
            hS_int_ne w hw (-((n + k : ℕ) : ℤ)) (by push_cast; linear_combination h0)))
            (lt_of_lt_of_le (by positivity) hden_poch)
        rw [dist_zero_left]
        dsimp only [term2]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hc0.le]
        have hinv_gam : (‖Complex.Gamma (n + γ - w)‖ *
            ‖(ascPochhammer ℂ (n + 2)).eval (γ - w - 1)‖)⁻¹ ≤
            (CΓ / ((n - K₀)! : ℝ)) * (4 ^ (K₁ + 1) / ((n + 1 - K₁)! : ℝ)) := by
          rw [mul_inv, ← norm_inv, show (n : ℂ) + γ - w = γ - w + n by ring]
          refine mul_le_mul hgam ?_ (by positivity) (by positivity)
          rw [inv_eq_one_div,
            div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden_poch) (by positivity)]
          calc (1 : ℝ) * ((n + 1 - K₁)! : ℝ)
              = 4 ^ (K₁ + 1) * ((1 / 4 : ℝ) ^ (K₁ + 1) * ((n + 1 - K₁)! : ℝ)) := by
                rw [← mul_assoc, ← mul_pow]; norm_num
            _ ≤ 4 ^ (K₁ + 1) * ‖(ascPochhammer ℂ (n + 2)).eval (γ - w - 1)‖ := by gcongr
        have hF0_nn : ‖paperFn β γ w 0 c‖ ≤ max M_F0 0 := (hF0_bd w hw).trans (le_max_left _ _)
        have hG_nn : ‖paperGn β γ w (n + 1) c‖ ≤ max M_G 0 :=
          (hG_bd n w hw).trans (le_max_left _ _)
        have hpow_tot : ((n + 2 : ℕ) : ℝ) ^ (K₀ + 1) * ((n + 2 : ℕ) : ℝ) ^ K₁ *
            (((n + 2 : ℕ) : ℝ) ^ R₁ * ((n + 2 : ℕ) : ℝ) ^ R₂) =
            ((n + 2 : ℕ) : ℝ) ^ P := by
          have hexp : (K₀ + 1) + K₁ + (R₁ + R₂) = P := by
            dsimp only [P]
            ring
          rw [← pow_add, ← pow_add, ← pow_add, hexp]
        have hmain : ‖(1 - (c : ℂ)) ^ (1 - β)‖ * c ^ (n + 1) *
            (‖(ascPochhammer ℂ (n + 1)).eval γ‖ * ‖(ascPochhammer ℂ (n + 1)).eval (γ + β - 1)‖ /
              (‖Complex.Gamma (n + γ - w)‖ * ‖(ascPochhammer ℂ (n + 2)).eval (γ - w - 1)‖)) *
            ‖paperFn β γ w 0 c‖ * ‖paperGn β γ w (n + 1) c‖ ≤
            C_tot * ((n + 2 : ℕ) : ℝ) ^ P * c ^ (n + 1) := by
          rw [div_eq_mul_inv]
          calc ‖(1 - (c : ℂ)) ^ (1 - β)‖ * c ^ (n + 1) *
                (‖(ascPochhammer ℂ (n + 1)).eval γ‖ * ‖(ascPochhammer ℂ (n + 1)).eval (γ + β - 1)‖ *
                  (‖Complex.Gamma (n + γ - w)‖ * ‖(ascPochhammer ℂ (n + 2)).eval (γ - w - 1)‖)⁻¹) *
                ‖paperFn β γ w 0 c‖ * ‖paperGn β γ w (n + 1) c‖
              ≤ ‖(1 - (c : ℂ)) ^ (1 - β)‖ * c ^ (n + 1) *
                  ((((n + 1)! : ℝ) * ((n + 2 : ℕ) : ℝ) ^ R₁) *
                    (((n + 1)! : ℝ) * ((n + 2 : ℕ) : ℝ) ^ R₂) *
                    ((CΓ / ((n - K₀)! : ℝ)) * (4 ^ (K₁ + 1) / ((n + 1 - K₁)! : ℝ)))) *
                  max M_F0 0 * max M_G 0 := by
                gcongr
            _ = C_tot * ((((n + 1)! : ℝ) / ((n - K₀)! : ℝ)) *
                  (((n + 1)! : ℝ) / ((n + 1 - K₁)! : ℝ)) *
                  (((n + 2 : ℕ) : ℝ) ^ R₁ * ((n + 2 : ℕ) : ℝ) ^ R₂)) * c ^ (n + 1) := by
                dsimp only [C_tot]; ring
            _ ≤ C_tot * (((n + 2 : ℕ) : ℝ) ^ (K₀ + 1) * ((n + 2 : ℕ) : ℝ) ^ K₁ *
                  (((n + 2 : ℕ) : ℝ) ^ R₁ * ((n + 2 : ℕ) : ℝ) ^ R₂)) * c ^ (n + 1) := by
                gcongr
            _ = C_tot * ((n + 2 : ℕ) : ℝ) ^ P * c ^ (n + 1) := by
                rw [hpow_tot]
        exact hmain.trans_lt hnN₂
      have hdiff_unif := hterm1_unif.sub hterm2_unif
      rw [Metric.tendstoUniformlyOn_iff] at hdiff_unif ⊢
      intro ε hε
      filter_upwards [hdiff_unif ε hε] with n hn w hw
      simpa only [hf_eq n w hw, Pi.sub_apply, sub_zero] using hn w hw
    have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) (Metric.closedBall x (1 / 4)) := by
      intro n
      have hg1 : Differentiable ℂ (fun w : ℂ ↦ (Complex.Gamma (n + γ - w))⁻¹) :=
        differentiable_inv_Gamma.comp ((differentiable_const _).sub differentiable_id)
      have hp1 : Differentiable ℂ (fun w : ℂ ↦ (assocMeixner β (c : ℂ) γ n).eval w) :=
        (assocMeixner β (c : ℂ) γ n).differentiable
      have hfn_eq : f n = (fun w : ℂ ↦ (c : ℂ) ^ n * (Complex.Gamma (n + γ - w))⁻¹) *
          (fun w : ℂ ↦ (assocMeixner β (c : ℂ) γ n).eval w) := by
        ext w; simp [f, div_eq_mul_inv]
      have hfn : Differentiable ℂ (f n) := by
        rw [hfn_eq]
        exact (hg1.const_mul ((c : ℂ) ^ n)).mul hp1
      exact hfn.differentiableOn
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall x (1 / 4)) := by
      have hcb : Metric.closedBall x (1 / 4) ⊆ Metric.ball x 1 :=
        Metric.closedBall_subset_ball (by norm_num)
      have hcp_diff : Differentiable ℂ (fun w : ℂ ↦ (1 - (c : ℂ)) ^ (-β - w)) :=
        ((differentiable_const (-β)).sub differentiable_id).const_cpow
          (Or.inl (one_sub_ne_zero_of_norm_lt_one hc1'))
      exact (hcp_diff.differentiableOn.mono hcb).mul (hreg_diff.mono hcb)
    have hx_ball : x ∈ Metric.ball x (1 / 4) := Metric.mem_ball_self (by norm_num)
    have hint_f : ∀ n : ℕ,
        (∮ z in C(x, 1 / 4), (z - x)⁻¹ • f n z) = (2 * Real.pi * Complex.I : ℂ) • f n x :=
      fun n ↦ (hf_diff n).circleIntegral_sub_inv_smul hx_ball
    have hint_g :
        (∮ z in C(x, 1 / 4), (z - x)⁻¹ • g z) = (2 * Real.pi * Complex.I : ℂ) • g x :=
      hg_diff.circleIntegral_sub_inv_smul hx_ball
    have hint_unif : TendstoUniformlyOn (fun n z ↦ (z - x)⁻¹ • f n z)
        (fun z ↦ (z - x)⁻¹ • g z) atTop S := by
      rw [Metric.tendstoUniformlyOn_iff] at hf_unif ⊢
      intro ε hε
      filter_upwards [hf_unif (ε / 4) (by positivity)] with n hn z hz
      have hzx : ‖(z - x)⁻¹‖ = 4 := by
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        rw [norm_inv, hz]; norm_num
      rw [dist_eq_norm, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, hzx]
      have hdz := hn z hz
      rw [dist_eq_norm] at hdz
      linarith
    have hcont_f : ∀ n : ℕ, ContinuousOn (fun z ↦ (z - x)⁻¹ • f n z) S := by
      intro n
      have h1 : ContinuousOn (fun z : ℂ ↦ (z - x)⁻¹) S :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
          rw [Metric.mem_sphere, dist_eq_norm] at hz
          simp only [Pi.sub_apply, id_eq] at h0
          rw [h0, norm_zero] at hz; norm_num at hz
      exact h1.smul ((hf_diff n).continuousOn.mono Metric.sphere_subset_closedBall)
    have htend_int : Tendsto (fun n : ℕ ↦ ∮ z in C(x, 1 / 4), (z - x)⁻¹ • f n z) atTop
        (𝓝 (∮ z in C(x, 1 / 4), (z - x)⁻¹ • g z)) :=
      hint_unif.tendsto_circleIntegral_of_continuousOn (by norm_num)
        (Eventually.of_forall hcont_f)
    simp_rw [hint_f, hint_g, smul_eq_mul] at htend_int
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcancel : ∀ z : ℂ,
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((2 * Real.pi * Complex.I : ℂ) * z) = z := fun z ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
    simpa only [hcancel] using htend_int.const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹

/-- **Theorem 4.1 (`(4.9)`, `main.tex:624-634`)**: for `0 < c < 1` and `γ - x ∉ ℤ_{≤ 0}`,
`c ^ n / Γ(n + γ - x) * M_n(x; β, c, γ) → (1 - c) ^ (-β - x) / Γ(γ - x) *
₂F₁(γ, 1 - β - x; γ - x | c)`. -/
theorem tendsto_assocMeixner_mehlerHeine (β : ℂ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (γ x : ℂ) (hγx : ∀ k : ℕ, γ - x + (k : ℂ) ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ (c : ℂ) ^ n / Complex.Gamma (n + γ - x) * (assocMeixner β c γ n).eval x)
      atTop
      (𝓝 ((1 - (c : ℂ)) ^ (-β - x) / Complex.Gamma (γ - x) *
        ordinaryHypergeometric γ (1 - β - x) (γ - x) (c : ℂ))) := by
  have hdiv : ordinaryHypergeometric γ (1 - β - x) (γ - x) (c : ℂ) / Complex.Gamma (γ - x) =
      Complex.regularizedHGFun {γ, 1 - β - x} {γ - x} (c : ℂ) := by
    have := Complex.ordinaryHypergeometric_div_Gamma_eq (a := γ) (b := 1 - β - x) (c := γ - x)
      (z := (c : ℂ)) (fun k h0 ↦ hγx k (by linear_combination h0))
    rwa [Complex.regularizedGaussHGFun, Complex.regularizedGaussHGFunSeries,
      ← Complex.regularizedHGFun] at this
  have hrhs : (1 - (c : ℂ)) ^ (-β - x) / Complex.Gamma (γ - x) *
      ordinaryHypergeometric γ (1 - β - x) (γ - x) (c : ℂ) =
      (1 - (c : ℂ)) ^ (-β - x) * Complex.regularizedHGFun {γ, 1 - β - x} {γ - x} (c : ℂ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, hdiv]
  rw [hrhs]
  exact tendsto_assocMeixner_mehlerHeine_regularized β hc0 hc1 γ x

/-- **Classical Meixner Mehler-Heine formula (`γ = 0`, `(4.10)`, `main.tex:635-638`, Dominici)**:
for `0 < c < 1` and **all** `β, x : ℂ`,
`c ^ n / Γ(n - x) * M_n(x; β, c) → (1 - c) ^ (-β - x) / Γ(-x)`. -/
theorem tendsto_meixner_mehlerHeine_dominici (β : ℂ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (x : ℂ) :
    Tendsto
      (fun n : ℕ ↦ (c : ℂ) ^ n / Complex.Gamma (n - x) * (meixner β (c : ℂ) n).eval x)
      atTop (𝓝 ((1 - (c : ℂ)) ^ (-β - x) / Complex.Gamma (-x))) := by
  have hc0' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hc1' : ‖(c : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]; exact hc1
  have hreg : Complex.regularizedHGFun {0, 1 - β - x} {-x} (c : ℂ) =
      (Complex.Gamma (-x))⁻¹ := by
    have hmem : (c : ℂ) ∈ Metric.eball 0
        (Complex.regularizedHGFunSeries {0, 1 - β - x} {-x}).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_one.mpr hc1').trans_le
        (Complex.radius_regularizedHGFunSeries_ge_one (by simp))
    rw [(hasSum_regularizedHGFun {0, 1 - β - x} {-x} hmem).tsum_eq.symm, tsum_eq_single 0]
    · simp [Complex.regularizedHGFunCoeff]
    · intro k hk
      have h0 : (ascPochhammer ℂ k).eval (0 : ℂ) = 0 := ascPochhammer_ne_zero_eval_zero ℂ hk
      simp [Complex.regularizedHGFunCoeff, h0]
  have hlim := tendsto_assocMeixner_mehlerHeine_regularized β hc0 hc1 0 x
  simp only [add_zero, zero_sub] at hlim
  rw [hreg, ← div_eq_mul_inv] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [Polynomial.assocMeixner_zero_param β hc0' n]

/-- **Erratum refuting the unregularized Theorem 4.1 at poles `γ - x ∈ ℤ_{≤ 0}`**:
at `β = 2, c = 1 / 2, γ = 1, x = 1`, the true limit is `-4 ≠ 0`, whereas `Γ(γ - x) = Γ(0) = 0`
and the first `₂F₁` denominator Pochhammer factor `(γ - x)_1 = 0` vanishes (with nonzero
numerator parameters `γ = 1` and `1 - β - x = -2`). -/
theorem erratum_thm41_pole_counterexample :
    let β : ℂ := 2
    let c : ℂ := 1 / 2
    let γ : ℂ := 1
    let x : ℂ := 1
    Tendsto (fun n : ℕ ↦ c ^ n / Complex.Gamma (n + γ - x) * (assocMeixner β c γ n).eval x)
      atTop (𝓝 (-4)) ∧
      Complex.Gamma (γ - x) = 0 ∧ (ascPochhammer ℂ 1).eval (γ - x) = 0 ∧
      γ ≠ 0 ∧ 1 - β - x ≠ 0 ∧ (-4 : ℂ) ≠ 0 := by
  dsimp only
  have hlim := tendsto_assocMeixner_mehlerHeine_regularized 2 (c := 1 / 2)
    (by norm_num) (by norm_num) 1 1
  have hrhs : (1 - ((1 / 2 : ℝ) : ℂ)) ^ (-(2 : ℂ) - 1) *
      Complex.regularizedHGFun {1, 1 - 2 - 1} {1 - 1} ((1 / 2 : ℝ) : ℂ) = -4 := by
    have hcp : (1 - ((1 / 2 : ℝ) : ℂ)) ^ (-(2 : ℂ) - 1) = 8 := by
      have hexp : (-(2 : ℂ) - 1) = ((-3 : ℤ) : ℂ) := by norm_num
      rw [hexp, Complex.cpow_intCast]; norm_num
    have hmem : ((1 / 2 : ℝ) : ℂ) ∈ Metric.eball 0
        (Complex.regularizedHGFunSeries {1, 1 - 2 - 1} {1 - 1}).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_one.mpr (by norm_num)).trans_le
        (Complex.radius_regularizedHGFunSeries_ge_one (by simp))
    have hsum : Complex.regularizedHGFun {1, 1 - 2 - 1} {1 - 1} ((1 / 2 : ℝ) : ℂ) =
        ∑' k : ℕ, ((1 / 2 : ℝ) : ℂ) ^ k *
          Complex.regularizedHGFunCoeff {1, 1 - 2 - 1} {1 - 1} k :=
      (hasSum_regularizedHGFun {1, 1 - 2 - 1} {1 - 1} hmem).tsum_eq.symm
    have hfin : (∑' k : ℕ, ((1 / 2 : ℝ) : ℂ) ^ k *
        Complex.regularizedHGFunCoeff {1, 1 - 2 - 1} {1 - 1} k) = -1 / 2 := by
      rw [tsum_eq_sum (s := Finset.range 3)]
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Complex.regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
          Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
        norm_num [ascPochhammer_succ_eval, Complex.Gamma_zero, Complex.Gamma_one,
          show Complex.Gamma 2 = 1 by simp]
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        have hzero : Complex.regularizedHGFunCoeff {1, 1 - 2 - 1} {1 - 1} k = 0 := by
          rw [Complex.regularizedHGFunCoeff_eq_zero_iff]
          exact Or.inl ⟨-2, by simp, 2, by omega, by norm_num⟩
        simpa [Multiset.insert_eq_cons] using hzero
    rw [hcp, hsum, hfin]; norm_num
  rw [hrhs] at hlim
  exact ⟨by simpa using hlim, by simp, by simp, one_ne_zero, by norm_num, by norm_num⟩

end Theorem41

end Papers.arxiv_2103_08367

end
