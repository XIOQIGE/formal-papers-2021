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

public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedCharlier
public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedMeixner
public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Papers.arxiv_2103_08367.Charlier
public import Papers.arxiv_2103_08367.ClosedForm

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Papers.arxiv_2103_08367.MehlerHeineQuadForm
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Mehler-Heine Asymptotics for Associated Charlier Polynomials and Associated Meixner-Pollaczek QF

Formalization of Theorem 4.2 (`\label{thm_MH_ACP}`, `\eqref{MH-ACP}`, `(4.11)-(4.12)`,
`main.tex:641-649`, proof `main.tex:1018-1107`), Dominici's classical Charlier specialization
(`γ = 0`, `(4.12)`), a pole counterexample at `γ - x ∈ ℤ_{≤ 0}` refuting the unregularized formula
at poles, Remark 4.1 (`(4.13)-(4.14)`, `main.tex:651-671`), and a joint non-vacuity witness, under
standard Lean axioms.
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

private lemma ascPochhammer_eval_add_split (a : ℂ) (m n : ℕ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m) := by
  have h1 : (X + (m : ℂ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℂ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_neg_natCast_eq {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer ℂ k).eval (-(n : ℂ)) = (-1 : ℂ) ^ k * ((n ! : ℂ) / ((n - k)! : ℂ)) := by
  have hch : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; rw [← hch]
  field_simp [Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]

private lemma ascPochhammer_eval_neg_natCast_ne_zero {j n : ℕ} (hjn : j ≤ n) :
    (ascPochhammer ℂ j).eval (-(n : ℂ)) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, h0⟩
  exact (lt_of_lt_of_le hk hjn).ne (Nat.cast_injective (by linear_combination -h0)).symm

private lemma norm_prod_sub_one_le {k : ℕ} {z : ℕ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ∀ j ∈ range k, ‖z j - 1‖ ≤ δ) :
    ‖∏ j ∈ range k, z j - 1‖ ≤ (1 + δ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_succ]
    have hzk : ‖z k - 1‖ ≤ δ := hz k (mem_range.mpr (Nat.lt_succ_self k))
    have hzk_norm : ‖z k‖ ≤ 1 + δ := by
      calc ‖z k‖ = ‖1 + (z k - 1)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖z k - 1‖ := norm_add_le _ _
        _ ≤ 1 + δ := by rw [norm_one]; linarith
    have hid : (∏ j ∈ range k, z j) * z k - 1 =
        (∏ j ∈ range k, z j - 1) * z k + (z k - 1) := by ring
    rw [hid]
    have h1 : ‖(∏ j ∈ range k, z j - 1) * z k‖ ≤ ((1 + δ) ^ k - 1) * (1 + δ) := by
      rw [norm_mul]
      exact mul_le_mul (ih fun j hj ↦ hz j (mem_range.mpr
        (Nat.lt_trans (mem_range.mp hj) (Nat.lt_succ_self k))))
        hzk_norm (norm_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
    calc ‖(∏ j ∈ range k, z j - 1) * z k + (z k - 1)‖
        ≤ ‖(∏ j ∈ range k, z j - 1) * z k‖ + ‖z k - 1‖ := norm_add_le _ _
      _ ≤ ((1 + δ) ^ k - 1) * (1 + δ) + δ := add_le_add h1 hzk
      _ = (1 + δ) ^ k * (1 + δ) - 1 := by ring

private lemma ascPochhammer_eval_eq_prod (a : ℂ) (m : ℕ) :
    (ascPochhammer ℂ m).eval a = ∏ i ∈ range m, (a + (i : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma differentiable_inv_Gamma : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfun : (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) =
      fun s : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-s) * (Complex.Gammaℂ s)⁻¹ := by
    ext s
    have hne : 2 * (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi))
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
    rw [Nat.cast_add, add_comm (m : ℂ) (K₀ : ℂ), ← add_assoc]
    exact hstep.trans (div_le_div_of_nonneg_right
      (norm_inv_Gamma_le_of_norm_le (by positivity) hnorm) (Nat.cast_nonneg _))

private lemma norm_ascPochhammer_div_factorial_le_two_pow {a : ℂ} {M : ℕ} (ha : ‖a‖ ≤ M) (r : ℕ) :
    ‖(ascPochhammer ℂ r).eval a‖ / (r ! : ℝ) ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ r := by
  have hprod : ‖(ascPochhammer ℂ r).eval a‖ ≤ ((M + r).descFactorial r : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ascPochhammer_succ_eval, norm_mul, show M + (r + 1) = M + r + 1 by omega,
        Nat.succ_descFactorial_succ, Nat.cast_mul, mul_comm ((M + r + 1 : ℕ) : ℝ)]
      refine mul_le_mul ih ?_ (norm_nonneg _) (Nat.cast_nonneg _)
      have := (norm_add_le a (r : ℂ)).trans (add_le_add ha (by rw [Complex.norm_natCast]))
      push_cast; linarith
  have hch : (M + r).descFactorial r ≤ r ! * 2 ^ (M + r) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ <|
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))).trans
        (Nat.sum_range_choose _).le
  rw [div_le_iff₀ (Nat.cast_pos.mpr r.factorial_pos), ← pow_add]
  exact hprod.trans (by exact_mod_cast hch.trans_eq (mul_comm _ _))

private lemma tendstoUniformlyOn_tsum_of_dominated {S : Set ℂ} {f : ℕ → ℂ → ℕ → ℂ}
    {g : ℂ → ℕ → ℂ} {bound : ℕ → ℝ} (hbound : Summable bound)
    (hterm : ∀ k : ℕ, TendstoUniformlyOn (fun n w ↦ f n w k) (fun w ↦ g w k) atTop S)
    (hle : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S, ∀ k : ℕ, ‖f n w k‖ ≤ bound k) :
    TendstoUniformlyOn (fun n w ↦ ∑' k : ℕ, f n w k) (fun w ↦ ∑' k : ℕ, g w k) atTop S := by
  have hg_le : ∀ w ∈ S, ∀ k : ℕ, ‖g w k‖ ≤ bound k := fun w hw k ↦
    le_of_tendsto (tendsto_norm.comp ((hterm k).tendsto_at hw)) (hle.mono fun _ hn ↦ hn w hw k)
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
    have hKK := hK K le_rfl
    rw [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] at hKK
    have htail_eq : (∑' k : ℕ, bound k) - (∑ k ∈ range K, bound k) = ∑' k : ℕ, bound (k + K) := by
      linarith [hsplit]
    rw [htail_eq] at hKK
    exact (le_abs_self _).trans_lt hKK
  have hfin : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S, ∀ k ∈ range K,
      dist (g w k) (f n w k) < ε / (4 * (K + 1)) := by
    have hall : ∀ k ∈ range K, ∀ᶠ n : ℕ in atTop, ∀ w ∈ S,
        dist (g w k) (f n w k) < ε / (4 * (K + 1)) := fun k _ ↦
      Metric.tendstoUniformlyOn_iff.mp (hterm k) (ε / (4 * (K + 1))) (by positivity)
    have hall' := (eventually_all_finset (range K)).mpr hall
    exact hall'.mono fun n hn w hw k hk ↦ hn k hk w hw
  filter_upwards [hle, hf_sum, hfin] with n hn_le hn_sum hn_fin w hw
  rw [dist_eq_norm, norm_sub_rev]
  have hsub_sum : Summable (fun k : ℕ ↦ f n w k - g w k) := (hn_sum w hw).sub (hg_sum w hw)
  rw [← (hn_sum w hw).tsum_sub (hg_sum w hw), ← hsub_sum.sum_add_tsum_nat_add K]
  have hhead : ‖∑ k ∈ range K, (f n w k - g w k)‖ ≤ ε / 4 := by
    calc ‖∑ k ∈ range K, (f n w k - g w k)‖
        ≤ ∑ k ∈ range K, ‖f n w k - g w k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range K, ε / (4 * ((K : ℝ) + 1)) := by
          refine sum_le_sum fun k hk ↦ ?_
          rw [← dist_eq_norm, dist_comm]; exact (hn_fin w hw k hk).le
      _ = (K : ℝ) * ε / (4 * ((K : ℝ) + 1)) := by simp [mul_div_assoc']
      _ ≤ ε / 4 := by
          have hK1 : (0 : ℝ) < 4 * ((K : ℝ) + 1) := by positivity
          rw [div_le_div_iff₀ hK1 (by norm_num)]; nlinarith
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

/-! ### Section 1: Theorem 4.2 (`\label{thm_MH_ACP}`, `\eqref{MH-ACP}`), Dominici, and Erratum -/

section Theorem42

private lemma differentiableOn_regularizedHGFun_assocCharlier_ball (a γ x : ℂ) :
    DifferentiableOn ℂ (fun w ↦ Complex.regularizedHGFun {-w} {γ - w} a) (Metric.ball x 1) := by
  let W : ℝ := ‖γ‖ + ‖x‖ + 1
  let K₀ : ℕ := Nat.ceil (W + 1)
  let CΓ : ℝ := Real.exp (2 * (W + K₀) * Real.log (1 + (W + K₀)) + 10 * (W + K₀))
  let M : ℕ := Nat.ceil (‖x‖ + 1)
  let u : ℕ → ℝ := fun k ↦ CΓ * (2 : ℝ) ^ M * (2 * ‖a‖) ^ k / ((k - K₀)! : ℝ)
  have hsum_u : Summable u := by
    have hsum0 : Summable (fun m : ℕ ↦ CΓ * (2 : ℝ) ^ M * (2 * ‖a‖) ^ (m + K₀) / (m ! : ℝ)) := by
      have hs := (Real.summable_pow_div_factorial (2 * ‖a‖)).mul_left
        (CΓ * (2 : ℝ) ^ M * (2 * ‖a‖) ^ K₀)
      refine hs.congr fun m ↦ ?_
      rw [pow_add]; ring
    rw [← summable_nat_add_iff K₀]
    refine hsum0.congr fun m ↦ ?_
    dsimp only [u]; rw [Nat.add_sub_cancel]
  have hle : ∀ k : ℕ, ∀ w ∈ Metric.ball x 1,
      ‖a ^ k * Complex.regularizedHGFunCoeff {-w} {γ - w} k‖ ≤ u k := by
    intro k w hw
    have hw_norm : ‖w‖ ≤ ‖x‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      calc ‖w‖ = ‖x + (w - x)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖w - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by linarith
    have hgw_norm : ‖γ - w‖ ≤ W := (norm_sub_le _ _).trans (by dsimp [W]; linarith)
    have hgam := norm_inv_Gamma_add_nat_le_of_norm_le (by positivity : 0 ≤ W) hgw_norm k
    dsimp only at hgam
    have hpoch := norm_ascPochhammer_div_factorial_le_two_pow
      ((norm_neg w).trans_le (hw_norm.trans (Nat.le_ceil (‖x‖ + 1)))) k
    have hcoeff_eq : Complex.regularizedHGFunCoeff {-w} {γ - w} k =
        (ascPochhammer ℂ k).eval (-w) / (k ! : ℂ) * (Complex.Gamma (γ - w + k))⁻¹ := by
      simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
      ring
    rw [hcoeff_eq, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hCΓ_nn : 0 ≤ CΓ := Real.exp_pos _ |>.le
    calc ‖a‖ ^ k * (‖(ascPochhammer ℂ k).eval (-w)‖ / (k ! : ℝ) * ‖(Complex.Gamma (γ - w + k))⁻¹‖)
        ≤ ‖a‖ ^ k * (((2 : ℝ) ^ M * (2 : ℝ) ^ k) * (CΓ / ((k - K₀)! : ℝ))) := by gcongr
      _ = u k := by dsimp only [u]; rw [mul_pow]; ring
  have htsum : ∀ w ∈ Metric.ball x 1, Complex.regularizedHGFun {-w} {γ - w} a =
      ∑' k : ℕ, a ^ k * Complex.regularizedHGFunCoeff {-w} {γ - w} k := fun w _ ↦ by
    have hhas := (Complex.hasSum_regularizedHGFun (a := {-w}) (b := {γ - w}) (by simp) a).congr_fun
      fun k ↦ mul_comm _ _
    exact hhas.tsum_eq.symm
  refine (Complex.differentiableOn_tsum_of_summable_norm hsum_u (fun k ↦ ?_)
    Metric.isOpen_ball (fun k w hw ↦ hle k w hw)).congr htsum
  have hp_diff : Differentiable ℂ (fun w : ℂ ↦ (ascPochhammer ℂ k).eval (-w)) := by
    induction k with
    | zero => simp [differentiable_const]
    | succ m ih =>
      simp_rw [ascPochhammer_succ_eval]
      exact ih.mul (differentiable_id.neg.add (differentiable_const _))
  have hg_diff : Differentiable ℂ (fun w : ℂ ↦ (Complex.Gamma (γ - w + k))⁻¹) :=
    differentiable_inv_Gamma.comp (((differentiable_const γ).sub differentiable_id).add
      (differentiable_const _))
  have hfun : (fun w : ℂ ↦ a ^ k * Complex.regularizedHGFunCoeff {-w} {γ - w} k) =
      fun w : ℂ ↦ a ^ k * ((ascPochhammer ℂ k).eval (-w) / (k ! : ℂ) *
        (Complex.Gamma (γ - w + k))⁻¹) := by
    ext w
    simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
    ring
  rw [hfun]
  exact (((hp_diff.div_const _).mul hg_diff).const_mul _).differentiableOn

private noncomputable def charlierTerm (a γ : ℂ) (n : ℕ) (w : ℂ) (k : ℕ) : ℂ :=
  if k ≤ n then
    (a ^ k / ((k ! : ℂ) * Complex.Gamma (γ - w))) *
      ((ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
        (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w)) *
      ∑ j ∈ range (k + 1),
        ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
          (ascPochhammer ℂ j).eval (γ - w))
  else 0

private lemma assocCharlier_scaled_eq_tsum {a : ℂ} (ha : a ≠ 0) (γ w : ℂ)
    (hw_int : ∀ m : ℤ, γ - w - (m : ℂ) ≠ 0) (n : ℕ) :
    a ^ n / Complex.Gamma (n + γ - w) * (assocCharlier a γ n).eval w =
      ∑' k : ℕ, charlierTerm a γ n w k := by
  have htsum : (∑' k : ℕ, charlierTerm a γ n w k) = ∑ k ∈ range (n + 1), charlierTerm a γ n w k :=
    tsum_eq_sum fun k hk ↦ by
      dsimp only [charlierTerm]
      split_ifs with h
      · exact absurd h (by rw [mem_range] at hk; omega)
      · rfl
  rw [htsum, eval_assocCharlier_eq_closedForm_second_poleFree ha γ w n, mul_sum,
    ← Finset.sum_range_reflect (fun k ↦ a ^ n / Complex.Gamma (n + γ - w) *
      ((-a)⁻¹ ^ k * ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (k ! : ℂ)) *
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n) *
            (ascPochhammer ℂ (k - j)).eval (γ - w + j)) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ))))) (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hk_eq : n + 1 - 1 - k = n - k := by omega
  rw [hk_eq]
  simp only [charlierTerm, hkn, ↓reduceIte]
  let m₀ : ℕ := min k (n - k)
  have hm₀_k : m₀ ≤ k := min_le_left k (n - k)
  have hm₀_nk : m₀ ≤ n - k := min_le_right k (n - k)
  have hL_sub :
      (∑ j ∈ range (n - k + 1),
        ((ascPochhammer ℂ j).eval (-((n - k : ℕ) : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval (((n - k : ℕ) : ℂ) - n) *
          (ascPochhammer ℂ (n - k - j)).eval (γ - w + j)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)))) =
      ∑ j ∈ range (m₀ + 1),
        ((ascPochhammer ℂ j).eval (-((n - k : ℕ) : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval (((n - k : ℕ) : ℂ) - n) *
          (ascPochhammer ℂ (n - k - j)).eval (γ - w + j)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ))) := by
    refine (Finset.sum_subset (range_mono (by omega)) fun j hj hj' ↦ ?_).symm
    rw [mem_range] at hj hj'
    have hkj : k < j := by omega
    have hnk_cast : ((n - k : ℕ) : ℂ) - (n : ℂ) = -(k : ℂ) := by
      rw [Nat.cast_sub hkn]; ring
    have hzero : (ascPochhammer ℂ j).eval (-(k : ℂ)) = 0 :=
      (ascPochhammer_eval_eq_zero_iff (R := ℂ) (n := j) (r := -(k : ℂ))).mpr ⟨k, hkj, by simp⟩
    simp [hnk_cast, hzero]
  have hR_sub :
      (∑ j ∈ range (k + 1),
        ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) * (ascPochhammer ℂ j).eval (γ - w))) =
      ∑ j ∈ range (m₀ + 1),
        ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) * (ascPochhammer ℂ j).eval (γ - w)) := by
    refine (Finset.sum_subset (range_mono (by omega)) fun j hj hj' ↦ ?_).symm
    rw [mem_range] at hj hj'
    have hnkj : n - k < j := by omega
    have hkn_cast : (k : ℂ) - (n : ℂ) = -((n - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub hkn]; ring
    have hzero : (ascPochhammer ℂ j).eval (-((n - k : ℕ) : ℂ)) = 0 :=
      (ascPochhammer_eval_eq_zero_iff (R := ℂ) (n := j) (r := -((n - k : ℕ) : ℂ))).mpr
        ⟨n - k, hnkj, by simp⟩
    simp [hkn_cast, hzero]
  rw [hL_sub, hR_sub, mul_sum, mul_sum, mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjk : j ≤ k := hj_le.trans hm₀_k
  have hjnk : j ≤ n - k := hj_le.trans hm₀_nk
  have hjn : j ≤ n := hjnk.trans (Nat.sub_le n k)
  have hγw_nat : ∀ r : ℕ, γ - w ≠ -(r : ℂ) := fun r h0 ↦
    hw_int (-(r : ℤ)) (by push_cast; exact sub_eq_zero.mpr (by linear_combination h0))
  have hgam_w_ne : Complex.Gamma (γ - w) ≠ 0 := Complex.Gamma_ne_zero hγw_nat
  have hgam_n_ne : Complex.Gamma (n + γ - w) ≠ 0 := Complex.Gamma_ne_zero fun r h0 ↦
    hw_int (-((n + r : ℕ) : ℤ)) (by push_cast; linear_combination h0)
  have hgam_n : Complex.Gamma (n + γ - w) =
      (ascPochhammer ℂ j).eval (γ - w) * (ascPochhammer ℂ (n - k - j)).eval (γ - w + j) *
        (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w) * Complex.Gamma (γ - w) := by
    have hgn : Complex.Gamma (γ - w + n) =
        (ascPochhammer ℂ n).eval (γ - w) * Complex.Gamma (γ - w) :=
      (div_eq_iff hgam_w_ne).mp (Complex.Gamma_add_nat_div_Gamma_eq (n := n) (γ - w) hγw_nat)
    rw [add_comm, ← add_sub_assoc] at hgn
    have hsplit1 := ascPochhammer_eval_add_split (γ - w) (n - k) k
    rw [Nat.sub_add_cancel hkn, Nat.cast_sub hkn] at hsplit1
    have hsplit2 := ascPochhammer_eval_add_split (γ - w) j (n - k - j)
    rw [Nat.add_sub_of_le hjnk] at hsplit2
    rw [hgn, hsplit1, hsplit2]
    congr 1; congr 1; congr 1; ring
  have hpoch_k : (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_int (fun r h0 ↦ hw_int (r - ((n - k : ℕ) : ℤ)) (by
      push_cast; rw [Nat.cast_sub hkn]; linear_combination h0)) k
  have hpoch_j := ascPochhammer_eval_ne_zero_of_int hw_int j
  have hpoch_jn := ascPochhammer_eval_neg_natCast_ne_zero hjn
  have hpow_a : a ^ n * (-a)⁻¹ ^ (n - k) = (-1 : ℂ) ^ (n - k) * a ^ k := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hkn
    rw [hm, Nat.add_sub_cancel_right, pow_add, inv_pow,
      show (-a) ^ m = (-1 : ℂ) ^ m * a ^ m by rw [← mul_pow]; congr 1; ring]
    have h1ne : (-1 : ℂ) ≠ 0 := by norm_num
    field_simp [pow_ne_zero m ha, pow_ne_zero m h1ne]
    rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hpoch_nk := ascPochhammer_neg_natCast_eq (Nat.sub_le n k)
  rw [Nat.sub_sub_self hkn] at hpoch_nk
  have hfac_n : (n ! : ℂ) = ((n - k)! : ℂ) * (ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) := by
    have hs := ascPochhammer_eval_add_split (1 : ℂ) (n - k) k
    rw [Nat.sub_add_cancel hkn, ascPochhammer_eval_one, ascPochhammer_eval_one] at hs
    rw [hs]; congr 2; push_cast; ring
  have hnk_cast : ((n - k : ℕ) : ℂ) - (n : ℂ) = -(k : ℂ) := by rw [Nat.cast_sub hkn]; ring
  have hkn_cast : (k : ℂ) - (n : ℂ) = -((n - k : ℕ) : ℂ) := by rw [Nat.cast_sub hkn]; ring
  have hsign : (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ (n - k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hnkj_ne : (ascPochhammer ℂ (n - k - j)).eval (γ - w + j) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_int (fun r h0 ↦
      hw_int (r - (j : ℤ)) (by push_cast; linear_combination h0)) (n - k - j)
  rw [hgam_n, hnk_cast]
  have hf1 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hf2 : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hf3 : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  calc (a ^ n / ((ascPochhammer ℂ j).eval (γ - w) *
          (ascPochhammer ℂ (n - k - j)).eval (γ - w + j) *
          (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w) * Complex.Gamma (γ - w))) *
        ((-a)⁻¹ ^ (n - k) * ((ascPochhammer ℂ (n - k)).eval (-(n : ℂ)) / ((n - k)! : ℂ)) *
          (((ascPochhammer ℂ j).eval (-((n - k : ℕ) : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval (-(k : ℂ)) *
            (ascPochhammer ℂ (n - k - j)).eval (γ - w + j)) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)))))
      = ((a ^ n * (-a)⁻¹ ^ (n - k)) * (ascPochhammer ℂ (n - k)).eval (-(n : ℂ))) *
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n)) *
          (ascPochhammer ℂ (n - k - j)).eval (γ - w + j) /
          (((ascPochhammer ℂ j).eval (γ - w) *
            (ascPochhammer ℂ (n - k - j)).eval (γ - w + j) *
            (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w) * Complex.Gamma (γ - w)) *
            ((n - k)! : ℂ) * ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)))) := by
          rw [hkn_cast]; ring
    _ = (a ^ k / ((k ! : ℂ) * Complex.Gamma (γ - w))) *
          ((ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w)) *
          (((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
              (ascPochhammer ℂ j).eval (γ - w))) := by
          rw [hpow_a, hpoch_nk]
          have hsign_mul : (-1 : ℂ) ^ (n - k) * a ^ k * ((-1 : ℂ) ^ (n -
            k) * ((n ! : ℂ) / (k ! : ℂ))) =
              a ^ k * ((n ! : ℂ) / (k ! : ℂ)) := by
            calc _ = ((-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ (n -
              k)) * (a ^ k * ((n ! : ℂ) / (k ! : ℂ))) := by ring
              _ = a ^ k * ((n ! : ℂ) / (k ! : ℂ)) := by rw [hsign, one_mul]
          rw [hsign_mul, hfac_n]
          field_simp [hgam_w_ne, hpoch_k, hpoch_j, hpoch_jn, hnkj_ne, hf1, hf2, hf3]

private lemma chuVandermonde_charlier_limit (γ w : ℂ) (hw_int : ∀ m : ℤ, γ - w - (m : ℂ) ≠ 0)
    (k : ℕ) :
    (k ! : ℂ)⁻¹ * (Complex.Gamma (γ - w))⁻¹ *
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)) =
      Complex.regularizedHGFunCoeff {-w} {γ - w} k := by
  have hγw_nat : ∀ r : ℕ, γ - w ≠ -(r : ℂ) := fun r h0 ↦
    hw_int (-(r : ℤ)) (by push_cast; linear_combination h0)
  have hgam_w_ne : Complex.Gamma (γ - w) ≠ 0 := Complex.Gamma_ne_zero hγw_nat
  have hpoch_k_ne : (ascPochhammer ℂ k).eval (γ - w) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_int hw_int k
  have hsum_id : ∑ j ∈ range (k + 1),
      ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)) =
      (ascPochhammer ℂ k).eval (-w) / (ascPochhammer ℂ k).eval (γ - w) := by
    rw [eq_div_iff hpoch_k_ne, sum_mul]
    have hcv := sum_choose_neg_one_pow_ascPochhammer (-w) (γ - w) k
    rw [show (γ - w) - (-w) = γ by ring] at hcv
    rw [← hcv]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpoch_j_ne := ascPochhammer_eval_ne_zero_of_int hw_int j
    have hneg_k := ascPochhammer_neg_natCast_eq hjk
    have hch : (k.choose j : ℂ) * (j ! : ℂ) * ((k - j)! : ℂ) = (k ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hsplit := ascPochhammer_eval_add_split (γ - w) j (k - j)
    rw [Nat.add_sub_of_le hjk] at hsplit
    rw [hsplit, hneg_k]
    field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero, hpoch_j_ne]
    rw [← hch]; ring
  have hgam_k : Complex.Gamma (γ - w + k) =
      (ascPochhammer ℂ k).eval (γ - w) * Complex.Gamma (γ - w) :=
    (div_eq_iff hgam_w_ne).mp (Complex.Gamma_add_nat_div_Gamma_eq (n := k) (γ - w) hγw_nat)
  have hcoeff : Complex.regularizedHGFunCoeff {-w} {γ - w} k =
      (ascPochhammer ℂ k).eval (-w) / (k ! : ℂ) * (Complex.Gamma (γ - w + k))⁻¹ := by
    simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
    ring
  rw [hsum_id, hcoeff, hgam_k]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hgam_w_ne, hpoch_k_ne]

private lemma tendstoUniformlyOn_charlierTerm {a γ : ℂ} {S : Set ℂ} {W₀ δ : ℝ} (hδ : 0 < δ)
    (hS_bd : ∀ w ∈ S, ‖w‖ ≤ W₀) (hS_sep : ∀ w ∈ S, ∀ m : ℤ, δ ≤ ‖γ - w - (m : ℂ)‖)
    (k : ℕ) :
    TendstoUniformlyOn (fun n w ↦ charlierTerm a γ n w k)
      (fun w ↦ a ^ k * Complex.regularizedHGFunCoeff {-w} {γ - w} k) atTop S := by
  have hw_int : ∀ w ∈ S, ∀ m : ℤ, γ - w - (m : ℂ) ≠ 0 := fun w hw m ↦
    norm_pos_iff.mp (hδ.trans_le (hS_sep w hw m))
  let W : ℝ := ‖γ‖ + max W₀ 0
  let CΓ₀ : ℝ := Real.exp (2 * W * Real.log (1 + W) + 10 * W)
  have hCΓ₀ : ∀ w ∈ S, ‖(Complex.Gamma (γ - w))⁻¹‖ ≤ CΓ₀ := fun w hw ↦
    norm_inv_Gamma_le_of_norm_le (by positivity)
      ((norm_sub_le γ w).trans (add_le_add_right ((hS_bd w hw).trans (le_max_left W₀ 0)) ‖γ‖))
  have hpref_unif : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) ↦
        (ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
          (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w))
      (fun _ ↦ 1) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let N₁ : ℕ := Nat.ceil (W + (k : ℝ) + 2)
    have htend0 : Tendsto (fun n : ℕ ↦ (1 + (1 + W) / ((n : ℝ) - (k : ℝ) - W)) ^ k - 1)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - ((k : ℝ) + W)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-((k : ℝ) + W)) tendsto_natCast_atTop_atTop
      have hdiv0 : Tendsto (fun n : ℕ ↦ (1 + W) / ((n : ℝ) - (k : ℝ) - W)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hsub.congr fun n ↦ by ring)
      simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).add
        hdiv0).pow k).sub_const (1 : ℝ)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend0 ε hε
    refine eventually_atTop.mpr ⟨max (max N₁ N₂) k, fun n hn w hw ↦ ?_⟩
    have hn1 : W + (k : ℝ) + 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (hn.trans' (le_trans (le_max_left _ _) (le_max_left _ _))))
    have hkn : k ≤ n := hn.trans' (le_max_right _ _)
    have hn2 := hN₂ n (hn.trans' (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hden_pos : 0 < (n : ℝ) - (k : ℝ) - W := by linarith
    have hbase : 1 ≤ 1 + (1 + W) / ((n : ℝ) - (k : ℝ) - W) :=
      le_add_of_nonneg_right (div_nonneg (by positivity) hden_pos.le)
    rw [dist_zero_right, Real.norm_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hbase))] at hn2
    have hrew : (ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
        (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w) =
        ∏ i ∈ range k, (((n - k + 1 + i : ℕ) : ℂ) / ((n : ℂ) - k + γ - w + (i : ℂ))) := by
      rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1; push_cast; ring
    rw [dist_eq_norm, norm_sub_rev, hrew]
    refine (norm_prod_sub_one_le (div_nonneg (by positivity) hden_pos.le) fun i _ ↦ ?_).trans_lt hn2
    have hden_ge : (n : ℝ) - (k : ℝ) - W ≤ ‖(n : ℂ) - k + γ - w + (i : ℂ)‖ := by
      have htri := norm_sub_norm_le ((n - k + i : ℕ) : ℂ) (-(γ - w))
      have hid_c : ((n - k + i : ℕ) : ℂ) - (-(γ - w)) = (n : ℂ) - k + γ - w + (i : ℂ) := by
        rw [Nat.cast_add, Nat.cast_sub hkn]; ring
      rw [hid_c, Complex.norm_natCast, norm_neg, Nat.cast_add, Nat.cast_sub hkn] at htri
      have hgw : ‖γ - w‖ ≤ W :=
        (norm_sub_le γ w).trans (add_le_add_right ((hS_bd w hw).trans (le_max_left W₀ 0)) ‖γ‖)
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have hne : (n : ℂ) - k + γ - w + (i : ℂ) ≠ 0 := norm_pos_iff.mp (hden_pos.trans_le hden_ge)
    have hdiff_i : ((n - k + 1 + i : ℕ) : ℂ) / ((n : ℂ) - k + γ - w + (i : ℂ)) - 1 =
        (1 - (γ - w)) / ((n : ℂ) - k + γ - w + (i : ℂ)) := by
      have hsub_n : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := Nat.cast_sub hkn
      push_cast; rw [hsub_n]; field_simp [hne]; ring
    rw [hdiff_i, norm_div]
    have hgw : ‖γ - w‖ ≤ W :=
      (norm_sub_le γ w).trans (add_le_add_right ((hS_bd w hw).trans (le_max_left W₀ 0)) ‖γ‖)
    have hnum_le : ‖1 - (γ - w)‖ ≤ 1 + W :=
      (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_right hgw 1)
    exact div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  have hsum_unif : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) ↦
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
            (ascPochhammer ℂ j).eval (γ - w)))
      (fun w ↦
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)))
      atTop S := by
    have hterm_j : ∀ j ∈ range (k + 1),
        TendstoUniformlyOn
          (fun (n : ℕ) (w : ℂ) ↦
            ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
              (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
              (ascPochhammer ℂ j).eval (γ - w)))
          (fun w ↦ ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)))
          atTop S := by
      intro j hj
      let Mj : ℝ := ‖(ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ‖ /
        ((j ! : ℝ) * δ ^ j) + 1
      have hMj_pos : 0 < Mj := by positivity
      have hratio_n : Tendsto (fun n : ℕ ↦
          (ascPochhammer ℂ j).eval ((k : ℂ) - n) / (ascPochhammer ℂ j).eval (-(n : ℂ)))
          atTop (𝓝 1) := by
        have h1 : ∀ n : ℕ, (ascPochhammer ℂ j).eval ((k : ℂ) - n) /
            (ascPochhammer ℂ j).eval (-(n : ℂ)) =
            ∏ i ∈ range j, (((k : ℂ) - n + (i : ℂ)) / (-(n : ℂ) + (i : ℂ))) := fun n ↦ by
          rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ← Finset.prod_div_distrib]
        have hterm_i : ∀ i ∈ range j,
            Tendsto (fun n : ℕ ↦ ((k : ℂ) - n + (i : ℂ)) / (-(n : ℂ) + (i : ℂ)))
              atTop (𝓝 1) := fun i _ ↦ by
          have hev : (fun n : ℕ ↦ (((k : ℂ) + i) * (n : ℂ)⁻¹ - 1) / ((i : ℂ) * (n : ℂ)⁻¹ - 1))
              =ᶠ[atTop] fun n : ℕ ↦ ((k : ℂ) - n + (i : ℂ)) / (-(n : ℂ) + (i : ℂ)) := by
            refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
            have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn0]; ring
          refine Tendsto.congr' hev ?_
          have hinvR : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have hinv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) :=
            ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hinvR).congr
              fun n ↦ by simp
          have hnum : Tendsto (fun n : ℕ ↦ ((k : ℂ) + i) * (n : ℂ)⁻¹ - 1) atTop (𝓝 (-1)) := by
            simpa using ((tendsto_const_nhds (x := (k : ℂ) + i)).mul hinv).sub_const (1 : ℂ)
          have hden : Tendsto (fun n : ℕ ↦ (i : ℂ) * (n : ℂ)⁻¹ - 1) atTop (𝓝 (-1)) := by
            simpa using ((tendsto_const_nhds (x := (i : ℂ))).mul hinv).sub_const (1 : ℂ)
          have hdiv := hnum.div hden (by norm_num)
          rw [show (-1 : ℂ) / -1 = 1 by norm_num] at hdiv
          exact hdiv
        simp_rw [h1]
        have hprod_lim : ∀ m : ℕ,
            (∀ i ∈ range m, Tendsto (fun n : ℕ ↦ ((k : ℂ) - n + (i : ℂ)) / (-(n : ℂ) + (i : ℂ)))
              atTop (𝓝 1)) →
            Tendsto (fun n : ℕ ↦ ∏ i ∈ range m, ((k : ℂ) - n + (i : ℂ)) / (-(n : ℂ) + (i : ℂ)))
              atTop (𝓝 1) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            simp_rw [prod_range_succ]
            simpa using (ih fun i hi ↦ hm i (mem_range.mpr
              (Nat.lt_trans (mem_range.mp hi) (Nat.lt_succ_self m)))).mul
              (hm m (mem_range.mpr (Nat.lt_succ_self m)))
        exact hprod_lim j hterm_i
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hratio_n (ε / Mj) (by positivity)
      refine eventually_atTop.mpr ⟨max N j, fun n hn w hw ↦ ?_⟩
      have hdn : dist ((ascPochhammer ℂ j).eval ((k : ℂ) - n) /
          (ascPochhammer ℂ j).eval (-(n : ℂ))) 1 < ε / Mj :=
        hN n (hn.trans' (le_max_left _ _))
      rw [dist_eq_norm] at hdn ⊢
      have hpoch_j_ne := ascPochhammer_eval_ne_zero_of_int (hw_int w hw) j
      have hpoch_jn := ascPochhammer_eval_neg_natCast_ne_zero (hn.trans' (le_max_right _ _))
      have hfac_j : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hdiff_eq :
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)) -
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
              (ascPochhammer ℂ j).eval (γ - w)) =
          (((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w))) *
            (1 - (ascPochhammer ℂ j).eval ((k : ℂ) - n) /
              (ascPochhammer ℂ j).eval (-(n : ℂ))) := by
        field_simp [hpoch_j_ne, hpoch_jn, hfac_j]
      have hden_ge : δ ^ j ≤ ‖(ascPochhammer ℂ j).eval (γ - w)‖ := by
        rw [ascPochhammer_eval_eq_prod, Complex.norm_prod]
        calc δ ^ j = ∏ _i ∈ range j, δ := by simp
          _ ≤ ∏ i ∈ range j, ‖γ - w + (i : ℂ)‖ := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun i _ ↦ ?_
              have := hS_sep w hw (-(i : ℤ))
              simpa [sub_neg_eq_add] using this
      have hbd_c : ‖((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w))‖ ≤ Mj := by
        rw [norm_div, norm_mul (j ! : ℂ), Complex.norm_natCast]
        have hdiv_le : ‖(ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ‖ /
            ((j ! : ℝ) * ‖(ascPochhammer ℂ j).eval (γ - w)‖) ≤
            ‖(ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ‖ /
              ((j ! : ℝ) * δ ^ j) := by
          gcongr
        linarith
      rw [hdiff_eq, norm_mul, norm_sub_rev]
      exact (mul_lt_mul_of_nonneg_of_pos' hbd_c hdn (norm_nonneg _) hMj_pos).trans_eq
        (mul_div_cancel₀ ε hMj_pos.ne')
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hall : ∀ j ∈ range (k + 1), ∀ᶠ n : ℕ in atTop, ∀ w ∈ S,
        dist (((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)))
          (((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
            (ascPochhammer ℂ j).eval (γ - w))) < ε / ((k : ℝ) + 1) := fun j hj ↦
      Metric.tendstoUniformlyOn_iff.mp (hterm_j j hj) (ε / ((k : ℝ) + 1)) (by positivity)
    filter_upwards [(eventually_all_finset (range (k + 1))).mpr hall] with n hn w hw
    rw [dist_eq_norm, ← sum_sub_distrib]
    calc ‖∑ j ∈ range (k + 1), _‖
        ≤ ∑ j ∈ range (k + 1), ‖_‖ := norm_sum_le _ _
      _ < ∑ _j ∈ range (k + 1), ε / ((k : ℝ) + 1) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (Nat.succ_pos k)⟩ fun j hj ↦ ?_
          rw [← dist_eq_norm]; exact hn j hj w hw
      _ = ε := by simp; field_simp
  have hsum_bd : ∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ w ∈ S,
      ‖∑ j ∈ range (k + 1), ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w))‖ ≤ M_s := by
    let Ms : ℝ := ∑ j ∈ range (k + 1),
      ‖(ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ‖ / ((j ! : ℝ) * δ ^ j)
    refine ⟨Ms, sum_nonneg fun _ _ ↦ by positivity, fun w hw ↦ ?_⟩
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_div, norm_mul (j ! : ℂ), Complex.norm_natCast]
    have hden_ge : δ ^ j ≤ ‖(ascPochhammer ℂ j).eval (γ - w)‖ := by
      rw [ascPochhammer_eval_eq_prod, Complex.norm_prod]
      calc δ ^ j = ∏ _i ∈ range j, δ := by simp
        _ ≤ ∏ i ∈ range j, ‖γ - w + (i : ℂ)‖ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun i _ ↦ ?_
            have := hS_sep w hw (-(i : ℤ))
            simpa [sub_neg_eq_add] using this
    gcongr
  obtain ⟨Ms, hMs0, hMs_bd⟩ := hsum_bd
  have hprod_unif : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) ↦
        ((ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
          (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w)) *
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
            (ascPochhammer ℂ j).eval (γ - w)))
      (fun w ↦
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)))
      atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hpref_unif hsum_unif ⊢
    intro ε hε
    let Mtot : ℝ := 2 + Ms
    have hMtot_pos : 0 < Mtot := by positivity
    filter_upwards [hpref_unif (ε / (2 * Mtot)) (by positivity),
      hsum_unif (ε / 2) (by positivity),
      hsum_unif 1 zero_lt_one] with n hn1 hn2 hn3 w hw
    have hd1 := hn1 w hw
    have hd2 := hn2 w hw
    have hd3 := hn3 w hw
    rw [dist_eq_norm, norm_sub_rev] at hd1 hd2 hd3 ⊢
    have hsum_n_bd : ‖∑ j ∈ range (k + 1),
        ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
          (ascPochhammer ℂ j).eval (γ - w))‖ ≤ Mtot := by
      have htri := norm_add_le
        ((∑ j ∈ range (k + 1), ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
            (ascPochhammer ℂ j).eval (γ - w))) -
          ∑ j ∈ range (k + 1), ((ascPochhammer ℂ j).eval (-(k : ℂ)) *
            (ascPochhammer ℂ j).eval γ) / ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)))
        (∑ j ∈ range (k + 1), ((ascPochhammer ℂ j).eval (-(k : ℂ)) *
          (ascPochhammer ℂ j).eval γ) / ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)))
      rw [sub_add_cancel] at htri
      have := hMs_bd w hw
      dsimp only [Mtot]; linarith
    set A := (ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
      (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w)
    set B := ∑ j ∈ range (k + 1), ((ascPochhammer ℂ j).eval (-(k : ℂ)) *
      (ascPochhammer ℂ j).eval γ * (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
      ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) * (ascPochhammer ℂ j).eval (γ - w))
    set B₀ := ∑ j ∈ range (k + 1), ((ascPochhammer ℂ j).eval (-(k : ℂ)) *
      (ascPochhammer ℂ j).eval γ) / ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w))
    have hid : A * B - B₀ = (A - 1) * B + (B - B₀) := by ring
    rw [hid]
    have hmul : ‖(A - 1) * B‖ ≤ (ε / (2 * Mtot)) * Mtot := by
      rw [norm_mul]
      exact mul_le_mul hd1.le hsum_n_bd (norm_nonneg _) (by positivity)
    have hcancel_half : (ε / (2 * Mtot)) * Mtot = ε / 2 := by field_simp [hMtot_pos.ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  let Cp : ℝ := ‖a ^ k / (k ! : ℂ)‖ * CΓ₀ + 1
  have hCp_pos : 0 < Cp := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hprod_unif ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hprod_unif (ε / Cp) (by positivity))
  refine eventually_atTop.mpr ⟨max N k, fun n hn w hw ↦ ?_⟩
  have hkn : k ≤ n := hn.trans' (le_max_right _ _)
  have hchar : charlierTerm a γ n w k =
      (a ^ k / ((k ! : ℂ) * Complex.Gamma (γ - w))) *
        (((ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
          (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w)) *
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
            (ascPochhammer ℂ j).eval (γ - w))) := by
    simp only [charlierTerm, hkn, ↓reduceIte]; ring
  have hlim : a ^ k * Complex.regularizedHGFunCoeff {-w} {γ - w} k =
      (a ^ k / ((k ! : ℂ) * Complex.Gamma (γ - w))) *
        ∑ j ∈ range (k + 1),
          ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ - w)) := by
    rw [← chuVandermonde_charlier_limit γ w (hw_int w hw) k]; ring
  rw [dist_eq_norm, hchar, hlim, ← mul_sub, norm_mul]
  have h1 : ‖a ^ k / ((k ! : ℂ) * Complex.Gamma (γ - w))‖ ≤ Cp := by
    rw [show a ^ k / ((k ! : ℂ) * Complex.Gamma (γ - w)) =
      (a ^ k / (k ! : ℂ)) * (Complex.Gamma (γ - w))⁻¹ by ring, norm_mul]
    have := mul_le_mul_of_nonneg_left (hCΓ₀ w hw) (norm_nonneg (a ^ k / (k ! : ℂ)))
    linarith
  have h2 := hN n (hn.trans' (le_max_left _ _)) w hw
  rw [dist_eq_norm] at h2
  exact (mul_lt_mul_of_nonneg_of_pos' h1 h2 (norm_nonneg _) hCp_pos).trans_eq
    (mul_div_cancel₀ ε hCp_pos.ne')

private lemma charlierTerm_bound (a γ : ℂ) {S : Set ℂ} {W₀ δ : ℝ} (hδ : 0 < δ)
    (hS_bd : ∀ w ∈ S, ‖w‖ ≤ W₀) (hS_sep : ∀ w ∈ S, ∀ m : ℤ, δ ≤ ‖γ - w - (m : ℂ)‖) :
    ∃ bound : ℕ → ℝ, Summable bound ∧
      ∀ n : ℕ, ∀ w ∈ S, ∀ k : ℕ, ‖charlierTerm a γ n w k‖ ≤ bound k := by
  let W : ℝ := ‖γ‖ + max W₀ 0
  let N₀ : ℕ := Nat.ceil (W + 1)
  let L₁ : ℝ := max 3 ((2 * (N₀ : ℝ)) / δ)
  let L₂ : ℝ := max 3 ((‖γ‖ + 2 * (N₀ : ℝ)) / δ)
  let CΓ₀ : ℝ := Real.exp (2 * W * Real.log (1 + W) + 10 * W)
  let bound : ℕ → ℝ := fun k ↦ CΓ₀ * (‖a‖ * L₁ * (L₂ + 1)) ^ k / (k ! : ℝ)
  have hbound : Summable bound := by
    have hs := (Real.summable_pow_div_factorial (‖a‖ * L₁ * (L₂ + 1))).mul_left CΓ₀
    refine hs.congr fun k ↦ ?_; dsimp only [bound]; ring
  refine ⟨bound, hbound, fun n w hw k ↦ ?_⟩
  by_cases hkn : k ≤ n
  · have hgw_norm : ‖γ - w‖ ≤ W :=
      (norm_sub_le γ w).trans (add_le_add_right ((hS_bd w hw).trans (le_max_left W₀ 0)) ‖γ‖)
    have hCΓ : ‖(Complex.Gamma (γ - w))⁻¹‖ ≤ CΓ₀ :=
      norm_inv_Gamma_le_of_norm_le (by positivity) hgw_norm
    have hL₁_ge1 : 1 ≤ L₁ := le_trans (by norm_num) (le_max_left 3 _)
    have hL₂_nn : 0 ≤ L₂ := by positivity
    have hpref : ‖(ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
        (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w)‖ ≤ L₁ ^ k := by
      have hrew : (ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
          (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w) =
          ∏ i ∈ range k, (((n - k + i + 1 : ℕ) : ℂ) / ((n - k + i : ℕ) + (γ - w))) := by
        rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hsub_n : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := Nat.cast_sub hkn
        push_cast; rw [hsub_n]; congr 1 <;> ring
      rw [hrew, Complex.norm_prod]
      calc ∏ i ∈ range k, ‖((n - k + i + 1 : ℕ) : ℂ) / ((n - k + i : ℕ) + (γ - w))‖
          ≤ ∏ _i ∈ range k, L₁ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            rw [norm_div, Complex.norm_natCast]
            set m : ℕ := n - k + i
            by_cases hm : m < 2 * N₀
            · refine le_trans ?_ (le_max_right 3 _)
              have hnum : ((m + 1 : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hm
              have hden : δ ≤ ‖(m : ℂ) + (γ - w)‖ := by
                have := hS_sep w hw (-(m : ℤ))
                simpa [sub_neg_eq_add, add_comm] using this
              exact div_le_div₀ (by positivity) hnum hδ hden
            · push Not at hm
              refine le_trans ?_ (le_max_left 3 _)
              have hN₀_ge : W + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
              have hm_ge : 2 * W + 2 ≤ (m : ℝ) := by
                have : (2 * N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                linarith
              have hden_ge : (m : ℝ) / 2 ≤ ‖(m : ℂ) + (γ - w)‖ := by
                have htri := norm_sub_norm_le (m : ℂ) (-(γ - w))
                rw [sub_neg_eq_add, Complex.norm_natCast, norm_neg] at htri
                linarith
              have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by linarith [show 0 ≤ W by positivity]
              rw [div_le_iff₀ (hm_pos.trans_le hden_ge)]
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by linarith [show 0 ≤ W by positivity]
              calc ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
                _ ≤ (m : ℝ) + (m : ℝ) / 2 := by linarith
                _ = 3 * ((m : ℝ) / 2) := by ring
                _ ≤ 3 * ‖(m : ℂ) + (γ - w)‖ := by gcongr
        _ = L₁ ^ k := by simp
    have hsum_bd : ‖∑ j ∈ range (k + 1),
        ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
          (ascPochhammer ℂ j).eval (γ - w))‖ ≤ (L₂ + 1) ^ k := by
      refine (norm_sum_le _ _).trans ?_
      have hadd_pow : (L₂ + 1) ^ k =
        ∑ j ∈ range (k + 1), L₂ ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) :=
        add_pow L₂ 1 k
      rw [hadd_pow]
      have hsum_le : ∑ j ∈ range (k + 1),
          ‖((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
            (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
            (ascPochhammer ℂ j).eval (γ - w))‖ ≤
          ∑ j ∈ range (k + 1), L₂ ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hjn : j ≤ n := hjk.trans hkn
        have h1 : ‖(ascPochhammer ℂ j).eval (-(k : ℂ))‖ / (j ! : ℝ) = (k.choose j : ℝ) := by
          rw [ascPochhammer_neg_natCast_eq hjk, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
          have hch : (k.choose j : ℝ) * (j ! : ℝ) * ((k - j)! : ℝ) = (k ! : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
          field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
            Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero]
          rw [← hch]; ring
        have h2 : ‖(ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ - w)‖ ≤ L₂ ^ j := by
          have hrew : (ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ - w) =
              ∏ i ∈ range j, ((γ + (i : ℂ)) / (γ - w + (i : ℂ))) := by
            rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ← Finset.prod_div_distrib]
          rw [hrew, Complex.norm_prod]
          calc ∏ i ∈ range j, ‖(γ + (i : ℂ)) / (γ - w + (i : ℂ))‖
              ≤ ∏ _i ∈ range j, L₂ := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
                rw [norm_div]
                by_cases hi : i < 2 * N₀
                · refine le_trans ?_ (le_max_right 3 _)
                  have hnum : ‖γ + (i : ℂ)‖ ≤ ‖γ‖ + 2 * (N₀ : ℝ) :=
                    (norm_add_le _ _).trans (by
                      rw [Complex.norm_natCast]; gcongr; exact_mod_cast hi.le)
                  have hden : δ ≤ ‖γ - w + (i : ℂ)‖ := by
                    have := hS_sep w hw (-(i : ℤ))
                    simpa [sub_neg_eq_add] using this
                  exact div_le_div₀ (by positivity) hnum hδ hden
                · push Not at hi
                  refine le_trans ?_ (le_max_left 3 _)
                  have hN₀_ge : W + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
                  have hi_ge : 2 * W + 2 ≤ (i : ℝ) := by
                    have : (2 * N₀ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
                    linarith
                  have hden_ge : (i : ℝ) / 2 ≤ ‖γ - w + (i : ℂ)‖ := by
                    have htri := norm_sub_norm_le (i : ℂ) (-(γ - w))
                    rw [sub_neg_eq_add, Complex.norm_natCast, add_comm, norm_neg] at htri
                    linarith
                  have hi_pos : (0 : ℝ) < (i : ℝ) / 2 := by linarith [show 0 ≤ W by positivity]
                  have hnum_le : ‖γ + (i : ℂ)‖ ≤ (i : ℝ) + W := by
                    calc ‖γ + (i : ℂ)‖ ≤ ‖γ‖ + ‖(i : ℂ)‖ := norm_add_le _ _
                      _ ≤ W + (i : ℝ) := by
                          rw [Complex.norm_natCast]
                          exact add_le_add_left
                            (le_add_of_nonneg_right (le_max_right W₀ 0)) (i : ℝ)
                      _ = (i : ℝ) + W := add_comm _ _
                  rw [div_le_iff₀ (hi_pos.trans_le hden_ge)]
                  calc ‖γ + (i : ℂ)‖ ≤ (i : ℝ) + W := hnum_le
                    _ ≤ (i : ℝ) + (i : ℝ) / 2 := by linarith
                    _ = 3 * ((i : ℝ) / 2) := by ring
                    _ ≤ 3 * ‖γ - w + (i : ℂ)‖ := by gcongr
            _ = L₂ ^ j := by simp
        have h3 : ‖(ascPochhammer ℂ j).eval ((k : ℂ) - n) /
            (ascPochhammer ℂ j).eval (-(n : ℂ))‖ ≤ 1 := by
          by_cases hjnk : j ≤ n - k
          · have hrew : (ascPochhammer ℂ j).eval ((k : ℂ) - n) /
                (ascPochhammer ℂ j).eval (-(n : ℂ)) =
                ∏ i ∈ range j, (((k : ℂ) - n + (i : ℂ)) / (-(n : ℂ) + (i : ℂ))) := by
              rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ← Finset.prod_div_distrib]
            rw [hrew, Complex.norm_prod]
            calc ∏ i ∈ range j, ‖((k : ℂ) - n + (i : ℂ)) / (-(n : ℂ) + (i : ℂ))‖
                ≤ ∏ _i ∈ range j, (1 : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
                  have hij : i < j := mem_range.mp hi
                  have hni : i < n := lt_of_lt_of_le hij hjn
                  have hnki : k + i < n := by omega
                  have hnum_eq : (k : ℂ) - n + (i : ℂ) = -((n - k - i : ℕ) : ℂ) := by
                    rw [Nat.cast_sub (by omega), Nat.cast_sub hkn]; ring
                  have hden_eq : -(n : ℂ) + (i : ℂ) = -((n - i : ℕ) : ℂ) := by
                    rw [Nat.cast_sub hni.le]; ring
                  rw [norm_div, hnum_eq, hden_eq, norm_neg, norm_neg, Complex.norm_natCast,
                    Complex.norm_natCast, div_le_one (by exact_mod_cast (by omega : 0 < n - i))]
                  exact_mod_cast (by omega : n - k - i ≤ n - i)
              _ = 1 := by simp
          · push Not at hjnk
            have hkn_cast : (k : ℂ) - (n : ℂ) = -((n - k : ℕ) : ℂ) := by rw [Nat.cast_sub hkn]; ring
            have hzero : (ascPochhammer ℂ j).eval (-((n - k : ℕ) : ℂ)) = 0 :=
              (ascPochhammer_eval_eq_zero_iff (R := ℂ) (n := j) (r := -((n - k : ℕ) : ℂ))).mpr
                ⟨n - k, hjnk, by simp⟩
            rw [hkn_cast, hzero, zero_div, norm_zero]
            norm_num
        have halg : ‖((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
              (ascPochhammer ℂ j).eval ((k : ℂ) - n)) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)) *
              (ascPochhammer ℂ j).eval (γ - w))‖ =
            (‖(ascPochhammer ℂ j).eval (-(k : ℂ))‖ / (j ! : ℝ)) *
              ‖(ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ - w)‖ *
              ‖(ascPochhammer ℂ j).eval ((k : ℂ) - n) /
                (ascPochhammer ℂ j).eval (-(n : ℂ))‖ := by
          rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
            norm_div, norm_div]
          ring
        rw [halg, h1]
        calc (k.choose j : ℝ) * ‖(ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ - w)‖ *
              ‖(ascPochhammer ℂ j).eval ((k : ℂ) - n) /
                (ascPochhammer ℂ j).eval (-(n : ℂ))‖
            ≤ (k.choose j : ℝ) * L₂ ^ j * 1 := by gcongr
          _ = L₂ ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) := by simp [mul_comm]
      exact hsum_le
    simp only [charlierTerm, hkn, ↓reduceIte]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have halg' : ‖a‖ ^ k / ((k ! : ℝ) * ‖Complex.Gamma (γ - w)‖) =
        (‖a‖ ^ k / (k ! : ℝ)) * ‖(Complex.Gamma (γ - w))⁻¹‖ := by
      rw [norm_inv]; ring
    rw [halg']
    calc (‖a‖ ^ k / (k ! : ℝ)) * ‖(Complex.Gamma (γ - w))⁻¹‖ *
          ‖(ascPochhammer ℂ k).eval ((n - k + 1 : ℕ) : ℂ) /
            (ascPochhammer ℂ k).eval ((n : ℂ) - k + γ - w)‖ *
          ‖∑ j ∈ range (k + 1), _‖
        ≤ (‖a‖ ^ k / (k ! : ℝ)) * CΓ₀ * L₁ ^ k * (L₂ + 1) ^ k := by gcongr
      _ = bound k := by dsimp only [bound]; rw [mul_pow, mul_pow]; ring
  · simp only [charlierTerm, hkn, ↓reduceIte, norm_zero]
    dsimp only [bound]; positivity

private lemma differentiable_eval_assocCharlier (a γ : ℂ) (n : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ (assocCharlier a γ n).eval w) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp only [assocCharlier_zero, eval_one]; exact differentiable_const _
    · simp_rw [Nat.zero_add, assocCharlier_one, eval_mul, eval_add, eval_neg, eval_X, eval_C]
      exact Differentiable.const_mul (differentiable_id.neg.add (differentiable_const _)) _
    · simp only [assocCharlier_succ_succ, eval_mul, eval_C, eval_sub, eval_add, eval_neg, eval_X]
      have hlin : Differentiable ℂ (fun w : ℂ ↦ -w + ((k : ℂ) + 1 + γ + a)) :=
        differentiable_id.neg.add (differentiable_const _)
      exact Differentiable.const_mul
        ((hlin.mul (ih (k + 1) (Nat.lt_succ_self (k + 1)))).sub
          (Differentiable.const_mul
            (ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))) _)) _

private lemma tendstoUniformlyOn_assocCharlier_mehlerHeine {a : ℂ} (ha : a ≠ 0) (γ : ℂ)
    {S : Set ℂ} {W₀ δ : ℝ} (hδ : 0 < δ) (hS_bd : ∀ w ∈ S, ‖w‖ ≤ W₀)
    (hS_sep : ∀ w ∈ S, ∀ m : ℤ, δ ≤ ‖γ - w - (m : ℂ)‖) :
    TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) ↦ a ^ n / Complex.Gamma (n + γ - w) * (assocCharlier a γ n).eval w)
      (fun w ↦ Complex.exp a * Complex.regularizedHGFun {γ} {γ - w} (-a))
      atTop S := by
  obtain ⟨bound, hbound, hle⟩ := charlierTerm_bound a γ hδ hS_bd hS_sep
  have hunif := tendstoUniformlyOn_tsum_of_dominated hbound
    (tendstoUniformlyOn_charlierTerm hδ hS_bd hS_sep) (Eventually.of_forall hle)
  have heq_f : ∀ (n : ℕ) (w : ℂ), w ∈ S →
      (∑' k : ℕ, charlierTerm a γ n w k) =
        a ^ n / Complex.Gamma (n + γ - w) * (assocCharlier a γ n).eval w := fun n w hw ↦
    (assocCharlier_scaled_eq_tsum ha γ w
      (fun m ↦ norm_pos_iff.mp (hδ.trans_le (hS_sep w hw m))) n).symm
  have heq_g : ∀ w : ℂ,
      (∑' k : ℕ, a ^ k * Complex.regularizedHGFunCoeff {-w} {γ - w} k) =
        Complex.exp a * Complex.regularizedHGFun {γ} {γ - w} (-a) := by
    intro w
    have hhas := (Complex.hasSum_regularizedHGFun (a := {-w}) (b := {γ - w}) (by simp) a).congr_fun
      fun k ↦ mul_comm _ _
    have hkum := Complex.regularizedHGFun_singleton_kummer_transform (-w) (γ - w) a
    rw [show (γ - w) - (-w) = γ by ring] at hkum
    rw [hhas.tsum_eq, hkum]
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn w hw
  simpa only [heq_f n w hw, heq_g w] using hn w hw

/-- **Theorem 4.2 (regularized form, `\label{thm_MH_ACP}`, `\eqref{MH-ACP}`, `main.tex:641-649`)**:
for `a ≠ 0` and **all** `γ, x : ℂ` (including poles `γ - x ∈ ℤ_{≤ 0}`),
`a ^ n / Γ(n + γ - x) * C_n(x; a, γ) → exp a * ₁F̃₁(γ; γ - x; -a)`. -/
theorem tendsto_assocCharlier_mehlerHeine_regularized {a : ℂ} (ha : a ≠ 0) (γ x : ℂ) :
    Tendsto
      (fun n : ℕ ↦ a ^ n / Complex.Gamma (n + γ - x) * (assocCharlier a γ n).eval x)
      atTop (𝓝 (Complex.exp a * Complex.regularizedHGFun {γ} {γ - x} (-a))) := by
  by_cases hγx : ∀ m : ℤ, γ - x - (m : ℂ) ≠ 0
  · let M : ℕ := Nat.ceil (‖γ - x‖ + 1)
    have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
    let S₀ : Finset ℤ := Finset.Ioo (-(M : ℤ)) (M : ℤ)
    have h0S₀ : (0 : ℤ) ∈ S₀ := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    let δ : ℝ := min 1 (S₀.inf' ⟨0, h0S₀⟩ fun m ↦ ‖γ - x - (m : ℂ)‖)
    have hδ_pos : 0 < δ :=
      lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun m _ ↦ norm_pos_iff.mpr (hγx m))
    have hδ_le : ∀ w ∈ ({x} : Set ℂ), ∀ m : ℤ, δ ≤ ‖γ - w - (m : ℂ)‖ := by
      intro w hw m
      rw [Set.mem_singleton_iff.mp hw]
      by_cases hm : m ∈ S₀
      · exact (min_le_right _ _).trans (Finset.inf'_le _ hm)
      · refine (min_le_left _ _).trans ?_
        rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hm
        have hm_ge : (M : ℝ) ≤ ‖(m : ℂ)‖ := by
          rw [Complex.norm_intCast]
          rcases hm with hm | hm
          · have h1 : (M : ℝ) ≤ -((m : ℤ) : ℝ) := by exact_mod_cast (by omega : (M : ℤ) ≤ -m)
            exact h1.trans (neg_le_abs ((m : ℤ) : ℝ))
          · have h1 : (M : ℝ) ≤ ((m : ℤ) : ℝ) := by exact_mod_cast hm
            exact h1.trans (le_abs_self ((m : ℤ) : ℝ))
        have hM_ge : ‖γ - x‖ + 1 ≤ (M : ℝ) := Nat.le_ceil _
        have htri := norm_sub_norm_le (m : ℂ) (γ - x)
        rw [norm_sub_rev (m : ℂ) (γ - x)] at htri
        linarith
    have hu := tendstoUniformlyOn_assocCharlier_mehlerHeine ha γ hδ_pos (W₀ := ‖x‖)
      (fun w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ le_rfl) hδ_le
    exact tendstoUniformlyOn_singleton_iff_tendsto.mp hu
  · push Not at hγx
    obtain ⟨k₀, hk₀⟩ := hγx
    have hγx_eq : γ - x = (k₀ : ℂ) := sub_eq_zero.mp hk₀
    let S : Set ℂ := Metric.sphere x (1 / 4)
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
        linarith [norm_sub_norm_le ((k₀ - k : ℤ) : ℂ) (w - x)]
    have hf_unif := tendstoUniformlyOn_assocCharlier_mehlerHeine ha γ (by norm_num) hS_norm hS_sep
    let f : ℕ → ℂ → ℂ := fun n w ↦ a ^ n / Complex.Gamma (n + γ - w) * (assocCharlier a γ n).eval w
    let g : ℂ → ℂ := fun w ↦ Complex.exp a * Complex.regularizedHGFun {γ} {γ - w} (-a)
    have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) (Metric.closedBall x (1 / 4)) := by
      intro n
      have hg1 : Differentiable ℂ (fun w : ℂ ↦ (Complex.Gamma (n + γ - w))⁻¹) :=
        differentiable_inv_Gamma.comp ((differentiable_const _).sub differentiable_id)
      have hfn_eq : f n = (fun w : ℂ ↦ a ^ n * (Complex.Gamma (n + γ - w))⁻¹) *
          (fun w : ℂ ↦ (assocCharlier a γ n).eval w) := by
        ext w; simp [f, div_eq_mul_inv]
      rw [hfn_eq]
      exact ((hg1.const_mul (a ^ n)).mul (differentiable_eval_assocCharlier a γ n)).differentiableOn
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall x (1 / 4)) := by
      have hg_eq : g = fun w ↦ Complex.regularizedHGFun {-w} {γ - w} a := by
        ext w
        have hkum := Complex.regularizedHGFun_singleton_kummer_transform (-w) (γ - w) a
        rw [show (γ - w) - (-w) = γ by ring] at hkum
        exact hkum.symm
      rw [hg_eq]
      exact (differentiableOn_regularizedHGFun_assocCharlier_ball a γ x).mono
        (Metric.closedBall_subset_ball (by norm_num))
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
      hint_unif.tendsto_circleIntegral_of_continuousOn (by norm_num) (Eventually.of_forall hcont_f)
    simp_rw [hint_f, hint_g, smul_eq_mul] at htend_int
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcancel : ∀ z : ℂ,
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((2 * Real.pi * Complex.I : ℂ) * z) = z := fun z ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
    simpa only [hcancel] using htend_int.const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹

/-- **Theorem 4.2 (`\label{thm_MH_ACP}`, `\eqref{MH-ACP}`, `main.tex:641-644`)**:
for `a ≠ 0` and `γ - x ∉ ℤ_{≤ 0}`,
`a ^ n / Γ(n + γ - x) * C_n(x; a, γ) → exp a / Γ(γ - x) * ₁F₁(γ; γ - x; -a)`. -/
theorem tendsto_assocCharlier_mehlerHeine {a : ℂ} (ha : a ≠ 0) (γ x : ℂ)
    (hγx : ∀ k : ℕ, γ - x + (k : ℂ) ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ a ^ n / Complex.Gamma (n + γ - x) * (assocCharlier a γ n).eval x)
      atTop (𝓝 (Complex.exp a / Complex.Gamma (γ - x) * Complex.kummerM γ (γ - x) (-a))) := by
  have hγx' : ∀ m : ℕ, γ - x ≠ -(m : ℂ) := fun m h0 ↦ hγx m (by linear_combination h0)
  rw [Complex.kummerM_eq_Gamma_mul_regularizedHGFun γ hγx (-a)]
  have hgx_ne : Complex.Gamma (γ - x) ≠ 0 := Complex.Gamma_ne_zero hγx'
  have hrhs : Complex.exp a / Complex.Gamma (γ - x) *
      (Complex.Gamma (γ - x) * Complex.regularizedHGFun {γ} {γ - x} (-a)) =
      Complex.exp a * Complex.regularizedHGFun {γ} {γ - x} (-a) := by
    field_simp [hgx_ne]
  rw [hrhs]
  exact tendsto_assocCharlier_mehlerHeine_regularized ha γ x

/-- **Real `a > 0` specialization of Theorem 4.2**: for `a : ℝ` with `0 < a`, `γ, x : ℂ` with
`γ - x ∉ ℤ_{≤ 0}`, `(a : ℂ) ^ n / Γ(n + γ - x) * C_n(x; a, γ) →
exp a / Γ(γ - x) * ₁F₁(γ; γ - x; -a)`. -/
theorem tendsto_assocCharlier_mehlerHeine_real {a : ℝ} (ha : 0 < a) (γ x : ℂ)
    (hγx : ∀ k : ℕ, γ - x + (k : ℂ) ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ (a : ℂ) ^ n / Complex.Gamma (n + γ - x) * (assocCharlier (a : ℂ) γ n).eval x)
      atTop (𝓝 (Complex.exp a / Complex.Gamma (γ - x) * Complex.kummerM γ (γ - x) (-a))) :=
  tendsto_assocCharlier_mehlerHeine (Complex.ofReal_ne_zero.mpr ha.ne') γ x hγx

/-- **Classical Charlier Mehler-Heine formula (`γ = 0`, `main.tex:645-648`, Dominici)**:
for `a ≠ 0` and **all** `x : ℂ`,
`a ^ n / Γ(n - x) * C_n(x; a) → exp a / Γ(-x)`. -/
theorem tendsto_charlier_mehlerHeine_dominici {a : ℂ} (ha : a ≠ 0) (x : ℂ) :
    Tendsto
      (fun n : ℕ ↦ a ^ n / Complex.Gamma (n - x) * (charlierPoly ℂ a n).eval x)
      atTop (𝓝 (Complex.exp a / Complex.Gamma (-x))) := by
  have hreg : Complex.regularizedHGFun {0} {0 - x} (-a) = (Complex.Gamma (-x))⁻¹ := by
    have hhas := (Complex.hasSum_regularizedHGFun (a := {0}) (b :=
      {0 - x}) (by simp) (-a)).congr_fun
      fun k ↦ mul_comm _ _
    rw [← hhas.tsum_eq, tsum_eq_single 0]
    · simp [Complex.regularizedHGFunCoeff]
    · intro k hk
      have h0 : (ascPochhammer ℂ k).eval (0 : ℂ) = 0 := ascPochhammer_ne_zero_eval_zero ℂ hk
      simp [Complex.regularizedHGFunCoeff, h0]
  have hlim := tendsto_assocCharlier_mehlerHeine_regularized ha 0 x
  simp only [add_zero] at hlim
  rw [hreg, ← div_eq_mul_inv] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [Polynomial.assocCharlier_zero_param ha n]

/-- **Erratum refuting the unregularized Theorem 4.2 at poles `γ - x ∈ ℤ_{≤ 0}`**:
at `a = 1, γ = 1, x = 1`, the true limit is `-1 ≠ 0`, whereas `Γ(γ - x) = Γ(0) = 0` and the
first `₁F₁` denominator Pochhammer factor `(γ - x)_1 = 0` vanishes (with nonzero numerator
parameter `γ = 1` and argument `-a = -1`). -/
theorem erratum_thm42_pole_counterexample :
    Tendsto
      (fun n : ℕ ↦ (1 : ℂ) ^ n / Complex.Gamma (n + 1 - 1) * (assocCharlier 1 1 n).eval 1)
      atTop (𝓝 (-1)) ∧
      Complex.Gamma ((1 : ℂ) - 1) = 0 ∧
      (ascPochhammer ℂ 1).eval ((1 : ℂ) - 1) = 0 ∧
      (1 : ℂ) ≠ 0 ∧
      (-1 : ℂ) ≠ 0 := by
  have hlim := tendsto_assocCharlier_mehlerHeine_regularized (a := (1 : ℂ)) one_ne_zero 1 1
  have hrhs : Complex.exp 1 * Complex.regularizedHGFun {1} {(1 : ℂ) - 1} (-1) = -1 := by
    have hkum := Complex.regularizedHGFun_singleton_kummer_transform (-1 : ℂ) ((1 : ℂ) - 1) 1
    rw [show (1 : ℂ) - 1 - (-1 : ℂ) = 1 by ring] at hkum
    rw [← hkum]
    have hhas := (Complex.hasSum_regularizedHGFun (a := {-1}) (b :=
      {(1 : ℂ) - 1}) (by simp) 1).congr_fun
      fun k ↦ mul_comm _ _
    rw [← hhas.tsum_eq, tsum_eq_sum (s := range 2)]
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add, one_pow, one_mul,
        Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton, sub_self,
        ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
        ascPochhammer_one, eval_X, Nat.factorial_one, Complex.Gamma_one]
      norm_num
    · intro k hk
      rw [mem_range, not_lt] at hk
      have h0 : Complex.regularizedHGFunCoeff {-1} {(1 : ℂ) - 1} k = 0 := by
        rw [Complex.regularizedHGFunCoeff_eq_zero_iff]
        left
        exact ⟨-1, by simp, 1, by omega, by norm_num⟩
      rw [h0, mul_zero]
  rw [hrhs] at hlim
  exact ⟨hlim, by simp, by simp, one_ne_zero, by norm_num⟩

end Theorem42

/-! ### Section 2: Remark 4.1 (`(4.13)-(4.14)`, `main.tex:651-671`) -/

section Remark41

/-- First auxiliary Gauss hypergeometric sequence `F̃_n(φ)` in Remark 4.1 (`(4.14)`). -/
def tildeFn (lam phi x γ : ℂ) (n : ℕ) : ℂ :=
  ordinaryHypergeometric (1 - γ - n) (lam + Complex.I * x) (2 - γ - n - lam + Complex.I * x)
    (Complex.exp (-2 * Complex.I * phi))

theorem tildeFn_def (lam phi x γ : ℂ) (n : ℕ) :
    tildeFn lam phi x γ n =
      ordinaryHypergeometric (1 - γ - n) (lam + Complex.I * x) (2 - γ - n - lam + Complex.I * x)
        (Complex.exp (-2 * Complex.I * phi)) := by
  rw [tildeFn]

@[simp]
theorem tildeFn_apply (lam phi x γ : ℂ) (n : ℕ) :
    tildeFn lam phi x γ n =
      ordinaryHypergeometric (1 - γ - n) (lam + Complex.I * x) (2 - γ - n - lam + Complex.I * x)
        (Complex.exp (-2 * Complex.I * phi)) :=
  tildeFn_def lam phi x γ n

/-- Second auxiliary Gauss hypergeometric sequence `G̃_n(φ)` in Remark 4.1 (`(4.14)`). -/
def tildeGn (lam phi x γ : ℂ) (n : ℕ) : ℂ :=
  ordinaryHypergeometric (n + γ) (1 - lam - Complex.I * x) (γ + n + lam - Complex.I * x)
    (Complex.exp (-2 * Complex.I * phi))

theorem tildeGn_def (lam phi x γ : ℂ) (n : ℕ) :
    tildeGn lam phi x γ n =
      ordinaryHypergeometric (n + γ) (1 - lam - Complex.I * x) (γ + n + lam - Complex.I * x)
        (Complex.exp (-2 * Complex.I * phi)) := by
  rw [tildeGn]

@[simp]
theorem tildeGn_apply (lam phi x γ : ℂ) (n : ℕ) :
    tildeGn lam phi x γ n =
      ordinaryHypergeometric (n + γ) (1 - lam - Complex.I * x) (γ + n + lam - Complex.I * x)
        (Complex.exp (-2 * Complex.I * phi)) :=
  tildeGn_def lam phi x γ n

/-- **Remark 4.1 (`(4.13)-(4.14)`, `main.tex:651-671`)**: quadratic-form hypergeometric
representation (`(4.13)`) for the associated Meixner-Pollaczek polynomials `P_n^{(λ)}(x; φ, γ)`
on `Im φ < 0`, away from poles `γ + k + 1 = 0` (`k < n`) and `γ + λ - i x ∈ ℤ`. -/
theorem eval_assocMeixnerPollaczek_eq_QF (lam phi x γ : ℂ) (n : ℕ) (hphi : phi.im < 0)
    (hγ : ∀ k < n, γ + (k : ℂ) + 1 ≠ 0)
    (hpole : ∀ k : ℤ, γ + lam - Complex.I * x - (k : ℂ) ≠ 0) :
    (assocMeixnerPollaczek lam phi γ n).eval x =
      Complex.exp (Complex.I * n * phi) *
          ((ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) /
            (ascPochhammer ℂ n).eval (γ + 1)) *
          tildeFn lam phi x γ (n + 1) * tildeGn lam phi x γ 0 -
        γ * Complex.exp (-Complex.I * (n + 2 : ℕ) * phi) *
          ((ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) /
            (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1)) *
          tildeFn lam phi x γ 0 * tildeGn lam phi x γ (n + 1) := by
  let c : ℂ := Complex.exp (-2 * Complex.I * phi)
  let x' : ℂ := Complex.I * x - lam
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hc1 : ‖c‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (-2 * Complex.I * phi).re = 2 * phi.im := by
      simp
    rw [hre, Real.exp_lt_one_iff]
    linarith
  have hγx : ∀ k : ℤ, γ - x' - (k : ℂ) ≠ 0 := fun k h0 ↦
    hpole k (by dsimp only [x'] at h0; linear_combination h0)
  have heq_amp := eq_AMPP_AMP lam phi x γ n hγ
  have hqf := eval_assocMeixner_eq_HR_AMP (2 * lam) hc0 hc1 γ x' hγx n
  have hF_euler : ∀ m : ℕ, paperFn (2 * lam) γ x' m c =
      (1 - c) ^ (2 * lam - 1) * tildeFn lam phi x γ m := by
    intro m
    have hc_ne : ∀ k : ℕ, (2 + x' - γ - (m : ℂ)) + (k : ℂ) ≠ 0 := fun k h0 ↦
      hpole ((2 : ℤ) + k - m) (by
        dsimp only [x'] at h0; push_cast; linear_combination -h0)
    have heul := Complex.ordinaryHypergeometric_euler_transform (x' + 1) (2 - 2 * lam - γ - m)
      (c := 2 + x' - γ - m) hc_ne hc1
    rw [paperFn_apply, tildeFn_apply]
    convert heul using 2 <;> dsimp only [c, x'] <;> ring_nf
  have hG_eq : ∀ m : ℕ, paperGn (2 * lam) γ x' m c = tildeGn lam phi x γ m := by
    intro m
    rw [paperGn_apply, tildeGn_apply]
    dsimp only [c, x']
    ring_nf
  have h1c_ne : 1 - c ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hc1)
  have hcpow : (1 - c) ^ (1 - 2 * lam) * (1 - c) ^ (2 * lam - 1) = 1 := by
    rw [← Complex.cpow_add _ _ h1c_ne, show (1 - 2 * lam) + (2 * lam - 1) = 0 by ring,
      Complex.cpow_zero]
  have hexp1 : Complex.exp (-Complex.I * (n : ℂ) * phi) * c⁻¹ ^ n =
      Complex.exp (Complex.I * (n : ℂ) * phi) := by
    rw [show c⁻¹ = Complex.exp (2 * Complex.I * phi) by
      dsimp only [c]; rw [← Complex.exp_neg]; congr 1; ring]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  have hexp2 : Complex.exp (-Complex.I * (n : ℂ) * phi) * c =
      Complex.exp (-Complex.I * ((n + 2 : ℕ) : ℂ) * phi) := by
    dsimp only [c]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpoch_γ : (ascPochhammer ℂ (n + 1)).eval γ = γ * (ascPochhammer ℂ n).eval (γ + 1) := by
    have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
    rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
  have hγ_ne : (ascPochhammer ℂ n).eval (γ + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, h0⟩
    exact hγ k hk (by linear_combination h0)
  have hp_gx : (ascPochhammer ℂ n).eval (γ - x') =
      (ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) := by
    congr 1; dsimp only [x']; ring
  have hp_gx1 : (ascPochhammer ℂ (n + 2)).eval (γ - x' - 1) =
      (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1) := by
    congr 1; dsimp only [x']; ring
  have hp_βγ : (ascPochhammer ℂ (n + 1)).eval (γ + 2 * lam - 1) =
      (ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) := by
    congr 1; ring
  rw [heq_amp, hqf, hF_euler (n + 1), hF_euler 0, hG_eq 0, hG_eq (n + 1), hpoch_γ,
    hp_gx, hp_gx1, hp_βγ]
  have hterm1 : (1 - c) ^ (1 - 2 * lam) *
      (c⁻¹ ^ n * (ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) *
          ((1 - c) ^ (2 * lam - 1) * tildeFn lam phi x γ (n + 1)) *
          tildeGn lam phi x γ 0 -
        c * (γ * (ascPochhammer ℂ n).eval (γ + 1) *
            (ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) /
            (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1)) *
          ((1 - c) ^ (2 * lam - 1) * tildeFn lam phi x γ 0) * tildeGn lam phi x γ (n + 1)) =
      c⁻¹ ^ n * (ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) *
          tildeFn lam phi x γ (n + 1) * tildeGn lam phi x γ 0 -
        c * (γ * (ascPochhammer ℂ n).eval (γ + 1) *
            (ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) /
            (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1)) *
          tildeFn lam phi x γ 0 * tildeGn lam phi x γ (n + 1) := by
    generalize (ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) = P1
    generalize (ascPochhammer ℂ n).eval (γ + 1) = P2
    generalize (ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) = P3
    generalize (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1) = P4
    generalize tildeFn lam phi x γ (n + 1) = F1
    generalize tildeFn lam phi x γ 0 = F0
    generalize tildeGn lam phi x γ 0 = G0
    generalize tildeGn lam phi x γ (n + 1) = G1
    linear_combination (c⁻¹ ^ n * P1 * F1 * G0 - c * (γ * P2 * P3 / P4) * F0 * G1) * hcpow
  rw [hterm1, mul_sub]
  have hcancel1 : Complex.exp (-Complex.I * (n : ℂ) * phi) / (ascPochhammer ℂ n).eval (γ + 1) *
      (c⁻¹ ^ n * (ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) *
        tildeFn lam phi x γ (n + 1) * tildeGn lam phi x γ 0) =
      Complex.exp (Complex.I * (n : ℂ) * phi) *
        ((ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) / (ascPochhammer ℂ n).eval (γ + 1)) *
        tildeFn lam phi x γ (n + 1) * tildeGn lam phi x γ 0 := by
    calc _ = (Complex.exp (-Complex.I * (n : ℂ) * phi) * c⁻¹ ^ n) *
            ((ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) /
              (ascPochhammer ℂ n).eval (γ + 1)) *
            tildeFn lam phi x γ (n + 1) * tildeGn lam phi x γ 0 := by
          field_simp [hγ_ne]
      _ = _ := by rw [hexp1]
  have hcancel2 : Complex.exp (-Complex.I * (n : ℂ) * phi) / (ascPochhammer ℂ n).eval (γ + 1) *
      (c * (γ * (ascPochhammer ℂ n).eval (γ + 1) *
          (ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) /
          (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1)) *
        tildeFn lam phi x γ 0 * tildeGn lam phi x γ (n + 1)) =
      γ * Complex.exp (-Complex.I * ((n + 2 : ℕ) : ℂ) * phi) *
        ((ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) /
          (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1)) *
        tildeFn lam phi x γ 0 * tildeGn lam phi x γ (n + 1) := by
    calc _ = γ * (Complex.exp (-Complex.I * (n : ℂ) * phi) * c) *
            ((ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) /
              (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1)) *
            tildeFn lam phi x γ 0 * tildeGn lam phi x γ (n + 1) := by
          field_simp [hγ_ne]
      _ = _ := by rw [hexp2]
  rw [hcancel1, hcancel2]

end Remark41

/-! ### Section 3: Non-Vacuity Witness -/

section NonVacuity

/-- **Non-vacuity witness** jointly inhabiting the hypotheses of
`tendsto_assocCharlier_mehlerHeine` (`a = 1, γ = 1/2, x = 1/4`),
`tendsto_charlier_mehlerHeine_dominici`, and `eval_assocMeixnerPollaczek_eq_QF`
(`phi = -I, lam = 1, γ = 1/2, x = 1/4, n = 1`), together with their conclusions. -/
theorem section4_nonvacuity :
    ∃ (a γ x phi lam : ℂ) (n : ℕ),
      a ≠ 0 ∧ (∀ k : ℕ, γ - x + (k : ℂ) ≠ 0) ∧
      phi.im < 0 ∧ (∀ k < n, γ + (k : ℂ) + 1 ≠ 0) ∧
      (∀ k : ℤ, γ + lam - Complex.I * x - (k : ℂ) ≠ 0) ∧
      Tendsto (fun m : ℕ ↦ a ^ m / Complex.Gamma (m + γ - x) * (assocCharlier a γ m).eval x)
        atTop (𝓝 (Complex.exp a / Complex.Gamma (γ - x) * Complex.kummerM γ (γ - x) (-a))) ∧
      Tendsto (fun m : ℕ ↦ a ^ m / Complex.Gamma (m - x) * (charlierPoly ℂ a m).eval x)
        atTop (𝓝 (Complex.exp a / Complex.Gamma (-x))) ∧
      (assocMeixnerPollaczek lam phi γ n).eval x =
        Complex.exp (Complex.I * n * phi) *
            ((ascPochhammer ℂ n).eval (lam - Complex.I * x + γ) /
              (ascPochhammer ℂ n).eval (γ + 1)) *
            tildeFn lam phi x γ (n + 1) * tildeGn lam phi x γ 0 -
          γ * Complex.exp (-Complex.I * (n + 2 : ℕ) * phi) *
            ((ascPochhammer ℂ (n + 1)).eval (2 * lam + γ - 1) /
              (ascPochhammer ℂ (n + 2)).eval (lam - Complex.I * x + γ - 1)) *
            tildeFn lam phi x γ 0 * tildeGn lam phi x γ (n + 1) := by
  have ha : (1 : ℂ) ≠ 0 := one_ne_zero
  have hγx : ∀ k : ℕ, (1 / 2 : ℂ) - (1 / 4 : ℂ) + (k : ℂ) ≠ 0 := fun k h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hphi : (-Complex.I : ℂ).im < 0 := by simp
  have hγ : ∀ k < (1 : ℕ), (1 / 2 : ℂ) + (k : ℂ) + 1 ≠ 0 := fun k hk h0 ↦ by
    interval_cases k
    norm_num at h0
  have hpole : ∀ k : ℤ, (1 / 2 : ℂ) + 1 - Complex.I * (1 / 4 : ℂ) - (k : ℂ) ≠ 0 := fun k h0 ↦ by
    have him := congrArg Complex.im h0
    simp at him
  exact ⟨1, 1 / 2, 1 / 4, -Complex.I, 1, 1, ha, hγx, hphi, hγ, hpole,
    tendsto_assocCharlier_mehlerHeine ha (1 / 2) (1 / 4) hγx,
    tendsto_charlier_mehlerHeine_dominici ha (1 / 4),
    eval_assocMeixnerPollaczek_eq_QF 1 (-Complex.I) (1 / 4) (1 / 2) 1 hphi hγ hpole⟩

end NonVacuity

end Papers.arxiv_2103_08367

end
