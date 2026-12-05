module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.HypergeometricConnection

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Appendix B: Complex Hypergeometric Connection Formulas on `(0, 1)`

This module formalizes under standard Lean axioms Appendix B (`\lb{sB}`) of Gesztesy, Piorkowski,
and Stanfill (`arXiv:2110.15913v1`), establishing the complex-parameter hypergeometric connection
formulas on `ξ ∈ Set.Ioo (0 : ℝ) 1` across all four parameter regimes: Case `(I)` (`c ∉ ℤ`,
`c - a - b ∉ ℤ`), Case `(II)` (`a + b = c`, `c ∉ ℤ`), Case `(III)` (`c = 1`, `a + b ∉ ℤ`), and
Case `(IV)` (Legendre, `a + b = c = 1`). Nonpositive integer values of `a, b, c - a, c - b` are
handled both via `Complex.Gamma` / entire `digammaPairDivGamma` (removable-singularity-guarded)
and in the literal digamma/Euler–Mascheroni forms away from poles.

## Main declarations

* **Case `(I)`**: `regularizedGaussHGFun_connection_one_sub`,
  `ordinaryHypergeometric_connection_one_sub_complex`, `hgW10_connection` (`(B.4)`),
  `hgW20_connection` (`(B.5)`), `hgW11_connection` (`(B.6)`), `hgW21_connection` (`(B.7)`).
* **Case `(II)`**: `digammaPairDivGamma`, `digammaPairDivGamma_def`, `digammaPairDivGamma_apply`,
  `digammaPairDivGamma_symm`, `differentiable_digammaPairDivGamma_left`,
  `differentiable_digammaPairDivGamma_right`, `digammaPairDivGamma_eq_digamma`,
  `regularizedGaussHGFun_add_eq_entire`, `ordinaryHypergeometric_add_eq_entire`,
  `hgW10_add_connection_entire`, `hgW10_add_connection_digamma`,
  `ordinaryHypergeometric_add_eq_tsum_one_sub` (`(B.8)`), `hgW11_add_connection` (`(B.6)`),
  `hgW21Ln_connection_entire`, `hgW21Ln_connection_digamma` (`(B.11)`).
* **Case `(III)`**: `hgW10_one_connection` (`(B.15)`), `hgW20Ln_connection_entire`,
  `hgW20Ln_connection_digamma` (`(B.16)`).
* **Case `(IV)`**: `hgW11_legendre_eq_hgW10_one_sub`, `hgW21Ln_legendre_eq_hgW20Ln_one_sub`
  (`(B.19)`), `hgW10_legendre_connection_entire`, `hgW10_legendre_connection_digamma` (`(1652)`),
  `hgW11_legendre_connection_entire`, `hgW11_legendre_connection_digamma` (`(B.22)`),
  `hgW21Ln_legendre_connection_digamma`, `sin_mul_hgW21Ln_legendre_connection_entire` (`(B.24)`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Analyticity of `regularizedGaussHGFun` and Case `(I)` Connection Formulas -/

private lemma norm_ofReal_Ioo {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ‖(ξ : ℂ)‖ < 1 ∧ ‖((1 - ξ : ℝ) : ℂ)‖ < 1 :=
  ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hξ.1.le]; exact hξ.2,
   by rw [Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hξ.2).le]; linarith [hξ.1]⟩

private lemma hasSum_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (Complex.regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
      (Complex.regularizedGaussHGFun a b c z) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) (Complex.regularizedGaussHGFunSeries a b c).radius :=
    Metric.eball_subset_eball (Complex.radius_regularizedGaussHGFunSeries_ge_one a b c)
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((Complex.regularizedGaussHGFunSeries a b c).hasSum hmem).congr_fun fun n ↦ ?_
  simp [Complex.regularizedGaussHGFunSeries, Complex.regularizedHGFunSeries,
    Complex.regularizedHGFunCoeff, smul_eq_mul, mul_comm]

private lemma ascPochhammer_eval_ofReal_eq (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = Complex.ofReal ((ascPochhammer ℝ n).eval r) := by
  induction n with | zero => simp | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma ordinaryHypergeometric_ofReal (a b c x : ℝ) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      Complex.ofReal (ordinaryHypergeometric a b c x) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by simp only [smul_eq_mul, ascPochhammer_eval_ofReal_eq]; push_cast; rfl

private lemma norm_ascPochhammer_eval_le_real (a : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval (‖a‖ + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h1 := norm_add_le a (n : ℂ); rw [Complex.norm_natCast] at h1
    exact mul_le_mul ih (by linarith) (norm_nonneg _)
      (ascPochhammer_pos n (‖a‖ + 1) (by positivity)).le

private lemma ascPochhammer_real_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (ascPochhammer ℝ n).eval x ≤ (ascPochhammer ℝ n).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hpos : 0 ≤ (ascPochhammer ℝ n).eval x := by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · cases n <;> simp [ascPochhammer_succ_left]
      · exact (ascPochhammer_pos n x hpos).le
    exact mul_le_mul ih (by linarith) (by positivity) (hpos.trans ih)

private lemma ascPochhammer_eval_add_real (m n : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (m + n)).eval x =
      (ascPochhammer ℝ m).eval x * (ascPochhammer ℝ n).eval (x + m) := by
  have h1 : (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma norm_inv_Gamma_shift_bound (R : ℝ) :
    ∃ (N : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ s : ℂ, ‖s‖ ≤ R → ∀ n : ℕ, N ≤ n →
      ‖(Complex.Gamma (s + n))⁻¹‖ ≤ M / ((n - N)! : ℝ) := by
  set N : ℕ := ⌈R + 1⌉₊
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (R + N)).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨N, max M₀ 0, le_max_right _ _, fun s hs n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  have hre : 1 ≤ (s + (N : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm s), Nat.le_ceil (R + 1)]
  have hstep := Complex.norm_inv_Gamma_add_natCast_le hre k
  rw [show s + (N : ℂ) + (k : ℂ) = s + ((N + k : ℕ) : ℂ) by push_cast; ring] at hstep
  have hbd : ‖(Complex.Gamma (s + N))⁻¹‖ ≤ max M₀ 0 := (hM₀ (s + N) (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le s (N : ℂ)).trans (by rw [Complex.norm_natCast]; linarith))).trans
      (le_max_left _ _)
  exact hstep.trans (by gcongr)

private lemma hasSum_deriv_regularizedGaussHGFun_params {fa fb fc : ℂ → ℂ}
    (hfa : Differentiable ℂ fa) (hfb : Differentiable ℂ fb) (hfc : Differentiable ℂ fc)
    {z : ℂ} (hz : ‖z‖ < 1) (w₀ : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) z) w₀ ∧
      HasSum (fun n : ℕ ↦
        deriv (fun w : ℂ ↦ (Complex.regularizedGaussHGFunSeries (fa w) (fb w) (fc w)).coeff n *
          z ^ n) w₀)
        (deriv (fun w : ℂ ↦ Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) z) w₀) := by
  set U : Set ℂ := Metric.ball w₀ 1
  have hw₀U : w₀ ∈ U := Metric.mem_ball_self zero_lt_one
  have hK := isCompact_closedBall w₀ (1 : ℝ)
  obtain ⟨Ra, hRa⟩ := hK.exists_bound_of_continuousOn hfa.continuous.continuousOn
  obtain ⟨Rb, hRb⟩ := hK.exists_bound_of_continuousOn hfb.continuous.continuousOn
  obtain ⟨Rc, hRc⟩ := hK.exists_bound_of_continuousOn hfc.continuous.continuousOn
  set R : ℝ := max 0 (max Ra (max Rb Rc))
  have hR0 : 0 ≤ R := le_max_left _ _
  obtain ⟨N, M, _, hGamma_bd⟩ := norm_inv_Gamma_shift_bound R
  have hK_inv : ∀ n : ℕ, ∃ C : ℝ, ∀ w ∈ U, ‖(Complex.Gamma (fc w + n))⁻¹‖ ≤ C := fun n ↦ by
    obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn
      ((Complex.differentiable_one_div_Gamma.comp (hfc.add_const (n : ℂ))).continuous.continuousOn)
    exact ⟨max C₀ 0, fun w hw ↦ (hC₀ w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩
  choose C_low hC_low using hK_inv
  let F : ℕ → ℂ → ℂ := fun n w ↦
    (Complex.regularizedGaussHGFunSeries (fa w) (fb w) (fc w)).coeff n * z ^ n
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n ↦ by
    have hfun : F n = fun w ↦ (n ! : ℂ)⁻¹ * z ^ n *
        ((ascPochhammer ℂ n).eval (fa w) * (ascPochhammer ℂ n).eval (fb w) *
          (Complex.Gamma (fc w + n))⁻¹) := funext fun w ↦ by
      dsimp only [F]; rw [Complex.coeff_regularizedGaussHGFunSeries]; ring
    rw [hfun]
    exact (((((ascPochhammer ℂ n).differentiable.comp hfa).mul
      ((ascPochhammer ℂ n).differentiable.comp hfb)).mul
      (Complex.differentiable_one_div_Gamma.comp
        (hfc.add_const (n : ℂ)))).const_mul _).differentiableOn
  let u : ℕ → ℝ := fun n ↦
    if n < N then (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (R + 1) ^ 2 * C_low n * ‖z‖ ^ n
    else M * ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (R + 1) ^ 2 * (((n - N)! : ℝ))⁻¹ * ‖z‖ ^ n)
  have hF_le : ∀ n : ℕ, ∀ w ∈ U, ‖F n w‖ ≤ u n := fun n w hw ↦ by
    have hwK := Metric.ball_subset_closedBall hw
    have hfa_le : ‖fa w‖ ≤ R := (hRa w hwK).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hfb_le : ‖fb w‖ ≤ R :=
      (hRb w hwK).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hfc_le : ‖fc w‖ ≤ R :=
      (hRc w hwK).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hpa := (norm_ascPochhammer_eval_le_real (fa w) n).trans
      (ascPochhammer_real_mono n (y := R + 1) (by positivity) (by linarith))
    have hpb := (norm_ascPochhammer_eval_le_real (fb w) n).trans
      (ascPochhammer_real_mono n (y := R + 1) (by positivity) (by linarith))
    have h1 : (n ! : ℝ)⁻¹ * ‖(ascPochhammer ℂ n).eval (fa w)‖ *
        ‖(ascPochhammer ℂ n).eval (fb w)‖ ≤ (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (R + 1) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpa (by positivity)) hpb (norm_nonneg _)
        (mul_nonneg (by positivity) (ascPochhammer_pos n (R + 1) (by positivity)).le)
    have h1_nn : 0 ≤ (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (R + 1) ^ 2 := by positivity
    have hnorm_F : ‖F n w‖ = (n ! : ℝ)⁻¹ * ‖(ascPochhammer ℂ n).eval (fa w)‖ *
        ‖(ascPochhammer ℂ n).eval (fb w)‖ * ‖(Complex.Gamma (fc w + n))⁻¹‖ * ‖z‖ ^ n := by
      dsimp only [F]
      rw [Complex.coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv, norm_mul, norm_mul,
        norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]; ring
    rw [hnorm_F]; dsimp only [u]; split_ifs with hlt
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 (hC_low n w hw) (norm_nonneg _) h1_nn) (pow_nonneg (norm_nonneg z) n)
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul h1 (hGamma_bd (fc w) hfc_le n (Nat.le_of_not_lt hlt)) (norm_nonneg _) h1_nn)
        (pow_nonneg (norm_nonneg z) n)).trans_eq (by rw [div_eq_mul_inv]; ring)
  have hu : Summable u := by
    rw [← summable_nat_add_iff N]
    have hshift : (fun k : ℕ ↦ u (k + N)) = fun k : ℕ ↦
        M * (ascPochhammer ℝ N).eval (R + 1) ^ 2 * ‖z‖ ^ N *
          ((((k + N)! : ℝ)⁻¹ * (k ! : ℝ)) *
            (ordinaryHypergeometricCoefficient (R + 1 + N) (R + 1 + N) (1 : ℝ) k * ‖z‖ ^ k)) := by
      ext k; dsimp only [u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.add_sub_cancel, Nat.add_comm k N,
        ascPochhammer_eval_add_real N k (R + 1), ordinaryHypergeometricCoefficient,
        ascPochhammer_eval_one, pow_add]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    rw [hshift]
    have hmem : ‖z‖ ∈ Metric.eball (0 : ℝ)
        (ordinaryHypergeometricSeries ℝ (R + 1 + N) (R + 1 + N) 1).radius :=
      Metric.eball_subset_eball
        (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ (R + 1 + N) (R + 1 + N) 1)
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg (norm_nonneg z)]
            exact ENNReal.ofReal_lt_one.mpr hz)
    have hg_sum := ((ordinaryHypergeometricSeries ℝ (R + 1 + N) (R + 1 + N) 1).summable_norm_apply
      hmem).congr fun k ↦ by rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
    have hc_nn : ∀ k : ℕ,
        0 ≤ ordinaryHypergeometricCoefficient (R + 1 + N) (R + 1 + N) (1 : ℝ) k * ‖z‖ ^ k :=
      fun k ↦ by
        simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (ascPochhammer_pos k (R + 1 + N) (by positivity)).le)
          (ascPochhammer_pos k (R + 1 + N) (by positivity)).le) (by positivity))
          (pow_nonneg (norm_nonneg z) k)
    refine Summable.mul_left _ (hg_sum.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (hc_nn k)) fun k ↦ ?_)
    rw [Real.norm_of_nonneg (hc_nn k)]
    refine mul_le_of_le_one_left (hc_nn k) ?_
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (k + N).factorial_pos), mul_one]
    exact_mod_cast Nat.factorial_le (Nat.le_add_right k N)
  have hd_on := Complex.differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le
  have heq : (fun w ↦ Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) z) =ᶠ[𝓝 w₀]
      fun w ↦ ∑' n : ℕ, F n w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw₀U] with w _
    exact (hasSum_regularizedGaussHGFun (fa w) (fb w) (fc w) hz).tsum_eq.symm
  refine ⟨(hd_on.differentiableAt (Metric.isOpen_ball.mem_nhds hw₀U)).congr_of_eventuallyEq heq, ?_⟩
  rw [heq.deriv_eq]
  exact Complex.hasSum_deriv_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le hw₀U

private lemma differentiable_regularizedGaussHGFun_params {fa fb fc : ℂ → ℂ}
    (hfa : Differentiable ℂ fa) (hfb : Differentiable ℂ fb) (hfc : Differentiable ℂ fc)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Differentiable ℂ (fun w : ℂ ↦ Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) z) :=
  fun w₀ ↦ (hasSum_deriv_regularizedGaussHGFun_params hfa hfb hfc hz w₀).1

private lemma eqOn_of_preconnected_of_real_Ioo {U : Set ℂ} (hU : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hx₀ : (x₀ : ℂ) ∈ U)
    (hreal : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), f (t : ℂ) = g (t : ℂ)) :
    Set.EqOn f g U := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hU hx₀ ?_
  rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
  intro ε hε
  let d : ℝ := min (ε / 2) (δ / 2)
  have hd : 0 < d := lt_min (half_pos hε) (half_pos hδ)
  refine ⟨((x₀ + d : ℝ) : ℂ), ?_,
    ⟨hreal (x₀ + d) ⟨by linarith [min_le_right (ε / 2) (δ / 2)],
      by linarith [min_le_right (ε / 2) (δ / 2)]⟩, Complex.ofReal_injective.ne (by linarith)⟩⟩
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, add_sub_cancel_left,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  linarith [min_le_left (ε / 2) (δ / 2)]

private lemma gamma_reflection_shift {s : ℂ} (hs : s ≠ 0) :
    Complex.Gamma (-s) * Complex.Gamma (s + 1) =
      -((Real.pi : ℂ) / Complex.sin (Real.pi * s)) := by
  have hneg : -s ≠ 0 := neg_ne_zero.mpr hs
  have h1 := Complex.Gamma_add_one (-s) hneg
  rw [show -s + 1 = 1 - s by ring] at h1
  apply mul_left_cancel₀ hneg
  calc (-s) * (Complex.Gamma (-s) * Complex.Gamma (s + 1))
      = ((-s) * Complex.Gamma (-s)) * Complex.Gamma (s + 1) := by ring
    _ = Complex.Gamma (1 - s) * (s * Complex.Gamma s) := by rw [← h1, Complex.Gamma_add_one s hs]
    _ = s * (Complex.Gamma s * Complex.Gamma (1 - s)) := by ring
    _ = (-s) * (-((Real.pi : ℂ) / Complex.sin (Real.pi * s))) := by
        rw [Complex.Gamma_mul_Gamma_one_sub s]; ring

private lemma sin_pi_mul_ne_zero {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    Complex.sin (Real.pi * s) ≠ 0 := by
  rw [Ne, Complex.sin_eq_zero_iff]; rintro ⟨k, hk⟩
  exact hs k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (by linear_combination hk))

private lemma sin_mul_gamma_reflection {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    Complex.sin (Real.pi * s) * (Complex.Gamma s * Complex.Gamma (1 - s)) = Real.pi ∧
      Complex.sin (Real.pi * s) * (Complex.Gamma (-s) * Complex.Gamma (s + 1)) = -Real.pi := by
  have hsin := sin_pi_mul_ne_zero hs
  refine ⟨by rw [Complex.Gamma_mul_Gamma_one_sub, mul_div_cancel₀ _ hsin], ?_⟩
  rw [gamma_reflection_shift (by simpa using hs 0), mul_neg, mul_div_cancel₀ _ hsin]

private lemma ordinaryHypergeometric_eq_reg_mul_Gamma (a b c z : ℂ) (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) :
    ordinaryHypergeometric a b c z = Complex.regularizedGaussHGFun a b c z * Complex.Gamma c :=
  (div_eq_iff (Complex.Gamma_ne_zero hc)).mp (Complex.ordinaryHypergeometric_div_Gamma_eq hc)

/-- **Regularized Gauss hypergeometric connection formula on `(0, 1)`**: for all `a, b, c : ℂ` with
`c - a - b ∉ ℤ` and `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`₂F̃₁(a, b; c; ξ) =`
`(Γ(c - a - b) / (Γ(c - a) Γ(c - b))) * Γ(a + b - c + 1) * ₂F̃₁(a, b; a + b - c + 1; 1 - ξ) +`
`(1 - ξ)^(c - a - b) * (Γ(a + b - c) / (Γ(a) Γ(b))) * Γ(c - a - b + 1) *`
`₂F̃₁(c - a, c - b; c - a - b + 1; 1 - ξ)`. -/
theorem regularizedGaussHGFun_connection_one_sub {a b c : ℂ}
    (hcab : ∀ k : ℤ, c - a - b ≠ k) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    Complex.regularizedGaussHGFun a b c (ξ : ℂ) =
      (Complex.Gamma (c - a - b) / (Complex.Gamma (c - a) * Complex.Gamma (c - b))) *
        Complex.Gamma (a + b - c + 1) *
        Complex.regularizedGaussHGFun a b (a + b - c + 1) ((1 - ξ : ℝ) : ℂ) +
      ((1 - ξ : ℝ) : ℂ) ^ (c - a - b) *
        (Complex.Gamma (a + b - c) / (Complex.Gamma a * Complex.Gamma b)) *
        Complex.Gamma (c - a - b + 1) *
        Complex.regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) ((1 - ξ : ℝ) : ℂ) := by
  obtain ⟨hnorm_ξ, hnorm_1ξ⟩ := norm_ofReal_Ioo hξ
  have h1ξ_ne : ((1 - ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hξ.2).ne'
  let L : ℂ → ℂ → ℂ → ℂ := fun u v w ↦
    Complex.sin (Real.pi * (w - u - v)) * Complex.regularizedGaussHGFun u v w (ξ : ℂ)
  let R : ℂ → ℂ → ℂ → ℂ := fun u v w ↦
    (Real.pi : ℂ) * (Complex.Gamma (w - u))⁻¹ * (Complex.Gamma (w - v))⁻¹ *
      Complex.regularizedGaussHGFun u v (u + v - w + 1) ((1 - ξ : ℝ) : ℂ) -
    (Real.pi : ℂ) * ((1 - ξ : ℝ) : ℂ) ^ (w - u - v) *
      (Complex.Gamma u)⁻¹ * (Complex.Gamma v)⁻¹ *
      Complex.regularizedGaussHGFun (w - u) (w - v) (w - u - v + 1) ((1 - ξ : ℝ) : ℂ)
  have hreal_id : ∀ (u v w : ℝ), (∀ n : ℕ, w + n ≠ 0) → (∀ k : ℤ, w - u - v ≠ k) →
      L (u : ℂ) (v : ℂ) (w : ℂ) = R (u : ℂ) (v : ℂ) (w : ℂ) := by
    intro u v w hw hsub
    have hsubC : ∀ k : ℤ, (w : ℂ) - u - v ≠ k := fun k hk ↦
      hsub k (Complex.ofReal_injective (by push_cast; exact hk))
    have hwC : ∀ k : ℕ, (w : ℂ) ≠ -(k : ℂ) := fun k hk ↦
      hw k (Complex.ofReal_injective (by push_cast; linear_combination hk))
    have hγ1 : ∀ k : ℕ, (u : ℂ) + v - w + 1 ≠ -(k : ℂ) := fun k hk ↦
      hsubC ((k + 1 : ℕ) : ℤ) (by push_cast; linear_combination -hk)
    have hγ2 : ∀ k : ℕ, (w : ℂ) - u - v + 1 ≠ -(k : ℂ) := fun k hk ↦
      hsubC (-(k + 1 : ℕ)) (by push_cast; linear_combination hk)
    obtain ⟨hp1, hp2⟩ := sin_mul_gamma_reflection hsubC
    rw [show 1 - ((w : ℂ) - u - v) = (u : ℂ) + v - w + 1 by ring] at hp1
    rw [show -((w : ℂ) - u - v) = (u : ℂ) + v - w by ring] at hp2
    have h1 := congrArg (Complex.ofReal : ℝ → ℂ)
      (Real.ordinaryHypergeometric_connection_one_sub hw hsub hξ)
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (sub_pos.mpr hξ.2).le, ← ordinaryHypergeometric_ofReal u v w ξ,
      ← ordinaryHypergeometric_ofReal u v (u + v - w + 1) (1 - ξ),
      ← ordinaryHypergeometric_ofReal (w - u) (w - v) (w - u - v + 1) (1 - ξ)] at h1
    simp only [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal] at h1
    push_cast at h1
    rw [show (1 : ℂ) - (ξ : ℂ) = ((1 - ξ : ℝ) : ℂ) by push_cast; rfl,
      ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ hwC,
      ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ hγ1,
      ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ hγ2] at h1
    apply mul_right_cancel₀ (Complex.Gamma_ne_zero hwC)
    dsimp only [L, R]; simp only [div_eq_mul_inv, mul_inv] at h1 ⊢
    linear_combination Complex.sin (Real.pi * ((w : ℂ) - u - v)) * h1 +
      Complex.Gamma (w : ℂ) * (Complex.Gamma ((w : ℂ) - u))⁻¹ * (Complex.Gamma ((w : ℂ) - v))⁻¹ *
        Complex.regularizedGaussHGFun (u : ℂ) (v : ℂ) ((u : ℂ) + v - w + 1)
          ((1 - ξ : ℝ) : ℂ) * hp1 +
      ((1 - ξ : ℝ) : ℂ) ^ ((w : ℂ) - u - v) * Complex.Gamma (w : ℂ) *
        (Complex.Gamma (u : ℂ))⁻¹ * (Complex.Gamma (v : ℂ))⁻¹ *
        Complex.regularizedGaussHGFun ((w : ℂ) - u) ((w : ℂ) - v) ((w : ℂ) - u - v + 1)
          ((1 - ξ : ℝ) : ℂ) * hp2
  have hid : Differentiable ℂ (fun z : ℂ ↦ z) := differentiable_id
  have hq : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) :=
    Complex.differentiable_one_div_Gamma
  have hana : ∀ {fa fb fc : ℂ → ℂ}, Differentiable ℂ fa → Differentiable ℂ fb →
      Differentiable ℂ fc →
      AnalyticOnNhd ℂ (fun z ↦ L (fa z) (fb z) (fc z)) Set.univ ∧
        AnalyticOnNhd ℂ (fun z ↦ R (fa z) (fb z) (fc z)) Set.univ := by
    intro fa fb fc hfa hfb hfc
    have hwuv := (hfc.fun_sub hfa).fun_sub hfb
    have hcp : Differentiable ℂ (fun z ↦ ((1 - ξ : ℝ) : ℂ) ^ (fc z - fa z - fb z)) :=
      fun z ↦ (hwuv z).const_cpow (Or.inl h1ξ_ne)
    refine ⟨((Complex.differentiable_sin.comp (hwuv.const_mul (Real.pi : ℂ))).fun_mul
      (differentiable_regularizedGaussHGFun_params hfa hfb hfc hnorm_ξ)).differentiableOn
      |>.analyticOnNhd isOpen_univ,
      (((((hq.comp (hfc.fun_sub hfa)).const_mul (Real.pi : ℂ)).fun_mul
        (hq.comp (hfc.fun_sub hfb))).fun_mul
        (differentiable_regularizedGaussHGFun_params hfa hfb
          (((hfa.fun_add hfb).fun_sub hfc).fun_add (differentiable_const 1)) hnorm_1ξ)).fun_sub
      ((((hcp.const_mul (Real.pi : ℂ)).fun_mul (hq.comp hfa)).fun_mul (hq.comp hfb)).fun_mul
        (differentiable_regularizedGaussHGFun_params (hfc.fun_sub hfa) (hfc.fun_sub hfb)
          (hwuv.fun_add (differentiable_const 1)) hnorm_1ξ))).differentiableOn.analyticOnNhd
        isOpen_univ⟩
  have hall_c : ∀ (u v : ℝ) (w : ℂ), L (u : ℂ) (v : ℂ) w = R (u : ℂ) (v : ℂ) w := fun u v w ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (-(u + v))
    obtain ⟨hL, hR⟩ := hana (differentiable_const (u : ℂ)) (differentiable_const (v : ℂ)) hid
    refine eqOn_of_preconnected_of_real_Ioo isPreconnected_univ hL hR (x₀ := u + v + N + 1 / 2)
      (δ := 1 / 4) (by norm_num) (Set.mem_univ _)
      (fun t ht ↦ hreal_id u v t (fun n ↦ ?_) (fun k hk ↦ ?_)) (Set.mem_univ w)
    · linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
    · have hk1 : (N : ℤ) < k := by exact_mod_cast (show (N : ℝ) < k by rw [← hk]; linarith [ht.1])
      have hk2 : k < (N : ℤ) + 1 := by
        exact_mod_cast (show (k : ℝ) < (N : ℝ) + 1 by rw [← hk]; linarith [ht.2])
      omega
  have hall_bc : ∀ (u : ℝ) (v w : ℂ), L (u : ℂ) v w = R (u : ℂ) v w := fun u v w ↦ by
    obtain ⟨hL, hR⟩ := hana (differentiable_const (u : ℂ)) hid (differentiable_const w)
    exact eqOn_of_preconnected_of_real_Ioo isPreconnected_univ hL hR (x₀ := 0) (δ := 1) zero_lt_one
      (Set.mem_univ _) (fun t _ ↦ hall_c u t w) (Set.mem_univ v)
  have hall_abc : L a b c = R a b c := by
    obtain ⟨hL, hR⟩ := hana hid (differentiable_const b) (differentiable_const c)
    exact eqOn_of_preconnected_of_real_Ioo isPreconnected_univ hL hR (x₀ := 0) (δ := 1) zero_lt_one
      (Set.mem_univ _) (fun t _ ↦ hall_bc t b c) (Set.mem_univ a)
  obtain ⟨hp1, hp2⟩ := sin_mul_gamma_reflection hcab
  rw [show 1 - (c - a - b) = a + b - c + 1 by ring] at hp1
  rw [show -(c - a - b) = a + b - c by ring] at hp2
  apply mul_left_cancel₀ (sin_pi_mul_ne_zero hcab)
  dsimp only [L, R] at hall_abc; rw [hall_abc]; simp only [div_eq_mul_inv, mul_inv]
  linear_combination
    -((Complex.Gamma (c - a))⁻¹ * (Complex.Gamma (c - b))⁻¹ *
      Complex.regularizedGaussHGFun a b (a + b - c + 1) ((1 - ξ : ℝ) : ℂ)) * hp1 -
    (((1 - ξ : ℝ) : ℂ) ^ (c - a - b) * (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ *
      Complex.regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) ((1 - ξ : ℝ) : ℂ)) * hp2

/-- **Complex Gauss hypergeometric connection formula on `(0, 1)`**: for all `a, b, c : ℂ` with
`c + n ≠ 0` (`∀ n : ℕ`) and `c - a - b ∉ ℤ`, and every `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`₂F₁(a, b; c; ξ) =`
`(Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))) * ₂F₁(a, b; a + b - c + 1; 1 - ξ) +`
`(1 - ξ)^(c - a - b) * (Γ(c) Γ(a + b - c) / (Γ(a) Γ(b))) *`
`₂F₁(c - a, c - b; c - a - b + 1; 1 - ξ)`.
Note that nonpositive integer values of `a, b, c - a, c - b` require no exclusion because
`Complex.Gamma` vanishes at `-ℕ₀` and Lean's division by zero makes the corresponding reciprocal
Gamma factor vanish continuously. -/
theorem ordinaryHypergeometric_connection_one_sub_complex {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : ∀ k : ℤ, c - a - b ≠ k) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b c (ξ : ℂ) =
      (Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b))) *
        ordinaryHypergeometric a b (a + b - c + 1) ((1 - ξ : ℝ) : ℂ) +
      ((1 - ξ : ℝ) : ℂ) ^ (c - a - b) *
        (Complex.Gamma c * Complex.Gamma (a + b - c) / (Complex.Gamma a * Complex.Gamma b)) *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) ((1 - ξ : ℝ) : ℂ) := by
  have hc' : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k hk ↦ hc k (by linear_combination hk)
  have hγ1 : ∀ k : ℕ, a + b - c + 1 ≠ -(k : ℂ) := fun k hk ↦
    hcab ((k + 1 : ℕ) : ℤ) (by push_cast; linear_combination -hk)
  have hγ2 : ∀ k : ℕ, c - a - b + 1 ≠ -(k : ℂ) := fun k hk ↦
    hcab (-(k + 1 : ℕ)) (by push_cast; linear_combination hk)
  rw [ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ hc',
    ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ hγ1,
    ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ hγ2,
    regularizedGaussHGFun_connection_one_sub hcab hξ]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Connection formula `(B.4)`** in Case `(I)`: for `c + n ≠ 0` (`∀ n : ℕ`) and
`c - a - b ∉ ℤ`, on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW10 a b c ξ = (Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))) * hgW11 a b c ξ +`
`(Γ(c) Γ(a + b - c) / (Γ(a) Γ(b))) * hgW21 a b c ξ`. -/
theorem hgW10_connection {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hcab : ∀ k : ℤ, c - a - b ≠ k) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW10 a b c ξ =
      (Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b))) * hgW11 a b c ξ +
      (Complex.Gamma c * Complex.Gamma (a + b - c) /
        (Complex.Gamma a * Complex.Gamma b)) * hgW21 a b c ξ := by
  rw [hgW10_apply, hgW11_apply, hgW21_apply,
    ordinaryHypergeometric_connection_one_sub_complex hc hcab hξ]; ring

/-- **Connection formula `(B.5)`** in Case `(I)`: for `2 - c + n ≠ 0` (`∀ n : ℕ`) and
`c - a - b ∉ ℤ`, on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW20 a b c ξ = (Γ(2 - c) Γ(c - a - b) / (Γ(1 - a) Γ(1 - b))) * hgW11 a b c ξ +`
`(Γ(2 - c) Γ(a + b - c) / (Γ(a - c + 1) Γ(b - c + 1))) * hgW21 a b c ξ`. -/
theorem hgW20_connection {a b c : ℂ} (hc : ∀ n : ℕ, 2 - c + n ≠ 0)
    (hcab : ∀ k : ℤ, c - a - b ≠ k) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW20 a b c ξ =
      (Complex.Gamma (2 - c) * Complex.Gamma (c - a - b) /
        (Complex.Gamma (1 - a) * Complex.Gamma (1 - b))) * hgW11 a b c ξ +
      (Complex.Gamma (2 - c) * Complex.Gamma (a + b - c) /
        (Complex.Gamma (a - c + 1) * Complex.Gamma (b - c + 1))) * hgW21 a b c ξ := by
  have h1ξ_norm := (norm_ofReal_Ioo hξ).2
  have hγ1 : ∀ n : ℕ, a + b - c + 1 + n ≠ 0 := fun n h ↦
    hcab ((n + 1 : ℕ) : ℤ) (by push_cast; linear_combination -h)
  have hγ2 : ∀ n : ℕ, c - a - b + 1 + n ≠ 0 := fun n h ↦
    hcab (-(n + 1 : ℕ)) (by push_cast; linear_combination h)
  have hconn := ordinaryHypergeometric_connection_one_sub_complex (a := a - c + 1) (b := b - c + 1)
    (c := 2 - c) hc (fun k hk ↦ hcab k (by linear_combination hk)) hξ
  have heul1 := Complex.ordinaryHypergeometric_euler_transform
    (a - c + 1) (b - c + 1) (c := a + b - c + 1) hγ1 h1ξ_norm
  have heul2 := Complex.ordinaryHypergeometric_euler_transform
    (1 - a) (1 - b) (c := c - a - b + 1) hγ2 h1ξ_norm
  have hsub_ξ : (1 : ℂ) - ((1 - ξ : ℝ) : ℂ) = (ξ : ℂ) := by push_cast; ring
  have hpow : (ξ : ℂ) ^ (1 - c) * (ξ : ℂ) ^ (c - 1) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hξ.1.ne'),
      show (1 - c) + (c - 1) = 0 by ring, Complex.cpow_zero]
  rw [hsub_ξ, show a + b - c + 1 - (a - c + 1) - (b - c + 1) = c - 1 by ring,
    show a + b - c + 1 - (a - c + 1) = b by ring, show a + b - c + 1 - (b - c + 1) = a by ring,
    ordinaryHypergeometric_symm b a] at heul1
  rw [hsub_ξ, show c - a - b + 1 - (1 - a) - (1 - b) = c - 1 by ring,
    show c - a - b + 1 - (1 - a) = c - b by ring, show c - a - b + 1 - (1 - b) = c - a by ring,
    ordinaryHypergeometric_symm (c - b) (c - a)] at heul2
  rw [show 2 - c - (a - c + 1) - (b - c + 1) = c - a - b by ring,
    show 2 - c - (a - c + 1) = 1 - a by ring, show 2 - c - (b - c + 1) = 1 - b by ring,
    show a - c + 1 + (b - c + 1) - (2 - c) + 1 = a + b - c + 1 by ring,
    show a - c + 1 + (b - c + 1) - (2 - c) = a + b - c by ring] at hconn
  rw [hgW20_apply, hconn, heul1, heul2, hgW11_apply, hgW21_apply]
  linear_combination
    ((Complex.Gamma (2 - c) * Complex.Gamma (c - a - b) /
        (Complex.Gamma (1 - a) * Complex.Gamma (1 - b))) *
      ordinaryHypergeometric a b (a + b - c + 1) ((1 - ξ : ℝ) : ℂ) +
    (Complex.Gamma (2 - c) * Complex.Gamma (a + b - c) /
        (Complex.Gamma (a - c + 1) * Complex.Gamma (b - c + 1))) *
      (((1 - ξ : ℝ) : ℂ) ^ (c - a - b) *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) ((1 - ξ : ℝ) : ℂ))) * hpow

/-- **Connection formula `(B.6)`** in Case `(I)`: for `a + b - c + 1 + n ≠ 0` (`∀ n : ℕ`) and
`c ∉ ℤ`, on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW11 a b c ξ = (Γ(a + b - c + 1) Γ(1 - c) / (Γ(a - c + 1) Γ(b - c + 1))) * hgW10 a b c ξ +`
`(Γ(a + b - c + 1) Γ(c - 1) / (Γ(a) Γ(b))) * hgW20 a b c ξ`. -/
theorem hgW11_connection {a b c : ℂ} (hcab : ∀ n : ℕ, a + b - c + 1 + n ≠ 0)
    (hc : ∀ k : ℤ, c ≠ k) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW11 a b c ξ =
      (Complex.Gamma (a + b - c + 1) * Complex.Gamma (1 - c) /
        (Complex.Gamma (a - c + 1) * Complex.Gamma (b - c + 1))) * hgW10 a b c ξ +
      (Complex.Gamma (a + b - c + 1) * Complex.Gamma (c - 1) /
        (Complex.Gamma a * Complex.Gamma b)) * hgW20 a b c ξ := by
  have hcab' : ∀ k : ℤ, (a + b - c + 1) - a - b ≠ k := fun k hk ↦
    hc (1 - k) (by push_cast; linear_combination -hk)
  rw [hgW11_eq_hgW10_one_sub,
    hgW10_connection hcab hcab' ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩,
    hgW11_eq_hgW10_one_sub, hgW21_eq_hgW20_one_sub, sub_sub_cancel,
    show a + b - (a + b - c + 1) + 1 = c by ring,
    show a + b - c + 1 - a - b = 1 - c by ring, show a + b - c + 1 - a = b - c + 1 by ring,
    show a + b - c + 1 - b = a - c + 1 by ring, show a + b - (a + b - c + 1) = c - 1 by ring]
  ring

/-- **Connection formula `(B.7)`** in Case `(I)`: for `c - a - b + 1 + n ≠ 0` (`∀ n : ℕ`) and
`c ∉ ℤ`, on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW21 a b c ξ = (Γ(1 + c - a - b) Γ(1 - c) / (Γ(1 - a) Γ(1 - b))) * hgW10 a b c ξ +`
`(Γ(1 + c - a - b) Γ(c - 1) / (Γ(c - a) Γ(c - b))) * hgW20 a b c ξ`. -/
theorem hgW21_connection {a b c : ℂ} (hcab : ∀ n : ℕ, c - a - b + 1 + n ≠ 0)
    (hc : ∀ k : ℤ, c ≠ k) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW21 a b c ξ =
      (Complex.Gamma (1 + c - a - b) * Complex.Gamma (1 - c) /
        (Complex.Gamma (1 - a) * Complex.Gamma (1 - b))) * hgW10 a b c ξ +
      (Complex.Gamma (1 + c - a - b) * Complex.Gamma (c - 1) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b))) * hgW20 a b c ξ := by
  have hc' : ∀ n : ℕ, 2 - (a + b - c + 1) + n ≠ 0 := fun n ↦ by
    simpa [show 2 - (a + b - c + 1) = c - a - b + 1 by ring] using hcab n
  have hcab' : ∀ k : ℤ, (a + b - c + 1) - a - b ≠ k := fun k hk ↦
    hc (1 - k) (by push_cast; linear_combination -hk)
  rw [hgW21_eq_hgW20_one_sub,
    hgW20_connection hc' hcab' ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩,
    hgW11_eq_hgW10_one_sub, hgW21_eq_hgW20_one_sub, sub_sub_cancel,
    show a + b - (a + b - c + 1) + 1 = c by ring,
    show 2 - (a + b - c + 1) = 1 + c - a - b by ring,
    show a + b - c + 1 - a - b = 1 - c by ring, show a + b - (a + b - c + 1) = c - 1 by ring,
    show a - (a + b - c + 1) + 1 = c - b by ring, show b - (a + b - c + 1) + 1 = c - a by ring]
  ring

/-! ### 2. Case `(II)`: Degenerate Sum `a + b = c` (`c ∉ ℤ`) -/

/-- Entire removable-singularity-guarded version of `(ψ(a) + ψ(b) + 2 γ_E) / (Γ(a) Γ(b))`,
defined via the derivative of the entire reciprocal Gamma function `z ↦ (Γ(z))⁻¹` so that it
remains entire on `ℂ × ℂ` across all nonpositive integer values of `a` and `b`. -/
def digammaPairDivGamma (a b : ℂ) : ℂ :=
  2 * (Real.eulerMascheroniConstant : ℂ) * (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ -
    deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) a * (Complex.Gamma b)⁻¹ -
    (Complex.Gamma a)⁻¹ * deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) b

/-- Definitional expansion of `digammaPairDivGamma`. -/
theorem digammaPairDivGamma_def (a b : ℂ) :
    digammaPairDivGamma a b =
      2 * (Real.eulerMascheroniConstant : ℂ) * (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ -
        deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) a * (Complex.Gamma b)⁻¹ -
        (Complex.Gamma a)⁻¹ * deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) b := rfl

/-- Pointwise evaluation of `digammaPairDivGamma`. -/
@[simp, grind =]
theorem digammaPairDivGamma_apply (a b : ℂ) :
    digammaPairDivGamma a b =
      2 * (Real.eulerMascheroniConstant : ℂ) * (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ -
        deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) a * (Complex.Gamma b)⁻¹ -
        (Complex.Gamma a)⁻¹ * deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) b := rfl

/-- Upper-parameter symmetry `digammaPairDivGamma a b = digammaPairDivGamma b a`. -/
theorem digammaPairDivGamma_symm (a b : ℂ) :
    digammaPairDivGamma a b = digammaPairDivGamma b a := by
  simp only [digammaPairDivGamma_apply]; ring

private lemma differentiable_digammaPairDivGamma_comp {fa fb : ℂ → ℂ}
    (hfa : Differentiable ℂ fa) (hfb : Differentiable ℂ fb) :
    Differentiable ℂ (fun u ↦ digammaPairDivGamma (fa u) (fb u)) := by
  have hq : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) :=
    Complex.differentiable_one_div_Gamma
  have hqd : Differentiable ℂ (deriv fun z : ℂ ↦ (Complex.Gamma z)⁻¹) := fun z ↦
    ((hq.differentiableOn.analyticOnNhd isOpen_univ).deriv z (Set.mem_univ z)).differentiableAt
  simp only [digammaPairDivGamma_apply]
  exact (((((hq.comp hfa).const_mul _).fun_mul (hq.comp hfb)).fun_sub
    ((hqd.comp hfa).fun_mul (hq.comp hfb))).fun_sub ((hq.comp hfa).fun_mul (hqd.comp hfb)))

/-- Entireness of `digammaPairDivGamma` in its first complex parameter. -/
theorem differentiable_digammaPairDivGamma_left (b : ℂ) :
    Differentiable ℂ (fun a : ℂ ↦ digammaPairDivGamma a b) :=
  differentiable_digammaPairDivGamma_comp differentiable_id (differentiable_const b)

/-- Entireness of `digammaPairDivGamma` in its second complex parameter. -/
theorem differentiable_digammaPairDivGamma_right (a : ℂ) :
    Differentiable ℂ (fun b : ℂ ↦ digammaPairDivGamma a b) :=
  differentiable_digammaPairDivGamma_comp (differentiable_const a) differentiable_id

private lemma deriv_inv_Gamma_eq_neg_digamma_div {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) s = -Complex.digamma s * (Complex.Gamma s)⁻¹ := by
  have hd : HasDerivAt (fun z : ℂ ↦ (Complex.Gamma z)⁻¹)
      (-(deriv Complex.Gamma s) / (Complex.Gamma s) ^ 2) s :=
    (Complex.differentiableAt_Gamma s hs).hasDerivAt.inv (Complex.Gamma_ne_zero hs)
  rw [hd.deriv, Complex.digamma_def, logDeriv_apply]; field_simp [Complex.Gamma_ne_zero hs]

private lemma deriv_inv_Gamma_nat_add_one (n : ℕ) :
    deriv (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) ((n : ℂ) + 1) =
      (((Real.eulerMascheroniConstant : ℂ) - ∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) /
        (n ! : ℂ)) := by
  have hn : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := fun m h ↦ by
    have hr : (n : ℝ) + 1 = -(m : ℝ) := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  rw [deriv_inv_Gamma_eq_neg_digamma_div hn, Complex.digamma_nat_add_one n,
    Complex.Gamma_nat_eq_factorial n, harmonic]; push_cast; ring

/-- Away from nonpositive integer poles (`a, b ∉ -ℕ₀`), `digammaPairDivGamma a b` coincides with
`(ψ(a) + ψ(b) + 2 γ_E) / (Γ(a) Γ(b))`. -/
theorem digammaPairDivGamma_eq_digamma {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ))
    (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) :
    digammaPairDivGamma a b =
      (Complex.digamma a + Complex.digamma b + 2 * (Real.eulerMascheroniConstant : ℂ)) /
        (Complex.Gamma a * Complex.Gamma b) := by
  rw [digammaPairDivGamma_apply, deriv_inv_Gamma_eq_neg_digamma_div ha,
    deriv_inv_Gamma_eq_neg_digamma_div hb]; simp only [div_eq_mul_inv, mul_inv]; ring

private lemma regularizedGaussHGFun_one_eq_ordinary (a b z : ℂ) :
    Complex.regularizedGaussHGFun a b 1 z = ordinaryHypergeometric a b 1 z := by
  have hc1 : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hr : (1 : ℝ) = -(k : ℝ) := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := (Complex.ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (z := z) hc1).symm
  rwa [Complex.Gamma_one, div_one] at h

/-- **Entire regularized Case `(II)` expansion** of `₂F̃₁(a, b; a + b; ξ)` at `ξ = 1` on `(0, 1)`
(valid for all `a, b ∈ ℂ`, including polynomial parameters `a ∈ -ℕ₀` or `b ∈ -ℕ₀`):
`₂F̃₁(a, b; a + b; ξ) = -digammaPairDivGamma a b * hgW11 a b (a + b) ξ -`
`(Γ(a))⁻¹ * (Γ(b))⁻¹ * hgW21Ln a b ξ`. -/
theorem regularizedGaussHGFun_add_eq_entire (a b : ℂ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    Complex.regularizedGaussHGFun a b (a + b) (ξ : ℂ) =
      -digammaPairDivGamma a b * hgW11 a b (a + b) ξ -
        (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ * hgW21Ln a b ξ := by
  obtain ⟨hnorm_ξ, hnorm_w⟩ := norm_ofReal_Ioo hξ
  set w : ℂ := ((1 - ξ : ℝ) : ℂ)
  have hw_pos : 0 < 1 - ξ := sub_pos.mpr hξ.2
  let q : ℂ → ℂ := fun z ↦ (Complex.Gamma z)⁻¹
  let L : ℂ → ℂ := fun ε ↦
    Complex.sin (Real.pi * ε) * Complex.regularizedGaussHGFun a b (a + b + ε) (ξ : ℂ)
  let R₁ : ℂ → ℂ := fun ε ↦ q (b + ε) * q (a + ε) * Complex.regularizedGaussHGFun a b (1 - ε) w
  let R₂ : ℂ → ℂ := fun ε ↦
    w ^ ε * q a * q b * Complex.regularizedGaussHGFun (b + ε) (a + ε) (1 + ε) w
  let R : ℂ → ℂ := fun ε ↦ (Real.pi : ℂ) * (R₁ ε - R₂ ε)
  have hLR_ev : L =ᶠ[𝓝 0] R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with ε hε
    rcases eq_or_ne ε 0 with rfl | hε0
    · dsimp only [L, R, R₁, R₂]
      rw [mul_zero, Complex.sin_zero, zero_mul, add_zero, add_zero, sub_zero, add_zero,
        Complex.cpow_zero, one_mul, mul_comm (q b) (q a),
        show Complex.regularizedGaussHGFun b a 1 w = Complex.regularizedGaussHGFun a b 1 w by
          rw [regularizedGaussHGFun_one_eq_ordinary, regularizedGaussHGFun_one_eq_ordinary,
            ordinaryHypergeometric_symm], sub_self, mul_zero]
    · rw [Metric.mem_ball, dist_zero_right] at hε
      have hε_ni : ∀ k : ℤ, ε ≠ k := fun k hk ↦ by
        subst hk
        rcases eq_or_ne k 0 with rfl | hk0
        · exact hε0 (by simp)
        · have h1 : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
            rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hk0
          linarith
      have hconn := regularizedGaussHGFun_connection_one_sub
        (a := a) (b := b) (c := a + b + ε) (fun k hk ↦ hε_ni k (by linear_combination hk)) hξ
      obtain ⟨hp1, hp2⟩ := sin_mul_gamma_reflection hε_ni
      rw [show a + b + ε - a - b = ε by ring, show a + b + ε - a = b + ε by ring,
        show a + b + ε - b = a + ε by ring, show a + b - (a + b + ε) + 1 = 1 - ε by ring,
        show a + b - (a + b + ε) = -ε by ring, show ε + 1 = 1 + ε by ring] at hconn
      dsimp only [L, R, R₁, R₂, q, w]; rw [hconn]; simp only [div_eq_mul_inv, mul_inv]
      rw [show (1 : ℂ) + ε = ε + 1 by ring]
      linear_combination
        ((Complex.Gamma (b + ε))⁻¹ * (Complex.Gamma (a + ε))⁻¹ *
          Complex.regularizedGaussHGFun a b (1 - ε) ((1 - ξ : ℝ) : ℂ)) * hp1 +
        (((1 - ξ : ℝ) : ℂ) ^ ε * (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ *
          Complex.regularizedGaussHGFun (b + ε) (a + ε) (ε + 1) ((1 - ξ : ℝ) : ℂ)) * hp2
  have hd_q_add : ∀ c : ℂ, HasDerivAt (fun ε : ℂ ↦ q (c + ε)) (deriv q c) 0 := fun c ↦ by
    simpa using (Complex.differentiable_one_div_Gamma (c + 0)).hasDerivAt.comp_const_add c 0
  have hd_L : HasDerivAt L
      ((Real.pi : ℂ) * Complex.regularizedGaussHGFun a b (a + b) (ξ : ℂ)) 0 := by
    have hd_sin : HasDerivAt (fun ε : ℂ ↦ Complex.sin (Real.pi * ε)) (Real.pi : ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (Real.pi : ℂ)).csin
    simpa [L] using hd_sin.fun_mul (differentiable_regularizedGaussHGFun_params
      (differentiable_const a) (differentiable_const b)
      (differentiable_id.const_add (a + b)) hnorm_ξ 0).hasDerivAt
  have hid : Differentiable ℂ (fun z : ℂ ↦ z) := differentiable_id
  have hd_hg1 := hasSum_deriv_regularizedGaussHGFun_params (differentiable_const a)
    (differentiable_const b) ((differentiable_const (1 : ℂ)).fun_sub hid) hnorm_w 0
  have hd_hg2 := hasSum_deriv_regularizedGaussHGFun_params
    ((differentiable_const b).fun_add hid) ((differentiable_const a).fun_add hid)
    ((differentiable_const (1 : ℂ)).fun_add hid) hnorm_w 0
  have hdiff_hg :
      deriv (fun ε : ℂ ↦ Complex.regularizedGaussHGFun a b (1 - ε) w) 0 -
        deriv (fun ε : ℂ ↦ Complex.regularizedGaussHGFun (b + ε) (a + ε) (1 + ε) w) 0 =
      -2 * (Real.eulerMascheroniConstant : ℂ) * ordinaryHypergeometric a b 1 w -
        ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n := by
    have hsub' := (hd_hg1.2.sub hd_hg2.2).congr_fun fun n ↦ (by
      have hf1 : (fun ε : ℂ ↦ (Complex.regularizedGaussHGFunSeries a b (1 - ε)).coeff n * w ^ n) =
          fun ε ↦ ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (n ! : ℂ) * w ^ n) *
            q (((n : ℂ) + 1) - ε) := funext fun ε ↦ by
        rw [Complex.coeff_regularizedGaussHGFunSeries, show 1 - ε + n = ((n : ℂ) + 1) - ε by ring]
        dsimp only [q]; simp only [div_eq_mul_inv, mul_inv]; ring
      have hf2 : (fun ε : ℂ ↦
          (Complex.regularizedGaussHGFunSeries (b + ε) (a + ε) (1 + ε)).coeff n * w ^ n) =
          fun ε ↦ ((n ! : ℂ)⁻¹ * w ^ n) *
            (((ascPochhammer ℂ n).eval (b + ε) * (ascPochhammer ℂ n).eval (a + ε)) *
              q (((n : ℂ) + 1) + ε)) := funext fun ε ↦ by
        rw [Complex.coeff_regularizedGaussHGFunSeries, show 1 + ε + n = ((n : ℂ) + 1) + ε by ring]
        dsimp only [q]; simp only [div_eq_mul_inv, mul_inv]; ring
      have hd1 : HasDerivAt (fun ε : ℂ ↦ q (((n : ℂ) + 1) - ε)) (-deriv q ((n : ℂ) + 1)) 0 := by
        simpa using (Complex.differentiable_one_div_Gamma
          (((n : ℂ) + 1) - 0)).hasDerivAt.comp_const_sub ((n : ℂ) + 1) 0
      have hd_p : ∀ c : ℂ, HasDerivAt (fun ε : ℂ ↦ (ascPochhammer ℂ n).eval (c + ε))
          ((ascPochhammer ℂ n).derivative.eval c) 0 := fun c ↦ by
        simpa using ((ascPochhammer ℂ n).hasDerivAt (c + 0)).comp_const_add c 0
      rw [hf1, (hd1.const_mul _).deriv, hf2,
        ((((hd_p b).fun_mul (hd_p a)).fun_mul (hd_q_add ((n : ℂ) + 1))).const_mul _).deriv,
        show q (((n : ℂ) + 1) + 0) = ((n ! : ℂ))⁻¹ by
          dsimp only [q]; rw [add_zero, Complex.Gamma_nat_eq_factorial n],
        add_zero, add_zero, show q = fun z : ℂ ↦ (Complex.Gamma z)⁻¹ from rfl,
        deriv_inv_Gamma_nat_add_one n, frobeniusLogCoeff_eq_poly_deriv,
        ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
      field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]; ring :
      deriv (fun ε : ℂ ↦ (Complex.regularizedGaussHGFunSeries a b (1 - ε)).coeff n * w ^ n) 0 -
        deriv (fun ε : ℂ ↦
          (Complex.regularizedGaussHGFunSeries (b + ε) (a + ε) (1 + ε)).coeff n * w ^ n) 0 =
      -2 * (Real.eulerMascheroniConstant : ℂ) *
          (ordinaryHypergeometricCoefficient a b 1 n * w ^ n) -
        frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n).symm
    have hlog_sum : HasSum (fun n : ℕ ↦ frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n)
        (-2 * (Real.eulerMascheroniConstant : ℂ) * ordinaryHypergeometric a b 1 w -
          (deriv (fun ε : ℂ ↦ Complex.regularizedGaussHGFun a b (1 - ε) w) 0 -
            deriv (fun ε : ℂ ↦ Complex.regularizedGaussHGFun (b + ε) (a + ε) (1 + ε) w) 0)) :=
      (((hasSum_ordinaryHypergeometric a b 1 hnorm_w).mul_left
        (-2 * (Real.eulerMascheroniConstant : ℂ))).sub hsub').congr_fun fun n ↦ by ring
    exact eq_sub_of_add_eq' (by rw [hlog_sum.tsum_eq]; ring)
  have hd_R1 : HasDerivAt R₁
      ((deriv q b * q a + q b * deriv q a) * ordinaryHypergeometric a b 1 w +
        q b * q a * deriv (fun ε : ℂ ↦ Complex.regularizedGaussHGFun a b (1 - ε) w) 0) 0 :=
    (((hd_q_add b).fun_mul (hd_q_add a)).fun_mul hd_hg1.1.hasDerivAt).congr_deriv
      (by rw [add_zero, add_zero, sub_zero, regularizedGaussHGFun_one_eq_ordinary])
  have hd_cpow : HasDerivAt (fun ε : ℂ ↦ w ^ ε) (Real.log (1 - ξ) : ℂ) 0 := by
    have hne : w ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    exact ((hasDerivAt_id' (0 : ℂ)).const_cpow (Or.inl hne)).congr_deriv
      (by dsimp only [w]; rw [Complex.cpow_zero, one_mul, mul_one, Complex.ofReal_log hw_pos.le])
  have hd_R2 : HasDerivAt R₂
      ((Real.log (1 - ξ) : ℂ) * q a * q b * ordinaryHypergeometric a b 1 w +
        q a * q b * deriv (fun ε : ℂ ↦
          Complex.regularizedGaussHGFun (b + ε) (a + ε) (1 + ε) w) 0) 0 :=
    (((hd_cpow.mul_const (q a)).mul_const (q b)).fun_mul hd_hg2.1.hasDerivAt).congr_deriv
      (by rw [add_zero, add_zero, add_zero, Complex.cpow_zero, one_mul,
        regularizedGaussHGFun_one_eq_ordinary, ordinaryHypergeometric_symm b a])
  have hdiff_eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (hd_L.deriv.symm.trans (hLR_ev.deriv_eq.trans ((hd_R1.fun_sub hd_R2).const_mul _).deriv))
  rw [hdiff_eq, hgW11_apply, show a + b - (a + b) + 1 = (1 : ℂ) by ring, hgW21Ln_apply,
    digammaPairDivGamma_apply]
  dsimp only [q, w] at hdiff_hg ⊢
  linear_combination (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ * hdiff_hg

/-- **Entire Case `(II)` expansion** of `₂F₁(a, b; a + b; ξ)` at `ξ = 1` on `(0, 1)`: for
`a + b + n ≠ 0` (`∀ n : ℕ`), valid across all `a, b ∈ ℂ` (including `a ∈ -ℕ₀` or `b ∈ -ℕ₀`),
`₂F₁(a, b; a + b; ξ) = -Γ(a + b) * digammaPairDivGamma a b * hgW11 a b (a + b) ξ -`
`(Γ(a + b) / (Γ(a) Γ(b))) * hgW21Ln a b ξ`. -/
theorem ordinaryHypergeometric_add_eq_entire {a b : ℂ} (hab : ∀ n : ℕ, a + b + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b (a + b) (ξ : ℂ) =
      -Complex.Gamma (a + b) * digammaPairDivGamma a b * hgW11 a b (a + b) ξ -
        (Complex.Gamma (a + b) / (Complex.Gamma a * Complex.Gamma b)) * hgW21Ln a b ξ := by
  rw [ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ fun k hk ↦ hab k (by linear_combination hk),
    regularizedGaussHGFun_add_eq_entire a b hξ]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Connection formula `(B.8)` in Frobenius entire form**: for `a + b + n ≠ 0` (`∀ n : ℕ`) and
`ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW10 a b (a + b) ξ = -Γ(a + b) * digammaPairDivGamma a b * hgW11 a b (a + b) ξ -`
`(Γ(a + b) / (Γ(a) Γ(b))) * hgW21Ln a b ξ`. -/
theorem hgW10_add_connection_entire {a b : ℂ} (hab : ∀ n : ℕ, a + b + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW10 a b (a + b) ξ =
      -Complex.Gamma (a + b) * digammaPairDivGamma a b * hgW11 a b (a + b) ξ -
        (Complex.Gamma (a + b) / (Complex.Gamma a * Complex.Gamma b)) * hgW21Ln a b ξ :=
  ordinaryHypergeometric_add_eq_entire hab hξ

/-- **Connection formula `(B.8)` in Frobenius digamma form**: when `a, b ∉ -ℕ₀` and
`a + b + n ≠ 0` (`∀ n : ℕ`), on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW10 a b (a + b) ξ = -(Γ(a + b) / (Γ(a) Γ(b))) *`
`((ψ(a) + ψ(b) + 2 γ_E) * hgW11 a b (a + b) ξ + hgW21Ln a b ξ)`. -/
theorem hgW10_add_connection_digamma {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ))
    (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (hab : ∀ n : ℕ, a + b + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW10 a b (a + b) ξ =
      -(Complex.Gamma (a + b) / (Complex.Gamma a * Complex.Gamma b)) *
        ((Complex.digamma a + Complex.digamma b + 2 * (Real.eulerMascheroniConstant : ℂ)) *
          hgW11 a b (a + b) ξ + hgW21Ln a b ξ) := by
  rw [hgW10_add_connection_entire hab hξ, digammaPairDivGamma_eq_digamma ha hb]; ring

private lemma norm_frobeniusLogTerm_le {a b : ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ‖a‖ + 1 ≤ R) (hb : ‖b‖ + 1 ≤ R) (w : ℂ) (n : ℕ) :
    ‖frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n‖ ≤
      4 * ((n : ℝ) * ordinaryHypergeometricCoefficient R R (1 : ℝ) n * ‖w‖ ^ n) := by
  have hderiv_le : ∀ z : ℂ, ‖(ascPochhammer ℂ n).derivative.eval z‖ ≤
      (n : ℝ) * (ascPochhammer ℝ n).eval (‖z‖ + 1) := fun z ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul,
        derivative_add, derivative_X, derivative_natCast, add_zero, eval_one, mul_one,
        eval_add, eval_X, eval_natCast, ascPochhammer_succ_eval, Nat.cast_succ]
      have h1 : ‖z + (m : ℂ)‖ ≤ ‖z‖ + 1 + (m : ℝ) := by
        have h := norm_add_le z (m : ℂ); rw [Complex.norm_natCast] at h; linarith
      refine ((norm_add_le _ _).trans (by rw [norm_mul])).trans ?_
      have hp_pos := (ascPochhammer_pos m (‖z‖ + 1) (by positivity)).le
      have hle2 : ‖(ascPochhammer ℂ m).eval z‖ ≤
          (ascPochhammer ℝ m).eval (‖z‖ + 1) * (‖z‖ + 1 + (m : ℝ)) :=
        (norm_ascPochhammer_eval_le_real z m).trans (le_mul_of_one_le_right hp_pos
          (by linarith [norm_nonneg z, Nat.cast_nonneg (α := ℝ) m]))
      exact (add_le_add (mul_le_mul ih h1 (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg m) hp_pos)) hle2).trans_eq (by ring)
  have hpa := (norm_ascPochhammer_eval_le_real a n).trans
    (ascPochhammer_real_mono n (by positivity) ha)
  have hpb := (norm_ascPochhammer_eval_le_real b n).trans
    (ascPochhammer_real_mono n (by positivity) hb)
  have hdpa := (hderiv_le a).trans
    (mul_le_mul_of_nonneg_left (ascPochhammer_real_mono n (by positivity) ha) (Nat.cast_nonneg n))
  have hdpb := (hderiv_le b).trans
    (mul_le_mul_of_nonneg_left (ascPochhammer_real_mono n (by positivity) hb) (Nat.cast_nonneg n))
  have hharm : ‖∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹‖ ≤ (n : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by simp : ∑ _j ∈ Finset.range n, (1 : ℝ) = n))
    rw [norm_inv, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
  have hposR := (ascPochhammer_pos n R hR).le
  have hnum : ‖frobeniusLogCoeff a b n‖ ≤ 4 * (n : ℝ) * (ascPochhammer ℝ n).eval R ^ 2 := by
    rw [frobeniusLogCoeff_eq_poly_deriv, sq]
    have ht1 : ‖(ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval b‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
      rw [norm_mul, ← mul_assoc]; exact mul_le_mul hdpa hpb (norm_nonneg _) (by positivity)
    have ht2 : ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval b‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
      rw [norm_mul]; exact (mul_le_mul hpa hdpb (norm_nonneg _) hposR).trans_eq (by ring)
    have ht3 : ‖2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
        (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b‖ ≤
        2 * (n : ℝ) * ((ascPochhammer ℝ n).eval R * (ascPochhammer ℝ n).eval R) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hharm zero_le_two)
        hpa (norm_nonneg _) (by positivity)) hpb (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans (by linarith)
  rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (by positivity))
    (pow_nonneg (norm_nonneg w) n)).trans_eq ?_
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one ℝ n]
  field_simp [(Nat.cast_pos.mpr n.factorial_pos).ne']

private lemma summable_frobeniusLogCoeff_bound {R : ℝ} (hR : 0 < R) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      4 * ((n : ℝ) * ordinaryHypergeometricCoefficient R R (1 : ℝ) n * r ^ n)) := by
  have heul := (Complex.hasSum_eulerThetaOp_ball zero_lt_one
    (fun z hz ↦ hasSum_ordinaryHypergeometric (R : ℂ) (R : ℂ) 1 hz)
    (z := (r : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg hr0])).summable
  refine (heul.norm.mul_left 4).congr fun n ↦ ?_
  have hc_pos : 0 ≤ ordinaryHypergeometricCoefficient R R (1 : ℝ) n := by
    simp only [ordinaryHypergeometricCoefficient]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (ascPochhammer_pos n R hR).le) (ascPochhammer_pos n R hR).le)
      (inv_nonneg.mpr (ascPochhammer_pos n 1 zero_lt_one).le)
  have hcast : ordinaryHypergeometricCoefficient (R : ℂ) (R : ℂ) 1 n =
      Complex.ofReal (ordinaryHypergeometricCoefficient R R (1 : ℝ) n) := by
    rw [ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient,
      ← Complex.ofReal_one, ascPochhammer_eval_ofReal_eq, ascPochhammer_eval_ofReal_eq]
    push_cast; rfl
  rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hc_pos) (pow_nonneg hr0 n))]

/-- **Expansion `(B.8)` in power-series digamma form**: when `a, b ∉ -ℕ₀` and `a + b + n ≠ 0`
(`∀ n : ℕ`), on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`₂F₁(a, b; a + b; ξ) = (Γ(a + b) / (Γ(a) Γ(b))) * ∑' n : ℕ, (a)_n (b)_n / (n!)^2 *`
`(2 ψ(n + 1) - ψ(a + n) - ψ(b + n) - Real.log (1 - ξ)) * (1 - ξ)^n`. -/
theorem ordinaryHypergeometric_add_eq_tsum_one_sub {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ))
    (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (hab : ∀ n : ℕ, a + b + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b (a + b) (ξ : ℂ) =
      (Complex.Gamma (a + b) / (Complex.Gamma a * Complex.Gamma b)) *
        ∑' n : ℕ, (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / ((n ! : ℂ) ^ 2) *
          (2 * Complex.digamma (n + 1) - Complex.digamma (a + n) - Complex.digamma (b + n) -
            Real.log (1 - ξ)) * ((1 - ξ : ℝ) : ℂ) ^ n := by
  set w : ℂ := ((1 - ξ : ℝ) : ℂ)
  have hnorm_w : ‖w‖ < 1 := (norm_ofReal_Ioo hξ).2
  set R : ℝ := max (‖a‖ + 1) (‖b‖ + 1)
  have hlog : Summable (fun n : ℕ ↦ frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n) :=
    Summable.of_norm ((summable_frobeniusLogCoeff_bound (by positivity) (norm_nonneg w)
      hnorm_w).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_frobeniusLogTerm_le (by positivity) (le_max_left _ _) (le_max_right _ _) w))
  have hcomb : HasSum (fun n : ℕ ↦
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / ((n ! : ℂ) ^ 2) *
        (2 * Complex.digamma (n + 1) - Complex.digamma (a + n) - Complex.digamma (b + n) -
          Real.log (1 - ξ)) * w ^ n)
      (-(Complex.digamma a + Complex.digamma b + 2 * (Real.eulerMascheroniConstant : ℂ) +
          (Real.log (1 - ξ) : ℂ)) * ordinaryHypergeometric a b 1 w -
        ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n) :=
    (((hasSum_ordinaryHypergeometric a b 1 hnorm_w).mul_left
      (-(Complex.digamma a + Complex.digamma b + 2 * (Real.eulerMascheroniConstant : ℂ) +
        (Real.log (1 - ξ) : ℂ)))).sub hlog.hasSum).congr_fun fun n ↦ by
      rw [frobeniusLogCoeff_eq_digamma ha hb n, ordinaryHypergeometricCoefficient,
        ascPochhammer_eval_one]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]; ring
  rw [show ordinaryHypergeometric a b (a + b) (ξ : ℂ) = hgW10 a b (a + b) ξ from rfl,
    hgW10_add_connection_digamma ha hb hab hξ, hgW11_apply,
    show a + b - (a + b) + 1 = (1 : ℂ) by ring, hgW21Ln_apply]
  have hval := hcomb.tsum_eq; dsimp only [w] at hval
  linear_combination -(Complex.Gamma (a + b) / (Complex.Gamma a * Complex.Gamma b)) * hval

/-- **Connection formula `(B.6)` specialized to Case `(II)` (`c = a + b`, `a + b ∉ ℤ`)**:
on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW11 a b (a + b) ξ = (Γ(1 - a - b) / (Γ(1 - a) Γ(1 - b))) * hgW10 a b (a + b) ξ +`
`(Γ(a + b - 1) / (Γ(a) Γ(b))) * hgW20 a b (a + b) ξ`. -/
theorem hgW11_add_connection {a b : ℂ} (hab : ∀ k : ℤ, a + b ≠ k)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW11 a b (a + b) ξ =
      (Complex.Gamma (1 - a - b) / (Complex.Gamma (1 - a) * Complex.Gamma (1 - b))) *
        hgW10 a b (a + b) ξ +
      (Complex.Gamma (a + b - 1) / (Complex.Gamma a * Complex.Gamma b)) *
        hgW20 a b (a + b) ξ := by
  have hc1 : ∀ n : ℕ, a + b - (a + b) + 1 + n ≠ 0 := fun n ↦ by
    rw [show a + b - (a + b) + 1 + (n : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    exact_mod_cast Nat.succ_ne_zero n
  have h := hgW11_connection (a := a) (b := b) (c := a + b) hc1 hab hξ
  rw [show a + b - (a + b) + 1 = 1 by ring, Complex.Gamma_one, one_mul,
    show 1 - (a + b) = 1 - a - b by ring, show a - (a + b) + 1 = 1 - b by ring,
    show b - (a + b) + 1 = 1 - a by ring, mul_comm (Complex.Gamma (1 - b))] at h
  linear_combination h

private lemma eqOn_univ_of_nonint {s : ℂ} {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hnon : ∀ u : ℂ, (∀ k : ℤ, u ≠ k) → (∀ k : ℤ, s - u ≠ k) → F u = G u) (a : ℂ) :
    F a = G a := by
  set u₀ : ℂ := ((|s.im| + 1 : ℝ) : ℂ) * Complex.I
  refine (hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hG.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
    (Set.mem_univ u₀) ?_ (Set.mem_univ a)
  rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
  intro r hr
  let d : ℝ := min (r / 2) (1 / 2)
  have hd : 0 < d := lt_min (half_pos hr) (by norm_num)
  refine ⟨u₀ + (d : ℂ) * Complex.I, ?_, ⟨hnon _ (fun k hk ↦ ?_) (fun k hk ↦ ?_), fun heq ↦ ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hd.le]
    linarith [min_le_left (r / 2) (1 / 2)]
  · have him := congrArg Complex.im hk; simp [u₀] at him; linarith [abs_nonneg s.im]
  · have him := congrArg Complex.im hk; simp [u₀] at him; linarith [le_abs_self s.im]
  · rw [Set.mem_singleton_iff] at heq
    have h0 : (d : ℂ) * Complex.I = 0 := by linear_combination heq
    rcases mul_eq_zero.mp h0 with hm | hI
    · exact hd.ne' (Complex.ofReal_eq_zero.mp hm)
    · exact Complex.I_ne_zero hI

private lemma digammaPairDivGamma_reflection {a b : ℂ} (hab : ∀ k : ℤ, a + b ≠ k) :
    Complex.Gamma (a + b) * (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹ *
        Complex.Gamma (1 - a - b) * digammaPairDivGamma (1 - a) (1 - b) -
      Complex.Gamma (1 - a - b) * (Complex.Gamma (1 - a))⁻¹ * (Complex.Gamma (1 - b))⁻¹ *
        Complex.Gamma (a + b) * digammaPairDivGamma a b = 1 := by
  set s : ℂ := a + b
  rw [show b = s - a by dsimp only [s]; ring, show 1 - a - (s - a) = 1 - s by ring]
  let F : ℂ → ℂ := fun u ↦
    Complex.Gamma s * (Complex.Gamma u)⁻¹ * (Complex.Gamma (s - u))⁻¹ *
      Complex.Gamma (1 - s) * digammaPairDivGamma (1 - u) (1 - (s - u)) -
    Complex.Gamma (1 - s) * (Complex.Gamma (1 - u))⁻¹ * (Complex.Gamma (1 - (s - u)))⁻¹ *
      Complex.Gamma s * digammaPairDivGamma u (s - u)
  have hid : Differentiable ℂ (fun z : ℂ ↦ z) := differentiable_id
  have hq : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) :=
    Complex.differentiable_one_div_Gamma
  have hsub := (differentiable_const s).fun_sub hid
  have h1u := (differentiable_const 1).fun_sub hid
  have h1su := (differentiable_const 1).fun_sub hsub
  have hF_diff : Differentiable ℂ F :=
    ((((hq.const_mul _).fun_mul (hq.comp hsub)).mul_const _).fun_mul
      (differentiable_digammaPairDivGamma_comp h1u h1su)).fun_sub
    (((((hq.comp h1u).const_mul _).fun_mul (hq.comp h1su)).mul_const _).fun_mul
      (differentiable_digammaPairDivGamma_comp hid hsub))
  refine eqOn_univ_of_nonint (s := s) hF_diff (differentiable_const 1) (fun u hu hsu ↦ ?_) a
  have hu_np : ∀ m : ℕ, u ≠ -(m : ℂ) := fun m h ↦ hu (-(m : ℤ)) (by push_cast; exact h)
  have hsu_np : ∀ m : ℕ, s - u ≠ -(m : ℂ) := fun m h ↦ hsu (-(m : ℤ)) (by push_cast; exact h)
  have h1u_np : ∀ m : ℕ, 1 - u ≠ -(m : ℂ) := fun m h ↦
    hu (1 + (m : ℤ)) (by push_cast; linear_combination -h)
  have h1su_np : ∀ m : ℕ, 1 - (s - u) ≠ -(m : ℂ) := fun m h ↦
    hsu (1 + (m : ℤ)) (by push_cast; linear_combination -h)
  have hGu := Complex.Gamma_ne_zero hu_np; have hGsu := Complex.Gamma_ne_zero hsu_np
  have hG1u := Complex.Gamma_ne_zero h1u_np; have hG1su := Complex.Gamma_ne_zero h1su_np
  have hsin_u := sin_pi_mul_ne_zero hu; have hsin_su := sin_pi_mul_ne_zero hsu
  have hsin_s := sin_pi_mul_ne_zero hab
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [F]
  rw [digammaPairDivGamma_eq_digamma h1u_np h1su_np, digammaPairDivGamma_eq_digamma hu_np hsu_np,
    Complex.digamma_one_sub hu, Complex.digamma_one_sub hsu]
  have hcot_sum : (Real.pi : ℂ) * Complex.cot (Real.pi * u) +
      (Real.pi : ℂ) * Complex.cot (Real.pi * (s - u)) =
      (Real.pi : ℂ) * Complex.sin (Real.pi * s) /
        (Complex.sin (Real.pi * u) * Complex.sin (Real.pi * (s - u))) := by
    rw [Complex.cot, Complex.cot,
      show (Real.pi : ℂ) * s = (Real.pi : ℂ) * u + (Real.pi : ℂ) * (s - u) by ring,
      Complex.sin_add]; field_simp [hsin_u, hsin_su]; ring
  have hprod_gamma : Complex.Gamma u * Complex.Gamma (1 - u) *
      (Complex.Gamma (s - u) * Complex.Gamma (1 - (s - u))) =
      Complex.Gamma s * Complex.Gamma (1 - s) *
        ((Real.pi : ℂ) * Complex.sin (Real.pi * s) /
          (Complex.sin (Real.pi * u) * Complex.sin (Real.pi * (s - u)))) := by
    rw [Complex.Gamma_mul_Gamma_one_sub u, Complex.Gamma_mul_Gamma_one_sub (s - u),
      Complex.Gamma_mul_Gamma_one_sub s]; field_simp [hsin_u, hsin_su, hsin_s, hpi]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hGu hGsu) (mul_ne_zero hG1u hG1su))
  calc _ = Complex.Gamma s * Complex.Gamma (1 - s) *
        ((Real.pi : ℂ) * Complex.cot (Real.pi * u) +
          (Real.pi : ℂ) * Complex.cot (Real.pi * (s - u))) := by
          field_simp [hGu, hGsu, hG1u, hG1su]; ring
    _ = _ := by rw [hcot_sum, ← hprod_gamma]; ring

/-- **Connection formula `(B.11)` in Frobenius entire form**: for all `a, b : ℂ` with
`a + b ∉ ℤ` (including polynomial cases `a ∈ ℤ` or `b ∈ ℤ`), on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW21Ln a b ξ = -Γ(1 - a - b) * digammaPairDivGamma (1 - a) (1 - b) * hgW10 a b (a + b) ξ -`
`Γ(a + b - 1) * digammaPairDivGamma a b * hgW20 a b (a + b) ξ`. -/
theorem hgW21Ln_connection_entire {a b : ℂ} (hab : ∀ k : ℤ, a + b ≠ k)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW21Ln a b ξ =
      -Complex.Gamma (1 - a - b) * digammaPairDivGamma (1 - a) (1 - b) * hgW10 a b (a + b) ξ -
        Complex.Gamma (a + b - 1) * digammaPairDivGamma a b * hgW20 a b (a + b) ξ := by
  set s : ℂ := a + b
  rw [show b = s - a by dsimp only [s]; ring, show 1 - a - (s - a) = 1 - s by ring]
  obtain ⟨hnorm_ξ, hnorm_w⟩ := norm_ofReal_Ioo hξ
  set w : ℂ := ((1 - ξ : ℝ) : ℂ)
  have hs_np : ∀ n : ℕ, s + n ≠ 0 := fun n h ↦ hab (-(n : ℤ)) (by push_cast; linear_combination h)
  have hs_ne : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h ↦ hs_np m (by linear_combination h)
  have h2s_ne : ∀ m : ℕ, 2 - s ≠ -(m : ℂ) := fun m h ↦
    hab ((m : ℤ) + 2) (by push_cast; linear_combination -h)
  let LHS : ℂ → ℂ := fun u ↦ hgW21Ln u (s - u) ξ
  let RHS : ℂ → ℂ := fun u ↦
    -Complex.Gamma (1 - s) * digammaPairDivGamma (1 - u) (1 - (s - u)) * hgW10 u (s - u) s ξ -
      Complex.Gamma (s - 1) * digammaPairDivGamma u (s - u) * hgW20 u (s - u) s ξ
  have hid : Differentiable ℂ (fun z : ℂ ↦ z) := differentiable_id
  have hsub := (differentiable_const s).fun_sub hid
  have h1u := (differentiable_const 1).fun_sub hid
  have h1su := (differentiable_const 1).fun_sub hsub
  have hLHS_diff : Differentiable ℂ LHS := by
    have hf : Differentiable ℂ (fun u ↦ ordinaryHypergeometric u (s - u) 1 w) := by
      simpa only [regularizedGaussHGFun_one_eq_ordinary] using
        differentiable_regularizedGaussHGFun_params hid hsub (differentiable_const 1) hnorm_w
    have hg : Differentiable ℂ (fun u ↦
        ∑' n : ℕ, frobeniusLogCoeff u (s - u) n / ((n ! : ℂ) ^ 2) * w ^ n) := fun u₀ ↦ by
      have hRpos : 0 < ‖u₀‖ + ‖s‖ + 2 := by positivity
      let F : ℕ → ℂ → ℂ := fun n u ↦ frobeniusLogCoeff u (s - u) n / ((n ! : ℂ) ^ 2) * w ^ n
      have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball u₀ 1) := fun n ↦ by
        have hfun : F n = fun u ↦ ((n ! : ℂ) ^ 2)⁻¹ * w ^ n *
            ((ascPochhammer ℂ n).derivative.eval u * (ascPochhammer ℂ n).eval (s - u) +
              (ascPochhammer ℂ n).eval u * (ascPochhammer ℂ n).derivative.eval (s - u) -
              2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
                (ascPochhammer ℂ n).eval u * (ascPochhammer ℂ n).eval (s - u)) := funext fun u ↦ by
          dsimp only [F]; rw [frobeniusLogCoeff_eq_poly_deriv]; ring
        rw [hfun]
        exact (((((ascPochhammer ℂ n).derivative.differentiable.fun_mul
          ((ascPochhammer ℂ n).differentiable.comp hsub)).fun_add
          ((ascPochhammer ℂ n).differentiable.fun_mul
            ((ascPochhammer ℂ n).derivative.differentiable.comp hsub))).fun_sub
          (((ascPochhammer ℂ n).differentiable.const_mul _).fun_mul
            ((ascPochhammer ℂ n).differentiable.comp hsub))).const_mul _).differentiableOn
      exact (Complex.differentiableOn_tsum_of_summable_norm
        (summable_frobeniusLogCoeff_bound hRpos (norm_nonneg w) hnorm_w)
        hF_diff Metric.isOpen_ball fun n u hu ↦ by
          rw [Metric.mem_ball, dist_eq_norm] at hu
          have htri := norm_add_le (u - u₀) u₀; rw [sub_add_cancel] at htri
          exact norm_frobeniusLogTerm_le hRpos
            (by linarith [norm_nonneg s]) (by linarith [norm_sub_le s u, norm_nonneg u₀]) w n
        ).differentiableAt (Metric.ball_mem_nhds u₀ zero_lt_one)
    exact (hf.mul_const _).fun_add hg
  have hRHS_diff : Differentiable ℂ RHS := by
    have hw10 : Differentiable ℂ (fun u ↦ hgW10 u (s - u) s ξ) := by
      simpa only [hgW10_apply, ← ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ hs_ne] using
        (differentiable_regularizedGaussHGFun_params hid hsub
          (differentiable_const s) hnorm_ξ).mul_const (Complex.Gamma s)
    have hw20 : Differentiable ℂ (fun u ↦ hgW20 u (s - u) s ξ) := by
      simpa only [hgW20_apply, ← ordinaryHypergeometric_eq_reg_mul_Gamma _ _ _ _ h2s_ne] using
        ((differentiable_regularizedGaussHGFun_params (hid.sub_const s |>.add_const 1)
          ((hsub.sub_const s).add_const 1) (differentiable_const (2 - s)) hnorm_ξ).mul_const
          (Complex.Gamma (2 - s))).const_mul ((ξ : ℂ) ^ (1 - s))
    exact (((differentiable_digammaPairDivGamma_comp h1u h1su).const_mul _).fun_mul hw10).fun_sub
      (((differentiable_digammaPairDivGamma_comp hid hsub).const_mul _).fun_mul hw20)
  refine eqOn_univ_of_nonint (s := s) hLHS_diff hRHS_diff (fun u hu hsu ↦ ?_) a
  have hGu := Complex.Gamma_ne_zero (fun m h ↦ hu (-(m : ℤ)) (by push_cast; exact h))
  have hGsu := Complex.Gamma_ne_zero (fun m h ↦ hsu (-(m : ℤ)) (by push_cast; exact h))
  have hab_u : ∀ k : ℤ, u + (s - u) ≠ k := fun k hk ↦ hab k (by linear_combination hk)
  have h1 := hgW10_add_connection_entire (a := u) (b := s - u)
    (fun n h ↦ hs_np n (by linear_combination h)) hξ
  have h2 := hgW11_add_connection (a := u) (b := s - u) hab_u hξ
  have href := digammaPairDivGamma_reflection (a := u) (b := s - u) hab_u
  rw [show u + (s - u) = s by ring] at h1 h2 href
  rw [show 1 - u - (s - u) = 1 - s by ring] at h2 href
  dsimp only [LHS, RHS]
  apply mul_left_cancel₀ (div_ne_zero (Complex.Gamma_ne_zero hs_ne) (mul_ne_zero hGu hGsu))
  simp only [div_eq_mul_inv, mul_inv] at h1 h2 href ⊢
  linear_combination h1 - Complex.Gamma s * digammaPairDivGamma u (s - u) * h2 +
    hgW10 u (s - u) s ξ * href

/-- **Connection formula `(B.11)` in digamma form**: when `a, b, 1 - a, 1 - b ∉ -ℕ₀` and
`a + b ∉ ℤ`, on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW21Ln a b ξ = -(ψ(1 - a) + ψ(1 - b) + 2 γ_E) * (Γ(1 - a - b) / (Γ(1 - a) Γ(1 - b))) *`
`hgW10 a b (a + b) ξ - (ψ(a) + ψ(b) + 2 γ_E) * (Γ(a + b - 1) / (Γ(a) Γ(b))) *`
`hgW20 a b (a + b) ξ`. -/
theorem hgW21Ln_connection_digamma {a b : ℂ} (hab : ∀ k : ℤ, a + b ≠ k)
    (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (hb : ∀ m : ℕ, b ≠ -(m : ℂ))
    (h1a : ∀ m : ℕ, 1 - a ≠ -(m : ℂ)) (h1b : ∀ m : ℕ, 1 - b ≠ -(m : ℂ))
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW21Ln a b ξ =
      -(Complex.digamma (1 - a) + Complex.digamma (1 - b) +
          2 * (Real.eulerMascheroniConstant : ℂ)) *
        (Complex.Gamma (1 - a - b) / (Complex.Gamma (1 - a) * Complex.Gamma (1 - b))) *
        hgW10 a b (a + b) ξ -
      (Complex.digamma a + Complex.digamma b + 2 * (Real.eulerMascheroniConstant : ℂ)) *
        (Complex.Gamma (a + b - 1) / (Complex.Gamma a * Complex.Gamma b)) *
        hgW20 a b (a + b) ξ := by
  rw [hgW21Ln_connection_entire hab hξ, digammaPairDivGamma_eq_digamma h1a h1b,
    digammaPairDivGamma_eq_digamma ha hb]; ring

/-! ### 3. Case `(III)`: Logarithmic Origin Endpoint `c = 1` (`a + b ∉ ℤ`) -/

/-- **Connection formula `(B.15)`** in Case `(III)` (`c = 1`, `a + b ∉ ℤ`): on
`ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW10 a b 1 ξ = (Γ(1 - a - b) / (Γ(1 - a) Γ(1 - b))) * hgW11 a b 1 ξ +`
`(Γ(a + b - 1) / (Γ(a) Γ(b))) * hgW21 a b 1 ξ`. -/
theorem hgW10_one_connection {a b : ℂ} (hab : ∀ k : ℤ, a + b ≠ k)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW10 a b 1 ξ =
      (Complex.Gamma (1 - a - b) / (Complex.Gamma (1 - a) * Complex.Gamma (1 - b))) *
        hgW11 a b 1 ξ +
      (Complex.Gamma (a + b - 1) / (Complex.Gamma a * Complex.Gamma b)) *
        hgW21 a b 1 ξ := by
  have hc1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n ↦ by
    rw [add_comm]; exact_mod_cast Nat.succ_ne_zero n
  have h := hgW10_connection (a := a) (b := b) (c := 1) hc1
    (fun k hk ↦ hab (1 - k) (by push_cast; linear_combination -hk)) hξ
  rw [Complex.Gamma_one, one_mul, show a + b - (1 : ℂ) = a + b - 1 by ring] at h
  linear_combination h

/-- **Connection formula `(B.16)` in Frobenius entire form**: for all `a, b : ℂ` with
`a + b ∉ ℤ`, on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW20Ln a b ξ = -Γ(1 - a - b) * digammaPairDivGamma (1 - a) (1 - b) * hgW11 a b 1 ξ -`
`Γ(a + b - 1) * digammaPairDivGamma a b * hgW21 a b 1 ξ`. -/
theorem hgW20Ln_connection_entire {a b : ℂ} (hab : ∀ k : ℤ, a + b ≠ k)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW20Ln a b ξ =
      -Complex.Gamma (1 - a - b) * digammaPairDivGamma (1 - a) (1 - b) * hgW11 a b 1 ξ -
        Complex.Gamma (a + b - 1) * digammaPairDivGamma a b * hgW21 a b 1 ξ := by
  have h := hgW21Ln_connection_entire hab ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩
  rw [hgW21Ln_eq_hgW20Ln_one_sub, sub_sub_cancel] at h
  rw [h, hgW11_eq_hgW10_one_sub, hgW21_eq_hgW20_one_sub, show a + b - 1 + 1 = a + b by ring]

/-- **Connection formula `(B.16)` in digamma form**: when `a, b, 1 - a, 1 - b ∉ -ℕ₀` and
`a + b ∉ ℤ`, on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW20Ln a b ξ = -(ψ(1 - a) + ψ(1 - b) + 2 γ_E) * (Γ(1 - a - b) / (Γ(1 - a) Γ(1 - b))) *`
`hgW11 a b 1 ξ - (ψ(a) + ψ(b) + 2 γ_E) * (Γ(a + b - 1) / (Γ(a) Γ(b))) * hgW21 a b 1 ξ`. -/
theorem hgW20Ln_connection_digamma {a b : ℂ} (hab : ∀ k : ℤ, a + b ≠ k)
    (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (hb : ∀ m : ℕ, b ≠ -(m : ℂ))
    (h1a : ∀ m : ℕ, 1 - a ≠ -(m : ℂ)) (h1b : ∀ m : ℕ, 1 - b ≠ -(m : ℂ))
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW20Ln a b ξ =
      -(Complex.digamma (1 - a) + Complex.digamma (1 - b) +
          2 * (Real.eulerMascheroniConstant : ℂ)) *
        (Complex.Gamma (1 - a - b) / (Complex.Gamma (1 - a) * Complex.Gamma (1 - b))) *
        hgW11 a b 1 ξ -
      (Complex.digamma a + Complex.digamma b + 2 * (Real.eulerMascheroniConstant : ℂ)) *
        (Complex.Gamma (a + b - 1) / (Complex.Gamma a * Complex.Gamma b)) *
        hgW21 a b 1 ξ := by
  rw [hgW20Ln_connection_entire hab hξ, digammaPairDivGamma_eq_digamma h1a h1b,
    digammaPairDivGamma_eq_digamma ha hb]; ring

/-! ### 4. Case `(IV)`: Legendre Case `a + b = c = 1` (`b = 1 - a`) -/

/-- **First Legendre symmetry `(B.19)`**: `hgW11 a (1 - a) 1 ξ = hgW10 a (1 - a) 1 (1 - ξ)`. -/
theorem hgW11_legendre_eq_hgW10_one_sub (a : ℂ) (ξ : ℝ) :
    hgW11 a (1 - a) 1 ξ = hgW10 a (1 - a) 1 (1 - ξ) := by
  rw [hgW11_eq_hgW10_one_sub]; congr 2; ring

/-- **Second Legendre symmetry `(B.19)`**: `hgW21Ln a (1 - a) ξ = hgW20Ln a (1 - a) (1 - ξ)`. -/
theorem hgW21Ln_legendre_eq_hgW20Ln_one_sub (a : ℂ) (ξ : ℝ) :
    hgW21Ln a (1 - a) ξ = hgW20Ln a (1 - a) (1 - ξ) :=
  hgW21Ln_eq_hgW20Ln_one_sub a (1 - a) ξ

private lemma inv_Gamma_mul_Gamma_one_sub (a : ℂ) :
    (Complex.Gamma a)⁻¹ * (Complex.Gamma (1 - a))⁻¹ =
      (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) := by
  by_cases ha : ∃ k : ℤ, a = k
  · rcases ha with ⟨k, rfl⟩
    rw [Complex.sin_eq_zero_iff.mpr ⟨k, by ring⟩, mul_zero]
    rcases le_or_gt k 0 with hk0 | hk_pos
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
      rw [hm, Int.cast_neg, Int.cast_natCast, Complex.Gamma_neg_nat_eq_zero m, inv_zero, zero_mul]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 - k = -(m : ℤ) := ⟨(k - 1).toNat, by omega⟩
      have hc : 1 - (k : ℂ) = -(m : ℂ) := by exact_mod_cast hm
      rw [hc, Complex.Gamma_neg_nat_eq_zero m, inv_zero, mul_zero]
  · rw [← mul_inv, Complex.Gamma_mul_Gamma_one_sub a, inv_div]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- **Legendre connection formula `(1652)` in entire form**: valid for all `a ∈ ℂ` (including
integer parameters `a ∈ ℤ`, where `sin (π a) = 0`), on `ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW10 a (1 - a) 1 ξ = -digammaPairDivGamma a (1 - a) * hgW11 a (1 - a) 1 ξ -`
`π⁻¹ * sin (π a) * hgW21Ln a (1 - a) ξ`. -/
theorem hgW10_legendre_connection_entire (a : ℂ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW10 a (1 - a) 1 ξ =
      -digammaPairDivGamma a (1 - a) * hgW11 a (1 - a) 1 ξ -
        (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) * hgW21Ln a (1 - a) ξ := by
  have h := regularizedGaussHGFun_add_eq_entire a (1 - a) hξ
  rwa [show a + (1 - a) = (1 : ℂ) by ring, regularizedGaussHGFun_one_eq_ordinary,
    inv_Gamma_mul_Gamma_one_sub a] at h

/-- **Legendre connection formula `(1652)` in digamma form**: for `a ∉ ℤ` and
`ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW10 a (1 - a) 1 ξ = -π⁻¹ * sin (π a) *`
`((ψ(a) + ψ(1 - a) + 2 γ_E) * hgW11 a (1 - a) 1 ξ + hgW21Ln a (1 - a) ξ)`. -/
theorem hgW10_legendre_connection_digamma {a : ℂ} (ha : ∀ k : ℤ, a ≠ k)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW10 a (1 - a) 1 ξ =
      -(Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) *
        ((Complex.digamma a + Complex.digamma (1 - a) + 2 * (Real.eulerMascheroniConstant : ℂ)) *
          hgW11 a (1 - a) 1 ξ + hgW21Ln a (1 - a) ξ) := by
  have ha_np : ∀ m : ℕ, a ≠ -(m : ℂ) := fun m h ↦ ha (-(m : ℤ)) (by push_cast; exact h)
  have h1a_np : ∀ m : ℕ, 1 - a ≠ -(m : ℂ) := fun m h ↦
    ha (1 + (m : ℤ)) (by push_cast; linear_combination -h)
  rw [hgW10_legendre_connection_entire a hξ, digammaPairDivGamma_eq_digamma ha_np h1a_np,
    div_eq_mul_inv, mul_inv, inv_Gamma_mul_Gamma_one_sub a]; ring

/-- **Legendre connection formula `(B.22)` in entire form**: valid for all `a ∈ ℂ` on
`ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW11 a (1 - a) 1 ξ = -digammaPairDivGamma a (1 - a) * hgW10 a (1 - a) 1 ξ -`
`π⁻¹ * sin (π a) * hgW20Ln a (1 - a) ξ`. -/
theorem hgW11_legendre_connection_entire (a : ℂ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW11 a (1 - a) 1 ξ =
      -digammaPairDivGamma a (1 - a) * hgW10 a (1 - a) 1 ξ -
        (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) * hgW20Ln a (1 - a) ξ := by
  rw [hgW11_legendre_eq_hgW10_one_sub,
    hgW10_legendre_connection_entire a ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩,
    hgW11_legendre_eq_hgW10_one_sub, hgW21Ln_legendre_eq_hgW20Ln_one_sub, sub_sub_cancel]

/-- **Legendre connection formula `(B.22)` in digamma form**: for `a ∉ ℤ` and
`ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW11 a (1 - a) 1 ξ = -π⁻¹ * sin (π a) *`
`((ψ(a) + ψ(1 - a) + 2 γ_E) * hgW10 a (1 - a) 1 ξ + hgW20Ln a (1 - a) ξ)`. -/
theorem hgW11_legendre_connection_digamma {a : ℂ} (ha : ∀ k : ℤ, a ≠ k)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW11 a (1 - a) 1 ξ =
      -(Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) *
        ((Complex.digamma a + Complex.digamma (1 - a) + 2 * (Real.eulerMascheroniConstant : ℂ)) *
          hgW10 a (1 - a) 1 ξ + hgW20Ln a (1 - a) ξ) := by
  rw [hgW11_legendre_eq_hgW10_one_sub,
    hgW10_legendre_connection_digamma ha ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩,
    hgW11_legendre_eq_hgW10_one_sub, hgW21Ln_legendre_eq_hgW20Ln_one_sub, sub_sub_cancel]

/-- **Legendre connection formula `(B.24)` in digamma form**: for `a ∉ ℤ` and
`ξ ∈ Set.Ioo (0 : ℝ) 1`,
`hgW21Ln a (1 - a) ξ = π⁻¹ * sin (π a) *`
`(((ψ(a) + ψ(1 - a) + 2 γ_E)^2 - π^2 * (sin (π a))⁻¹ ^ 2) * hgW10 a (1 - a) 1 ξ +`
`(ψ(a) + ψ(1 - a) + 2 γ_E) * hgW20Ln a (1 - a) ξ)`. -/
theorem hgW21Ln_legendre_connection_digamma {a : ℂ} (ha : ∀ k : ℤ, a ≠ k)
    {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    hgW21Ln a (1 - a) ξ =
      (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) *
        (((Complex.digamma a + Complex.digamma (1 - a) +
            2 * (Real.eulerMascheroniConstant : ℂ)) ^ 2 -
          (Real.pi : ℂ) ^ 2 * (Complex.sin (Real.pi * a))⁻¹ ^ 2) * hgW10 a (1 - a) 1 ξ +
        (Complex.digamma a + Complex.digamma (1 - a) + 2 * (Real.eulerMascheroniConstant : ℂ)) *
          hgW20Ln a (1 - a) ξ) := by
  have hsin_ne := sin_pi_mul_ne_zero ha
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 := hgW10_legendre_connection_digamma ha hξ
  rw [hgW11_legendre_connection_digamma ha hξ] at h1
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hpi_ne) hsin_ne)
  have hinv_sq : ((Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a)) ^ 2 *
      ((Real.pi : ℂ) ^ 2 * (Complex.sin (Real.pi * a))⁻¹ ^ 2) = 1 := by
    field_simp [hpi_ne, hsin_ne]
  linear_combination h1 + hgW10 a (1 - a) 1 ξ * hinv_sq

/-- **Legendre connection formula `(B.24)` in entire form**: valid for all `a ∈ ℂ` (including
integer parameters `a ∈ ℤ`) on `ξ ∈ Set.Ioo (0 : ℝ) 1`:
`π⁻¹ * sin (π a) * hgW21Ln a (1 - a) ξ =`
`((digammaPairDivGamma a (1 - a))^2 - 1) * hgW10 a (1 - a) 1 ξ +`
`digammaPairDivGamma a (1 - a) * (π⁻¹ * sin (π a)) * hgW20Ln a (1 - a) ξ`. -/
theorem sin_mul_hgW21Ln_legendre_connection_entire (a : ℂ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    (Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a) * hgW21Ln a (1 - a) ξ =
      (digammaPairDivGamma a (1 - a) ^ 2 - 1) * hgW10 a (1 - a) 1 ξ +
        digammaPairDivGamma a (1 - a) * ((Real.pi : ℂ)⁻¹ * Complex.sin (Real.pi * a)) *
          hgW20Ln a (1 - a) ξ := by
  have h1 := hgW10_legendre_connection_entire a hξ
  rw [hgW11_legendre_connection_entire a hξ] at h1
  linear_combination h1

end Papers.arxiv_2110_15913

end
