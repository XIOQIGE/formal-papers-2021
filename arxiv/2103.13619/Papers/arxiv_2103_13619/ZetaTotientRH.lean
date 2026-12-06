module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2103_13619.ZetaTotientAsymptotics

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import PaperLib.NumberTheory.Farey.TotientAsymptotics
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZetaZeros
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.NumberTheory.LSeries.DirichletEulerLog

/-!
# Equivalence Between Totient Asymptotics and the Riemann Hypothesis

This module formalizes Corollary 4 (`BalancedWords4.tex:179-187`, Eq. (3) at
`BalancedWords4.tex:182-185`) at the level of the Cesàro and triangular Euler
totient sums (`Papers.arxiv_2103_13619.totientCesaroSum` and
`Papers.arxiv_2103_13619.totientTriangleSum`):

* `Papers.arxiv_2103_13619.totientCesaroSum_error_iff_riemannHypothesis`:
  `∀ ε > 0, (totientCesaroSum n - n^3 / π^2) =O[atTop] n^(3/2 + ε) ↔ RiemannHypothesis`.
* `Papers.arxiv_2103_13619.totientTriangleSum_error_iff_riemannHypothesis`:
  `∀ ε > 0, (totientTriangleSum n - (n^3 + 3 n^2) / π^2) =O[atTop] n^(3/2 + ε) ↔`
  `RiemannHypothesis`.

The unconditional contour-shift asymptotics for `totientCesaroSum` and `totientTriangleSum` live
in `Papers.arxiv_2103_13619.ZetaTotientAsymptotics`. The direct reformulation for
`balancedBoxCount n 1 1` and `(balancedWords n).card` lives in
`Papers.arxiv_2103_13619.MainBoxAsymptotics`.

## Main declarations

* `Papers.arxiv_2103_13619.totientCesaroSum_error_iff_riemannHypothesis`
* `Papers.arxiv_2103_13619.totientTriangleSum_error_iff_riemannHypothesis`

## Source correspondence

* `BalancedWords4.tex`, Section 1 (Corollary 4, Eq. (3), `BalancedWords4.tex:179-187`) and
  Section 3 (`BalancedWords4.tex:389-403`).

## Formalization Notes

None.
-/

public section

open Complex Real Filter Finset Set MeasureTheory Metric Asymptotics
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2103_13619

private lemma ofReal_add_mul_I_re (v t : ℝ) : ((v : ℂ) + (t : ℂ) * I).re = v := by simp
private lemma ofReal_add_mul_I_im (v t : ℝ) : ((v : ℂ) + (t : ℂ) * I).im = t := by simp

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x :=
  (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x))

private lemma one_add_sq_le_norm_mul_add_one_half {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
  have h1 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have h2 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  exact le_of_sq_le_sq ((show ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ 2 =
    ((1 / 4 : ℝ) * (1 + t ^ 2)) * ((1 / 4 : ℝ) * (1 + t ^ 2)) from sq _).trans_le
    ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_pow _ _ 2).symm))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma abs_sum_totient_Icc_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2| ≤
      (n : ℝ) * (2 * (Real.log (n : ℝ) + 1) + 2) := by
  have hraw := Nat.abs_sum_totient_Ioc_sub_le
    (Q := n) (u := 0) (v := 1) hn le_rfl zero_le_one le_rfl
  have hIoc : Finset.Ioc ⌊(0 : ℝ) * (n : ℝ)⌋₊ ⌊(1 : ℝ) * (n : ℝ)⌋₊ = Finset.Icc 1 n := by
    simp only [zero_mul, Nat.floor_zero, one_mul, Nat.floor_natCast]
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc] at hraw
  simpa only [show (3 : ℝ) / Real.pi ^ 2 * (1 ^ 2 - 0 ^ 2) * (n : ℝ) ^ 2 =
    3 * (n : ℝ) ^ 2 / Real.pi ^ 2 by ring] using hraw

private lemma abs_sum_totient_Icc_sub_quarter {n : ℕ} (hn : 3 ≤ n) :
    |∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2| ≤
      24 * (n : ℝ) ^ (5 / 4 : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h14 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have h1 := (Real.log_le_sub_one_of_pos h14).trans (sub_le_self _ zero_le_one)
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; norm_num
  calc _ ≤ (n : ℝ) * (2 * (Real.log (n : ℝ) + 1) + 2) := abs_sum_totient_Icc_sub_le (by omega)
    _ ≤ 6 * ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith
    _ ≤ 6 * ((n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
    _ = 24 * ((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = _ := by rw [hpow]

private lemma abs_sum_totient_Icc_sub_add_one_le {n : ℕ} (hn : 3 ≤ n) :
    |∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2 + 1| ≤
      28 * (n : ℝ) ^ (5 / 4 : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have habs := abs_add_le
    (∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2) 1
  rw [abs_one] at habs
  have h1le : 1 ≤ (n : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  linarith [abs_sum_totient_Icc_sub_quarter hn]

private lemma invZeta_bound_of_riemannHypothesis (hRH : RiemannHypothesis)
    {η ε : ℝ} (hη0 : 0 < η) (hη14 : η ≤ 1 / 4) (hε0 : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 5 / 2 → 4 ≤ |s.im| →
      ‖invZeta s‖ ≤ C * (|s.im| + 3) ^ ε := by
  set θ_max : ℝ :=
    (Real.log (3 / 2 - η) - Real.log (1 / 2)) /
      (Real.log (3 / 2 - η / 2) - Real.log (1 / 2))
  have hl_lt_mid : Real.log (1 / 2 : ℝ) < Real.log (3 / 2 - η) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hmid_lt_u : Real.log (3 / 2 - η) < Real.log (3 / 2 - η / 2) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hden_pos : 0 < Real.log (3 / 2 - η / 2) - Real.log (1 / 2 : ℝ) := by linarith
  have hθ_nn : 0 ≤ θ_max := div_nonneg (by linarith) hden_pos.le
  have hθ_lt1 : θ_max < 1 := (div_lt_one hden_pos).mpr (by linarith)
  set C_H : ℝ := max 48 (696 / η)
  have hCH_pos : 0 < C_H := by positivity
  have hlim : Tendsto (fun x : ℝ ↦ C_H * x ^ θ_max - ε * x) atTop atBot := by
    have hrat : Tendsto (fun x : ℝ ↦ C_H * x ^ (θ_max - 1) - ε) atTop (𝓝 (-ε)) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < -(θ_max - 1))).congr
        (fun x ↦ by congr 1; ring)).const_mul C_H |>.sub_const ε
    exact (tendsto_id.atTop_mul_neg (by linarith : -ε < 0) hrat).congr'
      (eventually_gt_atTop 0 |>.mono fun x hx ↦ by
        have hxpow : x * x ^ (θ_max - 1) = x ^ θ_max := by
          conv_lhs => arg 1; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx]; congr 1; ring
        dsimp only [id_eq]; calc _ = C_H * (x * x ^ (θ_max - 1)) - ε * x := by ring
          _ = C_H * x ^ θ_max - ε * x := by rw [hxpow])
  obtain ⟨X_b, hXb⟩ := eventually_atTop.mp (hlim.eventually_le_atBot 0)
  set B : ℝ := max 0 (C_H * (max X_b 1) ^ θ_max)
  refine ⟨max 3 (Real.exp B), by positivity, fun s hs_lo hs_hi hs_im ↦ ?_⟩
  rcases le_or_gt (3 / 2 : ℝ) s.re with hs32 | hs32
  · have hinv : ‖invZeta s‖ ≤ 3 := (norm_invZeta_le_of_one_lt_re (by linarith)).trans
      (by have : 1 / (s.re - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith); linarith)
    exact (by linarith [Real.one_le_rpow (by linarith : 1 ≤ |s.im| + 3) hε0.le] :
      ‖invZeta s‖ ≤ 3 * (|s.im| + 3) ^ ε).trans (by gcongr; exact le_max_left _ _)
  · set t : ℝ := s.im
    set c : ℂ := 2 + (t : ℂ) * I
    set R₀ : ℝ := 3 / 2 - η / 4
    have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith
    have hball_prop : ∀ w ∈ Metric.ball c R₀,
        1 / 2 + η / 4 < w.re ∧ w.re < 7 / 2 ∧ 2 ≤ |w.im| ∧ |w.im| ≤ |t| + 3 / 2 ∧
          w ≠ 1 ∧ riemannZeta w ≠ 0 := fun w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre_abs : |w.re - 2| < R₀ :=
        (by simpa [c] using Complex.abs_re_le_norm (w - c) : |w.re - 2| ≤ ‖w - c‖).trans_lt hw
      have him_abs : |w.im - t| < R₀ :=
        (by simpa [c] using Complex.abs_im_le_norm (w - c) : |w.im - t| ≤ ‖w - c‖).trans_lt hw
      have hre1 : 1 / 2 + η / 4 < w.re := by
        dsimp only [R₀] at hre_abs; linarith [(abs_lt.mp hre_abs).1]
      have hre2 : w.re < 7 / 2 := by dsimp only [R₀] at hre_abs; linarith [(abs_lt.mp hre_abs).2]
      have him1 : 2 ≤ |w.im| := by
        dsimp only [R₀] at him_abs
        rcases le_total 0 t with ht0 | ht0
        · exact (by linarith [abs_of_nonneg ht0, (abs_lt.mp him_abs).1] : (2 : ℝ) ≤ w.im).trans
            (le_abs_self _)
        · exact (by linarith [abs_of_nonpos ht0, (abs_lt.mp him_abs).2] : (2 : ℝ) ≤ -w.im).trans
            (neg_le_abs _)
      have him2 : |w.im| ≤ |t| + 3 / 2 := by
        dsimp only [R₀] at him_abs
        exact abs_le.mpr ⟨by linarith [(abs_lt.mp him_abs).1, neg_le_abs t],
          by linarith [(abs_lt.mp him_abs).2, le_abs_self t]⟩
      have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him1; linarith
      exact ⟨hre1, hre2, him1, him2, hw1,
        (riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH) w (by linarith) hw1⟩
    obtain ⟨g₀, hg₀_diff, hg₀_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
      ((convex_ball c R₀).isSimplyConnected (Metric.nonempty_ball.mpr hR₀_pos)) Metric.isOpen_ball
      (fun w hw ↦ (differentiableAt_riemannZeta (hball_prop w hw).2.2.2.2.1).differentiableWithinAt)
      (by rintro ⟨w, hw, hw0⟩; exact (hball_prop w hw).2.2.2.2.2 hw0)
    set k : ℤ := ⌊(g₀ c).im / (2 * Real.pi)⌋
    set L : ℂ → ℂ := fun w ↦ g₀ w - ((k : ℂ) * (2 * (Real.pi : ℂ) * I))
    have hL_exp : ∀ w ∈ Metric.ball c R₀, Complex.exp (L w) = riemannZeta w := fun w hw ↦ by
      rw [show L w = g₀ w - (k : ℂ) * (2 * (Real.pi : ℂ) * I) from rfl, Complex.exp_sub,
        show Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * I)) = 1 by
          simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k, div_one]; exact hg₀_exp hw
    have hc_mem : c ∈ Metric.ball c R₀ := Metric.mem_ball_self hR₀_pos
    have hc_re : c.re = 2 := by simp [c]
    have hLc_norm : ‖L c‖ ≤ 8 := by
      have hζc_le2 : ‖riemannZeta c‖ ≤ 2 :=
        (RiemannZeta.norm_riemannZeta_le_one_add_inv (by rw [hc_re]; norm_num)).trans
          (by rw [hc_re]; norm_num)
      have hinv_le2 : ‖(riemannZeta c)⁻¹‖ ≤ 2 := by
        rw [← invZeta_eq_inv_riemannZeta (hball_prop c hc_mem).2.2.2.2.1]
        exact (norm_invZeta_le_of_one_lt_re (by rw [hc_re]; norm_num)).trans
          (by rw [hc_re]; norm_num)
      have hne0 : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr (hball_prop c hc_mem).2.2.2.2.2
      rw [norm_inv] at hinv_le2
      have hζc_half : 1 / 2 ≤ ‖riemannZeta c‖ := by
        have hm :=
          (mul_inv_cancel₀ hne0.ne').symm.trans_le (mul_le_mul_of_nonneg_left hinv_le2 hne0.le)
        linarith
      have hre_abs : |(L c).re| ≤ 1 := by
        rw [show (L c).re = Real.log ‖riemannZeta c‖ by
          rw [← hL_exp c hc_mem, Complex.norm_exp, Real.log_exp], abs_le]
        have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_log (by norm_num) he1).trans_eq (Real.log_exp 1)
        refine ⟨?_, (Real.log_le_log hne0 hζc_le2).trans hlog2⟩
        have h12 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hζc_half
        rw [one_div, Real.log_inv] at h12; linarith
      have him_abs : |(L c).im| ≤ 7 := by
        have him_eq : (L c).im = (g₀ c).im - (k : ℝ) * (2 * Real.pi) := by simp [L, mul_assoc]
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hfl1 := Int.floor_le ((g₀ c).im / (2 * Real.pi))
        have hfl2 := Int.lt_floor_add_one ((g₀ c).im / (2 * Real.pi))
        have hnn : 0 ≤ (L c).im := by rw [him_eq]; nlinarith [(le_div_iff₀ h2pi).mp hfl1]
        have hlt : (L c).im ≤ 2 * Real.pi := by rw [him_eq]; nlinarith [(div_lt_iff₀ h2pi).mp hfl2]
        rw [abs_of_nonneg hnn]; linarith [Real.pi_lt_d2]
      exact (Complex.norm_le_abs_re_add_abs_im (L c)).trans (by linarith)
    set f : ℂ → ℂ := fun w ↦ L (c + w)
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R₀) :=
      (hg₀_diff.sub (differentiableOn_const _)).comp (differentiableOn_id.const_add c)
        (fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    have hf_re_small : Set.MapsTo f (Metric.ball 0 (3 / 4)) {z : ℂ | z.re ≤ 2} := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hcw_re : 5 / 4 < (c + w).re := by
        have : |w.re| < 3 / 4 := (Complex.abs_re_le_norm w).trans_lt hw
        simp only [c, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]; linarith [(abs_lt.mp this).1]
      have hcw_mem : c + w ∈ Metric.ball c R₀ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw.trans (by dsimp only [R₀]; linarith)
      have hinv4 : 1 / ((c + w).re - 1) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hζ5 : ‖riemannZeta (c + w)‖ ≤ 5 :=
        (RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith)).trans (by linarith)
      have he2 : 5 ≤ Real.exp 2 := by
        have he1 : 5 / 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      rw [Set.mem_ofPred_eq, ← Real.exp_le_exp, ← Complex.norm_exp,
        congrArg norm (hL_exp (c + w) hcw_mem)]
      exact hζ5.trans he2
    have hlog7_ge1 : 1 ≤ Real.log (|t| + 3) := one_le_log_of_three_le (by linarith [abs_nonneg t])
    have hf_re_big : Set.MapsTo f (Metric.ball 0 R₀) {z : ℂ | z.re ≤ 50 * Real.log (|t| + 3)} :=
      fun w hw ↦ by
        have hcw_mem : c + w ∈ Metric.ball c R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rcases hball_prop (c + w) hcw_mem with ⟨hcw_re, hcw_re_hi, hcw_im_lo, hcw_im_hi, _, _⟩
        have hζcw := RiemannZeta.norm_riemannZeta_le_of_half_le_re
          (by linarith : (1 / 2 : ℝ) ≤ (c + w).re) (by linarith : (1 : ℝ) ≤ |(c + w).im|)
        have hζ_poly : ‖riemannZeta (c + w)‖ ≤ 48 * (|t| + 3) ^ 2 := by
          have h1 : 4 * (1 + |(c + w).im|) + 2 * (c + w).re ≤ 48 * (|t| + 3) := by linarith
          nlinarith [abs_nonneg t]
        rw [Set.mem_ofPred_eq, ← Real.exp_le_exp, ← Complex.norm_exp,
          congrArg norm (hL_exp (c + w) hcw_mem)]
        have hlog48 : Real.log 48 ≤ 48 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have h48eq : 48 * (|t| + 3) ^ 2 = Real.exp (Real.log 48 + 2 * Real.log (|t| + 3)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.rpow_two (|t| + 3),
            Real.rpow_def_of_pos (by linarith), mul_comm (Real.log _)]
        exact hζ_poly.trans (h48eq.symm ▸ Real.exp_le_exp.mpr (by nlinarith))
    have hbc_inner : ∀ w : ℂ, ‖w‖ = 1 / 2 → ‖f w‖ ≤ 48 := fun w hw ↦ by
      have hw_ball : w ∈ Metric.ball 0 (3 / 4) := by
        rw [Metric.mem_ball, dist_zero_right, hw]; norm_num
      have hbc := Complex.borelCaratheodory (by norm_num : (0 : ℝ) < 2)
        (hf_diff.mono (Metric.ball_subset_ball (by dsimp only [R₀]; linarith))) hf_re_small
        (by norm_num : (0 : ℝ) < 3 / 4) hw_ball
      rw [hw] at hbc
      have hf0 : ‖f 0‖ ≤ 8 := by simpa [f] using hLc_norm
      have hbc1 : ‖f w‖ ≤ 8 + ‖f 0‖ * 5 := hbc.trans_eq (by ring)
      linarith [hbc1, hf0]
    have hbc_outer : ∀ w : ℂ, ‖w‖ ≤ 3 / 2 - η / 2 → ‖f w‖ ≤ (696 / η) * Real.log (|t| + 3) :=
      fun w hw ↦ by
        have hw_ball : w ∈ Metric.ball 0 R₀ := by
          rw [Metric.mem_ball, dist_zero_right]; dsimp only [R₀]; linarith
        have hbc := Complex.borelCaratheodory (by positivity : 0 < 50 * Real.log (|t| + 3))
          hf_diff hf_re_big hR₀_pos hw_ball
        have hf0 : ‖f 0‖ ≤ 8 := by simpa [f] using hLc_norm
        have hden_ge : η / 4 ≤ R₀ - ‖w‖ := by dsimp only [R₀]; linarith
        have hw3 : ‖w‖ ≤ 3 / 2 := by linarith
        have hnum1 :
            2 * (50 * Real.log (|t| + 3)) * ‖w‖ ≤ 2 * (50 * Real.log (|t| + 3)) * (3 / 2) :=
          mul_le_mul_of_nonneg_left hw3 (by positivity)
        have h1 :
            2 * (50 * Real.log (|t| + 3)) * ‖w‖ / (R₀ - ‖w‖) ≤
              (600 / η) * Real.log (|t| + 3) :=
          (div_le_div₀ (by positivity) hnum1 (by positivity) hden_ge).trans
            (le_of_eq (by field_simp; ring))
        have h2 : ‖f 0‖ * (R₀ + ‖w‖) / (R₀ - ‖w‖) ≤ (96 / η) * Real.log (|t| + 3) := by
          have hnum2 : ‖f 0‖ * (R₀ + ‖w‖) ≤ 24 * Real.log (|t| + 3) := by
            have := mul_le_mul hf0 (by dsimp only [R₀]; linarith : R₀ + ‖w‖ ≤ 3)
              (by positivity) (by norm_num)
            nlinarith
          exact (div_le_div₀ (by positivity) hnum2 (by positivity) hden_ge).trans
            (le_of_eq (by field_simp; ring))
        calc ‖f w‖ ≤ 2 * (50 * Real.log (|t| + 3)) * ‖w‖ / (R₀ - ‖w‖) +
                ‖f 0‖ * (R₀ + ‖w‖) / (R₀ - ‖w‖) := hbc
          _ ≤ (600 / η) * Real.log (|t| + 3) + (96 / η) * Real.log (|t| + 3) := add_le_add h1 h2
          _ = (696 / η) * Real.log (|t| + 3) := by ring
    set l : ℝ := Real.log (1 / 2)
    set u : ℝ := Real.log (3 / 2 - η / 2)
    set h : ℂ → ℂ := fun z ↦ f (-Complex.exp z)
    have hdiff_strip : DifferentiableOn ℂ h (Complex.HadamardThreeLines.verticalClosedStrip l u) :=
      hf_diff.comp (differentiableOn_id.cexp.neg) fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_exp]
        have := (Real.exp_le_exp.mpr hz.2).trans_eq (Real.exp_log (by linarith : 0 < 3 / 2 - η / 2))
        dsimp only [R₀]; linarith
    have hdiff_cl : DiffContOnCl ℂ h (Complex.HadamardThreeLines.verticalStrip l u) :=
      ⟨hdiff_strip.mono fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩, hdiff_strip.continuousOn.mono
        ((isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
          fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)⟩
    have hB_strip : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip l u) :=
      ⟨(696 / η) * Real.log (|t| + 3), fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hbc_outer _
        (by
          rw [norm_neg, Complex.norm_exp]
          exact (Real.exp_le_exp.mpr hz.2).trans_eq (Real.exp_log (by linarith)))⟩
    set z₀ : ℂ := (Real.log (2 - s.re) : ℂ)
    have hz₀_mem : z₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip l u :=
      ⟨Real.log_le_log (by norm_num) (by linarith), Real.log_le_log (by linarith) (by linarith)⟩
    have h3lines := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (by linarith : l < u) hz₀_mem hdiff_cl hB_strip
      (fun z hz ↦ hbc_inner _ (by
        rw [norm_neg, Complex.norm_exp, show z.re = Real.log (1 / 2) from hz,
          Real.exp_log (by norm_num)]))
      (fun z hz ↦ hbc_outer _ (by
        rw [norm_neg, Complex.norm_exp, show z.re = Real.log (3 / 2 - η / 2) from hz,
          Real.exp_log (by linarith)]))
    have harg : c + (-Complex.exp z₀) = s := by
      apply Complex.ext
      · dsimp only [c, z₀]; rw [add_re, neg_re, ← Complex.ofReal_exp, ofReal_re, add_re,
          re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, Real.exp_log (by linarith : 0 < 2 - s.re)]; ring
      · dsimp only [c, z₀, t]; rw [add_im, neg_im, ← Complex.ofReal_exp, ofReal_im, add_im,
          im_ofNat, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
          zero_add, neg_zero, add_zero]
    rw [show h z₀ = L s by dsimp only [h, f]; rw [harg]] at h3lines
    set θ : ℝ := (z₀.re - l) / (u - l)
    have hθ_nonneg : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hz₀_mem.1) hden_pos.le
    have hz₀_re : z₀.re = Real.log (2 - s.re) := by dsimp only [z₀]; rw [ofReal_re]
    have hθ_le_max : θ ≤ θ_max := div_le_div_of_nonneg_right (sub_le_sub_right
      (by rw [hz₀_re]; exact Real.log_le_log (by linarith) (by linarith)) l) hden_pos.le
    have hLs_le : ‖L s‖ ≤ C_H * (Real.log (|t| + 3)) ^ θ_max := by
      have h48_bd : (48 : ℝ) ^ (1 - θ) ≤ C_H ^ (1 - θ) :=
        Real.rpow_le_rpow (by norm_num) (le_max_left 48 _) (by linarith [hθ_le_max.trans hθ_lt1.le])
      have hlog_bd :
          ((696 / η) * Real.log (|t| + 3)) ^ θ ≤ C_H ^ θ * (Real.log (|t| + 3)) ^ θ_max := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) (le_max_right 48 _) hθ_nonneg)
          (Real.rpow_le_rpow_of_exponent_le hlog7_ge1 hθ_le_max) (by positivity) (by positivity)
      calc _ ≤ C_H ^ (1 - θ) * (C_H ^ θ * (Real.log (|t| + 3)) ^ θ_max) :=
            h3lines.trans (mul_le_mul h48_bd hlog_bd (by positivity) (by positivity))
        _ = (C_H ^ (1 - θ) * C_H ^ θ) * (Real.log (|t| + 3)) ^ θ_max := by ring
        _ = _ := by rw [← Real.rpow_add hCH_pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
    have hLs_re : -(L s).re ≤ B + ε * Real.log (|t| + 3) := by
      have h1 : -(L s).re ≤ ‖L s‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      rcases le_or_gt X_b (Real.log (|t| + 3)) with hbig | hsmall
      · have hxb := hXb (Real.log (|t| + 3)) hbig; have hB_nn : 0 ≤ B := le_max_left _ _
        linarith [h1.trans hLs_le]
      · have h1pow : (Real.log (|t| + 3)) ^ θ_max ≤ (max X_b 1) ^ θ_max :=
          Real.rpow_le_rpow (by linarith) (hsmall.le.trans (le_max_left X_b 1)) hθ_nn
        have h2le : C_H * (Real.log (|t| + 3)) ^ θ_max ≤ B :=
          (mul_le_mul_of_nonneg_left h1pow hCH_pos.le).trans
            (le_max_right 0 (C_H * (max X_b 1) ^ θ_max))
        have hε_nn : 0 ≤ ε * Real.log (|t| + 3) := mul_nonneg hε0.le (by linarith)
        linarith [h1.trans hLs_le]
    have hs_mem : s ∈ Metric.ball c R₀ := by
      rw [Metric.mem_ball, dist_eq_norm, show s - c = ((s.re - 2 : ℝ) : ℂ) by
          apply Complex.ext
          · simp only [c, sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
              I_im, mul_one, sub_self, add_zero, ofReal_re]
          · simp only [c, t, sub_im, add_im, im_ofNat, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
              I_re, mul_zero, add_zero, zero_add, sub_self],
        Complex.norm_real, Real.norm_eq_abs, abs_lt]; dsimp only [R₀]; constructor <;> linarith
    rw [invZeta_eq_inv_riemannZeta (hball_prop s hs_mem).2.2.2.2.1, norm_inv, ← hL_exp s hs_mem,
      Complex.norm_exp, ← Real.exp_neg]
    calc Real.exp (-(L s).re) ≤ Real.exp (B + ε * Real.log (|t| + 3)) := Real.exp_le_exp.mpr hLs_re
      _ = Real.exp B * (|t| + 3) ^ ε := by
          rw [Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_comm (Real.log _)]
      _ ≤ _ := by gcongr; exact le_max_right _ _

private lemma totientCesaroSum_sub_isBigO_of_riemannHypothesis (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ totientCesaroSum n - (n : ℝ) ^ 3 / Real.pi ^ 2) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε)) := by
  set ε₀ : ℝ := min ε (1 / 4)
  set η : ℝ := ε₀ / 2
  have hη0 : 0 < η := by positivity
  have hη18 : η ≤ 1 / 8 := by dsimp only [η, ε₀]; linarith [min_le_right ε (1 / 4)]
  obtain ⟨Cζ, hCζ, hζ_bd⟩ := exists_norm_riemannZeta_le_convex
  obtain ⟨Cinv, hCinv, hinv_bd⟩ :=
    invZeta_bound_of_riemannHypothesis hRH hη0 (by linarith) (by positivity : 0 < η / 4)
  set σ₁ : ℝ := 1 / 2 + η
  obtain ⟨Mζ, hMζ⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ℂ Set.Icc (-16 : ℝ) 16)).exists_bound_of_continuousOn
    fun z hz ↦ (differentiableAt_riemannZeta (fun h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith [hz.1.2])).continuousAt.continuousWithinAt
  obtain ⟨Minv, hMinv⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Set.Icc σ₁ (5 / 2) ×ℂ Set.Icc (-16 : ℝ) 16)).exists_bound_of_continuousOn
    fun s hs ↦ (differentiableAt_invZeta (riemannZeta₁_ne_zero_of_riemannZeta_ne_zero (by
      by_cases h1 : s = 1
      · exact Or.inl h1
      · exact Or.inr ((riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH) s
          (by have := hs.1.1; dsimp only [σ₁] at this; linarith)
          h1)))).continuousAt.continuousWithinAt
  set K_tail : ℝ := 4 * (1 + 2 / (η / 4)) * Cζ * (2 * Cinv)
  set C_mid : ℝ := 4 * (max 1 Mζ) * (max 1 Minv)
  set C_tot : ℝ := 32 * C_mid + 2 * K_tail * (2 / η)
  refine IsBigO.of_bound C_tot ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hσ₁_gt : 1 / 2 < σ₁ := by dsimp only [σ₁]; linarith
  have hσ₁_lt : σ₁ < 2 := by dsimp only [σ₁]; linarith
  have hpt : ∀ v t : ℝ, σ₁ ≤ v → v ≤ 5 / 2 → 16 ≤ |t| →
      ‖cesaroIntegrand (n : ℝ) ((v : ℂ) + (t : ℂ) * I)‖ ≤
        K_tail * (n : ℝ) ^ (v + 1) * |t| ^ (-1 - η / 2) :=
    fun v t hv1 hv2 ht16 ↦ by
      have hv_σ : 1 / 2 + η ≤ v := by dsimp only [σ₁] at hv1; exact hv1
      have hinv1 : ‖invZeta ((v : ℂ) + (t : ℂ) * I)‖ ≤ 2 * Cinv * |t| ^ (η / 4) := by
        have h0 := hinv_bd ((v : ℂ) + (t : ℂ) * I) (by rw [ofReal_add_mul_I_re]; exact hv_σ)
          (by rw [ofReal_add_mul_I_re]; exact hv2) (by rw [ofReal_add_mul_I_im]; linarith)
        rw [ofReal_add_mul_I_im] at h0
        have hpow2 : (|t| + 3) ^ (η / 4) ≤ 2 * |t| ^ (η / 4) :=
          (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans
            ((Real.mul_rpow zero_le_two (abs_nonneg t)).le.trans (mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq
                (Real.rpow_one 2)) (by positivity)))
        exact h0.trans ((mul_le_mul_of_nonneg_left hpow2 hCinv.le).trans_eq (by ring))
      have hα_bd : 1 / 2 + max (0 : ℝ) (1 - v) ≤ 1 - η := by
        have h1 : max (0 : ℝ) (1 - v) ≤ 1 / 2 - η := max_le (by linarith) (by linarith)
        linarith
      have hst := norm_cesaroIntegrand_strip_rpow_of_pos (α := 1 - η) (δ := η / 4) hCζ hζ_bd hn_pos
        (by linarith) hα_bd (by linarith) (by positivity) (by linarith) ht16 (by positivity) hinv1
      have hadd : |t| ^ (η / 4) * |t| ^ (1 - η + η / 4 - 2) = |t| ^ (-1 - η / 2) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      exact hst.trans_eq (by dsimp only [K_tail]; rw [← hadd]; ring)
  have hKtail_nn : 0 ≤ K_tail := by dsimp only [K_tail]; positivity
  have hshift := cesaroIntegrand_shift_and_tail_le hn1 (by positivity : 0 < σ₁) hσ₁_lt le_rfl
    hKtail_nn (by linarith : (-1 - η / 2 : ℝ) < -1)
    (fun u hu _ ↦ riemannZeta₁_ne_zero_of_riemannZeta_ne_zero (by
      by_cases h1 : u = 1
      · exact Or.inl h1
      · exact Or.inr ((riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH) u (by linarith) h1))) hpt
  have hmid : ‖∫ t in (-16 : ℝ)..16, cesaroIntegrand (n : ℝ) ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      32 * C_mid * (n : ℝ) ^ (σ₁ + 1) := by
    have hpt_mid : ∀ t ∈ Set.uIoc (-16 : ℝ) 16,
        ‖cesaroIntegrand (n : ℝ) ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
          C_mid * (n : ℝ) ^ (σ₁ + 1) := fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have hre_sub : (((σ₁ : ℂ) + (t : ℂ) * I) - 1).re = σ₁ - 1 := by simp
      have hζsub : ‖riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I - 1)‖ ≤ max 1 Mζ :=
        (hMζ _ ⟨⟨by rw [hre_sub]; dsimp only [σ₁]; linarith,
          by rw [hre_sub]; dsimp only [σ₁]; linarith⟩,
          by simpa using ht.1.le, by simpa using ht.2⟩).trans (le_max_right _ _)
      have hinv : ‖invZeta ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ max 1 Minv :=
        (hMinv _ ⟨⟨by simp, by simp; dsimp only [σ₁]; linarith⟩, by simpa using ht.1.le,
          by simpa using ht.2⟩).trans (le_max_right _ _)
      have hpow : ‖((n : ℝ) : ℂ) ^ (((σ₁ : ℂ) + (t : ℂ) * I) + 1)‖ = (n : ℝ) ^ (σ₁ + 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          show (((σ₁ : ℂ) + (t : ℂ) * I) + 1).re = σ₁ + 1 by simp]
      have hden : (1 / 4 : ℝ) ≤ ‖(σ₁ : ℂ) + (t : ℂ) * I‖ * ‖(σ₁ : ℂ) + (t : ℂ) * I + 1‖ := by
        nlinarith [one_add_sq_le_norm_mul_add_one_half (σ := σ₁) (by linarith) t, sq_nonneg t]
      simp only [cesaroIntegrand_def, norm_div, norm_mul]
      exact (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul hζsub hpow.le (norm_nonneg _)
        (by positivity)) hinv (norm_nonneg _) (by positivity)) (by norm_num) hden).trans_eq
        (by dsimp only [C_mid]; ring)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt_mid).trans_eq (by norm_num; ring)
  have htail_rpow : (16 : ℝ) ^ (-1 - η / 2 + 1) / (-(-1 - η / 2 + 1)) ≤ 2 / η := by
    rw [show (-1 - η / 2 + 1 : ℝ) = -(η / 2) by ring, show -(-(η / 2)) = η / 2 by ring,
      Real.rpow_neg (by norm_num)]
    have h1 := div_le_div_of_nonneg_right (inv_le_one_of_one_le₀
      (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 16) (by positivity : (0 : ℝ) ≤ η / 2)))
      (by positivity : 0 ≤ η / 2)
    calc _ ≤ 1 / (η / 2) := h1
      _ = 2 / η := by rw [one_div_div]
  have hpow_eps : (n : ℝ) ^ (σ₁ + 1) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1
      (by dsimp only [σ₁, η, ε₀]; linarith [min_le_left ε (1 / 4)])
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))]
  calc _ ≤ 32 * C_mid * (n : ℝ) ^ (σ₁ + 1) + 2 * K_tail * (n : ℝ) ^ (σ₁ + 1) * (2 / η) :=
        hshift.trans (add_le_add hmid (mul_le_mul_of_nonneg_left htail_rpow (by positivity)))
    _ = C_tot * (n : ℝ) ^ (σ₁ + 1) := by dsimp only [C_tot]; ring
    _ ≤ _ := by gcongr

private lemma totientCesaroSum_real_isBigO_of_nat_isBigO {ε : ℝ} (hε : 0 < ε)
    (hnat : (fun n : ℕ ↦ totientCesaroSum n - (n : ℝ) ^ 3 / Real.pi ^ 2) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))) :
    (fun x : ℝ ↦ totientCesaroSum x - x ^ 3 / Real.pi ^ 2) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((3 / 2 : ℝ) + ε)) := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := hnat.exists_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd.bound
  refine IsBigO.of_bound (C₀ + 31) ?_
  filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) 3)] with x hx
  have hNx : N₀ ≤ ⌊x⌋₊ := Nat.le_floor (hx.trans' (le_max_left _ _))
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  set n : ℕ := ⌊x⌋₊
  have hn3 : 3 ≤ n := Nat.le_floor hx3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have heq : totientCesaroSum x - x ^ 3 / Real.pi ^ 2 =
      (totientCesaroSum (n : ℝ) - (n : ℝ) ^ 3 / Real.pi ^ 2) +
        (x - (n : ℝ)) *
          (∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2) -
        ((x - (n : ℝ)) ^ 2 * (x + 2 * (n : ℝ)) / Real.pi ^ 2) := by
    have hces_diff : totientCesaroSum x - totientCesaroSum (n : ℝ) =
        (x - (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) := by
      rw [totientCesaroSum_def, totientCesaroSum_def, Nat.floor_natCast, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    calc totientCesaroSum x - x ^ 3 / Real.pi ^ 2
        = (totientCesaroSum (n : ℝ) - (n : ℝ) ^ 3 / Real.pi ^ 2) +
            (totientCesaroSum x - totientCesaroSum (n : ℝ)) -
            (x ^ 3 - (n : ℝ) ^ 3) / Real.pi ^ 2 := by ring
      _ = _ := by rw [hces_diff]; ring
  have hsum_bd : |(x - (n : ℝ)) *
      (∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2)| ≤
      24 * (n : ℝ) ^ ((3 / 2 : ℝ) + ε) := by
    have hpow_le : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ ((3 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by linarith : (5 / 4 : ℝ) ≤ 3 / 2 + ε)
    have hx_sub1 : x - (n : ℝ) ≤ 1 := by linarith
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_mul hx_sub1 (abs_sum_totient_Icc_sub_quarter hn3)
      (abs_nonneg _) zero_le_one).trans (by nlinarith)
  have hpoly_bd :
      |(x - (n : ℝ)) ^ 2 * (x + 2 * (n : ℝ)) / Real.pi ^ 2| ≤ 3 * x ^ ((3 / 2 : ℝ) + ε) := by
    have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hx_le : x ≤ x ^ ((3 / 2 : ℝ) + ε) :=
      (Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hsq1 : (x - (n : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have h3x : x + 2 * (n : ℝ) ≤ 3 * x := by linarith
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) hpi).trans
      ((mul_le_mul hsq1 h3x (by positivity) zero_le_one).trans (by linarith))
  have hnat_n :
      |totientCesaroSum (n : ℝ) - (n : ℝ) ^ 3 / Real.pi ^ 2| ≤ C₀ * (n : ℝ) ^ ((3 / 2 : ℝ) + ε) :=
    by
    simpa [Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))] using hN₀ n hNx
  have hnpow_le : (n : ℝ) ^ ((3 / 2 : ℝ) + ε) ≤ x ^ ((3 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow hn_pos.le hn_le_x (by positivity)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ x ^ ((3 / 2 : ℝ) + ε))]
  have hpow_nn : 0 ≤ x ^ ((3 / 2 : ℝ) + ε) := Real.rpow_nonneg hx_pos.le _
  calc |totientCesaroSum x - x ^ 3 / Real.pi ^ 2|
      = |(totientCesaroSum (n : ℝ) - (n : ℝ) ^ 3 / Real.pi ^ 2) +
          (x - (n : ℝ)) *
            (∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2) -
          ((x - (n : ℝ)) ^ 2 * (x + 2 * (n : ℝ)) / Real.pi ^ 2)| := by rw [heq]
    _ ≤ |totientCesaroSum (n : ℝ) - (n : ℝ) ^ 3 / Real.pi ^ 2| +
          |(x - (n : ℝ)) *
            (∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2)| +
          |(x - (n : ℝ)) ^ 2 * (x + 2 * (n : ℝ)) / Real.pi ^ 2| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C₀ * (n : ℝ) ^ ((3 / 2 : ℝ) + ε) + 24 * (n : ℝ) ^ ((3 / 2 : ℝ) + ε) +
          3 * x ^ ((3 / 2 : ℝ) + ε) := add_le_add (add_le_add hnat_n hsum_bd) hpoly_bd
    _ ≤ C₀ * x ^ ((3 / 2 : ℝ) + ε) + 24 * x ^ ((3 / 2 : ℝ) + ε) +
          3 * x ^ ((3 / 2 : ℝ) + ε) := by gcongr
    _ ≤ (C₀ + 31) * x ^ ((3 / 2 : ℝ) + ε) := by nlinarith

private lemma mellin_totientCesaroSum_sub_eq {s : ℂ} (hs : 2 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ), ((totientCesaroSum t - t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) *
      (t : ℂ) ^ (-s - 2)) =
      riemannZeta (s - 1) / (riemannZeta s * s * (s + 1)) -
        1 / ((Real.pi : ℂ) ^ 2 * (s - 2)) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
  have hs1 : s + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s - 2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  set g : ℕ → ℝ → ℂ := fun m t ↦
    if 1 ≤ m ∧ (m : ℝ) < t then
      (((t - (m : ℝ)) * (Nat.totient m : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)
    else 0
  have htsum_eq : ∀ t ∈ Set.Ioi (1 : ℝ),
      ((totientCesaroSum t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2) = ∑' m : ℕ, g m t := fun t ht ↦ by
    have ht_nn : 0 ≤ t := by linarith [Set.mem_Ioi.mp ht]
    have hnot : ∀ m ∉ Finset.Icc 1 ⌊t⌋₊, ¬ (1 ≤ m ∧ (m : ℝ) < t) := fun m hm ⟨h1, h2⟩ ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with hlt | hgt
      · exact absurd h1 hlt.not_ge
      · exact absurd ((Nat.lt_floor_add_one t).trans_le (by exact_mod_cast hgt)) h2.not_gt
    have hfin : ∑ m ∈ Finset.Icc 1 ⌊t⌋₊,
        (if 1 ≤ m ∧ (m : ℝ) < t then (t - (m : ℝ)) * (Nat.totient m : ℝ) else 0) =
        totientCesaroSum t := by
      rw [totientCesaroSum_def]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : (m : ℝ) ≤ t :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le ht_nn)
      split_ifs with hcond
      · rfl
      · rcases lt_or_eq_of_le hm_le with hlt | heq
        · exact absurd ⟨(Finset.mem_Icc.mp hm).1, hlt⟩ hcond
        · rw [heq, sub_self, zero_mul]
    have htsum_g : (∑' m : ℕ, g m t) = ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, g m t :=
      tsum_eq_sum fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnot m hm)
    rw [← hfin, Complex.ofReal_sum, Finset.sum_mul, htsum_g]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [g]; split_ifs <;> simp
  have hg_int_val : ∀ m : ℕ, IntegrableOn (g m) (Set.Ioi 1) ∧
      (∫ t in Set.Ioi (1 : ℝ), g m t) =
        LSeries.term (fun k ↦ (Nat.totient k : ℂ)) s m / (s * (s + 1)) ∧
      (∫ t in Set.Ioi (1 : ℝ), ‖g m t‖) ≤
        if m = 0 then 0 else (m : ℝ) ^ (1 - s.re) / s.re := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [g, LSeries.term]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_ne : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
      set hfun : ℝ → ℂ := fun t ↦
        (Nat.totient m : ℂ) * ((t : ℂ) ^ (-s - 1) - (m : ℂ) * (t : ℂ) ^ (-s - 2))
      have h_eq : Set.EqOn (g m) (Set.indicator (Set.Ioi (m : ℝ)) hfun) (Set.Ioi 1) :=
        fun t _ ↦ by
          simp only [g, Set.indicator, Set.mem_Ioi, hm1, true_and, hfun]; split_ifs with hmt
          · have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hm_pos.trans hmt).ne'
            push_cast; rw [show (t : ℂ) ^ (-s - 1) = (t : ℂ) * (t : ℂ) ^ (-s - 2) by
              conv_lhs => rw [show (-s - 1 : ℂ) = 1 + (-s - 2) by ring]
              rw [Complex.cpow_add _ _ ht_ne, Complex.cpow_one]]; ring
          · rfl
      have hsub_int : IntegrableOn hfun (Set.Ioi (m : ℝ)) :=
        ((integrableOn_Ioi_cpow_of_lt (by simp; linarith) hm_pos).sub
          ((integrableOn_Ioi_cpow_of_lt (by simp; linarith) hm_pos).const_mul _)).const_mul _
      have hinter : Set.Ioi (1 : ℝ) ∩ Set.Ioi (m : ℝ) = Set.Ioi (m : ℝ) :=
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hm_ge1)
      have hint_gm : IntegrableOn (g m) (Set.Ioi 1) :=
        (integrableOn_congr_fun h_eq measurableSet_Ioi).mpr
          ((integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet).mpr
            (by rw [Set.inter_comm, hinter]; exact hsub_int))
      have hval_gm : ∫ t in Set.Ioi (1 : ℝ), g m t =
          LSeries.term (fun k ↦ (Nat.totient k : ℂ)) s m / (s * (s + 1)) := by
        rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
          setIntegral_indicator measurableSet_Ioi, hinter,
          integral_const_mul, integral_sub (integrableOn_Ioi_cpow_of_lt (by simp; linarith) hm_pos)
            ((integrableOn_Ioi_cpow_of_lt (by simp; linarith) hm_pos).const_mul _),
          integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) hm_pos,
          integral_Ioi_cpow_of_lt (by simp; linarith) hm_pos, LSeries.term_of_ne_zero hm]
        have hcp : (m : ℂ) * ((m : ℂ) ^ (-s - 2 + 1)) = (m : ℂ) ^ (-s) := by
          calc (m : ℂ) * (m : ℂ) ^ (-s - 2 + 1) = (m : ℂ) ^ (1 : ℂ) * (m : ℂ) ^ (-s - 2 + 1) := by
                rw [Complex.cpow_one]
            _ = (m : ℂ) ^ (1 + (-s - 2 + 1)) := (Complex.cpow_add _ _ hm_ne).symm
            _ = _ := by congr 1; ring
        have hcp' : (m : ℂ) ^ (-s) = ((m : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
        have hs1_neg : -(s + 1) ≠ 0 := neg_ne_zero.mpr hs1
        rw [show (-s - 1 + 1 : ℂ) = -s by ring, show (-s - 2 + 1 : ℂ) = -(s + 1) by ring]
        calc (Nat.totient m : ℂ) * (-(m : ℂ) ^ (-s) / -s -
                (m : ℂ) * (-(m : ℂ) ^ (-(s + 1)) / -(s + 1)))
            = (Nat.totient m : ℂ) * ((m : ℂ) ^ (-s) / s -
                ((m : ℂ) * (m : ℂ) ^ (-s - 2 + 1)) / (s + 1)) := by
                  have hexp : (-s - 2 + 1 : ℂ) = -(s + 1) := by ring
                  rw [hexp]; field_simp [hs0, hs1, hs1_neg]
          _ = (Nat.totient m : ℂ) * (((m : ℂ) ^ s)⁻¹ / s - ((m : ℂ) ^ s)⁻¹ / (s + 1)) := by
                rw [hcp, hcp']
          _ = _ := by field_simp [hs0, hs1]; ring
      have hnorm_bd : ∫ t in Set.Ioi (1 : ℝ), ‖g m t‖ ≤ (m : ℝ) ^ (1 - s.re) / s.re := by
        have hpt_norm : ∀ t ∈ Set.Ioi (1 : ℝ),
            ‖g m t‖ ≤ Set.indicator (Set.Ioi (m : ℝ)) (fun t : ℝ ↦ (m : ℝ) * t ^ (-s.re - 1)) t :=
          fun t _ ↦ by
            simp only [g, Set.indicator, Set.mem_Ioi, hm1, true_and]; split_ifs with hmt
            · have ht_pos : 0 < t := hm_pos.trans hmt
              have hphi : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hmt.le) (Nat.cast_nonneg _)),
                Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
                show (-s - 2 : ℂ).re = -s.re - 2 by simp]
              have htm : (t - (m : ℝ)) * (Nat.totient m : ℝ) ≤ t * (m : ℝ) :=
                mul_le_mul (by linarith) hphi (Nat.cast_nonneg _) ht_pos.le
              have hpow_t : t * t ^ (-s.re - 2) = t ^ (-s.re - 1) := by
                conv_lhs => arg 1; rw [← Real.rpow_one t]
                rw [← Real.rpow_add ht_pos]; congr 1; ring
              calc _ ≤ (t * (m : ℝ)) * t ^ (-s.re - 2) :=
                    mul_le_mul_of_nonneg_right htm (by positivity)
                _ = (m : ℝ) * (t * t ^ (-s.re - 2)) := by ring
                _ = _ := by rw [hpow_t]
            · simp
        have hint_dom : IntegrableOn
            (Set.indicator (Set.Ioi (m : ℝ)) (fun t : ℝ ↦ (m : ℝ) * t ^ (-s.re - 1))) (Set.Ioi 1) :=
          (integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet).mpr (by
            rw [Set.inter_comm, hinter]
            exact (integrableOn_Ioi_rpow_of_lt (by linarith) hm_pos).const_mul _)
        calc _ ≤ ∫ t in Set.Ioi (1 : ℝ),
                Set.indicator (Set.Ioi (m : ℝ)) (fun t : ℝ ↦ (m : ℝ) * t ^ (-s.re - 1)) t :=
              setIntegral_mono_on hint_gm.norm hint_dom measurableSet_Ioi hpt_norm
          _ = (m : ℝ) * ∫ t in Set.Ioi (m : ℝ), t ^ (-s.re - 1) := by
              rw [setIntegral_indicator measurableSet_Ioi, hinter, integral_const_mul]
          _ = (m : ℝ) * ((m : ℝ) ^ (-s.re) / s.re) := by
              rw [integral_Ioi_rpow_of_lt (by linarith) hm_pos,
                show (-s.re - 1 + 1 : ℝ) = -s.re by ring]
              ring_nf
          _ = (m : ℝ) ^ (1 - s.re) / s.re := by
              conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
              rw [mul_div_assoc', ← Real.rpow_add hm_pos, show (1 : ℝ) + -s.re = 1 - s.re by ring]
      exact ⟨hint_gm, hval_gm, by simpa [hm] using hnorm_bd⟩
  have hsumm_norm : Summable fun m : ℕ ↦ ∫ t in Set.Ioi (1 : ℝ), ‖g m t‖ ∂volume :=
    Summable.of_nonneg_of_le (fun m ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
      (fun m ↦ (hg_int_val m).2.2)
      (((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s.re - 1)).mul_right
        (s.re)⁻¹).congr fun m ↦ by
        rcases eq_or_ne m 0 with rfl | hm
        · simp [Real.zero_rpow (by linarith : s.re - 1 ≠ 0)]
        · simp [hm, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg m),
            show -(s.re - 1) = 1 - s.re by ring])
  have heq_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun m ↦ (hg_int_val m).1) hsumm_norm
  have hint_ces : IntegrableOn (fun t : ℝ ↦ ((totientCesaroSum t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2))
      (Set.Ioi 1) := by
    have hcont_pow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 2)) (Set.Ioi 1) := fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - s.re < -1) zero_lt_one).mono'
      ((Complex.continuous_ofReal.aestronglyMeasurable.comp_measurable
        totientCesaroSum_monotone.measurable).restrict.mul
        (hcont_pow.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht; have ht_pos : 0 < t := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (totientCesaroSum_nonneg ht_pos.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, show (-s - 2 : ℂ).re = -s.re - 2 by simp]
    exact (mul_le_mul_of_nonneg_right (totientCesaroSum_le_cube ht_pos.le) (by positivity)).trans_eq
      (by rw [show t ^ 3 = t ^ (3 : ℝ) by norm_cast, ← Real.rpow_add ht_pos]; congr 1; ring)
  have hval_ces : ∫ t in Set.Ioi (1 : ℝ), ((totientCesaroSum t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2) =
      riemannZeta (s - 1) / (riemannZeta s * s * (s + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi htsum_eq, ← heq_tsum]
    simp_rw [(hg_int_val _).2.1, div_eq_mul_inv, tsum_mul_right]
    rw [← LSeries, LSeries_totient_eq_div_riemannZeta hs]
    have hζs := riemannZeta_ne_zero_of_one_le_re (by linarith : 1 ≤ s.re)
    field_simp [hs0, hs1, hζs]
  have hcongr_pow : Set.EqOn (fun t : ℝ ↦ ((t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2))
      (fun t : ℝ ↦ ((Real.pi : ℂ) ^ 2)⁻¹ * (t : ℂ) ^ (1 - s)) (Set.Ioi 1) := fun t ht ↦ by
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp ht])
    calc ((t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)
        = ((Real.pi : ℂ) ^ 2)⁻¹ * ((t : ℂ) ^ ((3 : ℕ) : ℂ) * (t : ℂ) ^ (-s - 2)) := by
            rw [Complex.cpow_natCast (t : ℂ) 3]; push_cast; ring
      _ = ((Real.pi : ℂ) ^ 2)⁻¹ * (t : ℂ) ^ (1 - s) := by
            rw [← Complex.cpow_add _ _ ht_ne]; congr 2; ring
  have hint_pow : IntegrableOn (fun t : ℝ ↦ ((t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2))
      (Set.Ioi 1) := by
    have hbase : IntegrableOn (fun t : ℝ ↦ ((Real.pi : ℂ) ^ 2)⁻¹ * (t : ℂ) ^ (1 - s)) (Set.Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one).const_mul _
    exact hbase.congr_fun (fun t ht ↦ (hcongr_pow ht).symm) measurableSet_Ioi
  have hval_pow : ∫ t in Set.Ioi (1 : ℝ), ((t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2) =
      1 / ((Real.pi : ℂ) ^ 2 * (s - 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_pow, integral_const_mul,
      integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have h2s : (2 : ℂ) - s ≠ 0 := fun h ↦ hs2 (by linear_combination -h)
    have h1s : 1 - s + 1 = 2 - s := by ring
    rw [h1s]; field_simp [h2s, hs2]; ring
  rw [show (fun t : ℝ ↦ ((totientCesaroSum t - t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)) =
      (fun t : ℝ ↦ ((totientCesaroSum t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2) -
        ((t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)) by ext t; push_cast; ring,
    integral_sub hint_ces hint_pow, hval_ces, hval_pow]

private lemma analyticOnNhd_mellin_cesaroError {a : ℝ}
    (hO : (fun t : ℝ ↦ totientCesaroSum t - t ^ 3 / Real.pi ^ 2) =O[Filter.atTop]
      (fun t : ℝ ↦ t ^ a)) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ),
        ((totientCesaroSum t - t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2))
      {s : ℂ | a - 1 < s.re} := by
  set f : ℝ → ℂ := fun t ↦ ((totientCesaroSum t - t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ)
  set φ : ℝ → ℂ := Set.indicator (Set.Ioi (1 : ℝ)) f
  have hloc_real :
      LocallyIntegrable (fun t : ℝ ↦ totientCesaroSum t - t ^ 3 / Real.pi ^ 2) volume :=
    totientCesaroSum_monotone.locallyIntegrable.sub
      ((continuous_pow 3).div_const (Real.pi ^ 2)).locallyIntegrable
  have hloc : LocallyIntegrableOn φ (Set.Ioi 0) :=
    ((locallyIntegrableOn_univ.mp (Complex.ofRealCLM.locallyIntegrableOn_comp
      (locallyIntegrableOn_univ.mpr hloc_real))).indicator measurableSet_Ioi).locallyIntegrableOn
      (Set.Ioi 0)
  have hφ_top : φ =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-(-a))) :=
    ((Complex.isBigO_ofReal_left.mpr hO).congr_right fun t ↦ by simp [neg_neg]).congr'
      (eventually_gt_atTop 1 |>.mono fun t ht ↦ (Set.indicator_of_mem ht f).symm) EventuallyEq.rfl
  intro s hs
  have hs_re : a - 1 < s.re := hs
  have hφ_bot : φ =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-(-s.re - 2))) :=
    (isBigO_zero (fun t : ℝ ↦ t ^ (-(-s.re - 2))) (𝓝[>] 0)).congr'
      (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦
        (Set.indicator_of_notMem (not_lt.mpr ht.2 : t ∉ Set.Ioi (1 : ℝ)) f).symm)
      EventuallyEq.rfl
  have han := analyticOnNhd_mellin_verticalStrip hloc hφ_top hφ_bot (-1 - s)
    ⟨by simp; linarith, by simp; linarith⟩
  refine (han.comp (analyticAt_const.sub analyticAt_id)).congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply, mellin, φ]
  rw [show (fun t : ℝ ↦ (t : ℂ) ^ ((-1 - z) - 1) • Set.indicator (Set.Ioi (1 : ℝ)) f t) =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun t : ℝ ↦ f t * (t : ℂ) ^ (-z - 2)) by
        ext t; by_cases ht : t ∈ Set.Ioi (1 : ℝ)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
          congr 2; ring
        · simp [Set.indicator_of_notMem ht],
    setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

private lemma isPreconnected_halfPlane_ne_two (σ₀ : ℝ) :
    IsPreconnected {s : ℂ | σ₀ < s.re ∧ s ≠ 2} := by
  set Ω : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s ≠ 2}
  set p₀ : ℂ := ((max σ₀ 2 + 1 : ℝ) : ℂ) + I
  have hp₀ : p₀ ∈ Ω := ⟨by simp [p₀]; linarith [le_max_left σ₀ 2], fun h ↦ by
    have := congrArg Complex.im h; simp [p₀] at this⟩
  refine (IsPathConnected.isConnected ⟨p₀, hp₀, fun z hz ↦ ?_⟩).isPreconnected
  set z₁ : ℂ := if z.im = 0 then z + I else z
  have hz₁_im : z₁.im ≠ 0 := by by_cases h0 : z.im = 0 <;> simp [z₁, h0]
  have hJ1 : JoinedIn Ω z z₁ := by
    by_cases h0 : z.im = 0
    · refine JoinedIn.of_segment_subset ?_
      rw [segment_eq_image]; rintro _ ⟨θ, hθ, rfl⟩
      have hz₁_eq : z₁ = z + I := by simp [z₁, h0]
      have hre : ((1 - θ) • z + θ • z₁).re = z.re := by rw [hz₁_eq]; simp; ring
      exact ⟨by rw [hre]; exact hz.1, fun h ↦ hz.2 (Complex.ext
        (by have := congrArg Complex.re h; rwa [hre] at this) h0)⟩
    · simp only [z₁, h0, ↓reduceIte]; exact JoinedIn.refl hz
  have hz₁_mem : z₁ ∈ Ω := by
    by_cases h0 : z.im = 0
    · simp only [z₁, h0, ↓reduceIte]; exact ⟨by simpa using hz.1, fun h ↦ hz.2 (Complex.ext
        (by simpa using congrArg Complex.re h) h0)⟩
    · simp only [z₁, h0, ↓reduceIte]; exact hz
  set z₂ : ℂ := ((max σ₀ 2 + 1 : ℝ) : ℂ) + (z₁.im : ℂ) * I
  have hJ2 : JoinedIn Ω z₁ z₂ := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image]; rintro _ ⟨θ, hθ, rfl⟩
    have him : ((1 - θ) • z₁ + θ • z₂).im = z₁.im := by simp [z₂]; ring
    have hre_val : ((1 - θ) • z₁ + θ • z₂).re = (1 - θ) * z₁.re + θ * (max σ₀ 2 + 1) := by
      simp [z₂]; ring
    have hre : σ₀ < ((1 - θ) • z₁ + θ • z₂).re := by
      rw [hre_val]; by_cases hθ0 : θ = 0
      · subst hθ0; simpa using hz₁_mem.1
      · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
        have h1 : (1 - θ) * σ₀ ≤ (1 - θ) * z₁.re :=
          mul_le_mul_of_nonneg_left hz₁_mem.1.le (by linarith [hθ.2])
        nlinarith [le_max_left σ₀ 2]
    exact ⟨hre, fun h ↦
      hz₁_im (by have h' := congrArg Complex.im h; rw [him] at h'; simpa using h')⟩
  have hJ3 : JoinedIn Ω z₂ p₀ := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image]; rintro _ ⟨θ, hθ, rfl⟩
    have hre : ((1 - θ) • z₂ + θ • p₀).re = max σ₀ 2 + 1 := by simp [z₂, p₀]; ring
    exact ⟨by rw [hre]; linarith [le_max_left σ₀ 2], fun h ↦ by
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [le_max_right σ₀ 2]⟩
  exact ((hJ1.trans hJ2).trans hJ3).symm

private lemma riemannHypothesis_of_totientCesaroSum_error
    (h : ∀ ε > (0 : ℝ),
      (fun n : ℕ ↦ totientCesaroSum n - (n : ℝ) ^ 3 / Real.pi ^ 2) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
  intro ρ hρ_re hρ1 hρ_zero
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h1; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) hρ_zero
  set ε : ℝ := (ρ.re - 1 / 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set a : ℝ := (3 / 2 : ℝ) + ε
  set Ω : Set ℂ := {s : ℂ | a - 1 < s.re ∧ s ≠ 2}
  set G₀ : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi (1 : ℝ),
    ((totientCesaroSum t - t ^ 3 / Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)
  set F : ℂ → ℂ := fun s ↦
    (1 / ((Real.pi : ℂ) ^ 2 * (s - 2)) + G₀ s) * (riemannZeta₁ s * s * (s + 1)) -
      (s - 1) * riemannZeta (s - 1)
  have hG₀_an :=
    (analyticOnNhd_mellin_cesaroError (totientCesaroSum_real_isBigO_of_nat_isBigO hε (h ε hε))).mono
      (fun _ hs ↦ hs.1 : Ω ⊆ {s : ℂ | a - 1 < s.re})
  have hΩ_open : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hF_an : AnalyticOnNhd ℂ F Ω := by
    have h1 : AnalyticOnNhd ℂ (fun s : ℂ ↦ 1 / ((Real.pi : ℂ) ^ 2 * (s - 2)) + G₀ s) Ω :=
      fun s hs ↦
        (analyticAt_const.div (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
          (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            (sub_ne_zero.mpr hs.2))).add (hG₀_an s hs)
    have hζ₁_an : AnalyticOnNhd ℂ riemannZeta₁ Ω := fun s _ ↦
      (analyticOnNhd_univ_iff_differentiable.mpr differentiable_riemannZeta₁ s trivial)
    have hζsub_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ (s - 1) * riemannZeta (s - 1)) Ω :=
      DifferentiableOn.analyticOnNhd (fun s hs ↦ ((differentiableAt_id.sub_const 1).mul
        ((differentiableAt_riemannZeta (fun h ↦ hs.2 (by dsimp at h; linear_combination h))).comp s
          (differentiableAt_id.sub_const 1))).differentiableWithinAt) hΩ_open
    exact (h1.mul
      ((hζ₁_an.mul analyticOnNhd_id).mul (analyticOnNhd_id.add analyticOnNhd_const))).sub
      hζsub_an
  have hF_ev : F =ᶠ[𝓝 (3 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with s hs
    have hs_gt2 : 2 < s.re := hs
    have hs1 : s ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hs_gt2; linarith
    have hs2 : s - 2 ≠ 0 := fun h2 ↦ by have := congrArg Complex.re h2; simp at this; linarith
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hs_gt2; linarith
    have hs1' : s + 1 ≠ 0 := fun h1 ↦ by have := congrArg Complex.re h1; simp at this; linarith
    have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
    have hG := mellin_totientCesaroSum_sub_eq hs_gt2
    have hζ₁_eq : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1]; field_simp [sub_ne_zero.mpr hs1]
    dsimp only [F, Pi.zero_apply, G₀]; rw [hG, hζ₁_eq]; field_simp [hs2, hs0, hs1', hζne]; ring
  have h3_mem : (3 : ℂ) ∈ Ω := ⟨by dsimp only [a, ε]; norm_num; linarith, by norm_num⟩
  have hρ_mem : ρ ∈ Ω := ⟨by dsimp only [a, ε]; linarith, fun h2 ↦ by
    have := congrArg Complex.re h2; norm_num at this; linarith⟩
  have hF_zero := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_halfPlane_ne_two (a - 1)) h3_mem hF_ev hρ_mem
  have hζ₁_ρ : riemannZeta₁ ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hρ_zero
  simp only [F, Pi.zero_apply, hζ₁_ρ, zero_mul, mul_zero, zero_sub, neg_eq_zero,
    mul_eq_zero] at hF_zero
  rcases hF_zero with hρ_sub1 | hζ_sub1
  · exact hρ1 (sub_eq_zero.mp hρ_sub1)
  · exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
      (by simp; linarith) (by simp; linarith) hζ_sub1

/-- **Corollary 4 (`BalancedWords4.tex:179-187`, Eq. (3))**, totient Cesàro form: equivalence
between the $O(n^{3/2+\varepsilon})$ error bound for `totientCesaroSum` and `RiemannHypothesis`.
-/
theorem totientCesaroSum_error_iff_riemannHypothesis :
    (∀ ε > (0 : ℝ), (fun n : ℕ ↦ totientCesaroSum n - (n : ℝ) ^ 3 / Real.pi ^ 2) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))) ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_totientCesaroSum_error,
    fun hRH _ hε ↦ totientCesaroSum_sub_isBigO_of_riemannHypothesis hRH hε⟩

/-- **Corollary 4 (`BalancedWords4.tex:179-187`, Eq. (3))**, totient triangle form: equivalence
between the $O(n^{3/2+\varepsilon})$ error bound for `totientTriangleSum` and
`RiemannHypothesis`. -/
theorem totientTriangleSum_error_iff_riemannHypothesis :
    (∀ ε > (0 : ℝ),
      (fun n : ℕ ↦ (totientTriangleSum n : ℝ) - ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2) / Real.pi ^ 2)
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))) ↔ RiemannHypothesis := by
  rw [← totientCesaroSum_error_iff_riemannHypothesis]
  have htail : ∀ ε > (0 : ℝ),
      (fun n : ℕ ↦
        (∑ j ∈ Finset.Icc 1 n, (Nat.totient j : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2) + 1)
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((3 / 2 : ℝ) + ε)) := fun ε hε ↦ by
    refine IsBigO.of_bound 28 ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hle := (abs_sum_totient_Icc_sub_add_one_le hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by linarith : (5 / 4 : ℝ) ≤ 3 / 2 + ε)) (by norm_num))
    simpa [Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ ((3 / 2 : ℝ) + ε))] using hle
  constructor <;> intro H ε hε
  · exact ((H ε hε).sub (htail ε hε)).congr_left fun n ↦ by
      rw [totientTriangleSum_sub_totientCesaroSum]; ring
  · exact ((H ε hε).add (htail ε hε)).congr_left fun n ↦
      (totientTriangleSum_sub_totientCesaroSum n).symm

end Papers.arxiv_2103_13619
