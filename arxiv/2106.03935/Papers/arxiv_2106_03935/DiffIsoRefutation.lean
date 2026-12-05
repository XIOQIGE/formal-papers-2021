module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03935.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Papers.arxiv_2106_03935.EulerContinuation
import Papers.arxiv_2106_03935.GammaResidues

/-!
# Refutation of the Differintegral Bounds and Isomorphism (`arXiv:2106.03935v1`, Section 2)

This module formalizes the refutations of `thmDIFFBND` and `thmDIFFISO` from Section 2 of James
David Nixon, *A Family of Bounded and Analytic Hyper-Operators* (`arXiv:2106.03935v1`) under
standard Lean axioms.

## Main declarations

* `diffbnd_nonvacuity`: joint inhabitation of `LiteralInS (π / 8)`, `ReflectedInS (π / 8)`,
  `LiteralInE θ`, and `ParenInE θ`.
* `literalInE_forces_nat_zero`, `parenInE_forces_nat_zero`: proof that both `LiteralInE θ` and
  `ParenInE θ` force `F n = 0` for every `n : ℕ`.
* `diffbnd_refuted`, `diffiso_refuted`: disproofs of `thmDIFFBND` and `thmDIFFISO` using
  `f(w) = exp(-w^2)`.

## Source correspondence

* `arXiv:2106.03935v1`, Section 2 (`main.tex` lines 250–346): `\label{thmDIFFBND}`,
  `\label{thmDIFFISO}`.

* `thmDIFFBND` (`main.tex:286-294`) and `thmDIFFISO` (`main.tex:332-346`) are irreparably false:
  every `F` in `LiteralInE θ` or `ParenInE θ` vanishes on `ℕ`, whereas `f(w) = exp(-w^2)` lies in
  both `LiteralInS (π / 8)` and `ReflectedInS (π / 8)`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped Real

namespace Papers.arxiv_2106_03935

private lemma mem_nhds_re_lt {a : ℝ} (z : ℂ) (hz : z.re < a) : {w : ℂ | w.re < a} ∈ 𝓝 z :=
  (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) = Real.exp x :=
  (congr_fun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) x).symm

/-- Non-vacuity witness for the differintegral spaces: `f(w) = exp(-w^2)` satisfies both
`LiteralInS (π / 8)` and `ReflectedInS (π / 8)`, and `0` belongs to both `LiteralInE θ` and
`ParenInE θ` for every `θ : ℝ`. -/
theorem diffbnd_nonvacuity (θ : ℝ) :
    LiteralInS (Real.pi / 8) (fun w : ℂ ↦ Complex.exp (-w ^ 2)) ∧
      ReflectedInS (Real.pi / 8) (fun w : ℂ ↦ Complex.exp (-w ^ 2)) ∧
      LiteralInE θ 0 ∧ ParenInE θ 0 := by
  have h0_lim : ∀ _ : ℂ, Tendsto (fun n : ℕ ↦ ‖(0 : ℂ)‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) := fun _ ↦
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only
      rw [norm_zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)))])
  exact ⟨exp_neg_sq_literalInS, exp_neg_sq_reflectedInS,
    literalInE_iff.mpr ⟨differentiableOn_const 0, fun z _ ↦ h0_lim z,
      fun _ _ ↦ ⟨1, one_pos, fun _ _ _ ↦ by
        simp only [Pi.zero_apply, mul_zero, norm_zero]; positivity⟩⟩,
    parenInE_iff.mpr ⟨differentiableOn_const 0, fun z _ ↦ h0_lim z,
      fun _ _ ↦ ⟨1, one_pos, fun _ _ _ ↦ by
        simp only [Pi.zero_apply, mul_zero, norm_zero]; positivity⟩⟩⟩

private lemma gamma_mul_F_bounded_forces_nat_zero {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | -1 < z.re})
    (hF_bd : ∃ C : ℝ, ∀ z : ℂ, Real.pi / 2 ≤ |z.arg| → |z.arg| < Real.pi →
      ‖Complex.Gamma z * F (-z)‖ ≤ C) :
    ∀ n : ℕ, F (n : ℂ) = 0 := by
  obtain ⟨C, hC⟩ := hF_bd; intro n
  let z : ℝ → ℂ := fun ε ↦ -(n : ℂ) + (ε : ℂ) * Complex.I
  have hle : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ‖((z ε + (n : ℂ)) * Complex.Gamma (z ε)) * F (-z ε)‖ ≤ ε * C := fun ε hε ↦ by
    have hz_ne : z ε ≠ 0 := fun h0 ↦ hε.1.ne' (by simpa [z] using congrArg Complex.im h0)
    have harg1 : Real.pi / 2 ≤ |(z ε).arg| := not_lt.mp fun hlt ↦
      (Complex.abs_arg_lt_pi_div_two_iff.mp hlt).elim (not_lt.mpr (by simp [z])) hz_ne
    have harg2 : |(z ε).arg| < Real.pi := abs_lt.mpr
      ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ by
        rw [Complex.arg_eq_pi_iff] at hpi; exact hε.1.ne' (by simpa [z] using hpi.2)⟩
    rw [show (z ε + (n : ℂ)) * Complex.Gamma (z ε) * F (-z ε) =
        ((ε : ℂ) * Complex.I) * (Complex.Gamma (z ε) * F (-z ε)) by dsimp only [z]; ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left (hC (z ε) harg1 harg2) hε.1.le
  have hz_tend : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝[≠] (-(n : ℂ))) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [z] using (by fun_prop : Continuous z).tendsto 0 |>.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) h0 ↦
        hε.ne' (by simpa [z] using congrArg Complex.im h0)⟩
  have hF_tend : Tendsto (fun ε : ℝ ↦ F (-z ε)) (𝓝[>] (0 : ℝ)) (𝓝 (F (n : ℂ))) := by
    refine ((hF_diff.differentiableAt (mem_nhds_lt_re (n : ℂ)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]))).continuousAt.tendsto.comp
      ?_).mono_left nhdsWithin_le_nhds
    simpa [z] using (by fun_prop : Continuous fun ε : ℝ ↦ -z ε).tendsto 0
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ‖((z ε + (n : ℂ)) * Complex.Gamma (z ε)) * F (-z ε)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ((n.factorial : ℝ)⁻¹ * ‖F (n : ℂ)‖)) := by
    have hnorm := (((tendsto_add_natCast_mul_Gamma n).comp hz_tend).mul hF_tend).norm
    rwa [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      one_div] at hnorm
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, id_eq] using
      ((continuous_id.tendsto (0 : ℝ)).mul_const C).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hle_lim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hle)
  have hpos : (0 : ℝ) < (n.factorial : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F (n : ℂ))])
where
  mem_nhds_lt_re {a : ℝ} (z : ℂ) (hz : a < z.re) : {w : ℂ | a < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz

/-- Every `F` in `LiteralInE θ` (`0 ≤ θ`) vanishes at all nonnegative integers `n : ℕ`. -/
theorem literalInE_forces_nat_zero {θ : ℝ} (hθ : 0 ≤ θ) {F : ℂ → ℂ} (hF : LiteralInE θ F) :
    ∀ n : ℕ, F (n : ℂ) = 0 := by
  rcases literalInE_iff.mp hF with ⟨hdiff, _, hbd⟩; obtain ⟨C, _, hC⟩ := hbd 1 one_pos
  exact gamma_mul_F_bounded_forces_nat_zero hdiff ⟨C * Real.exp 1, fun z hz1 hz2 ↦
    (hC z hz1 hz2).trans <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg z.im])) (by positivity)⟩

/-- Every `F` in `ParenInE θ` (`0 < θ`) vanishes at all nonnegative integers `n : ℕ`. -/
theorem parenInE_forces_nat_zero {θ : ℝ} (hθ : 0 < θ) {F : ℂ → ℂ} (hF : ParenInE θ F) :
    ∀ n : ℕ, F (n : ℂ) = 0 := by
  rcases parenInE_iff.mp hF with ⟨hdiff, _, hbd⟩; obtain ⟨C, _, hC⟩ := hbd θ hθ
  exact gamma_mul_F_bounded_forces_nat_zero hdiff ⟨C, fun z hz1 hz2 ↦ by simpa using hC z hz1 hz2⟩

private lemma tendsto_pow_inv_zero_contradicts_exp_neg_sq {F : ℕ → ℂ}
    (hlim : Tendsto (fun n : ℕ ↦ ‖F n‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0))
    (hser : ∀ w : ℂ, Complex.exp (-w ^ 2) = ∑' n : ℕ, F n * w ^ n / (n.factorial : ℂ)) :
    False := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  let C : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), ‖F k‖
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖F k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hF_bd : ∀ n : ℕ, ‖F n‖ ≤ C := fun n ↦ by
    rcases le_or_gt (N + 1) n with hn | hn
    · have hpow : ‖F n‖ ≤ 1 := by
        calc ‖F n‖ = (‖F n‖ ^ ((n : ℝ)⁻¹)) ^ n := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
          _ ≤ 1 ^ n := pow_le_pow_left₀ (by positivity) (hN n (by omega)).le n
          _ = 1 := one_pow n
      dsimp only [C]; linarith
    · have := Finset.single_le_sum (f := fun k ↦ ‖F k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hn)
      dsimp only [C]; linarith
  let t : ℝ := max 2 (|Real.log C| + 2); let w : ℂ := (t : ℂ) * Complex.I
  have ht2 : 2 ≤ t := le_max_left _ _; have ht_log : |Real.log C| + 2 ≤ t := le_max_right _ _
  have hsum_bd := (Real.summable_pow_div_factorial ‖w‖).mul_left C
  have hterm_bd : ∀ n : ℕ, ‖F n * w ^ n / (n.factorial : ℂ)‖ ≤
      C * (‖w‖ ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hF_bd n) (by positivity))
      (by positivity)
  have hexp_norm : ‖Complex.exp (-w ^ 2)‖ = Real.exp (t ^ 2) := by
    rw [Complex.norm_exp, show (-w ^ 2).re = t ^ 2 by
      rw [show -w ^ 2 = ((t ^ 2 : ℝ) : ℂ) by
        dsimp only [w]; rw [mul_pow, Complex.I_sq]; push_cast; ring, Complex.ofReal_re]]
  have hw_norm : ‖w‖ = t := by
    dsimp only [w]; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hsm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsum_bd
  have hle_exp : Real.exp (t ^ 2) ≤ Real.exp (Real.log C + t) :=
    (by rw [← hser w, hexp_norm] : Real.exp (t ^ 2) =
      ‖∑' n : ℕ, F n * w ^ n / (n.factorial : ℂ)‖).trans_le <|
      (norm_tsum_le_tsum_norm hsm).trans <| (hsm.tsum_le_tsum hterm_bd hsum_bd).trans_eq <| by
        rw [tsum_mul_left, hw_norm, tsum_pow_div_factorial_eq_exp, Real.exp_add,
          Real.exp_log hC_pos]
  nlinarith [Real.exp_le_exp.mp hle_exp, le_abs_self (Real.log C)]

private lemma inE_tendsto_zero {θ : ℝ} {F : ℂ → ℂ} (hFE : LiteralInE θ F ∨ ParenInE θ F) :
    Tendsto (fun n : ℕ ↦ ‖F (n : ℂ)‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
  simpa only [zero_add] using hFE.elim
    (fun h ↦ (literalInE_iff.mp h).2.1 0 (by simp))
    (fun h ↦ (parenInE_iff.mp h).2.1 0 (by simp))

/-- Refutation of `thmDIFFBND`: `f(w) = exp(-w^2)` lies in both `LiteralInS (π / 8)` and
`ReflectedInS (π / 8)`, yet for no `θ : ℝ` does its ray differintegral admit an analytic
continuation in `LiteralInE θ` or `ParenInE θ` on `{Re z > -1}`. -/
theorem diffbnd_refuted :
    let f : ℂ → ℂ := fun w ↦ Complex.exp (-w ^ 2)
    LiteralInS (Real.pi / 8) f ∧ ReflectedInS (Real.pi / 8) f ∧
      ∀ θ : ℝ, ¬ ∃ F : ℂ → ℂ, (LiteralInE θ F ∨ ParenInE θ F) ∧
        ∀ z : ℂ, -1 < z.re → z.re < 0 → F z = rayDifferintegral 1 z f 0 := by
  intro f; refine ⟨exp_neg_sq_literalInS, exp_neg_sq_reflectedInS, fun θ ⟨F, hFE, hF_eq⟩ ↦ ?_⟩
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | -1 < z.re} :=
    hFE.elim (fun h ↦ (literalInE_iff.mp h).1) (fun h ↦ (parenInE_iff.mp h).1)
  have hf_diff : Differentiable ℂ f := by dsimp only [f]; fun_prop
  have hf_int : IntegrableOn (fun t : ℝ ↦ f (0 - (t : ℂ) * 1)) (Set.Ioi 0) := by
    refine ((reflectedInS_iff.mp exp_neg_sq_reflectedInS).2 0
      (by rw [abs_zero]; positivity)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    simp only [zero_sub, mul_one, rayPoint_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  let g : ℂ → ℂ := fun z ↦ rayIntegralContinuation 1 (-z) f 0
  have hU_open : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected {z : ℂ | -1 < z.re} :=
    Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
      dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_pos ha_pos (show 0 < x.re + 1 by linarith),
          mul_nonneg hb (show 0 ≤ y.re + 1 by linarith)]
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | -1 < z.re} := fun z (hz : -1 < z.re) ↦
    ((eul_analyticContinuation_differentiableOn hf_diff one_ne_zero 0 hf_int).differentiableAt
      (mem_nhds_re_lt (-z) (by rw [Complex.neg_re]; linarith))).comp
      z differentiableAt_id.neg |>.differentiableWithinAt
  have hev : F =ᶠ[𝓝 (-1 / 2 : ℂ)] g := by
    have hstrip : {z : ℂ | -1 < z.re ∧ z.re < 0} ∈ 𝓝 (-1 / 2 : ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by simp; norm_num)
    filter_upwards [hstrip] with z ⟨hz0, hz1⟩
    rw [hF_eq z hz0 hz1, rayDifferintegral_def]
    exact (rayIntegralContinuation_eq_rayIntegral hf_diff one_ne_zero
      (by simp [hz1]) (by simp; linarith) 0 hf_int).symm
  have hFg : Set.EqOn F g {z : ℂ | -1 < z.re} :=
    (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hg_diff.analyticOnNhd hU_open) hU_pre (by simp; norm_num) hev
  refine tendsto_pow_inv_zero_contradicts_exp_neg_sq (inE_tendsto_zero hFE) fun w ↦ ?_
  refine (Complex.hasSum_taylorSeries_of_entire hf_diff 0 w).tsum_eq.symm.trans
    (tsum_congr fun n ↦ ?_)
  have hFn : F (n : ℂ) = iteratedDeriv n f 0 := by
    simpa [g] using hFg (show -1 < (n : ℂ).re by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [hFn, sub_zero, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]; ring

/-- Refutation of `thmDIFFISO`: for `f(w) = exp(-w^2)` (in both `LiteralInS (π / 8)` and
`ReflectedInS (π / 8)`), no `F` in `LiteralInE θ` or `ParenInE θ` (for any `θ : ℝ`) can
represent `f w` as `∑' n, F n * w ^ n / n!`. -/
theorem diffiso_refuted :
    let f : ℂ → ℂ := fun w ↦ Complex.exp (-w ^ 2)
    LiteralInS (Real.pi / 8) f ∧ ReflectedInS (Real.pi / 8) f ∧
      ∀ θ : ℝ, ¬ ∃ F : ℂ → ℂ, (LiteralInE θ F ∨ ParenInE θ F) ∧
        ∀ w : ℂ, f w = ∑' n : ℕ, F (n : ℂ) * w ^ n / (n.factorial : ℂ) :=
  ⟨exp_neg_sq_literalInS, exp_neg_sq_reflectedInS, fun _ ⟨_, hFE, hser⟩ ↦
    tendsto_pow_inv_zero_contradicts_exp_neg_sq (inE_tendsto_zero hFE) hser⟩

/-- Disproof of the universal statement of `thmDIFFBND` (`main.tex:286-294`) under standard Lean
axioms, even when requiring both `LiteralInS θ f` and `ReflectedInS θ f` for `0 < θ`. -/
theorem diffbnd_thm_refuted :
    ¬ ∀ (θ : ℝ) (f : ℂ → ℂ), 0 < θ → LiteralInS θ f → ReflectedInS θ f →
      ∃ F : ℂ → ℂ, (LiteralInE θ F ∨ ParenInE θ F) ∧
        ∀ z : ℂ, -1 < z.re → z.re < 0 → F z = rayDifferintegral 1 z f 0 := by
  intro h
  exact diffbnd_refuted.2.2 (Real.pi / 8)
    (h (Real.pi / 8) _ (by positivity) diffbnd_refuted.1 diffbnd_refuted.2.1)

/-- Disproof of the universal statement of `thmDIFFISO` (`main.tex:332-346`) under standard Lean
axioms, even when requiring both `LiteralInS θ f` and `ReflectedInS θ f` for `0 < θ`. -/
theorem diffiso_thm_refuted :
    ¬ ∀ (θ : ℝ) (f : ℂ → ℂ), 0 < θ → LiteralInS θ f → ReflectedInS θ f →
      ∃ F : ℂ → ℂ, (LiteralInE θ F ∨ ParenInE θ F) ∧
        ∀ w : ℂ, f w = ∑' n : ℕ, F (n : ℂ) * w ^ n / (n.factorial : ℂ) := by
  intro h
  exact diffiso_refuted.2.2 (Real.pi / 8)
    (h (Real.pi / 8) _ (by positivity) diffiso_refuted.1 diffiso_refuted.2.1)

end Papers.arxiv_2106_03935
