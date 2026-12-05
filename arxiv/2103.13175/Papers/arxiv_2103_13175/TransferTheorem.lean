module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2103_13175.KeyholeContour

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.Contour.Cauchy.HomologyFormula
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# Singularity Analysis Transfer Theorem

This module proves the singularity-analysis transfer theorem cited as Theorem 1
(`thm:ApproxNewtonBinomial`, `main.tex:344-360`,
`arXiv:2103.13175`) from Flajolet and Sedgewick (*Analytic Combinatorics*, Corollary VI.1, p. 392)
unconditionally under standard Lean axioms.

## Main definitions

* `taylorCoeff f n` — the `n`-th Taylor coefficient `[z^n] f(z) = f⁽ⁿ⁾(0) / n!` at the origin.

## Main results

* `taylorCoeff_one_sub_cpow_isEquivalent` — exact coefficient asymptotics of `(1 - z)^ν` for
  `ν ∈ ℂ \ ℕ₀` via the binomial series and Gauss's limit formula for `Complex.Gamma`.
* `transfer_isLittleO` — the Flajolet–Sedgewick `o`-transfer theorem on `deltaDomain 1 R φ`, proved
  via Cauchy's homology integral formula on `keyholeContour`.
* `thm_approxNewtonBinomial` — Theorem 1 (`thm:ApproxNewtonBinomial`): coefficient asymptotics for
  functions analytic on `deltaDomain ρ R φ` with `f(z) = λ (1 - z/ρ)^ν + o((1 - z/ρ)^ν)` as
  `z → ρ`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2103_13175

/-- The `n`-th Taylor coefficient `[z^n] f(z) = f⁽ⁿ⁾(0) / n!` of a complex function `f` at `0`. -/
public noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

private lemma iteratedDeriv_eq_of_hasFPowerSeriesAt {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hf : HasFPowerSeriesAt f p 0) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * p n (fun _ ↦ 1) := by
  obtain ⟨r, hball⟩ := hf
  rw [iteratedDeriv_eq_iteratedFDeriv, hball.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [Fintype.card_perm]

/-- If `f` has a scalar power series `∑ p n z^n` at `0`, then `taylorCoeff f n = p n`. -/
public theorem taylorCoeff_eq_of_hasFPowerSeriesAt {f : ℂ → ℂ} {p : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (.ofScalars ℂ p) 0) (n : ℕ) :
    taylorCoeff f n = p n := by
  rw [taylorCoeff, iteratedDeriv_eq_of_hasFPowerSeriesAt hf n]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
  exact mul_div_cancel_left₀ (p n) (Nat.cast_ne_zero (R := ℂ).mpr (Nat.factorial_ne_zero n))

/-- Linearity of `taylorCoeff` under subtraction of analytic functions. -/
public theorem taylorCoeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : taylorCoeff (fun z ↦ f z - g z) n = taylorCoeff f n - taylorCoeff g n := by
  obtain ⟨pf, hpf⟩ := hf
  obtain ⟨pg, hpg⟩ := hg
  have hsub : HasFPowerSeriesAt (fun z ↦ f z - g z) (pf - pg) 0 := hpf.sub hpg
  rw [taylorCoeff, taylorCoeff, taylorCoeff,
    iteratedDeriv_eq_of_hasFPowerSeriesAt hsub n,
    iteratedDeriv_eq_of_hasFPowerSeriesAt hpf n,
    iteratedDeriv_eq_of_hasFPowerSeriesAt hpg n]
  simp only [FormalMultilinearSeries.sub_apply, sub_apply, mul_sub, sub_div]

/-- `taylorCoeff` of a scalar multiple `c * f`. -/
public theorem taylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (fun z ↦ c * f z) n = c * taylorCoeff f n := by
  simp only [taylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- `taylorCoeff` of a rescaled analytic function `w ↦ f (ρ * w)`. -/
public theorem taylorCoeff_comp_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (ρ : ℂ) (n : ℕ) :
    taylorCoeff (fun w ↦ f (ρ * w)) n = ρ ^ n * taylorCoeff f n := by
  obtain ⟨p, hp⟩ := hf
  let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ρ
  have hp0 : HasFPowerSeriesAt f p (L 0) := by simpa [L] using hp
  have hcomp : HasFPowerSeriesAt (fun w ↦ f (ρ * w)) (p.compContinuousLinearMap L) 0 := by
    have h := hp0.compContinuousLinearMap
    simpa [L, Function.comp_def, mul_comm] using h
  rw [taylorCoeff, taylorCoeff, iteratedDeriv_eq_of_hasFPowerSeriesAt hcomp n,
    iteratedDeriv_eq_of_hasFPowerSeriesAt hp n]
  have hsmul : (p.compContinuousLinearMap L) n (fun _ ↦ 1) = ρ ^ n * p n (fun _ ↦ 1) := by
    have h1 : (p.compContinuousLinearMap L) n (fun _ ↦ 1) = p n (fun _ ↦ ρ) := by
      change (p n) (L ∘ fun _ ↦ (1 : ℂ)) = p n (fun _ ↦ ρ)
      congr 1; ext i; simp [L]
    rw [h1]
    have h2 := (p n).map_smul_univ (fun _ : Fin n ↦ ρ) (fun _ : Fin n ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  rw [hsmul]
  ring

/-- `taylorCoeff` of `f` after subtracting a constant equals `taylorCoeff f n` for `n ≥ 1`. -/
public theorem taylorCoeff_sub_const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ)
    {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeff (fun z ↦ f z - c) n = taylorCoeff f n := by
  rw [taylorCoeff_sub hf analyticAt_const]
  have hc : taylorCoeff (fun _ ↦ c) n = 0 := by
    rw [taylorCoeff, iteratedDeriv_const]
    have hne : n ≠ 0 := by omega
    simp [hne]
  rw [hc, sub_zero]

/-! ### Main Term: Exact Asymptotics of `[z^n] (1 - z)^ν` -/

private lemma taylorCoeff_one_sub_cpow (ν : ℂ) (n : ℕ) :
    taylorCoeff (fun z : ℂ ↦ (1 - z) ^ ν) n = Ring.choose (-ν + n - 1) n := by
  have hpow : HasFPowerSeriesOnBall (fun z : ℂ ↦ 1 / (1 - z) ^ (-ν))
      (.ofScalars ℂ fun k ↦ Ring.choose (-ν + k - 1) k) 0 1 :=
    Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (-ν)
  have hEq : (fun z : ℂ ↦ (1 - z) ^ ν) =ᶠ[𝓝 0] (fun z : ℂ ↦ 1 / (1 - z) ^ (-ν)) := by
    filter_upwards with z
    rw [Complex.cpow_neg, one_div, inv_inv]
  have hat : HasFPowerSeriesAt (fun z : ℂ ↦ (1 - z) ^ ν)
      (.ofScalars ℂ fun k ↦ Ring.choose (-ν + k - 1) k) 0 :=
    hpow.hasFPowerSeriesAt.congr hEq.symm
  exact taylorCoeff_eq_of_hasFPowerSeriesAt hat n

private lemma choose_eq_ascPochhammer_div_factorial (s : ℂ) (n : ℕ) :
    Ring.choose (s + n - 1) n = (ascPochhammer ℂ n).eval s / (n.factorial : ℂ) := by
  rw [← Ring.multichoose_eq]
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h1
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero (R := ℂ).mpr (Nat.factorial_ne_zero n)
  exact eq_div_of_mul_eq hfac (by rw [mul_comm, h1])

private lemma ascPochhammer_eval_eq_prod (s : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval s = ∏ j ∈ Finset.range n, (s + j) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

/-- Exact asymptotics for the Taylor coefficients of `(1 - z)^ν` when `ν ∈ ℂ \ ℕ₀`:
`[z^n] (1 - z)^ν ~ n^(-ν - 1) / Γ(-ν)`. -/
public theorem taylorCoeff_one_sub_cpow_isEquivalent {ν : ℂ} (hν : ∀ m : ℕ, ν ≠ (m : ℂ)) :
    (fun n : ℕ ↦ taylorCoeff (fun z : ℂ ↦ (1 - z) ^ ν) n) ~[atTop]
      (fun n : ℕ ↦ (Complex.Gamma (-ν))⁻¹ * (n : ℂ) ^ (-ν - 1)) := by
  have hneg : ∀ m : ℕ, -ν ≠ -(m : ℂ) := fun m hm ↦ hν m (neg_inj.mp hm)
  have hGne : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero hneg
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim_G : Tendsto (Complex.GammaSeq (-ν)) atTop (𝓝 (Complex.Gamma (-ν))) :=
      Complex.GammaSeq_tendsto_Gamma (-ν)
    have hlim_inv : Tendsto (fun n : ℕ ↦ (-ν) / (n : ℂ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (‖-ν‖ / ε)
      refine ⟨max 1 N, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hnN : N ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hn_pos]
      have h1 : ‖-ν‖ / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
      exact (div_lt_iff₀ hε).mp h1 |> fun h ↦ by linarith
    have hlim_ratio : Tendsto (fun n : ℕ ↦ (n : ℂ) / (-ν + (n : ℂ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((-ν) / (n : ℂ) + 1)) atTop (𝓝 (1 / (0 + 1))) :=
        tendsto_const_nhds.div (hlim_inv.add tendsto_const_nhds) (by norm_num)
      rw [zero_add, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      have hsn0 : -ν + (n : ℂ) ≠ 0 := fun h0 ↦ hneg n (eq_neg_of_add_eq_zero_left h0)
      field_simp [hn0, hsn0]
    have hlim_prod : Tendsto
        (fun n : ℕ ↦ (Complex.Gamma (-ν)) * ((n : ℂ) / ((-ν + n) * Complex.GammaSeq (-ν) n)))
        atTop (𝓝 (Complex.Gamma (-ν) * (1 / Complex.Gamma (-ν)))) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℂ) / (-ν + n)) / Complex.GammaSeq (-ν) n)
          atTop (𝓝 (1 / Complex.Gamma (-ν))) := hlim_ratio.div hlim_G hGne
      refine (tendsto_const_nhds.mul hdiv).congr' ?_
      filter_upwards with n
      rw [div_div]
    rw [mul_one_div_cancel hGne] at hlim_prod
    refine hlim_prod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpoch0 : (∏ j ∈ Finset.range n, (-ν + (j : ℂ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ h0
      exact hneg j (eq_neg_of_add_eq_zero_left h0)
    have hsn0 : -ν + (n : ℂ) ≠ 0 := fun h0 ↦ hneg n (eq_neg_of_add_eq_zero_left h0)
    have hcpow_split : (n : ℂ) ^ (-ν) / (n : ℂ) = (n : ℂ) ^ (-ν - 1) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hn0, Complex.cpow_neg_one, div_eq_mul_inv]
    simp only [Pi.div_apply]
    rw [taylorCoeff_one_sub_cpow, choose_eq_ascPochhammer_div_factorial,
      ascPochhammer_eval_eq_prod, Complex.GammaSeq, Finset.prod_range_succ, ← hcpow_split]
    have hnpow : (n : ℂ) ^ (-ν) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun ⟨h, _⟩ ↦ hn0 h
    field_simp [hn0, hfac0, hpoch0, hsn0, hGne, hnpow]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hcpow_ne : (n : ℂ) ^ (-ν - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun ⟨h, _⟩ ↦ hn0 h
    exact mul_ne_zero (inv_ne_zero hGne) hcpow_ne

private lemma norm_cpow_one_sub_le (ν : ℂ) {z : ℂ} (hz : z ≠ 1) :
    ‖(1 - z) ^ ν‖ ≤ ‖1 - z‖ ^ ν.re * Real.exp (Real.pi * |ν.im|) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [Complex.norm_cpow_of_ne_zero h1z, div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  calc -((1 - z).arg * ν.im) ≤ |-((1 - z).arg * ν.im)| := le_abs_self _
    _ = |(1 - z).arg| * |ν.im| := by rw [abs_neg, abs_mul]
    _ ≤ Real.pi * |ν.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)

private lemma arg_pos_and_lt_pi_div_two {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi / 2 := by
  have hne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  have hlt_pi2 : z.arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hsin_pos : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr hne)
  have hpos : 0 < z.arg := by
    by_contra hle
    push Not at hle
    have hneg_pi : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have hsin_nonpos : Real.sin z.arg ≤ 0 := by
      have h1 : 0 ≤ Real.sin (-z.arg) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at h1
      linarith
    linarith
  exact ⟨hpos, hlt_pi2⟩

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hpos : Real.exp (1 / 2) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by norm_num, Real.exp_neg]
    calc (Real.exp (-1 / 2))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hhalf
      _ = 2 := by norm_num
  have hsq : Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith [Real.exp_pos (1 / 2)]

private lemma piece1_bound {r₁ α₀ δ ε θ M₀ q : ℝ} {n : ℕ} {g : ℂ → ℂ}
    (hr₁_gt : 1 < r₁) (hα₀0 : 0 < α₀) (hα₀ : α₀ < Real.pi / 2)
    (hM₀_pos : 0 < M₀) (hq_gt : 1 < q) (hq_le_r₁ : q ≤ r₁)
    (hM : ∀ α ∈ Set.Icc α₀ (2 * Real.pi - α₀),
      ‖g ((r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ)))‖ ≤ M₀) :
    ‖∫ t in (0 : ℝ)..1,
      deriv (keyholeContour r₁ α₀ δ ε θ) t *
        (g (keyholeContour r₁ α₀ δ ε θ t) / (keyholeContour r₁ α₀ δ ε θ t) ^ (n + 1))‖ ≤
      M₀ * (r₁ * (2 * Real.pi)) * (q ^ n)⁻¹ := by
  set γ := keyholeContour r₁ α₀ δ ε θ
  let p1 : ℝ → ℂ := fun t ↦
    (r₁ : ℂ) * Complex.exp (Complex.I * ((α₀ + (2 * Real.pi - 2 * α₀) * t : ℝ) : ℂ))
  have hr₁_pos : 0 < r₁ := lt_trans zero_lt_one hr₁_gt
  have hcongr : ∫ t in (0 : ℝ)..1, deriv γ t * (g (γ t) / (γ t) ^ (n + 1)) =
      ∫ t in (0 : ℝ)..1, deriv p1 t * (g (p1 t) / (p1 t) ^ (n + 1)) := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t hne ht
    have ht_lt : t < 1 := lt_of_le_of_ne ht.2 hne
    have hnhds : γ =ᶠ[𝓝 t] p1 := by
      filter_upwards [Iio_mem_nhds ht_lt] with s hs
      exact keyholeContour_seg1 (le_of_lt hs)
    rw [hnhds.eq_of_nhds, hnhds.deriv_eq]
  rw [hcongr]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M₀ * (r₁ * (2 * Real.pi)) * (q ^ n)⁻¹) (fun t ht ↦ ?_)) (by simp)
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hp1_norm : ‖p1 t‖ = r₁ := by
    simp only [p1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hd : HasDerivAt p1 (p1 t * (Complex.I * ((2 * Real.pi - 2 * α₀ : ℝ) : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ α₀ + (2 * Real.pi - 2 * α₀) * s)
        (2 * Real.pi - 2 * α₀) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi - 2 * α₀)).const_add α₀
    have hlin : HasDerivAt
        (fun s : ℝ ↦ Complex.I * ((α₀ + (2 * Real.pi - 2 * α₀) * s : ℝ) : ℂ))
        (Complex.I * ((2 * Real.pi - 2 * α₀ : ℝ) : ℂ)) t :=
      h1.ofReal_comp.const_mul Complex.I
    convert hlin.cexp.const_mul (r₁ : ℂ) using 1
    simp only [p1]; ring
  have hderiv_le : ‖deriv p1 t‖ ≤ r₁ * (2 * Real.pi) := by
    rw [hd.deriv, norm_mul, hp1_norm, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith
  have hg_le : ‖g (p1 t)‖ ≤ M₀ :=
    hM (α₀ + (2 * Real.pi - 2 * α₀) * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hq_le : q ^ n ≤ ‖p1 t‖ ^ (n + 1) := by
    rw [hp1_norm]
    calc q ^ n ≤ r₁ ^ n := pow_le_pow_left₀ (by linarith) hq_le_r₁ n
      _ ≤ r₁ ^ (n + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (le_of_lt hr₁_gt)
  rw [norm_mul, norm_div, norm_pow]
  calc ‖deriv p1 t‖ * (‖g (p1 t)‖ / ‖p1 t‖ ^ (n + 1))
      ≤ (r₁ * (2 * Real.pi)) * (M₀ / q ^ n) := by gcongr
    _ = M₀ * (r₁ * (2 * Real.pi)) * (q ^ n)⁻¹ := by ring

private lemma piece3_bound {R φ r₁ α₀ δ θ c' η₀ : ℝ} {ν : ℂ} {n : ℕ} {g : ℂ → ℂ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) (hc' : 0 < c') (hn2 : 2 ≤ n)
    (hε_lt_η₀ : (n : ℝ)⁻¹ < η₀) (hε1 : (n : ℝ)⁻¹ < 1 / 2)
    (hsmall : ((1 - (n : ℝ)⁻¹) ^ (n + 1))⁻¹ ≤ 4 * Real.exp 2)
    (hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 4, keyholeContour r₁ α₀ δ (n : ℝ)⁻¹ θ t ∈ deltaDomain 1 R φ)
    (hη₀ : ∀ ⦃y : ℂ⦄, dist y 1 < η₀ → y ∈ deltaDomain 1 R φ → ‖g y‖ ≤ c' * ‖(1 - y) ^ ν‖) :
    ‖∫ t in (2 : ℝ)..3,
      deriv (keyholeContour r₁ α₀ δ (n : ℝ)⁻¹ θ) t *
        (g (keyholeContour r₁ α₀ δ (n : ℝ)⁻¹ θ t) /
          (keyholeContour r₁ α₀ δ (n : ℝ)⁻¹ θ t) ^ (n + 1))‖ ≤
      c' * Real.exp (Real.pi * |ν.im|) * (4 * Real.exp 2 * 2 * Real.pi) *
        (n : ℝ) ^ (-ν.re - 1) := by
  set ε : ℝ := (n : ℝ)⁻¹
  set C_im : ℝ := Real.exp (Real.pi * |ν.im|)
  set γ := keyholeContour r₁ α₀ δ ε θ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε0 : 0 < ε := inv_pos.mpr hn_pos
  have hC_im : 0 < C_im := Real.exp_pos _
  let p3 : ℝ → ℂ := fun t ↦
    1 + (ε : ℂ) * Complex.exp (Complex.I * ((-θ - (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ))
  have hcongr : ∫ t in (2 : ℝ)..3, deriv γ t * (g (γ t) / (γ t) ^ (n + 1)) =
      ∫ t in (2 : ℝ)..3, deriv p3 t * (g (p3 t) / (p3 t) ^ (n + 1)) := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (3 : ℝ))] with t hne ht
    have ht_lt : t < 3 := lt_of_le_of_ne ht.2 hne
    have hnhds : γ =ᶠ[𝓝 t] p3 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht_lt] with s hs
      exact keyholeContour_seg3 hs.1 (le_of_lt hs.2)
    rw [hnhds.eq_of_nhds, hnhds.deriv_eq]
  rw [hcongr]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := c' * C_im * (4 * Real.exp 2 * 2 * Real.pi) * (n : ℝ) ^ (-ν.re - 1)) (fun t ht ↦ ?_))
    (by simp [show |(3 : ℝ) - 2| = 1 by norm_num])
  rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
  have hp3_sub : ‖1 - p3 t‖ = ε := by
    have heq : 1 - p3 t = -((ε : ℂ) *
        Complex.exp (Complex.I * ((-θ - (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ))) := by
      simp only [p3]; ring
    rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hp3_ge : 1 - ε ≤ ‖p3 t‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖p3 t‖ + ‖1 - p3 t‖ := by
      simpa using norm_add_le (p3 t) (1 - p3 t)
    rw [norm_one, hp3_sub] at htri
    linarith
  have hmemD : p3 t ∈ deltaDomain 1 R φ := by
    have heq : p3 t = γ t := (keyholeContour_seg3 ht.1 ht.2).symm
    rw [heq]
    exact hγ_mem t (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hg_le : ‖g (p3 t)‖ ≤ c' * (ε ^ ν.re * C_im) := by
    have hdist : dist (p3 t) 1 < η₀ := by
      rw [dist_comm, dist_eq_norm, hp3_sub]
      exact hε_lt_η₀
    have h1 := hη₀ hdist hmemD
    have hne1 : p3 t ≠ 1 := by
      intro h0; rw [h0, sub_self, norm_zero] at hp3_sub; linarith
    calc ‖g (p3 t)‖ ≤ c' * ‖(1 - p3 t) ^ ν‖ := h1
      _ ≤ c' * (‖1 - p3 t‖ ^ ν.re * C_im) := by gcongr; exact norm_cpow_one_sub_le ν hne1
      _ = c' * (ε ^ ν.re * C_im) := by rw [hp3_sub]
  have hd : HasDerivAt p3
      ((ε : ℂ) * Complex.exp (Complex.I * ((-θ - (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ)) *
        (Complex.I * ((-(2 * Real.pi - 2 * θ) : ℝ) : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -θ - (2 * Real.pi - 2 * θ) * (s - 2))
        (-(2 * Real.pi - 2 * θ)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s - 2) 1 t := (hasDerivAt_id t).sub_const 2
      simpa using (ha.const_mul (2 * Real.pi - 2 * θ)).const_sub (-θ)
    have hlin : HasDerivAt
        (fun s : ℝ ↦ Complex.I * ((-θ - (2 * Real.pi - 2 * θ) * (s - 2) : ℝ) : ℂ))
        (Complex.I * ((-(2 * Real.pi - 2 * θ) : ℝ) : ℂ)) t :=
      h1.ofReal_comp.const_mul Complex.I
    have h2 := (hlin.cexp.const_mul (ε : ℂ)).const_add (1 : ℂ)
    convert h2 using 1
    ring
  have hderiv_le : ‖deriv p3 t‖ ≤ ε * (2 * Real.pi) := by
    rw [hd.deriv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0,
      Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    nlinarith
  have hpow_le : (‖p3 t‖ ^ (n + 1))⁻¹ ≤ 4 * Real.exp 2 := by
    calc (‖p3 t‖ ^ (n + 1))⁻¹
        ≤ ((1 - ε) ^ (n + 1))⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hp3_ge _)
      _ ≤ 4 * Real.exp 2 := hsmall
  have hε_pow : ε * ε ^ ν.re = (n : ℝ) ^ (-ν.re - 1) := by
    rw [show ε = (n : ℝ)⁻¹ from rfl, Real.inv_rpow (le_of_lt hn_pos),
      ← Real.rpow_neg (le_of_lt hn_pos), ← Real.rpow_neg_one (n : ℝ),
      ← Real.rpow_add hn_pos]
    congr 1; ring
  rw [norm_mul, norm_div, norm_pow, div_eq_mul_inv]
  calc ‖deriv p3 t‖ * (‖g (p3 t)‖ * (‖p3 t‖ ^ (n + 1))⁻¹)
      ≤ (ε * (2 * Real.pi)) * (c' * (ε ^ ν.re * C_im) * (4 * Real.exp 2)) := by gcongr
    _ = c' * C_im * (4 * Real.exp 2 * 2 * Real.pi) * (ε * ε ^ ν.re) := by ring
    _ = c' * C_im * (4 * Real.exp 2 * 2 * Real.pi) * (n : ℝ) ^ (-ν.re - 1) := by
        rw [hε_pow]

private lemma ray_segment_bound {R φ θ δ ε η η₀ c' M₀ q K_ray σ_sign : ℝ} {ν : ℂ} {n : ℕ}
    {g : ℂ → ℂ} (hφ0 : 0 < φ) (hθφ : φ < θ) (hθ : θ < Real.pi / 2)
    (hδR : 1 + δ < R) (hε0 : 0 < ε) (hε_lt_η : ε < η) (hη_le_δ : η ≤ δ) (hη_lt_η₀ : η < η₀)
    (hc' : 0 < c') (hM₀_pos : 0 < M₀) (hq_gt : 1 < q) (hq_le : q ≤ 1 + η * Real.cos θ)
    (hsign : σ_sign = 1 ∨ σ_sign = -1)
    (hg : DifferentiableOn ℂ g (deltaDomain 1 R φ))
    (hη₀ : ∀ ⦃y : ℂ⦄, dist y 1 < η₀ → y ∈ deltaDomain 1 R φ → ‖g y‖ ≤ c' * ‖(1 - y) ^ ν‖)
    (hM_ray : ∀ s ∈ Set.Icc η δ,
      ‖g (1 + (s : ℂ) * Complex.exp (Complex.I * ((σ_sign * θ : ℝ) : ℂ)))‖ ≤ M₀)
    (hK_n : ∫ t in ε..δ, t ^ ν.re / (1 + t * Real.cos θ) ^ (n + 1) ≤
      K_ray * (n : ℝ) ^ (-ν.re - 1)) :
    ∫ s in ε..δ,
      ‖g (1 + (s : ℂ) * Complex.exp (Complex.I * ((σ_sign * θ : ℝ) : ℂ)))‖ /
        ‖1 + (s : ℂ) * Complex.exp (Complex.I * ((σ_sign * θ : ℝ) : ℂ))‖ ^ (n + 1) ≤
    c' * Real.exp (Real.pi * |ν.im|) * K_ray * (n : ℝ) ^ (-ν.re - 1) + δ * M₀ * (q ^ n)⁻¹ := by
  set C_im : ℝ := Real.exp (Real.pi * |ν.im|)
  set w : ℝ → ℂ := fun s ↦ 1 + (s : ℂ) * Complex.exp (Complex.I * ((σ_sign * θ : ℝ) : ℂ))
  set F : ℝ → ℝ := fun s ↦ ‖g (w s)‖ / ‖w s‖ ^ (n + 1)
  have hC_im : 0 < C_im := Real.exp_pos _
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hη_pos : 0 < η := lt_trans hε0 hε_lt_η
  have hcos_s : Real.cos (σ_sign * θ) = Real.cos θ := by
    rcases hsign with rfl | rfl <;> simp [Real.cos_neg]
  have hw_mem : ∀ s ∈ Set.Icc ε δ, w s ∈ deltaDomain 1 R φ := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hε0 hs.1
    have hcosθ_lt : Real.cos θ < Real.cos φ :=
      Real.strictAntiOn_cos ⟨le_of_lt hφ0, by linarith⟩ ⟨by linarith, by linarith⟩ hθφ
    rw [mem_deltaDomain_iff]
    refine ⟨?_, ?_⟩
    · calc ‖w s‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * Complex.exp (Complex.I * ((σ_sign * θ : ℝ) : ℂ))‖ :=
            norm_add_le _ _
        _ = 1 + s := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
              Complex.norm_exp_I_mul_ofReal, mul_one]
        _ ≤ 1 + δ := by linarith [hs.2]
        _ < R * ‖(1 : ℂ)‖ := by simpa using hδR
    · simp only [w, div_one, add_sub_cancel_left]
      rw [ofReal_mul_exp_I_re, hcos_s, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_pos, Complex.norm_exp_I_mul_ofReal, mul_one]
      nlinarith
  have hw_ge : ∀ s ∈ Set.Icc ε δ, 1 + s * Real.cos θ ≤ ‖w s‖ := by
    intro s hs
    have hs_nonneg : 0 ≤ s := le_trans (le_of_lt hε0) hs.1
    have h := norm_one_add_mul_exp_ge hs_nonneg (θ := σ_sign * θ)
      (by rw [hcos_s]; exact le_of_lt hcosθ)
    simpa [w, hcos_s] using h
  have hF_cont : ContinuousOn F (Set.Icc ε δ) := by
    have hw_cont : ContinuousOn w (Set.Icc ε δ) := by fun_prop
    refine ContinuousOn.div ((hg.continuousOn.comp hw_cont hw_mem).norm)
      ((hw_cont.norm).pow _) (fun s hs ↦ pow_ne_zero _ (ne_of_gt (by
        have := hw_ge s hs
        have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
        nlinarith)))
  have hF_int_εη : IntervalIntegrable F volume ε η :=
    (hF_cont.mono (Set.Icc_subset_Icc_right hη_le_δ)).intervalIntegrable_of_Icc (le_of_lt hε_lt_η)
  have hF_int_ηδ : IntervalIntegrable F volume η δ :=
    (hF_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hε_lt_η))).intervalIntegrable_of_Icc hη_le_δ
  rw [← intervalIntegral.integral_add_adjacent_intervals hF_int_εη hF_int_ηδ]
  have hnear : ∫ s in ε..η, F s ≤ c' * C_im * K_ray * (n : ℝ) ^ (-ν.re - 1) := by
    have hdom : ∀ s ∈ Set.Icc ε η,
        F s ≤ (c' * C_im) * (s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1)) := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hε0 hs.1
      have hw_sub : ‖1 - w s‖ = s := by
        have : 1 - w s = -((s : ℂ) * Complex.exp (Complex.I * ((σ_sign * θ : ℝ) : ℂ))) := by
          simp [w]
        rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
          Complex.norm_exp_I_mul_ofReal, mul_one]
      have hdist : dist (w s) 1 < η₀ := by
        rw [dist_comm, dist_eq_norm, hw_sub]
        exact lt_of_le_of_lt hs.2 hη_lt_η₀
      have hw_ne1 : w s ≠ 1 := by
        intro h0; rw [h0, sub_self, norm_zero] at hw_sub; linarith
      have hg_le : ‖g (w s)‖ ≤ c' * C_im * s ^ ν.re := by
        calc ‖g (w s)‖ ≤ c' * ‖(1 - w s) ^ ν‖ :=
              hη₀ hdist (hw_mem s ⟨hs.1, le_trans hs.2 hη_le_δ⟩)
          _ ≤ c' * (‖1 - w s‖ ^ ν.re * C_im) := by gcongr; exact norm_cpow_one_sub_le ν hw_ne1
          _ = c' * C_im * s ^ ν.re := by rw [hw_sub]; ring
      have hden_ge := hw_ge s ⟨hs.1, le_trans hs.2 hη_le_δ⟩
      have hden_pos : 0 < (1 + s * Real.cos θ) ^ (n + 1) := by positivity
      calc F s = ‖g (w s)‖ / ‖w s‖ ^ (n + 1) := rfl
        _ ≤ (c' * C_im * s ^ ν.re) / (1 + s * Real.cos θ) ^ (n + 1) := by gcongr
        _ = (c' * C_im) * (s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1)) := by ring
    have hdom_int_εη : IntervalIntegrable
        (fun s : ℝ ↦ s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1)) volume ε η := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (le_of_lt hε_lt_η)]
      refine ContinuousOn.div
        (ContinuousOn.rpow_const continuousOn_id
          (fun s hs ↦ Or.inl (ne_of_gt (lt_of_lt_of_le hε0 hs.1))))
        ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow _)
        (fun s hs ↦ ne_of_gt (by have := lt_of_lt_of_le hε0 hs.1; positivity))
    have hdom_int_ηδ : IntervalIntegrable
        (fun s : ℝ ↦ s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1)) volume η δ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hη_le_δ]
      refine ContinuousOn.div
        (ContinuousOn.rpow_const continuousOn_id
          (fun s hs ↦ Or.inl (ne_of_gt (lt_of_lt_of_le hη_pos hs.1))))
        ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow _)
        (fun s hs ↦ ne_of_gt (by have := lt_of_lt_of_le hη_pos hs.1; positivity))
    have hmono := intervalIntegral.integral_mono_on (le_of_lt hε_lt_η) hF_int_εη
      (hdom_int_εη.const_mul _) hdom
    rw [intervalIntegral.integral_const_mul] at hmono
    have hηδ_nonneg : 0 ≤ ∫ s in η..δ, s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1) :=
      intervalIntegral.integral_nonneg hη_le_δ (fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le hη_pos hs.1; positivity)
    have hle_δ : ∫ s in ε..η, s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1) ≤
        ∫ s in ε..δ, s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hdom_int_εη hdom_int_ηδ]
      linarith
    calc ∫ s in ε..η, F s
        ≤ (c' * C_im) * ∫ s in ε..η, s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1) := hmono
      _ ≤ (c' * C_im) * ∫ s in ε..δ, s ^ ν.re / (1 + s * Real.cos θ) ^ (n + 1) := by gcongr
      _ ≤ (c' * C_im) * (K_ray * (n : ℝ) ^ (-ν.re - 1)) := by gcongr
      _ = c' * C_im * K_ray * (n : ℝ) ^ (-ν.re - 1) := by ring
  have hfar : ∫ s in η..δ, F s ≤ δ * M₀ * (q ^ n)⁻¹ := by
    have hbd := intervalIntegral.integral_mono_on hη_le_δ hF_int_ηδ
      intervalIntegrable_const (f := F) (g := fun _ ↦ M₀ * (q ^ n)⁻¹) (fun s hs ↦ by
        have hg_le : ‖g (w s)‖ ≤ M₀ := hM_ray s hs
        have hq_le' : q ^ n ≤ ‖w s‖ ^ (n + 1) := by
          have h1 : q ≤ ‖w s‖ := le_trans hq_le
            (le_trans (by nlinarith [hs.1]) (hw_ge s ⟨le_trans (le_of_lt hε_lt_η) hs.1, hs.2⟩))
          calc q ^ n ≤ ‖w s‖ ^ n := pow_le_pow_left₀ (by linarith) h1 n
            _ ≤ ‖w s‖ ^ (n + 1) := by
                rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)
        simp only [F]
        calc ‖g (w s)‖ / ‖w s‖ ^ (n + 1) ≤ M₀ / q ^ n := by gcongr
          _ = M₀ * (q ^ n)⁻¹ := div_eq_mul_inv _ _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
    calc ∫ s in η..δ, F s ≤ (δ - η) * (M₀ * (q ^ n)⁻¹) := hbd
      _ ≤ δ * (M₀ * (q ^ n)⁻¹) := by gcongr; linarith
      _ = δ * M₀ * (q ^ n)⁻¹ := by ring
  linarith

private lemma piece2_bound {r₁ α₀ δ ε θ : ℝ} {n : ℕ} {g : ℂ → ℂ} (hε_lt_δ : ε < δ) :
    ‖∫ t in (1 : ℝ)..2,
      deriv (keyholeContour r₁ α₀ δ ε θ) t *
        (g (keyholeContour r₁ α₀ δ ε θ t) / (keyholeContour r₁ α₀ δ ε θ t) ^ (n + 1))‖ ≤
    ∫ s in ε..δ,
      ‖g (1 + (s : ℂ) * Complex.exp (Complex.I * (((-1 : ℝ) * θ : ℝ) : ℂ)))‖ /
        ‖1 + (s : ℂ) * Complex.exp (Complex.I * (((-1 : ℝ) * θ : ℝ) : ℂ))‖ ^ (n + 1) := by
  set γ := keyholeContour r₁ α₀ δ ε θ
  let p2 : ℝ → ℂ := fun t ↦
    1 + (((2 - t) * δ + (t - 1) * ε : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
  have hcongr : ∫ t in (1 : ℝ)..2, deriv γ t * (g (γ t) / (γ t) ^ (n + 1)) =
      ∫ t in (1 : ℝ)..2, deriv p2 t * (g (p2 t) / (p2 t) ^ (n + 1)) := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 : ℝ))] with t hne ht
    have ht_lt : t < 2 := lt_of_le_of_ne ht.2 hne
    have hnhds : γ =ᶠ[𝓝 t] p2 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht_lt] with s hs
      exact keyholeContour_seg2 hs.1 (le_of_lt hs.2)
    rw [hnhds.eq_of_nhds, hnhds.deriv_eq]
  rw [hcongr]
  have hd_p2 : ∀ t : ℝ, deriv p2 t = ((ε - δ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 - s) * δ + (s - 1) * ε) (ε - δ) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 - s) * δ) (-δ) t := by
        simpa using ((hasDerivAt_id t).const_sub 2).mul_const δ
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - 1) * ε) ε t := by
        simpa using ((hasDerivAt_id t).sub_const 1).mul_const ε
      convert h1.add h2 using 1; ring
    have h3 := (hlin.ofReal_comp.mul_const (Complex.exp (-(Complex.I * (θ : ℂ))))).const_add (1 : ℂ)
    exact h3.deriv
  have hnorm_le : ‖∫ t in (1 : ℝ)..2, deriv p2 t * (g (p2 t) / (p2 t) ^ (n + 1))‖ ≤
      ∫ t in (1 : ℝ)..2, ‖deriv p2 t * (g (p2 t) / (p2 t) ^ (n + 1))‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  refine le_trans hnorm_le (le_of_eq ?_)
  set Fneg : ℝ → ℝ := fun s ↦
    ‖g (1 + (s : ℂ) * Complex.exp (Complex.I * (((-1 : ℝ) * θ : ℝ) : ℂ)))‖ /
      ‖1 + (s : ℂ) * Complex.exp (Complex.I * (((-1 : ℝ) * θ : ℝ) : ℂ))‖ ^ (n + 1)
  have hsimpl : ∀ t : ℝ,
      ‖deriv p2 t * (g (p2 t) / (p2 t) ^ (n + 1))‖ =
      (δ - ε) * Fneg ((ε - δ) * t + (2 * δ - ε)) := by
    intro t
    rw [hd_p2 t, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_exp_neg_I_mul_ofReal, mul_one, abs_of_neg (by linarith : ε - δ < 0)]
    have heq_p2 : p2 t = 1 + ((((ε - δ) * t + (2 * δ - ε) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((-1 : ℝ) * θ : ℝ) : ℂ))) := by
      simp only [p2]
      congr 1; congr 1
      · exact_mod_cast (show (2 - t) * δ + (t - 1) * ε = (ε - δ) * t + (2 * δ - ε) by ring)
      · congr 1; push_cast; ring
    rw [heq_p2]; simp only [Fneg]; ring
  simp_rw [hsimpl, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_add Fneg (a := (1 : ℝ)) (b := 2)
    (c := ε - δ) (d := 2 * δ - ε) (by linarith : ε - δ ≠ 0)
  have h1 : (ε - δ) * 1 + (2 * δ - ε) = δ := by ring
  have h2 : (ε - δ) * 2 + (2 * δ - ε) = ε := by ring
  rw [h1, h2, intervalIntegral.integral_symm ε δ] at hcomp
  rw [hcomp, smul_eq_mul]
  have hne : ε - δ ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma piece4_bound {r₁ α₀ δ ε θ : ℝ} {n : ℕ} {g : ℂ → ℂ} (hε_lt_δ : ε < δ) :
    ‖∫ t in (3 : ℝ)..4,
      deriv (keyholeContour r₁ α₀ δ ε θ) t *
        (g (keyholeContour r₁ α₀ δ ε θ t) / (keyholeContour r₁ α₀ δ ε θ t) ^ (n + 1))‖ ≤
    ∫ s in ε..δ,
      ‖g (1 + (s : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * θ : ℝ) : ℂ)))‖ /
        ‖1 + (s : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * θ : ℝ) : ℂ))‖ ^ (n + 1) := by
  set γ := keyholeContour r₁ α₀ δ ε θ
  let p4 : ℝ → ℂ := fun t ↦
    1 + (((4 - t) * ε + (t - 3) * δ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hcongr : ∫ t in (3 : ℝ)..4, deriv γ t * (g (γ t) / (γ t) ^ (n + 1)) =
      ∫ t in (3 : ℝ)..4, deriv p4 t * (g (p4 t) / (p4 t) ^ (n + 1)) := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le (by norm_num : (3 : ℝ) ≤ 4)]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (4 : ℝ))] with t hne ht
    have ht_lt : t < 4 := lt_of_le_of_ne ht.2 hne
    have hnhds : γ =ᶠ[𝓝 t] p4 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht_lt] with s hs
      exact keyholeContour_seg4 hs.1
    rw [hnhds.eq_of_nhds, hnhds.deriv_eq]
  rw [hcongr]
  have hd_p4 : ∀ t : ℝ, deriv p4 t = ((δ - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ (4 - s) * ε + (s - 3) * δ) (δ - ε) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (4 - s) * ε) (-ε) t := by
        simpa using ((hasDerivAt_id t).const_sub 4).mul_const ε
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - 3) * δ) δ t := by
        simpa using ((hasDerivAt_id t).sub_const 3).mul_const δ
      convert h1.add h2 using 1; ring
    exact ((hlin.ofReal_comp.mul_const (Complex.exp (Complex.I * (θ : ℂ)))).const_add (1 : ℂ)).deriv
  have hnorm_le : ‖∫ t in (3 : ℝ)..4, deriv p4 t * (g (p4 t) / (p4 t) ^ (n + 1))‖ ≤
      ∫ t in (3 : ℝ)..4, ‖deriv p4 t * (g (p4 t) / (p4 t) ^ (n + 1))‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  refine le_trans hnorm_le (le_of_eq ?_)
  set Fpos : ℝ → ℝ := fun s ↦
    ‖g (1 + (s : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * θ : ℝ) : ℂ)))‖ /
      ‖1 + (s : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * θ : ℝ) : ℂ))‖ ^ (n + 1)
  have hsimpl : ∀ t : ℝ,
      ‖deriv p4 t * (g (p4 t) / (p4 t) ^ (n + 1))‖ =
      (δ - ε) * Fpos ((δ - ε) * t + (4 * ε - 3 * δ)) := by
    intro t
    rw [hd_p4 t, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one, abs_of_pos (by linarith : 0 < δ - ε)]
    have heq_p4 : p4 t = 1 + ((((δ - ε) * t + (4 * ε - 3 * δ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((1 : ℝ) * θ : ℝ) : ℂ))) := by
      simp only [p4]
      congr 1; congr 1
      · exact_mod_cast (show (4 - t) * ε + (t - 3) * δ = (δ - ε) * t + (4 * ε - 3 * δ) by ring)
      · simp
    rw [heq_p4]
  simp_rw [hsimpl, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_add Fpos (a := (3 : ℝ)) (b := 4)
    (c := δ - ε) (d := 4 * ε - 3 * δ) (by linarith : δ - ε ≠ 0)
  have h1 : (δ - ε) * 3 + (4 * ε - 3 * δ) = ε := by ring
  have h2 : (δ - ε) * 4 + (4 * ε - 3 * δ) = δ := by ring
  rw [h1, h2] at hcomp
  rw [hcomp, smul_eq_mul]
  have hne : δ - ε ≠ 0 := by linarith
  field_simp [hne]

/-- Little-`o` singularity-analysis transfer theorem (Flajolet–Sedgewick, Theorem VI.3) on
`deltaDomain 1 R φ`: if `g` is holomorphic on `deltaDomain 1 R φ` and `g(z) = o((1 - z)^ν)` as
`z → 1` within `deltaDomain 1 R φ`, then `[z^n] g(z) = o(n^(-ν - 1))`. -/
public theorem transfer_isLittleO {R φ : ℝ} (hR : 1 < R) (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2)
    (ν : ℂ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (deltaDomain 1 R φ))
    (ho : g =o[𝓝[deltaDomain 1 R φ] 1] (fun z : ℂ ↦ (1 - z) ^ ν)) :
    (fun n : ℕ ↦ taylorCoeff g n) =o[atTop] (fun n : ℕ ↦ (n : ℂ) ^ (-ν - 1)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Step 1: Fix geometry parameters θ, δ, r₁, α₀ independent of n and c.
  set θ : ℝ := (φ + Real.pi / 2) / 2
  have hθφ : φ < θ := by change φ < (φ + Real.pi / 2) / 2; linarith
  have hθ : θ < Real.pi / 2 := by change (φ + Real.pi / 2) / 2 < Real.pi / 2; linarith
  have hθ0 : 0 < θ := lt_trans hφ0 hθφ
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  set δ : ℝ := min ((R - 1) / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδR : 1 + δ < R := by linarith [min_le_left ((R - 1) / 2) (1 / 2)]
  set z₀ : ℂ := 1 + (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set r₁ : ℝ := ‖z₀‖
  set α₀ : ℝ := z₀.arg
  have hz₀_re : z₀.re = 1 + δ * Real.cos θ := by
    simp only [z₀, Complex.add_re, Complex.one_re, ofReal_mul_exp_I_re]
  have hz₀_im : z₀.im = δ * Real.sin θ := by
    simp only [z₀, Complex.add_im, Complex.one_im, zero_add, ofReal_mul_exp_I_im]
  have hr₁_gt : 1 < r₁ := by
    have h1 := norm_one_add_mul_exp_ge (le_of_lt hδ) (le_of_lt hcosθ)
    have : 1 < 1 + δ * Real.cos θ := by nlinarith
    exact lt_of_lt_of_le this h1
  have hr₁_lt : r₁ < R := by
    calc ‖z₀‖ ≤ ‖(1 : ℂ)‖ + ‖(δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := norm_add_le _ _
      _ = 1 + δ := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
            Complex.norm_exp_I_mul_ofReal, mul_one]
      _ < R := hδR
  have hα₀_pair := arg_pos_and_lt_pi_div_two (z := z₀) (by rw [hz₀_re]; nlinarith)
    (by rw [hz₀_im]; positivity)
  have hα₀0 : 0 < α₀ := hα₀_pair.1
  have hα₀ : α₀ < Real.pi / 2 := hα₀_pair.2
  have hpt : (r₁ : ℂ) * Complex.exp (Complex.I * (α₀ : ℂ)) = z₀ := by
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z₀
  -- Step 2: Obtain ray-integral constant and compact-set bound.
  set C_im : ℝ := Real.exp (Real.pi * |ν.im|)
  have hC_im : 0 < C_im := Real.exp_pos _
  obtain ⟨K_ray, hK_nonneg, hK_ray⟩ := ray_integral_bound ν.re hcosθ hδ
  set denom : ℝ := (2 * Real.pi)⁻¹ * (4 * Real.exp 2 * 2 * Real.pi + 2 * K_ray) * C_im
  have hdenom_pos : 0 < denom := by
    have h1 : 0 < 4 * Real.exp 2 * 2 * Real.pi + 2 * K_ray := by positivity
    positivity
  set c' : ℝ := c / (2 * denom)
  have hc' : 0 < c' := by positivity
  have ho_c' := (Asymptotics.isLittleO_iff.mp ho) hc'
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ho_c'
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := ho_c'
  set η : ℝ := min δ (η₀ / 2)
  have hη_pos : 0 < η := lt_min hδ (by linarith)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_lt_η₀ : η < η₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let S_comp : Set ℂ :=
    (fun α : ℝ ↦ (r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) '' Set.Icc α₀ (2 * Real.pi - α₀) ∪
    (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) '' Set.Icc η δ ∪
    (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) '' Set.Icc η δ
  have hS_compact : IsCompact S_comp := by
    refine IsCompact.union (IsCompact.union ?_ ?_) ?_
    · exact isCompact_Icc.image (by fun_prop)
    · exact isCompact_Icc.image (by fun_prop)
    · exact isCompact_Icc.image (by fun_prop)
  have hS_sub : S_comp ⊆ deltaDomain 1 R φ := by
    rintro z ((⟨α, hα, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · have h2pi_pos : 0 < 2 * Real.pi - 2 * α₀ := by linarith
      set t := (α - α₀) / (2 * Real.pi - 2 * α₀)
      have ht0 : 0 ≤ t := div_nonneg (by linarith [hα.1]) (le_of_lt h2pi_pos)
      have ht1 : t ≤ 1 := (div_le_one h2pi_pos).mpr (by linarith [hα.2])
      have hmem := keyholeContour_mem_deltaDomain hφ0 hφ hθφ hθ hδ hδR hη_pos hη_le_δ
        hr₁_gt hr₁_lt hα₀0 hα₀ hpt (t := t)
        (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]; exact ⟨ht0, by linarith⟩)
      have heq : keyholeContour r₁ α₀ δ η θ t = (r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
        rw [keyholeContour_seg1 ht1]
        have ht_eq : α₀ + (2 * Real.pi - 2 * α₀) * t = α := by
          simp only [t]
          rw [mul_div_cancel₀ _ (ne_of_gt h2pi_pos)]
          ring
        rw [ht_eq]
      simpa only [← heq] using hmem
    · have hcosθ_lt : Real.cos θ < Real.cos φ :=
        Real.strictAntiOn_cos ⟨le_of_lt hφ0, by linarith⟩ ⟨by linarith, by linarith⟩ hθφ
      have hs_pos : 0 < s := lt_of_lt_of_le hη_pos hs.1
      rw [mem_deltaDomain_iff]
      refine ⟨?_, ?_⟩
      · calc ‖(1 : ℂ) + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := norm_add_le _ _
          _ = 1 + s := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
                Complex.norm_exp_I_mul_ofReal, mul_one]
          _ ≤ 1 + δ := by linarith [hs.2]
          _ < R * ‖(1 : ℂ)‖ := by simpa using hδR
      · simp only [div_one, add_sub_cancel_left]
        rw [ofReal_mul_exp_I_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
          Complex.norm_exp_I_mul_ofReal, mul_one]
        nlinarith
    · have hcosθ_lt : Real.cos θ < Real.cos φ :=
        Real.strictAntiOn_cos ⟨le_of_lt hφ0, by linarith⟩ ⟨by linarith, by linarith⟩ hθφ
      have hs_pos : 0 < s := lt_of_lt_of_le hη_pos hs.1
      rw [mem_deltaDomain_iff]
      refine ⟨?_, ?_⟩
      · calc ‖(1 : ℂ) + (s : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))‖
            ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))‖ := norm_add_le _ _
          _ = 1 + s := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
                norm_exp_neg_I_mul_ofReal, mul_one]
          _ ≤ 1 + δ := by linarith [hs.2]
          _ < R * ‖(1 : ℂ)‖ := by simpa using hδR
      · simp only [div_one, add_sub_cancel_left]
        rw [ofReal_mul_exp_neg_I_re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hs_pos, norm_exp_neg_I_mul_ofReal, mul_one]
        nlinarith
  obtain ⟨M, hM⟩ := hS_compact.exists_bound_of_continuousOn (hg.continuousOn.mono hS_sub)
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set q : ℝ := min r₁ (1 + η * Real.cos θ)
  have hq_gt : 1 < q := lt_min hr₁_gt (by nlinarith)
  have hexp_decay : Tendsto (fun n : ℕ ↦ (q ^ n)⁻¹ / (n : ℝ) ^ (-ν.re - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (ν.re + 1) / q ^ x) atTop (𝓝 0) := by
      have hlog : 0 < Real.log q := Real.log_pos hq_gt
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν.re + 1) (Real.log q) hlog
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hq_gt), div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply, Real.rpow_natCast]
    rw [show -ν.re - 1 = -(ν.re + 1) by ring, Real.rpow_neg (le_of_lt hn_pos),
      div_inv_eq_mul, inv_mul_eq_div]
  have htail_small : ∀ᶠ n : ℕ in atTop,
      (2 * Real.pi)⁻¹ * M₀ * (r₁ * (2 * Real.pi) + 2 * δ) * (q ^ n)⁻¹ ≤
        (c / 2) * (n : ℝ) ^ (-ν.re - 1) := by
    set A : ℝ := (2 * Real.pi)⁻¹ * M₀ * (r₁ * (2 * Real.pi) + 2 * δ)
    have hA_pos : 0 < A := by positivity
    have hev := (Metric.tendsto_atTop.mp hexp_decay) ((c / 2) / A) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hev
    filter_upwards [eventually_ge_atTop (max 1 N₁)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : 0 < (n : ℝ) ^ (-ν.re - 1) := Real.rpow_pos_of_pos hn_pos _
    have hd := hN₁ n hnN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hmul : A * ((q ^ n)⁻¹ / (n : ℝ) ^ (-ν.re - 1)) ≤ c / 2 := by
      have := (lt_div_iff₀' hA_pos).mp hd
      linarith
    have hmul' : A * (q ^ n)⁻¹ / (n : ℝ) ^ (-ν.re - 1) ≤ c / 2 := by
      rw [mul_div_assoc]; exact hmul
    exact (div_le_iff₀ hrpow_pos).mp hmul'
  have hsmall_pow : ∀ n : ℕ, 2 ≤ n → ((1 - (n : ℝ)⁻¹) ^ (n + 1))⁻¹ ≤ 4 * Real.exp 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hinv_eq : (1 - (n : ℝ)⁻¹)⁻¹ = 1 + ((n : ℝ) - 1)⁻¹ := by
      have hnm1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hnm1_pos
      field_simp [ne_of_gt hn_pos, hnm1]
      ring
    rw [← inv_pow, hinv_eq]
    have hstep : (1 + ((n : ℝ) - 1)⁻¹) ^ (n + 1) ≤ Real.exp (((n : ℝ) + 1) * ((n : ℝ) - 1)⁻¹) := by
      calc (1 + ((n : ℝ) - 1)⁻¹) ^ (n + 1)
          ≤ (Real.exp (((n : ℝ) - 1)⁻¹)) ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (((n : ℝ) - 1)⁻¹)]) _
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * ((n : ℝ) - 1)⁻¹) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (((n : ℝ) + 1) * ((n : ℝ) - 1)⁻¹) := by push_cast; rfl
    have hfrac : ((n : ℝ) + 1) * ((n : ℝ) - 1)⁻¹ ≤ 3 := by
      rw [mul_inv_le_iff₀ hnm1_pos]
      linarith
    calc (1 + ((n : ℝ) - 1)⁻¹) ^ (n + 1)
        ≤ Real.exp 3 := le_trans hstep (Real.exp_le_exp.mpr hfrac)
      _ = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      _ ≤ 4 * Real.exp 2 := by
          gcongr
          exact exp_one_le_four
  -- Step 3: Apply Cauchy's homology integral formula on `keyholeContour` for large `n`.
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt η⁻¹
  filter_upwards [hK_ray, htail_small, eventually_ge_atTop (max 3 (max N₂ 1))] with
    n hK_n htail_n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set ε : ℝ := (n : ℝ)⁻¹
  have hε0 : 0 < ε := inv_pos.mpr hn_pos
  have hε_lt_η : ε < η := by
    rw [inv_lt_comm₀ hn_pos hη_pos]
    have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₂
    linarith
  have hε_le_δ : ε ≤ δ := le_trans (le_of_lt hε_lt_η) hη_le_δ
  have hε1 : ε < 1 / 2 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    rw [inv_lt_comm₀ hn_pos (by norm_num)]
    linarith
  set γ := keyholeContour r₁ α₀ δ ε θ
  have hγC1 : TauCeti.IsPiecewiseC1On γ 0 4 := keyholeContour_isPiecewiseC1On hpt
  have hγ_closed : γ 0 = γ 4 := keyholeContour_closed hpt
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 4, γ t ∈ deltaDomain 1 R φ :=
    fun t ht ↦ keyholeContour_mem_deltaDomain hφ0 hφ hθφ hθ hδ hδR hε0 hε_le_δ
      hr₁_gt hr₁_lt hα₀0 hα₀ hpt ht
  have hγ_ne : ∀ t ∈ Set.uIcc (0 : ℝ) 4, γ t ≠ 0 :=
    fun _ _ ↦ keyholeContour_ne_zero (by linarith) hδ hε0 hε1 hε_le_δ hθ0 hθ
  have hγ_null : TauCeti.Contour.IsNullHomologous γ 0 4 (deltaDomain 1 R φ) :=
    TauCeti.Contour.isNullHomologous_of_starConvex
      (starConvex_zero_deltaDomain_one hφ0 hφ) hγC1 hγ_closed hγ_mem
  have hγ_wind : TauCeti.Contour.windingNumber γ 0 4 0 = 1 :=
    keyholeContour_windingNumber_zero (by linarith) hα₀0 hα₀ hδ hε0 hε1 hε_le_δ hθ0 hθ hpt
  have hcauchy := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_nullHomologous
    (isOpen_deltaDomain 1 R φ) hg hγC1 hγ_mem hγ_closed hγ_null hγ_ne n
  simp only [sub_zero, hγ_wind, mul_one, smul_eq_mul] at hcauchy
  have hcoeff_eq : taylorCoeff g n =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..4, deriv γ t * (g (γ t) / (γ t) ^ (n + 1)) := by
    rw [hcauchy, taylorCoeff]
    have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    field_simp [h2piI]
  have hcont_quot : ContinuousOn (fun t ↦ g (γ t) / (γ t) ^ (n + 1)) (Set.uIcc 0 4) := by
    refine ContinuousOn.div (hg.continuousOn.comp hγC1.continuousOn hγ_mem)
      (hγC1.continuousOn.pow _) (fun t ht ↦ pow_ne_zero _ (hγ_ne t ht))
  have hint_all : IntervalIntegrable
      (fun t ↦ deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) volume 0 4 :=
    hγC1.intervalIntegrable_deriv.mul_continuousOn hcont_quot
  have hsub04 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 4 → Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 4 := by
    intro a b ha hab hb
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    exact Set.Icc_subset_Icc ha hb
  have hsplit_int :
      ∫ t in (0 : ℝ)..4, deriv γ t * (g (γ t) / (γ t) ^ (n + 1)) =
      (∫ t in (0 : ℝ)..1, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
      (∫ t in (1 : ℝ)..2, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
      (∫ t in (2 : ℝ)..3, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
      (∫ t in (3 : ℝ)..4, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) := by
    have h01 := hint_all.mono_set (hsub04 0 1 (by norm_num) (by norm_num) (by norm_num))
    have h12 := hint_all.mono_set (hsub04 1 2 (by norm_num) (by norm_num) (by norm_num))
    have h23 := hint_all.mono_set (hsub04 2 3 (by norm_num) (by norm_num) (by norm_num))
    have h34 := hint_all.mono_set (hsub04 3 4 (by norm_num) (by norm_num) (by norm_num))
    rw [intervalIntegral.integral_add_adjacent_intervals h01 h12,
      intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
      intervalIntegral.integral_add_adjacent_intervals ((h01.trans h12).trans h23) h34]
  have hpiece1 :
      ‖∫ t in (0 : ℝ)..1, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))‖ ≤
        M₀ * (r₁ * (2 * Real.pi)) * (q ^ n)⁻¹ :=
    piece1_bound hr₁_gt hα₀0 hα₀ hM₀_pos hq_gt (min_le_left _ _) fun α hα ↦
      le_trans (hM _ (Or.inl (Or.inl ⟨α, hα, rfl⟩))) (le_max_left _ _)
  have hpiece3 :
      ‖∫ t in (2 : ℝ)..3, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))‖ ≤
        c' * C_im * (4 * Real.exp 2 * 2 * Real.pi) * (n : ℝ) ^ (-ν.re - 1) :=
    piece3_bound hθ0 hθ hc' hn2 (lt_trans hε_lt_η hη_lt_η₀) hε1 (hsmall_pow n hn2) hγ_mem hη₀
  have hpiece2 :
      ‖∫ t in (1 : ℝ)..2, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))‖ ≤
        c' * C_im * K_ray * (n : ℝ) ^ (-ν.re - 1) + δ * M₀ * (q ^ n)⁻¹ := by
    refine le_trans (piece2_bound (lt_of_lt_of_le hε_lt_η hη_le_δ)) ?_
    exact ray_segment_bound hφ0 hθφ hθ hδR hε0 hε_lt_η hη_le_δ hη_lt_η₀ hc' hM₀_pos
      hq_gt (min_le_right _ _) (Or.inr rfl) hg hη₀ (fun s hs ↦
        le_trans (hM _ (Or.inr ⟨s, hs, by
          dsimp only; congr 1; congr 1; congr 1; push_cast; ring⟩))
          (le_max_left _ _)) hK_n
  have hpiece4 :
      ‖∫ t in (3 : ℝ)..4, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))‖ ≤
        c' * C_im * K_ray * (n : ℝ) ^ (-ν.re - 1) + δ * M₀ * (q ^ n)⁻¹ := by
    refine le_trans (piece4_bound (lt_of_lt_of_le hε_lt_η hη_le_δ)) ?_
    exact ray_segment_bound hφ0 hθφ hθ hδR hε0 hε_lt_η hη_le_δ hη_lt_η₀ hc' hM₀_pos
      hq_gt (min_le_right _ _) (Or.inl rfl) hg hη₀ (fun s hs ↦
        le_trans (hM _ (Or.inl (Or.inr ⟨s, hs, by simp⟩))) (le_max_left _ _)) hK_n
  -- Combine all four pieces.
  have hnorm_npow : ‖(n : ℂ) ^ (-ν - 1)‖ = (n : ℝ) ^ (-ν.re - 1) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    simp
  rw [hnorm_npow, hcoeff_eq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
    hsplit_int]
  have hsum4 :
      ‖(∫ t in (0 : ℝ)..1, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
       (∫ t in (1 : ℝ)..2, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
       (∫ t in (2 : ℝ)..3, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
       (∫ t in (3 : ℝ)..4, deriv γ t * (g (γ t) / (γ t) ^ (n + 1)))‖ ≤
      (4 * Real.exp 2 * 2 * Real.pi + 2 * K_ray) * C_im * c' * (n : ℝ) ^ (-ν.re - 1) +
        M₀ * (r₁ * (2 * Real.pi) + 2 * δ) * (q ^ n)⁻¹ := by
    set I1 : ℂ := ∫ t in (0 : ℝ)..1, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))
    set I2 : ℂ := ∫ t in (1 : ℝ)..2, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))
    set I3 : ℂ := ∫ t in (2 : ℝ)..3, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))
    set I4 : ℂ := ∫ t in (3 : ℝ)..4, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))
    have h12 : ‖I1 + I2‖ ≤ ‖I1‖ + ‖I2‖ := norm_add_le I1 I2
    have h123 : ‖I1 + I2 + I3‖ ≤ ‖I1 + I2‖ + ‖I3‖ := norm_add_le (I1 + I2) I3
    have h1234 : ‖I1 + I2 + I3 + I4‖ ≤ ‖I1 + I2 + I3‖ + ‖I4‖ := norm_add_le (I1 + I2 + I3) I4
    linarith [h12, h123, h1234, hpiece1, hpiece2, hpiece3, hpiece4]
  have hc'_eval :
      (2 * Real.pi)⁻¹ * ((4 * Real.exp 2 * 2 * Real.pi + 2 * K_ray) * C_im * c') = c / 2 := by
    simp only [c', denom]
    field_simp [ne_of_gt hdenom_pos, Real.pi_ne_zero]
  calc (2 * Real.pi)⁻¹ *
        ‖(∫ t in (0 : ℝ)..1, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
         (∫ t in (1 : ℝ)..2, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
         (∫ t in (2 : ℝ)..3, deriv γ t * (g (γ t) / (γ t) ^ (n + 1))) +
         (∫ t in (3 : ℝ)..4, deriv γ t * (g (γ t) / (γ t) ^ (n + 1)))‖
      ≤ (2 * Real.pi)⁻¹ *
          ((4 * Real.exp 2 * 2 * Real.pi + 2 * K_ray) * C_im * c' * (n : ℝ) ^ (-ν.re - 1) +
            M₀ * (r₁ * (2 * Real.pi) + 2 * δ) * (q ^ n)⁻¹) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * ((4 * Real.exp 2 * 2 * Real.pi + 2 * K_ray) * C_im * c')) *
          (n : ℝ) ^ (-ν.re - 1) +
        (2 * Real.pi)⁻¹ * M₀ * (r₁ * (2 * Real.pi) + 2 * δ) * (q ^ n)⁻¹ := by ring
    _ = (c / 2) * (n : ℝ) ^ (-ν.re - 1) +
        (2 * Real.pi)⁻¹ * M₀ * (r₁ * (2 * Real.pi) + 2 * δ) * (q ^ n)⁻¹ := by rw [hc'_eval]
    _ ≤ (c / 2) * (n : ℝ) ^ (-ν.re - 1) + (c / 2) * (n : ℝ) ^ (-ν.re - 1) := by linarith
    _ = c * (n : ℝ) ^ (-ν.re - 1) := by ring

/-- **Theorem 1 (`thm:ApproxNewtonBinomial`)**: Flajolet–Sedgewick transfer theorem for algebraic /
power singularities (`main.tex:344-360`).

If `f : ℂ → ℂ` is holomorphic on an indented disc `deltaDomain ρ R φ` around `ρ ≠ 0` (`R > 1`,
`0 < φ < π / 2`), `ν ∈ ℂ \ ℕ₀`, `lam : ℂ`, and
`f(z) - lam * (1 - z / ρ)^ν = o((1 - z / ρ)^ν)` as `z → ρ` within `deltaDomain ρ R φ`, then
`[z^n] f(z) = (lam / Γ(-ν)) * n^(-ν - 1) * ρ^(-n) + o(n^(-ν - 1) * ρ^(-n))`. -/
public theorem thm_approxNewtonBinomial {ρ : ℂ} (hρ : ρ ≠ 0) {R φ : ℝ} (hR : 1 < R)
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) {ν : ℂ} (hν : ∀ m : ℕ, ν ≠ (m : ℂ)) (lam : ℂ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (deltaDomain ρ R φ))
    (hf_asymp : (fun z : ℂ ↦ f z - lam * (1 - z / ρ) ^ ν) =o[𝓝[deltaDomain ρ R φ] ρ]
      (fun z : ℂ ↦ (1 - z / ρ) ^ ν)) :
    (fun n : ℕ ↦ taylorCoeff f n -
      (lam / Complex.Gamma (-ν)) * (n : ℂ) ^ (-ν - 1) * (ρ ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (-ν - 1) * (ρ ^ n)⁻¹) := by
  let F : ℂ → ℂ := fun w ↦ f (ρ * w)
  let h : ℂ → ℂ := fun w ↦ (1 - w) ^ ν
  let g : ℂ → ℂ := fun w ↦ F w - lam * h w
  have hf_at0 : AnalyticAt ℂ f 0 :=
    hf.analyticAt ((isOpen_deltaDomain ρ R φ).mem_nhds
      (ball_subset_deltaDomain hρ hR hφ0 hφ (by simp [norm_pos_iff.mpr hρ])))
  have hF_diff : DifferentiableOn ℂ F (deltaDomain 1 R φ) := by
    intro w hw
    have hmul : DifferentiableAt ℂ (fun u ↦ ρ * u) w := differentiableAt_id.const_mul ρ
    have hmem : ρ * w ∈ deltaDomain ρ R φ := (mul_mem_deltaDomain_iff hρ).mpr hw
    have hf_at : DifferentiableAt ℂ f (ρ * w) :=
      hf.differentiableAt ((isOpen_deltaDomain ρ R φ).mem_nhds hmem)
    exact (hf_at.comp w hmul).differentiableWithinAt
  have hh_diff : DifferentiableOn ℂ h (deltaDomain 1 R φ) := by
    intro w hw
    have hslit : 1 - w ∈ Complex.slitPlane := by
      simpa [div_one] using one_sub_div_mem_slitPlane_of_mem_deltaDomain hφ0 hφ hw
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - u) w :=
      (differentiableAt_const 1).sub differentiableAt_id
    exact (h1.cpow_const hslit).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g (deltaDomain 1 R φ) :=
    hF_diff.sub (hh_diff.const_mul lam)
  have htend : Tendsto (fun w : ℂ ↦ ρ * w) (𝓝[deltaDomain 1 R φ] 1) (𝓝[deltaDomain ρ R φ] ρ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun w : ℂ ↦ ρ * w) 1 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (mul_mem_deltaDomain_iff hρ).mpr hw
  have hg_o : g =o[𝓝[deltaDomain 1 R φ] 1] h := by
    have hcomp := hf_asymp.comp_tendsto htend
    refine hcomp.congr (fun w ↦ ?_) (fun w ↦ ?_)
    · simp only [Function.comp_apply, g, F, h, mul_div_cancel_left₀ _ hρ]
    · simp only [Function.comp_apply, h, mul_div_cancel_left₀ _ hρ]
  have htr_g := transfer_isLittleO hR hφ0 hφ ν hg_diff hg_o
  have hmain := taylorCoeff_one_sub_cpow_isEquivalent hν
  have hmain_o :
      (fun n : ℕ ↦ taylorCoeff h n - (Complex.Gamma (-ν))⁻¹ * (n : ℂ) ^ (-ν - 1)) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (-ν - 1)) := by
    have h1 :
        (fun n : ℕ ↦ taylorCoeff h n - (Complex.Gamma (-ν))⁻¹ * (n : ℂ) ^ (-ν - 1)) =o[atTop]
        (fun n : ℕ ↦ (Complex.Gamma (-ν))⁻¹ * (n : ℂ) ^ (-ν - 1)) := hmain
    exact h1.of_const_mul_right
  have hmain_lam : (fun n : ℕ ↦ lam * taylorCoeff h n -
      (lam / Complex.Gamma (-ν)) * (n : ℂ) ^ (-ν - 1)) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (-ν - 1)) := by
    have h1 := hmain_o.const_mul_left lam
    refine h1.congr (fun n ↦ ?_) (fun _ ↦ rfl)
    ring
  have hF_at0 : AnalyticAt ℂ F 0 :=
    hF_diff.analyticAt ((isOpen_deltaDomain 1 R φ).mem_nhds
      (ball_subset_deltaDomain one_ne_zero hR hφ0 hφ (by simp)))
  have hh_at0 : AnalyticAt ℂ h 0 :=
    hh_diff.analyticAt ((isOpen_deltaDomain 1 R φ).mem_nhds
      (ball_subset_deltaDomain one_ne_zero hR hφ0 hφ (by simp)))
  have hF_o : (fun n : ℕ ↦ taylorCoeff F n -
      (lam / Complex.Gamma (-ν)) * (n : ℂ) ^ (-ν - 1)) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (-ν - 1)) := by
    have hadd := htr_g.add hmain_lam
    refine hadd.congr (fun n ↦ ?_) (fun _ ↦ rfl)
    have hsub := taylorCoeff_sub hF_at0 ((analyticAt_const (v := lam)).mul hh_at0) n
    change taylorCoeff g n = taylorCoeff F n - taylorCoeff (fun w ↦ lam * h w) n at hsub
    rw [taylorCoeff_const_mul] at hsub
    rw [hsub]; ring
  rw [Asymptotics.isLittleO_iff] at hF_o ⊢
  intro c hc
  filter_upwards [hF_o hc] with n hn
  have hρn : ρ ^ n ≠ 0 := pow_ne_zero n hρ
  have hρn_pos : 0 < ‖(ρ ^ n)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hρn)
  have hmul := mul_le_mul_of_nonneg_right hn (le_of_lt hρn_pos)
  have hF_eq : taylorCoeff F n = ρ ^ n * taylorCoeff f n := taylorCoeff_comp_mul hf_at0 ρ n
  have hlhs : (taylorCoeff F n - (lam / Complex.Gamma (-ν)) * (n : ℂ) ^ (-ν - 1)) * (ρ ^ n)⁻¹ =
      taylorCoeff f n - (lam / Complex.Gamma (-ν)) * (n : ℂ) ^ (-ν - 1) * (ρ ^ n)⁻¹ := by
    rw [hF_eq, sub_mul, mul_assoc, mul_comm (taylorCoeff f n), ← mul_assoc, mul_inv_cancel₀ hρn,
      one_mul]
  rw [← norm_mul, hlhs] at hmul
  simpa only [mul_assoc, norm_mul] using hmul

/-- Convenience corollary of Theorem 1 (`thm_approxNewtonBinomial`) for functions with an additive
constant `f(z) = c₀ + lam * (1 - z / ρ)^ν + o((1 - z / ρ)^ν)` and `lam ≠ 0`, yielding the direct
asymptotic equivalence `[z^n] f(z) ~ (lam / Γ(-ν)) * n^(-ν - 1) * ρ^(-n)`. -/
public theorem thm_approxNewtonBinomial_add_const_isEquivalent {ρ : ℂ} (hρ : ρ ≠ 0) {R φ : ℝ}
    (hR : 1 < R) (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) {ν : ℂ} (hν : ∀ m : ℕ, ν ≠ (m : ℂ))
    {lam : ℂ} (hlam : lam ≠ 0) (c₀ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (deltaDomain ρ R φ))
    (hf_asymp : (fun z : ℂ ↦ (f z - c₀) - lam * (1 - z / ρ) ^ ν) =o[𝓝[deltaDomain ρ R φ] ρ]
      (fun z : ℂ ↦ (1 - z / ρ) ^ ν)) :
    (fun n : ℕ ↦ taylorCoeff f n) ~[atTop]
      (fun n : ℕ ↦ (lam / Complex.Gamma (-ν)) * (n : ℂ) ^ (-ν - 1) * (ρ ^ n)⁻¹) := by
  have hneg : ∀ m : ℕ, -ν ≠ -(m : ℂ) := fun m hm ↦ hν m (neg_inj.mp hm)
  have hGne : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero hneg
  have hcoef_ne : lam / Complex.Gamma (-ν) ≠ 0 := div_ne_zero hlam hGne
  have hf_at0 : AnalyticAt ℂ f 0 :=
    hf.analyticAt ((isOpen_deltaDomain ρ R φ).mem_nhds
      (ball_subset_deltaDomain hρ hR hφ0 hφ (by simp [norm_pos_iff.mpr hρ])))
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ f z - c₀) (deltaDomain ρ R φ) :=
    hf.sub (differentiableOn_const c₀)
  have ho := thm_approxNewtonBinomial hρ hR hφ0 hφ hν lam hdiff hf_asymp
  have ho_eq : (fun n : ℕ ↦ taylorCoeff f n -
      (lam / Complex.Gamma (-ν)) * (n : ℂ) ^ (-ν - 1) * (ρ ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (-ν - 1) * (ρ ^ n)⁻¹) := by
    refine ho.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [taylorCoeff_sub_const hf_at0 c₀ hn]
  have hscale : (fun n : ℕ ↦ taylorCoeff f n -
      (lam / Complex.Gamma (-ν)) * (n : ℂ) ^ (-ν - 1) * (ρ ^ n)⁻¹) =o[atTop]
      (fun n : ℕ ↦ (lam / Complex.Gamma (-ν)) * ((n : ℂ) ^ (-ν - 1) * (ρ ^ n)⁻¹)) :=
    ho_eq.const_mul_right hcoef_ne
  exact hscale.congr_right fun n ↦ by ring

end Papers.arxiv_2103_13175
