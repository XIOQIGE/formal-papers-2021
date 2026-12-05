module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
public import TauCeti.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Matrix Logarithm, Duhamel Identities, and Trotter Right-ODE Calculus

This module establishes the analytic and differential calculus for the matrix logarithm on the
open unit ball around the identity, the Duhamel exponential-derivative identities in terms of
`oneSubExpNegDivSelf` and `adCLM`, and the exact right-factor ODE and second-order telescoping
bounds for the Lie–Trotter product formula `trotterStep`, supporting Lemma 2 and Proposition 1 of
Changhao Yi and Elizabeth Crosson, *Spectral Analysis of Product Formulas for Quantum Simulation*
(`arXiv:2102.12655`).

## Main results

* `exp_log_of_norm_sub_one_lt_one`, `log_exp_of_norm_lt_log_two`,
  `norm_log_le_of_norm_sub_one_lt_one`,
  `skewHermitian_log_of_unitary`, `contDiffAt_log_of_norm_sub_one_lt_one`: analytic inverse,
  norm, skew-Hermiticity, and smoothness properties of `NormedSpace.log` on `Matrix ι ι ℂ`.
* `adCLM`, `exp_conj_eq_exp_adCLM`, `exp_neg_mul_expFDeriv_eq_oneSubExpNegDivSelf`,
  `expFDeriv_mul_exp_neg_eq_oneSubExpNegDivSelf`, `oneSubExpNegDivSelf_ad_deriv_log`,
  `oneSubExpNegDivSelf_neg_ad_deriv_log`, `norm_oneSubExpNegDivSelf_sub_apply_le`:
  Duhamel and Baker–Campbell–Hausdorff differential identities for matrix logarithms.
* `trotterSuffix`, `hasDerivAt_trotterStep_right_ode`, `trotterRightGen_second_order_bound`,
  `norm_trotterStep_sub_one_le`: exact right-factor ODE and commutator-nested remainder bounds
  for `trotterStep H t`.
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ContDiff

section MatrixLogAndDuhamel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable local instance instL2OpNormedAlgebraReal :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private noncomputable local instance instL2OpNormedAlgebraRat :
    NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  TauCeti.normedAlgebraRatOfReal

private noncomputable local instance instL2OpEndNormedAlgebraRat :
    NormedAlgebra ℚ (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) :=
  TauCeti.normedAlgebraRatOfReal

omit [DecidableEq ι] in
/-- Conjugate transpose is a continuous `ℝ`-linear map on `Matrix ι ι ℂ` (with the `ℓ²` operator
norm). -/
noncomputable def conjTransposeCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := fun r A => by
       ext i j
       simp [Matrix.conjTranspose_apply, Complex.real_smul] } :
    Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap

omit [DecidableEq ι] in
theorem conjTransposeCLM_apply (A : Matrix ι ι ℂ) : conjTransposeCLM A = Aᴴ := by rfl

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_conjTranspose :
    Continuous (Matrix.conjTranspose : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
  continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))

private lemma analyticAt_exp_matrix (X : Matrix ι ι ℂ) :
    AnalyticAt ℂ (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) X := by
  refine NormedSpace.analyticAt_exp_of_mem_ball X ?_
  rw [NormedSpace.expSeries_radius_eq_top]
  exact Metric.mem_eball.mpr (edist_lt_top _ _)

/-- On the open unit ball `‖U - 1‖ < 1`, `NormedSpace.exp (NormedSpace.log U) = U`. -/
theorem exp_log_of_norm_sub_one_lt_one {U : Matrix ι ι ℂ} (hU : ‖U - 1‖ < 1) :
    NormedSpace.exp (NormedSpace.log U) = U := by
  by_cases hU1 : U = 1
  · subst hU1
    have hlog1 : NormedSpace.log (1 : Matrix ι ι ℂ) = 0 := by
      have h := NormedSpace.log_hasFPowerSeriesOnBall (𝕂 := ℂ) (A := Matrix ι ι ℂ)
      have h0 := h.coeff_zero 1
      have hseries0 : NormedSpace.logSeries ℂ (Matrix ι ι ℂ) 0 1 = 0 := by
        rw [NormedSpace.logSeries_apply]
        simp
      rw [← h0, hseries0]
    rw [hlog1, NormedSpace.exp_zero]
  · have hpos : 0 < ‖U - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hU1)
    set R : ℝ := 1 / ‖U - 1‖
    have hR1 : 1 < R := (one_lt_div hpos).mpr hU
    set γ : ℂ → Matrix ι ι ℂ := fun z => 1 + z • (U - 1)
    set g : ℂ → Matrix ι ι ℂ := fun z => NormedSpace.exp (NormedSpace.log (γ z)) - γ z
    have hγ_ana : ∀ z : ℂ, AnalyticAt ℂ γ z := fun z =>
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hlog_fps : HasFPowerSeriesOnBall (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (NormedSpace.logSeries ℂ (Matrix ι ι ℂ)) 1 1 :=
      NormedSpace.log_hasFPowerSeriesOnBall ℂ (Matrix ι ι ℂ)
    have hg_ana : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hγ_mem : γ z ∈ Metric.eball (1 : Matrix ι ι ℂ) 1 := by
        rw [Metric.mem_eball, edist_dist, dist_eq_norm]
        have hsub : γ z - 1 = z • (U - 1) := by simp [γ]
        rw [hsub, norm_smul]
        have hlt : ‖z‖ * ‖U - 1‖ < 1 := by
          have := (lt_div_iff₀ hpos).mp hz
          simpa [R] using this
        exact ENNReal.ofReal_lt_one.mpr hlt
      have hlog_at : AnalyticAt ℂ (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ) (γ z) :=
        hlog_fps.analyticAt_of_mem hγ_mem
      have hexp_at : AnalyticAt ℂ (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)
          (NormedSpace.log (γ z)) :=
        analyticAt_exp_matrix (NormedSpace.log (γ z))
      have hcomp1 : AnalyticAt ℂ (fun w => NormedSpace.log (γ w)) z :=
        hlog_at.comp (hγ_ana z)
      exact (hexp_at.comp (f := fun w => NormedSpace.log (γ w)) hcomp1).sub (hγ_ana z)
    have hg_ev0 : g =ᶠ[nhds (0 : ℂ)] 0 := by
      have hcont : ContinuousAt γ 0 := (hγ_ana 0).continuousAt
      have hγ0 : γ 0 = 1 := by simp [γ]
      have hev := NormedSpace.eventually_exp_log (A := Matrix ι ι ℂ)
      rw [← hγ0] at hev
      filter_upwards [hcont.preimage_mem_nhds hev] with z hz
      simp only [g, Pi.zero_apply, sub_eq_zero]
      exact hz
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
    have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      exact hR1
    have hconn : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
    have hzero := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn h0_mem hg_ev0 h1_mem
    simp only [g, γ, one_smul, add_sub_cancel, Pi.zero_apply, sub_eq_zero] at hzero
    exact hzero

/-- Norm bound `‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1`. -/
theorem norm_exp_sub_one_le (X : Matrix ι ι ℂ) :
    ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
  have h1 : NormedSpace.exp X - 1 =
      ∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • X) * X := by
    have h := TauCeti.exp_add_sub_exp_eq_integral (0 : Matrix ι ι ℂ) X
    simp only [zero_add, smul_zero, NormedSpace.exp_zero, Matrix.mul_one] at h
    exact h
  rw [h1]
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖NormedSpace.exp ((1 - t) • X) * X‖ ≤ Real.exp ((1 - t) * ‖X‖) * ‖X‖ := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc
      ‖NormedSpace.exp ((1 - t) • X) * X‖ ≤ ‖NormedSpace.exp ((1 - t) • X)‖ * ‖X‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ Real.exp ‖(1 - t) • X‖ * ‖X‖ :=
          mul_le_mul_of_nonneg_right
            (TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le (n := ι)) _) (norm_nonneg _)
      _ = Real.exp ((1 - t) * ‖X‖) * ‖X‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t]
  have hint :
      IntervalIntegrable (fun t : ℝ => Real.exp ((1 - t) * ‖X‖) * ‖X‖) MeasureTheory.volume 0 1 :=
    ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul continuous_const)).mul
      continuous_const).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hpt) hint
  have heval : ∫ t in (0 : ℝ)..1, Real.exp ((1 - t) * ‖X‖) * ‖X‖ = Real.exp ‖X‖ - 1 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => -Real.exp ((1 - u) * ‖X‖))
          (Real.exp ((1 - t) * ‖X‖) * ‖X‖) t := by
      intro t _
      have hlin : HasDerivAt (fun u : ℝ => (1 - u) * ‖X‖) (-‖X‖) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const ‖X‖
      have hexp := hlin.exp.neg
      convert hexp using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [sub_self, zero_mul, Real.exp_zero, sub_zero, one_mul] at hftc
    linarith
  exact hle.trans_eq heval

/-- On the ball `‖X‖ < Real.log 2`, `NormedSpace.log (NormedSpace.exp X) = X`. -/
theorem log_exp_of_norm_lt_log_two {X : Matrix ι ι ℂ} (hX : ‖X‖ < Real.log 2) :
    NormedSpace.log (NormedSpace.exp X) = X := by
  by_cases hX0 : X = 0
  · subst hX0
    rw [NormedSpace.exp_zero]
    have h := NormedSpace.log_hasFPowerSeriesOnBall (𝕂 := ℂ) (A := Matrix ι ι ℂ)
    have h0 := h.coeff_zero 1
    have hseries0 : NormedSpace.logSeries ℂ (Matrix ι ι ℂ) 0 1 = 0 := by
      rw [NormedSpace.logSeries_apply]; simp
    rw [← h0, hseries0]
  · have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    set R : ℝ := Real.log 2 / ‖X‖
    have hR1 : 1 < R := (one_lt_div hpos).mpr hX
    set γ : ℂ → Matrix ι ι ℂ := fun z => NormedSpace.exp (z • X)
    set g : ℂ → Matrix ι ι ℂ := fun z => NormedSpace.log (γ z) - z • X
    have hγ_ana : ∀ z : ℂ, AnalyticAt ℂ γ z := fun z =>
      (analyticAt_exp_matrix (z • X)).comp (f := fun w : ℂ => w • X)
        (analyticAt_id.smul analyticAt_const)
    have hlog_fps : HasFPowerSeriesOnBall (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (NormedSpace.logSeries ℂ (Matrix ι ι ℂ)) 1 1 :=
      NormedSpace.log_hasFPowerSeriesOnBall ℂ (Matrix ι ι ℂ)
    have hg_ana : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hzX : ‖z • X‖ < Real.log 2 := by
        rw [norm_smul]
        exact (lt_div_iff₀ hpos).mp hz
      have hγ_mem : γ z ∈ Metric.eball (1 : Matrix ι ι ℂ) 1 := by
        rw [Metric.mem_eball, edist_dist, dist_eq_norm]
        have hlt : ‖γ z - 1‖ < 1 := by
          calc
            ‖NormedSpace.exp (z • X) - 1‖ ≤ Real.exp ‖z • X‖ - 1 := norm_exp_sub_one_le _
            _ < Real.exp (Real.log 2) - 1 := sub_lt_sub_right (Real.exp_lt_exp.mpr hzX) 1
            _ = 1 := by rw [Real.exp_log (by norm_num)]; norm_num
        exact ENNReal.ofReal_lt_one.mpr hlt
      have hlog_at : AnalyticAt ℂ (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ) (γ z) :=
        hlog_fps.analyticAt_of_mem hγ_mem
      exact (hlog_at.comp (hγ_ana z)).sub (analyticAt_id.smul analyticAt_const)
    have hg_ev0 : g =ᶠ[nhds (0 : ℂ)] 0 := by
      have hcont : ContinuousAt (fun z : ℂ => z • X) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hev := NormedSpace.eventually_log_exp (A := Matrix ι ι ℂ)
      have h0 : (0 : ℂ) • X = 0 := zero_smul _ _
      rw [← h0] at hev
      filter_upwards [hcont.preimage_mem_nhds hev] with z hz
      simp only [g, γ, Pi.zero_apply, sub_eq_zero]
      exact hz
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
    have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      exact hR1
    have hzero := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected h0_mem hg_ev0 h1_mem
    simp only [g, γ, one_smul, Pi.zero_apply, sub_eq_zero] at hzero
    exact hzero

/-- Norm bound on the matrix logarithm: for `‖U - 1‖ < 1`,
`‖NormedSpace.log U‖ ≤ ‖U - 1‖ / (1 - ‖U - 1‖)`. -/
theorem norm_log_le_of_norm_sub_one_lt_one {U : Matrix ι ι ℂ} (hU : ‖U - 1‖ < 1) :
    ‖NormedSpace.log U‖ ≤ ‖U - 1‖ / (1 - ‖U - 1‖) := by
  have hfps : HasFPowerSeriesOnBall (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ)
      (NormedSpace.logSeries ℂ (Matrix ι ι ℂ)) 1 1 :=
    NormedSpace.log_hasFPowerSeriesOnBall ℂ (Matrix ι ι ℂ)
  have hmem : U - 1 ∈ Metric.eball (0 : Matrix ι ι ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr hU
  have hsum := hfps.hasSum hmem
  rw [add_sub_cancel] at hsum
  set r : ℝ := ‖U - 1‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := hU
  have hgeom : HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else r ^ n) (r / (1 - r)) := by
    have h1 := hasSum_geometric_of_lt_one hr0 hr1
    have h2 : HasSum (fun n : ℕ => r * r ^ n) (r * (1 - r)⁻¹) := h1.mul_left r
    have h3 : (fun n : ℕ => if n = 0 then (0 : ℝ) else r ^ n) =
        fun n : ℕ => match n with | 0 => 0 | k + 1 => r * r ^ k := by
      ext n
      cases n with
      | zero => rfl
      | succ k => simp [pow_succ']
    rw [h3, div_eq_mul_inv]
    exact (hasSum_nat_add_iff' 1).mp (by simpa using h2)
  have hterm : ∀ n : ℕ, ‖NormedSpace.logSeries ℂ (Matrix ι ι ℂ) n (fun _ => U - 1)‖ ≤
      if n = 0 then (0 : ℝ) else r ^ n := by
    intro n
    rw [NormedSpace.logSeries_apply]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, norm_smul, norm_div, norm_pow, norm_neg, norm_one,
        one_pow, Complex.norm_natCast]
      have hprod : ‖(List.ofFn (fun _ : Fin (k + 1) => U - 1)).prod‖ ≤ r ^ (k + 1) := by
        rw [List.ofFn_const, List.prod_replicate]
        exact norm_pow_le' (U - 1) (Nat.succ_pos k)
      have hinv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.succ_pos k
      calc
        1 / ((k + 1 : ℕ) : ℝ) * ‖(List.ofFn (fun _ : Fin (k + 1) => U - 1)).prod‖
            ≤ 1 * r ^ (k + 1) := mul_le_mul hinv hprod (norm_nonneg _) zero_le_one
        _ = r ^ (k + 1) := one_mul _
  have hnorm_le := norm_tsum_le_tsum_norm (hsum.summable.norm)
  rw [hsum.tsum_eq] at hnorm_le
  exact hnorm_le.trans (Summable.tsum_le_tsum hterm hsum.summable.norm hgeom.summable
    |>.trans_eq hgeom.tsum_eq)

/-- Conjugate-transpose commutes with `NormedSpace.log` on `‖U - 1‖ < 1`. -/
theorem log_conjTranspose_of_norm_sub_one_lt_one {U : Matrix ι ι ℂ} (hU : ‖U - 1‖ < 1) :
    (NormedSpace.log U)ᴴ = NormedSpace.log (Uᴴ) := by
  have hUstar : ‖Uᴴ - 1‖ < 1 := by
    have h1 : Uᴴ - 1 = (U - 1)ᴴ := by simp [Matrix.conjTranspose_sub]
    rwa [h1, Matrix.l2_opNorm_conjTranspose]
  have hfps : HasFPowerSeriesOnBall (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ)
      (NormedSpace.logSeries ℂ (Matrix ι ι ℂ)) 1 1 :=
    NormedSpace.log_hasFPowerSeriesOnBall ℂ (Matrix ι ι ℂ)
  have hmemU : U - 1 ∈ Metric.eball (0 : Matrix ι ι ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hU
  have hmemUs : Uᴴ - 1 ∈ Metric.eball (0 : Matrix ι ι ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hUstar
  have hsumU := hfps.hasSum hmemU
  have hsumUs := hfps.hasSum hmemUs
  rw [add_sub_cancel] at hsumU hsumUs
  have hmap := hsumU.map (conjTransposeCLM (ι := ι)) (conjTransposeCLM (ι := ι)).continuous
  have hterm : ∀ n : ℕ,
      conjTransposeCLM (NormedSpace.logSeries ℂ (Matrix ι ι ℂ) n (fun _ => U - 1)) =
        NormedSpace.logSeries ℂ (Matrix ι ι ℂ) n (fun _ => Uᴴ - 1) := by
    intro n
    rw [conjTransposeCLM_apply, NormedSpace.logSeries_apply, NormedSpace.logSeries_apply,
      List.ofFn_const, List.ofFn_const, List.prod_replicate, List.prod_replicate,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one]
    congr 1
    simp
  have hmap' : HasSum (fun n => NormedSpace.logSeries ℂ (Matrix ι ι ℂ) n (fun _ => Uᴴ - 1))
      (NormedSpace.log U)ᴴ := by
    have hfun : (⇑(conjTransposeCLM (ι := ι)) ∘
        fun n => NormedSpace.logSeries ℂ (Matrix ι ι ℂ) n (fun _ => U - 1)) =
        (fun n => NormedSpace.logSeries ℂ (Matrix ι ι ℂ) n (fun _ => Uᴴ - 1)) := funext hterm
    simpa only [hfun, conjTransposeCLM_apply] using hmap
  exact hmap'.unique hsumUs

/-- For a unitary matrix `U` with `‖U - 1‖ < 2 / 5`, `NormedSpace.log U` is skew-Hermitian. -/
theorem skewHermitian_log_of_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hnorm : ‖U - 1‖ < 2 / 5) :
    (NormedSpace.log U)ᴴ = -NormedSpace.log U := by
  have hlt1 : ‖U - 1‖ < 1 := by linarith
  have hlog_norm : ‖NormedSpace.log U‖ < Real.log 2 := by
    have h1 := norm_log_le_of_norm_sub_one_lt_one hlt1
    have h2 : ‖U - 1‖ / (1 - ‖U - 1‖) < 2 / 3 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h3 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  have hneg_norm : ‖-NormedSpace.log U‖ < Real.log 2 := by simpa [norm_neg] using hlog_norm
  have hexp_neg : NormedSpace.exp (-NormedSpace.log U) = Uᴴ := by
    have h1 : NormedSpace.exp (-NormedSpace.log U) * U = 1 := by
      calc
        NormedSpace.exp (-NormedSpace.log U) * U
            = NormedSpace.exp (-NormedSpace.log U) * NormedSpace.exp (NormedSpace.log U) := by
              rw [exp_log_of_norm_sub_one_lt_one hlt1]
        _ = NormedSpace.exp (-NormedSpace.log U + NormedSpace.log U) :=
              (NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _))).symm
        _ = 1 := by simp
    have hU_right : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    calc
      NormedSpace.exp (-NormedSpace.log U)
          = NormedSpace.exp (-NormedSpace.log U) * (U * Uᴴ) := by rw [hU_right, Matrix.mul_one]
      _ = (NormedSpace.exp (-NormedSpace.log U) * U) * Uᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = Uᴴ := by rw [h1, Matrix.one_mul]
  rw [log_conjTranspose_of_norm_sub_one_lt_one hlt1, ← hexp_neg,
    log_exp_of_norm_lt_log_two hneg_norm]

/-- `NormedSpace.log` is `C^k` over `ℝ` at every `U` with `‖U - 1‖ < 1`. -/
theorem contDiffAt_log_of_norm_sub_one_lt_one {U : Matrix ι ι ℂ} (hU : ‖U - 1‖ < 1) {k : ℕ∞ω} :
    ContDiffAt ℝ k (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ) U := by
  have hfps : HasFPowerSeriesOnBall (NormedSpace.log : Matrix ι ι ℂ → Matrix ι ι ℂ)
      (NormedSpace.logSeries ℂ (Matrix ι ι ℂ)) 1 1 :=
    NormedSpace.log_hasFPowerSeriesOnBall ℂ (Matrix ι ι ℂ)
  have hmem : U ∈ Metric.eball (1 : Matrix ι ι ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_lt_one.mpr hU
  exact (hfps.analyticAt_of_mem hmem).contDiffAt.restrict_scalars ℝ

omit [DecidableEq ι] in
/-- Adjoint action `ad_X(Y) = [X, Y] = X * Y - Y * X` as a continuous `ℝ`-linear map. -/
noncomputable def adCLM (X : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  ({ toFun := fun Y => comm X Y
     map_add' := fun Y Z => comm_add_right X Y Z
     map_smul' := fun r Y => by
       change comm X (r • Y) = r • comm X Y
       rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r Y, comm_smul_right,
         RCLike.real_smul_eq_coe_smul (K := ℂ)] } :
    Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap

omit [DecidableEq ι] in
theorem adCLM_apply (X Y : Matrix ι ι ℂ) : adCLM X Y = comm X Y := by rfl

theorem norm_adCLM_le (X : Matrix ι ι ℂ) : ‖adCLM X‖ ≤ 2 * ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  rw [adCLM_apply, comm_eq]
  calc
    ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = 2 * ‖X‖ * ‖Y‖ := by ring

/-- Left/right conjugation identity: `exp(t • X) * Y * exp((-t) • X) = exp(t • ad_X)(Y)`. -/
theorem exp_conj_eq_exp_adCLM (X Y : Matrix ι ι ℂ) (t : ℝ) :
    NormedSpace.exp (t • X) * Y * NormedSpace.exp ((-t) • X) =
      NormedSpace.exp (t • adCLM X) Y := by
  let M : ℝ → (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) := fun _ => adCLM X
  let w₁ : ℝ → Matrix ι ι ℂ := fun u =>
    NormedSpace.exp (u • X) * Y * NormedSpace.exp ((-u) • X)
  let w₂ : ℝ → Matrix ι ι ℂ := fun u => NormedSpace.exp (u • adCLM X) Y
  have hexp_d : ∀ (A : Matrix ι ι ℂ) (u : ℝ),
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (A * NormedSpace.exp (u • A)) u := by
    intro A u
    have hfn :
        (fun s : ℝ => NormedSpace.exp (s • A)) = TauCeti.dysonSeriesLeft (fun _ : ℝ => A) := by
      ext s i j
      exact congrFun (congrFun (TauCeti.dysonSeriesLeft_const A s).symm i) j
    rw [hfn]
    simpa [TauCeti.dysonSeriesLeft_const] using
      TauCeti.hasDerivAt_dysonSeriesLeft (p := fun _ : ℝ => A) continuous_const u
  have hexp_d_right : ∀ (A : Matrix ι ι ℂ) (u : ℝ),
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (NormedSpace.exp (u • A) * A) u := by
    intro A u
    have hcomm : Commute A (NormedSpace.exp (u • A)) :=
      (Commute.smul_right (Commute.refl A) u).exp_right
    rw [← hcomm.eq]
    exact hexp_d A u
  have hw₁ : ∀ u : ℝ, HasDerivAt w₁ (M u (w₁ u)) u := by
    intro u
    have h1 := (hexp_d X u).mul_const Y
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • X))
        (NormedSpace.exp ((-u) • X) * (-X)) u := by
      have hneg := hexp_d_right (-X) u
      convert hneg using 1 <;> [ext s; skip]
      · simp [neg_smul, smul_neg]
      · simp [neg_smul, smul_neg]
    have hd := h1.mul h2
    convert hd using 1
    simp only [M, w₁, adCLM_apply, comm_eq, mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  have hw₂ : ∀ u : ℝ, HasDerivAt w₂ (M u (w₂ u)) u := by
    intro u
    have hfn : w₂ = fun s => TauCeti.dysonSeriesLeft M s Y := by
      ext s i j
      have hconst : TauCeti.dysonSeriesLeft M s = NormedSpace.exp (s • adCLM X) :=
        TauCeti.dysonSeriesLeft_const (adCLM X) s
      simp [w₂, hconst]
    rw [hfn]
    exact TauCeti.hasDerivAt_dysonSeriesLeft_apply continuous_const Y u
  have h1 := TauCeti.eq_dysonSeriesLeft_apply (M := M) continuous_const hw₁ t
  have h2 := TauCeti.eq_dysonSeriesLeft_apply (M := M) continuous_const hw₂ t
  have h0 : w₁ 0 = w₂ 0 := by simp [w₁, w₂]
  change w₁ t = w₂ t
  rw [h1, h2, h0]

/-- Duhamel right-factor formula for the matrix exponential derivative:
`exp(-X) * (expFDeriv ℝ X Y) = oneSubExpNegDivSelf ℝ (adCLM X) Y`. -/
theorem exp_neg_mul_expFDeriv_eq_oneSubExpNegDivSelf (X Y : Matrix ι ι ℂ) :
    NormedSpace.exp (-X) * TauCeti.expFDeriv ℝ X Y =
      oneSubExpNegDivSelf ℝ (adCLM X) Y := by
  rw [TauCeti.expFDeriv_apply_eq_integral, oneSubExpNegDivSelf_eq_integral_exp]
  let mulL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ({ toFun := fun Z => NormedSpace.exp (-X) * Z
       map_add' := fun A B => mul_add _ A B
       map_smul' := fun r A => by
         change NormedSpace.exp (-X) * (r • A) = r • (NormedSpace.exp (-X) * A)
         rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A, Matrix.mul_smul,
           RCLike.real_smul_eq_coe_smul (K := ℂ)] } :
      Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
  have hint1 := TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul X Y X
  have hlhs : NormedSpace.exp (-X) *
      (∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • X) * Y * NormedSpace.exp (t • X)) =
      ∫ t in (0 : ℝ)..1, NormedSpace.exp ((-t) • X) * Y * NormedSpace.exp (t • X) := by
    have hcomm := mulL.intervalIntegral_comp_comm hint1
    change mulL (∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • X) * Y * NormedSpace.exp (t • X)) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change NormedSpace.exp (-X) * (NormedSpace.exp ((1 - t) • X) * Y * NormedSpace.exp (t • X)) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hadd : NormedSpace.exp (-X) * NormedSpace.exp ((1 - t) • X) =
        NormedSpace.exp ((-t) • X) := by
      have hcommX : Commute (-X) ((1 - t) • X) :=
        Commute.smul_right (Commute.neg_left (Commute.refl X)) (1 - t)
      rw [← NormedSpace.exp_add_of_commute hcommX]
      congr 1
      have : -X + (1 - t) • X = ((-1 : ℝ) + (1 - t)) • X := by
        rw [add_smul, neg_one_smul]
      rw [this]
      congr 1; ring
    rw [hadd]
  have hrhs : oneSubExpNegDivSelf ℝ (adCLM X) Y =
      ∫ t in (0 : ℝ)..1, NormedSpace.exp (t • (-adCLM X)) Y := by
    rw [oneSubExpNegDivSelf_eq_integral_exp]
    let evY : (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) →L[ℝ] Matrix ι ι ℂ :=
      ContinuousLinearMap.apply ℝ (Matrix ι ι ℂ) Y
    have hint2 : IntervalIntegrable
        (fun t : ℝ => NormedSpace.exp (t • (-adCLM X))) MeasureTheory.volume 0 1 :=
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).intervalIntegrable 0 1
    exact (evY.intervalIntegral_comp_comm hint2).symm
  rw [hlhs, ← oneSubExpNegDivSelf_eq_integral_exp, hrhs]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 := exp_conj_eq_exp_adCLM X Y (-t)
  have h2 : (-t) • adCLM X = t • (-adCLM X) := by rw [neg_smul, smul_neg]
  simpa [h2] using h1

/-- Duhamel left-factor formula for the matrix exponential derivative:
`(expFDeriv ℝ X Y) * exp(-X) = oneSubExpNegDivSelf ℝ (-adCLM X) Y`. -/
theorem expFDeriv_mul_exp_neg_eq_oneSubExpNegDivSelf (X Y : Matrix ι ι ℂ) :
    TauCeti.expFDeriv ℝ X Y * NormedSpace.exp (-X) =
      oneSubExpNegDivSelf ℝ (-adCLM X) Y := by
  rw [TauCeti.expFDeriv_apply_eq_integral]
  let mulR : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ({ toFun := fun Z => Z * NormedSpace.exp (-X)
       map_add' := fun A B => add_mul A B _
       map_smul' := fun r A => by
         change (r • A) * NormedSpace.exp (-X) = r • (A * NormedSpace.exp (-X))
         rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A, Matrix.smul_mul,
           RCLike.real_smul_eq_coe_smul (K := ℂ)] } :
      Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
  have hint1 := TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul X Y X
  have hlhs : (∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • X) * Y * NormedSpace.exp (t • X)) *
      NormedSpace.exp (-X) =
      ∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • X) * Y * NormedSpace.exp (-(1 - t) • X) := by
    have hcomm := mulR.intervalIntegral_comp_comm hint1
    change mulR (∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • X) * Y * NormedSpace.exp (t • X)) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change (NormedSpace.exp ((1 - t) • X) * Y * NormedSpace.exp (t • X)) * NormedSpace.exp (-X) = _
    rw [Matrix.mul_assoc]
    have hadd : NormedSpace.exp (t • X) * NormedSpace.exp (-X) =
        NormedSpace.exp (-(1 - t) • X) := by
      have hcommX : Commute (t • X) (-X) :=
        Commute.neg_right (Commute.smul_left (Commute.refl X) t)
      rw [← NormedSpace.exp_add_of_commute hcommX]
      congr 1
      have : t • X + -X = -(1 - t) • X := by
        rw [← neg_one_smul ℝ X, ← add_smul]
        congr 1; ring
      exact this
    rw [hadd]
  have hsub : (∫ t in (0 : ℝ)..1,
      NormedSpace.exp ((1 - t) • X) * Y * NormedSpace.exp (-(1 - t) • X)) =
      ∫ u in (0 : ℝ)..1, NormedSpace.exp (u • X) * Y * NormedSpace.exp ((-u) • X) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => NormedSpace.exp (u • X) * Y * NormedSpace.exp ((-u) • X)) (1 : ℝ)
      (a := 0) (b := 1)
    simpa [neg_smul] using h
  have hrhs : oneSubExpNegDivSelf ℝ (-adCLM X) Y =
      ∫ u in (0 : ℝ)..1, NormedSpace.exp (u • adCLM X) Y := by
    rw [oneSubExpNegDivSelf_eq_integral_exp, neg_neg]
    let evY : (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) →L[ℝ] Matrix ι ι ℂ :=
      ContinuousLinearMap.apply ℝ (Matrix ι ι ℂ) Y
    have hint2 : IntervalIntegrable
        (fun u : ℝ => NormedSpace.exp (u • adCLM X)) MeasureTheory.volume 0 1 :=
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).intervalIntegrable 0 1
    exact (evY.intervalIntegral_comp_comm hint2).symm
  rw [hlhs, hsub, hrhs]
  refine intervalIntegral.integral_congr fun u _ => exp_conj_eq_exp_adCLM X Y u

/-- Right-factor differential identity for `X(s) = log (U s)`:
`oneSubExpNegDivSelf ℝ (adCLM (X s)) X' = (U s)ᴴ * U'`. -/
theorem oneSubExpNegDivSelf_ad_deriv_log {U : ℝ → Matrix ι ι ℂ} {U' X' : Matrix ι ι ℂ} {s : ℝ}
    (hU_unit : U s ∈ Matrix.unitaryGroup ι ℂ) (hU_norm : ‖U s - 1‖ < 1)
    (hU' : HasDerivAt U U' s)
    (hX' : HasDerivAt (fun u => NormedSpace.log (U u)) X' s) :
    oneSubExpNegDivSelf ℝ (adCLM (NormedSpace.log (U s))) X' = (U s)ᴴ * U' := by
  have hexp_d : HasDerivAt (fun u => NormedSpace.exp (NormedSpace.log (U u)))
      (TauCeti.expFDeriv ℝ (NormedSpace.log (U s)) X') s :=
    (TauCeti.hasFDerivAt_exp (NormedSpace.log (U s))).comp_hasDerivAt s hX'
  have hev : (fun u => NormedSpace.exp (NormedSpace.log (U u))) =ᶠ[nhds s] U := by
    have hcont : ContinuousAt U s := hU'.continuousAt
    have hopen : IsOpen {A : Matrix ι ι ℂ | ‖A - 1‖ < 1} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hU_norm)] with u hu
    exact exp_log_of_norm_sub_one_lt_one hu
  have heq : TauCeti.expFDeriv ℝ (NormedSpace.log (U s)) X' = U' :=
    (hexp_d.congr_of_eventuallyEq hev.symm).unique hU'
  have hexp_neg : NormedSpace.exp (-NormedSpace.log (U s)) = (U s)ᴴ := by
    have h1 : NormedSpace.exp (-NormedSpace.log (U s)) * U s = 1 := by
      calc
        NormedSpace.exp (-NormedSpace.log (U s)) * U s
            = NormedSpace.exp (-NormedSpace.log (U s)) *
                NormedSpace.exp (NormedSpace.log (U s)) := by
              rw [exp_log_of_norm_sub_one_lt_one hU_norm]
        _ = NormedSpace.exp (-NormedSpace.log (U s) + NormedSpace.log (U s)) :=
              (NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _))).symm
        _ = 1 := by simp
    have hUr : U s * (U s)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_unit
    calc
      NormedSpace.exp (-NormedSpace.log (U s))
          = NormedSpace.exp (-NormedSpace.log (U s)) * (U s * (U s)ᴴ) := by rw [hUr, Matrix.mul_one]
      _ = (NormedSpace.exp (-NormedSpace.log (U s)) * U s) * (U s)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (U s)ᴴ := by rw [h1, Matrix.one_mul]
  rw [← exp_neg_mul_expFDeriv_eq_oneSubExpNegDivSelf, hexp_neg, heq]

/-- Left-factor differential identity for `X(s) = log (U s)`:
`oneSubExpNegDivSelf ℝ (-adCLM (X s)) X' = U' * (U s)ᴴ`. -/
theorem oneSubExpNegDivSelf_neg_ad_deriv_log {U : ℝ → Matrix ι ι ℂ} {U' X' : Matrix ι ι ℂ} {s : ℝ}
    (hU_unit : U s ∈ Matrix.unitaryGroup ι ℂ) (hU_norm : ‖U s - 1‖ < 1)
    (hU' : HasDerivAt U U' s)
    (hX' : HasDerivAt (fun u => NormedSpace.log (U u)) X' s) :
    oneSubExpNegDivSelf ℝ (-adCLM (NormedSpace.log (U s))) X' = U' * (U s)ᴴ := by
  have hexp_d : HasDerivAt (fun u => NormedSpace.exp (NormedSpace.log (U u)))
      (TauCeti.expFDeriv ℝ (NormedSpace.log (U s)) X') s :=
    (TauCeti.hasFDerivAt_exp (NormedSpace.log (U s))).comp_hasDerivAt s hX'
  have hev : (fun u => NormedSpace.exp (NormedSpace.log (U u))) =ᶠ[nhds s] U := by
    have hcont : ContinuousAt U s := hU'.continuousAt
    have hopen : IsOpen {A : Matrix ι ι ℂ | ‖A - 1‖ < 1} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hU_norm)] with u hu
    exact exp_log_of_norm_sub_one_lt_one hu
  have heq : TauCeti.expFDeriv ℝ (NormedSpace.log (U s)) X' = U' :=
    (hexp_d.congr_of_eventuallyEq hev.symm).unique hU'
  have hexp_neg : NormedSpace.exp (-NormedSpace.log (U s)) = (U s)ᴴ := by
    have h1 : NormedSpace.exp (-NormedSpace.log (U s)) * U s = 1 := by
      calc
        NormedSpace.exp (-NormedSpace.log (U s)) * U s
            = NormedSpace.exp (-NormedSpace.log (U s)) *
                NormedSpace.exp (NormedSpace.log (U s)) := by
              rw [exp_log_of_norm_sub_one_lt_one hU_norm]
        _ = NormedSpace.exp (-NormedSpace.log (U s) + NormedSpace.log (U s)) :=
              (NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _))).symm
        _ = 1 := by simp
    have hUr : U s * (U s)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_unit
    calc
      NormedSpace.exp (-NormedSpace.log (U s))
          = NormedSpace.exp (-NormedSpace.log (U s)) * (U s * (U s)ᴴ) := by rw [hUr, Matrix.mul_one]
      _ = (NormedSpace.exp (-NormedSpace.log (U s)) * U s) * (U s)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (U s)ᴴ := by rw [h1, Matrix.one_mul]
  rw [← expFDeriv_mul_exp_neg_eq_oneSubExpNegDivSelf, hexp_neg, heq]

/-- First-order commutator-coupled remainder bound for `oneSubExpNegDivSelf`:
if `‖A‖ < 1`, then `‖oneSubExpNegDivSelf ℝ A Y - Y‖ ≤ (1 / (2 * (1 - ‖A‖))) * ‖A Y‖`. -/
theorem norm_oneSubExpNegDivSelf_sub_apply_le {A : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ}
    (hA : ‖A‖ < 1) (Y : Matrix ι ι ℂ) :
    ‖oneSubExpNegDivSelf ℝ A Y - Y‖ ≤ 1 / (2 * (1 - ‖A‖)) * ‖A Y‖ := by
  have hsum := (summable_oneSubExpNegDivSelf (𝕂 := ℝ) A).hasSum
  rw [← oneSubExpNegDivSelf_eq_tsum] at hsum
  let evY : (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) →L[ℝ] Matrix ι ι ℂ :=
    ContinuousLinearMap.apply ℝ (Matrix ι ι ℂ) Y
  have hsumY := hsum.map evY evY.continuous
  have hshift := (hasSum_nat_add_iff' 1).mpr hsumY
  have h0 : (evY ∘ fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹) • (-A) ^ n) 0 = Y := by
    simp [evY]
  simp only [Finset.sum_range_one, h0] at hshift
  set r : ℝ := ‖A‖
  have hr0 : 0 ≤ r := norm_nonneg A
  have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) * r ^ k * ‖A Y‖)
      (1 / (2 * (1 - r)) * ‖A Y‖) := by
    have h1 := (hasSum_geometric_of_lt_one hr0 hA).mul_left (1 / 2 : ℝ) |>.mul_right ‖A Y‖
    convert h1 using 1
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hA)
    field_simp [hne]
  have hpow_bound : ∀ (k : ℕ) (Z : Matrix ι ι ℂ), ‖((-A) ^ k) Z‖ ≤ r ^ k * ‖Z‖ := by
    intro k
    induction k with
    | zero => intro Z; simp
    | succ m ih =>
      intro Z
      have hstep : ((-A) ^ (m + 1)) Z = (-A) (((-A) ^ m) Z) := by
        rw [pow_succ']; rfl
      rw [hstep, pow_succ']
      calc
        ‖(-A) (((-A) ^ m) Z)‖ ≤ ‖-A‖ * ‖((-A) ^ m) Z‖ := ContinuousLinearMap.le_opNorm _ _
        _ = r * ‖((-A) ^ m) Z‖ := by rw [norm_neg]
        _ ≤ r * (r ^ m * ‖Z‖) := mul_le_mul_of_nonneg_left (ih Z) hr0
        _ = r * r ^ m * ‖Z‖ := by ring
  have hterm : ∀ k : ℕ,
      ‖evY ((((k + 1 + 1).factorial : ℝ)⁻¹) • (-A) ^ (k + 1))‖ ≤ (1 / 2 : ℝ) * r ^ k * ‖A Y‖ := by
    intro k
    have hpow : ((-A) ^ (k + 1)) Y = ((-A) ^ k) (-A Y) := by
      rw [pow_succ]
      rfl
    change ‖(((k + 1 + 1).factorial : ℝ)⁻¹) • (((-A) ^ (k + 1)) Y)‖ ≤ _
    rw [hpow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : ((k + 1 + 1).factorial : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h2 : 2 ≤ (k + 2).factorial := by
        calc
          2 = (2 : ℕ).factorial := by norm_num
          _ ≤ (k + 2).factorial := Nat.factorial_le (by omega)
      exact_mod_cast h2
    have hnorm_pow : ‖((-A) ^ k) (-A Y)‖ ≤ r ^ k * ‖A Y‖ := by
      simpa [norm_neg] using hpow_bound k (-A Y)
    calc
      ((k + 1 + 1).factorial : ℝ)⁻¹ * ‖((-A) ^ k) (-A Y)‖
          ≤ (1 / 2 : ℝ) * (r ^ k * ‖A Y‖) :=
            mul_le_mul hfac hnorm_pow (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * r ^ k * ‖A Y‖ := by ring
  have hnorm_le := norm_tsum_le_tsum_norm hshift.summable.norm
  rw [hshift.tsum_eq] at hnorm_le
  exact hnorm_le.trans
    ((Summable.tsum_le_tsum hterm hshift.summable.norm hgeom.summable).trans_eq hgeom.tsum_eq)

end MatrixLogAndDuhamel

section TrotterRightODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable local instance instL2OpNormedAlgebraRealODE :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- First-order unitary conjugation remainder:
`‖exp(i t A) B exp(-i t A) - B‖ ≤ |t| * ‖[A, B]‖` for Hermitian `A`. -/
theorem norm_exactEvolution_conj_sub_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    ‖exactEvolution A (-t) * B * exactEvolution A t - B‖ ≤ |t| * ‖comm A B‖ := by
  set f : ℝ → Matrix ι ι ℂ := fun u => exactEvolution A (-u) * B * exactEvolution A u
  have hint : IntervalIntegrable
      (fun u => exactEvolution A (-u) * (Complex.I • comm A B) * exactEvolution A u)
      MeasureTheory.volume 0 t :=
    ((((continuous_exactEvolution A).comp continuous_neg).mul continuous_const).mul
      (continuous_exactEvolution A)).intervalIntegrable 0 t
  have hftc : ∫ u in (0 : ℝ)..t,
      exactEvolution A (-u) * (Complex.I • comm A B) * exactEvolution A u = f t - f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ?_) hint
    have hneg := (hasDerivAt_exactEvolution_right A (-u)).scomp u (hasDerivAt_neg u)
    have hneg' := hneg.congr_deriv (by
      rw [neg_one_smul, ← Matrix.mul_neg, neg_smul, neg_neg])
    have hd1 := (hneg'.mul_const B).mul (hasDerivAt_exactEvolution A u)
    exact hd1.congr_deriv (by
      simp only [comm_eq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel)
  have hf0 : f 0 = B := by simp [f]
  rw [hf0] at hftc
  rw [← hftc]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) t,
      ‖exactEvolution A (-u) * (Complex.I • comm A B) * exactEvolution A u‖ ≤ ‖comm A B‖ := by
    intro u _
    rw [norm_mul_unitary (exactEvolution_mem_unitaryGroup hA u) _,
      norm_unitary_mul (exactEvolution_mem_unitaryGroup hA (-u)) _,
      norm_smul, Complex.norm_I, one_mul]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [mul_comm]
  simpa [Real.norm_eq_abs] using hle

/-- Second-order unitary conjugation remainder:
`‖exp(i t A) B exp(-i t A) - B - (i t) [A, B]‖ ≤ (t² / 2) * ‖[A, [A, B]]‖` for Hermitian `A`. -/
theorem norm_exactEvolution_conj_sub_linear_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (t : ℝ) :
    ‖exactEvolution A (-t) * B * exactEvolution A t - B - (Complex.I * (t : ℂ)) • comm A B‖ ≤
      t ^ 2 / 2 * ‖comm A (comm A B)‖ := by
  set f : ℝ → Matrix ι ι ℂ := fun u =>
    exactEvolution A (-u) * B * exactEvolution A u - B - (Complex.I * (u : ℂ)) • comm A B
  set g : ℝ → Matrix ι ι ℂ := fun u =>
    exactEvolution A (-u) * (Complex.I • comm A B) * exactEvolution A u - Complex.I • comm A B
  have hint : IntervalIntegrable g MeasureTheory.volume 0 t :=
    (((((continuous_exactEvolution A).comp continuous_neg).mul continuous_const).mul
      (continuous_exactEvolution A)).sub continuous_const).intervalIntegrable 0 t
  have hftc : ∫ u in (0 : ℝ)..t, g u = f t - f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ?_) hint
    have hneg := (hasDerivAt_exactEvolution_right A (-u)).scomp u (hasDerivAt_neg u)
    have hneg' := hneg.congr_deriv
      (show (-1 : ℝ) • (exactEvolution A (-u) * (-Complex.I • A)) =
          exactEvolution A (-u) * (Complex.I • A) by
        rw [neg_one_smul, ← Matrix.mul_neg, neg_smul, neg_neg])
    have hd1 := (hneg'.mul_const B).mul (hasDerivAt_exactEvolution A u)
    have hd1' := hd1.congr_deriv
      (show exactEvolution A (-u) * (Complex.I • A) * B * exactEvolution A u +
          (exactEvolution A ∘ Neg.neg) u * B * (-Complex.I • A * exactEvolution A u) =
          exactEvolution A (-u) * (Complex.I • comm A B) * exactEvolution A u by
        simp only [Function.comp_apply, comm_eq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_sub, neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        abel)
    have hlin := (hasDerivAt_id u).smul_const (Complex.I • comm A B)
    have hlin' := hlin.congr_deriv (one_smul ℝ (Complex.I • comm A B))
    have hd2 := hlin'.congr_of_eventuallyEq
      (show (fun s : ℝ => (Complex.I * (s : ℂ)) • comm A B) =ᶠ[nhds u]
          (fun s : ℝ => id s • (Complex.I • comm A B)) from
        Filter.Eventually.of_forall fun s => by
          dsimp only [id_eq]
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
          rfl)
    have hd_sub := (hd1'.sub (hasDerivAt_const u B)).sub hd2
    exact hd_sub.congr_deriv
      (show exactEvolution A (-u) * (Complex.I • comm A B) * exactEvolution A u - 0 -
          Complex.I • comm A B = g u by simp [g])
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hftc
  change ‖f t‖ ≤ _
  rw [← hftc]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) t, ‖g u‖ ≤ |u| * ‖comm A (comm A B)‖ := by
    intro u _
    have h1 := norm_exactEvolution_conj_sub_le (B := Complex.I • comm A B) hA u
    have hcomm : comm A (Complex.I • comm A B) = Complex.I • comm A (comm A B) :=
      comm_smul_right Complex.I A (comm A B)
    rw [hcomm, norm_smul, Complex.norm_I, one_mul] at h1
    exact h1
  by_cases ht : 0 ≤ t
  · have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) t, ‖g u‖ ≤ u * ‖comm A (comm A B)‖ := by
      intro u hu
      simpa [abs_of_pos hu.1] using hpt u (by rw [Set.uIoc_of_le ht]; exact hu)
    have hintb :
        IntervalIntegrable (fun u : ℝ => u * ‖comm A (comm A B)‖) MeasureTheory.volume 0 t :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 t
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall hbound) hintb
    have heval : ∫ u in (0 : ℝ)..t, u * ‖comm A (comm A B)‖ = t ^ 2 / 2 * ‖comm A (comm A B)‖ := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    exact hle.trans_eq heval
  · push Not at ht
    have hrev : ∫ u in (0 : ℝ)..t, g u = -(∫ u in t..0, g u) :=
      intervalIntegral.integral_symm t 0
    rw [hrev, norm_neg]
    have hbound : ∀ u ∈ Set.Ioc t 0, ‖g u‖ ≤ (-u) * ‖comm A (comm A B)‖ := by
      intro u hu
      have h1 := hpt u (by rw [Set.uIoc_of_ge ht.le]; exact hu)
      rwa [abs_of_nonpos hu.2] at h1
    have hintb :
        IntervalIntegrable (fun u : ℝ => (-u) * ‖comm A (comm A B)‖) MeasureTheory.volume t 0 :=
      (continuous_neg.mul continuous_const).intervalIntegrable t 0
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht.le
      (Filter.Eventually.of_forall hbound) hintb
    have heval : ∫ u in t..0, (-u) * ‖comm A (comm A B)‖ = t ^ 2 / 2 * ‖comm A (comm A B)‖ := by
      simp_rw [neg_mul]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, integral_id]
      ring
    exact hle.trans_eq heval

/-- Suffix product `V_k(t) = ∏_{j = k}^{Γ - 1} exp(-i H_j t)` for telescoping the right ODE. -/
noncomputable def trotterSuffix {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (k : ℕ) (t : ℝ) :
    Matrix ι ι ℂ :=
  ((List.ofFn (fun j : Fin Γ => exactEvolution (H j) t)).drop k).prod

theorem trotterSuffix_zero {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (t : ℝ) :
    trotterSuffix H 0 t = trotterStep H t := by
  rw [trotterStep_eq]
  simp [trotterSuffix]

theorem trotterSuffix_of_ge {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) {k : ℕ} (hk : Γ ≤ k)
    (t : ℝ) : trotterSuffix H k t = 1 := by
  unfold trotterSuffix
  rw [List.drop_eq_nil_of_le (by simp [hk]), List.prod_nil]

theorem trotterSuffix_eq_mul_succ {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (k : Fin Γ) (t : ℝ) :
    trotterSuffix H k t = exactEvolution (H k) t * trotterSuffix H (k + 1) t := by
  unfold trotterSuffix
  have hlt : (k : ℕ) < (List.ofFn (fun j : Fin Γ => exactEvolution (H j) t)).length := by simp
  rw [List.drop_eq_getElem_cons hlt, List.prod_cons, List.getElem_ofFn]

theorem trotterSuffix_mem_unitaryGroup {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (k : ℕ) (t : ℝ) :
    trotterSuffix H k t ∈ Matrix.unitaryGroup ι ℂ := by
  unfold trotterSuffix
  refine list_prod_mem fun U hU => ?_
  have hmem := List.mem_of_mem_drop hU
  rw [List.mem_ofFn] at hmem
  rcases hmem with ⟨j, rfl⟩
  exact exactEvolution_mem_unitaryGroup (hH j) t

theorem continuous_trotterSuffix {Γ : ℕ} (H : Fin Γ → Matrix ι ι ℂ) (k : ℕ) :
    Continuous (trotterSuffix H k) := by
  suffices h : ∀ d : ℕ, ∀ m : ℕ, Γ - m = d → Continuous (trotterSuffix H m) by
    exact h (Γ - k) k rfl
  intro d
  induction d with
  | zero =>
    intro m hm
    have hge : Γ ≤ m := Nat.sub_eq_zero_iff_le.mp hm
    have heq : trotterSuffix H m = fun _ => 1 := funext fun t => trotterSuffix_of_ge H hge t
    rw [heq]; exact continuous_const
  | succ d ih =>
    intro m hm
    have hlt : m < Γ := by omega
    let mf : Fin Γ := ⟨m, hlt⟩
    have heq : trotterSuffix H m = fun t => exactEvolution (H mf) t * trotterSuffix H (m + 1) t :=
      funext fun t => trotterSuffix_eq_mul_succ H mf t
    rw [heq]
    exact (continuous_exactEvolution (H mf)).mul (ih (m + 1) (by omega))

/-- Exact right-factor ODE for the Lie–Trotter product formula:
`T'(t) = T(t) * (-i E_R(t))` where `E_R(t) = ∑_m V_{m+1}(t)ᴴ H_m V_{m+1}(t)`. -/
theorem hasDerivAt_trotterStep_right_ode {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    HasDerivAt (trotterStep H)
      (trotterStep H t * (-Complex.I • ∑ m : Fin Γ,
        (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t)) t := by
  suffices h : ∀ d : ℕ, ∀ k : ℕ, Γ - k = d →
      HasDerivAt (trotterSuffix H k)
        (trotterSuffix H k t * (-Complex.I • ∑ m : Fin Γ,
          if k ≤ (m : ℕ) then (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t
          else 0)) t by
    have h0 := h Γ 0 (Nat.sub_zero Γ)
    have hfn : trotterSuffix H 0 = trotterStep H := funext (trotterSuffix_zero H)
    rw [hfn] at h0
    simpa using h0
  intro d
  induction d with
  | zero =>
    intro k hk
    have hge : Γ ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    have hfn : trotterSuffix H k = fun _ => 1 := funext (trotterSuffix_of_ge H hge)
    have hsum0 : (∑ m : Fin Γ, if k ≤ (m : ℕ) then
        (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      simp [show ¬(k ≤ (m : ℕ)) by omega]
    rw [hfn, hsum0, smul_zero, Matrix.mul_zero]
    exact hasDerivAt_const t 1
  | succ d ih =>
    intro k hk
    have hlt : k < Γ := by omega
    let kf : Fin Γ := ⟨k, hlt⟩
    have hfn : trotterSuffix H k = fun s => exactEvolution (H kf) s * trotterSuffix H (k + 1) s :=
      funext (trotterSuffix_eq_mul_succ H kf)
    have hd_succ := ih (k + 1) (by omega)
    have hd_mul := (hasDerivAt_exactEvolution_right (H kf) t).mul hd_succ
    rw [hfn]
    convert hd_mul using 1
    dsimp only
    have hV_right : trotterSuffix H (k + 1) t * (trotterSuffix H (k + 1) t)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (trotterSuffix_mem_unitaryGroup hH (k + 1) t)
    have hsplit : (∑ m : Fin Γ, if k ≤ (m : ℕ) then
          (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t else 0) =
        (trotterSuffix H (k + 1) t)ᴴ * H kf * trotterSuffix H (k + 1) t +
        ∑ m : Fin Γ, if k + 1 ≤ (m : ℕ) then
          (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t else 0 := by
      have hterm : ∀ m : Fin Γ,
          (if k ≤ (m : ℕ) then
            (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t else 0) =
          (if m = kf then
            (trotterSuffix H (k + 1) t)ᴴ * H kf * trotterSuffix H (k + 1) t else 0) +
          (if k + 1 ≤ (m : ℕ) then
            (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t else 0) := by
        intro m
        by_cases hmk : m = kf
        · subst hmk; simp [kf]
        · have hne : (m : ℕ) ≠ k := fun h => hmk (Fin.ext h)
          by_cases hle : k ≤ (m : ℕ)
          · have hlt' : k + 1 ≤ (m : ℕ) := by omega
            simp [hmk, hle, hlt']
          · have hnot : ¬(k + 1 ≤ (m : ℕ)) := by omega
            simp [hmk, hle, hnot]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, smul_add, mul_add]
    congr 1
    · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc (trotterSuffix H (k + 1) t), hV_right, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]

/-- Telescoping bound on the right-ODE generator `E_R(t)` of `trotterStep H t`:
`‖E_R(t) - (H + i t ∑_{n > m} [H_n, H_m])‖ ≤ t² * betaParam H`. -/
theorem trotterRightGen_second_order_bound {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    ‖(∑ m : Fin Γ, (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t) -
      (hamiltonianSum H + (Complex.I * (t : ℂ)) •
        ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0)‖ ≤
      t ^ 2 * betaParam H := by
  have htelescope : ∀ (B : Matrix ι ι ℂ) (k : ℕ),
      (trotterSuffix H k t)ᴴ * B * trotterSuffix H k t - B =
        ∑ j : Fin Γ, if k ≤ (j : ℕ) then
          (trotterSuffix H (j + 1) t)ᴴ *
            (exactEvolution (H j) (-t) * B * exactEvolution (H j) t - B) *
            trotterSuffix H (j + 1) t
        else 0 := by
    intro B k
    suffices h : ∀ d : ℕ, ∀ r : ℕ, Γ - r = d →
        (trotterSuffix H r t)ᴴ * B * trotterSuffix H r t - B =
          ∑ j : Fin Γ, if r ≤ (j : ℕ) then
            (trotterSuffix H (j + 1) t)ᴴ *
              (exactEvolution (H j) (-t) * B * exactEvolution (H j) t - B) *
              trotterSuffix H (j + 1) t
          else 0 by
      exact h (Γ - k) k rfl
    intro d
    induction d with
    | zero =>
      intro r hr
      have hge : Γ ≤ r := Nat.sub_eq_zero_iff_le.mp hr
      rw [trotterSuffix_of_ge H hge, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        sub_self]
      symm
      refine Finset.sum_eq_zero fun j _ => by simp [show ¬(r ≤ (j : ℕ)) by omega]
    | succ d ih =>
      intro r hr
      have hlt : r < Γ := by omega
      let rf : Fin Γ := ⟨r, hlt⟩
      have hstep : (trotterSuffix H r t)ᴴ * B * trotterSuffix H r t -
          (trotterSuffix H (r + 1) t)ᴴ * B * trotterSuffix H (r + 1) t =
          (trotterSuffix H (r + 1) t)ᴴ *
            (exactEvolution (H rf) (-t) * B * exactEvolution (H rf) t - B) *
            trotterSuffix H (r + 1) t := by
        rw [show r = (rf : ℕ) from rfl, trotterSuffix_eq_mul_succ H rf t, Matrix.conjTranspose_mul,
          exactEvolution_conjTranspose (hH rf) t]
        simp only [rf, mul_sub, sub_mul, Matrix.mul_assoc]
      have hrec := ih (r + 1) (by omega)
      have hsum_split : (∑ j : Fin Γ, if r ≤ (j : ℕ) then
            (trotterSuffix H (j + 1) t)ᴴ *
              (exactEvolution (H j) (-t) * B * exactEvolution (H j) t - B) *
              trotterSuffix H (j + 1) t else 0) =
          (trotterSuffix H (r + 1) t)ᴴ *
            (exactEvolution (H rf) (-t) * B * exactEvolution (H rf) t - B) *
            trotterSuffix H (r + 1) t +
          ∑ j : Fin Γ, if r + 1 ≤ (j : ℕ) then
            (trotterSuffix H (j + 1) t)ᴴ *
              (exactEvolution (H j) (-t) * B * exactEvolution (H j) t - B) *
              trotterSuffix H (j + 1) t else 0 := by
        have hterm : ∀ j : Fin Γ,
            (if r ≤ (j : ℕ) then
              (trotterSuffix H (j + 1) t)ᴴ *
                (exactEvolution (H j) (-t) * B * exactEvolution (H j) t - B) *
                trotterSuffix H (j + 1) t else 0) =
            (if j = rf then
              (trotterSuffix H (r + 1) t)ᴴ *
                (exactEvolution (H rf) (-t) * B * exactEvolution (H rf) t - B) *
                trotterSuffix H (r + 1) t else 0) +
            (if r + 1 ≤ (j : ℕ) then
              (trotterSuffix H (j + 1) t)ᴴ *
                (exactEvolution (H j) (-t) * B * exactEvolution (H j) t - B) *
                trotterSuffix H (j + 1) t else 0) := by
          intro j
          by_cases hjr : j = rf
          · subst hjr; simp [rf]
          · have hne : (j : ℕ) ≠ r := fun h => hjr (Fin.ext h)
            by_cases hle : r ≤ (j : ℕ)
            · have hlt' : r + 1 ≤ (j : ℕ) := by omega
              simp [hjr, hle, hlt']
            · have hnot : ¬(r + 1 ≤ (j : ℕ)) := by omega
              simp [hjr, hle, hnot]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_split, ← hrec, ← hstep]
      abel
  have hdiff_m : ∀ m : Fin Γ,
      (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t - H m -
        (Complex.I * (t : ℂ)) • (∑ n : Fin Γ, if m < n then comm (H n) (H m) else 0) =
      ∑ n : Fin Γ, if m < n then
        (trotterSuffix H (n + 1) t)ᴴ *
          (exactEvolution (H n) (-t) * H m * exactEvolution (H n) t - H m -
            (Complex.I * (t : ℂ)) • comm (H n) (H m)) *
          trotterSuffix H (n + 1) t +
        (Complex.I * (t : ℂ)) •
          ((trotterSuffix H (n + 1) t)ᴴ * comm (H n) (H m) * trotterSuffix H (n + 1) t -
            comm (H n) (H m))
      else 0 := by
    intro m
    have htel := htelescope (H m) (m + 1)
    have hlt_iff : ∀ n : Fin Γ, ((m : ℕ) + 1 ≤ (n : ℕ)) ↔ m < n := fun n => Nat.succ_le_iff
    simp_rw [hlt_iff] at htel
    rw [htel, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    · simp
  have hnorm_mn : ∀ (m n : Fin Γ), m < n →
      ‖(trotterSuffix H (n + 1) t)ᴴ *
          (exactEvolution (H n) (-t) * H m * exactEvolution (H n) t - H m -
            (Complex.I * (t : ℂ)) • comm (H n) (H m)) *
          trotterSuffix H (n + 1) t +
        (Complex.I * (t : ℂ)) •
          ((trotterSuffix H (n + 1) t)ᴴ * comm (H n) (H m) * trotterSuffix H (n + 1) t -
            comm (H n) (H m))‖ ≤
        t ^ 2 * ∑ l : Fin Γ, if n ≤ l then ‖comm (H l) (comm (H n) (H m))‖ else 0 := by
    intro m n hmn
    have hVn : trotterSuffix H (n + 1) t ∈ Matrix.unitaryGroup ι ℂ :=
      trotterSuffix_mem_unitaryGroup hH (n + 1) t
    have hVns : (trotterSuffix H (n + 1) t)ᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hVn
    have hpart1 : ‖(trotterSuffix H (n + 1) t)ᴴ *
          (exactEvolution (H n) (-t) * H m * exactEvolution (H n) t - H m -
            (Complex.I * (t : ℂ)) • comm (H n) (H m)) *
          trotterSuffix H (n + 1) t‖ ≤ t ^ 2 * ‖comm (H n) (comm (H n) (H m))‖ := by
      rw [norm_mul_unitary hVn _, norm_unitary_mul hVns _]
      have h1 := norm_exactEvolution_conj_sub_linear_le (B := H m) (hH n) t
      have h2 : t ^ 2 / 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hpart2 : ‖(Complex.I * (t : ℂ)) •
          ((trotterSuffix H (n + 1) t)ᴴ * comm (H n) (H m) * trotterSuffix H (n + 1) t -
            comm (H n) (H m))‖ ≤
        t ^ 2 * ∑ l : Fin Γ, if n < l then ‖comm (H l) (comm (H n) (H m))‖ else 0 := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        htelescope (comm (H n) (H m)) (n + 1)]
      have hlt_iff : ∀ l : Fin Γ, ((n : ℕ) + 1 ≤ (l : ℕ)) ↔ n < l := fun l => Nat.succ_le_iff
      simp_rw [hlt_iff]
      have hsum_le : ‖∑ l : Fin Γ, if n < l then
            (trotterSuffix H (l + 1) t)ᴴ *
              (exactEvolution (H l) (-t) * comm (H n) (H m) * exactEvolution (H l) t -
                comm (H n) (H m)) * trotterSuffix H (l + 1) t else 0‖ ≤
          ∑ l : Fin Γ, if n < l then |t| * ‖comm (H l) (comm (H n) (H m))‖ else 0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        split_ifs
        · have hVl := trotterSuffix_mem_unitaryGroup hH (l + 1) t
          have hVls : (trotterSuffix H (l + 1) t)ᴴ ∈ Matrix.unitaryGroup ι ℂ := by
            rw [Matrix.mem_unitaryGroup_iff]
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hVl
          rw [norm_mul_unitary hVl _, norm_unitary_mul hVls _]
          exact norm_exactEvolution_conj_sub_le (hH l) t
        · simp
      calc
        |t| * ‖∑ l : Fin Γ, if n < l then _ else 0‖
            ≤ |t| * ∑ l : Fin Γ, if n < l then |t| * ‖comm (H l) (comm (H n) (H m))‖ else 0 :=
              mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)
        _ = ∑ l : Fin Γ, if n < l then t ^ 2 * ‖comm (H l) (comm (H n) (H m))‖ else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs
              · rw [← mul_assoc, ← sq, sq_abs]
              · simp
        _ = t ^ 2 * ∑ l : Fin Γ, if n < l then ‖comm (H l) (comm (H n) (H m))‖ else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs <;> simp
    have hsplit_l : (∑ l : Fin Γ, if n ≤ l then ‖comm (H l) (comm (H n) (H m))‖ else 0) =
        ‖comm (H n) (comm (H n) (H m))‖ +
        ∑ l : Fin Γ, if n < l then ‖comm (H l) (comm (H n) (H m))‖ else 0 := by
      have hterm : ∀ l : Fin Γ,
          (if n ≤ l then ‖comm (H l) (comm (H n) (H m))‖ else 0) =
          (if l = n then ‖comm (H n) (comm (H n) (H m))‖ else 0) +
          (if n < l then ‖comm (H l) (comm (H n) (H m))‖ else 0) := by
        intro l
        by_cases hln : l = n
        · subst hln; simp
        · have hiff : n ≤ l ↔ n < l := ⟨fun h => lt_of_le_of_ne h (Ne.symm hln), le_of_lt⟩
          simp [hln, hiff]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit_l, mul_add]
    exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
  have htotal_eq : (∑ m : Fin Γ, (trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t) -
      (hamiltonianSum H + (Complex.I * (t : ℂ)) •
        ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0) =
      ∑ m : Fin Γ, ((trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t - H m -
        (Complex.I * (t : ℂ)) • ∑ n : Fin Γ, if m < n then comm (H n) (H m) else 0) := by
    rw [hamiltonianSum_eq, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.smul_sum]
    simp only [Finset.sum_sub_distrib]
    abel
  rw [htotal_eq]
  calc
    ‖∑ m : Fin Γ, _‖
        ≤ ∑ m : Fin Γ, ‖(trotterSuffix H (m + 1) t)ᴴ * H m * trotterSuffix H (m + 1) t - H m -
            (Complex.I * (t : ℂ)) • ∑ n : Fin Γ, if m < n then comm (H n) (H m) else 0‖ :=
          norm_sum_le _ _
    _ ≤ ∑ m : Fin Γ, ∑ n : Fin Γ, if m < n then
          t ^ 2 * ∑ l : Fin Γ, if n ≤ l then ‖comm (H l) (comm (H n) (H m))‖ else 0
        else 0 := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [hdiff_m m]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          split_ifs with hmn
          · exact hnorm_mn m n hmn
          · simp
    _ = t ^ 2 * betaParam H := by
          rw [betaParam_eq, Finset.mul_sum]
          have h1 : ∀ m : Fin Γ,
              (∑ n : Fin Γ, if m < n then
                t ^ 2 * ∑ l : Fin Γ, if n ≤ l then ‖comm (H l) (comm (H n) (H m))‖ else 0
                else 0) =
              ∑ n : Fin Γ, ∑ l : Fin Γ,
                if m < n ∧ n ≤ l then t ^ 2 * ‖comm (H l) (comm (H n) (H m))‖ else 0 := by
            intro m
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases hmn : m < n
            · simp only [hmn, true_and, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs <;> simp
            · simp [hmn]
          simp_rw [h1]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun m l => if m < _ ∧ _ ≤ l then _ else _)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> simp

/-- Distance of `trotterStep H t` from the identity bounded purely by `‖H‖`, `α`, `β`:
`‖T(t) - 1‖ ≤ |t| * (‖H‖ + α |t| + β t²)`. -/
theorem norm_trotterStep_sub_one_le {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) (t : ℝ) :
    ‖trotterStep H t - 1‖ ≤
      |t| * (‖hamiltonianSum H‖ + alphaParam H * |t| + betaParam H * t ^ 2) := by
  set E_R : ℝ → Matrix ι ι ℂ := fun u =>
    ∑ m : Fin Γ, (trotterSuffix H (m + 1) u)ᴴ * H m * trotterSuffix H (m + 1) u
  have hE_bound : ∀ u : ℝ,
      ‖E_R u‖ ≤ ‖hamiltonianSum H‖ + alphaParam H * |u| + betaParam H * u ^ 2 := by
    intro u
    set L : Matrix ι ι ℂ := hamiltonianSum H + (Complex.I * (u : ℂ)) •
      ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0
    have hrem := trotterRightGen_second_order_bound hH u
    have hL_bound : ‖L‖ ≤ ‖hamiltonianSum H‖ + alphaParam H * |u| := by
      have hcomm_sum : ‖∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0‖ ≤
          alphaParam H := by
        rw [alphaParam_eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        split_ifs <;> simp
      calc
        ‖L‖ ≤ ‖hamiltonianSum H‖ +
            ‖(Complex.I * (u : ℂ)) •
              ∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0‖ :=
            norm_add_le _ _
        _ = ‖hamiltonianSum H‖ +
            |u| * ‖∑ n : Fin Γ, ∑ m : Fin Γ, if m < n then comm (H n) (H m) else 0‖ := by
            rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖hamiltonianSum H‖ + |u| * alphaParam H := by
            linarith [mul_le_mul_of_nonneg_left hcomm_sum (abs_nonneg u)]
        _ = ‖hamiltonianSum H‖ + alphaParam H * |u| := by ring
    calc
      ‖E_R u‖ = ‖(E_R u - L) + L‖ := by abel_nf
      _ ≤ ‖E_R u - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ u ^ 2 * betaParam H + (‖hamiltonianSum H‖ + alphaParam H * |u|) :=
          add_le_add hrem hL_bound
      _ = ‖hamiltonianSum H‖ + alphaParam H * |u| + betaParam H * u ^ 2 := by ring
  have hderiv : ∀ u : ℝ, HasDerivAt (trotterStep H) (trotterStep H u * (-Complex.I • E_R u)) u :=
    fun u => hasDerivAt_trotterStep_right_ode hH u
  have hE_cont : Continuous E_R := by
    have hsum : ∀ (s : Finset (Fin Γ)),
        Continuous (fun u => ∑ m ∈ s,
          (trotterSuffix H (m + 1) u)ᴴ * H m * trotterSuffix H (m + 1) u) := by
      intro s
      refine Finset.induction_on s (by simpa using continuous_const) fun m s' hm ih => ?_
      simp only [Finset.sum_insert hm]
      have hconj : Continuous (fun u => (trotterSuffix H (m + 1) u)ᴴ) :=
        continuous_conjTranspose.comp (continuous_trotterSuffix H (m + 1))
      exact ((hconj.mul continuous_const).mul (continuous_trotterSuffix H (m + 1))).add ih
    exact hsum Finset.univ
  have hint : IntervalIntegrable
      (fun u => trotterStep H u * (-Complex.I • E_R u)) MeasureTheory.volume 0 t :=
    ((continuous_trotterStep H).mul (hE_cont.const_smul (-Complex.I))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hint
  rw [trotterStep_zero] at hftc
  rw [← hftc]
  have hα0 : 0 ≤ alphaParam H := by
    rw [alphaParam_eq]
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    split_ifs <;> positivity
  have hβ0 : 0 ≤ betaParam H := by
    rw [betaParam_eq]
    refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    split_ifs <;> positivity
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) t,
      ‖trotterStep H u * (-Complex.I • E_R u)‖ ≤
        ‖hamiltonianSum H‖ + alphaParam H * |t| + betaParam H * t ^ 2 := by
    intro u hu
    rw [norm_unitary_mul (trotterStep_mem_unitaryGroup hH u), norm_smul, norm_neg, Complex.norm_I,
      one_mul]
    have hu_le : |u| ≤ |t| := by
      by_cases ht : 0 ≤ t
      · rw [Set.uIoc_of_le ht] at hu
        rw [abs_of_pos hu.1, abs_of_nonneg ht]; exact hu.2
      · push Not at ht
        rw [Set.uIoc_of_ge ht.le] at hu
        rw [abs_of_nonpos hu.2, abs_of_neg ht]; linarith [hu.1]
    have hu2_le : u ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs u, ← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg u) hu_le 2
    exact (hE_bound u).trans (by nlinarith)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa [Real.norm_eq_abs, mul_comm] using hle

end TrotterRightODE

end Papers.arxiv_2102_12655

end
