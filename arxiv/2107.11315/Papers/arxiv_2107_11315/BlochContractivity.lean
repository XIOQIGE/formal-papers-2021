/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Llinares, "Norms of inclusions
   between some spaces of analytic functions", arXiv:2107.11315,
   https://arxiv.org/abs/2107.11315, DOI: https://doi.org/10.1007/s43037-021-00161-7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Papers.arxiv_2107_11315.WeightedBergman
public import Papers.arxiv_2107_11315.BlochCompactness
public import Papers.arxiv_2107_11315.BlochGrowthAndContractivity

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First Contractivity Range for the Bloch-to-Bergman Inclusion (Theorem 3.3)

Formalizes the shared maximum-modulus rigidity lemma and Theorem 3.3 of
Adrián Llinares (`arXiv:2107.11315`, compiled source lines 436--458) under standard Lean axioms:

* For $\alpha \ge 0$ and $0 < p \le 2 / B(\tfrac{1}{2}, \alpha + 1)$, every $f \in \mathscr{B}$
  satisfies $\|f\|_{A_\alpha^p} \le \|f\|_{\mathscr{B}}$, with equality if and only if $f$ is
  constant on $\mathbb{D}$, and $C_\alpha(p) = 1$.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`, lines 436--458):
  - Maximum-modulus rigidity helper: `seminorm_eq_zero_of_one_sub_sq_mul_norm_deriv_eqOn`.
  - Theorem 3.3: `bergmanNorm_le_norm_of_le_two_div_eulerBeta`,
    `bergmanNorm_eq_norm_iff_of_le_two_div_eulerBeta`,
    `blochBergmanNorm_eq_one_of_le_two_div_eulerBeta`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Papers.arxiv_2107_11315

/-! ### 1. Shared Rigidity and Normalization Helpers -/

section ContractivityHelpers

/-- Maximum-modulus rigidity on a disc `ball 0 r` with `1 / 2 < r ≤ 1`: if
`(1 - ‖z‖ ^ 2) * ‖deriv f z‖ = f.seminorm` holds for all `z ∈ ball 0 r`, then `f.seminorm = 0`. -/
theorem seminorm_eq_zero_of_one_sub_sq_mul_norm_deriv_eqOn
    {f : Complex.DiskBlochSpace} {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r ≤ 1)
    (heq : ∀ z ∈ ball (0 : ℂ) r, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ = f.seminorm) :
    f.seminorm = 0 := by
  by_contra hne
  have hpos : 0 < f.seminorm := lt_of_le_of_ne f.seminorm_nonneg (Ne.symm hne)
  let h : ℂ → ℂ := fun z ↦ (deriv f z)⁻¹
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self (by linarith)
  have hh_norm : ∀ z ∈ ball (0 : ℂ) r,
      deriv f z ≠ 0 ∧ ‖h z‖ = (1 - ‖z‖ ^ 2) / f.seminorm := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans_le hr1
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hval := heq z hz
    have hnd : ‖deriv f z‖ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hval; linarith
    have hd_ne : deriv f z ≠ 0 := norm_ne_zero_iff.mp hnd
    have hd_eq : ‖deriv f z‖ = f.seminorm / (1 - ‖z‖ ^ 2) := (eq_div_iff h1z.ne').mpr (by linarith)
    refine ⟨hd_ne, ?_⟩
    dsimp only [h]
    rw [norm_inv, hd_eq, inv_div]
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) r) :=
    (((f.analyticOnNhd.deriv).differentiableOn).mono (ball_subset_ball hr1)).inv
      fun z hz ↦ (hh_norm z hz).1
  have hh_max : IsMaxOn (norm ∘ h) (ball (0 : ℂ) r) 0 := fun z hz ↦ by
    change ‖h z‖ ≤ ‖h 0‖
    rw [(hh_norm z hz).2, (hh_norm 0 h0_mem).2]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖z‖]) hpos.le
  have hh_const : EqOn h (Function.const ℂ (h 0)) (ball (0 : ℂ) r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) r).isPreconnected isOpen_ball hh_diff h0_mem hh_max
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num)]
    exact hr0
  have hhalf_eq := congrArg norm (hh_const hhalf_mem)
  dsimp only [Function.const_apply] at hhalf_eq
  rw [(hh_norm ((1 / 2 : ℝ) : ℂ) hhalf_mem).2, (hh_norm 0 h0_mem).2,
    Complex.norm_of_nonneg (by norm_num), norm_zero] at hhalf_eq
  have hnum_eq : 1 - (1 / 2 : ℝ) ^ 2 = 1 - (0 : ℝ) ^ 2 :=
    mul_right_cancel₀ (inv_ne_zero hpos.ne') (by simpa [div_eq_mul_inv] using hhalf_eq)
  norm_num at hnum_eq

/-- A Bloch function with vanishing seminorm is constant on `Metric.ball (0 : ℂ) 1`. -/
theorem eq_const_on_ball_of_seminorm_eq_zero {f : Complex.DiskBlochSpace}
    (hsem : f.seminorm = 0) : ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
  refine ⟨f 0, fun z hz ↦ ?_⟩
  have hle := f.norm_sub_zero_le_log_mul_seminorm hz
  rw [hsem, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- A Bloch function constant on `Metric.ball (0 : ℂ) 1` has vanishing seminorm. -/
theorem seminorm_eq_zero_of_const_on_ball {f : Complex.DiskBlochSpace} {c : ℂ}
    (hc : ∀ z ∈ ball (0 : ℂ) 1, f z = c) : f.seminorm = 0 := by
  refine le_antisymm (f.seminorm_le_iff.mpr fun z hz ↦ ?_) f.seminorm_nonneg
  have hev : f =ᶠ[𝓝 z] fun _ ↦ c := eventually_of_mem (isOpen_ball.mem_nhds hz) hc
  rw [hev.deriv_eq, deriv_const]; simp

/-- Normalization of the radial Bergman weight on `(0, 1)`. -/
theorem radial_weight_unit_integral {α : ℝ} (hα : -1 < α) :
    ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α = (α + 1)⁻¹ := by
  have h1 := norm_normalizedBergman_rpow_eq_radial_integral zero_lt_one hα
    (normalizedBergmanConst (p := 1) hα 1)
  have hc : ‖normalizedBergmanConst (p := 1) hα 1‖ = 1 := by
    rw [norm_normalizedBergmanConst zero_lt_one hα 1, norm_one]
  have hm : ∀ r ∈ Ioo (0 : ℝ) 1,
      Complex.diskIntegralMeanLp 1 r (normalizedBergmanConst (p := 1) hα 1) ^ (1 : ℝ) = 1 :=
    fun r hr ↦ by
      rw [Real.rpow_one, diskIntegralMeanLp_eq_intervalIntegral]
      have hcongr :
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖normalizedBergmanConst (p := 1) hα 1
                ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ (1 : ℝ) =
            ∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hmem : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr.2
        rw [normalizedBergmanConst_apply_of_mem hα 1 hmem, norm_one, Real.one_rpow]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        inv_mul_cancel₀ Real.two_pi_pos.ne', Real.one_rpow]
  rw [hc, Real.one_rpow, setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
    rw [hm r hr, mul_one]] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

private lemma sub_const_zero_properties (f : Complex.DiskBlochSpace) :
    let g : Complex.DiskBlochSpace := f - (f 0) • Complex.DiskBlochSpace.monomial 0
    g 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, g z = f z - f 0) ∧
      g.seminorm = f.seminorm ∧ ‖g‖ = f.seminorm := by
  let g : Complex.DiskBlochSpace := f - (f 0) • Complex.DiskBlochSpace.monomial 0
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = f z - f 0 := fun z hz ↦ by
    dsimp only [g]
    rw [Complex.DiskBlochSpace.sub_apply, Complex.DiskBlochSpace.smul_apply,
      Complex.DiskBlochSpace.monomial_apply_of_mem 0 hz, pow_zero, mul_one]
  have hg0 : g 0 = 0 := by rw [hg_eq 0 (mem_ball_self zero_lt_one), sub_self]
  have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv g z = deriv f z := fun z hz ↦ by
    have hev : g =ᶠ[𝓝 z] fun w ↦ f w - f 0 :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hg_eq
    rw [hev.deriv_eq, deriv_sub_const]
  have hsem : g.seminorm = f.seminorm := le_antisymm
    (g.seminorm_le_iff.mpr fun z hz ↦ by
      rw [hg_deriv z hz]; exact f.one_sub_sq_mul_norm_deriv_le_seminorm hz)
    (f.seminorm_le_iff.mpr fun z hz ↦ by
      rw [← hg_deriv z hz]; exact g.one_sub_sq_mul_norm_deriv_le_seminorm hz)
  have hnorm : ‖g‖ = f.seminorm := by
    rw [g.norm_eq_norm_zero_add_seminorm, hg0, norm_zero, zero_add, hsem]
  exact ⟨hg0, hg_eq, hsem, hnorm⟩

private lemma integral_Ioo_r_mul_log_one_add_div_one_sub :
    ∫ r in Ioo (0 : ℝ) 1, r * Real.log ((1 + r) / (1 - r)) = 1 := by
  let F : ℝ → ℝ := fun r ↦
    (1 / 2) * (r ^ 2 - 1) * Real.log (1 + r) + (1 / 2) * (1 + r) * ((1 - r) * Real.log (1 - r)) + r
  let g : ℝ → ℝ := fun r ↦ r * Real.log ((1 + r) / (1 - r))
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 1 := by simp [F]
  have hg_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ g r := fun r hr ↦ by
    have hlog : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
      Real.log_nonneg (by rw [one_le_div (by linarith [hr.2])]; linarith [hr.1])
    exact mul_nonneg hr.1.le hlog
  have hF_deriv : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivAt F (g r) r := fun r hr ↦ by
    have h1p : 0 < 1 + r := by linarith [hr.1]
    have h1m : 0 < 1 - r := by linarith [hr.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * (x ^ 2 - 1)) r r := by
      simpa using (((hasDerivAt_pow 2 r).sub_const 1).const_mul (1 / 2 : ℝ))
    have hd_log1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 + r)⁻¹ r := by
      simpa using ((hasDerivAt_id r).const_add 1).log h1p.ne'
    have hd_t1 := hd1.mul hd_log1
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * (1 + x)) (1 / 2) r := by
      simpa using (((hasDerivAt_id r).const_add 1).const_mul (1 / 2 : ℝ))
    have hd_mul_log : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        (-(Real.log (1 - r) + 1)) r := by
      have hcomp := (Real.hasDerivAt_mul_log h1m.ne').comp r ((hasDerivAt_id r).const_sub 1)
      simpa [Function.comp_def] using hcomp
    have hd_t2 := hd2.mul hd_mul_log
    have hd_all := (hd_t1.add hd_t2).add (hasDerivAt_id r)
    refine hd_all.congr_deriv ?_
    dsimp only [g]
    rw [Real.log_div h1p.ne' h1m.ne']
    field_simp [h1p.ne']
    ring
  have hR_int : ∀ R ∈ Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) R, g r = F R := fun R hR ↦ by
    have hcont_g : ContinuousOn g (Icc (0 : ℝ) R) :=
      continuousOn_id.mul (Real.continuousOn_log.comp
        ((continuous_const.add continuous_id).continuousOn.div
          (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ (sub_pos.mpr (hr.2.trans_lt hR.2)).ne')
        fun r hr ↦ div_ne_zero (by linarith [hr.1]) (sub_pos.mpr (hr.2.trans_lt hR.2)).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ by
        rw [uIcc_of_le hR.1.le] at hr
        exact hF_deriv r ⟨hr.1, hr.2.trans_lt hR.2⟩)
      (hcont_g.intervalIntegrable_of_Icc hR.1.le)
    rw [intervalIntegral.integral_of_le hR.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    simpa [hF0] using hftc
  let Rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hR_mem : ∀ n : ℕ, Rseq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp only [Rseq]
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    exact ⟨by linarith [(div_lt_one (by linarith : (0 : ℝ) < (n : ℝ) + 2)).mpr hn],
      by linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩
  have hR_mono : Monotone Rseq := fun m n hmn ↦ by
    dsimp only [Rseq]
    have hcast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    linarith [one_div_le_one_div_of_le hm_pos (by linarith : (m : ℝ) + 2 ≤ (n : ℝ) + 2)]
  have hR_tend : Tendsto Rseq atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [Rseq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hF_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (F (Rseq n))) atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hcont_t1 : ContinuousAt (fun r : ℝ ↦ (1 / 2) * (r ^ 2 - 1) * Real.log (1 + r)) 1 :=
      ((continuousAt_const.mul ((continuousAt_id.pow 2).sub continuousAt_const)).mul
        ((Real.continuousAt_log (by norm_num : (1 + (1 : ℝ)) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id : ContinuousAt (fun x : ℝ ↦ 1 + x) 1)))
    have hcont_t2 : ContinuousAt
        (fun r : ℝ ↦ (1 / 2) * (1 + r) * ((1 - r) * Real.log (1 - r))) 1 :=
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
        ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousAt)
    have hcont_F1 : ContinuousAt F 1 := (hcont_t1.add hcont_t2).add continuousAt_id
    have hcomp := (ENNReal.continuous_ofReal.continuousAt.comp hcont_F1).tendsto.comp hR_tend
    simpa [hF1, ENNReal.ofReal_one, Function.comp_def] using hcomp
  have hg_meas : Measurable (fun r : ℝ ↦ g r) :=
    measurable_id.mul (Real.measurable_log.comp
      ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))
  let Φ : ℕ → ℝ → ℝ≥0∞ :=
    fun n r ↦ (Ioo (0 : ℝ) (Rseq n)).indicator (fun x ↦ ENNReal.ofReal (g x)) r
  let Φ_lim : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (g x))
  have hΦ_meas : ∀ n : ℕ, Measurable (Φ n) := fun n ↦
    hg_meas.ennreal_ofReal.indicator measurableSet_Ioo
  have hΦ_mono : ∀ r : ℝ, Monotone (fun n ↦ Φ n r) := fun r m n hmn ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) (Rseq m)
    · have hr' : r ∈ Ioo (0 : ℝ) (Rseq n) := ⟨hr.1, hr.2.trans_le (hR_mono hmn)⟩
      simp [Φ, hr, hr']
    · simp only [Φ, indicator_of_notMem hr]
      exact bot_le
  have hΦ_tend : ∀ r : ℝ, Tendsto (fun n ↦ Φ n r) atTop (𝓝 (Φ_lim r)) := fun r ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · have hev : ∀ᶠ n : ℕ in atTop, r ∈ Ioo (0 : ℝ) (Rseq n) := by
        filter_upwards [hR_tend.eventually (Ioi_mem_nhds hr.2)] with n hn
        exact ⟨hr.1, hn⟩
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      simp [Φ, Φ_lim, hr, hn]
    · have hev : ∀ n : ℕ, r ∉ Ioo (0 : ℝ) (Rseq n) := fun n hn ↦
        hr ⟨hn.1, hn.2.trans (hR_mem n).2⟩
      simp [Φ, Φ_lim, hr, hev]
  have hlint_eq : ∫⁻ r, Φ_lim r = 1 := by
    have htend := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
      (fun n ↦ (hΦ_meas n).aemeasurable) (Eventually.of_forall hΦ_mono)
      (Eventually.of_forall hΦ_tend)
    have hseq_eq : (fun n : ℕ ↦ ∫⁻ r, Φ n r) = fun n : ℕ ↦ ENNReal.ofReal (F (Rseq n)) := by
      funext n
      dsimp only [Φ]
      rw [lintegral_indicator measurableSet_Ioo]
      have hcont_g : ContinuousOn g (Icc (0 : ℝ) (Rseq n)) :=
        continuousOn_id.mul (Real.continuousOn_log.comp
          ((continuous_const.add continuous_id).continuousOn.div
            (continuous_const.sub continuous_id).continuousOn
            fun r hr ↦ (sub_pos.mpr (hr.2.trans_lt (hR_mem n).2)).ne')
          fun r hr ↦ div_ne_zero (by linarith [hr.1])
            (sub_pos.mpr (hr.2.trans_lt (hR_mem n).2)).ne')
      have hint_g : IntegrableOn g (Ioo (0 : ℝ) (Rseq n)) :=
        hcont_g.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_g
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          hg_nn r ⟨hr.1, hr.2.trans (hR_mem n).2⟩),
        hR_int (Rseq n) (hR_mem n)]
    rw [hseq_eq] at htend
    exact tendsto_nhds_unique htend hF_tend
  have hlint_Ioo : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (g r) = 1 := by
    simpa [Φ_lim] using (lintegral_indicator measurableSet_Ioo
      (fun x ↦ ENNReal.ofReal (g x))).symm.trans hlint_eq
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1, ‖g r‖ₑ = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (g r) :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn r hr)]
    rw [hcongr, hlint_Ioo]
    exact ENNReal.one_lt_top
  have hofReal : ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1, g r) = 1 := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ hg_nn r hr), hlint_Ioo]
  have hint_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, g r := setIntegral_nonneg measurableSet_Ioo hg_nn
  have htoReal := congrArg ENNReal.toReal hofReal
  simpa [ENNReal.toReal_ofReal hint_nn] using htoReal

end ContractivityHelpers

/-! ### 2. First Contractivity Range (Theorem 3.3) -/

section Contractive1

private lemma seminorm_eq_zero_of_bergmanNorm_zero_eq_alpha_pos {α : ℝ} (hα : 0 < α)
    {g : Complex.DiskBlochSpace} (hg0 : g 0 = 0)
    (heq : ‖blochToNormalizedBergman (2 / Real.eulerBeta (1 / 2) (α + 1)) α
      (div_pos two_pos (Real.eulerBeta_pos (by norm_num) (by linarith)))
      (by linarith) g‖ = g.seminorm) :
    g.seminorm = 0 := by
  by_contra hne
  have hsem_pos : 0 < g.seminorm := lt_of_le_of_ne g.seminorm_nonneg (Ne.symm hne)
  have hα' : -1 < α := by linarith
  have hα1 : 0 < α + 1 := by linarith
  set B : ℝ := Real.eulerBeta (1 / 2) (α + 1)
  have hB : 0 < B := Real.eulerBeta_pos (by norm_num) hα1
  set p₀ : ℝ := 2 / B
  have hp₀ : 1 < p₀ := by
    have h0 : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
    have hα_mem : α ∈ Ioi (-1 : ℝ) := by rw [mem_Ioi]; linarith
    have hval0 : 2 / Real.eulerBeta (1 / 2) (0 + 1) = 1 := by
      rw [zero_add, eulerBeta_half_one]; norm_num
    exact hval0 ▸ two_div_eulerBeta_half_add_one_strictMono h0 hα_mem hα
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have heq_mul : ‖blochToNormalizedBergman p₀ α hp₀_pos hα' g‖ = (B / 2) * p₀ * g.seminorm := by
    rw [heq]; dsimp only [p₀]; field_simp [hB.ne']
  obtain ⟨hσ_prob, hcont, hf_int, hg_int, hfg_int, hcheb_eq⟩ :=
    diskIntegralMeanLp_rpow_chebyshev_eq_of_bergmanNorm_eq hp₀ hα' hg0 hsem_pos heq_mul
  let σ : Measure ℝ :=
    ENNReal.ofReal (2 / B) •
      ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun r ↦ ENNReal.ofReal ((1 - r ^ 2) ^ α)))
  let h : ℝ → ℝ := fun r ↦ Complex.diskIntegralMeanLp p₀ r g ^ (p₀ - 1)
  have hsupp : ∀ᵐ r ∂σ, r ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; dsimp only [σ]
    change ENNReal.ofReal (2 / B) * ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun r ↦ ENNReal.ofReal ((1 - r ^ 2) ^ α))) (Ioo (0 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Ioo.compl,
      Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure, mul_zero]
  have hmono : MonotoneOn h (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ h12 ↦
    Real.rpow_le_rpow (Complex.diskIntegralMeanLp_nonneg p₀ r₁ g)
      (diskIntegralMeanLp_mono hp₀_pos g.differentiableOn hr₁.1.le h12 hr₂.2)
      (sub_nonneg.mpr hp₀.le)
  have hprod_nn : 0 ≤ᵐ[σ.prod σ] fun q : ℝ × ℝ ↦ (2 * q.1 - 2 * q.2) * (h q.1 - h q.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsupp,
      Measure.quasiMeasurePreserving_snd.ae hsupp] with q hq1 hq2
    rcases le_total q.1 q.2 with h12 | h21
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by linarith)) (sub_nonpos.mpr (hmono hq1 hq2 h12))
    · exact mul_nonneg
        (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr (hmono hq2 hq1 h21))
  let F₁ : ℝ × ℝ → ℝ := fun q ↦ ((2 * q.1) * h q.1) * (1 : ℝ)
  let F₂ : ℝ × ℝ → ℝ := fun q ↦ (2 * q.1) * h q.2
  let F₃ : ℝ × ℝ → ℝ := fun q ↦ h q.1 * (2 * q.2)
  let F₄ : ℝ × ℝ → ℝ := fun q ↦ (1 : ℝ) * ((2 * q.2) * h q.2)
  have hi1 : Integrable F₁ (σ.prod σ) := hfg_int.mul_prod (integrable_const (1 : ℝ))
  have hi2 : Integrable F₂ (σ.prod σ) := hf_int.mul_prod hg_int
  have hi3 : Integrable F₃ (σ.prod σ) := hg_int.mul_prod hf_int
  have hi4 : Integrable F₄ (σ.prod σ) := (integrable_const (1 : ℝ)).mul_prod hfg_int
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ (2 * q.1 - 2 * q.2) * (h q.1 - h q.2))
      (σ.prod σ) := by
    have heq_fun : (fun q : ℝ × ℝ ↦ (2 * q.1 - 2 * q.2) * (h q.1 - h q.2)) =
        fun q ↦ (F₁ q - F₂ q) - (F₃ q - F₄ q) := by
      funext q; dsimp only [F₁, F₂, F₃, F₄]; ring
    rw [heq_fun]; exact (hi1.sub hi2).sub (hi3.sub hi4)
  have hprod_zero : ∫ q : ℝ × ℝ, (2 * q.1 - 2 * q.2) * (h q.1 - h q.2) ∂(σ.prod σ) = 0 := by
    have heq_fun : (fun q : ℝ × ℝ ↦ (2 * q.1 - 2 * q.2) * (h q.1 - h q.2)) =
        fun q ↦ (F₁ q - F₂ q) - (F₃ q - F₄ q) := by
      funext q; dsimp only [F₁, F₂, F₃, F₄]; ring
    have hI1 : ∫ q, F₁ q ∂(σ.prod σ) = ∫ r, (2 * r) * h r ∂σ := by
      rw [show ∫ q, F₁ q ∂(σ.prod σ) =
          (∫ r, (2 * r) * h r ∂σ) * ∫ _y, (1 : ℝ) ∂σ from
          integral_prod_mul (fun r ↦ (2 * r) * h r) (fun _ ↦ (1 : ℝ)),
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        mul_one]
    have hI4 : ∫ q, F₄ q ∂(σ.prod σ) = ∫ r, (2 * r) * h r ∂σ := by
      rw [show ∫ q, F₄ q ∂(σ.prod σ) =
          (∫ _x, (1 : ℝ) ∂σ) * ∫ r, (2 * r) * h r ∂σ from
          integral_prod_mul (fun _ ↦ (1 : ℝ)) (fun r ↦ (2 * r) * h r),
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        one_mul]
    have hI2 : ∫ q, F₂ q ∂(σ.prod σ) = ∫ r, (2 * r) * h r ∂σ := by
      rw [show ∫ q, F₂ q ∂(σ.prod σ) = (∫ r, 2 * r ∂σ) * ∫ r, h r ∂σ from
        integral_prod_mul (fun r ↦ 2 * r) h]
      exact hcheb_eq
    have hI3 : ∫ q, F₃ q ∂(σ.prod σ) = ∫ r, (2 * r) * h r ∂σ := by
      rw [show ∫ q, F₃ q ∂(σ.prod σ) = (∫ r, h r ∂σ) * ∫ r, 2 * r ∂σ from
        integral_prod_mul h (fun r ↦ 2 * r), mul_comm]
      exact hcheb_eq
    rw [heq_fun, integral_sub (f := fun q ↦ F₁ q - F₂ q) (g := fun q ↦ F₃ q - F₄ q)
        (hi1.sub hi2) (hi3.sub hi4), integral_sub hi1 hi2, integral_sub hi3 hi4,
      hI1, hI2, hI3, hI4]
    ring
  have hae_zero : (fun q : ℝ × ℝ ↦ (2 * q.1 - 2 * q.2) * (h q.1 - h q.2)) =ᵐ[σ.prod σ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hprod_nn hprod_int).mp hprod_zero
  have hconst_h : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, h x = h y := by
    intro x hx y hy
    by_contra hxy
    let K : ℝ × ℝ → ℝ := fun q ↦ (2 * q.1 - 2 * q.2) * (h q.1 - h q.2)
    let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hK_cont : ContinuousOn K U :=
      ((continuous_const.mul continuous_fst).sub
        (continuous_const.mul continuous_snd)).continuousOn.mul
        ((hcont.comp (continuous_fst.continuousOn : ContinuousOn Prod.fst U)
          (fun _ hq ↦ hq.1)).sub
          (hcont.comp (continuous_snd.continuousOn : ContinuousOn Prod.snd U)
            (fun _ hq ↦ hq.2)))
    have hK_ne : K (x, y) ≠ 0 := by
      change (2 * x - 2 * y) * (h x - h y) ≠ 0
      exact mul_ne_zero (sub_ne_zero.mpr fun h2 ↦ hxy (by
        have : x = y := by linarith
        rw [this])) (sub_ne_zero.mpr hxy)
    have hS_nhds : (K ⁻¹' {0}ᶜ) ∈ 𝓝 (x, y) :=
      (hK_cont.continuousAt (hU_open.mem_nhds ⟨hx, hy⟩)).preimage_mem_nhds
        (isOpen_ne.mem_nhds hK_ne)
    obtain ⟨u, hu, v, hv, huv_sub⟩ := mem_nhds_prod_iff.mp hS_nhds
    have hσ_pos : ∀ {z : ℝ} {s : Set ℝ}, z ∈ Ioo (0 : ℝ) 1 → s ∈ 𝓝 z → 0 < σ s := by
      intro z s hz hs
      have hsi : s ∩ Ioo (0 : ℝ) 1 ∈ 𝓝 z := Filter.inter_mem hs (isOpen_Ioo.mem_nhds hz)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsi
      have hvol_pos : 0 < volume (ball z ε) := Metric.measure_ball_pos volume z hε
      have hm_le : σ (ball z ε) ≤ σ s := measure_mono (hball.trans inter_subset_left)
      have hsub_Ioo : ball z ε ⊆ Ioo (0 : ℝ) 1 := hball.trans inter_subset_right
      refine lt_of_lt_of_le ?_ hm_le
      dsimp only [σ]
      rw [smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball, inter_eq_self_of_subset_left hsub_Ioo]
      refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos two_pos hB)).ne' ?_
      intro h0
      have hae_w := (lintegral_eq_zero_iff'
        (((continuous_const.sub (continuous_pow 2)).measurable.pow_const
          α).ennreal_ofReal).aemeasurable).mp h0
      have hae_false : ∀ᵐ r ∂volume.restrict (ball z ε), False := by
        filter_upwards [hae_w, ae_restrict_mem measurableSet_ball] with r hr hrb
        have hr_Ioo := hsub_Ioo hrb
        have hpos_r : 0 < (1 - r ^ 2) ^ α :=
          Real.rpow_pos_of_pos (by nlinarith [hr_Ioo.1, hr_Ioo.2]) α
        exact absurd hr (ENNReal.ofReal_pos.mpr hpos_r).ne'
      have hne_bot : (ae (volume.restrict (ball z ε))).NeBot := by
        rw [ae_neBot]; intro hbot
        have := DFunLike.congr_fun hbot univ
        rw [Measure.restrict_apply_univ] at this
        exact hvol_pos.ne' this
      obtain ⟨_, hfalse⟩ := hae_false.exists
      exact hfalse
    have hprod_pos : 0 < (σ.prod σ) (u ×ˢ v) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hσ_pos hx hu).ne' (hσ_pos hy hv).ne'
    have hprod_zero_uv : (σ.prod σ) (u ×ˢ v) = 0 :=
      measure_mono_null (fun q hq ↦ huv_sub hq) (ae_iff.mp hae_zero)
    exact hprod_pos.ne' hprod_zero_uv
  have hlog_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) *
      Real.log ((1 + ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹)) * g.seminorm) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hrat : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹))
        atTop (𝓝 (1 : ℝ)) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv) (by norm_num)).congr fun _ ↦ rfl
      rw [show (1 + (0 : ℝ)) / (1 - 0) = 1 by norm_num] at h
      exact h
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rw [Function.comp_def, Real.log_one] at hlog
    simpa using (hlog.const_mul (1 / 2 : ℝ)).mul_const g.seminorm
  have hm_tend : Tendsto (fun n : ℕ ↦ Complex.diskIntegralMeanLp p₀ ((n : ℝ) + 2)⁻¹ g)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlog_tend
      (fun n ↦ Complex.diskIntegralMeanLp_nonneg p₀ _ g) (fun n ↦ ?_)
    have hn_pos : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ := by positivity
    have hn_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hle_pt : ∀ θ : ℝ,
        ‖g (((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          (1 / 2 : ℝ) * Real.log ((1 + ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹)) *
            g.seminorm := fun θ ↦ by
      set z : ℂ := ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hzn : ‖z‖ = ((n : ℝ) + 2)⁻¹ := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_of_nonneg hn_pos, mul_comm (Complex.I : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_mem : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hn_lt
      simpa [hg0, hzn] using g.norm_sub_zero_le_log_mul_seminorm hz_mem
    have hmean_le :
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖g (((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p₀ ≤
          ((1 / 2 : ℝ) * Real.log ((1 + ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹)) *
            g.seminorm) ^ p₀ := by
      have hcont_g : Continuous (fun θ : ℝ ↦
          ‖g (((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p₀) := by
        refine (g.differentiableOn.continuousOn.comp_continuous ?_ fun θ ↦ ?_).norm.rpow_const
          fun _ ↦ Or.inr hp₀_pos.le
        · exact continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hn_pos,
            mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hn_lt
      have hint_le := intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hcont_g.intervalIntegrable 0 (2 * Real.pi)) (intervalIntegrable_const (μ := volume))
        fun θ _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hle_pt θ) hp₀_pos.le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), _
          ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) *
              ((1 / 2 : ℝ) * Real.log ((1 + ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹)) *
                g.seminorm) ^ p₀) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = ((1 / 2 : ℝ) * Real.log ((1 + ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹)) *
              g.seminorm) ^ p₀ := by field_simp [Real.two_pi_pos.ne']
    rw [diskIntegralMeanLp_eq_intervalIntegral]
    calc ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), _) ^ (1 / p₀)
        ≤ (((1 / 2 : ℝ) * Real.log ((1 + ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹)) *
            g.seminorm) ^ p₀) ^ (1 / p₀) :=
          Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
            (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
              Real.rpow_nonneg (norm_nonneg _) _)) hmean_le (one_div_nonneg.mpr hp₀_pos.le)
      _ = (1 / 2 : ℝ) * Real.log ((1 + ((n : ℝ) + 2)⁻¹) / (1 - ((n : ℝ) + 2)⁻¹)) *
            g.seminorm := by
          rw [← Real.rpow_mul (mul_nonneg (mul_nonneg (by positivity)
            (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith)))
            g.seminorm_nonneg), mul_one_div_cancel hp₀_pos.ne', Real.rpow_one]
  have hh_tend : Tendsto (fun n : ℕ ↦ h ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    have hp1 : 0 < p₀ - 1 := sub_pos.mpr hp₀
    simpa [h, Real.zero_rpow hp1.ne'] using
      hm_tend.rpow_const (p := p₀ - 1) (Or.inr hp1.le)
  have hh_eq_zero : ∀ r ∈ Ioo (0 : ℝ) 1, h r = 0 := fun r hr ↦ by
    have hconst_seq : (fun n : ℕ ↦ h ((n : ℝ) + 2)⁻¹) = fun _ ↦ h r := by
      funext n
      exact hconst_h ((n : ℝ) + 2)⁻¹ ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩ r hr
    rw [hconst_seq] at hh_tend
    exact tendsto_const_nhds_iff.mp hh_tend
  have hm_zero : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.diskIntegralMeanLp p₀ r g = 0 := fun r hr ↦ by
    have hz := hh_eq_zero r hr
    dsimp only [h] at hz
    rwa [Real.rpow_eq_zero (Complex.diskIntegralMeanLp_nonneg p₀ r g)
      (sub_pos.mpr hp₀).ne'] at hz
  have hberg_zero : ‖blochToNormalizedBergman p₀ α hp₀_pos hα' g‖ ^ p₀ = 0 := by
    rw [norm_normalizedBergman_rpow_eq_radial_integral hp₀_pos hα'
      (blochToNormalizedBergman p₀ α hp₀_pos hα' g)]
    have hrad0 :
        ∫ r in Ioo (0 : ℝ) 1,
            2 * r * (1 - r ^ 2) ^ α *
              Complex.diskIntegralMeanLp p₀ r
                (blochToNormalizedBergman p₀ α hp₀_pos hα' g) ^ p₀ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      have hmean_eq :
          Complex.diskIntegralMeanLp p₀ r (blochToNormalizedBergman p₀ α hp₀_pos hα' g) =
            Complex.diskIntegralMeanLp p₀ r g := by
        rw [diskIntegralMeanLp_eq_intervalIntegral, diskIntegralMeanLp_eq_intervalIntegral]
        congr 2
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hmem : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr.2
        rw [blochToNormalizedBergman_apply_of_mem p₀ α hp₀_pos hα' g hmem]
      rw [hmean_eq, hm_zero r hr, Real.zero_rpow hp₀_pos.ne', mul_zero]
    rw [hrad0, mul_zero]
  rw [Real.rpow_eq_zero (blochToNormalizedBergman p₀ α hp₀_pos hα' g).norm_nonneg
    hp₀_pos.ne'] at hberg_zero
  rw [heq] at hberg_zero
  exact hne hberg_zero

private lemma seminorm_eq_zero_of_bergmanNorm_one_zero_eq {g : Complex.DiskBlochSpace}
    (hg0 : g 0 = 0)
    (heq : ‖blochToNormalizedBergman 1 0 zero_lt_one (by norm_num) g‖ = g.seminorm) :
    g.seminorm = 0 := by
  by_contra hne
  have hsem_pos : 0 < g.seminorm := lt_of_le_of_ne g.seminorm_nonneg (Ne.symm hne)
  let _ : Fact (-1 < (0 : ℝ)) := ⟨by norm_num⟩
  let L : ℂ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))
  have hL_int : Integrable L (Complex.normalizedWeightedDiskAreaMeasure 0) := by
    have h1 := (integrable_log_growth_rpow zero_lt_one (by norm_num : (-1 : ℝ) < 0)).sub
      (integrable_const (1 : ℝ))
    refine h1.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.sub_apply, L]
    rw [Real.rpow_one]
    ring
  have hL_val : ∫ z, L z ∂Complex.normalizedWeightedDiskAreaMeasure 0 = 1 := by
    have hα0 : (-1 : ℝ) < 0 := by norm_num
    rw [integral_normalizedWeightedDiskAreaMeasure_eq hα0, smul_eq_mul,
      Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
        ((integrable_normalizedWeightedDiskAreaMeasure_iff hα0).mp hL_int)]
    have hcongr : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ (0 : ℝ) * Real.circleAverage L 0 r =
        ∫ r in Ioo (0 : ℝ) 1, r * Real.log ((1 + r) / (1 - r)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have havg : Real.circleAverage L 0 r = (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
        have hcon : Real.circleAverage L 0 r =
            Real.circleAverage (fun _ : ℂ ↦ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) 0 r :=
          Real.circleAverage_congr_sphere fun w hw ↦ by
            have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hw
            dsimp only [L]; rw [hwn]
        rw [hcon, Real.circleAverage_const]
      rw [Real.rpow_zero, mul_one, havg]; ring
    rw [zero_add, one_mul, hcongr, integral_Ioo_r_mul_log_one_add_div_one_sub]
  have hg_int : Integrable (fun z ↦ ‖g z‖) (Complex.normalizedWeightedDiskAreaMeasure 0) := by
    simpa only [Real.rpow_one] using integrable_norm_rpow_of_bloch zero_lt_one (by norm_num) g
  have hdiff_int : Integrable (fun z ↦ L z * g.seminorm - ‖g z‖)
      (Complex.normalizedWeightedDiskAreaMeasure 0) :=
    (hL_int.mul_const g.seminorm).sub hg_int
  have hdiff_zero :
      ∫ z, (L z * g.seminorm - ‖g z‖) ∂Complex.normalizedWeightedDiskAreaMeasure 0 = 0 := by
    rw [integral_sub (hL_int.mul_const g.seminorm) hg_int, integral_mul_const, hL_val, one_mul]
    have hberg : ∫ z, ‖g z‖ ∂Complex.normalizedWeightedDiskAreaMeasure 0 =
        ‖blochToNormalizedBergman 1 0 zero_lt_one (by norm_num) g‖ := by
      have h1 := norm_normalizedBergman_rpow_eq_integral zero_lt_one
        (blochToNormalizedBergman 1 0 zero_lt_one (by norm_num) g)
      rw [Real.rpow_one] at h1
      rw [h1]
      exact integral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure 0).mono fun z hz ↦ by
        dsimp only
        rw [Real.rpow_one,
          blochToNormalizedBergman_apply_of_mem 1 0 zero_lt_one (by norm_num) g hz])
    rw [hberg, heq, sub_self]
  have hdiff_nn :
      ∀ᵐ z ∂Complex.normalizedWeightedDiskAreaMeasure 0, 0 ≤ L z * g.seminorm - ‖g z‖ :=
    (ae_mem_ball_normalizedWeightedDiskAreaMeasure 0).mono fun z hz ↦ by
      have hbd := g.norm_sub_zero_le_log_mul_seminorm hz
      rw [hg0, sub_zero] at hbd
      exact sub_nonneg.mpr hbd
  have hae_diff :
      (fun z ↦ L z * g.seminorm - ‖g z‖) =ᵐ[Complex.normalizedWeightedDiskAreaMeasure 0] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
  have hcont_L : ContinuousOn L (ball (0 : ℂ) 1) :=
    continuousOn_const.mul (Real.continuousOn_log.comp
      ((continuousOn_const.add continuous_norm.continuousOn).div
        (continuousOn_const.sub continuous_norm.continuousOn)
        fun z hz ↦ (sub_pos.mpr (mem_ball_zero_iff.mp hz)).ne')
      fun z hz ↦ div_ne_zero (by linarith [norm_nonneg z])
        (sub_pos.mpr (mem_ball_zero_iff.mp hz)).ne')
  have heq_ball : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = L z * g.seminorm := fun z hz ↦ by
    have h0 := Measure.eqOn_open_of_ae_eq (ae_ball_of_ae_normalizedWeightedDiskAreaMeasure
      (by norm_num : (-1 : ℝ) < 0) hae_diff) isOpen_ball
      ((hcont_L.mul continuousOn_const).sub g.differentiableOn.continuousOn.norm)
      continuousOn_const hz
    dsimp only [Pi.zero_apply] at h0
    linarith
  have hderiv_nz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      (1 - ‖z‖ ^ 2) * ‖deriv g z‖ = g.seminorm := fun z hz hz0 ↦ by
    have hzr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by rw [norm_div, Complex.norm_of_nonneg hzr.le, div_self hzr.ne']
    have hpath : ∀ t ∈ uIcc (0 : ℝ) ‖z‖, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [uIcc_of_le hzr.le] at ht
      rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_of_nonneg ht.1]
      exact ht.2.trans_lt hz1
    let γ' : ℝ → ℂ := fun t ↦ deriv g ((t : ℂ) * u) * u
    have hγ'_cont : ContinuousOn γ' (Icc (0 : ℝ) ‖z‖) :=
      (g.analyticOnNhd.deriv.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun t ht ↦ hpath t (by rw [uIcc_of_le hzr.le]; exact ht))).mul continuousOn_const
    have hftc : ∫ t in (0 : ℝ)..‖z‖, γ' t = g z := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
        (show HasDerivAt (fun s : ℂ ↦ g (s * u)) (γ' t) (t : ℂ) by
          simpa [Function.comp_def, γ'] using
            (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds
              (hpath t ht))).hasDerivAt.comp (t : ℂ)
              ((hasDerivAt_id (t : ℂ)).mul_const u)).comp_ofReal)
        ((uIcc_of_le hzr.le) ▸ hγ'_cont).intervalIntegrable
      simpa [hg0, mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hzr.ne'), u] using h1
    let rhs : ℝ → ℝ := fun t ↦ g.seminorm * (1 - t ^ 2)⁻¹
    have hrhs_cont : ContinuousOn rhs (Icc (0 : ℝ) ‖z‖) :=
      continuousOn_const.mul (ContinuousOn.inv₀
        (continuous_const.sub (continuous_pow 2)).continuousOn
        fun t ht ↦ by nlinarith [ht.1, ht.2, hz1])
    have hrhs_int : ∫ t in (0 : ℝ)..‖z‖, rhs t = L z * g.seminorm := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) ‖z‖,
          HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) * g.seminorm)
            (rhs t) t := fun t ht ↦ by
        rw [uIcc_of_le hzr.le] at ht
        have h1p : 1 + t ≠ 0 := by linarith [ht.1]
        have h1m : 1 - t ≠ 0 := by linarith [ht.2.trans_lt hz1]
        have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2.trans_lt hz1]
        have hrat : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x))
            ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
          ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h1m
        convert ((hrat.log (div_ne_zero h1p h1m)).const_mul (1 / 2 : ℝ)).mul_const g.seminorm
          using 1
        dsimp only [rhs]
        rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
        field_simp [h1p, h1m]
        ring
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((uIcc_of_le hzr.le) ▸ hrhs_cont).intervalIntegrable
      simpa [L] using h2
    have hpt_le : ∀ t ∈ Icc (0 : ℝ) ‖z‖, ‖γ' t‖ ≤ rhs t := fun t ht ↦ by
      have hmem := hpath t (by rw [uIcc_of_le hzr.le]; exact ht)
      have hle := g.one_sub_sq_mul_norm_deriv_le_seminorm hmem
      rw [norm_mul, hu, mul_one, Complex.norm_of_nonneg ht.1] at hle
      rw [show ‖γ' t‖ = ‖deriv g ((t : ℂ) * u)‖ by simp [γ', hu]]
      dsimp only [rhs]
      rw [← div_eq_mul_inv, le_div_iff₀' (by nlinarith [ht.1, ht.2, hz1])]
      exact hle
    have hdiff_cont : ContinuousOn (fun t ↦ rhs t - ‖γ' t‖) (Icc (0 : ℝ) ‖z‖) :=
      hrhs_cont.sub hγ'_cont.norm
    have hdiff_int0 : ∫ t in (0 : ℝ)..‖z‖, (rhs t - ‖γ' t‖) = 0 := by
      have hge1 : L z * g.seminorm ≤ ∫ t in (0 : ℝ)..‖z‖, ‖γ' t‖ := by
        rw [← heq_ball z hz, ← hftc]
        exact intervalIntegral.norm_integral_le_integral_norm hzr.le
      have hle1 : ∫ t in (0 : ℝ)..‖z‖, ‖γ' t‖ ≤ L z * g.seminorm := by
        rw [← hrhs_int]
        exact intervalIntegral.integral_mono_on hzr.le
          ((uIcc_of_le hzr.le) ▸ hγ'_cont.norm).intervalIntegrable
          ((uIcc_of_le hzr.le) ▸ hrhs_cont).intervalIntegrable
          fun t ht ↦ hpt_le t ht
      rw [intervalIntegral.integral_sub ((uIcc_of_le hzr.le) ▸ hrhs_cont).intervalIntegrable
        ((uIcc_of_le hzr.le) ▸ hγ'_cont.norm).intervalIntegrable, hrhs_int]
      linarith
    have hae_Ioo : (fun t ↦ rhs t - ‖γ' t‖) =ᵐ[volume.restrict (Ioo (0 : ℝ) ‖z‖)] 0 := by
      rw [intervalIntegral.integral_of_le hzr.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hdiff_int0
      exact (setIntegral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          sub_nonneg.mpr (hpt_le t (Ioo_subset_Icc_self ht)))
        (hdiff_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hdiff_int0
    have hIoo_zero : EqOn (fun t ↦ rhs t - ‖γ' t‖) 0 (Ioo (0 : ℝ) ‖z‖) :=
      Measure.eqOn_open_of_ae_eq hae_Ioo isOpen_Ioo (hdiff_cont.mono Ioo_subset_Icc_self)
        continuousOn_const
    have htop : ‖z‖ ∈ closure (Ioo (0 : ℝ) ‖z‖) := by
      rw [closure_Ioo hzr.ne]; exact right_mem_Icc.mpr hzr.le
    have : (𝓝[Ioo (0 : ℝ) ‖z‖] ‖z‖).NeBot := mem_closure_iff_nhdsWithin_neBot.mp htop
    have hcont_at : ContinuousWithinAt (fun t ↦ rhs t - ‖γ' t‖) (Ioo (0 : ℝ) ‖z‖) ‖z‖ :=
      (hdiff_cont ‖z‖ (right_mem_Icc.mpr hzr.le)).mono Ioo_subset_Icc_self
    have h_ev : (fun t ↦ rhs t - ‖γ' t‖) =ᶠ[𝓝[Ioo (0 : ℝ) ‖z‖] ‖z‖] fun _ ↦ 0 :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ hIoo_zero ht
    have hlim_zero : rhs ‖z‖ - ‖γ' ‖z‖‖ = 0 :=
      tendsto_nhds_unique hcont_at.tendsto (tendsto_const_nhds.congr' h_ev.symm)
    have hnorm_eq : ‖deriv g z‖ = g.seminorm * (1 - ‖z‖ ^ 2)⁻¹ := by
      have h1 : ‖γ' ‖z‖‖ = g.seminorm * (1 - ‖z‖ ^ 2)⁻¹ := by
        dsimp only [rhs] at hlim_zero; linarith
      have harg : (‖z‖ : ℂ) * u = z := by
        dsimp only [u]; exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hzr.ne')
      dsimp only [γ'] at h1
      rw [harg, norm_mul, hu, mul_one] at h1
      exact h1
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz1]
    rw [hnorm_eq]; field_simp [h1z.ne']
  have hderiv_all : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv g z‖ = g.seminorm := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      let w : ℕ → ℂ := fun n ↦ (((n : ℝ) + 2)⁻¹ : ℝ)
      have hw_tend : Tendsto w atTop (𝓝 (0 : ℂ)) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa only [one_div] using
            (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa only [Function.comp_def, Complex.ofReal_zero, w] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      have hcont_wt : ContinuousAt (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv g z‖) 0 :=
        (continuousAt_const.sub (continuousAt_id.norm.pow 2)).mul
          (g.analyticOnNhd.deriv.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).norm
      have hval_seq : (fun n : ℕ ↦ (1 - ‖w n‖ ^ 2) * ‖deriv g (w n)‖) = fun _ ↦ g.seminorm := by
        funext n
        have hmem : w n ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]
          exact inv_lt_one_of_one_lt₀ (by linarith)
        have hne_w : w n ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        exact hderiv_nz (w n) hmem hne_w
      have ht := hcont_wt.tendsto.comp hw_tend
      rw [Function.comp_def] at ht
      simp_rw [hval_seq] at ht
      exact (tendsto_const_nhds_iff.mp ht).symm
    · exact hderiv_nz z hz hz0
  exact hne (seminorm_eq_zero_of_one_sub_sq_mul_norm_deriv_eqOn (by norm_num) le_rfl hderiv_all)

/-- Contractivity of the Bloch-to-weighted-Bergman inclusion on the Euler-Beta range: for `0 ≤ α`
and `0 < p ≤ 2 / Real.eulerBeta (1 / 2) (α + 1)`, every `f : Complex.DiskBlochSpace` satisfies
`‖blochToNormalizedBergman p α hp _ f‖ ≤ ‖f‖`. -/
theorem bergmanNorm_le_norm_of_le_two_div_eulerBeta {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p)
    (hp_le : p ≤ 2 / Real.eulerBeta (1 / 2) (α + 1)) (f : Complex.DiskBlochSpace) :
    ‖blochToNormalizedBergman p α hp (by linarith) f‖ ≤ ‖f‖ := by
  have hα' : -1 < α := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hB : 0 < Real.eulerBeta (1 / 2) (α + 1) := Real.eulerBeta_pos (by norm_num) hα1
  set p₀ : ℝ := 2 / Real.eulerBeta (1 / 2) (α + 1)
  have hp₀_ge : 1 ≤ p₀ := one_le_two_div_eulerBeta_half_add_one hα
  have hp₀ : 0 < p₀ := zero_lt_one.trans_le hp₀_ge
  let g : Complex.DiskBlochSpace := f - (f 0) • Complex.DiskBlochSpace.monomial 0
  obtain ⟨hg0, hg_eq, hg_sem, _⟩ := sub_const_zero_properties f
  have hmono : ‖blochToNormalizedBergman p α hp hα' f‖ ≤
      ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖ :=
    norm_le_norm_of_le_exponent hp hp_le hα' _ _ (fun z hz ↦ by simp [hz])
  have hadd : ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖ ≤
      ‖f 0‖ + ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ := by
    have hsplit : blochToNormalizedBergman p₀ α hp₀ hα' f =
        normalizedBergmanConst (p := p₀) hα' (f 0) +
          blochToNormalizedBergman p₀ α hp₀ hα' g := by
      ext z hz
      rw [blochToNormalizedBergman_apply_of_mem p₀ α hp₀ hα' f hz,
        Complex.NormalizedWeightedBergmanSpace.add_apply,
        normalizedBergmanConst_apply_of_mem hα' (f 0) hz,
        blochToNormalizedBergman_apply_of_mem p₀ α hp₀ hα' g hz, hg_eq z hz, add_sub_cancel]
    calc ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖
        = ‖normalizedBergmanConst (p := p₀) hα' (f 0) +
            blochToNormalizedBergman p₀ α hp₀ hα' g‖ := by rw [hsplit]
      _ ≤ ‖normalizedBergmanConst (p := p₀) hα' (f 0)‖ +
            ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ :=
          norm_normalizedBergman_add_le hp₀_ge hα' _ _
      _ = ‖f 0‖ + ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ := by
          rw [norm_normalizedBergmanConst hp₀ hα' (f 0)]
  have hg_le : ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ ≤ f.seminorm := by
    have h1 : ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ ≤
        (Real.eulerBeta (1 / 2) (α + 1) / 2) * p₀ * g.seminorm :=
      bergmanNorm_le_eulerBeta_mul_seminorm hp₀_ge hα' hg0
    rw [hg_sem] at h1
    refine h1.trans_eq ?_
    dsimp only [p₀]; field_simp [hB.ne']
  calc ‖blochToNormalizedBergman p α hp hα' f‖
      ≤ ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖ := hmono
    _ ≤ ‖f 0‖ + ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ := hadd
    _ ≤ ‖f 0‖ + f.seminorm := add_le_add_right hg_le _
    _ = ‖f‖ := f.norm_eq_norm_zero_add_seminorm.symm

/-- Equality characterization on the Euler-Beta contractivity range: for `0 ≤ α` and
`0 < p ≤ 2 / Real.eulerBeta (1 / 2) (α + 1)`, `‖blochToNormalizedBergman p α hp _ f‖ = ‖f‖`
holds if and only if `f` is constant on `Metric.ball (0 : ℂ) 1`. -/
theorem bergmanNorm_eq_norm_iff_of_le_two_div_eulerBeta {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p)
    (hp_le : p ≤ 2 / Real.eulerBeta (1 / 2) (α + 1)) (f : Complex.DiskBlochSpace) :
    ‖blochToNormalizedBergman p α hp (by linarith) f‖ = ‖f‖ ↔
      ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
  have hα' : -1 < α := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hB : 0 < Real.eulerBeta (1 / 2) (α + 1) := Real.eulerBeta_pos (by norm_num) hα1
  set p₀ : ℝ := 2 / Real.eulerBeta (1 / 2) (α + 1)
  have hp₀_ge : 1 ≤ p₀ := one_le_two_div_eulerBeta_half_add_one hα
  have hp₀ : 0 < p₀ := zero_lt_one.trans_le hp₀_ge
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · let g : Complex.DiskBlochSpace := f - (f 0) • Complex.DiskBlochSpace.monomial 0
    obtain ⟨hg0, hg_eq, hg_sem, _⟩ := sub_const_zero_properties f
    have hmono : ‖blochToNormalizedBergman p α hp hα' f‖ ≤
        ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖ :=
      norm_le_norm_of_le_exponent hp hp_le hα' _ _ (fun z hz ↦ by simp [hz])
    have hadd : ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖ ≤
        ‖f 0‖ + ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ := by
      have hsplit : blochToNormalizedBergman p₀ α hp₀ hα' f =
          normalizedBergmanConst (p := p₀) hα' (f 0) +
            blochToNormalizedBergman p₀ α hp₀ hα' g := by
        ext z hz
        rw [blochToNormalizedBergman_apply_of_mem p₀ α hp₀ hα' f hz,
          Complex.NormalizedWeightedBergmanSpace.add_apply,
          normalizedBergmanConst_apply_of_mem hα' (f 0) hz,
          blochToNormalizedBergman_apply_of_mem p₀ α hp₀ hα' g hz, hg_eq z hz, add_sub_cancel]
      calc ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖
          = ‖normalizedBergmanConst (p := p₀) hα' (f 0) +
              blochToNormalizedBergman p₀ α hp₀ hα' g‖ := by rw [hsplit]
        _ ≤ ‖normalizedBergmanConst (p := p₀) hα' (f 0)‖ +
              ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ :=
            norm_normalizedBergman_add_le hp₀_ge hα' _ _
        _ = ‖f 0‖ + ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ := by
            rw [norm_normalizedBergmanConst hp₀ hα' (f 0)]
    have hg_le : ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ ≤ g.seminorm := by
      have h1 : ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ ≤
          (Real.eulerBeta (1 / 2) (α + 1) / 2) * p₀ * g.seminorm :=
        bergmanNorm_le_eulerBeta_mul_seminorm hp₀_ge hα' hg0
      refine h1.trans_eq ?_
      dsimp only [p₀]; field_simp [hB.ne']
    have hf_norm : ‖f‖ = ‖f 0‖ + g.seminorm := by
      rw [f.norm_eq_norm_zero_add_seminorm, hg_sem]
    have hp₀_le : ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖ ≤ ‖f‖ :=
      bergmanNorm_le_norm_of_le_two_div_eulerBeta hα hp₀ le_rfl f
    have heq_p₀ : ‖blochToNormalizedBergman p₀ α hp₀ hα' f‖ = ‖f‖ :=
      le_antisymm hp₀_le (heq ▸ hmono)
    have heq_g : ‖blochToNormalizedBergman p₀ α hp₀ hα' g‖ = g.seminorm := by linarith
    have hg_sem0 : g.seminorm = 0 := by
      rcases hα.eq_or_lt with rfl | hα_pos
      · have hp₀1 : p₀ = 1 := by
          dsimp only [p₀]; rw [zero_add, eulerBeta_half_one]; norm_num
        have heq_g1 : ‖blochToNormalizedBergman 1 0 zero_lt_one (by norm_num) g‖ = g.seminorm := by
          have hle1 : ‖blochToNormalizedBergman 1 0 zero_lt_one (by norm_num) g‖ ≤
              ‖blochToNormalizedBergman p₀ 0 hp₀ hα' g‖ :=
            norm_le_norm_of_le_exponent zero_lt_one hp₀1.ge hα' _ _ (fun z hz ↦ by simp [hz])
          have hle2 : ‖blochToNormalizedBergman p₀ 0 hp₀ hα' g‖ ≤
              ‖blochToNormalizedBergman 1 0 zero_lt_one (by norm_num) g‖ :=
            norm_le_norm_of_le_exponent hp₀ hp₀1.le hα' _ _ (fun z hz ↦ by simp [hz])
          linarith
        exact seminorm_eq_zero_of_bergmanNorm_one_zero_eq hg0 heq_g1
      · exact seminorm_eq_zero_of_bergmanNorm_zero_eq_alpha_pos hα_pos hg0 heq_g
    exact eq_const_on_ball_of_seminorm_eq_zero (hg_sem ▸ hg_sem0)
  · have hsem0 : f.seminorm = 0 := seminorm_eq_zero_of_const_on_ball hc
    have hf0 : f 0 = c := hc 0 (mem_ball_self zero_lt_one)
    have hnorm : ‖f‖ = ‖c‖ := by rw [f.norm_eq_norm_zero_add_seminorm, hsem0, hf0, add_zero]
    have hberg : ‖blochToNormalizedBergman p α hp hα' f‖ = ‖c‖ := by
      have hconst : blochToNormalizedBergman p α hp hα' f =
          normalizedBergmanConst (p := p) hα' c := by
        ext z hz
        rw [blochToNormalizedBergman_apply_of_mem p α hp hα' f hz,
          normalizedBergmanConst_apply_of_mem hα' c hz, hc z hz]
      rw [hconst, norm_normalizedBergmanConst hp hα' c]
    rw [hnorm, hberg]

/-- Exact Bloch-to-weighted-Bergman inclusion norm on the Euler-Beta contractivity range: for
`0 ≤ α` and `0 < p ≤ 2 / Real.eulerBeta (1 / 2) (α + 1)`, `blochBergmanNorm α p = 1`. -/
theorem blochBergmanNorm_eq_one_of_le_two_div_eulerBeta {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p)
    (hp_le : p ≤ 2 / Real.eulerBeta (1 / 2) (α + 1)) : blochBergmanNorm α p = 1 := by
  have hα' : -1 < α := by linarith
  refine le_antisymm ?_ (one_le_blochBergmanNorm hp hα')
  rw [blochBergmanNorm_le_iff hp hα']
  intro f hf
  exact (bergmanNorm_le_norm_of_le_two_div_eulerBeta hα hp hp_le f).trans hf

end Contractive1

end Papers.arxiv_2107_11315
