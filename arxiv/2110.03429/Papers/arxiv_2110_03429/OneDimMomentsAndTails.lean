module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03429.GrandLebesgueTails
public import PaperLib.Probability.Moments.Rosenthal

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Moment Asymptotics and Uniform Tail Bounds under MDT

This module formalizes Section 2 of M. R. Formica, E. Ostrovsky, and L. Sirota,
*Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails*
(`arXiv:2110.03429v1`), proving Proposition 2.1 (Eq. (11)) and Theorem 2.1
(Eq. (14) and Eq. (12)) in both the $\gamma > -1$ and corrected
general $\gamma \in \mathbb{R}$ formulations, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_03429.uniform_eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one`,
  `Papers.arxiv_2110_03429.eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one`,
  `Papers.arxiv_2110_03429.thetaProfile_le_mul_eLpNorm_rpow_of_gt_neg_one`,
  `Papers.arxiv_2110_03429.eLpNorm_rpow_le_mul_thetaProfileCorrected`,
  `Papers.arxiv_2110_03429.eLpNorm_rpow_le_mul_thetaProfile_of_lt_neg_one_bddBelow`,
  `Papers.arxiv_2110_03429.eLpNorm_rpow_le_mul_thetaProfile_of_eq_neg_one_bddBelow_near_beta`:
  Proposition 2.1 moment profile bounds for $\gamma > -1$, $\gamma = -1$, and $\gamma < -1$.
- `Papers.arxiv_2110_03429.iSup_normedSum_eLpNorm_rpow_le`,
  `Papers.arxiv_2110_03429.theorem_2_1_of_gt_neg_one`,
  `Papers.arxiv_2110_03429.theorem_2_1_corrected`: Theorem 2.1 uniform moment and regional
  Young-Fenchel tail estimates for normed sums $S_n$.

## Source correspondence

- `main.tex` (`arXiv:2110.03429v1`): Section 2 Proposition 2.1
  (Eq. (11)) and Theorem 2.1 (Eq. (14) and Eq. (12)).
-/

public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

section MomentBridge

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_potter_bound_Ioi {V : ℝ → ℝ}
    (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, (∀ x ≥ T, 0 < V x) ∧
      ∀ x ≥ T, ∀ y ≥ T, V y / V x ≤ 2 * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  let V₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).piecewise V 0
  have hV₀_sv : Asymptotics.IsSlowlyVarying V₀ :=
    hV_sv.congr ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by simp [V₀, hy])
  obtain ⟨T, hT_pos_gt, hT_pos, hpotter⟩ := hV₀_sv.exists_potter_bound
    (hV_cont.measurable_piecewise continuousOn_const measurableSet_Ioi)
    (by norm_num : (1 : ℝ) < 2) hδ
  refine ⟨T, hT_pos_gt, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa [V₀, hT_pos_gt.trans_le hx] using hT_pos x hx
  · simpa [V₀, hT_pos_gt.trans_le hx, hT_pos_gt.trans_le hy] using hpotter x hx y hy

private lemma continuousOn_rpow_mul_sv {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Ioi 0))
    {a b α : ℝ} (ha : 0 < a) :
    ContinuousOn (fun y : ℝ ↦ y ^ α * V y) (Set.Icc a b) :=
  ((continuousOn_id (s := Set.Icc a b)).rpow_const fun _ hy ↦
      Or.inl (ha.trans_le hy.1).ne').mul
    (hV_cont.mono fun _ hy ↦ ha.trans_le hy.1)

private lemma integrableOn_inv_mul_sv_Ioo {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Ioi 0))
    (b : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y⁻¹ * V y) (Set.Ioo (1 : ℝ) b) := by
  have hcc : ContinuousOn (fun y : ℝ ↦ y⁻¹ * V y) (Set.Icc 1 b) :=
    ((continuousOn_id (s := Set.Icc (1 : ℝ) b)).inv₀ fun _ hy ↦
        (zero_lt_one.trans_le hy.1).ne').mul
      (hV_cont.mono fun _ hy ↦ zero_lt_one.trans_le hy.1)
  exact hcc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma memLp_of_eLpNorm_rpow_le {μ : Measure Ω} {ξ : Ω → ℝ} {p B : ℝ}
    (hp : 0 < p) (hle : (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal B) :
    MemLp ξ (ENNReal.ofReal p) μ := by
  refine memLp_iff.mpr (lt_of_not_ge fun htop ↦ ?_)
  rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hp] at hle
  exact not_lt_of_ge hle ENNReal.ofReal_lt_top

private lemma gamma_scaled_pt {s α y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    Real.exp (-s * y) * y ^ (α - 1) =
      s ^ (-(α - 1)) * (Real.exp (-(s * y)) * (s * y) ^ (α - 1)) := by
  have hsr : s ^ (-(α - 1)) * s ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hs.le hy.le, show -(s * y) = -s * y by ring]
  calc Real.exp (-s * y) * y ^ (α - 1)
      = (s ^ (-(α - 1)) * s ^ (α - 1)) * (Real.exp (-s * y) * y ^ (α - 1)) := by rw [hsr, one_mul]
    _ = s ^ (-(α - 1)) * (Real.exp (-s * y) * (s ^ (α - 1) * y ^ (α - 1))) := by ring

private lemma integrableOn_gamma_scaled {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * y ^ (α - 1)) (Set.Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y)) * (s * y) ^ (α - 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun z : ℝ ↦ Real.exp (-z) * z ^ (α - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hα)
  exact IntegrableOn.congr_fun (h1.const_mul (s ^ (-(α - 1))))
    (fun _ hy ↦ (gamma_scaled_pt hs hy).symm) measurableSet_Ioi

private lemma integral_gamma_scaled {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-s * y) * y ^ (α - 1) = s ^ (-α) * Real.Gamma α := by
  have hsub := integral_comp_mul_left_Ioi (g := fun z : ℝ ↦ Real.exp (-z) * z ^ (α - 1)) 0 hs
  rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hα] at hsub
  have heq : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-s * y) * y ^ (α - 1) =
      s ^ (-(α - 1)) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(s * y)) * (s * y) ^ (α - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ gamma_scaled_pt hs hy
  rw [heq, hsub, ← mul_assoc, ← Real.rpow_neg_one s, ← Real.rpow_add hs,
    show -(α - 1) + -1 = -α by ring]

private lemma lintegral_Ioc_rpow_tailProb_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℝ) {β p : ℝ} (hp2 : 2 ≤ p) (hpβ : p ≤ β) :
    ∫⁻ x in Set.Ioc (0 : ℝ) (Real.exp 1),
      ENNReal.ofReal (x ^ (p - 1)) * ENNReal.ofReal (tailProb μ ξ x) ≤
      ENNReal.ofReal ((Real.exp 1) ^ β) := by
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hle : ∫⁻ x in Set.Ioc (0 : ℝ) (Real.exp 1),
      ENNReal.ofReal (x ^ (p - 1)) * ENNReal.ofReal (tailProb μ ξ x) ≤
      ∫⁻ _ in Set.Ioc (0 : ℝ) (Real.exp 1), ENNReal.ofReal ((Real.exp 1) ^ (β - 1)) := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
    have h12 : x ^ (p - 1) ≤ (Real.exp 1) ^ (β - 1) :=
      (Real.rpow_le_rpow hx.1.le hx.2 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le he1 (by linarith))
    exact (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (tailProb_le_one μ ξ x))).trans
      (ENNReal.ofReal_le_ofReal h12)
  refine hle.trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos 1).le _)]
  congr 1
  calc (Real.exp 1) ^ (β - 1) * Real.exp 1
      = (Real.exp 1) ^ (β - 1) * (Real.exp 1) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (Real.exp 1) ^ β := by rw [← Real.rpow_add (Real.exp_pos 1), sub_add_cancel]

private lemma integrableOn_exp_rpow_sv_Ioi {s γ : ℝ} (hs : 0 < s)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0)) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * y ^ γ * V y) (Set.Ioi (1 : ℝ)) := by
  obtain ⟨T, _, hVT, hpotter⟩ := exists_potter_bound_Ioi hV_sv hV_cont zero_lt_one
  set T₁ : ℝ := max T 1
  have hT₁_T : T ≤ T₁ := le_max_left T 1
  have hT₁_one : 1 ≤ T₁ := le_max_right T 1
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_one
  have hVT₁_pos : 0 < V T₁ := hVT T₁ hT₁_T
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT₁_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    have hexp : ContinuousOn (fun y : ℝ ↦ Real.exp (-s * y)) (Set.Icc 1 T₁) :=
      ((continuous_const.mul continuous_id : Continuous fun y : ℝ ↦ -s * y).rexp).continuousOn
    exact ((hexp.mul (continuousOn_rpow_mul_sv hV_cont zero_lt_one)).congr
      fun _ _ ↦ by dsimp; ring).integrableOn_Icc
  · set N : ℕ := Nat.ceil (max (γ + 1) 0)
    set C : ℝ := 2 * V T₁ * T₁⁻¹ * ((Nat.factorial N : ℝ) / (s / 2) ^ N)
    have hdom : IntegrableOn (fun y : ℝ ↦ C * Real.exp (-(s / 2) * y)) (Set.Ioi T₁) := by
      have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun z : ℝ ↦ Real.exp (-z)) T₁
        (by positivity : 0 < s / 2)).mpr (integrableOn_exp_neg_Ioi _)
      exact (h2.congr_fun (fun y _ ↦ by rw [neg_mul]) measurableSet_Ioi).const_mul C
    refine hdom.mono' ?_ ?_
    · have hrpow : AEStronglyMeasurable (fun y : ℝ ↦ y ^ γ) (volume.restrict (Set.Ioi T₁)) :=
        (continuousOn_id.rpow_const fun _ hy ↦
          Or.inl (hT₁_pos.trans hy).ne').aestronglyMeasurable measurableSet_Ioi
      exact ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable.mul hrpow).mul
        ((hV_cont.mono fun _ hy ↦ hT₁_pos.trans hy).aestronglyMeasurable measurableSet_Ioi)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_
      have hy_gt : T₁ < y := hy
      have hy_pos : 0 < y := hT₁_pos.trans hy_gt
      have hpot := hpotter T₁ hT₁_T y (hT₁_T.trans hy_gt.le)
      rw [div_le_iff₀ hVT₁_pos,
        Asymptotics.max_rpow_eq_of_one_le ((one_le_div hT₁_pos).mpr hy_gt.le) zero_lt_one,
        Real.rpow_one] at hpot
      have hy_pow : y ^ (γ + 1) ≤
          ((Nat.factorial N : ℝ) / (s / 2) ^ N) * Real.exp ((s / 2) * y) := by
        have h1 : y ^ (γ + 1) ≤ (y ^ N : ℝ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (hT₁_one.trans hy_gt.le)
            ((le_max_left (γ + 1) 0).trans (Nat.le_ceil _))
        have h2 : (s / 2 * y) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp ((s / 2) * y) :=
          Real.pow_div_factorial_le_exp (s / 2 * y) (by positivity) N
        rw [mul_pow] at h2
        have hs' : 0 < (s / 2) ^ N := by positivity
        refine h1.trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hs']
        calc y ^ N * (s / 2) ^ N = (s / 2) ^ N * y ^ N := mul_comm _ _
          _ ≤ Real.exp ((s / 2) * y) * (Nat.factorial N : ℝ) :=
              (div_le_iff₀ (by positivity)).mp h2
          _ = (Nat.factorial N : ℝ) * Real.exp ((s / 2) * y) := mul_comm _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg hy_pos.le _)) (hVT y (hT₁_T.trans hy_gt.le)).le)]
      calc Real.exp (-s * y) * y ^ γ * V y
          ≤ Real.exp (-s * y) * y ^ γ * (2 * (y / T₁) * V T₁) := by gcongr
        _ = (2 * V T₁ * T₁⁻¹) * Real.exp (-s * y) * (y ^ γ * y ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (2 * V T₁ * T₁⁻¹) * Real.exp (-s * y) * y ^ (γ + 1) := by
            rw [← Real.rpow_add hy_pos]
        _ ≤ (2 * V T₁ * T₁⁻¹) * Real.exp (-s * y) *
              (((Nat.factorial N : ℝ) / (s / 2) ^ N) * Real.exp ((s / 2) * y)) := by gcongr
        _ = C * (Real.exp (-s * y) * Real.exp ((s / 2) * y)) := by dsimp [C]; ring
        _ = C * Real.exp (-(s / 2) * y) := by
            rw [← Real.exp_add, show -s * y + s / 2 * y = -(s / 2) * y by ring]

private lemma integral_Ioi_mdt_eq_exp {β γ p : ℝ} (V : ℝ → ℝ) :
    ∫ x in Set.Ioi (Real.exp 1), x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x) =
      ∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y := by
  rw [← integral_comp_exp_Ioi
    (fun x : ℝ ↦ x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x)) (1 : ℝ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [smul_eq_mul, Real.log_exp, ← Real.exp_mul]
  calc Real.exp y * (Real.exp (y * (p - 1 - β)) * y ^ γ * V y)
      = (Real.exp y * Real.exp (y * (p - 1 - β))) * y ^ γ * V y := by ring
    _ = Real.exp (-(β - p) * y) * y ^ γ * V y := by
        rw [← Real.exp_add, show y + y * (p - 1 - β) = -(β - p) * y by ring]

private lemma ofReal_integral_abs_rpow_eq_eLpNorm_rpow {μ : Measure Ω} [IsFiniteMeasure μ]
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) {p : ℝ} (hp : 0 < p)
    (hmem : MemLp ξ (ENNReal.ofReal p) μ) :
    ENNReal.ofReal (∫ ω, |ξ ω| ^ p ∂μ) = (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p := by
  have hint_p : Integrable (fun ω ↦ |ξ ω| ^ p) μ := by
    have h1 := (hmem.norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).integrable
      le_rfl
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using h1
  rw [ofReal_integral_eq_lintegral_ofReal hint_p (Eventually.of_forall fun _ ↦ by positivity),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hξ.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma eLpNorm_rpow_le_of_exp_integral_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) {β γ : ℝ} {V : ℝ → ℝ} (hmdt : HasMDT μ ξ β γ V)
    {p B : ℝ} (hp2 : 2 ≤ p) (hpβ : p < β) (hB : 0 ≤ B)
    (hintB : 1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y ≤ B) :
    (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (β * (Real.exp 1) ^ β * B) ∧
      MemLp ξ (ENNReal.ofReal p) μ ∧
      ∫ ω, |ξ ω| ^ p ∂μ ≤ β * (Real.exp 1) ^ β * B := by
  have hp_pos : 0 < p := by linarith
  have hβ_pos : 0 < β := by linarith [hmdt.two_lt_beta]
  have hint_exp := integrableOn_exp_rpow_sv_Ioi (γ := γ) (sub_pos.mpr hpβ)
    hmdt.isSlowlyVarying hmdt.continuousOn
  have htail_eq := integral_Ioi_mdt_eq_exp (β := β) (γ := γ) (p := p) V
  have htail_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (Real.exp 1))]
      fun x : ℝ ↦ x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
    have hlog_pos : 0 < Real.log x := Real.log_pos ((Real.one_le_exp zero_le_one).trans_lt hx)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ((Real.exp_pos 1).trans hx).le _)
      (Real.rpow_nonneg hlog_pos.le _)) (hmdt.pos hlog_pos).le
  have hint_x : IntegrableOn
      (fun x : ℝ ↦ x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x))
      (Set.Ioi (Real.exp 1)) := by
    refine ((integrableOn_comp_exp_Ioi
      (fun x : ℝ ↦ x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x)) (1 : ℝ)).mp ?_)
    refine hint_exp.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, Real.log_exp, ← Real.exp_mul]
    calc Real.exp (-(β - p) * y) * y ^ γ * V y
        = (Real.exp y * Real.exp (y * (p - 1 - β))) * y ^ γ * V y := by
          rw [← Real.exp_add, show -(β - p) * y = y + y * (p - 1 - β) by ring]
      _ = Real.exp y * (Real.exp (y * (p - 1 - β)) * y ^ γ * V y) := by ring
  have hIoi_le : ∫⁻ x in Set.Ioi (Real.exp 1),
      ENNReal.ofReal (x ^ (p - 1)) * ENNReal.ofReal (tailProb μ ξ x) ≤
      ENNReal.ofReal (∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y) := by
    calc ∫⁻ x in Set.Ioi (Real.exp 1),
          ENNReal.ofReal (x ^ (p - 1)) * ENNReal.ofReal (tailProb μ ξ x)
        ≤ ∫⁻ x in Set.Ioi (Real.exp 1),
            ENNReal.ofReal (x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
          have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc x ^ (p - 1) * tailProb μ ξ x
              ≤ x ^ (p - 1) * (x ^ (-β) * (Real.log x) ^ γ * V (Real.log x)) :=
                mul_le_mul_of_nonneg_left (hmdt.tailProb_le hx.le) (Real.rpow_nonneg hx_pos.le _)
            _ = (x ^ (p - 1) * x ^ (-β)) * (Real.log x) ^ γ * V (Real.log x) := by ring
            _ = x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x) := by
                rw [← Real.rpow_add hx_pos, show p - 1 + -β = p - 1 - β by ring]
      _ = ENNReal.ofReal (∫ x in Set.Ioi (Real.exp 1),
            x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_x htail_nn).symm
      _ = ENNReal.ofReal (∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y) := by
          rw [htail_eq]
  have heβ_ge1 : (1 : ℝ) ≤ (Real.exp 1) ^ β :=
    Real.one_le_rpow (Real.one_le_exp zero_le_one) hβ_pos.le
  have hint_exp_nn : 0 ≤ ∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y := by
    rw [← htail_eq]; exact integral_nonneg_of_ae htail_nn
  have hnorm_pow : (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p ≤
      ENNReal.ofReal (β * (Real.exp 1) ^ β * B) := by
    rw [eLpNorm_rpow_eq_lintegral_tailProb hξ hp_pos,
      ← Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le]
    calc ENNReal.ofReal p *
          ∫⁻ x in Set.Ioc (0 : ℝ) (Real.exp 1) ∪ Set.Ioi (Real.exp 1),
            ENNReal.ofReal (x ^ (p - 1)) * ENNReal.ofReal (tailProb μ ξ x)
        ≤ ENNReal.ofReal p * (ENNReal.ofReal ((Real.exp 1) ^ β) +
            ENNReal.ofReal (∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y)) := by
          gcongr
          exact (lintegral_union_le _ _ _).trans
            (add_le_add (lintegral_Ioc_rpow_tailProb_le ξ hp2 hpβ.le) hIoi_le)
      _ = ENNReal.ofReal (p * ((Real.exp 1) ^ β +
            ∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y)) := by
          rw [← ENNReal.ofReal_add (by positivity) hint_exp_nn, ← ENNReal.ofReal_mul hp_pos.le]
      _ ≤ ENNReal.ofReal (β * (Real.exp 1) ^ β * B) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (Real.exp 1) ^ β +
              ∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y ≤
              (Real.exp 1) ^ β * B := by nlinarith
          calc p * ((Real.exp 1) ^ β +
                ∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y)
              ≤ β * ((Real.exp 1) ^ β * B) := by gcongr
            _ = β * (Real.exp 1) ^ β * B := by ring
  have hmem := memLp_of_eLpNorm_rpow_le hp_pos hnorm_pow
  exact ⟨hnorm_pow, hmem, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_abs_rpow_eq_eLpNorm_rpow hξ hp_pos hmem).trans_le hnorm_pow)⟩

private lemma eLpNorm_rpow_le_of_exp_integral_family {Z : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ}
    (hη : ∀ z, AEMeasurable (η z) μ) {β γ : ℝ} {V θ : ℝ → ℝ}
    (hmdt : ∀ z, HasMDT μ (η z) β γ V) (hβ : 2 < β)
    (hθ_nn : ∀ p ∈ Set.Ico (2 : ℝ) β, 0 ≤ θ p) {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ p ∈ Set.Ico (2 : ℝ) β,
      1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-(β - p) * y) * y ^ γ * V y ≤ C₀ * θ p) :
    ∃ C > 0, ∀ z : Z, ∀ p ∈ Set.Ico (2 : ℝ) β,
      ∫ ω, |η z ω| ^ p ∂μ ≤ C * θ p ∧
        (eLpNorm (η z) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (C * θ p) ∧
        MemLp (η z) (ENNReal.ofReal p) μ := by
  have hβ_pos : 0 < β := by linarith
  refine ⟨β * (Real.exp 1) ^ β * C₀, by positivity, fun z p hp ↦ ?_⟩
  obtain ⟨hnorm, hmem, hint⟩ := eLpNorm_rpow_le_of_exp_integral_bound (hη z) (hmdt z) hp.1 hp.2
    (mul_nonneg hC₀_pos.le (hθ_nn p hp)) (hC₀ p hp)
  exact ⟨by simpa [mul_assoc] using hint, by simpa [mul_assoc] using hnorm, hmem⟩

end MomentBridge

section Proposition2_1

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exp_integral_bound_of_gt_neg_one {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0))
    (hV_pos : ∀ y > 0, 0 < V y) :
    ∃ C > 0, ∀ s ∈ Set.Ioc (0 : ℝ) (β - 2),
      1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y ≤
        C * (s ^ (-γ - 1) * V (1 / s)) := by
  set δ : ℝ := (γ + 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨T, _, _, hpotter⟩ := exists_potter_bound_Ioi hV_sv hV_cont hδ
  set T₁ : ℝ := max (max T 1) (1 / (β - 2))
  have hT₁_T : T ≤ T₁ := (le_max_left T 1).trans (le_max_left _ _)
  have hT₁_one : 1 ≤ T₁ := (le_max_right T 1).trans (le_max_left _ _)
  have hT₁_bp : 1 / (β - 2) ≤ T₁ := le_max_right _ _
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_one
  have hint_loc : IntegrableOn (fun y : ℝ ↦ y ^ γ * V y) (Set.Ioc (1 : ℝ) T₁) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (continuousOn_rpow_mul_sv hV_cont zero_lt_one).integrableOn_Icc
  set M_loc : ℝ := ∫ y in Set.Ioc (1 : ℝ) T₁, y ^ γ * V y
  have hM_loc_nn : 0 ≤ M_loc := setIntegral_nonneg measurableSet_Ioc fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hy.1).le _)
      (hV_pos y (zero_lt_one.trans hy.1)).le
  set c_T : ℝ := V T₁ / (2 * T₁ ^ (-δ))
  have hc_T_pos : 0 < c_T := by have := hV_pos T₁ hT₁_pos; positivity
  set C_small : ℝ := (1 + M_loc) / (c_T * (β - 2) ^ (-γ - 1 + δ))
  have hC_small_pos : 0 < C_small := by positivity
  have hg_pos1 : 0 < Real.Gamma (γ + δ + 1) := Real.Gamma_pos_of_pos (by dsimp [δ]; linarith)
  have hg_pos2 : 0 < Real.Gamma (γ - δ + 1) := Real.Gamma_pos_of_pos (by dsimp [δ]; linarith)
  set C_gam : ℝ := 2 * (Real.Gamma (γ + δ + 1) + Real.Gamma (γ - δ + 1))
  have hC_gam_pos : 0 < C_gam := by positivity
  set s₁ : ℝ := 1 / T₁
  have hs₁_pos : 0 < s₁ := one_div_pos.mpr hT₁_pos
  set M_comp : ℝ := 1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s₁ * y) * y ^ γ * V y
  have hM_comp_pos : 0 < M_comp := by
    have hnn : 0 ≤ ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s₁ * y) * y ^ γ * V y :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦ mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_lt_one.trans hy).le _))
        (hV_pos y (zero_lt_one.trans hy)).le
    linarith
  have hbp_pos : 0 < β - 2 := by linarith
  obtain ⟨y_min, hy_min_mem, hy_min_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨1 / (β - 2), Set.left_mem_Icc.mpr hT₁_bp⟩
    (continuousOn_rpow_mul_sv (α := γ + 1) hV_cont (one_div_pos.mpr hbp_pos))
  set m₀ : ℝ := y_min ^ (γ + 1) * V y_min
  have hm₀_pos : 0 < m₀ := mul_pos
    (Real.rpow_pos_of_pos ((one_div_pos.mpr hbp_pos).trans_le hy_min_mem.1) _)
    (hV_pos y_min ((one_div_pos.mpr hbp_pos).trans_le hy_min_mem.1))
  refine ⟨max (C_small + C_gam) (M_comp / m₀), by positivity, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have hs_le : s ≤ β - 2 := hs.2
  set y₀ : ℝ := 1 / s
  have hy₀_pos : 0 < y₀ := one_div_pos.mpr hs_pos
  have hint_all := integrableOn_exp_rpow_sv_Ioi (γ := γ) hs_pos hV_sv hV_cont
  have hprod_nn : 0 ≤ s ^ (-γ - 1) * V y₀ :=
    mul_nonneg (Real.rpow_nonneg hs_pos.le _) (hV_pos y₀ hy₀_pos).le
  by_cases hy₀T : T₁ ≤ y₀
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hT₁_one, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hT₁_one))]
    have hpart1 : ∫ y in Set.Ioc (1 : ℝ) T₁, Real.exp (-s * y) * y ^ γ * V y ≤ M_loc := by
      refine setIntegral_mono_on (hint_all.mono_set Set.Ioc_subset_Ioi_self) hint_loc
        measurableSet_Ioc fun y hy ↦ ?_
      have hy_pos : 0 < y := zero_lt_one.trans hy.1
      calc Real.exp (-s * y) * y ^ γ * V y
          ≤ 1 * y ^ γ * V y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith))
                (Real.rpow_nonneg hy_pos.le _))
              (hV_pos y hy_pos).le
        _ = y ^ γ * V y := by rw [one_mul]
    have hpot_T₁ : c_T * s ^ δ ≤ V y₀ := by
      have hpot := hpotter y₀ (hT₁_T.trans hy₀T) T₁ hT₁_T
      rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hT₁_pos hy₀_pos)
          ((div_le_one hy₀_pos).mpr hy₀T) hδ,
        Real.rpow_neg (div_pos hT₁_pos hy₀_pos).le, ← Real.inv_rpow (div_pos hT₁_pos hy₀_pos).le,
        inv_div, Real.div_rpow hy₀_pos.le hT₁_pos.le, div_eq_mul_inv (y₀ ^ δ),
        ← Real.rpow_neg hT₁_pos.le, div_le_iff₀ (hV_pos y₀ hy₀_pos),
        show y₀ ^ δ = s ^ (-δ) by
          dsimp [y₀]; rw [one_div, Real.inv_rpow hs_pos.le, Real.rpow_neg hs_pos.le]] at hpot
      dsimp only [c_T]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hss : s ^ (-δ) * s ^ δ = 1 := by
        rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
      calc V T₁ * s ^ δ
          ≤ (2 * (s ^ (-δ) * T₁ ^ (-δ)) * V y₀) * s ^ δ := by gcongr
        _ = V y₀ * (2 * T₁ ^ (-δ)) := by
            calc (2 * (s ^ (-δ) * T₁ ^ (-δ)) * V y₀) * s ^ δ
                = V y₀ * (2 * T₁ ^ (-δ)) * (s ^ (-δ) * s ^ δ) := by ring
              _ = V y₀ * (2 * T₁ ^ (-δ)) := by rw [hss, mul_one]
    have hsmall_term : 1 + M_loc ≤ C_small * (s ^ (-γ - 1) * V y₀) := by
      have hprof_low : c_T * (β - 2) ^ (-γ - 1 + δ) ≤ s ^ (-γ - 1) * V y₀ := by
        calc c_T * (β - 2) ^ (-γ - 1 + δ)
            ≤ c_T * s ^ (-γ - 1 + δ) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hs_pos hs_le (by dsimp [δ]; linarith)) hc_T_pos.le
          _ = s ^ (-γ - 1) * (c_T * s ^ δ) := by rw [Real.rpow_add hs_pos]; ring
          _ ≤ s ^ (-γ - 1) * V y₀ :=
              mul_le_mul_of_nonneg_left hpot_T₁ (Real.rpow_nonneg hs_pos.le _)
      dsimp only [C_small]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hg1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * y ^ (γ + δ)) (Set.Ioi 0) := by
      simpa [add_sub_cancel_right] using
        integrableOn_gamma_scaled hs_pos (by dsimp [δ]; linarith : 0 < γ + δ + 1)
    have hg2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * y ^ (γ - δ)) (Set.Ioi 0) := by
      simpa [add_sub_cancel_right] using
        integrableOn_gamma_scaled hs_pos (by dsimp [δ]; linarith : 0 < γ - δ + 1)
    have hgam_tail : ∀ α > 0,
        ∫ y in Set.Ioi T₁, Real.exp (-s * y) * y ^ (α - 1) ≤ s ^ (-α) * Real.Gamma α := by
      intro α hα
      refine (setIntegral_mono_set (integrableOn_gamma_scaled hs_pos hα)
        ((ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))
        (ae_of_all _ fun _ hx ↦ Set.Ioi_subset_Ioi hT₁_pos.le hx)).trans_eq
        (integral_gamma_scaled hs_pos hα)
    have hpt : ∀ y ∈ Set.Ioi T₁, Real.exp (-s * y) * y ^ γ * V y ≤
        2 * V y₀ * (s ^ δ * (Real.exp (-s * y) * y ^ (γ + δ)) +
          s ^ (-δ) * (Real.exp (-s * y) * y ^ (γ - δ))) := by
      intro y hy
      have hy_pos : 0 < y := hT₁_pos.trans hy
      have hpot := hpotter y₀ (hT₁_T.trans hy₀T) y (hT₁_T.trans hy.le)
      rw [div_le_iff₀ (hV_pos y₀ hy₀_pos),
        show y / y₀ = s * y by dsimp [y₀]; field_simp [hs_pos.ne']] at hpot
      have hmax_le : max ((s * y) ^ δ) ((s * y) ^ (-δ)) ≤ (s * y) ^ δ + (s * y) ^ (-δ) :=
        max_le (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
          (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))
      calc Real.exp (-s * y) * y ^ γ * V y
          ≤ Real.exp (-s * y) * y ^ γ * (2 * ((s * y) ^ δ + (s * y) ^ (-δ)) * V y₀) := by
            gcongr; exact hpot.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_le (by norm_num)) (hV_pos y₀ hy₀_pos).le)
        _ = 2 * V y₀ * (s ^ δ * (Real.exp (-s * y) * (y ^ γ * y ^ δ)) +
              s ^ (-δ) * (Real.exp (-s * y) * (y ^ γ * y ^ (-δ)))) := by
            rw [Real.mul_rpow hs_pos.le hy_pos.le, Real.mul_rpow hs_pos.le hy_pos.le]; ring
        _ = 2 * V y₀ * (s ^ δ * (Real.exp (-s * y) * y ^ (γ + δ)) +
              s ^ (-δ) * (Real.exp (-s * y) * y ^ (γ - δ))) := by
            rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos, sub_eq_add_neg]
    have hint_rhs : IntegrableOn (fun y : ℝ ↦
        2 * V y₀ * (s ^ δ * (Real.exp (-s * y) * y ^ (γ + δ)) +
          s ^ (-δ) * (Real.exp (-s * y) * y ^ (γ - δ)))) (Set.Ioi T₁) :=
      (((hg1.mono_set (Set.Ioi_subset_Ioi hT₁_pos.le)).const_mul (s ^ δ)).add
        ((hg2.mono_set (Set.Ioi_subset_Ioi hT₁_pos.le)).const_mul (s ^ (-δ)))).const_mul
        (2 * V y₀)
    have hint_mono := setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hT₁_one))
      hint_rhs measurableSet_Ioi hpt
    have hterm1 : s ^ δ * ∫ y in Set.Ioi T₁, Real.exp (-s * y) * y ^ (γ + δ) ≤
        s ^ (-γ - 1) * Real.Gamma (γ + δ + 1) := by
      have h1 := hgam_tail (γ + δ + 1) (by dsimp [δ]; linarith)
      simp only [add_sub_cancel_right] at h1
      calc s ^ δ * ∫ y in Set.Ioi T₁, Real.exp (-s * y) * y ^ (γ + δ)
          ≤ s ^ δ * (s ^ (-(γ + δ + 1)) * Real.Gamma (γ + δ + 1)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs_pos.le _)
        _ = (s ^ δ * s ^ (-(γ + δ + 1))) * Real.Gamma (γ + δ + 1) := by ring
        _ = s ^ (-γ - 1) * Real.Gamma (γ + δ + 1) := by
            rw [← Real.rpow_add hs_pos, show δ + -(γ + δ + 1) = -γ - 1 by ring]
    have hterm2 : s ^ (-δ) * ∫ y in Set.Ioi T₁, Real.exp (-s * y) * y ^ (γ - δ) ≤
        s ^ (-γ - 1) * Real.Gamma (γ - δ + 1) := by
      have h2 := hgam_tail (γ - δ + 1) (by dsimp [δ]; linarith)
      simp only [add_sub_cancel_right] at h2
      calc s ^ (-δ) * ∫ y in Set.Ioi T₁, Real.exp (-s * y) * y ^ (γ - δ)
          ≤ s ^ (-δ) * (s ^ (-(γ - δ + 1)) * Real.Gamma (γ - δ + 1)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs_pos.le _)
        _ = (s ^ (-δ) * s ^ (-(γ - δ + 1))) * Real.Gamma (γ - δ + 1) := by ring
        _ = s ^ (-γ - 1) * Real.Gamma (γ - δ + 1) := by
            rw [← Real.rpow_add hs_pos, show -δ + -(γ - δ + 1) = -γ - 1 by ring]
    have hpart2 : ∫ y in Set.Ioi T₁, Real.exp (-s * y) * y ^ γ * V y ≤
        C_gam * (s ^ (-γ - 1) * V y₀) := by
      refine hint_mono.trans ?_
      rw [integral_const_mul,
        integral_add ((hg1.mono_set (Set.Ioi_subset_Ioi hT₁_pos.le)).const_mul _)
          ((hg2.mono_set (Set.Ioi_subset_Ioi hT₁_pos.le)).const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [C_gam]
      have hVy₀_nn : 0 ≤ V y₀ := (hV_pos y₀ hy₀_pos).le
      nlinarith
    calc 1 + ((∫ y in Set.Ioc 1 T₁, Real.exp (-s * y) * y ^ γ * V y) +
          ∫ y in Set.Ioi T₁, Real.exp (-s * y) * y ^ γ * V y)
        ≤ (C_small + C_gam) * (s ^ (-γ - 1) * V y₀) := by linarith
      _ ≤ max (C_small + C_gam) (M_comp / m₀) * (s ^ (-γ - 1) * V y₀) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hprod_nn
  · push Not at hy₀T
    have hs₁_le_s : s₁ ≤ s := by
      dsimp only [s₁]
      rw [show s = 1 / y₀ by dsimp [y₀]; rw [one_div_one_div]]
      exact one_div_le_one_div_of_le hy₀_pos hy₀T.le
    have hint_le_comp :
        1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y ≤ M_comp := by
      have hmono : ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y ≤
          ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s₁ * y) * y ^ γ * V y := by
        refine setIntegral_mono_on hint_all (integrableOn_exp_rpow_sv_Ioi hs₁_pos hV_sv hV_cont)
          measurableSet_Ioi fun y hy ↦ ?_
        have hy_pos : 0 < y := zero_lt_one.trans hy
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.rpow_nonneg hy_pos.le _))
          (hV_pos y hy_pos).le
      dsimp only [M_comp]; linarith
    have hm₀_le : m₀ ≤ s ^ (-γ - 1) * V y₀ := by
      have hmin := hy_min_le ⟨one_div_le_one_div_of_le hs_pos hs_le, hy₀T.le⟩
      dsimp only [m₀] at hmin ⊢
      refine hmin.trans_eq ?_
      dsimp only [y₀]
      rw [one_div, Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le,
        show -(γ + 1) = -γ - 1 by ring]
    calc 1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y
        ≤ M_comp := hint_le_comp
      _ = (M_comp / m₀) * m₀ := (div_mul_cancel₀ M_comp hm₀_pos.ne').symm
      _ ≤ (M_comp / m₀) * (s ^ (-γ - 1) * V y₀) := by gcongr
      _ ≤ max (C_small + C_gam) (M_comp / m₀) * (s ^ (-γ - 1) * V y₀) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hprod_nn

/-- Proposition 2.1 (Eq. (11), uniform upper bound for $\gamma > -1$): if a family
$\eta_z \in \mathrm{MDT}(\beta, \gamma, V)$ with $\gamma > -1$ shares $(\beta, \gamma, V)$, then
a single constant $C > 0$ depending only on $(\beta, \gamma, V)$ satisfies
$\mathbf{E}|\eta_z|^p \le C \, \theta[\gamma]_{\beta, V}(p)$ for all $z$ and $p \in [2, \beta)$. -/
theorem uniform_eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one {Z : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ}
    (hη : ∀ z, AEMeasurable (η z) μ) {β γ : ℝ} (hγ : -1 < γ) {V : ℝ → ℝ}
    (hmdt : ∀ z, HasMDT μ (η z) β γ V) :
    ∃ C > 0, ∀ z : Z, ∀ p ∈ Set.Ico (2 : ℝ) β,
      ∫ ω, |η z ω| ^ p ∂μ ≤ C * thetaProfile β γ V p ∧
        (eLpNorm (η z) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (C * thetaProfile β γ V p) ∧
        MemLp (η z) (ENNReal.ofReal p) μ := by
  by_cases hZ : Nonempty Z
  · obtain ⟨z₀⟩ := hZ
    have hmdt₀ := hmdt z₀
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := exp_integral_bound_of_gt_neg_one hmdt₀.two_lt_beta hγ
      hmdt₀.isSlowlyVarying hmdt₀.continuousOn (fun _ hy ↦ hmdt₀.pos hy)
    refine eLpNorm_rpow_le_of_exp_integral_family hη hmdt hmdt₀.two_lt_beta
      (fun _ hp ↦ (thetaProfile_pos_of_gt_neg_one hγ (fun _ hy ↦ hmdt₀.pos hy) hp.2).le)
      hC₀_pos fun p hp ↦ ?_
    rw [thetaProfile_of_gt_neg_one hγ V p]
    exact hC₀ (β - p) ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  · exact ⟨1, zero_lt_one, fun z ↦ (hZ ⟨z⟩).elim⟩

/-- Proposition 2.1 (Eq. (11), upper bound for $\gamma > -1$): if
$\xi \in \mathrm{MDT}(\beta, \gamma, V)$ with $\gamma > -1$, then there exists $C > 0$ such
that $\mathbf{E}|\xi|^p \le C \, \theta[\gamma]_{\beta, V}(p)$ for all $p \in [2, \beta)$. -/
theorem eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) {β γ : ℝ} (hγ : -1 < γ) {V : ℝ → ℝ}
    (hmdt : HasMDT μ ξ β γ V) :
    ∃ C > 0, ∀ p ∈ Set.Ico (2 : ℝ) β,
      ∫ ω, |ξ ω| ^ p ∂μ ≤ C * thetaProfile β γ V p ∧
        (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (C * thetaProfile β γ V p) ∧
        MemLp ξ (ENNReal.ofReal p) μ := by
  obtain ⟨C, hC_pos, hC⟩ := uniform_eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one
    (Z := Unit) (fun _ ↦ hξ) hγ (fun _ ↦ hmdt)
  exact ⟨C, hC_pos, fun p hp ↦ hC () p hp⟩

/-- Proposition 2.1 (Eq. (11), sharpness lower bound for $\gamma > -1$): if
$T[\xi](u) \ge c_0 u^{-\beta} (\ln u)^\gamma V(\ln u)$ for $u \ge e$ and $\gamma > -1$, then
$\mathbf{E}|\xi|^p \ge c \, \theta[\gamma]_{\beta, V}(p)$ for all $p \in [2, \beta)$. -/
theorem thetaProfile_le_mul_eLpNorm_rpow_of_gt_neg_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) {β γ : ℝ} (hγ : -1 < γ) {V : ℝ → ℝ}
    (hmdt : HasMDT μ ξ β γ V) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ u ≥ Real.exp 1,
      c₀ * u ^ (-β) * (Real.log u) ^ γ * V (Real.log u) ≤ tailProb μ ξ u) :
    ∃ c > 0, ∀ p ∈ Set.Ico (2 : ℝ) β,
      c * thetaProfile β γ V p ≤ ∫ ω, |ξ ω| ^ p ∂μ := by
  obtain ⟨T, _, _, hpotter⟩ :=
    exists_potter_bound_Ioi hmdt.isSlowlyVarying hmdt.continuousOn zero_lt_one
  set T₁ : ℝ := max (max T 1) (1 / (β - 2))
  have hT₁_T : T ≤ T₁ := (le_max_left T 1).trans (le_max_left _ _)
  have hT₁_one : 1 ≤ T₁ := (le_max_right T 1).trans (le_max_left _ _)
  have hT₁_bp : 1 / (β - 2) ≤ T₁ := le_max_right _ _
  set c_pot : ℝ := 2 * c₀ * Real.exp (-2) * min 1 ((2 : ℝ) ^ γ) / 4
  have hc_pot_pos : 0 < c_pot := by
    have : 0 < min 1 ((2 : ℝ) ^ γ) := lt_min zero_lt_one (by positivity); positivity
  obtain ⟨y_v, hy_v_mem, hy_v_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨1, Set.left_mem_Icc.mpr one_le_two⟩
    (hmdt.continuousOn.mono fun _ hy ↦ zero_lt_one.trans_le hy.1)
  have hVy_v_pos : 0 < V y_v := hmdt.pos (zero_lt_one.trans_le hy_v_mem.1)
  set c_loc : ℝ := 2 * c₀ * Real.exp (-2 * (β - 2)) * min 1 ((2 : ℝ) ^ γ) * V y_v
  have hc_loc_pos : 0 < c_loc := by
    have : 0 < min 1 ((2 : ℝ) ^ γ) := lt_min zero_lt_one (by positivity); positivity
  have hbp_pos : 0 < β - 2 := by linarith [hmdt.two_lt_beta]
  obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ := isCompact_Icc.exists_isMaxOn
    ⟨1 / (β - 2), Set.left_mem_Icc.mpr hT₁_bp⟩
    (continuousOn_rpow_mul_sv (α := γ + 1) hmdt.continuousOn (one_div_pos.mpr hbp_pos))
  set M_prof : ℝ := y_max ^ (γ + 1) * V y_max
  have hM_prof_pos : 0 < M_prof := mul_pos
    (Real.rpow_pos_of_pos ((one_div_pos.mpr hbp_pos).trans_le hy_max_mem.1) _)
    (hmdt.pos ((one_div_pos.mpr hbp_pos).trans_le hy_max_mem.1))
  refine ⟨min c_pot (c_loc / M_prof), by positivity, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := by linarith [hp.1]
  have hs_pos : 0 < β - p := sub_pos.mpr hp.2
  set s : ℝ := β - p
  set y₀ : ℝ := 1 / s
  have hy₀_pos : 0 < y₀ := one_div_pos.mpr hs_pos
  have hint_y := integrableOn_exp_rpow_sv_Ioi (γ := γ) hs_pos hmdt.isSlowlyVarying hmdt.continuousOn
  have hmoment_ge : 2 * c₀ * ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y ≤
      ∫ ω, |ξ ω| ^ p ∂μ := by
    obtain ⟨_, _, hC⟩ := eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one hξ hγ hmdt
    have hmem := (hC p hp).2.2
    have hlint_eq := ofReal_integral_abs_rpow_eq_eLpNorm_rpow hξ hp_pos hmem
    have hint_x : IntegrableOn
        (fun x : ℝ ↦ c₀ * (x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x)))
        (Set.Ioi (Real.exp 1)) := by
      refine ((integrableOn_comp_exp_Ioi
        (fun x : ℝ ↦ x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x)) (1 : ℝ)).mp
        ?_).const_mul c₀
      refine hint_y.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      rw [smul_eq_mul, Real.log_exp, ← Real.exp_mul]
      calc Real.exp (-s * y) * y ^ γ * V y
          = (Real.exp y * Real.exp (y * (p - 1 - β))) * y ^ γ * V y := by
            dsimp [s]; rw [← Real.exp_add, show -(β - p) * y = y + y * (p - 1 - β) by ring]
        _ = Real.exp y * (Real.exp (y * (p - 1 - β)) * y ^ γ * V y) := by ring
    have hnn_x : 0 ≤ᵐ[volume.restrict (Set.Ioi (Real.exp 1))]
        fun x : ℝ ↦ c₀ * (x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
      have hlog_pos : 0 < Real.log x := Real.log_pos ((Real.one_le_exp zero_le_one).trans_lt hx)
      exact mul_nonneg hc₀.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg
        ((Real.exp_pos 1).trans hx).le _) (Real.rpow_nonneg hlog_pos.le _)) (hmdt.pos hlog_pos).le)
    have hsub_le : ENNReal.ofReal
        (2 * c₀ * ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y) ≤
        (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p := by
      rw [eLpNorm_rpow_eq_lintegral_tailProb hξ hp_pos,
        ← integral_Ioi_mdt_eq_exp (β := β) (γ := γ) (p := p) V, mul_assoc, ← integral_const_mul,
        ENNReal.ofReal_mul zero_le_two, ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal hp.1)
        ((setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_).trans
          (lintegral_mono_set (Set.Ioi_subset_Ioi (Real.exp_pos 1).le)))
      have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc c₀ * (x ^ (p - 1 - β) * (Real.log x) ^ γ * V (Real.log x))
          = x ^ (p - 1) * (c₀ * x ^ (-β) * (Real.log x) ^ γ * V (Real.log x)) := by
            rw [show p - 1 - β = (p - 1) + (-β) by ring, Real.rpow_add hx_pos]; ring
        _ ≤ x ^ (p - 1) * tailProb μ ξ x :=
            mul_le_mul_of_nonneg_left (hlow x hx.le) (Real.rpow_nonneg hx_pos.le _)
    have hint_y_nn : 0 ≤ ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (zero_lt_one.trans hy).le _)) (hmdt.pos (zero_lt_one.trans hy)).le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hsub_le.trans_eq hlint_eq.symm)
  have hθ_eq : thetaProfile β γ V p = s ^ (-γ - 1) * V y₀ := thetaProfile_of_gt_neg_one hγ V p
  have hy_nn_Ioi : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
      fun y : ℝ ↦ Real.exp (-s * y) * y ^ γ * V y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (zero_lt_one.trans hy).le _)) (hmdt.pos (zero_lt_one.trans hy)).le
  by_cases hy₀T : T₁ ≤ y₀
  · have hsub_Ioc : Set.Ioc y₀ (2 * y₀) ⊆ Set.Ioi (1 : ℝ) := fun _ hy ↦
      lt_of_le_of_lt (hT₁_one.trans hy₀T) hy.1
    have hlow_pt : ∀ y ∈ Set.Ioc y₀ (2 * y₀),
        Real.exp (-2) * (min 1 ((2 : ℝ) ^ γ) * y₀ ^ γ) * (V y₀ / 4) ≤
          Real.exp (-s * y) * y ^ γ * V y := by
      intro y hy
      have hy_pos : 0 < y := hy₀_pos.trans hy.1
      have hexp_ge : Real.exp (-2) ≤ Real.exp (-s * y) := Real.exp_le_exp.mpr <| by
        have h1 : s * y ≤ s * (2 * y₀) := mul_le_mul_of_nonneg_left hy.2 hs_pos.le
        have h2 : s * (2 * y₀) = 2 := by dsimp only [y₀]; field_simp [hs_pos.ne']
        linarith
      have hy_pow_ge : min 1 ((2 : ℝ) ^ γ) * y₀ ^ γ ≤ y ^ γ := by
        rcases le_total 0 γ with hγ0 | hγ0
        · have h1 := Real.rpow_le_rpow hy₀_pos.le hy.1.le hγ0
          have h2 : min 1 ((2 : ℝ) ^ γ) ≤ 1 := min_le_left _ _
          nlinarith [Real.rpow_pos_of_pos hy₀_pos γ]
        · have h1 := Real.rpow_le_rpow_of_nonpos hy_pos hy.2 hγ0
          have h2 : min 1 ((2 : ℝ) ^ γ) ≤ (2 : ℝ) ^ γ := min_le_right _ _
          rw [Real.mul_rpow two_pos.le hy₀_pos.le] at h1
          nlinarith [Real.rpow_pos_of_pos hy₀_pos γ]
      have hVy_ge : V y₀ / 4 ≤ V y := by
        have hpot := hpotter y (hT₁_T.trans (hy₀T.trans hy.1.le)) y₀ (hT₁_T.trans hy₀T)
        rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hy₀_pos hy_pos)
            ((div_le_one hy_pos).mpr hy.1.le) zero_lt_one,
          Real.rpow_neg (div_pos hy₀_pos hy_pos).le, ← Real.inv_rpow (div_pos hy₀_pos hy_pos).le,
          inv_div, Real.rpow_one, div_le_iff₀ (hmdt.pos hy_pos)] at hpot
        have hy_div : y / y₀ ≤ 2 := (div_le_iff₀ hy₀_pos).mpr (by linarith [hy.2])
        have hVy_nn : 0 ≤ V y := (hmdt.pos hy_pos).le
        nlinarith
      exact mul_le_mul (mul_le_mul hexp_ge hy_pow_ge
        (mul_nonneg (le_min zero_le_one (by positivity)) (Real.rpow_nonneg hy₀_pos.le _))
        (Real.exp_pos _).le) hVy_ge (div_nonneg (hmdt.pos hy₀_pos).le (by norm_num)) (by positivity)
    have hint_box : y₀ * (Real.exp (-2) * (min 1 ((2 : ℝ) ^ γ) * y₀ ^ γ) * (V y₀ / 4)) ≤
        ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y := by
      calc y₀ * (Real.exp (-2) * (min 1 ((2 : ℝ) ^ γ) * y₀ ^ γ) * (V y₀ / 4))
          = ∫ _ in Set.Ioc y₀ (2 * y₀),
              Real.exp (-2) * (min 1 ((2 : ℝ) ^ γ) * y₀ ^ γ) * (V y₀ / 4) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
        _ ≤ ∫ y in Set.Ioc y₀ (2 * y₀), Real.exp (-s * y) * y ^ γ * V y :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (hint_y.mono_set hsub_Ioc) measurableSet_Ioc hlow_pt
        _ ≤ ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y :=
            setIntegral_mono_set hint_y hy_nn_Ioi (ae_of_all _ fun _ hx ↦ hsub_Ioc hx)
    have hbox_eq :
        2 * c₀ * (y₀ * (Real.exp (-2) * (min 1 ((2 : ℝ) ^ γ) * y₀ ^ γ) * (V y₀ / 4))) =
        c_pot * (s ^ (-γ - 1) * V y₀) := by
      have hy₀_pow : y₀ * y₀ ^ γ = s ^ (-γ - 1) := by
        dsimp only [y₀]
        rw [one_div, Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le, ← Real.rpow_neg_one,
          ← Real.rpow_add hs_pos, show (-1 : ℝ) + -γ = -γ - 1 by ring]
      dsimp only [c_pot]
      calc 2 * c₀ * (y₀ * (Real.exp (-2) * (min 1 ((2 : ℝ) ^ γ) * y₀ ^ γ) * (V y₀ / 4)))
          = (2 * c₀ * Real.exp (-2) * min 1 ((2 : ℝ) ^ γ) / 4) * ((y₀ * y₀ ^ γ) * V y₀) := by ring
        _ = (2 * c₀ * Real.exp (-2) * min 1 ((2 : ℝ) ^ γ) / 4) * (s ^ (-γ - 1) * V y₀) := by
            rw [hy₀_pow]
    calc min c_pot (c_loc / M_prof) * thetaProfile β γ V p
        ≤ c_pot * (s ^ (-γ - 1) * V y₀) := by
          rw [hθ_eq]; exact mul_le_mul_of_nonneg_right (min_le_left _ _)
            (mul_nonneg (Real.rpow_nonneg hs_pos.le _) (hmdt.pos hy₀_pos).le)
      _ ≤ 2 * c₀ * ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y := by
          rw [← hbox_eq]; exact mul_le_mul_of_nonneg_left hint_box (by positivity)
      _ ≤ ∫ ω, |ξ ω| ^ p ∂μ := hmoment_ge
  · push Not at hy₀T
    have hlow_12 : ∀ y ∈ Set.Ioc (1 : ℝ) 2,
        Real.exp (-2 * (β - 2)) * min 1 ((2 : ℝ) ^ γ) * V y_v ≤
          Real.exp (-s * y) * y ^ γ * V y := by
      intro y hy
      have hy_pos : 0 < y := zero_lt_one.trans hy.1
      have hy_pow_ge : min 1 ((2 : ℝ) ^ γ) ≤ y ^ γ := by
        rcases le_total 0 γ with hγ0 | hγ0
        · exact (min_le_left _ _).trans (Real.one_le_rpow hy.1.le hγ0)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hy_pos hy.2 hγ0)
      have hs_le_bp : s ≤ β - 2 := by dsimp only [s]; linarith [hp.1]
      have hsy_le : -2 * (β - 2) ≤ -s * y := by
        have h1 : s * y ≤ (β - 2) * 2 := mul_le_mul hs_le_bp hy.2 hy_pos.le hbp_pos.le
        linarith
      exact mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hsy_le) hy_pow_ge
        (le_min zero_le_one (by positivity)) (Real.exp_pos _).le)
        (hy_v_le ⟨hy.1.le, hy.2⟩) hVy_v_pos.le (by positivity)
    have hint_12 : Real.exp (-2 * (β - 2)) * min 1 ((2 : ℝ) ^ γ) * V y_v ≤
        ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y := by
      calc Real.exp (-2 * (β - 2)) * min 1 ((2 : ℝ) ^ γ) * V y_v
          = ∫ _ in Set.Ioc (1 : ℝ) 2,
              Real.exp (-2 * (β - 2)) * min 1 ((2 : ℝ) ^ γ) * V y_v := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; norm_num
        _ ≤ ∫ y in Set.Ioc (1 : ℝ) 2, Real.exp (-s * y) * y ^ γ * V y :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (hint_y.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hlow_12
        _ ≤ ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y :=
            setIntegral_mono_set hint_y hy_nn_Ioi
              (ae_of_all _ fun _ hx ↦ Set.Ioc_subset_Ioi_self hx)
    have hmax_prof : s ^ (-γ - 1) * V y₀ ≤ M_prof := by
      have hle := hy_max_ge ⟨one_div_le_one_div_of_le hs_pos (by linarith [hp.1]), hy₀T.le⟩
      dsimp only [M_prof]
      have heq : y₀ ^ (γ + 1) * V y₀ = s ^ (-γ - 1) * V y₀ := by
        dsimp only [y₀]; rw [one_div, Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le,
          show -(γ + 1) = -γ - 1 by ring]
      exact heq.symm.trans_le hle
    calc min c_pot (c_loc / M_prof) * thetaProfile β γ V p
        ≤ (c_loc / M_prof) * (s ^ (-γ - 1) * V y₀) := by
          rw [hθ_eq]; exact mul_le_mul_of_nonneg_right (min_le_right _ _)
            (mul_nonneg (Real.rpow_nonneg hs_pos.le _) (hmdt.pos hy₀_pos).le)
      _ ≤ (c_loc / M_prof) * M_prof := by gcongr
      _ = c_loc := div_mul_cancel₀ c_loc hM_prof_pos.ne'
      _ = 2 * c₀ * (Real.exp (-2 * (β - 2)) * min 1 ((2 : ℝ) ^ γ) * V y_v) := by
          dsimp only [c_loc]; ring
      _ ≤ 2 * c₀ * ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y :=
          mul_le_mul_of_nonneg_left hint_12 (by positivity)
      _ ≤ ∫ ω, |ξ ω| ^ p ∂μ := hmoment_ge

private lemma exp_integral_bound_of_eq_neg_one
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0))
    (hV_pos : ∀ y > 0, 0 < V y) :
    ∃ C > 0, ∀ s : ℝ, 0 < s →
      1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ (-1 : ℝ) * V y ≤
        C * (1 + ∫ y in Set.Ioo (1 : ℝ) (1 / s), y⁻¹ * V y) := by
  obtain ⟨T, _, _, hpotter⟩ := exists_potter_bound_Ioi hV_sv hV_cont (by norm_num : (0 : ℝ) < 1 / 2)
  set B : ℝ := max (Real.exp 1 * T) (Real.exp 1)
  have hB_eT : Real.exp 1 * T ≤ B := le_max_left _ _
  have hB_exp : Real.exp 1 ≤ B := le_max_right _ _
  have hB_pos : 0 < B := (Real.exp_pos 1).trans_le hB_exp
  set s_B : ℝ := 1 / B
  have hs_B_pos : 0 < s_B := one_div_pos.mpr hB_pos
  set M_B : ℝ := 1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s_B * y) * y ^ (-1 : ℝ) * V y
  have hM_B_pos : 0 < M_B := by
    have hnn : 0 ≤ ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s_B * y) * y ^ (-1 : ℝ) * V y :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (zero_lt_one.trans hy).le _)) (hV_pos y (zero_lt_one.trans hy)).le
    linarith
  set C_large : ℝ := 2 + 4 * (Real.exp 1) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)
  have hgam_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨max M_B C_large, by positivity, fun s hs_pos ↦ ?_⟩
  set y₀ : ℝ := 1 / s
  have hy₀_pos : 0 < y₀ := one_div_pos.mpr hs_pos
  have hint_all := integrableOn_exp_rpow_sv_Ioi (γ := -1) hs_pos hV_sv hV_cont
  have hlog_int_nn : 0 ≤ ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y :=
    setIntegral_nonneg measurableSet_Ioo fun y hy ↦
      mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hy.1).le) (hV_pos y (zero_lt_one.trans hy.1)).le
  by_cases hy₀B : y₀ ≤ B
  · have hs_ge : s_B ≤ s := by
      dsimp only [s_B]
      rw [show s = 1 / y₀ by dsimp [y₀]; rw [one_div_one_div]]
      exact one_div_le_one_div_of_le hy₀_pos hy₀B
    have hle_MB : 1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ (-1 : ℝ) * V y ≤ M_B := by
      have hmono : ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ (-1 : ℝ) * V y ≤
          ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s_B * y) * y ^ (-1 : ℝ) * V y := by
        refine setIntegral_mono_on hint_all
          (integrableOn_exp_rpow_sv_Ioi (γ := -1) hs_B_pos hV_sv hV_cont)
          measurableSet_Ioi fun y hy ↦ ?_
        have hy_pos : 0 < y := zero_lt_one.trans hy
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.rpow_nonneg hy_pos.le _))
          (hV_pos y hy_pos).le
      dsimp only [M_B]; linarith
    calc 1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ (-1 : ℝ) * V y
        ≤ M_B * 1 := by linarith
      _ ≤ M_B * (1 + ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y) := by nlinarith
      _ ≤ max M_B C_large * (1 + ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · push Not at hy₀B
    have hy₀_gt_exp : Real.exp 1 < y₀ := lt_of_le_of_lt hB_exp hy₀B
    have hy₀_gt1 : 1 < y₀ := (Real.one_le_exp zero_le_one).trans_lt hy₀_gt_exp
    have hy₀_geT : T ≤ y₀ := by have := Real.one_le_exp zero_le_one; nlinarith
    set y₁ : ℝ := y₀ / Real.exp 1
    have hy₁_gt1 : 1 < y₁ := (one_lt_div (Real.exp_pos 1)).mpr hy₀_gt_exp
    have hy₁_pos : 0 < y₁ := zero_lt_one.trans hy₁_gt1
    have hy₁_geT : T ≤ y₁ := (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith [hB_eT, hy₀B])
    have hint_invV_Ioo := integrableOn_inv_mul_sv_Ioo hV_cont y₀
    have hpart1 : ∫ y in Set.Ioc (1 : ℝ) y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y ≤
        ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y := by
      have hint_invV_Ioc : IntegrableOn (fun y : ℝ ↦ y⁻¹ * V y) (Set.Ioc 1 y₀) := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact hint_invV_Ioo
      have hmono : ∫ y in Set.Ioc (1 : ℝ) y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y ≤
          ∫ y in Set.Ioc (1 : ℝ) y₀, y⁻¹ * V y := by
        refine setIntegral_mono_on (hint_all.mono_set Set.Ioc_subset_Ioi_self) hint_invV_Ioc
          measurableSet_Ioc fun y hy ↦ ?_
        have hy_pos : 0 < y := zero_lt_one.trans hy.1
        rw [Real.rpow_neg_one]
        calc Real.exp (-s * y) * y⁻¹ * V y
            = Real.exp (-s * y) * (y⁻¹ * V y) := by ring
          _ ≤ 1 * (y⁻¹ * V y) := mul_le_mul_of_nonneg_right
              (Real.exp_le_one_iff.mpr (by nlinarith))
              (mul_nonneg (inv_nonneg.mpr hy_pos.le) (hV_pos y hy_pos).le)
          _ = y⁻¹ * V y := one_mul _
      exact hmono.trans_eq integral_Ioc_eq_integral_Ioo
    have hg_half := integrableOn_gamma_scaled hs_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hVy₀_pos : 0 < V y₀ := hV_pos y₀ hy₀_pos
    have hpart2 : ∫ y in Set.Ioi y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y ≤
        2 * Real.Gamma (1 / 2) * V y₀ := by
      have hpt : ∀ y ∈ Set.Ioi y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y ≤
          (2 * V y₀ * s ^ (1 / 2 : ℝ)) * (Real.exp (-s * y) * y ^ ((1 / 2 : ℝ) - 1)) := by
        intro y hy
        have hy_pos : 0 < y := hy₀_pos.trans hy
        have hpot := hpotter y₀ hy₀_geT y (hy₀_geT.trans hy.le)
        rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hy₀_pos).mpr hy.le) (by norm_num),
          div_le_iff₀ hVy₀_pos,
          show y / y₀ = s * y by dsimp [y₀]; field_simp [hs_pos.ne'],
          Real.mul_rpow hs_pos.le hy_pos.le] at hpot
        calc Real.exp (-s * y) * y ^ (-1 : ℝ) * V y
            ≤ Real.exp (-s * y) * y ^ (-1 : ℝ) *
                (2 * (s ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) * V y₀) := by gcongr
          _ = (2 * V y₀ * s ^ (1 / 2 : ℝ)) *
                (Real.exp (-s * y) * (y ^ (-1 : ℝ) * y ^ (1 / 2 : ℝ))) := by ring
          _ = (2 * V y₀ * s ^ (1 / 2 : ℝ)) *
                (Real.exp (-s * y) * y ^ ((1 / 2 : ℝ) - 1)) := by
              rw [← Real.rpow_add hy_pos, show (-1 : ℝ) + 1 / 2 = 1 / 2 - 1 by ring]
      have hmono := setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hy₀_gt1.le))
        ((hg_half.mono_set (Set.Ioi_subset_Ioi hy₀_pos.le)).const_mul _) measurableSet_Ioi hpt
      have htail_le : ∫ y in Set.Ioi y₀, Real.exp (-s * y) * y ^ ((1 / 2 : ℝ) - 1) ≤
          s ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 / 2) := by
        refine (setIntegral_mono_set hg_half ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le _))
          (ae_of_all _ fun _ hx ↦ Set.Ioi_subset_Ioi hy₀_pos.le hx)).trans_eq
          (integral_gamma_scaled hs_pos (by norm_num))
      have hss : s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero]
      calc ∫ y in Set.Ioi y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y
          ≤ ∫ y in Set.Ioi y₀, (2 * V y₀ * s ^ (1 / 2 : ℝ)) *
              (Real.exp (-s * y) * y ^ ((1 / 2 : ℝ) - 1)) := hmono
        _ = (2 * V y₀ * s ^ (1 / 2 : ℝ)) *
              ∫ y in Set.Ioi y₀, Real.exp (-s * y) * y ^ ((1 / 2 : ℝ) - 1) :=
            integral_const_mul _ _
        _ ≤ (2 * V y₀ * s ^ (1 / 2 : ℝ)) * (s ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 / 2)) :=
            mul_le_mul_of_nonneg_left htail_le (by positivity)
        _ = 2 * Real.Gamma (1 / 2) * V y₀ := by
            calc (2 * V y₀ * s ^ (1 / 2 : ℝ)) * (s ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 / 2))
                = 2 * Real.Gamma (1 / 2) * V y₀ * (s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by ring
              _ = 2 * Real.Gamma (1 / 2) * V y₀ := by rw [hss, mul_one]
    have hVy₀_le : V y₀ ≤ 2 * (Real.exp 1) ^ (1 / 2 : ℝ) *
        ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y := by
      have hint_inv_Ioo : IntegrableOn (fun y : ℝ ↦ V y₀ * y⁻¹) (Set.Ioo y₁ y₀) := by
        have hcont : ContinuousOn (fun y : ℝ ↦ V y₀ * y⁻¹) (Set.Icc y₁ y₀) :=
          continuousOn_const.mul (continuousOn_inv₀.mono fun _ hy ↦ (hy₁_pos.trans_le hy.1).ne')
        exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hIoo_eval : ∫ y in Set.Ioo y₁ y₀, V y₀ * y⁻¹ = V y₀ := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le
            (div_lt_self hy₀_pos (Real.one_lt_exp_iff.mpr zero_lt_one)).le,
          integral_inv_of_pos hy₁_pos hy₀_pos,
          show y₀ / y₁ = Real.exp 1 by dsimp [y₁]; field_simp [(Real.exp_pos 1).ne', hy₀_pos.ne'],
          Real.log_exp, mul_one]
      have hsub_Ioo : Set.Ioo y₁ y₀ ⊆ Set.Ioo (1 : ℝ) y₀ := Set.Ioo_subset_Ioo hy₁_gt1.le le_rfl
      have hpt_Ioo : ∀ y ∈ Set.Ioo y₁ y₀,
          V y₀ * y⁻¹ ≤ 2 * (Real.exp 1) ^ (1 / 2 : ℝ) * (y⁻¹ * V y) := by
        intro y hy
        have hy_pos : 0 < y := hy₁_pos.trans hy.1
        have hpot := hpotter y (hy₁_geT.trans hy.1.le) y₀ hy₀_geT
        rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hy_pos).mpr hy.2.le) (by norm_num),
          div_le_iff₀ (hV_pos y hy_pos)] at hpot
        have hy₀_div_y : y₀ / y ≤ Real.exp 1 := by
          rw [div_le_iff₀ hy_pos]
          calc y₀ = y₁ * Real.exp 1 := by
                dsimp only [y₁]; exact (div_mul_cancel₀ y₀ (Real.exp_pos 1).ne').symm
            _ ≤ y * Real.exp 1 := mul_le_mul_of_nonneg_right hy.1.le (Real.exp_pos 1).le
            _ = Real.exp 1 * y := mul_comm _ _
        have hrpow_le : (y₀ / y) ^ (1 / 2 : ℝ) ≤ (Real.exp 1) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (div_nonneg hy₀_pos.le hy_pos.le) hy₀_div_y (by norm_num)
        have hVy₀_pt : V y₀ ≤ 2 * (Real.exp 1) ^ (1 / 2 : ℝ) * V y :=
          hpot.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) (hV_pos y hy_pos).le)
        calc V y₀ * y⁻¹
            ≤ (2 * (Real.exp 1) ^ (1 / 2 : ℝ) * V y) * y⁻¹ :=
              mul_le_mul_of_nonneg_right hVy₀_pt (inv_nonneg.mpr hy_pos.le)
          _ = 2 * (Real.exp 1) ^ (1 / 2 : ℝ) * (y⁻¹ * V y) := by ring
      have hnn_Ioo : 0 ≤ᵐ[volume.restrict (Set.Ioo (1 : ℝ) y₀)] fun y : ℝ ↦ y⁻¹ * V y :=
        (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦
          mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hy.1).le)
            (hV_pos y (zero_lt_one.trans hy.1)).le
      calc V y₀ = ∫ y in Set.Ioo y₁ y₀, V y₀ * y⁻¹ := hIoo_eval.symm
        _ ≤ ∫ y in Set.Ioo y₁ y₀, 2 * (Real.exp 1) ^ (1 / 2 : ℝ) * (y⁻¹ * V y) :=
            setIntegral_mono_on hint_inv_Ioo ((hint_invV_Ioo.mono_set hsub_Ioo).const_mul _)
              measurableSet_Ioo hpt_Ioo
        _ = 2 * (Real.exp 1) ^ (1 / 2 : ℝ) * ∫ y in Set.Ioo y₁ y₀, y⁻¹ * V y :=
            integral_const_mul _ _
        _ ≤ 2 * (Real.exp 1) ^ (1 / 2 : ℝ) * ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hint_invV_Ioo hnn_Ioo (ae_of_all _ fun _ hx ↦ hsub_Ioo hx))
              (by positivity)
    have hpart2' : ∫ y in Set.Ioi y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y ≤
        4 * (Real.exp 1) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) *
          ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y := by
      calc ∫ y in Set.Ioi y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y
          ≤ 2 * Real.Gamma (1 / 2) * V y₀ := hpart2
        _ ≤ 2 * Real.Gamma (1 / 2) *
              (2 * (Real.exp 1) ^ (1 / 2 : ℝ) * ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y) :=
            mul_le_mul_of_nonneg_left hVy₀_le (by positivity)
        _ = 4 * (Real.exp 1) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) *
              ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y := by ring
    rw [← Set.Ioc_union_Ioi_eq_Ioi hy₀_gt1.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hy₀_gt1.le))]
    calc 1 + ((∫ y in Set.Ioc 1 y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y) +
          (∫ y in Set.Ioi y₀, Real.exp (-s * y) * y ^ (-1 : ℝ) * V y))
        ≤ 1 + ((∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y) +
            (4 * (Real.exp 1) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) *
              ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y)) := by gcongr
      _ = 1 + (1 + 4 * (Real.exp 1) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) *
            ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y := by ring
      _ ≤ C_large * (1 + ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y) := by
          dsimp only [C_large]
          nlinarith [hlog_int_nn, hgam_pos, Real.rpow_nonneg (Real.exp_pos 1).le (1 / 2 : ℝ)]
      _ ≤ max M_B C_large * (1 + ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

private lemma exp_integral_bound_of_lt_neg_one {γ : ℝ} (hγ : γ < -1)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V) (hV_cont : ContinuousOn V (Set.Ioi 0))
    (hV_pos : ∀ y > 0, 0 < V y) :
    ∃ C > 0, ∀ s : ℝ, 0 < s →
      1 + ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y ≤ C := by
  set δ : ℝ := (-γ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨T, _, _, hpotter⟩ := exists_potter_bound_Ioi hV_sv hV_cont hδ
  set T₁ : ℝ := max T 1
  have hT₁_T : T ≤ T₁ := le_max_left T 1
  have hT₁_one : 1 ≤ T₁ := le_max_right T 1
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_one
  have hVT₁_pos : 0 < V T₁ := hV_pos T₁ hT₁_pos
  have hint_V : IntegrableOn (fun y : ℝ ↦ y ^ γ * V y) (Set.Ioi (1 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT₁_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      exact (continuousOn_rpow_mul_sv hV_cont zero_lt_one).integrableOn_Icc
    · refine ((integrableOn_Ioi_rpow_of_lt (by dsimp [δ]; linarith : γ + δ < -1)
        hT₁_pos).const_mul (2 * V T₁ * T₁ ^ (-δ))).mono'
        (((continuousOn_id.rpow_const fun _ hy ↦ Or.inl (hT₁_pos.trans hy).ne').mul
          (hV_cont.mono fun _ hy ↦ hT₁_pos.trans hy)).aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_
      have hy_pos : 0 < y := hT₁_pos.trans hy
      have hpot := hpotter T₁ hT₁_T y (hT₁_T.trans hy.le)
      rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hT₁_pos).mpr hy.le) hδ,
        div_le_iff₀ hVT₁_pos, Real.div_rpow hy_pos.le hT₁_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hT₁_pos.le] at hpot
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (hV_pos y hy_pos).le)]
      calc y ^ γ * V y
          ≤ y ^ γ * (2 * (y ^ δ * T₁ ^ (-δ)) * V T₁) := by gcongr
        _ = (2 * V T₁ * T₁ ^ (-δ)) * (y ^ γ * y ^ δ) := by ring
        _ = (2 * V T₁ * T₁ ^ (-δ)) * y ^ (γ + δ) := by rw [← Real.rpow_add hy_pos]
  set C : ℝ := 1 + ∫ y in Set.Ioi (1 : ℝ), y ^ γ * V y
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∫ y in Set.Ioi (1 : ℝ), y ^ γ * V y :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦
        mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hy).le _)
          (hV_pos y (zero_lt_one.trans hy)).le
    linarith
  refine ⟨C, hC_pos, fun s hs ↦ ?_⟩
  have hmono : ∫ y in Set.Ioi (1 : ℝ), Real.exp (-s * y) * y ^ γ * V y ≤
      ∫ y in Set.Ioi (1 : ℝ), y ^ γ * V y := by
    refine setIntegral_mono_on (integrableOn_exp_rpow_sv_Ioi (γ := γ) hs hV_sv hV_cont)
      hint_V measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := zero_lt_one.trans hy
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
        hy_pos.le)) (Real.rpow_nonneg hy_pos.le γ))
      (hV_pos y hy_pos).le
    simpa only [one_mul] using h1
  dsimp only [C]; linarith

/-- Proposition 2.1 (Eq. (11), corrected profile for all $\gamma \in \mathbb{R}$):
if $\xi \in \mathrm{MDT}(\beta, \gamma, V)$, then there exists $C > 0$ such that
$\mathbf{E}|\xi|^p \le C \, \theta^{\mathrm{corr}}[\gamma]_{\beta, V}(p)$ for all
$p \in [2, \beta)$. -/
theorem eLpNorm_rpow_le_mul_thetaProfileCorrected {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) {β γ : ℝ} {V : ℝ → ℝ}
    (hmdt : HasMDT μ ξ β γ V) :
    ∃ C > 0, ∀ p ∈ Set.Ico (2 : ℝ) β,
      ∫ ω, |ξ ω| ^ p ∂μ ≤ C * thetaProfileCorrected β γ V p ∧
        (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p ≤
          ENNReal.ofReal (C * thetaProfileCorrected β γ V p) ∧
        MemLp ξ (ENNReal.ofReal p) μ := by
  by_cases hγ : -1 < γ
  · obtain ⟨C, hC_pos, hC⟩ := eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one hξ hγ hmdt
    refine ⟨C, hC_pos, fun p hp ↦ ?_⟩
    rw [thetaProfileCorrected_of_gt_neg_one hγ, ← thetaProfile_of_gt_neg_one hγ]
    exact hC p hp
  · by_cases hγ1 : γ = -1
    · subst hγ1
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := exp_integral_bound_of_eq_neg_one
        hmdt.isSlowlyVarying hmdt.continuousOn (fun _ hy ↦ hmdt.pos hy)
      obtain ⟨C, hC_pos, hC⟩ := eLpNorm_rpow_le_of_exp_integral_family (Z := Unit)
        (fun _ ↦ hξ) (fun _ ↦ hmdt) hmdt.two_lt_beta
        (fun _ hp ↦ (thetaProfileCorrected_pos (fun _ hy ↦ hmdt.pos hy) hp.2).le) hC₀_pos
        fun p hp ↦ by
          rw [thetaProfileCorrected_of_eq_neg_one]; exact hC₀ (β - p) (sub_pos.mpr hp.2)
      exact ⟨C, hC_pos, fun p hp ↦ hC () p hp⟩
    · have hγlt : γ < -1 := lt_of_le_of_ne (not_lt.mp hγ) hγ1
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := exp_integral_bound_of_lt_neg_one hγlt
        hmdt.isSlowlyVarying hmdt.continuousOn (fun _ hy ↦ hmdt.pos hy)
      obtain ⟨C, hC_pos, hC⟩ := eLpNorm_rpow_le_of_exp_integral_family (Z := Unit)
        (fun _ ↦ hξ) (fun _ ↦ hmdt) hmdt.two_lt_beta
        (fun _ hp ↦ (thetaProfileCorrected_pos (fun _ hy ↦ hmdt.pos hy) hp.2).le) hC₀_pos
        fun p hp ↦ by
          rw [thetaProfileCorrected_of_lt_neg_one hγlt, mul_one]
          exact hC₀ (β - p) (sub_pos.mpr hp.2)
      exact ⟨C, hC_pos, fun p hp ↦ hC () p hp⟩

/-- Proposition 2.1 (Eq. (11), raw profile for $\gamma < -1$ when $V$ is bounded
below by $v_0 > 0$ on $[1, \infty)$): $\mathbf{E}|\xi|^p \le C \, \theta[\gamma]_{\beta, V}(p)$
for all $p \in [2, \beta)$. -/
theorem eLpNorm_rpow_le_mul_thetaProfile_of_lt_neg_one_bddBelow
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) {β γ : ℝ} (hγ : γ < -1) {V : ℝ → ℝ}
    (hmdt : HasMDT μ ξ β γ V) (hv₀ : ∃ v₀ > 0, ∀ y ≥ 1, v₀ ≤ V y) :
    ∃ C > 0, ∀ p ∈ Set.Ico (2 : ℝ) β,
      ∫ ω, |ξ ω| ^ p ∂μ ≤ C * thetaProfile β γ V p ∧
        (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (C * thetaProfile β γ V p) ∧
        MemLp ξ (ENNReal.ofReal p) μ := by
  obtain ⟨v₀, hv₀_pos, hv₀_le⟩ := hv₀
  set a : ℝ := min (1 / (β - 2)) 1
  have ha_pos : 0 < a := lt_min (one_div_pos.mpr (by linarith [hmdt.two_lt_beta])) zero_lt_one
  obtain ⟨y₁, hy₁_mem, hy₁_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, Set.left_mem_Icc.mpr (min_le_right _ _)⟩
    (hmdt.continuousOn.mono fun _ hy ↦ ha_pos.trans_le hy.1)
  set v_min : ℝ := min v₀ (V y₁)
  have hv_min_pos : 0 < v_min := lt_min hv₀_pos (hmdt.pos (ha_pos.trans_le hy₁_mem.1))
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := eLpNorm_rpow_le_mul_thetaProfileCorrected hξ hmdt
  refine ⟨C₀ / v_min, div_pos hC₀_pos hv_min_pos, fun p hp ↦ ?_⟩
  have hv_le : v_min ≤ thetaProfile β γ V p := by
    rw [thetaProfile_of_lt_neg_one hγ]
    rcases le_or_gt 1 (1 / (β - p)) with h1 | h1
    · exact (min_le_left _ _).trans (hv₀_le _ h1)
    · exact (min_le_right _ _).trans (hy₁_le ⟨(min_le_left _ _).trans
        (one_div_le_one_div_of_le (sub_pos.mpr hp.2) (by linarith [hp.1])), h1.le⟩)
  have hC_le : C₀ * thetaProfileCorrected β γ V p ≤ (C₀ / v_min) * thetaProfile β γ V p := by
    rw [thetaProfileCorrected_of_lt_neg_one hγ, mul_one, div_mul_eq_mul_div, le_div_iff₀ hv_min_pos]
    exact mul_le_mul_of_nonneg_left hv_le hC₀_pos.le
  obtain ⟨hint, hnorm, hmem⟩ := hC₀ p hp
  exact ⟨hint.trans hC_le, hnorm.trans (ENNReal.ofReal_le_ofReal hC_le), hmem⟩

/-- Proposition 2.1 (Eq. (11), raw profile for $\gamma = -1$ near $\beta$): when
$V$ is bounded below by $v_0 > 0$ on $[1, \infty)$ and quasi-monotone ($V(x) \le C_V V(y)$ for
$1 \le x \le y$), $\mathbf{E}|\xi|^p \le C \, \theta[-1]_{\beta, V}(p)$ holds for all
$p \in [\max 2 (\beta - 1/2), \beta)$. Restricting to $p \ge \beta - 1/2$ avoids the zero of
$|\ln(\beta - p)|$ at $p = \beta - 1$, and quasi-monotonicity prevents oscillatory blowup of
$\int_1^{1/(\beta-p)} y^{-1} V(y)\,dy$ relative to $|\ln(\beta-p)| V(1/(\beta-p))$. -/
theorem eLpNorm_rpow_le_mul_thetaProfile_of_eq_neg_one_bddBelow_near_beta
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) {β : ℝ} {V : ℝ → ℝ}
    (hmdt : HasMDT μ ξ β (-1) V) (hv₀ : ∃ v₀ > 0, ∀ y ≥ 1, v₀ ≤ V y)
    (hV_quasi : ∃ C_V > 0, ∀ x y, 1 ≤ x → x ≤ y → V x ≤ C_V * V y) :
    ∃ C > 0, ∀ p ∈ Set.Ico (max 2 (β - 1 / 2)) β,
      ∫ ω, |ξ ω| ^ p ∂μ ≤ C * thetaProfile β (-1) V p ∧
        (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p ≤
          ENNReal.ofReal (C * thetaProfile β (-1) V p) ∧
        MemLp ξ (ENNReal.ofReal p) μ := by
  obtain ⟨v₀, hv₀_pos, hv₀_le⟩ := hv₀
  obtain ⟨C_V, hCV_pos, hCV⟩ := hV_quasi
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := eLpNorm_rpow_le_mul_thetaProfileCorrected hξ hmdt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := (v₀ * Real.log 2)⁻¹ + C_V
  refine ⟨C₀ * K, mul_pos hC₀_pos (by positivity), fun p hp ↦ ?_⟩
  have hp_near : β - 1 / 2 ≤ p := (le_max_right _ _).trans hp.1
  set s : ℝ := β - p
  have hs_pos : 0 < s := sub_pos.mpr hp.2
  set y₀ : ℝ := 1 / s
  have hy₀_ge2 : 2 ≤ y₀ := by dsimp only [y₀]; rw [le_div_iff₀ hs_pos]; linarith
  have hy₀_gt1 : 1 < y₀ := by linarith
  have hy₀_pos : 0 < y₀ := by linarith
  have hlog_s_eq : |Real.log s| = Real.log y₀ := by
    rw [abs_of_neg (Real.log_neg hs_pos (by linarith))]; dsimp only [y₀]; rw [one_div, Real.log_inv]
  have h1_le_θ : 1 ≤ (v₀ * Real.log 2)⁻¹ * thetaProfile β (-1) V p := by
    rw [thetaProfile_of_eq_neg_one, inv_mul_eq_div, one_le_div (mul_pos hv₀_pos hlog2_pos)]
    have h1 := mul_le_mul (hv₀_le y₀ (by linarith))
      (hlog_s_eq ▸ Real.log_le_log zero_lt_two hy₀_ge2) hlog2_pos.le (hmdt.pos hy₀_pos).le
    linarith [h1]
  have hint_Ioo : ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y ≤ C_V * thetaProfile β (-1) V p := by
    have hint_inv_Ioo : IntegrableOn (fun y : ℝ ↦ (C_V * V y₀) * y⁻¹) (Set.Ioo 1 y₀) := by
      have hcont : ContinuousOn (fun y : ℝ ↦ (C_V * V y₀) * y⁻¹) (Set.Icc 1 y₀) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun _ hy ↦ (zero_lt_one.trans_le hy.1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have heval : ∫ y in Set.Ioo (1 : ℝ) y₀, (C_V * V y₀) * y⁻¹ = C_V * V y₀ * Real.log y₀ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hy₀_gt1.le, integral_inv_of_pos zero_lt_one hy₀_pos,
        div_one]
    calc ∫ y in Set.Ioo (1 : ℝ) y₀, y⁻¹ * V y
        ≤ ∫ y in Set.Ioo (1 : ℝ) y₀, (C_V * V y₀) * y⁻¹ :=
          setIntegral_mono_on (integrableOn_inv_mul_sv_Ioo hmdt.continuousOn y₀)
            hint_inv_Ioo measurableSet_Ioo fun y hy ↦ by
            calc y⁻¹ * V y ≤ y⁻¹ * (C_V * V y₀) := mul_le_mul_of_nonneg_left
                  (hCV y y₀ hy.1.le hy.2.le) (inv_nonneg.mpr (zero_lt_one.trans hy.1).le)
              _ = (C_V * V y₀) * y⁻¹ := mul_comm _ _
      _ = C_V * (Real.log y₀ * V y₀) := by rw [heval]; ring
      _ = C_V * thetaProfile β (-1) V p := by rw [thetaProfile_of_eq_neg_one, ← hlog_s_eq]
  have hθ_le : thetaProfileCorrected β (-1) V p ≤ K * thetaProfile β (-1) V p := by
    rw [thetaProfileCorrected_of_eq_neg_one]; dsimp only [K]; linarith
  obtain ⟨hint, hnorm, hmem⟩ := hC₀ p ⟨(le_max_left _ _).trans hp.1, hp.2⟩
  have hC_le : C₀ * thetaProfileCorrected β (-1) V p ≤ (C₀ * K) * thetaProfile β (-1) V p := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθ_le hC₀_pos.le
  exact ⟨hint.trans hC_le, hnorm.trans (ENNReal.ofReal_le_ofReal hC_le), hmem⟩

end Proposition2_1

section Theorem2_1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Eq. (14): for i.i.d. weakly centered real random variables
$(\xi_i)$ satisfying $\mathbf{E}|\xi_0|^p \le C_0 \theta(p)$ on $[2, \beta)$, Rosenthal's
inequality yields a uniform moment and Grand Lebesgue Space norm bound on the normalized partial
sums $S_n = n^{-1/2} \sum_{i=0}^{n-1} \xi_i$ for all $n \ge 1$. -/
theorem iSup_normedSum_eLpNorm_rpow_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β C₀ : ℝ} (hβ : 2 < β) {θ : ℝ → ℝ}
    (hθ_pos : ∀ p ∈ Set.Ico (2 : ℝ) β, 0 < θ p)
    (hmom : ∀ p ∈ Set.Ico (2 : ℝ) β,
      (eLpNorm (ξ 0) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (C₀ * θ p)) :
    ∃ C₁ > 0,
      (∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
        (eLpNorm (normedSum ξ n) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (C₁ * θ p) ∧
          ∫ ω, |normedSum ξ n ω| ^ p ∂μ ≤ C₁ * θ p ∧
          MemLp (normedSum ξ n) (ENNReal.ofReal p) μ) ∧
      (∀ n ≥ 1, grandLebesgueIntervalENorm (β : EReal)
        (fun p ↦ (θ p) ^ (1 / p)) (normedSum ξ n) μ ≤ ENNReal.ofReal (C₁ ^ (1 / 2 : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_ros : ℝ := rosenthalExplicitConst * (β / (Real.exp 1 * Real.log 2))
  have hK_ros_pos : 0 < K_ros := by
    have hros := rosenthalExplicitConst_pos
    have hβ0 : 0 < β := by linarith
    positivity
  set C₁ : ℝ := max 1 ((max 1 K_ros) ^ β * C₀)
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  have hmem0_of : ∀ p ∈ Set.Ico (2 : ℝ) β, MemLp (ξ 0) (ENNReal.ofReal p) μ :=
    fun p hp ↦ memLp_of_eLpNorm_rpow_le (by linarith [hp.1]) (hmom p hp)
  have hmem0_2 : MemLp (ξ 0) 2 μ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact hmem0_of 2 ⟨le_rfl, hβ⟩
  have hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0 := fun i ↦
    (hξ_id i).integral_eq.trans ((isWeaklyCentered_real_iff μ (ξ 0)).mp hξ_cent).2
  have hmem2_i : ∀ i, MemLp (ξ i) 2 μ := fun i ↦ (hξ_id i).memLp_iff.mpr hmem0_2
  have hpart1 : ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (eLpNorm (normedSum ξ n) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (C₁ * θ p) ∧
        ∫ ω, |normedSum ξ n ω| ^ p ∂μ ≤ C₁ * θ p ∧
        MemLp (normedSum ξ n) (ENNReal.ofReal p) μ := by
    intro n hn p hp
    have hp2 : 2 ≤ p := hp.1
    have hpβ : p < β := hp.2
    have hp_pos : 0 < p := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set M_p : ℝ≥0∞ := eLpNorm (ξ 0) (ENNReal.ofReal p) μ
    have hsum_eq : ∀ q : ℝ, 0 < q →
        (∑ _ ∈ Finset.range n, M_p ^ q) ^ (1 / q) = ENNReal.ofReal ((n : ℝ) ^ (1 / q)) * M_p := by
      intro q hq
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg hn_pos.le (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    have hL2_le : eLpNorm (fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω) 2 μ ≤
        ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) * M_p := by
      rw [hξ_indep.eLpNorm_sum_two_eq (fun i _ ↦ hmean i) (fun i _ ↦ hmem2_i i),
        ← hsum_eq (2 : ℝ) zero_lt_two]
      gcongr with i _
      rw [(hξ_id i).eLpNorm_eq 2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2)
    have hLp_le : (∑ i ∈ Finset.range n, (eLpNorm (ξ i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤
        ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) * M_p := by
      calc (∑ i ∈ Finset.range n, (eLpNorm (ξ i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)
          = (∑ _ ∈ Finset.range n, M_p ^ p) ^ (1 / p) := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hξ_id i).eLpNorm_eq]
        _ = ENNReal.ofReal ((n : ℝ) ^ (1 / p)) * M_p := hsum_eq p hp_pos
        _ ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) * M_p :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
              hn_ge1 (one_div_le_one_div_of_le zero_lt_two hp2))) bot_le
    have hros := eLpNorm_sum_le_explicit_rosenthal (s := Finset.range n) hp2 hξ_indep
      (fun i _ ↦ hmean i) (fun i _ ↦ (hξ_id i).memLp_iff.mpr (hmem0_of p hp))
    have hros_scale : rosenthalExplicitConst * rosenthalOrderScale p ≤ max 1 K_ros := by
      refine (mul_le_mul_of_nonneg_left ?_ rosenthalExplicitConst_pos.le).trans (le_max_right _ _)
      rw [rosenthalOrderScale_def]
      exact div_le_div₀ (by linarith) hpβ.le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hp2) (Real.exp_pos 1).le)
    have hsn_le : eLpNorm (normedSum ξ n) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (max 1 K_ros) * M_p := by
      have hsn_eq : normedSum ξ n =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) • fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω :=
        funext fun _ ↦ normedSum_apply _ _ _
      have hn_cancel :
          ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) =
            1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_add hn_pos,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      rw [hsn_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hn_pos.le _)]
      calc ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
            eLpNorm (fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω) (ENNReal.ofReal p) μ
          ≤ ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
              (ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) *
                (ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) * M_p)) := by
            gcongr; exact hros.trans (mul_le_mul_of_nonneg_left (max_le hL2_le hLp_le) bot_le)
        _ = ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) *
              ((ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
                ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ))) * M_p) := by ring
        _ = ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) * M_p := by
            rw [hn_cancel, one_mul]
        _ ≤ ENNReal.ofReal (max 1 K_ros) * M_p :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hros_scale) bot_le
    have hnorm_pow :
        (eLpNorm (normedSum ξ n) (ENNReal.ofReal p) μ) ^ p ≤ ENNReal.ofReal (C₁ * θ p) := by
      have hC_le : (max 1 K_ros) ^ β * (C₀ * θ p) ≤ C₁ * θ p := by
        calc (max 1 K_ros) ^ β * (C₀ * θ p) = ((max 1 K_ros) ^ β * C₀) * θ p := by ring
          _ ≤ C₁ * θ p := mul_le_mul_of_nonneg_right (le_max_right _ _) (hθ_pos p hp).le
      calc (eLpNorm (normedSum ξ n) (ENNReal.ofReal p) μ) ^ p
          ≤ (ENNReal.ofReal (max 1 K_ros) * M_p) ^ p := ENNReal.rpow_le_rpow hsn_le hp_pos.le
        _ = ENNReal.ofReal ((max 1 K_ros) ^ p) * M_p ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
              ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
        _ ≤ ENNReal.ofReal ((max 1 K_ros) ^ β) * ENNReal.ofReal (C₀ * θ p) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hpβ.le)) (hmom p hp)
        _ = ENNReal.ofReal ((max 1 K_ros) ^ β * (C₀ * θ p)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (C₁ * θ p) := ENNReal.ofReal_le_ofReal hC_le
    have hmem_sn := memLp_of_eLpNorm_rpow_le hp_pos hnorm_pow
    have hlint_eq := ofReal_integral_abs_rpow_eq_eLpNorm_rpow
      hmem_sn.aestronglyMeasurable.aemeasurable hp_pos hmem_sn
    exact ⟨hnorm_pow, (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC₁_pos.le (hθ_pos p hp).le)).mp (hlint_eq.trans_le hnorm_pow), hmem_sn⟩
  refine ⟨C₁, hC₁_pos, hpart1, fun n hn ↦ ?_⟩
  rw [grandLebesgueIntervalENorm_le_iff fun p hp hpb ↦
    Real.rpow_pos_of_pos (hθ_pos p ⟨hp, EReal.coe_lt_coe_iff.mp hpb⟩) _]
  intro p hp hpb
  have hpβ : p < β := EReal.coe_lt_coe_iff.mp hpb
  have hp_pos : 0 < p := by linarith
  have hθp_pos : 0 < θ p := hθ_pos p ⟨hp, hpβ⟩
  have hrpow_le := ENNReal.rpow_le_rpow (hpart1 n hn p ⟨hp, hpβ⟩).1 (by positivity : 0 ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁_pos.le hθp_pos.le) (by positivity),
    Real.mul_rpow hC₁_pos.le hθp_pos.le] at hrpow_le
  have hC₁_pow : C₁ ^ (1 / p) ≤ C₁ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hC₁_ge1 (one_div_le_one_div_of_le zero_lt_two hp)
  calc eLpNorm (normedSum ξ n) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (C₁ ^ (1 / p) * (θ p) ^ (1 / p)) := hrpow_le
    _ ≤ ENNReal.ofReal (C₁ ^ (1 / 2 : ℝ) * (θ p) ^ (1 / p)) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hC₁_pow (Real.rpow_nonneg hθp_pos.le _))
    _ = ENNReal.ofReal ((θ p) ^ (1 / p)) * ENNReal.ofReal (C₁ ^ (1 / 2 : ℝ)) := by
        rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hθp_pos.le _)]

private lemma uniformTail_le_exp_neg_regionalYoungFenchel_of_eLpNorm_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    {β C : ℝ} (hC : 0 < C) {θ : ℝ → ℝ} (hθ_pos : ∀ p ∈ Set.Ico (2 : ℝ) β, 0 < θ p)
    (hgls : ∀ n ≥ 1, grandLebesgueIntervalENorm (β : EReal)
      (fun p ↦ (θ p) ^ (1 / p)) (normedSum ξ n) μ ≤ ENNReal.ofReal C) :
    ∀ u ≥ Real.exp 1, ∀ r : ℝ,
      (r : EReal) ≤ regionalYoungFenchel (β : EReal)
        (fun p ↦ Real.log (θ p)) (Real.log u) →
      uniformTail μ ξ (C * u) ≤ Real.exp (-r) := by
  intro u hu r hr
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  let ψ : ℝ → ℝ := fun p ↦ (θ p) ^ (1 / p)
  have hψ_pos : ∀ p : ℝ, 2 ≤ p → (p : EReal) < (β : EReal) → 0 < ψ p := fun p hp hpb ↦
    Real.rpow_pos_of_pos (hθ_pos p ⟨hp, EReal.coe_lt_coe_iff.mp hpb⟩) _
  have hYF_eq :
      regionalYoungFenchel (β : EReal) (fun p ↦ p * Real.log (ψ p)) (Real.log u) =
        regionalYoungFenchel (β : EReal) (fun p ↦ Real.log (θ p)) (Real.log u) := by
    rw [regionalYoungFenchel_def, regionalYoungFenchel_def]
    refine iSup_congr fun p ↦ iSup_congr fun hp ↦ iSup_congr fun hpb ↦ ?_
    have hp_pos : 0 < p := by linarith
    dsimp only [ψ]
    rw [Real.log_rpow (hθ_pos p ⟨hp, EReal.coe_lt_coe_iff.mp hpb⟩),
      ← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul]
  have htail_n : ∀ n ≥ 1, tailProb μ (normedSum ξ n) (C * u) ≤ Real.exp (-r) := by
    intro n hn
    have hgls_scaled : grandLebesgueIntervalENorm (β : EReal) ψ
        (fun ω ↦ C⁻¹ * normedSum ξ n ω) μ ≤ 1 := by
      rw [grandLebesgueIntervalENorm_const_mul, abs_of_pos (inv_pos.mpr hC)]
      calc ENNReal.ofReal C⁻¹ * grandLebesgueIntervalENorm (β : EReal) ψ (normedSum ξ n) μ
          ≤ ENNReal.ofReal C⁻¹ * ENNReal.ofReal C :=
            mul_le_mul_of_nonneg_left (hgls n hn) bot_le
        _ = 1 := by
            rw [← ENNReal.ofReal_mul (inv_pos.mpr hC).le, inv_mul_cancel₀ hC.ne',
              ENNReal.ofReal_one]
    have htail_eq : tailProb μ (normedSum ξ n) (C * u) =
        tailProb μ (fun ω ↦ C⁻¹ • normedSum ξ n ω) u := by
      rw [tailProb_const_smul μ (normedSum ξ n) (inv_ne_zero hC.ne') u,
        abs_of_pos (inv_pos.mpr hC), div_inv_eq_mul, mul_comm]
    rw [htail_eq]
    exact tailProb_le_exp_neg_regionalYoungFenchel hψ_pos hgls_scaled hu_pos
      (hr.trans_eq hYF_eq.symm)
  rw [uniformTail_def]
  exact Real.iSup_le (fun n ↦ Real.iSup_le (fun hn ↦ htail_n n hn) (Real.exp_pos _).le)
    (Real.exp_pos _).le

/-- Theorem 2.1 (Eq. (12) for $\gamma > -1$): if $(\xi_i)$ are i.i.d. weakly centered
real random variables in $\mathrm{MDT}(\beta, \gamma, V)$ with $\gamma > -1$, then there exists
$C > 0$ depending only on $(\beta, \gamma, V)$ such that
$Q[\xi](C u) \le \exp(-\tau^*(\ln u))$ for all $u \ge e$, where
$\tau(p) = \ln \theta[\gamma]_{\beta, V}(p)$. -/
theorem theorem_2_1_of_gt_neg_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β γ : ℝ} (hγ : -1 < γ) {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β γ V) :
    ∃ C > 0, ∀ u ≥ Real.exp 1, ∀ r : ℝ,
      (r : EReal) ≤ regionalYoungFenchel (β : EReal)
        (fun p ↦ Real.log (thetaProfile β γ V p)) (Real.log u) →
      uniformTail μ ξ (C * u) ≤ Real.exp (-r) := by
  obtain ⟨C₀, _, hC₀⟩ :=
    eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one (hξ_id 0).aemeasurable_fst hγ hmdt
  have hθ_pos : ∀ p ∈ Set.Ico (2 : ℝ) β, 0 < thetaProfile β γ V p :=
    fun _ hp ↦ thetaProfile_pos_of_gt_neg_one hγ (fun _ hy ↦ hmdt.pos hy) hp.2
  obtain ⟨C₁, hC₁_pos, _, hgls⟩ := iSup_normedSum_eLpNorm_rpow_le hξ_indep hξ_id hξ_cent
    hmdt.two_lt_beta hθ_pos fun p hp ↦ (hC₀ p hp).2.1
  exact ⟨C₁ ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hC₁_pos _,
    uniformTail_le_exp_neg_regionalYoungFenchel_of_eLpNorm_le (Real.rpow_pos_of_pos hC₁_pos _)
      hθ_pos hgls⟩

/-- Theorem 2.1 (Eq. (12), corrected general-$\gamma$ version): for arbitrary
$\gamma \in \mathbb{R}$, i.i.d. weakly centered $(\xi_i)$ in $\mathrm{MDT}(\beta, \gamma, V)$
satisfy $Q[\xi](C u) \le \exp(-\tau_{\mathrm{corr}}^*(\ln u))$ for all $u \ge e$, where
$\tau_{\mathrm{corr}}(p) = \ln \theta^{\mathrm{corr}}[\gamma]_{\beta, V}(p)$. -/
theorem theorem_2_1_corrected {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ)
    (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (hξ_cent : IsWeaklyCentered μ (ξ 0))
    {β γ : ℝ} {V : ℝ → ℝ} (hmdt : HasMDT μ (ξ 0) β γ V) :
    ∃ C > 0, ∀ u ≥ Real.exp 1, ∀ r : ℝ,
      (r : EReal) ≤ regionalYoungFenchel (β : EReal)
        (fun p ↦ Real.log (thetaProfileCorrected β γ V p)) (Real.log u) →
      uniformTail μ ξ (C * u) ≤ Real.exp (-r) := by
  obtain ⟨C₀, _, hC₀⟩ :=
    eLpNorm_rpow_le_mul_thetaProfileCorrected (hξ_id 0).aemeasurable_fst hmdt
  have hθ_pos : ∀ p ∈ Set.Ico (2 : ℝ) β, 0 < thetaProfileCorrected β γ V p :=
    fun _ hp ↦ thetaProfileCorrected_pos (fun _ hy ↦ hmdt.pos hy) hp.2
  obtain ⟨C₁, hC₁_pos, _, hgls⟩ := iSup_normedSum_eLpNorm_rpow_le hξ_indep hξ_id hξ_cent
    hmdt.two_lt_beta hθ_pos fun p hp ↦ (hC₀ p hp).2.1
  exact ⟨C₁ ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hC₁_pos _,
    uniformTail_le_exp_neg_regionalYoungFenchel_of_eLpNorm_le (Real.rpow_pos_of_pos hC₁_pos _)
      hθ_pos hgls⟩

end Theorem2_1

end Papers.arxiv_2110_03429
