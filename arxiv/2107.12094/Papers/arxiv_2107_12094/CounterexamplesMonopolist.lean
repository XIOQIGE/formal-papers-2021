module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.ClientSymmetric
public import Papers.arxiv_2107_12094.ClientHeterogeneous
public import Papers.arxiv_2107_12094.ConditionalExamples
public import Papers.arxiv_2107_12094.ConditionalPayoff
public import Papers.arxiv_2107_12094.Monopolist

import PaperLib.Probability.Density.LogConcaveConvolution
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2107_12094.Calculus
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Source-Errata Counterexamples: Monopolist, Client, Example 2.11, and Lemma C.2

Formalizes compiling genuine-carrier counterexamples under all standing assumptions for:
- Erratum 1a (`July26.tex:321-331`, `lem:dealer:mon` under `AssType` alone without `AssGOli`),
- Erratum 1b (`July26.tex:725-737`, `lem:dealer:mon` under `AssG ∧ AssMonLiteral` without tails),
- Erratum 3 (`July26.tex:315`, `ex:same` missing `Sbar` shift),
- Erratum 4 (`July26.tex:676, 680`, Lemma A.2(1)-(2) absolute-value typos).
-/

public section

open Filter intervalIntegral MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2107_12094

section MonopolistNonExistence

private lemma integrable_gf_of_assG {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Integrable (fun y ↦ g y * f y) volume ∧ Integrable (fun y ↦ g y ^ 2 * f y) volume := by
  rcases assG_iff.mp hG with ⟨hg_cd, C, hC0, hCg⟩
  refine ⟨(((hf_int.const_mul 2).add hf2_int).const_mul C).mono'
      (hg_cd.continuous.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_),
    ((hf_int.add hf2_int).const_mul (2 * C ^ 2)).mono'
      ((hg_cd.continuous.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)⟩
  · simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
    have h1 : 1 + |y| ≤ 2 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    exact (mul_le_mul_of_nonneg_right ((hCg y).trans <| mul_le_mul_of_nonneg_left h1 hC0.le)
      (hf_pos y).le).trans_eq (by ring)
  · simp only [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
    have hb := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCg y) 2
    exact (mul_le_mul_of_nonneg_right (show g y ^ 2 ≤ 2 * C ^ 2 * (1 + y ^ 2) by
      nlinarith [hb, sq_nonneg (|y| - 1), sq_abs y, sq_nonneg C]) (hf_pos y).le).trans_eq (by ring)

private lemma eff_hasDerivAt_basic {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Iic x, g t * f t) (g y * f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, g t * f t) (-(g y * f y)) y) := by
  obtain ⟨hgf_int, _⟩ := integrable_gf_of_assG hG hf_pos hf_cont hf_int hf2_int
  have hIic {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Iic x, h t) (h y) y :=
    ((integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).const_add
      (∫ t in Set.Iic (0 : ℝ), h t)).congr_of_eventuallyEq <| Eventually.of_forall fun x ↦ by
      dsimp only; rcases le_total 0 x with hx | hx
      · rw [← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn, integral_of_le hx]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := x) (b := x) (c := 0) le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn
        rw [Iic_union_Ioc_eq_Iic hx] at h0; rw [integral_symm, integral_of_le hx]; linarith
  have hIoi {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, h t) (-h y) y :=
    ((hIic hc hi y).const_sub (∫ t, h t)).congr_deriv (by ring) |>.congr_of_eventuallyEq <|
      Eventually.of_forall fun x ↦ by
        dsimp only; have hs := integral_add_compl (measurableSet_Iic (a := x)) hi
        rw [Set.compl_Iic] at hs; linarith
  have hgf_c := (assG_iff.mp hG).1.continuous.mul hf_cont
  exact ⟨fun y ↦ (hIic hf_cont hf_int y).congr_of_eventuallyEq (Eventually.of_forall <|
      effCDF_def f), fun y ↦ (hIoi hf_cont hf_int y).congr_of_eventuallyEq
    (Eventually.of_forall <| effSurvival_def f), hIic hgf_c hgf_int, hIoi hgf_c hgf_int⟩

private lemma scalar_max_zero_basic {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible 1 γc P) (y : ℝ) :
    P (optTradeSym 1 γc P y) + (γc / 2) * optTradeSym 1 γc P y ^ 2 ≤ y * optTradeSym 1 γc P y := by
  have h0 := hP.optTradeSym_isMaxOn_scalar (K := 1) le_rfl y (mem_univ (0 : ℝ))
  simp only [clientScalarPayoff_apply, Nat.cast_one, one_mul, mul_zero,
    hP.isPriceSchedule.map_zero, sub_zero, zero_pow two_ne_zero, Set.mem_ofPred_eq] at h0; linarith

private lemma mon_upper_integrable_basic {γc : ℝ} (hγc : 0 < γc) {f g : ℝ → ℝ} (hG : AssG g)
    (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Integrable (fun y ↦ ((y - g y) ^ 2 / (2 * γc)) * f y) volume := by
  obtain ⟨_, hg2_int⟩ := integrable_gf_of_assG hG hf_pos hf_cont hf_int hf2_int
  refine ((hf2_int.add hg2_int).const_mul (2 / (2 * γc))).mono'
    ((((continuous_id.sub (assG_iff.mp hG).1.continuous).pow 2).div_const _).mul
      hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (show (y - g y) ^ 2 ≤
    2 * (y ^ 2 + g y ^ 2) by nlinarith [sq_nonneg (y + g y)]) (by positivity))
    (hf_pos y).le).trans_eq (by dsimp only [Pi.add_apply]; ring)

private lemma dealerPayoffMon_gt_bot_iff_integrable_sq_basic {γc : ℝ} (hγc : 0 < γc)
    {f g P : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hP : IsAdmissible 1 γc P) :
    ⊥ < dealerPayoffMon γc 0 f g P ↔
      Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume := by
  let φ : ℝ → ℝ := fun y ↦ let n := optTradeSym 1 γc P y; (P n - g y * n) * f y
  have hcont_n := continuous_optTradeSym (K := 1) le_rfl hP
  have hφ_cont : Continuous φ :=
    ((hP.isPriceSchedule.continuous.comp hcont_n).sub
      ((assG_iff.mp hG).1.continuous.mul hcont_n)).mul hf_cont
  have hup_int := mon_upper_integrable_basic hγc hG hf_pos hf_cont hf_int hf2_int
  have hup_bd (y : ℝ) :
      P (optTradeSym 1 γc P y) - g y * optTradeSym 1 γc P y ≤ (y - g y) ^ 2 / (2 * γc) := by
    have h0 := scalar_max_zero_basic hP y
    have hsq : (y - g y) * optTradeSym 1 γc P y - (γc / 2) * optTradeSym 1 γc P y ^ 2 ≤
        (y - g y) ^ 2 / (2 * γc) :=
      (le_div_iff₀ (by positivity)).mpr <| by
        nlinarith [sq_nonneg (γc * optTradeSym 1 γc P y - (y - g y))]
    linarith
  have hpos_int : Integrable (fun y ↦ max (φ y) 0) volume :=
    hup_int.mono' (hφ_cont.max continuous_const).aestronglyMeasurable <| ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (mul_le_mul_of_nonneg_right (hup_bd y) (hf_pos y).le)
        (mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (hf_pos y).le)
  have hφ_eq : dealerPayoffMon γc 0 f g P = payoffEReal φ := by
    simp [dealerPayoffMon_def, φ]
  refine ⟨fun hgt ↦ ?_, fun hsq ↦ ?_⟩
  · have hi : Integrable φ volume := by
      by_contra hni; rw [hφ_eq, payoffEReal_of_not_integrable_of_posPart hni hpos_int] at hgt
      exact lt_irrefl ⊥ hgt
    have hub : Integrable (fun y ↦ 4 / γc * (((y - g y) ^ 2 / γc) * f y - φ y)) volume :=
      ((hup_int.const_mul 2).congr (ae_of_all _ fun y ↦ by
        dsimp only; field_simp [hγc.ne'])).sub hi |>.const_mul _
    refine hub.mono' ((hcont_n.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    set n := optTradeSym 1 γc P y; have h0 := scalar_max_zero_basic hP y
    have hdiv : (γc / 4) * n ^ 2 + (P n - g y * n) ≤ (y - g y) ^ 2 / γc :=
      (le_div_iff₀ hγc).mpr <| by
        have h1 : P n - g y * n ≤ (y - g y) * n - (γc / 2) * n ^ 2 := by linarith
        nlinarith [sq_nonneg ((y - g y) - (γc / 2) * n), mul_le_mul_of_nonneg_left h1 hγc.le]
    have hsub := mul_le_mul_of_nonneg_right hdiv (hf_pos y).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf_pos y).le)]
    exact (show n ^ 2 * f y = 4 / γc * ((γc / 4 * n ^ 2) * f y) by field_simp [hγc.ne']).trans_le <|
      mul_le_mul_of_nonneg_left (by dsimp only [φ, n] at *; linarith) (by positivity)
  · obtain ⟨_, hg2_int⟩ := integrable_gf_of_assG hG hf_pos hf_cont hf_int hf2_int
    let c₀ := |(limUnder (𝓝[<] 0) (deriv P) + limUnder (𝓝[>] 0) (deriv P)) / 2|
    have hi : Integrable φ volume :=
      ((hup_int.add (((hf_int.const_mul (c₀ ^ 2 / 2)).add (hg2_int.div_const 2)).add
        (hsq.const_mul (1 + γc / 2))))).mono' hφ_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        set n := optTradeSym 1 γc P y
        have hlow : -c₀ * |n| - (γc / 2) * n ^ 2 ≤ P n := (lem_schedule_1_estimate hγc hP y).2.2.1
        have hgn : |g y * n| ≤ g y ^ 2 / 2 + n ^ 2 / 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|g y| - |n|), sq_abs (g y), sq_abs n]
        have hnn : 0 ≤ c₀ ^ 2 / 2 + g y ^ 2 / 2 + (1 + γc / 2) * n ^ 2 := by positivity
        have hbd : |P n - g y * n| ≤ (y - g y) ^ 2 / (2 * γc) +
            (c₀ ^ 2 / 2 + g y ^ 2 / 2 + (1 + γc / 2) * n ^ 2) := abs_le.mpr ⟨by
          nlinarith [sq_nonneg (c₀ - |n|), sq_abs n, (abs_le.mp hgn).2,
            show (0 : ℝ) ≤ (y - g y) ^ 2 / (2 * γc) by positivity],
          by linarith [hup_bd y, hnn]⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le]
        exact (mul_le_mul_of_nonneg_right hbd (hf_pos y).le).trans_eq
          (by simp only [Pi.add_apply]; ring))
    rw [hφ_eq, payoffEReal_of_integrable hi]; exact EReal.bot_lt_coe _

private lemma symMarginal_bounds_pos_basic {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible 1 γc P)
    {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    limUnder (𝓝[>] 0) (deriv P) ≤ γc * x + deriv P x ∧ γc * x + deriv P x ≤ γc * b + deriv P b :=
  let hsm := strictMonoOn_symMarginal (K := 1) le_rfl hP
  have ht : Tendsto (fun t ↦ γc * t + deriv P t) (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) (deriv P))) := by
    simpa only [Nat.cast_one, one_mul, mul_zero, zero_add, id] using
      ((tendsto_const_nhds (x := γc)).mul continuousWithinAt_id).add
        (tendsto_deriv_right_zero_of_isAdmissible_one hP)
  ⟨le_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsGT hx) fun _ h ↦ by
      simpa only [Nat.cast_one, one_mul] using (hsm h.1.ne' hx.ne' h.2).le),
    by simpa only [Nat.cast_one, one_mul] using hsm.monotoneOn hx.ne' (hx.trans_le hxb).ne' hxb⟩

private lemma symMarginal_bounds_neg_basic {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible 1 γc P)
    {a x : ℝ} (hax : a ≤ x) (hx : x < 0) :
    γc * a + deriv P a ≤ γc * x + deriv P x ∧ γc * x + deriv P x ≤ limUnder (𝓝[<] 0) (deriv P) :=
  let hsm := strictMonoOn_symMarginal (K := 1) le_rfl hP
  have ht : Tendsto (fun t ↦ γc * t + deriv P t) (𝓝[<] 0) (𝓝 (limUnder (𝓝[<] 0) (deriv P))) := by
    simpa only [Nat.cast_one, one_mul, mul_zero, zero_add, id] using
      ((tendsto_const_nhds (x := γc)).mul continuousWithinAt_id).add
        (tendsto_deriv_left_zero_of_isAdmissible_one hP)
  ⟨by simpa only [Nat.cast_one, one_mul] using hsm.monotoneOn (hax.trans_lt hx).ne hx.ne hax,
    ge_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsLT hx) fun _ h ↦ by
      simpa only [Nat.cast_one, one_mul] using (hsm hx.ne h.2.ne h.1).le)⟩

private lemma abs_deriv_le_basic {γc l r x : ℝ} (n : ℝ) {P : ℝ → ℝ} (hγc : 0 < γc)
    (hl : l ≤ γc * x + deriv P x) (hr : γc * x + deriv P x ≤ r) (hx : |x| ≤ |n|) :
    |deriv P x| ≤ |l| + |r| + γc * |n| := by
  have h1 : |γc * x + deriv P x| ≤ |l| + |r| :=
    abs_le.mpr ⟨by linarith [neg_le_abs l, abs_nonneg r], by linarith [le_abs_self r, abs_nonneg l]⟩
  have h2 : |γc * x| ≤ γc * |n| := (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
    hx hγc.le |>.trans_eq' (by rw [abs_of_pos hγc]))
  rw [show deriv P x = (γc * x + deriv P x) - γc * x by ring]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma intervalIntegral_deriv_basic {γc : ℝ} (hγc : 0 < γc) {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) {n : ℝ} (hn : n ≠ 0) :
    IntervalIntegrable (deriv P) volume 0 n ∧ ∫ x in (0 : ℝ)..n, deriv P x = P n := by
  have hPs := hP.isPriceSchedule
  have hwm : Measurable (deriv P) := measurable_deriv P
  have hi_of {a b C : ℝ} (hab : a ≤ b) (hB : ∀ x ∈ Ioo a b, |deriv P x| ≤ C) :
      IntervalIntegrable (deriv P) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <| by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C)).mono'
        hwm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
          (Real.norm_eq_abs _).trans_le (hB x hx))
  rcases lt_or_gt_of_ne hn with h | h
  · have hi := hi_of h.le fun x hx ↦ let b := symMarginal_bounds_neg_basic hP hx.1.le hx.2
      abs_deriv_le_basic n hγc b.1 b.2 (by rw [abs_of_neg hx.2, abs_of_neg h]; linarith [hx.1])
    have hf := integral_eq_sub_of_hasDerivAt_of_le h.le hPs.continuous.continuousOn
      (fun x hx ↦ (hPs.differentiableAt hx.2.ne).hasDerivAt) hi
    rw [hPs.map_zero, zero_sub] at hf
    exact ⟨hi.symm, by rw [integral_symm, hf, neg_neg]⟩
  · have hi := hi_of h.le fun x hx ↦ let b := symMarginal_bounds_pos_basic hP hx.1 hx.2.le
      abs_deriv_le_basic n hγc b.1 b.2 (by rw [abs_of_pos hx.1, abs_of_pos h]; exact hx.2.le)
    have hf := integral_eq_sub_of_hasDerivAt_of_le h.le hPs.continuous.continuousOn
      (fun x hx ↦ (hPs.differentiableAt hx.1.ne').hasDerivAt) hi
    rw [hPs.map_zero, sub_zero] at hf; exact ⟨hi, hf⟩

private lemma integrable_fubini_half_basic {γc : ℝ} (hγc : 0 < γc) {f g P : ℝ → ℝ} (hG : AssG g)
    (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hsq : Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume)
    (s c₀ : ℝ) (hs : |s| = 1) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hlen : ∀ y, a y < b y → b y - a y = |optTradeSym 1 γc P y|)
    (hbnd : ∀ y, a y < b y → ∀ x ∈ Ioo (a y) (b y),
      |deriv P x| ≤ |c₀| + |y| + γc * |optTradeSym 1 γc P y|) :
    Integrable (fun p : ℝ × ℝ ↦ if a p.1 < p.2 ∧ p.2 < b p.1
      then s * (deriv P p.2 - g p.1) * f p.1 else 0) (volume.prod volume) := by
  obtain ⟨_, hg2_int⟩ := integrable_gf_of_assG hG hf_pos hf_cont hf_int hf2_int
  let F : ℝ × ℝ → ℝ := fun p ↦ if a p.1 < p.2 ∧ p.2 < b p.1
    then s * (deriv P p.2 - g p.1) * f p.1 else 0
  have hF_meas : Measurable F := Measurable.ite ((measurableSet_lt (ha.comp measurable_fst)
    measurable_snd).inter (measurableSet_lt measurable_snd (hb.comp measurable_fst)))
    ((measurable_const.mul (((measurable_deriv P).comp measurable_snd).sub
      ((assG_iff.mp hG).1.continuous.measurable.comp measurable_fst))).mul
      (hf_cont.measurable.comp measurable_fst)) measurable_const
  let B : ℝ → ℝ := fun y ↦ (c₀ ^ 2 / 2) * f y + (1 / 2) * (y ^ 2 * f y) +
    (1 / 2) * (g y ^ 2 * f y) + (3 / 2 + γc) * (optTradeSym 1 γc P y ^ 2 * f y)
  have hB_int : Integrable B volume := (((hf_int.const_mul (c₀ ^ 2 / 2)).add
    (hf2_int.const_mul (1 / 2))).add (hg2_int.const_mul (1 / 2))).add (hsq.const_mul _)
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF_meas.aestronglyMeasurable.eNorm]
  refine (lintegral_mono fun y ↦ ?_).trans_lt hB_int.hasFiniteIntegral
  let C := (|c₀| + |y| + |g y| + γc * |optTradeSym 1 γc P y|) * f y
  have hC : 0 ≤ C := mul_nonneg (by positivity) (hf_pos y).le
  by_cases hab : a y < b y
  · have hB_nn : 0 ≤ B y := by
      have := hf_pos y; have := sq_nonneg (optTradeSym 1 γc P y); dsimp [B]; positivity
    have hmul : |optTradeSym 1 γc P y| * C ≤ B y := by
      let n := optTradeSym 1 γc P y
      have h1 : |n| * (|c₀| + |y| + |g y| + γc * |n|) ≤
          c₀ ^ 2 / 2 + y ^ 2 / 2 + g y ^ 2 / 2 + (3 / 2 + γc) * n ^ 2 := by
        rw [show |n| * (|c₀| + |y| + |g y| + γc * |n|) = |n| * |c₀| + |n| * |y| +
          |n| * |g y| + γc * n ^ 2 by rw [← sq_abs n]; ring]
        nlinarith [sq_nonneg (|n| - |c₀|), sq_nonneg (|n| - |y|), sq_nonneg (|n| - |g y|),
          sq_abs n, sq_abs c₀, sq_abs y, sq_abs (g y)]
      exact (show |n| * C = (|n| * (|c₀| + |y| + |g y| + γc * |n|)) * f y by
        dsimp [C, n]; ring).trans_le ((mul_le_mul_of_nonneg_right h1 (hf_pos y).le).trans_eq
        (by dsimp [B, n]; ring))
    calc ∫⁻ x, ‖F (y, x)‖ₑ
      _ ≤ ∫⁻ x, (Ioo (a y) (b y)).indicator (fun _ ↦ ENNReal.ofReal C) x :=
        lintegral_mono fun x ↦ by
          by_cases hx : a y < x ∧ x < b y
          · simp only [F, hx.1, hx.2, and_self, ↓reduceIte, indicator_of_mem (mem_Ioo.mpr hx),
              Real.eNorm_eq_ofReal_abs, abs_mul, hs, one_mul, abs_of_nonneg (hf_pos y).le]
            exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (by linarith [hbnd y hab x hx])) (hf_pos y).le
          · simp [F, hx]
      _ = ENNReal.ofReal (|optTradeSym 1 γc P y| * C) := by
        rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
          ← ENNReal.ofReal_mul hC, hlen y hab, mul_comm C]
      _ ≤ ‖B y‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hB_nn]; exact ENNReal.ofReal_le_ofReal hmul
  · simp [F, show ∀ x, ¬(a y < x ∧ x < b y) from fun _ h ↦ hab (h.1.trans h.2)]

private lemma dealerPayoffMon_eq_fubini_basic {γc : ℝ} (hγc : 0 < γc) {f g P : ℝ → ℝ} (hG : AssG g)
    (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hP : IsAdmissible 1 γc P)
    (hsq : Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume) :
    IntegrableOn (fun n ↦ monPhiMinus γc 0 f g n (deriv P n + γc * n)) (Set.Iio 0) volume ∧
      IntegrableOn (fun n ↦ monPhiPlus γc 0 f g n (deriv P n + γc * n)) (Set.Ioi 0) volume ∧
      dealerPayoffMon γc 0 f g P =
        (((∫ n in Set.Iio 0, monPhiMinus γc 0 f g n (deriv P n + γc * n)) +
          (∫ n in Set.Ioi 0, monPhiPlus γc 0 f g n (deriv P n + γc * n)) : ℝ) : EReal) := by
  let nOfY := optTradeSym 1 γc P; let w := deriv P
  let yP : ℝ → ℝ := fun n ↦ deriv P n + γc * n
  have hn_meas : Measurable nOfY := (continuous_optTradeSym (K := 1) le_rfl hP).measurable
  obtain ⟨hgf_int, _⟩ := integrable_gf_of_assG hG hf_pos hf_cont hf_int hf2_int
  have hfoc {y : ℝ} (hy : nOfY y ≠ 0) : yP (nOfY y) = y := by
    simpa only [Nat.cast_one, one_mul, yP, add_comm] using optTradeSym_foc (K := 1) le_rfl hP hy
  have hF_pos : Integrable (fun p : ℝ × ℝ ↦ if 0 < p.2 ∧ p.2 < nOfY p.1
      then (w p.2 - g p.1) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_half_basic hγc hG hf_pos hf_cont hf_int hf2_int hsq 1
      (limUnder (𝓝[>] 0) (deriv P)) abs_one measurable_const hn_meas
      (fun y hy ↦ by rw [sub_zero, abs_of_pos hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨_, _⟩ ↦ by dsimp only [w]; simp only [one_mul])
    obtain ⟨h1, h2⟩ := symMarginal_bounds_pos_basic hP hx.1 hx.2.le
    rw [show γc * nOfY y + deriv P (nOfY y) = y by linear_combination hfoc hy.ne'] at h2
    exact abs_deriv_le_basic (nOfY y) hγc h1 h2
      (by rw [abs_of_pos hx.1, abs_of_pos hy]; exact hx.2.le)
  have hF_neg : Integrable (fun p : ℝ × ℝ ↦ if nOfY p.1 < p.2 ∧ p.2 < 0
      then (g p.1 - w p.2) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_half_basic hγc hG hf_pos hf_cont hf_int hf2_int hsq (-1)
      (limUnder (𝓝[<] 0) (deriv P)) (by simp) hn_meas measurable_const
      (fun y hy ↦ by rw [zero_sub, abs_of_neg hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨_, _⟩ ↦ by dsimp only [w]; split_ifs <;> ring)
    obtain ⟨h1, h2⟩ := symMarginal_bounds_neg_basic hP hx.1.le hx.2
    rw [show γc * nOfY y + deriv P (nOfY y) = y by linear_combination hfoc hy.ne] at h1
    exact (abs_deriv_le_basic (l := y) (r := limUnder (𝓝[<] 0) (deriv P)) (nOfY y) hγc h1 h2
      (by rw [abs_of_neg hx.2, abs_of_neg hy]; linarith [hx.1])).trans_eq (by ring)
  have hsm := strictMonoOn_symMarginal (K := 1) le_rfl hP
  have hcan (n : ℝ) (hn : n ≠ 0) : nOfY (yP n) = n := by
    simpa only [Nat.cast_one, one_mul, yP, add_comm] using
      optTradeSym_symMarginal_cancel (K := 1) le_rfl hP hn
  have h_eq_pos (y x : ℝ) (hx : 0 < x) : x < nOfY y ↔ x ∈ Set.Ioi 0 ∧ yP x < y :=
    ⟨fun h ↦ ⟨hx, by
        have := hsm hx.ne' (hx.trans h).ne' h; have := hfoc (hx.trans h).ne'
        simp only [Nat.cast_one, one_mul, yP] at *; linarith⟩,
      fun ⟨_, h⟩ ↦ lt_of_le_of_ne ((hcan x hx.ne').symm ▸ monotone_optTradeSym (K := 1) le_rfl
        hP h.le) fun he ↦ h.ne (by rw [he, hfoc (he ▸ hx).ne'])⟩
  have h_eq_neg (y x : ℝ) (hx : x < 0) : nOfY y < x ↔ x ∈ Set.Iio 0 ∧ y < yP x :=
    ⟨fun h ↦ ⟨hx, by
        have := hsm (h.trans hx).ne hx.ne h; have := hfoc (h.trans hx).ne
        simp only [Nat.cast_one, one_mul, yP] at *; linarith⟩,
      fun ⟨_, h⟩ ↦ lt_of_le_of_ne ((hcan x hx.ne).symm ▸ monotone_optTradeSym (K := 1) le_rfl
        hP h.le) fun he ↦ h.ne (by rw [← he, hfoc (he ▸ hx).ne])⟩
  have hrhs_pos (x : ℝ) : ((w x * ∫ y in Ioi (yP x), f y) - ∫ y in Ioi (yP x), g y * f y) =
      monPhiPlus γc 0 f g x (yP x) := by
    rw [monPhiPlus_apply, ← effSurvival_def, show w x = yP x - (0 + γc) * x by dsimp [w, yP]; ring]
  have hrhs_neg (x : ℝ) : (-(w x * ∫ y in Iic (yP x), f y) + ∫ y in Iic (yP x), g y * f y) =
      monPhiMinus γc 0 f g x (yP x) := by
    rw [monPhiMinus_apply, ← effCDF_def]; dsimp [w, yP]; ring
  have hint_pos : IntegrableOn (fun n ↦ monPhiPlus γc 0 f g n (yP n)) (Ioi 0) volume :=
    hF_pos.integral_prod_right.integrableOn.congr_fun (fun x hx ↦ by
      have hset : (fun y ↦ if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
          (Ioi (yP x)).indicator (fun y ↦ w x * f y - g y * f y) := funext fun y ↦ by
        by_cases hy : yP x < y <;> simp [hy, mem_Ioi.mp hx, h_eq_pos y x hx]; ring
      dsimp only; rw [hset, MeasureTheory.integral_indicator measurableSet_Ioi, integral_sub
        (hf_int.integrableOn.const_mul (w x)) hgf_int.integrableOn,
        MeasureTheory.integral_const_mul, hrhs_pos]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun n ↦ monPhiMinus γc 0 f g n (yP n)) (Iio 0) volume :=
    hF_neg.integral_prod_right.integrableOn.congr_fun (fun x hx ↦ by
      have hset : (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
          (Iio (yP x)).indicator (fun y ↦ g y * f y - w x * f y) := funext fun y ↦ by
        by_cases hy : y < yP x <;> simp [hy, mem_Iio.mp hx, h_eq_neg y x hx]; ring
      dsimp only; rw [hset, MeasureTheory.integral_indicator measurableSet_Iio,
        setIntegral_congr_set Iio_ae_eq_Iic, integral_sub hgf_int.integrableOn
        (hf_int.integrableOn.const_mul (w x)), MeasureTheory.integral_const_mul,
        sub_eq_neg_add, hrhs_neg]) measurableSet_Iio
  refine ⟨hint_neg, hint_pos, ?_⟩
  let φ : ℝ → ℝ := fun y ↦ (P (nOfY y) - g y * nOfY y) * f y
  have hφ_int : Integrable φ volume := by
    have hgt := (dealerPayoffMon_gt_bot_iff_integrable_sq_basic hγc hG hf_pos hf_cont hf_int
      hf2_int hP).mpr hsq
    by_contra hni
    have hcont_n := continuous_optTradeSym (K := 1) le_rfl hP
    have hφ_cont : Continuous φ :=
      ((hP.isPriceSchedule.continuous.comp hcont_n).sub
        ((assG_iff.mp hG).1.continuous.mul hcont_n)).mul hf_cont
    have hpos_int : Integrable (fun y ↦ max (φ y) 0) volume :=
      (mon_upper_integrable_basic hγc hG hf_pos hf_cont hf_int hf2_int).mono'
        (hφ_cont.max continuous_const).aestronglyMeasurable <| ae_of_all _ fun y ↦ by
        have h0 := scalar_max_zero_basic hP y
        have hsq' : (y - g y) * nOfY y - (γc / 2) * nOfY y ^ 2 ≤ (y - g y) ^ 2 / (2 * γc) :=
          (le_div_iff₀ (by positivity)).mpr <| by nlinarith [sq_nonneg (γc * nOfY y - (y - g y))]
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (mul_le_mul_of_nonneg_right (by dsimp only [nOfY] at *; linarith)
          (hf_pos y).le) (mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (hf_pos y).le)
    rw [dealerPayoffMon_def] at hgt
    have hgt' : ⊥ < payoffEReal φ := by simpa [φ, nOfY] using hgt
    rw [payoffEReal_of_not_integrable_of_posPart hni hpos_int] at hgt'
    exact lt_irrefl ⊥ hgt'
  have hdp_eq : dealerPayoffMon γc 0 f g P = ((∫ y, φ y : ℝ) : EReal) := by
    simpa only [dealerPayoffMon_def, zero_div, zero_mul, sub_zero, φ, nOfY] using
      payoffEReal_of_integrable hφ_int
  rw [hdp_eq]; congr 1
  have hm1 : MeasurableSet {y : ℝ | nOfY y < 0} := measurableSet_lt hn_meas measurable_const
  have hm2 : MeasurableSet {y : ℝ | 0 < nOfY y} := measurableSet_lt measurable_const hn_meas
  have hm0 : MeasurableSet {y : ℝ | nOfY y ≠ 0} :=
    (measurableSet_eq_fun hn_meas (measurable_const (a := (0 : ℝ)))).compl
  have hz : ∫ y in {y : ℝ | nOfY y ≠ 0}ᶜ, φ y = 0 := setIntegral_eq_zero_of_forall_eq_zero
    fun y hy ↦ by simp [φ, show nOfY y = 0 by simpa using hy, hP.isPriceSchedule.map_zero]
  have hsplit : ∫ y, φ y =
      (∫ y in {y : ℝ | nOfY y < 0}, φ y) + ∫ y in {y : ℝ | 0 < nOfY y}, φ y := by
    rw [← integral_add_compl hm0 hφ_int, hz, add_zero, show
      {y : ℝ | nOfY y ≠ 0} = {y : ℝ | nOfY y < 0} ∪ {y : ℝ | 0 < nOfY y} from Set.ext fun _ ↦
        ne_iff_lt_or_gt, setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦
          (show nOfY _ < 0 from h1).not_gt h2) hm2 hφ_int.integrableOn hφ_int.integrableOn]
  have hfub_pos := setIntegral_fubini_pos_eq hF_pos hn_meas measurableSet_Ioi (fun _ h ↦ h)
    h_eq_pos (fun y hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral_deriv_basic hγc hP hy.ne').1) hf_int hgf_int
  have hfub_neg := setIntegral_fubini_neg_eq hF_neg hn_meas measurableSet_Iio (fun _ h ↦ h)
    h_eq_neg (fun y hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral_deriv_basic hγc hP hy.ne).1.symm) hf_int hgf_int
  rw [hsplit, (setIntegral_congr_fun hm1 fun y hy ↦ by
      rw [integral_symm, (intervalIntegral_deriv_basic hγc hP hy.ne).2]; dsimp only [φ]; ring
    ).trans (hfub_neg.trans (setIntegral_congr_fun measurableSet_Iio fun n _ ↦ hrhs_neg n)),
    (setIntegral_congr_fun hm2 fun y hy ↦ by
      rw [(intervalIntegral_deriv_basic hγc hP hy.ne').2]
    ).trans (hfub_pos.trans (setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ hrhs_pos n))]

private lemma isAdmissible_quad_half {γc : ℝ} (hγc : 0 < γc) :
    IsAdmissible 1 γc (fun n ↦ (1 / 2 : ℝ) * n ^ 2) ∧
      ∀ y : ℝ, optTradeSym 1 γc (fun n ↦ (1 / 2 : ℝ) * n ^ 2) y = y / (γc + 1) := by
  let Q : ℝ → ℝ := fun n ↦ (1 / 2 : ℝ) * n ^ 2
  have hQ_ps : IsPriceSchedule Q := isPriceSchedule_iff.mpr
    ⟨continuous_const.mul (continuous_pow 2), by simp [Q],
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn⟩
  have hQ_d (n : ℝ) : deriv Q n = n :=
    (((hasDerivAt_pow 2 n).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num; ring)).deriv
  have hsc : StrictConvexOn ℝ Set.univ (fun n : ℝ ↦ (γc / 2) * n ^ 2 + Q n) :=
    (show (fun n : ℝ ↦ (γc / 2) * n ^ 2 + Q n) = fun n ↦ ((γc + 1) / 2) * n ^ 2 from
      funext fun _ ↦ by dsimp [Q]; ring) ▸ ⟨convex_univ, fun _ _ _ _ hxy _ _ ha hb hab ↦ by
      have h := (Even.strictConvexOn_pow (n := 2) even_two (by decide)).2 (mem_univ _)
        (mem_univ _) hxy ha hb hab
      simp only [smul_eq_mul] at h ⊢; nlinarith⟩
  have hlin (n : ℝ) : γc * n + deriv Q n = (γc + 1) * n := by rw [hQ_d]; ring
  have hAdm : IsAdmissible 1 γc Q := isAdmissible_one_iff.mpr ⟨hQ_ps, hsc,
    by simpa only [hlin, id] using (tendsto_id (α := ℝ)).const_mul_atBot (by linarith),
    by simpa only [hlin, id] using (tendsto_id (α := ℝ)).const_mul_atTop (by linarith)⟩
  refine ⟨hAdm, fun y ↦ (hAdm.optTradeSym_unique_scalar (K := 1) le_rfl fun n _ ↦ ?_).symm⟩
  simp only [clientScalarPayoff_apply, Nat.cast_one, one_mul, Q, Set.mem_ofPred_eq]
  have hmul : y / (γc + 1) * (γc + 1) = y := div_mul_cancel₀ _ (by linarith)
  have hdiff : y * (y / (γc + 1)) - 1 / 2 * (y / (γc + 1)) ^ 2 - γc / 2 * (y / (γc + 1)) ^ 2 -
      (y * n - 1 / 2 * n ^ 2 - γc / 2 * n ^ 2) =
      (γc + 1) / 2 * (n - y / (γc + 1)) ^ 2 := by
    linear_combination -(y / (γc + 1) - n) * hmul
  nlinarith [sq_nonneg (n - y / (γc + 1))]

private lemma isAdmissible_add_posPart {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) :
    let P₁ : ℝ → ℝ := fun n ↦ P n + max 0 n
    IsAdmissible 1 γc P₁ ∧ (∀ n < 0, deriv P₁ n = deriv P n) ∧
      (∀ n > 0, deriv P₁ n = deriv P n + 1) ∧
      ∀ y : ℝ, |optTradeSym 1 γc P₁ y| ≤ |optTradeSym 1 γc P y| := by
  intro P₁
  have hP1 := isAdmissible_one_iff.mp hP
  have hPs : IsPriceSchedule P₁ := by
    refine isPriceSchedule_iff.mpr ⟨hP1.1.continuous.add (continuous_const.max continuous_id),
      by simp [P₁, hP1.1.map_zero], ?_⟩
    have hneg : ContDiffOn ℝ 2 P₁ (Set.Iio 0) := (hP1.1.contDiffOn.mono fun _ hx ↦
      (mem_Iio.mp hx).ne).congr fun x hx ↦ by simp [P₁, (mem_Iio.mp hx).le]
    have hpos : ContDiffOn ℝ 2 P₁ (Set.Ioi 0) := ((hP1.1.contDiffOn.mono fun _ hx ↦
      (mem_Ioi.mp hx).ne').add contDiffOn_id).congr fun x hx ↦ by simp [P₁, (mem_Ioi.mp hx).le]
    rw [show ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 from Set.ext fun _ ↦ ne_iff_lt_or_gt]
    exact hneg.union_of_isOpen hpos isOpen_Iio isOpen_Ioi
  have hd_neg (n : ℝ) (hn : n < 0) : deriv P₁ n = deriv P n := by
    have hev : P₁ =ᶠ[𝓝 n] P := eventually_of_mem (Iio_mem_nhds hn) fun x hx ↦ by
      simp [P₁, (mem_Iio.mp hx).le]
    exact hev.deriv_eq
  have hd_pos (n : ℝ) (hn : 0 < n) : deriv P₁ n = deriv P n + 1 := by
    have hev : P₁ =ᶠ[𝓝 n] fun x ↦ P x + x := eventually_of_mem (Ioi_mem_nhds hn) fun x hx ↦ by
      simp [P₁, (mem_Ioi.mp hx).le]
    rw [hev.deriv_eq, ((hP1.1.differentiableAt hn.ne').hasDerivAt.fun_add (hasDerivAt_id' n)).deriv]
  have hconv_max : ConvexOn ℝ Set.univ (fun n : ℝ ↦ max (0 : ℝ) n) :=
    (convexOn_const 0 convex_univ).sup (convexOn_id convex_univ)
  have hsc : StrictConvexOn ℝ Set.univ (fun n ↦ (γc / 2) * n ^ 2 + P₁ n) :=
    (show (fun n ↦ (γc / 2) * n ^ 2 + P₁ n) =
      (fun n ↦ (γc / 2) * n ^ 2 + P n) + (fun n ↦ max 0 n) from
        funext fun n ↦ by dsimp [P₁]; ring) ▸ hP1.2.1.add_convexOn hconv_max
  have hbot : Tendsto (fun n ↦ γc * n + deriv P₁ n) atBot atBot :=
    hP1.2.2.1.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun n hn ↦ by dsimp only; rw [hd_neg n hn])
  have htop : Tendsto (fun n ↦ γc * n + deriv P₁ n) atTop atTop :=
    (hP1.2.2.2.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun n hn ↦ by dsimp only; rw [hd_pos n hn]; ring)
  have hAdm₁ : IsAdmissible 1 γc P₁ := isAdmissible_one_iff.mpr ⟨hPs, hsc, hbot, htop⟩
  refine ⟨hAdm₁, hd_neg, hd_pos, fun y ↦ ?_⟩
  set n := optTradeSym 1 γc P y; set n₁ := optTradeSym 1 γc P₁ y
  have hmax := hP.optTradeSym_isMaxOn_scalar (K := 1) le_rfl y
  have hmax₁ := hAdm₁.optTradeSym_isMaxOn_scalar (K := 1) le_rfl y
  have hsc_H : StrictConcaveOn ℝ Set.univ (clientScalarPayoff 1 γc P y) :=
    (show clientScalarPayoff 1 γc P y = (LinearMap.mul ℝ ℝ y : ℝ → ℝ) -
      fun t ↦ (γc / 2) * t ^ 2 + P t from funext fun t ↦ by simp; ring) ▸
      ((LinearMap.mul ℝ ℝ y).concaveOn convex_univ).sub_strictConvexOn hP1.2.1
  have hH₁ (t : ℝ) : clientScalarPayoff 1 γc P₁ y t =
      clientScalarPayoff 1 γc P y t - max 0 t := by
    simp only [clientScalarPayoff_apply, P₁]; ring
  rcases le_or_gt n 0 with hn | hn
  · have hn₁_eq : n = n₁ := hAdm₁.optTradeSym_unique_scalar (K := 1) le_rfl fun x _ ↦ by
      dsimp only [Set.mem_ofPred_eq]
      rw [hH₁ x, hH₁ n, max_eq_left hn, sub_zero]
      exact (sub_le_self _ (le_max_left 0 x)).trans (hmax (mem_univ x))
    rw [← hn₁_eq]
  · have hn₁_nonneg : 0 ≤ n₁ := by
      by_contra! hn₁_neg
      let a := n / (n - n₁); let b := -n₁ / (n - n₁)
      have ha : 0 < a := div_pos hn (by linarith)
      have hb : 0 < b := div_pos (neg_pos.mpr hn₁_neg) (by linarith)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [(by linarith : n - n₁ ≠ 0)]; ring
      have hc := hsc_H.2 (mem_univ n₁) (mem_univ n) (hn₁_neg.trans hn).ne ha hb hab
      have hmid : a * n₁ + b * n = 0 := by
        dsimp [a, b]; field_simp [(by linarith : n - n₁ ≠ 0)]; ring
      simp only [smul_eq_mul] at hc
      rw [hmid] at hc
      have h1 : clientScalarPayoff 1 γc P y n₁ < clientScalarPayoff 1 γc P y 0 := by
        have hle := hmax (mem_univ (0 : ℝ)); dsimp only [Set.mem_ofPred_eq, n, n₁] at *
        have hb_le := mul_le_mul_of_nonneg_left hle hb.le
        have h0_eq : (a + b) * clientScalarPayoff 1 γc P y 0 =
            clientScalarPayoff 1 γc P y 0 := by rw [hab, one_mul]
        have ha_lt : a * clientScalarPayoff 1 γc P y n₁ <
            a * clientScalarPayoff 1 γc P y 0 := by linarith
        exact (mul_lt_mul_iff_right₀ ha).mp ha_lt
      have h2 := hmax₁ (mem_univ 0)
      simp only [hH₁, max_eq_left le_rfl, sub_zero, Set.mem_ofPred_eq] at h2
      dsimp only [n₁] at hn₁_neg
      rw [max_eq_left hn₁_neg.le, sub_zero] at h2
      linarith
    have hn₁_le : n₁ ≤ n := by
      by_contra! hgt
      have h1 := hmax (mem_univ n₁)
      have h2 := hmax₁ (mem_univ n)
      simp only [hH₁, max_eq_right hn.le, Set.mem_ofPred_eq] at h2
      dsimp only [Set.mem_ofPred_eq, n, n₁] at h1 h2 ⊢
      linarith [le_max_right (0 : ℝ) n₁]
    rw [abs_of_nonneg hn₁_nonneg, abs_of_pos hn]; exact hn₁_le

/-- **Failure of Monopolistic Existence without Right-Tail Coercivity**: if `0 < γc`, `AssG g`,
`f` is continuous, positive, and has finite zeroth and second moments, and
`-(F̄/f)(y) + y - g(y) ≤ -c < 0` uniformly on `ℝ`, then no admissible schedule `P` maximizes
`dealerPayoffMon γc 0 f g P`. -/
theorem not_exists_maximizer_dealerPayoffMon_of_monRightFun_le_neg {γc : ℝ} (hγc : 0 < γc)
    {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hle : ∃ c > 0, ∀ y : ℝ, -(effSurvival f y / f y) + y - g y ≤ -c) :
    ¬ ∃ P : ℝ → ℝ, IsAdmissible 1 γc P ∧ ∀ Q : ℝ → ℝ, IsAdmissible 1 γc Q →
      dealerPayoffMon γc 0 f g Q ≤ dealerPayoffMon γc 0 f g P := by
  rintro ⟨P, hP, hPmax⟩
  obtain ⟨c, hc, hright_le⟩ := hle
  obtain ⟨hQ0_adm, hQ0_opt⟩ := isAdmissible_quad_half hγc
  have hQ0_sq : Integrable (fun y ↦ optTradeSym 1 γc (fun n ↦ (1 / 2 : ℝ) * n ^ 2) y ^ 2 * f y)
      volume := by
    refine (hf2_int.const_mul ((γc + 1)⁻¹ ^ 2)).congr (ae_of_all _ fun y ↦ ?_)
    simp_rw [hQ0_opt]; ring
  have hP_gt_bot : ⊥ < dealerPayoffMon γc 0 f g P :=
    ((dealerPayoffMon_gt_bot_iff_integrable_sq_basic hγc hG hf_pos hf_cont hf_int hf2_int
      hQ0_adm).mpr hQ0_sq).trans_le (hPmax _ hQ0_adm)
  have hP_sq : Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume :=
    (dealerPayoffMon_gt_bot_iff_integrable_sq_basic hγc hG hf_pos hf_cont hf_int hf2_int
      hP).mp hP_gt_bot
  let P₁ : ℝ → ℝ := fun n ↦ P n + max 0 n
  obtain ⟨hP1_adm, hd_neg, hd_pos, hP1_le⟩ := isAdmissible_add_posPart hP
  have hP1_sq : Integrable (fun y ↦ optTradeSym 1 γc P₁ y ^ 2 * f y) volume :=
    hP_sq.mono' (((continuous_optTradeSym (K := 1) le_rfl hP1_adm).pow 2).mul
      hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_pos y).le]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [sq_abs] using hP1_le y))
        (hf_pos y).le)
  obtain ⟨hI_P, hP_P, hval_P⟩ := dealerPayoffMon_eq_fubini_basic hγc hG hf_pos hf_cont hf_int
    hf2_int hP hP_sq
  obtain ⟨hI_P1, hP_P1, hval_P1⟩ := dealerPayoffMon_eq_fubini_basic hγc hG hf_pos hf_cont hf_int
    hf2_int hP1_adm hP1_sq
  have heq_neg : (∫ n in Set.Iio 0, monPhiMinus γc 0 f g n (deriv P₁ n + γc * n)) =
      ∫ n in Set.Iio 0, monPhiMinus γc 0 f g n (deriv P n + γc * n) :=
    setIntegral_congr_fun measurableSet_Iio fun n hn ↦ by rw [hd_neg n hn]
  obtain ⟨_, hFb_d, _, hGf_d⟩ := eff_hasDerivAt_basic hG hf_pos hf_cont hf_int hf2_int
  have hphi_lt (n : ℝ) (hn : 0 < n) :
      monPhiPlus γc 0 f g n (deriv P n + γc * n) <
        monPhiPlus γc 0 f g n (deriv P₁ n + γc * n) := by
    have hderiv (t : ℝ) : HasDerivAt (monPhiPlus γc 0 f g n)
        (f t * (γc * n - (-(effSurvival f t / f t) + t - g t))) t := by
      have h1 : HasDerivAt (fun u ↦ (u - γc * n) * effSurvival f u - ∫ x in Set.Ioi u, g x * f x)
          (1 * effSurvival f t + (t - γc * n) * -f t - -(g t * f t)) t :=
        ((((hasDerivAt_id' t).sub_const (γc * n)).mul (hFb_d t)).sub (hGf_d t))
      have h2 : HasDerivAt (monPhiPlus γc 0 f g n)
          (1 * effSurvival f t + (t - γc * n) * -f t - -(g t * f t)) t :=
        h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          simp only [monPhiPlus_apply, zero_add])
      refine h2.congr_deriv ?_
      field_simp [(hf_pos t).ne']; ring
    let y₀ := deriv P n + γc * n
    have hy₁ : deriv P₁ n + γc * n = y₀ + 1 := by rw [hd_pos n hn]; ring
    rw [hy₁]
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (monPhiPlus γc 0 f g n)
      (fun t ↦ f t * (γc * n - (-(effSurvival f t / f t) + t - g t))) (lt_add_one y₀)
      (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
      fun t _ ↦ hderiv t
    rw [add_sub_cancel_left, div_one] at hξ
    have hpos : 0 < f ξ * (γc * n - (-(effSurvival f ξ / f ξ) + ξ - g ξ)) :=
      mul_pos (hf_pos ξ) (by linarith [hright_le ξ, mul_pos hγc hn])
    linarith
  have hlt_pos : (∫ n in Set.Ioi 0, monPhiPlus γc 0 f g n (deriv P n + γc * n)) <
      ∫ n in Set.Ioi 0, monPhiPlus γc 0 f g n (deriv P₁ n + γc * n) := by
    let D : ℝ → ℝ := fun n ↦
      monPhiPlus γc 0 f g n (deriv P₁ n + γc * n) - monPhiPlus γc 0 f g n (deriv P n + γc * n)
    have hD_int : IntegrableOn D (Ioi 0) volume := hP_P1.sub hP_P
    have hD_pos : ∀ n ∈ Ioi (0 : ℝ), 0 < D n := fun n hn ↦ sub_pos.mpr (hphi_lt n hn)
    have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun x hx ↦ zero_lt_one.trans_le hx.1
    have hD_cont : ContinuousOn D (Icc 1 2) := by
      have hcd {ψ d : ℝ → ℝ} (hd : ∀ t, HasDerivAt ψ (d t) t) : Continuous ψ :=
        continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
      have hsurv_c := hcd hFb_d
      have hgf_c := hcd hGf_d
      have hy_c {Q : ℝ → ℝ} (hQ : IsPriceSchedule Q) :
          ContinuousOn (fun n ↦ deriv Q n + γc * n) (Icc 1 2) :=
        (hQ.continuousOn_deriv.mono fun x hx ↦ (zero_lt_one.trans_le (mem_Icc.mp hx).1).ne').add
          (continuousOn_const.mul continuousOn_id)
      have hφ_c {Q : ℝ → ℝ} (hQ : IsPriceSchedule Q) :
          ContinuousOn (fun n ↦ monPhiPlus γc 0 f g n (deriv Q n + γc * n)) (Icc 1 2) :=
        (((hy_c hQ).sub (continuousOn_const.mul continuousOn_id)).mul
          (hsurv_c.comp_continuousOn (hy_c hQ))).sub (hgf_c.comp_continuousOn (hy_c hQ)) |>.congr
          fun _ _ ↦ by simp only [monPhiPlus_apply, zero_add]; rfl
      exact (hφ_c hP1_adm.isPriceSchedule).sub (hφ_c hP.isPriceSchedule)
    obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num))
      hD_cont
    have hm_pos : 0 < D m := hD_pos m (hsub hm_mem)
    have h12 : D m ≤ ∫ n in Ioc (1 : ℝ) 2, D n := by
      have hci : (∫ _ in Ioc (1 : ℝ) 2, D m) ≤ ∫ n in Ioc (1 : ℝ) 2, D n :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hD_int.mono_set (Ioc_subset_Icc_self.trans hsub)) measurableSet_Ioc
          fun x hx ↦ hm_min (Ioc_subset_Icc_self hx)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2),
        smul_eq_mul] at hci
      linarith
    have hmono_int : (∫ n in Ioc (1 : ℝ) 2, D n) ≤ ∫ n in Ioi 0, D n :=
      setIntegral_mono_set hD_int (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        (hD_pos x hx).le) (Eventually.of_forall (Ioc_subset_Icc_self.trans hsub))
    have hD_int_pos : 0 < ∫ n in Ioi 0, D n := hm_pos.trans_le (h12.trans hmono_int)
    have hsub_eq : (∫ n in Ioi 0, D n) =
        (∫ n in Ioi 0, monPhiPlus γc 0 f g n (deriv P₁ n + γc * n)) -
          ∫ n in Ioi 0, monPhiPlus γc 0 f g n (deriv P n + γc * n) :=
      integral_sub hP_P1 hP_P
    linarith
  have hgt_payoff : dealerPayoffMon γc 0 f g P < dealerPayoffMon γc 0 f g P₁ := by
    rw [hval_P, hval_P1, EReal.coe_lt_coe_iff, heq_neg]; linarith
  exact hgt_payoff.not_ge (hPmax P₁ hP1_adm)

end MonopolistNonExistence

section ProductAssTypeWitness

private theorem iIndepFun_vecCons_three_ce {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f0 f1 f2 : Ω → ℝ}
    (h0 : IndepFun f0 (fun ω ↦ (f1 ω, f2 ω)) μ) (h12 : IndepFun f1 f2 μ) :
    iIndepFun ![f0, f1, f2] μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hsets; classical
  let A : Fin 3 → Set ℝ := fun i ↦ if i ∈ T then sets i else Set.univ
  have hA (i : Fin 3) : MeasurableSet (A i) := by by_cases hi : i ∈ T <;> simp [A, hi, hsets]
  have hm (i : Fin 3) (ω : Ω) :
      (i ∈ T → ![f0, f1, f2] i ω ∈ sets i) ↔ ![f0, f1, f2] i ω ∈ A i := by
    by_cases hi : i ∈ T <;> simp [A, hi]
  have hinter : (⋂ i ∈ T, ![f0, f1, f2] i ⁻¹' sets i) =
      f0 ⁻¹' A 0 ∩ (f1 ⁻¹' A 1 ∩ f2 ⁻¹' A 2) := by
    ext ω; simp only [mem_iInter, mem_preimage, mem_inter_iff]
    refine ⟨fun h ↦ ⟨(hm 0 ω).mp (h 0), (hm 1 ω).mp (h 1), (hm 2 ω).mp (h 2)⟩, ?_⟩
    rintro ⟨a0, a1, a2⟩ i hi; fin_cases i
    · exact (hm 0 ω).mpr a0 hi
    · exact (hm 1 ω).mpr a1 hi
    · exact (hm 2 ω).mpr a2 hi
  have hall : (∏ i : Fin 3, μ (![f0, f1, f2] i ⁻¹' A i)) =
      ∏ i ∈ T, μ (![f0, f1, f2] i ⁻¹' sets i) :=
    (Finset.prod_subset (Finset.subset_univ T) fun i _ hi ↦ by simp [A, hi]).symm.trans
      (Finset.prod_congr rfl fun i hi ↦ by simp [A, hi])
  rw [hinter, ← hall, Fin.prod_univ_three, mul_assoc]
  change μ (f0 ⁻¹' A 0 ∩ (fun ω ↦ (f1 ω, f2 ω)) ⁻¹' (A 1 ×ˢ A 2)) =
    μ (f0 ⁻¹' A 0) * (μ (f1 ⁻¹' A 1) * μ (f2 ⁻¹' A 2))
  rw [h0.measure_inter_preimage_eq_mul (A 0) (A 1 ×ˢ A 2) (hA 0) ((hA 1).prod (hA 2)),
    show (fun ω ↦ (f1 ω, f2 ω)) ⁻¹' (A 1 ×ˢ A 2) = f1 ⁻¹' A 1 ∩ f2 ⁻¹' A 2 from rfl,
    h12.measure_inter_preimage_eq_mul (A 1) (A 2) (hA 1) (hA 2)]

/-- Joint product-space `AssType` witness on `ℝ × ℝ × ℝ` for arbitrary positive log-concave
densities `fM` and `fS`. -/
theorem exists_assType_of_isLogConcavePDF {fM fS : ℝ → ℝ}
    (hfM : IsLogConcavePDF fM) (hfM_pos : ∀ m, 0 < fM m)
    (hfS : IsLogConcavePDF fS) (hfS_pos : ∀ s, 0 < fS s) :
    ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)), AssType fM fS ε S M μ := by
  let νS : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (fS s)
  let νM : Measure ℝ := volume.withDensity fun m ↦ ENNReal.ofReal (fM m)
  have hνS : IsProbabilityMeasure νS := hfS.isProbabilityMeasure_withDensity
  have hνM : IsProbabilityMeasure νM := hfM.isProbabilityMeasure_withDensity
  let μ : Measure (ℝ × ℝ × ℝ) := (gaussianReal 0 1).prod (νS.prod νM)
  let ε : ℝ × ℝ × ℝ → ℝ := Prod.fst
  let S : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.1
  let M : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.2
  have hS_meas : Measurable S := measurable_fst.comp measurable_snd
  have hM_meas : Measurable M := measurable_snd.comp measurable_snd
  have hS_law : μ.map S = νS := by
    change μ.map (Prod.fst ∘ Prod.snd) = νS
    rw [← Measure.map_map measurable_fst measurable_snd, measurePreserving_snd.map_eq,
      measurePreserving_fst.map_eq]
  have hM_law : μ.map M = νM := by
    change μ.map (Prod.snd ∘ Prod.snd) = νM
    rw [← Measure.map_map measurable_snd measurable_snd, measurePreserving_snd.map_eq,
      measurePreserving_snd.map_eq]
  have hε_int : Integrable ε μ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp
      (by rw [measurePreserving_fst.map_eq]; exact (memLp_id_gaussianReal 1).integrable le_rfl)
  have hε_mean : ∫ ω, ε ω ∂μ = 0 := by
    have h := integral_map (μ := μ) measurable_fst.aemeasurable measurable_id.aestronglyMeasurable
    rw [measurePreserving_fst.map_eq] at h
    simpa only [ε, id_eq, integral_id_gaussianReal] using h.symm
  have h0 : IndepFun ε (fun ω ↦ (S ω, M ω)) μ := indepFun_prod measurable_id measurable_id
  have h12 : IndepFun S M μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable hM_meas.aemeasurable]
    change μ.map Prod.snd = (μ.map S).prod (μ.map M)
    rw [measurePreserving_snd.map_eq, hS_law, hM_law]
  exact ⟨ε, S, M, μ, assType_iff.mpr ⟨inferInstance, hfM, hfM_pos, hfS, hfS_pos,
    hM_law, hS_law, hε_int, hε_mean, iIndepFun_vecCons_three_ce h0 h12⟩⟩

end ProductAssTypeWitness

section Erratum1a_Laplace

/-- Two-sided Laplace probability density `(r / 2) * exp (-r * |x|)` with rate `r > 0`. -/
noncomputable def laplaceDensity (r x : ℝ) : ℝ := (r / 2) * Real.exp (-r * |x|)

theorem laplaceDensity_def (r x : ℝ) :
    laplaceDensity r x = (r / 2) * Real.exp (-r * |x|) := by rfl

private lemma continuous_laplaceDensity (r : ℝ) : Continuous (laplaceDensity r) := by
  change Continuous (fun x ↦ (r / 2) * Real.exp (-r * |x|))
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))

lemma isLogConcavePDF_laplaceDensity {r : ℝ} (hr : 0 < r) :
    IsLogConcavePDF (laplaceDensity r) := by
  refine isLogConcavePDF_iff.mpr ⟨fun x ↦ by dsimp [laplaceDensity]; positivity,
    ((TauCeti.integrable_exp_neg_mul_abs hr).const_mul (r / 2)).congr (ae_of_all _ fun x ↦ by
      simp [laplaceDensity, neg_mul]), ?_, ?_⟩
  · rw [show (fun x ↦ laplaceDensity r x) = fun x ↦ (r / 2) * Real.exp (-(r * |x|)) from
        funext fun x ↦ by simp [laplaceDensity, neg_mul],
      MeasureTheory.integral_const_mul, TauCeti.integral_exp_neg_mul_abs hr]
    field_simp [hr.ne']
  · have hconc : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -(r * |x|)) :=
      ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
        simp only [smul_eq_mul]
        have htri := abs_add_le (a * x) (b * y)
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
        nlinarith⟩
    rw [show (fun x : ℝ ↦ ENNReal.ofReal (laplaceDensity r x)) =
        (fun _ ↦ ENNReal.ofReal (r / 2)) *
          fun x ↦ ENNReal.ofReal (Real.exp (-(r * |x|))) from funext fun x ↦ by
      simp only [laplaceDensity, Pi.mul_apply, neg_mul,
        ENNReal.ofReal_mul (by positivity : 0 ≤ r / 2)]]
    exact (TauCeti.logConcave_const _).mul (TauCeti.logConcave_ofReal_exp_iff.mpr hconc)

private lemma laplace_12_effDensity_nonneg {y : ℝ} (hy : 0 ≤ y) :
    effDensity (laplaceDensity 2) (laplaceDensity 1) 1 y =
      (2 / 3 : ℝ) * Real.exp (-y) - (1 / 3 : ℝ) * Real.exp (-2 * y) := by
  let fS := laplaceDensity 1; let fM := laplaceDensity 2
  let h : ℝ → ℝ := fun m ↦ fS (y + 1 * m) * fM m
  have hh_cont : Continuous h :=
    ((continuous_laplaceDensity 1).comp
      (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_laplaceDensity 2)
  have hh_int : Integrable h volume := by
    have hb : Integrable (fun m ↦ (1 / 2 : ℝ) * Real.exp (-(2 * |m|))) volume :=
      (TauCeti.integrable_exp_neg_mul_abs two_pos).const_mul _
    refine hb.mono' hh_cont.aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
    have hexp : Real.exp (-1 * |y + 1 * m|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (y + 1 * m)])
    have hfS_nn : 0 ≤ fS (y + 1 * m) := by dsimp [fS, laplaceDensity]; positivity
    have hfM_nn : 0 ≤ fM m := by dsimp [fM, laplaceDensity]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hfS_nn hfM_nn)]
    have h1 : fS (y + 1 * m) ≤ 1 / 2 := by
      dsimp [fS, laplaceDensity]; linarith
    have h2 : fM m = Real.exp (-(2 * |m|)) := by
      dsimp [fM, laplaceDensity]; norm_num
    calc h m = fS (y + 1 * m) * fM m := rfl
      _ ≤ (1 / 2) * Real.exp (-(2 * |m|)) := by
          rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hsplit : ∫ m, h m =
      (∫ m in Iic (-y), h m) + (∫ m in Ioc (-y) 0, h m) + (∫ m in Ioi 0, h m) := by
    have h1 := (integral_add_compl (measurableSet_Iic (a := -y)) hh_int).symm
    rw [Set.compl_Iic] at h1
    have h2 := setIntegral_union (Ioc_disjoint_Ioi (a := -y) (le_refl (0 : ℝ)))
      measurableSet_Ioi hh_int.integrableOn hh_int.integrableOn
    rw [Ioc_union_Ioi_eq_Ioi (by linarith : -y ≤ 0)] at h2
    linarith
  have hpos : ∫ m in Ioi 0, h m = (1 / 6 : ℝ) * Real.exp (-y) := by
    have heq : ∀ m ∈ Ioi (0 : ℝ), h m = (1 / 2 : ℝ) * Real.exp (-y) *
        (m ^ 0 * Real.exp (-(3 * m))) := fun m hm ↦ by
      have hm0 : 0 < m := mem_Ioi.mp hm
      simp only [h, fS, fM, laplaceDensity, one_mul, pow_zero, abs_of_pos hm0,
        abs_of_nonneg (by linarith : 0 ≤ y + m)]
      rw [show (1 / 2 : ℝ) * Real.exp (-1 * (y + m)) * ((2 / 2 : ℝ) * Real.exp (-2 * m)) =
          (1 / 2 : ℝ) * (Real.exp (-1 * (y + m)) * Real.exp (-2 * m)) by ring, ← Real.exp_add,
        show -1 * (y + m) + -2 * m = -y + -(3 * m) by ring, Real.exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (by norm_num : (0 : ℝ) < 3)]
    norm_num; ring
  have hmid : ∫ m in Ioc (-y) 0, h m =
      (1 / 2 : ℝ) * Real.exp (-y) - (1 / 2 : ℝ) * Real.exp (-2 * y) := by
    rw [← intervalIntegral.integral_of_le (by linarith : -y ≤ 0)]
    have heq : Set.EqOn h (fun m ↦ (1 / 2 : ℝ) * Real.exp (-y) * Real.exp m) (uIcc (-y) 0) :=
      fun m hm ↦ by
        rw [uIcc_of_le (by linarith : -y ≤ 0)] at hm
        simp only [h, fS, fM, laplaceDensity, one_mul,
          abs_of_nonneg (by linarith [hm.1] : 0 ≤ y + m), abs_of_nonpos hm.2]
        rw [show (1 / 2 : ℝ) * Real.exp (-1 * (y + m)) * ((2 / 2 : ℝ) * Real.exp (-2 * -m)) =
            (1 / 2 : ℝ) * (Real.exp (-1 * (y + m)) * Real.exp (-2 * -m)) by ring,
          ← Real.exp_add, show -1 * (y + m) + -2 * -m = -y + m by ring, Real.exp_add]
        ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_exp x)
        (Real.continuous_exp.intervalIntegrable _ _),
      Real.exp_zero,
      show (1 / 2 : ℝ) * Real.exp (-y) * (1 - Real.exp (-y)) =
        (1 / 2 : ℝ) * Real.exp (-y) - (1 / 2 : ℝ) * (Real.exp (-y) * Real.exp (-y)) by ring,
      ← Real.exp_add, show -y + -y = -2 * y by ring]
  have hneg : ∫ m in Iic (-y), h m = (1 / 6 : ℝ) * Real.exp (-2 * y) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm,
      ← MeasureTheory.integral_indicator measurableSet_Iio]
    have hshift := integral_sub_left_eq_self (fun m ↦ (Iio (-y)).indicator h m) volume (-y)
    have hind : (fun t ↦ (Iio (-y)).indicator h (-y - t)) =
        (Ioi (0 : ℝ)).indicator fun t ↦ (1 / 2 : ℝ) * Real.exp (-2 * y) *
          (t ^ 0 * Real.exp (-(3 * t))) := funext fun t ↦ by
      by_cases ht : 0 < t
      · simp only [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (show -y - t ∈ Iio (-y) from
          by simp; linarith), h, fS, fM, laplaceDensity, one_mul, pow_zero]
        rw [abs_of_neg (by linarith : y + (-y - t) < 0), abs_of_nonpos (by linarith : -y - t ≤ 0),
          show (1 / 2 : ℝ) * Real.exp (-1 * -(y + (-y - t))) *
              ((2 / 2 : ℝ) * Real.exp (-2 * -(-y - t))) =
            (1 / 2 : ℝ) * (Real.exp (-1 * -(y + (-y - t))) * Real.exp (-2 * -(-y - t))) by ring,
          ← Real.exp_add,
          show -1 * -(y + (-y - t)) + -2 * -(-y - t) = -2 * y + -(3 * t) by ring, Real.exp_add]
        ring
      · have hn : ¬(-y - t ∈ Iio (-y)) := by simp; linarith
        simp [indicator_of_notMem hn,
          indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from by simpa using ht)]
    rw [← hshift, hind, MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (by norm_num : (0 : ℝ) < 3)]
    norm_num; ring
  rw [effDensity_def]; change ∫ m, h m = _; linarith

private lemma laplace_12_effDensity (y : ℝ) :
    effDensity (laplaceDensity 2) (laplaceDensity 1) 1 y =
      (2 / 3 : ℝ) * Real.exp (-|y|) - (1 / 3 : ℝ) * Real.exp (-2 * |y|) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, laplace_12_effDensity_nonneg hy]
  · have hsym : effDensity (laplaceDensity 2) (laplaceDensity 1) 1 y =
        effDensity (laplaceDensity 2) (laplaceDensity 1) 1 (-y) := by
      rw [effDensity_def, effDensity_def, ← integral_neg_eq_self]
      refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
      simp only [laplaceDensity, one_mul]
      rw [abs_neg, show y + -m = -(-y + m) by ring, abs_neg]
    rw [hsym, abs_of_nonpos hy, laplace_12_effDensity_nonneg (neg_nonneg.mpr hy)]

private lemma laplace_12_num_nonneg {y : ℝ} (hy : 0 ≤ y) :
    (∫ m : ℝ, m * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) =
      -(4 / 9 : ℝ) * Real.exp (-y) + ((1 / 3 : ℝ) * y + 4 / 9) * Real.exp (-2 * y) := by
  let fS := laplaceDensity 1; let fM := laplaceDensity 2
  let h : ℝ → ℝ := fun m ↦ m * fS (y + 1 * m) * fM m
  have hh_cont : Continuous h :=
    (continuous_id.mul ((continuous_laplaceDensity 1).comp
      (continuous_const.add (continuous_const.mul continuous_id)))).mul
      (continuous_laplaceDensity 2)
  have hh_int : Integrable h volume := by
    have hb : Integrable (fun m : ℝ ↦ (1 / 2 : ℝ) * (|m| * Real.exp (-2 * |m|))) volume := by
      have hi := (isLogConcavePDF_laplaceDensity two_pos).integrable_pow_mul 1
      have ha : Integrable (fun m : ℝ ↦ |m ^ 1 * laplaceDensity 2 m|) volume := hi.abs
      refine ha.const_mul (1 / 2 : ℝ) |>.congr (ae_of_all _ fun m ↦ ?_)
      dsimp only
      rw [pow_one, laplaceDensity, show (2 : ℝ) / 2 = 1 by norm_num, one_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
    refine hb.mono' hh_cont.aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
    have hexp : Real.exp (-1 * |y + 1 * m|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (y + 1 * m)])
    have hfS_nn : 0 ≤ fS (y + 1 * m) := by dsimp [fS, laplaceDensity]; positivity
    have hfM_nn : 0 ≤ fM m := by dsimp [fM, laplaceDensity]; positivity
    have h1 : fS (y + 1 * m) ≤ 1 / 2 := by dsimp [fS, laplaceDensity]; linarith
    have h2 : fM m = Real.exp (-2 * |m|) := by dsimp [fM, laplaceDensity]; norm_num
    rw [Real.norm_eq_abs, show h m = m * (fS (y + 1 * m) * fM m) by dsimp [h]; ring, abs_mul,
      abs_of_nonneg (mul_nonneg hfS_nn hfM_nn), h2]
    calc |m| * (fS (y + 1 * m) * Real.exp (-2 * |m|))
        ≤ |m| * ((1 / 2 : ℝ) * Real.exp (-2 * |m|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (abs_nonneg m)
      _ = (1 / 2 : ℝ) * (|m| * Real.exp (-2 * |m|)) := by ring
  have hsplit : ∫ m, h m =
      (∫ m in Iic (-y), h m) + (∫ m in Ioc (-y) 0, h m) + (∫ m in Ioi 0, h m) := by
    have h1 := (integral_add_compl (measurableSet_Iic (a := -y)) hh_int).symm
    rw [Set.compl_Iic] at h1
    have h2 := setIntegral_union (Ioc_disjoint_Ioi (a := -y) (le_refl (0 : ℝ)))
      measurableSet_Ioi hh_int.integrableOn hh_int.integrableOn
    rw [Ioc_union_Ioi_eq_Ioi (by linarith : -y ≤ 0)] at h2
    linarith
  have hpos : ∫ m in Ioi 0, h m = (1 / 18 : ℝ) * Real.exp (-y) := by
    have heq : ∀ m ∈ Ioi (0 : ℝ), h m = (1 / 2 : ℝ) * Real.exp (-y) *
        (m ^ 1 * Real.exp (-(3 * m))) := fun m hm ↦ by
      have hm0 : 0 < m := mem_Ioi.mp hm
      simp only [h, fS, fM, laplaceDensity, one_mul, pow_one, abs_of_pos hm0,
        abs_of_nonneg (by linarith : 0 ≤ y + m)]
      rw [show m * ((1 / 2 : ℝ) * Real.exp (-1 * (y + m))) * ((2 / 2 : ℝ) * Real.exp (-2 * m)) =
          (1 / 2 : ℝ) * m * (Real.exp (-1 * (y + m)) * Real.exp (-2 * m)) by ring, ← Real.exp_add]
      rw [show -1 * (y + m) + -2 * m = -y + -(3 * m) by ring, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by norm_num : (0 : ℝ) < 3)]
    norm_num; ring
  have hmid : ∫ m in Ioc (-y) 0, h m =
      -(1 / 2 : ℝ) * Real.exp (-y) + (1 / 2 : ℝ) * (y + 1) * Real.exp (-2 * y) := by
    rw [← intervalIntegral.integral_of_le (by linarith : -y ≤ 0)]
    have heq : Set.EqOn h (fun m ↦ (1 / 2 : ℝ) * Real.exp (-y) * (m * Real.exp m)) (uIcc (-y) 0) :=
      fun m hm ↦ by
        rw [uIcc_of_le (by linarith : -y ≤ 0)] at hm
        simp only [h, fS, fM, laplaceDensity, one_mul,
          abs_of_nonneg (by linarith [hm.1] : 0 ≤ y + m), abs_of_nonpos hm.2]
        rw [show m * ((1 / 2 : ℝ) * Real.exp (-1 * (y + m))) *
              ((2 / 2 : ℝ) * Real.exp (-2 * -m)) =
            (1 / 2 : ℝ) * m * (Real.exp (-1 * (y + m)) * Real.exp (-2 * -m)) by ring,
          ← Real.exp_add, show -1 * (y + m) + -2 * -m = -y + m by ring, Real.exp_add]
        ring
    have hd : ∀ m ∈ uIcc (-y) 0,
        HasDerivAt (fun t ↦ (t - 1) * Real.exp t) (m * Real.exp m) m := fun m _ ↦
      (((hasDerivAt_id' m).sub_const 1).mul (Real.hasDerivAt_exp m)).congr_deriv (by ring)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul Real.continuous_exp).intervalIntegrable _ _)]
    simp only [zero_sub, Real.exp_zero, mul_one]
    have hexp2 : Real.exp (-y) * Real.exp (-y) = Real.exp (-2 * y) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination (1 / 2 : ℝ) * (y + 1) * hexp2
  have hneg : ∫ m in Iic (-y), h m =
      (-(1 / 6 : ℝ) * y - 1 / 18) * Real.exp (-2 * y) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm,
      ← MeasureTheory.integral_indicator measurableSet_Iio]
    have hshift := integral_sub_left_eq_self (fun m ↦ (Iio (-y)).indicator h m) volume (-y)
    have hind : (fun t ↦ (Iio (-y)).indicator h (-y - t)) =
        (Ioi (0 : ℝ)).indicator fun t ↦ (1 / 2 : ℝ) * Real.exp (-2 * y) *
          (-y * (t ^ 0 * Real.exp (-(3 * t))) - t ^ 1 * Real.exp (-(3 * t))) := funext fun t ↦ by
      by_cases ht : 0 < t
      · simp only [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (show -y - t ∈ Iio (-y) from
          by simp; linarith), h, fS, fM, laplaceDensity, one_mul, pow_zero, pow_one]
        rw [abs_of_neg (by linarith : y + (-y - t) < 0), abs_of_nonpos (by linarith : -y - t ≤ 0)]
        rw [show (-y - t) * ((1 / 2 : ℝ) * Real.exp (-1 * -(y + (-y - t)))) *
              ((2 / 2 : ℝ) * Real.exp (-2 * -(-y - t))) =
            (1 / 2 : ℝ) * (-y - t) * (Real.exp (-t) * Real.exp (-2 * y - 2 * t)) by ring_nf,
          ← Real.exp_add, show -t + (-2 * y - 2 * t) = -2 * y + -(3 * t) by ring, Real.exp_add]
        ring
      · have hn : ¬(-y - t ∈ Iio (-y)) := by simp; linarith
        simp [indicator_of_notMem hn,
          indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from by simpa using ht)]
    rw [← hshift, hind, MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.integral_const_mul]
    have hi0 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (by norm_num : (0 : ℝ) < 3))
    have hi1 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (by norm_num : (0 : ℝ) < 3))
    rw [integral_sub (hi0.const_mul _) hi1, MeasureTheory.integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (by norm_num : (0 : ℝ) < 3),
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by norm_num : (0 : ℝ) < 3)]
    norm_num; ring
  rw [hsplit, hpos, hmid, hneg]; ring

private lemma laplace_12_sub_condMean_mul_nonneg {y : ℝ} (hy : 0 ≤ y) :
    let f := effDensity (laplaceDensity 2) (laplaceDensity 1) 1
    let g := condMean (laplaceDensity 2) (laplaceDensity 1) 1
    (y - g y) * f y =
      (4 / 9 : ℝ) * Real.exp (-y) - ((1 / 3 : ℝ) * y + 4 / 9) * Real.exp (-2 * y) := by
  intro f g
  have hf_pos : 0 < f y := effDensity_pos_of_pdf (isLogConcavePDF_laplaceDensity two_pos)
    (isLogConcavePDF_laplaceDensity one_pos)
    (fun _ ↦ by dsimp [laplaceDensity]; positivity)
    (fun _ ↦ by dsimp [laplaceDensity]; positivity) one_ne_zero y
  have hden : (∫ m, laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) = f y :=
    (effDensity_def _ _ _ _).symm
  have hc0 : Continuous (fun m ↦ laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) :=
    ((continuous_laplaceDensity 1).comp
      (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_laplaceDensity 2)
  have hi0 : Integrable (fun m ↦ laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) volume := by
    have hb : Integrable (fun m ↦ (1 / 2 : ℝ) * Real.exp (-(2 * |m|))) volume :=
      (TauCeti.integrable_exp_neg_mul_abs two_pos).const_mul _
    refine hb.mono' hc0.aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
    have hexp : Real.exp (-1 * |y + 1 * m|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (y + 1 * m)])
    have h1 : laplaceDensity 1 (y + 1 * m) ≤ 1 / 2 := by dsimp [laplaceDensity]; linarith
    have h2 : laplaceDensity 2 m = Real.exp (-(2 * |m|)) := by dsimp [laplaceDensity]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (by dsimp [laplaceDensity]; positivity) (by dsimp [laplaceDensity]; positivity)), h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hi1 : Integrable (fun m ↦ m * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) volume := by
    have hb : Integrable (fun m : ℝ ↦ (1 / 2 : ℝ) * (|m| * Real.exp (-2 * |m|))) volume :=
      ((isLogConcavePDF_laplaceDensity two_pos).integrable_pow_mul 1).abs.const_mul (1 / 2)
        |>.congr (ae_of_all _ fun m ↦ by
        dsimp only; rw [pow_one, laplaceDensity, show (2 : ℝ) / 2 = 1 by norm_num, one_mul,
          abs_mul, abs_of_pos (Real.exp_pos _)])
    have hc1 : Continuous (fun m ↦ m * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) :=
      (continuous_id.mul ((continuous_laplaceDensity 1).comp
        (continuous_const.add (continuous_const.mul continuous_id)))).mul
        (continuous_laplaceDensity 2)
    refine hb.mono' hc1.aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
    have hexp : Real.exp (-1 * |y + 1 * m|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (y + 1 * m)])
    have h1 : laplaceDensity 1 (y + 1 * m) ≤ 1 / 2 := by dsimp [laplaceDensity]; linarith
    have h2 : laplaceDensity 2 m = Real.exp (-2 * |m|) := by dsimp [laplaceDensity]; norm_num
    have hfS_nn : 0 ≤ laplaceDensity 1 (y + 1 * m) := by dsimp [laplaceDensity]; positivity
    have hfM_nn : 0 ≤ laplaceDensity 2 m := by dsimp [laplaceDensity]; positivity
    rw [Real.norm_eq_abs, show m * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m =
        m * (laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hfS_nn hfM_nn), h2]
    calc |m| * (laplaceDensity 1 (y + 1 * m) * Real.exp (-2 * |m|))
        ≤ |m| * ((1 / 2 : ℝ) * Real.exp (-2 * |m|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (abs_nonneg m)
      _ = (1 / 2 : ℝ) * (|m| * Real.exp (-2 * |m|)) := by ring
  have hsplit : (∫ m, (y + 1 * m) * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) =
      y * f y + ∫ m, m * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m := by
    rw [show (fun m ↦ (y + 1 * m) * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) =
      fun m ↦ y * (laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m) +
        m * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m from funext fun m ↦ by ring,
      integral_add (hi0.const_mul y) hi1, MeasureTheory.integral_const_mul, hden]
  have hg_mul : g y * f y =
      y * f y + ∫ m, m * laplaceDensity 1 (y + 1 * m) * laplaceDensity 2 m := by
    dsimp [g]; rw [condMean_def, hden, div_mul_cancel₀ _ hf_pos.ne', hsplit]
  rw [sub_mul, hg_mul, laplace_12_num_nonneg hy]; ring

private lemma laplace_12_effSurvival_nonneg {y : ℝ} (hy : 0 ≤ y) :
    effSurvival (effDensity (laplaceDensity 2) (laplaceDensity 1) 1) y =
      (2 / 3 : ℝ) * Real.exp (-y) - (1 / 6 : ℝ) * Real.exp (-2 * y) := by
  let f := effDensity (laplaceDensity 2) (laplaceDensity 1) 1
  rw [effSurvival_def, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have hshift := integral_add_left_eq_self (μ := volume) (fun t ↦ (Ioi y).indicator f t) y
  have hind : (fun u ↦ (Ioi y).indicator f (y + u)) =
      (Ioi (0 : ℝ)).indicator fun u ↦ (2 / 3 : ℝ) * Real.exp (-y) * (u ^ 0 * Real.exp (-(1 * u))) -
        (1 / 3 : ℝ) * Real.exp (-2 * y) * (u ^ 0 * Real.exp (-(2 * u))) := funext fun u ↦ by
    by_cases hu : 0 < u
    · simp only [indicator_of_mem (mem_Ioi.mpr hu), indicator_of_mem (show y + u ∈ Ioi y from
        by simp [hu]), f, laplace_12_effDensity, abs_of_nonneg (by linarith : 0 ≤ y + u), pow_zero,
        one_mul]
      rw [show -(y + u) = -y + -u by ring, show -2 * (y + u) = -2 * y + -(2 * u) by ring,
        Real.exp_add, Real.exp_add]
      ring
    · have hyu : ¬(y + u ∈ Ioi y) := by simp; linarith
      simp [indicator_of_notMem hyu,
        indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from by simpa using hu)]
  rw [← hshift, hind, MeasureTheory.integral_indicator measurableSet_Ioi]
  have hi1 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 one_pos).const_mul
    ((2 / 3 : ℝ) * Real.exp (-y))
  have hi2 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 two_pos).const_mul
    ((1 / 3 : ℝ) * Real.exp (-2 * y))
  rw [integral_sub hi1 hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 two_pos]
  norm_num; ring

/-- **Erratum 1a (`July26.tex:321-331`, Lemma 2.12 under `AssType` alone)**:
For `S ~ Laplace(rate 1)`, `M ~ Laplace(rate 2)`, `γc = 1`, `γd = 0`, `AssType` holds, yet
`-(F̄/f)(y) + y - g(y) < -1/3` globally on `ℝ`, so `AssMon`, `AssGOli`, and monopolistic optimizer
existence all fail. -/
theorem erratum_lem_dealer_mon_assType_laplace_counterexample :
    let fS := laplaceDensity 1
    let fM := laplaceDensity 2
    let f := effDensity fM fS 1
    let g := condMean fM fS 1
    (∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)), AssType fM fS ε S M μ) ∧
      (∀ y : ℝ, -(effSurvival f y / f y) + y - g y < -(1 / 3 : ℝ)) ∧
      {y : ℝ | -(effSurvival f y / f y) + y - g y = 0} = ∅ ∧
      ¬ AssMon f g ∧ ¬ AssGOli g ∧
      ¬ ∃ P : ℝ → ℝ, IsAdmissible 1 1 P ∧ ∀ Q : ℝ → ℝ, IsAdmissible 1 1 Q →
        dealerPayoffMon 1 0 f g Q ≤ dealerPayoffMon 1 0 f g P := by
  intro fS fM f g
  have hfS_lc := isLogConcavePDF_laplaceDensity one_pos
  have hfM_lc := isLogConcavePDF_laplaceDensity two_pos
  have hfS_pos : ∀ s, 0 < fS s := fun _ ↦ by dsimp [fS, laplaceDensity]; positivity
  have hfM_pos : ∀ m, 0 < fM m := fun _ ↦ by dsimp [fM, laplaceDensity]; positivity
  obtain ⟨ε, S, M, μ, hAss⟩ := exists_assType_of_isLogConcavePDF hfM_lc hfM_pos hfS_lc hfS_pos
  have hf_lc := isLogConcavePDF_effDensity hAss one_pos
  have hf_pos : ∀ y, 0 < f y := effDensity_pos hAss one_pos
  have hf_cont : Continuous f := (contDiff_effDensity hAss one_pos).continuous
  have hf_even : ∀ y, f (-y) = f y := fun y ↦ by
    dsimp [f, fS, fM]; rw [laplace_12_effDensity (-y), laplace_12_effDensity y, abs_neg]
  have hg_odd : ∀ y, g (-y) = -g y := fun y ↦ by
    have hnum : (∫ m, (-y + 1 * m) * fS (-y + 1 * m) * fM m) =
        -(∫ m, (y + 1 * m) * fS (y + 1 * m) * fM m) := by
      rw [← MeasureTheory.integral_neg, ← integral_neg_eq_self]
      refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
      simp only [fS, fM, laplaceDensity, one_mul]
      rw [abs_neg, show -y + -m = -(y + m) by ring, abs_neg]; ring
    dsimp [g]; rw [condMean_def, condMean_def,
      (effDensity_def fM fS 1 (-y)).symm, (effDensity_def fM fS 1 y).symm]
    change _ / f (-y) = -(_ / f y)
    rw [hf_even, hnum, neg_div]
  have hlt : ∀ y : ℝ, -(effSurvival f y / f y) + y - g y < -(1 / 3 : ℝ) := by
    intro y
    rw [show -(effSurvival f y / f y) + y - g y = (-effSurvival f y + (y - g y) * f y) / f y by
      field_simp [(hf_pos y).ne']; ring, div_lt_iff₀ (hf_pos y)]
    rcases le_total 0 y with hy | hy
    · dsimp [f, g, fS, fM]
      rw [laplace_12_effSurvival_nonneg hy, laplace_12_sub_condMean_mul_nonneg hy,
        laplace_12_effDensity y, abs_of_nonneg hy]
      have hexp : 0 < Real.exp (-2 * y) := Real.exp_pos _
      linarith [show (0 : ℝ) < ((1 / 3 : ℝ) * y + 7 / 18) * Real.exp (-2 * y) by positivity]
    · have hsum := effCDF_add_effSurvival_eq_one hAss one_pos y
      have hsym_cdf : effCDF f y = effSurvival f (-y) := by
        rw [effCDF_def, effSurvival_def, setIntegral_congr_set Iio_ae_eq_Iic.symm,
          ← MeasureTheory.integral_indicator measurableSet_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        by_cases ht : -y < t
        · simp only [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (show -t ∈ Iio y from
            by simp; linarith), hf_even]
        · have hn : ¬(-t ∈ Iio y) := by simp; linarith
          simp [indicator_of_notMem hn,
            indicator_of_notMem (show t ∉ Ioi (-y) from by simpa using ht)]
      have hsurv : effSurvival f y = 1 - effSurvival f (-y) := by linarith
      have hu : 0 ≤ -y := neg_nonneg.mpr hy
      have hsub : (y - g y) * f y = -((-y - g (-y)) * f (-y)) := by
        rw [hg_odd, hf_even]; ring
      dsimp [f, g, fS, fM] at hsurv hsub hf_even ⊢
      rw [hsurv, hsub, laplace_12_effSurvival_nonneg hu, laplace_12_sub_condMean_mul_nonneg hu,
        ← hf_even y, laplace_12_effDensity (-y), abs_of_nonneg hu, neg_neg]
      have h1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
      have h2 : (1 + 2 * (-y)) * Real.exp (-2 * (-y)) ≤ 1 := by
        have ha := Real.add_one_le_exp (2 * (-y))
        have hexp : Real.exp (2 * (-y)) * Real.exp (-2 * (-y)) = 1 := by
          rw [← Real.exp_add, show 2 * (-y) + -2 * (-y) = 0 by ring, Real.exp_zero]
        nlinarith [Real.exp_pos (-2 * (-y))]
      linarith [h1, h2]
  have hempty : {y : ℝ | -(effSurvival f y / f y) + y - g y = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ by linarith [hlt y, Set.mem_ofPred.mp hy]
  have hnMon : ¬ AssMon f g := fun hM ↦ by
    rw [assMon_def, hempty] at hM; exact Set.not_nonempty_empty hM.2.2.1
  have hnGOli : ¬ AssGOli g := fun hG ↦ by
    rcases assGOli_iff.mp hG with ⟨hg_cd, c, hc1, htop, _⟩
    obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp htop
    have hb_top (y : ℝ) (hy : 0 ≤ y) : y - g y ≤ 4 / 3 := by
      have hf_ge : (1 / 3 : ℝ) * Real.exp (-y) ≤ f y := by
        dsimp [f, fS, fM]; rw [laplace_12_effDensity y, abs_of_nonneg hy]
        have heq : Real.exp (-2 * y) = Real.exp (-y) * Real.exp (-y) := by
          rw [← Real.exp_add]; ring_nf
        have hle : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [Real.exp_pos (-y)]
      have hnum_le : (y - g y) * f y ≤ (4 / 9 : ℝ) * Real.exp (-y) := by
        dsimp [f, g, fS, fM]; rw [laplace_12_sub_condMean_mul_nonneg hy]
        have : 0 ≤ ((1 / 3 : ℝ) * y + 4 / 9) * Real.exp (-2 * y) := by positivity
        linarith
      exact le_of_mul_le_mul_right (hnum_le.trans (by nlinarith)) (hf_pos y)
    have hg0 : g 0 = 0 := by have h0 := hg_odd 0; rw [neg_zero] at h0; linarith
    have hsm_idg : StrictMono (fun t : ℝ ↦ t - g t) := strictMono_of_deriv_pos fun t ↦ by
      have hd := ((hasDerivAt_id' t).fun_sub (hg_cd.differentiable one_ne_zero t).hasDerivAt)
      rw [hd.deriv]; linarith [deriv_lt_one_condMean hAss one_pos t]
    let Y₁ := max Y₀ 0
    let y := Y₁ + 2 / (1 - c)
    have hY₁_nn : 0 ≤ Y₁ - g Y₁ := by
      have h := hsm_idg.monotone (le_max_right Y₀ 0)
      linarith [hg0]
    have hmvt : ∃ ξ ∈ Ioo Y₁ y,
        deriv (fun t ↦ t - g t) ξ = (y - g y - (Y₁ - g Y₁)) / (y - Y₁) :=
      exists_deriv_eq_slope (fun t ↦ t - g t) (by linarith [div_pos two_pos (sub_pos.mpr hc1)])
        (continuous_id.sub hg_cd.continuous).continuousOn fun x _ ↦
        ((hasDerivAt_id' x).fun_sub
          (hg_cd.differentiable one_ne_zero x).hasDerivAt).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := hmvt
    have hd_ge : 1 - c ≤ deriv (fun t ↦ t - g t) ξ := by
      rw [((hasDerivAt_id' ξ).fun_sub (hg_cd.differentiable one_ne_zero ξ).hasDerivAt).deriv]
      linarith [hY₀ ξ ((le_max_left Y₀ 0).trans hξ.1.le)]
    have hstep : 2 ≤ (y - g y) - (Y₁ - g Y₁) := by
      have hpos_y : 0 < y - Y₁ := by dsimp [y]; linarith [div_pos two_pos (sub_pos.mpr hc1)]
      rw [hξ_eq, le_div_iff₀ hpos_y] at hd_ge
      have heq2 : (1 - c) * (y - Y₁) = 2 := by
        dsimp [y]; field_simp [(sub_pos.mpr hc1).ne']; ring
      linarith
    linarith [hb_top y (by linarith [le_max_right Y₀ 0, div_pos two_pos (sub_pos.mpr hc1)])]
  have hnEx : ¬ ∃ P : ℝ → ℝ, IsAdmissible 1 1 P ∧ ∀ Q : ℝ → ℝ, IsAdmissible 1 1 Q →
      dealerPayoffMon 1 0 f g Q ≤ dealerPayoffMon 1 0 f g P :=
    not_exists_maximizer_dealerPayoffMon_of_monRightFun_le_neg one_pos
      (assG_of_assType hAss one_pos) hf_pos hf_cont hf_lc.integrable
      (hf_lc.integrable_pow_mul 2) ⟨1 / 3, by norm_num, fun y ↦ (hlt y).le⟩
  exact ⟨⟨ε, S, M, μ, hAss⟩, hlt, hempty, hnMon, hnGOli, hnEx⟩

end Erratum1a_Laplace

section Erratum1b_MonLiteral

/-- **Erratum 1b (`July26.tex:725-737`, Lemma 2.12 under `AssG ∧ AssMonLiteral` without tails)**:
For `f = gaussianPDFReal 0 1`, `g(y) = y + 1`, `γc = 1`, `γd = 0`, both `AssG g` and
`AssMonLiteral f g` hold, yet `AssMon f g` fails (`-(F̄/f) + id - g = -millsRatio - 1 ≤ -1 < 0`)
and no admissible monopolist schedule maximizes `dealerPayoffMon 1 0 f g`. -/
theorem erratum_lem_dealer_mon_assMonLiteral_counterexample :
    let f := gaussianPDFReal 0 (1 : ℝ≥0)
    let g : ℝ → ℝ := fun y ↦ y + 1
    AssG g ∧ AssMonLiteral f g ∧ ¬ AssMon f g ∧
      ¬ ∃ P : ℝ → ℝ, IsAdmissible 1 1 P ∧ ∀ Q : ℝ → ℝ, IsAdmissible 1 1 Q →
        dealerPayoffMon 1 0 f g Q ≤ dealerPayoffMon 1 0 f g P := by
  intro f g
  have hf_lc := isLogConcavePDF_gaussianPDFReal 0 one_ne_zero
  have hf_pos : ∀ y, 0 < f y := fun y ↦ gaussianPDFReal_pos 0 1 y one_ne_zero
  have hG : AssG g := assG_iff.mpr ⟨contDiff_id.add contDiff_const, 1, one_pos, fun y ↦ by
    simpa only [one_mul, g] using (abs_add_le y 1).trans_eq (by rw [abs_one, add_comm])⟩
  have hsurv (y : ℝ) : effSurvival f y = gaussianQ y := by
    rw [effSurvival_def, gaussianQ_eq_integral_gaussianPDFReal]
  have hcdf (y : ℝ) : effCDF f y = gaussianQ (-y) := by
    have hsum : effCDF f y + effSurvival f y = 1 := by
      rw [effCDF_def, effSurvival_def, ← Set.compl_Iic,
        integral_add_compl measurableSet_Iic hf_lc.integrable, hf_lc.integral_eq_one]
    rw [hsurv y] at hsum; rw [gaussianQ_neg]; linarith
  have hL_eq : (fun u ↦ effCDF f u / f u + u - g u) = fun u ↦ millsRatio (-u) - 1 :=
    funext fun u ↦ by
      have hf_neg : f u = f (-u) := (TauCeti.Probability.gaussianPDFReal_zero_neg 1 u).symm
      rw [hcdf u, hf_neg, millsRatio_def]; dsimp [g]; ring
  have hR_eq : (fun u ↦ -(effSurvival f u / f u) + u - g u) = fun u ↦ -millsRatio u - 1 :=
    funext fun u ↦ by rw [hsurv u, millsRatio_def]; dsimp [g]; ring
  have hL_cd : ContDiff ℝ 1 (fun u ↦ millsRatio (-u) - 1) :=
    (contDiff_millsRatio.comp contDiff_neg).sub contDiff_const
  have hR_cd : ContDiff ℝ 1 (fun u ↦ -millsRatio u - 1) :=
    contDiff_millsRatio.neg.sub contDiff_const
  have hL_d (y : ℝ) : 0 < deriv (fun u ↦ millsRatio (-u) - 1) y := by
    have hd : HasDerivAt (fun u ↦ millsRatio (-u) - 1)
        (-((-y) * millsRatio (-y) - 1)) y :=
      (((hasDerivAt_millsRatio (-y)).comp y
        (hasDerivAt_id y).neg).congr_deriv (by ring)).sub_const 1
    rw [hd.deriv]; linarith [mul_millsRatio_lt_one (-y)]
  have hR_d (y : ℝ) : 0 < deriv (fun u ↦ -millsRatio u - 1) y := by
    have hd : HasDerivAt (fun u ↦ -millsRatio u - 1) (-(y * millsRatio y - 1)) y :=
      (hasDerivAt_millsRatio y).neg.sub_const 1
    rw [hd.deriv]; linarith [mul_millsRatio_lt_one y]
  have hL_sm : StrictMono (fun u ↦ millsRatio (-u) - 1) := fun a b hab ↦
    sub_lt_sub_right (strictAnti_millsRatio (neg_lt_neg hab)) 1
  have hroot : ∃ y0 ∈ Set.Icc (-2 : ℝ) 0, millsRatio (-y0) - 1 = 0 := by
    have hneg2 : millsRatio (-(-2)) - 1 ≤ 0 := by
      rw [neg_neg]; linarith [millsRatio_lt_inv two_pos]
    have h0 : 0 ≤ millsRatio (-0) - 1 := by
      rw [neg_zero, millsRatio_zero]
      have h1 : 1 < Real.sqrt (Real.pi / 2) := (Real.lt_sqrt_of_sq_lt (by
        linarith [Real.pi_gt_three]))
      linarith
    exact intermediate_value_Icc (by norm_num) hL_cd.continuous.continuousOn ⟨hneg2, h0⟩
  obtain ⟨y0, _, hy0⟩ := hroot
  have hsetL : {y : ℝ | effCDF f y / f y + y - g y = 0} = {y0} := Set.ext fun y ↦ by
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, congrFun hL_eq y]
    exact ⟨fun h ↦ hL_sm.injective (h.trans hy0.symm), fun h ↦ h ▸ hy0⟩
  have hyMinus : sInf {y : ℝ | effCDF f y / f y + y - g y = 0} = y0 := by
    rw [hsetL, csInf_singleton]
  have hsetR : {y : ℝ | -(effSurvival f y / f y) + y - g y = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ by
      rw [Set.mem_ofPred_eq, congrFun hR_eq y] at hy
      linarith [millsRatio_pos y]
  have hMonLit : AssMonLiteral f g := by
    rw [assMonLiteral_def]
    refine ⟨hf_pos, hf_lc.continuous hf_pos, hf_lc.integrable, hf_lc.integral_eq_one,
      hf_lc.integrable_pow_mul 2,
      ⟨hL_eq ▸ hL_cd.contDiffOn, fun y _ ↦ hL_eq ▸ hL_d y, fun y hy ↦ by
        rw [hyMinus] at hy
        rw [congrFun hL_eq y, ← hy0]; exact hL_sm.monotone hy⟩,
      ⟨hR_eq ▸ hR_cd.contDiffOn, fun y _ ↦ hR_eq ▸ hR_d y, fun y _ ↦ by
        rw [congrFun hR_eq y]; linarith [millsRatio_pos y]⟩⟩
  have hnMon : ¬ AssMon f g := fun hM ↦ by
    rw [assMon_def, hsetR] at hM; exact Set.not_nonempty_empty hM.2.2.1
  have hnEx : ¬ ∃ P : ℝ → ℝ, IsAdmissible 1 1 P ∧ ∀ Q : ℝ → ℝ, IsAdmissible 1 1 Q →
      dealerPayoffMon 1 0 f g Q ≤ dealerPayoffMon 1 0 f g P :=
    not_exists_maximizer_dealerPayoffMon_of_monRightFun_le_neg one_pos hG hf_pos
      (hf_lc.continuous hf_pos) hf_lc.integrable
      (hf_lc.integrable_pow_mul 2) ⟨1, one_pos, fun y ↦ by
        rw [congrFun hR_eq y]; linarith [millsRatio_pos y]⟩
  exact ⟨hG, hMonLit, hnMon, hnEx⟩

end Erratum1b_MonLiteral

section Erratum3_Example211

/-- **Erratum 3 (`July26.tex:315`, Example 2.11 missing `Sbar` shift)**:
For `k = 1`, `l = 1`, `Sbar = 1`, `f₀ = gaussianPDFReal 0 1`, `γc = 1`, at `y = 0`,
`condMean` evaluates to `1/2`, disproving the literal formula `Sbar + (k / (k + l)) * y = 1`. -/
theorem erratum_ex_same_missing_shift_counterexample :
    let f₀ := gaussianPDFReal 0 (1 : ℝ≥0)
    let fS : ℝ → ℝ := fun s ↦ iterConv f₀ 0 (s - 1)
    let fM : ℝ → ℝ := scaledPDF (-(1 : ℝ)⁻¹) (iterConv f₀ 0)
    condMean fM fS 1 0 = 1 / 2 ∧
      condMean fM fS 1 0 ≠ 1 + ((1 : ℝ) / ((1 : ℝ) + (1 : ℝ))) * 0 := by
  intro f₀ fS fM
  have hval := condMean_same (hk := le_rfl) (hl := le_rfl) one_ne_zero 1
    (isLogConcavePDF_gaussianPDFReal 0 one_ne_zero)
    (fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero) 0
  have heq : condMean fM fS 1 0 = 1 / 2 := by rw [hval]; norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

end Erratum3_Example211

section Erratum4_LemmaA2

/-- **Erratum 4 (`July26.tex:676, 680`, Lemma A.2(1)-(2) absolute-value typos)**:
1. For `K = 1, γc = 1, P(n) = 2 * n, y = 1`, `optTradeSym 1 1 P 1 = -1` and literal LHS
   `|-1| * ((2 + 2) / 2) - (1 / 2) * (-1)^2 = 3/2 > -2 = P(-1)`.
2. For `K = 2, γc = 1, P k n = n^2 / 2 + 2 * n, y = 0`, `AreCompatible 2 1 P`,
   `optTradeHet 2 1 P 0 k = -2/3`, and literal LHS
   `|-2/3| * ((2 + 2) / 2) = 4/3 > -10/9 = P k (-2/3)`. -/
theorem erratum_lem_a2_abs_counterexample :
    (let P : ℝ → ℝ := fun n ↦ 2 * n;
      IsAdmissible 1 1 P ∧ optTradeSym 1 1 P 1 = -1 ∧
        |(optTradeSym 1 1 P 1)| *
            ((limUnder (𝓝[<] 0) (deriv P) + limUnder (𝓝[>] 0) (deriv P)) / 2) -
          (1 / 2 : ℝ) * optTradeSym 1 1 P 1 ^ 2 > P (optTradeSym 1 1 P 1)) ∧
    (let P : Fin 2 → ℝ → ℝ := fun _ n ↦ n ^ 2 / 2 + 2 * n;
      AreCompatible 2 1 P ∧
        (∀ k : Fin 2, optTradeHet 2 1 P 0 k = -(2 / 3 : ℝ)) ∧
        ∀ k : Fin 2, |(optTradeHet 2 1 P 0 k)| *
            ((limUnder (𝓝[<] 0) (deriv (P k)) + limUnder (𝓝[>] 0) (deriv (P k))) / 2) >
          P k (optTradeHet 2 1 P 0 k)) := by
  refine ⟨?_, ?_⟩
  · let P : ℝ → ℝ := fun n ↦ 2 * n
    have hPs : IsPriceSchedule P := isPriceSchedule_iff.mpr
      ⟨continuous_const.mul continuous_id, by simp [P], (contDiff_const.mul contDiff_id).contDiffOn⟩
    have hd (n : ℝ) : deriv P n = 2 :=
      ((hasDerivAt_id' n).const_mul (2 : ℝ)).deriv.trans (mul_one 2)
    have hsc : StrictConvexOn ℝ Set.univ (fun n : ℝ ↦ (1 / 2 : ℝ) * n ^ 2 + P n) :=
      ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
        have h := (Even.strictConvexOn_pow (n := 2) even_two (by decide)).2 (mem_univ x)
          (mem_univ y) hxy ha hb hab
        simp only [smul_eq_mul, P] at h ⊢; nlinarith⟩
    have hAdm : IsAdmissible 1 1 P := isAdmissible_one_iff.mpr ⟨hPs, hsc,
      by rw [show (fun n : ℝ ↦ 1 * n + deriv P n) = fun n ↦ id n + 2 from funext fun n ↦ by
          rw [hd n, one_mul, id_eq]]
         exact tendsto_id.atBot_add tendsto_const_nhds,
      by rw [show (fun n : ℝ ↦ 1 * n + deriv P n) = fun n ↦ id n + 2 from funext fun n ↦ by
          rw [hd n, one_mul, id_eq]]
         exact tendsto_id.atTop_add tendsto_const_nhds⟩
    have hopt : optTradeSym 1 1 P 1 = -1 := by
      refine (hAdm.optTradeSym_unique_scalar (K := 1) le_rfl fun n _ ↦ ?_).symm
      simp only [clientScalarPayoff_apply, Nat.cast_one, one_mul, P, Set.mem_ofPred_eq]
      nlinarith [sq_nonneg (n + 1)]
    have hlimL : limUnder (𝓝[<] 0) (deriv P) = 2 := by
      rw [show deriv P = fun _ ↦ (2 : ℝ) from funext hd]; exact tendsto_const_nhds.limUnder_eq
    have hlimR : limUnder (𝓝[>] 0) (deriv P) = 2 := by
      rw [show deriv P = fun _ ↦ (2 : ℝ) from funext hd]; exact tendsto_const_nhds.limUnder_eq
    refine ⟨hAdm, hopt, ?_⟩
    rw [hopt, hlimL, hlimR]; dsimp [P]; norm_num
  · let P : Fin 2 → ℝ → ℝ := fun _ n ↦ n ^ 2 / 2 + 2 * n
    have hAdm (k : Fin 2) : IsAdmissible 2 1 (P k) := by
      refine (isAdmissible_two_le_iff (K := 2) le_rfl one_pos).mpr ⟨isPriceSchedule_iff.mpr
        ⟨((continuous_pow 2).div_const 2).add (continuous_const.mul continuous_id),
          by simp [P], (((contDiff_id.pow 2).div_const 2).add
            (contDiff_const.mul contDiff_id)).contDiffOn⟩,
        ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
          have h := (Even.strictConvexOn_pow (n := 2) even_two (by decide)).2 (mem_univ x)
            (mem_univ y) hxy ha hb hab
          simp only [smul_eq_mul, P] at h ⊢; linarith⟩⟩
    let n₀ : Fin 2 → ℝ := fun _ ↦ -(2 / 3 : ℝ)
    have hmax : IsMaxOn (clientPayoff 2 1 P 0) Set.univ n₀ := fun n _ ↦ by
      simp only [clientPayoff_apply, Fin.sum_univ_two, zero_mul, zero_sub, P, n₀,
        Set.mem_ofPred_eq]
      nlinarith [sq_nonneg (n 0 + 2 / 3), sq_nonneg (n 1 + 2 / 3),
        sq_nonneg (n 0 + n 1 + 4 / 3)]
    have hcomp : AreCompatible 2 1 P := areCompatible_iff.mpr ⟨hAdm, 0, n₀, hmax⟩
    have hopt : ∀ k : Fin 2, optTradeHet 2 1 P 0 k = -(2 / 3 : ℝ) := fun k ↦ by
      have heq := eq_optTradeHet_of_isMaxOn (K := 2) le_rfl one_pos hcomp hmax
      exact congrFun heq.symm k
    have hd (k : Fin 2) (n : ℝ) : deriv (P k) n = n + 2 :=
      (((hasDerivAt_pow 2 n).div_const 2).fun_add ((hasDerivAt_id' n).const_mul 2)).deriv.trans
        (by ring)
    have hlimL (k : Fin 2) : limUnder (𝓝[<] 0) (deriv (P k)) = 2 := by
      rw [show deriv (P k) = fun n : ℝ ↦ n + 2 from funext (hd k)]
      have ht : Tendsto (fun n : ℝ ↦ n + 2) (𝓝[<] 0) (𝓝 ((0 : ℝ) + 2)) :=
        (continuous_id.add continuous_const).continuousWithinAt.tendsto
      rw [zero_add] at ht; exact ht.limUnder_eq
    have hlimR (k : Fin 2) : limUnder (𝓝[>] 0) (deriv (P k)) = 2 := by
      rw [show deriv (P k) = fun n : ℝ ↦ n + 2 from funext (hd k)]
      have ht : Tendsto (fun n : ℝ ↦ n + 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) + 2)) :=
        (continuous_id.add continuous_const).continuousWithinAt.tendsto
      rw [zero_add] at ht; exact ht.limUnder_eq
    refine ⟨hcomp, hopt, fun k ↦ ?_⟩
    rw [hopt k, hlimL k, hlimR k]; dsimp [P]; norm_num

end Erratum4_LemmaA2

end Papers.arxiv_2107_12094
