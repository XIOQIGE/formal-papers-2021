module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.NFunction
public import PaperLib.MeasureTheory.Function.OrliczSpace
public import PaperLib.Analysis.OrliczSobolev.BanachSpace
public import PaperLib.Analysis.SobolevSymmetrization.MoserTrudinger
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Exponential Orlicz Space, Trudinger Embedding, and Exponential Nemytskii Bounds

Formalization of the exponential Orlicz framework (`Ξ(z) = exp (z ^ 2) - 1`), Remarks 2.1–2.2,
Lemma 2.1 (`L^Ξ(Ω) ↪ L^p(Ω)` for `p ≥ 2`), Theorem 4.4 (`W_0^{1,2}(Ω) ↪ L^Ξ(Ω)` in `ℝ²` via
Moser–Trudinger), and Section 4.2 exponential Nemytskii estimates (`H(u) = u ^ 3 * exp (u ^ 2)`),
including the counterexample to the literal `e^{u^2}` Lipschitz claim and its repaired `e^{2u^2}`
and `(6, 12, 6)` `L²` estimates, verified under standard Lean axioms.

## Source correspondence (`arXiv:2108.07681v1`)
* `main.tex:213-234`: `expSqNFunc`, `isNFunction_expSqNFunc`, `OrliczExpSpace`,
  `remark2_1_lp_orlicz`, `remark2_1_linfty_orlicz`.
* `main.tex:247, 994`: `orliczExp_norm_threshold_iff`, `orliczExp_norm_set_eq_Ici`,
  `orliczExp_norm_set_eq_Ioi_zero`.
* `main.tex:236-252` (Lemma 2.1): `rpow_div_gamma_add_one_le_exp`, `orliczExp_memLp`,
  `orliczExp_eLpNorm_le`, `orliczExpToLpCLM`.
* `main.tex:952-953` (Theorem 4.4): `w1p0ToOrliczExpCLM`.
* `main.tex:943-946, 983-999` (Section 4.2): `expSource`, `disproof_expSource_lipschitz_literal`,
  `abs_expSource_sub_le`, `exp_two_mul_sq_sub_one_memLp_six`, `expSource_sub_memLp_two`,
  `expSource_sub_norm_L2_le`.
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

/-! ### 1. Exponential Young function and Orlicz space -/

section ExpSqNFunction

/-- The exponential Young function `Ξ(z) = exp (z ^ 2) - 1`. -/
def expSqNFunc (z : ℝ) : ℝ := Real.exp (z ^ 2) - 1

/-- Definitional unfolding of `expSqNFunc`. -/
theorem expSqNFunc_def : expSqNFunc = fun z : ℝ ↦ Real.exp (z ^ 2) - 1 := (rfl)

/-- Pointwise evaluation of `expSqNFunc`. -/
@[simp] theorem expSqNFunc_apply (z : ℝ) : expSqNFunc z = Real.exp (z ^ 2) - 1 := (rfl)

private lemma hasDerivAt_expSqNFunc (z : ℝ) :
    HasDerivAt expSqNFunc (2 * z * Real.exp (z ^ 2)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z)
  have h2 := h1.exp
  simpa [expSqNFunc_def, mul_comm, mul_assoc] using h2.sub_const (1 : ℝ)

private lemma hasDerivAt_expSqNFunc_deriv (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * t * Real.exp (t ^ 2))
      ((2 + 4 * z ^ 2) * Real.exp (z ^ 2)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2)) (Real.exp (z ^ 2) * (2 * z)) z :=
    (by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z).exp
  convert h1.mul h2 using 1
  ring

/-- `expSqNFunc` is an $N$-function in the sense of Krasnosel'skii–Rutickii. -/
theorem isNFunction_expSqNFunc : IsNFunction expSqNFunc := by
  refine isNFunction_iff.2 ⟨fun z ↦ by simp, ?_, fun t ↦ ?_, ?_, ?_⟩
  · refine convexOn_of_deriv2_nonneg' convex_univ
      (fun x _ ↦ (hasDerivAt_expSqNFunc x).differentiableAt.differentiableWithinAt) ?_ ?_
    · have hderiv : deriv expSqNFunc = fun t : ℝ ↦ 2 * t * Real.exp (t ^ 2) :=
        funext fun t ↦ (hasDerivAt_expSqNFunc t).deriv
      rw [hderiv]
      exact fun x _ ↦ (hasDerivAt_expSqNFunc_deriv x).differentiableAt.differentiableWithinAt
    · intro x _
      have hderiv : deriv expSqNFunc = fun t : ℝ ↦ 2 * t * Real.exp (t ^ 2) :=
        funext fun t ↦ (hasDerivAt_expSqNFunc t).deriv
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv,
        (hasDerivAt_expSqNFunc_deriv x).deriv]
      positivity
  · simp [expSqNFunc_apply, sub_eq_zero]
  · have h0 : HasDerivAt expSqNFunc 0 0 := by simpa using hasDerivAt_expSqNFunc 0
    have hslope : (fun t : ℝ ↦ expSqNFunc t / t) = slope expSqNFunc 0 := by
      ext t
      simp [slope_def_field, expSqNFunc_apply]
    rw [hslope]
    exact (hasDerivAt_iff_tendsto_slope.1 h0).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ hx ↦ ne_of_gt (mem_Ioi.1 hx))
  · refine tendsto_atTop_mono' atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_) tendsto_id
    have hle : t ^ 2 ≤ expSqNFunc t := by
      rw [expSqNFunc_apply]
      linarith [Real.add_one_le_exp (t ^ 2)]
    exact (le_div_iff₀ ht).2 (by simpa [sq] using hle)

/-- Scoped `Fact` instance witnessing `IsNFunction expSqNFunc`. -/
scoped instance fact_isNFunction_expSqNFunc : Fact (IsNFunction expSqNFunc) :=
  ⟨isNFunction_expSqNFunc⟩

/-- The exponential Orlicz space `L^Ξ(Ω)` over an open set `Ω ⊆ ℝᵈ`. -/
abbrev OrliczExpSpace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  OrliczSpace ℝ expSqNFunc (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Remark 2.1(1): For `1 < p < ∞`, the power Young profile `powerYoung p` recovers `Lᵖ(μ)`. -/
theorem remark2_1_lp_orlicz {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ} (hp : 1 < p) (f : α → E) :
    IsYoungFunction (powerYoung p) ∧
      (MemOrlicz (powerYoung p) f μ ↔ MemLp f (ENNReal.ofReal p) μ) ∧
      (AEStronglyMeasurable f μ →
        eLuxemburgNorm (powerYoung p) f μ = eLpNorm f (ENNReal.ofReal p) μ) :=
  ⟨isYoungFunction_powerYoung hp.le, memOrlicz_powerYoung_iff hp.le,
    fun hf ↦ eLuxemburgNorm_powerYoung hp.le hf⟩

/-- Remark 2.1(2): The barrier Young profile vanishing on `[0, 1]` and `+∞` beyond `1` recovers
`L^∞(μ)`. -/
theorem remark2_1_linfty_orlicz {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : α → E) :
    IsYoungFunction barrierYoung ∧
      (MemOrlicz barrierYoung f μ ↔ MemLp f ∞ μ) ∧
      (AEStronglyMeasurable f μ → eLuxemburgNorm barrierYoung f μ = eLpNorm f ∞ μ) :=
  ⟨isYoungFunction_barrierYoung, memOrlicz_barrierYoung_iff,
    fun hf ↦ eLuxemburgNorm_barrierYoung_eq_eLpNorm_top hf⟩

private lemma expSqNFunc_aestronglyMeasurable_div {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (w : OrliczExpSpace Ω) (κ : ℝ) :
    AEStronglyMeasurable (fun x ↦ expSqNFunc (|w x| / κ))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (isNFunction_expSqNFunc.continuous.comp
    (continuous_abs.div_const κ)).comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable w)

/-- Remark 2.2 / Luxemburg norm threshold characterization for `κ > 0`.
`IntegrableOn` is included explicitly because Bochner integrals of non-integrable functions
default to `0 ≤ 1`. -/
theorem orliczExp_norm_threshold_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : OrliczExpSpace Ω) {κ : ℝ} (hκ : 0 < κ) :
    ‖w‖ ≤ κ ↔
      IntegrableOn (fun x ↦ expSqNFunc (|w x| / κ)) (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), expSqNFunc (|w x| / κ) ≤ 1 := by
  let cnn : ℝ≥0 := ⟨κ, hκ.le⟩
  have hcnn : 0 < cnn := hκ
  have hnorm_iff : ‖w‖ ≤ κ ↔
      eLuxemburgNorm (toYoungFunction expSqNFunc) w
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ (cnn : ℝ≥0∞) := by
    rw [OrliczSpace.norm_def, luxemburgNorm_def]
    constructor
    · intro h
      have he : eLuxemburgNorm (toYoungFunction expSqNFunc) w
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
          ENNReal.ofReal (eLuxemburgNorm (toYoungFunction expSqNFunc) w
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal :=
        (ENNReal.ofReal_toReal (OrliczSpace.eLuxemburgNorm_ne_top w)).symm
      rw [he]
      exact (ENNReal.ofReal_le_ofReal h).trans_eq
        (by rw [show κ = (cnn : ℝ) from rfl, ENNReal.ofReal_coe_nnreal])
    · intro h
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top h).trans_eq rfl
  have heq_fn : ∀ x, toYoungFunction expSqNFunc (‖w x‖₊ / cnn) =
      ENNReal.ofReal (expSqNFunc (|w x| / κ)) := fun x ↦ by
    rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]; rfl
  have hmeas := expSqNFunc_aestronglyMeasurable_div w κ
  have hnn : ∀ x, 0 ≤ expSqNFunc (|w x| / κ) := fun x ↦ isNFunction_expSqNFunc.nonneg _
  rw [hnorm_iff, eLuxemburgNorm_le_coe_iff isNFunction_expSqNFunc.isYoungFunction
    (OrliczSpace.aestronglyMeasurable w) hcnn]
  simp_rw [heq_fn]
  constructor
  · intro hlint
    have hint : IntegrableOn (fun x ↦ expSqNFunc (|w x| / κ))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (lintegral_ofReal_ne_top_iff_integrable hmeas (Eventually.of_forall hnn)).1
        (hlint.trans_lt ENNReal.one_lt_top).ne
    refine ⟨hint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
      (hlint.trans_eq ENNReal.ofReal_one.symm)
  · rintro ⟨hint, hle⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one

/-- For nonzero `w : OrliczExpSpace Ω`, the Luxemburg threshold set equals `[‖w‖, ∞)`. -/
theorem orliczExp_norm_set_eq_Ici {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {w : OrliczExpSpace Ω} (hw : w ≠ 0) :
    {κ : ℝ | 0 < κ ∧
      IntegrableOn (fun x ↦ expSqNFunc (|w x| / κ)) (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), expSqNFunc (|w x| / κ) ≤ 1} =
    Ici ‖w‖ := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  ext κ
  constructor
  · rintro ⟨hκ, h⟩
    exact (orliczExp_norm_threshold_iff w hκ).2 h
  · intro hκ
    have hpos : 0 < κ := lt_of_lt_of_le hwpos hκ
    exact ⟨hpos, (orliczExp_norm_threshold_iff w hpos).1 hκ⟩

/-- At `w = 0`, the strict `κ > 0` threshold set equals `(0, ∞)` rather than `[0, ∞)`. -/
theorem orliczExp_norm_set_eq_Ioi_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    {κ : ℝ | 0 < κ ∧
      IntegrableOn (fun x ↦ expSqNFunc (|(0 : OrliczExpSpace Ω) x| / κ))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        expSqNFunc (|(0 : OrliczExpSpace Ω) x| / κ) ≤ 1} =
    Ioi 0 := by
  ext κ
  constructor
  · rintro ⟨hκ, _⟩; exact hκ
  · intro hκ
    refine ⟨hκ, (orliczExp_norm_threshold_iff (0 : OrliczExpSpace Ω) hκ).1 ?_⟩
    simp [hκ.le]

/-- For nonzero `w : OrliczExpSpace Ω`, `expSqNFunc (|w ·| / ‖w‖)` is integrable on `Ω`. -/
theorem integrableOn_expSqNFunc_div_norm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {w : OrliczExpSpace Ω} (hw : w ≠ 0) :
    IntegrableOn (fun x ↦ expSqNFunc (|w x| / ‖w‖))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  ((orliczExp_norm_threshold_iff w (norm_pos_iff.2 hw)).1 le_rfl).1

/-- For nonzero `w : OrliczExpSpace Ω`, `∫ x in Ω, expSqNFunc (|w x| / ‖w‖) ≤ 1`. -/
theorem setIntegral_expSqNFunc_div_norm_le_one {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {w : OrliczExpSpace Ω} (hw : w ≠ 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), expSqNFunc (|w x| / ‖w‖) ≤ 1 :=
  ((orliczExp_norm_threshold_iff w (norm_pos_iff.2 hw)).1 le_rfl).2

end ExpSqNFunction

/-! ### 2. Lemma 2.1: Continuous embedding `L^Ξ(Ω) ↪ L^p(Ω)` (`p ≥ 2`) -/

section OrliczLpEmbedding

private lemma gamma_lower_bound {q : ℝ} (hq : 1 < q) :
    (q - 1) ^ (q - 1) * Real.exp (-(q - 1)) ≤ Real.Gamma q := by
  set a : ℝ := q - 1
  have ha : 0 < a := sub_pos.2 hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi a) :=
    integrableOn_exp_neg_Ioi a
  have hval : ∫ x in Ioi a, Real.exp (-x) * a ^ a = a ^ a * Real.exp (-a) := by
    rw [integral_mul_const, integral_exp_neg_Ioi a]
    ring
  have hint_gamma : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ a) (Ioi 0) :=
    Real.GammaIntegral_convergent hq0
  have hmono1 : ∫ x in Ioi a, Real.exp (-x) * a ^ a ≤
      ∫ x in Ioi a, Real.exp (-x) * x ^ a := by
    refine setIntegral_mono_on (hint_exp.mul_const _) (hint_gamma.mono_set (Ioi_subset_Ioi ha.le))
      measurableSet_Ioi fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hx.le ha.le) (Real.exp_pos _).le
  have hmono2 : ∫ x in Ioi a, Real.exp (-x) * x ^ a ≤
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ a :=
    setIntegral_mono_set hint_gamma
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))
      (Eventually.of_forall (Ioi_subset_Ioi ha.le))
  rw [← Real.Gamma_eq_integral hq0] at hmono2
  linarith [hval, hmono1, hmono2]

private lemma rpow_sub_one_div_gamma_le_exp {q t : ℝ} (hq : 1 < q) (ht : 0 ≤ t) :
    t ^ (q - 1) / Real.Gamma q ≤ Real.exp t := by
  set a : ℝ := q - 1
  have ha : 0 < a := sub_pos.2 hq
  have hG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos (zero_lt_one.trans hq)
  have hexp : t / a ≤ Real.exp (t / a - 1) := by linarith [Real.add_one_le_exp (t / a - 1)]
  have hrpow : (t / a) ^ a ≤ Real.exp (t - a) := by
    calc (t / a) ^ a
        ≤ (Real.exp (t / a - 1)) ^ a :=
          Real.rpow_le_rpow (div_nonneg ht ha.le) hexp ha.le
      _ = Real.exp ((t / a - 1) * a) := (Real.exp_mul _ _).symm
      _ = Real.exp (t - a) := by congr 1; field_simp [ha.ne']
  have hta : t ^ a ≤ a ^ a * Real.exp (t - a) := by
    calc t ^ a = (t / a * a) ^ a := by congr 1; field_simp [ha.ne']
      _ = (t / a) ^ a * a ^ a := Real.mul_rpow (div_nonneg ht ha.le) ha.le
      _ ≤ Real.exp (t - a) * a ^ a := mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg ha.le _)
      _ = a ^ a * Real.exp (t - a) := mul_comm _ _
  have hprod : t ^ a ≤ Real.exp t * Real.Gamma q := by
    calc t ^ a ≤ a ^ a * Real.exp (t - a) := hta
      _ = (a ^ a * Real.exp (-a)) * Real.exp t := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Real.Gamma q * Real.exp t :=
          mul_le_mul_of_nonneg_right (gamma_lower_bound hq) (Real.exp_pos t).le
      _ = Real.exp t * Real.Gamma q := mul_comm _ _
  exact (div_le_iff₀ hG).2 hprod

private lemma hasDerivAt_exp_sub_rpow_div_gamma {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp x - x ^ q / Real.Gamma (q + 1))
      (Real.exp t - t ^ (q - 1) / Real.Gamma q) t := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have h1 := Real.hasDerivAt_exp t
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ q / Real.Gamma (q + 1))
      (t ^ (q - 1) / Real.Gamma q) t := by
    have hpow := (Real.hasDerivAt_rpow_const (x := t) (Or.inr hq.le)).div_const
      (Real.Gamma (q + 1))
    convert hpow using 1
    rw [Real.Gamma_add_one hq0]
    field_simp [hq0]
  exact h1.sub h2

private lemma monotoneOn_exp_sub_rpow_div_gamma {q : ℝ} (hq : 1 < q) :
    MonotoneOn (fun x : ℝ ↦ Real.exp x - x ^ q / Real.Gamma (q + 1)) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ ↦ (hasDerivAt_exp_sub_rpow_div_gamma hq t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_exp_sub_rpow_div_gamma hq t).hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact sub_nonneg.2 (rpow_sub_one_div_gamma_le_exp hq ht.le)

/-- Elementary power-Gamma bound: for every real `q ≥ 1` and `z ≥ 0`,
`z ^ q / Real.Gamma (q + 1) + 1 ≤ Real.exp z`. -/
theorem rpow_div_gamma_add_one_le_exp {q z : ℝ} (hq : 1 ≤ q) (hz : 0 ≤ z) :
    z ^ q / Real.Gamma (q + 1) + 1 ≤ Real.exp z := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp only [Real.rpow_one, one_add_one_eq_two, Real.Gamma_two, div_one]
    exact Real.add_one_le_exp z
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have h0z := monotoneOn_exp_sub_rpow_div_gamma hq1 (show (0 : ℝ) ∈ Ici 0 from le_rfl) hz hz
  dsimp only at h0z
  rw [Real.exp_zero, Real.zero_rpow hq0, zero_div, sub_zero] at h0z
  linarith

/-- Strict power-Gamma bound for `q ≥ 1` and `z > 0`:
`z ^ q / Real.Gamma (q + 1) + 1 < Real.exp z`. -/
theorem rpow_div_gamma_add_one_lt_exp {q z : ℝ} (hq : 1 ≤ q) (hz : 0 < z) :
    z ^ q / Real.Gamma (q + 1) + 1 < Real.exp z := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp only [Real.rpow_one, one_add_one_eq_two, Real.Gamma_two, div_one]
    exact Real.add_one_lt_exp hz.ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq1
  have hG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos (zero_lt_one.trans hq1)
  set δ : ℝ := min z ((Real.Gamma q / 2) ^ (1 / (q - 1)))
  have hδ_pos : 0 < δ := lt_min hz (Real.rpow_pos_of_pos (half_pos hG) _)
  have hδ_z : δ ≤ z := min_le_left _ _
  have hδ_pow : δ ^ (q - 1) ≤ Real.Gamma q / 2 := by
    calc δ ^ (q - 1)
        ≤ ((Real.Gamma q / 2) ^ (1 / (q - 1))) ^ (q - 1) :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hq1_pos.le
      _ = Real.Gamma q / 2 := by
          rw [one_div]; exact Real.rpow_inv_rpow (half_pos hG).le hq1_pos.ne'
  let h : ℝ → ℝ := fun t ↦ Real.exp t - t ^ q / Real.Gamma (q + 1) - t / 2
  have hderiv : ∀ t, HasDerivAt h (Real.exp t - t ^ (q - 1) / Real.Gamma q - 1 / 2) t := fun t ↦
    (hasDerivAt_exp_sub_rpow_div_gamma hq1 t).sub (by simpa using (hasDerivAt_id t).div_const 2)
  have hmono_h : MonotoneOn h (Icc 0 δ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hexp1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1.le
    have htp : t ^ (q - 1) / Real.Gamma q ≤ 1 / 2 := by
      rw [div_le_iff₀ hG]
      calc t ^ (q - 1) ≤ δ ^ (q - 1) :=
            Real.rpow_le_rpow ht.1.le ht.2.le hq1_pos.le
        _ ≤ Real.Gamma q / 2 := hδ_pow
        _ = 1 / 2 * Real.Gamma q := by ring
    linarith
  have h0δ := hmono_h ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩ hδ_pos.le
  dsimp [h] at h0δ
  rw [Real.exp_zero, Real.zero_rpow hq0, zero_div, sub_zero, zero_div, sub_zero] at h0δ
  have hδz := monotoneOn_exp_sub_rpow_div_gamma hq1 hδ_pos.le hz.le hδ_z
  dsimp only at hδz
  linarith

private lemma orliczExp_eLpNorm_le_ofReal {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ} (hp : 2 ≤ p) (w : OrliczExpSpace Ω) :
    eLpNorm (w : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal ((Real.Gamma (p / 2 + 1)) ^ (1 / p) * ‖w‖) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rcases eq_or_ne w 0 with rfl | hw
  · rw [eLpNorm_congr_ae (OrliczSpace.coeFn_zero : ⇑(0 : OrliczExpSpace Ω) =ᵐ[μ] 0),
      eLpNorm_zero]
    exact zero_le
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hG_pos : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpt : ∀ x, |w x| ^ p ≤ (‖w‖ ^ p * Real.Gamma (p / 2 + 1)) * expSqNFunc (|w x| / ‖w‖) := by
    intro x
    have hq : 1 ≤ p / 2 := by linarith
    have hexp := rpow_div_gamma_add_one_le_exp hq (sq_nonneg (|w x| / ‖w‖))
    have hpow_sq : ((|w x| / ‖w‖) ^ 2) ^ (p / 2) = (|w x| / ‖w‖) ^ p := by
      rw [← Real.rpow_natCast (|w x| / ‖w‖) 2,
        ← Real.rpow_mul (div_nonneg (abs_nonneg _) hr_pos.le)]
      congr 1; push_cast; ring
    rw [hpow_sq] at hexp
    have h1 : (|w x| / ‖w‖) ^ p ≤ Real.Gamma (p / 2 + 1) * expSqNFunc (|w x| / ‖w‖) := by
      rw [expSqNFunc_apply]
      have := (div_le_iff₀ hG_pos).1 (by linarith : (|w x| / ‖w‖) ^ p / Real.Gamma (p / 2 + 1) ≤
        Real.exp ((|w x| / ‖w‖) ^ 2) - 1)
      linarith
    have hmul : |w x| ^ p = ‖w‖ ^ p * (|w x| / ‖w‖) ^ p := by
      rw [← Real.mul_rpow hr_pos.le (div_nonneg (abs_nonneg _) hr_pos.le),
        mul_div_cancel₀ _ hr_pos.ne']
    rw [hmul]
    calc ‖w‖ ^ p * (|w x| / ‖w‖) ^ p
        ≤ ‖w‖ ^ p * (Real.Gamma (p / 2 + 1) * expSqNFunc (|w x| / ‖w‖)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr_pos.le _)
      _ = (‖w‖ ^ p * Real.Gamma (p / 2 + 1)) * expSqNFunc (|w x| / ‖w‖) := by ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop (OrliczSpace.aestronglyMeasurable w),
    ENNReal.toReal_ofReal hp0.le]
  have hlint : ∫⁻ x, ‖w x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (‖w‖ ^ p * Real.Gamma (p / 2 + 1)) := by
    have hfn : ∀ x, ‖w x‖ₑ ^ p = ENNReal.ofReal (|w x| ^ p) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    simp_rw [hfn]
    have hmono : ∫⁻ x, ENNReal.ofReal (|w x| ^ p) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (‖w‖ ^ p * Real.Gamma (p / 2 + 1)) *
          ENNReal.ofReal (expSqNFunc (|w x| / ‖w‖)) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt x)
    refine hmono.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_le : ∫⁻ x, ENNReal.ofReal (expSqNFunc (|w x| / ‖w‖)) ∂μ ≤ 1 := by
      have hint := integrableOn_expSqNFunc_div_norm hw
      have hle1 := setIntegral_expSqNFunc_div_norm_le_one hw
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ isNFunction_expSqNFunc.nonneg _)]
      exact (ENNReal.ofReal_le_ofReal hle1).trans_eq ENNReal.ofReal_one
    exact (mul_le_mul' le_rfl hint_le).trans_eq (mul_one _)
  calc (∫⁻ x, ‖w x‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (‖w‖ ^ p * Real.Gamma (p / 2 + 1))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ((‖w‖ ^ p * Real.Gamma (p / 2 + 1)) ^ (1 / p)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
    _ = ENNReal.ofReal ((Real.Gamma (p / 2 + 1)) ^ (1 / p) * ‖w‖) := by
        congr 1
        rw [Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) hG_pos.le, one_div,
          Real.rpow_rpow_inv hr_pos.le hp0.ne', mul_comm]

/-- Lemma 2.1(a): Every element of `OrliczExpSpace Ω` belongs to `L^p(Ω)` for `p ≥ 2`. -/
theorem orliczExp_memLp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ}
    (hp : 2 ≤ p) (w : OrliczExpSpace Ω) :
    MemLp (w : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (orliczExp_eLpNorm_le_ofReal hp w).trans_lt ENNReal.ofReal_lt_top

/-- Lemma 2.1(b): Quantitative `L^p`-Luxemburg norm estimate for `p ≥ 2`:
`‖w‖_{L^p(Ω)} ≤ Γ(p / 2 + 1)^{1 / p} ‖w‖_{L^Ξ(Ω)}`. -/
theorem orliczExp_eLpNorm_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ}
    (hp : 2 ≤ p) (w : OrliczExpSpace Ω) :
    (eLpNorm (w : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      (Real.Gamma (p / 2 + 1)) ^ (1 / p) * ‖w‖ := by
  have hG : 0 ≤ Real.Gamma (p / 2 + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hrhs : 0 ≤ (Real.Gamma (p / 2 + 1)) ^ (1 / p) * ‖w‖ :=
    mul_nonneg (Real.rpow_nonneg hG _) (norm_nonneg w)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (orliczExp_eLpNorm_le_ofReal hp w)
  rwa [ENNReal.toReal_ofReal hrhs] at hle

/-- Lemma 2.1(c): Continuous linear embedding `OrliczExpSpace Ω →L[ℝ] Lp ℝ (ENNReal.ofReal p) Ω`
for `p ≥ 2`. -/
def orliczExpToLpCLM {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    OrliczExpSpace Ω →L[ℝ] Lp ℝ (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (orliczExp_memLp hp w).toLp (w : EuclideanSpace ℝ (Fin d) → ℝ)
      map_add' := fun u v ↦ Lp.ext <| by
        refine (MemLp.coeFn_toLp _).trans ?_
        refine (OrliczSpace.coeFn_add u v).trans ?_
        filter_upwards [(MemLp.coeFn_toLp (orliczExp_memLp hp u)),
          (MemLp.coeFn_toLp (orliczExp_memLp hp v)),
          Lp.coeFn_add ((orliczExp_memLp hp u).toLp u) ((orliczExp_memLp hp v).toLp v)]
          with x h1 h2 h3
        change u x + v x = _
        rw [h3, Pi.add_apply, h1, h2]
      map_smul' := fun c u ↦ Lp.ext <| by
        refine (MemLp.coeFn_toLp _).trans ?_
        refine (OrliczSpace.coeFn_smul c u).trans ?_
        filter_upwards [(MemLp.coeFn_toLp (orliczExp_memLp hp u)),
          Lp.coeFn_smul c ((orliczExp_memLp hp u).toLp u)] with x h1 h2
        change c • u x = _
        rw [RingHom.id_apply, h2, Pi.smul_apply, h1] }
    ((Real.Gamma (p / 2 + 1)) ^ (1 / p))
    fun w ↦ by
      change ‖(orliczExp_memLp hp w).toLp w‖ ≤ (Real.Gamma (p / 2 + 1)) ^ (1 / p) * ‖w‖
      rw [Lp.norm_toLp]
      exact orliczExp_eLpNorm_le hp w

/-- The image of `w` under `orliczExpToLpCLM` agrees a.e. on `Ω` with `⇑w`. -/
theorem orliczExpToLpCLM_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (w : OrliczExpSpace Ω) :
    (orliczExpToLpCLM Ω hp w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w :=
  MemLp.coeFn_toLp (orliczExp_memLp hp w)

/-- Quantitative operator bound for `orliczExpToLpCLM`. -/
theorem norm_orliczExpToLpCLM_le {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) {p : ℝ}
    (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (w : OrliczExpSpace Ω) :
    ‖orliczExpToLpCLM Ω hp w‖ ≤ (Real.Gamma (p / 2 + 1)) ^ (1 / p) * ‖w‖ := by
  change ‖(orliczExp_memLp hp w).toLp w‖ ≤ _
  rw [Lp.norm_toLp]
  exact orliczExp_eLpNorm_le hp w

end OrliczLpEmbedding

/-! ### 3. Theorem 4.4: Continuous embedding `W_0^{1,2}(Ω) ↪ L^Ξ(Ω)` in `ℝ²` -/

section TrudingerEmbedding

/-- Explicit Moser–Trudinger constant for `W_0^{1,2}(Ω) ↪ L^Ξ(Ω)` on bounded `Ω ⊆ ℝ²`. -/
def trudingerConstant (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Real.sqrt (max 1 (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / (1 - 1 / (4 * Real.pi))))

/-- Definitional unfolding of `trudingerConstant`. -/
theorem trudingerConstant_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    trudingerConstant Ω =
      Real.sqrt
        (max 1 (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / (1 - 1 / (4 * Real.pi)))) :=
  (rfl)

/-- `trudingerConstant Ω ≥ 1 > 0`. -/
theorem one_le_trudingerConstant (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    1 ≤ trudingerConstant Ω := by
  rw [trudingerConstant_def]
  exact Real.one_le_sqrt.2 (le_max_left _ _)

/-- Strict positivity of `trudingerConstant Ω`. -/
theorem trudingerConstant_pos (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    0 < trudingerConstant Ω :=
  zero_lt_one.trans_le (one_le_trudingerConstant Ω)

private lemma expSqNFunc_sqrt_mul_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (y : ℝ) :
    expSqNFunc (Real.sqrt θ * y) ≤ θ * expSqNFunc y := by
  rw [expSqNFunc_apply, expSqNFunc_apply, mul_pow, Real.sq_sqrt hθ0]
  have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (y ^ 2))
    (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  linarith

private lemma eLuxemburgNorm_expSq_le_of_setIntegral
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    {M : ℝ} (hM : 0 < M)
    (hint_mt : IntegrableOn (fun x ↦ Real.exp ((|f x| / M) ^ 2))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hle_mt : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), Real.exp ((|f x| / M) ^ 2) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / (1 - 1 / (4 * Real.pi))) :
    eLuxemburgNorm (toYoungFunction expSqNFunc) f
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal (trudingerConstant Ω * M) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hint_u : IntegrableOn (fun x ↦ expSqNFunc (|f x| / M))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [expSqNFunc_def, Pi.sub_def] using hint_mt.sub (integrableOn_const hΩ.measure_lt_top.ne)
  have hle_u : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), expSqNFunc (|f x| / M) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / (1 - 1 / (4 * Real.pi)) := by
    refine (integral_mono hint_u hint_mt fun x ↦ ?_).trans hle_mt
    rw [expSqNFunc_apply]; linarith
  set K : ℝ := max 1 (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / (1 - 1 / (4 * Real.pi)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  set κ : ℝ := trudingerConstant Ω * M
  have hκ_pos : 0 < κ := mul_pos (trudingerConstant_pos Ω) hM
  let cnn : ℝ≥0 := ⟨κ, hκ_pos.le⟩
  have hcnn : 0 < cnn := hκ_pos
  have hcnn_coe : (cnn : ℝ) = κ := rfl
  have hκ_eq : κ = Real.sqrt K * M := by dsimp only [κ]; rw [trudingerConstant_def]
  have hpt : ∀ x, expSqNFunc (|f x| / κ) ≤ K⁻¹ * expSqNFunc (|f x| / M) := fun x ↦ by
    have hsc : |f x| / κ = Real.sqrt K⁻¹ * (|f x| / M) := by
      rw [hκ_eq, Real.sqrt_inv]
      field_simp [(Real.sqrt_pos.2 hK_pos).ne', hM.ne']
    rw [hsc]
    exact expSqNFunc_sqrt_mul_le (inv_nonneg.2 hK_pos.le) (inv_le_one_of_one_le₀ hK1) _
  have hmeas_κ : AEStronglyMeasurable (fun x ↦ expSqNFunc (|f x| / κ)) μ :=
    (isNFunction_expSqNFunc.continuous.comp
      (continuous_abs.div_const κ)).comp_aestronglyMeasurable hf_meas
  have hint_κ : IntegrableOn (fun x ↦ expSqNFunc (|f x| / κ))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (hint_u.const_mul K⁻¹).mono' hmeas_κ (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (isNFunction_expSqNFunc.nonneg _)]; exact hpt x)
  have hlint_κ : ∫⁻ x, toYoungFunction expSqNFunc (‖f x‖₊ / cnn) ∂μ ≤ 1 := by
    have hfn : ∀ x, toYoungFunction expSqNFunc (‖f x‖₊ / cnn) =
        ENNReal.ofReal (expSqNFunc (|f x| / κ)) := fun x ↦ by
      rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hcnn_coe]
    simp_rw [hfn]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_κ
      (Eventually.of_forall fun _ ↦ isNFunction_expSqNFunc.nonneg _)]
    have hint_le1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), expSqNFunc (|f x| / κ) ≤ 1 := by
      calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), expSqNFunc (|f x| / κ)
          ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              K⁻¹ * expSqNFunc (|f x| / M) := integral_mono hint_κ (hint_u.const_mul K⁻¹) hpt
        _ = K⁻¹ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), expSqNFunc (|f x| / M) :=
            integral_const_mul _ _
        _ ≤ K⁻¹ * K :=
            mul_le_mul_of_nonneg_left (hle_u.trans (le_max_right _ _)) (inv_nonneg.2 hK_pos.le)
        _ = 1 := inv_mul_cancel₀ hK_pos.ne'
    exact (ENNReal.ofReal_le_ofReal hint_le1).trans_eq ENNReal.ofReal_one
  exact ((eLuxemburgNorm_le_coe_iff isNFunction_expSqNFunc.isYoungFunction hf_meas hcnn).2
    hlint_κ).trans_eq (by rw [← hcnn_coe, ENNReal.ofReal_coe_nnreal])

private lemma eLuxemburgNorm_w1p0_le_mul {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p0 volume Ω 2) {M : ℝ} (hM : 0 < M)
    (hu : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ≤ M) :
    eLuxemburgNorm (toYoungFunction expSqNFunc)
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal (trudingerConstant Ω * M) := by
  let _ : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hβ0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hβ : (1 : ℝ) < TauCeti.moserCritExp 2 := by
    rw [TauCeti.moserCritExp_two]; linarith [Real.pi_gt_three]
  have hint_mt : IntegrableOn
      (fun x ↦ Real.exp ((|TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x| / M) ^ 2))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    convert TauCeti.integrableOn_exp_moserTrudinger_of_norm_gradient_le
      (n := 2) le_rfl hΩ hβ0 hβ hM u hu using 3 with x
    norm_num
  have hle_mt : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Real.exp ((|TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x| / M) ^ 2) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / (1 - 1 / (4 * Real.pi)) := by
    rw [← TauCeti.moserCritExp_two]
    have h0 := TauCeti.setIntegral_exp_moserTrudinger_le_of_norm_gradient_le
      (n := 2) le_rfl hΩ hβ0 hβ hM u hu
    convert h0 using 3 with x
    norm_num
  exact eLuxemburgNorm_expSq_le_of_setIntegral hΩ (Lp.aestronglyMeasurable _) hM hint_mt hle_mt

/-- Every `u : W_0^{1,2}(Ω)` on bounded `Ω ⊆ ℝ²` belongs to `MemOrlicz` for `expSqNFunc`. -/
theorem memOrlicz_w1p0_value {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p0 volume Ω 2) :
    MemOrlicz (toYoungFunction expSqNFunc)
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  set M := ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  exact memOrlicz_iff.2 ⟨Lp.aestronglyMeasurable _,
    (eLuxemburgNorm_w1p0_le_mul hΩ u hM (by linarith)).trans_lt ENNReal.ofReal_lt_top⟩

/-- Luxemburg norm bound for `u : W_0^{1,2}(Ω)` in terms of `‖∇u‖_{L²(Ω)}`. -/
theorem luxemburgNorm_w1p0_value_le_gradient {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p0 volume Ω 2) :
    ‖(memOrlicz_w1p0_value hΩ u).toOrliczSpace
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))‖ ≤
      trudingerConstant Ω * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ := by
  rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / trudingerConstant Ω
  have hδ : 0 < δ := div_pos hε (trudingerConstant_pos Ω)
  have hM : 0 < ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ + δ := by positivity
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLuxemburgNorm_w1p0_le_mul hΩ u hM (by linarith))
  rw [ENNReal.toReal_ofReal (mul_nonneg (trudingerConstant_pos Ω).le hM.le)] at hle
  calc (eLuxemburgNorm (toYoungFunction expSqNFunc)
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal
      ≤ trudingerConstant Ω * (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ + δ) := hle
    _ = trudingerConstant Ω * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ + ε := by
        rw [mul_add, mul_div_cancel₀ _ (trudingerConstant_pos Ω).ne']

private lemma w1p0_toOrliczSpace_add {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u v : TauCeti.W1p0 volume Ω 2) :
    (memOrlicz_w1p0_value hΩ (u + v)).toOrliczSpace
        (TauCeti.W1p.value ((u + v : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)) =
      (memOrlicz_w1p0_value hΩ u).toOrliczSpace
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)) +
        (memOrlicz_w1p0_value hΩ v).toOrliczSpace
          (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)) := by
  refine OrliczSpace.ext ?_
  have h1 := OrliczSpace.coeFn_toOrliczSpace (memOrlicz_w1p0_value hΩ (u + v))
  have h2 := OrliczSpace.coeFn_toOrliczSpace (memOrlicz_w1p0_value hΩ u)
  have h3 := OrliczSpace.coeFn_toOrliczSpace (memOrlicz_w1p0_value hΩ v)
  have h4 := OrliczSpace.coeFn_add
    ((memOrlicz_w1p0_value hΩ u).toOrliczSpace (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)))
    ((memOrlicz_w1p0_value hΩ v).toOrliczSpace (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)))
  have h5 := TauCeti.W1p.value_add_ae (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2)
  have hcoe : ((u + v : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      (u : TauCeti.W1p volume Ω 2) + (v : TauCeti.W1p volume Ω 2) := rfl
  rw [← hcoe] at h5
  filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
  exact hx1.trans (hx5.trans (by
    change TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x +
      TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x = _
    rw [hx4, Pi.add_apply, hx2, hx3]))

private lemma w1p0_toOrliczSpace_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (c : ℝ) (u : TauCeti.W1p0 volume Ω 2) :
    (memOrlicz_w1p0_value hΩ (c • u)).toOrliczSpace
        (TauCeti.W1p.value ((c • u : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)) =
      c • (memOrlicz_w1p0_value hΩ u).toOrliczSpace
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)) := by
  refine OrliczSpace.ext ?_
  have h1 := OrliczSpace.coeFn_toOrliczSpace (memOrlicz_w1p0_value hΩ (c • u))
  have h2 := OrliczSpace.coeFn_toOrliczSpace (memOrlicz_w1p0_value hΩ u)
  have h3 := OrliczSpace.coeFn_smul c
    ((memOrlicz_w1p0_value hΩ u).toOrliczSpace (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)))
  have h4 := TauCeti.W1p.value_smul_ae c (u : TauCeti.W1p volume Ω 2)
  have hcoe : ((c • u : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      c • (u : TauCeti.W1p volume Ω 2) := rfl
  rw [← hcoe] at h4
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  exact hx1.trans (hx4.trans (by
    change c • TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x = _
    rw [hx3, Pi.smul_apply, hx2]))

/-- Theorem 4.4: Continuous linear embedding `W_0^{1,2}(Ω) →L[ℝ] OrliczExpSpace Ω`
on any bounded open set `Ω ⊆ ℝ²`. -/
def w1p0ToOrliczExpCLM {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] OrliczExpSpace Ω :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memOrlicz_w1p0_value hΩ u).toOrliczSpace
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))
      map_add' := w1p0_toOrliczSpace_add hΩ
      map_smul' := w1p0_toOrliczSpace_smul hΩ }
    (trudingerConstant Ω)
    fun u ↦ (luxemburgNorm_w1p0_value_le_gradient hΩ u).trans
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le _)
        (trudingerConstant_pos Ω).le)

/-- `w1p0ToOrliczExpCLM` represents `W1p.value (u : W1p volume Ω 2)` a.e. on `Ω`. -/
theorem w1p0ToOrliczExpCLM_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p0 volume Ω 2) :
    ⇑(w1p0ToOrliczExpCLM hΩ u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_w1p0_value hΩ u)

/-- Gradient-norm bound for `w1p0ToOrliczExpCLM`. -/
theorem norm_w1p0ToOrliczExpCLM_le_gradient {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p0 volume Ω 2) :
    ‖w1p0ToOrliczExpCLM hΩ u‖ ≤
      trudingerConstant Ω * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ :=
  luxemburgNorm_w1p0_value_le_gradient hΩ u

/-- Full `W_0^{1,2}(Ω)` norm bound for `w1p0ToOrliczExpCLM`. -/
theorem norm_w1p0ToOrliczExpCLM_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p0 volume Ω 2) :
    ‖w1p0ToOrliczExpCLM hΩ u‖ ≤ trudingerConstant Ω * ‖u‖ :=
  (norm_w1p0ToOrliczExpCLM_le_gradient hΩ u).trans
    (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le _) (trudingerConstant_pos Ω).le)

end TrudingerEmbedding

/-! ### 4. Section 4.2: Exponential Nemytskii source and `L²` Lipschitz bounds -/

section ExponentialNemytskii

/-- The exponential source nonlinearity `H(u) = u ^ 3 * exp (u ^ 2)` of Section 4.2. -/
def expSource (u : ℝ) : ℝ := u ^ 3 * Real.exp (u ^ 2)

/-- Definitional unfolding of `expSource`. -/
theorem expSource_def : expSource = fun u : ℝ ↦ u ^ 3 * Real.exp (u ^ 2) := (rfl)

/-- Pointwise evaluation of `expSource`. -/
@[simp] theorem expSource_apply (u : ℝ) : expSource u = u ^ 3 * Real.exp (u ^ 2) := (rfl)

private lemma hasDerivAt_expSource (x : ℝ) :
    HasDerivAt expSource ((3 * x ^ 2 + 2 * x ^ 4) * Real.exp (x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x :=
    (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x).exp
  have hmul := h1.mul h2
  rw [show 3 * x ^ 2 * Real.exp (x ^ 2) + x ^ 3 * (Real.exp (x ^ 2) * (2 * x)) =
      (3 * x ^ 2 + 2 * x ^ 4) * Real.exp (x ^ 2) by ring] at hmul
  exact hmul

/-- Continuity of `expSource`. -/
@[fun_prop] theorem continuous_expSource : Continuous expSource := by
  rw [expSource_def]
  fun_prop

/-- **Disproof of `main.tex:945`**: there is no global constant `C : ℝ` satisfying
`|H(w) - H(v)| ≤ C * |w - v| * (w ^ 2 * exp (w ^ 2) + v ^ 2 * exp (v ^ 2))` for all `w, v : ℝ`. -/
theorem disproof_expSource_lipschitz_literal :
    ¬ ∃ C : ℝ, ∀ w v : ℝ,
      |expSource w - expSource v| ≤
        C * |w - v| * (w ^ 2 * Real.exp (w ^ 2) + v ^ 2 * Real.exp (v ^ 2)) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (|C| * (2 * Real.exp 2 + 1)))
  have hn2 : (2 : ℝ) ≤ n := (le_max_left _ _).trans hn.le
  have hnC : |C| * (2 * Real.exp 2 + 1) < n := (le_max_right _ _).trans_lt hn
  have hn_pos : (0 : ℝ) < n := by linarith
  let v : ℝ := n
  let w : ℝ := n + 1 / (2 * (n : ℝ))
  have hvw : v < w := by dsimp [v, w]; linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
  obtain ⟨c, ⟨hvc, hcw⟩, hslope⟩ := exists_hasDerivAt_eq_slope expSource
    (fun x ↦ (3 * x ^ 2 + 2 * x ^ 4) * Real.exp (x ^ 2)) hvw continuous_expSource.continuousOn
    (fun x _ ↦ hasDerivAt_expSource x)
  have hdiff_pos : 0 < w - v := sub_pos.2 hvw
  have hderiv_lb : (3 * v ^ 2 + 2 * v ^ 4) * Real.exp (v ^ 2) ≤
      (3 * c ^ 2 + 2 * c ^ 4) * Real.exp (c ^ 2) := by
    have hvc_sq : v ^ 2 ≤ c ^ 2 := by nlinarith
    exact mul_le_mul (by nlinarith) (Real.exp_le_exp.2 hvc_sq) (Real.exp_pos _).le (by positivity)
  have hw_sq_le : w ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
    have h1 : w ^ 2 = (n : ℝ) ^ 2 + 1 + 1 / (4 * (n : ℝ) ^ 2) := by dsimp [w]; field_simp; ring
    have h2 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have hw_exp_le : Real.exp (w ^ 2) ≤ Real.exp 2 * Real.exp (v ^ 2) := by
    have h1 : w ^ 2 ≤ v ^ 2 + 2 := by
      have hsq : w ^ 2 = (n : ℝ) ^ 2 + 1 + 1 / (4 * (n : ℝ) ^ 2) := by dsimp [w]; field_simp; ring
      have hinv : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      dsimp [v]; linarith
    calc Real.exp (w ^ 2) ≤ Real.exp (v ^ 2 + 2) := Real.exp_le_exp.2 h1
      _ = Real.exp 2 * Real.exp (v ^ 2) := by rw [Real.exp_add, mul_comm]
  have hrhs_ub : w ^ 2 * Real.exp (w ^ 2) + v ^ 2 * Real.exp (v ^ 2) ≤
      (2 * Real.exp 2 + 1) * v ^ 2 * Real.exp (v ^ 2) := by
    have h1 := mul_le_mul hw_sq_le hw_exp_le (Real.exp_pos _).le (by positivity)
    dsimp [v] at h1 ⊢
    linarith
  have hC_bound := hC w v
  rw [abs_of_pos hdiff_pos] at hC_bound
  have hmean : expSource w - expSource v =
      (3 * c ^ 2 + 2 * c ^ 4) * Real.exp (c ^ 2) * (w - v) := by
    rw [eq_div_iff hdiff_pos.ne'] at hslope
    linarith
  have hnonneg_lhs : (3 * v ^ 2 + 2 * v ^ 4) * Real.exp (v ^ 2) * (w - v) ≤
      |expSource w - expSource v| := by
    refine le_trans ?_ (le_abs_self _)
    rw [hmean]
    exact mul_le_mul_of_nonneg_right hderiv_lb hdiff_pos.le
  have hC_nonneg : 0 ≤ C := by
    by_contra hneg; push Not at hneg
    have hpos_rhs : 0 < w ^ 2 * Real.exp (w ^ 2) + v ^ 2 * Real.exp (v ^ 2) := by positivity
    have hneg_rhs : C * (w - v) * (w ^ 2 * Real.exp (w ^ 2) + v ^ 2 * Real.exp (v ^ 2)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hdiff_pos) hpos_rhs
    linarith [abs_nonneg (expSource w - expSource v)]
  have hstep : (3 * v ^ 2 + 2 * v ^ 4) * Real.exp (v ^ 2) * (w - v) ≤
      C * (w - v) * ((2 * Real.exp 2 + 1) * v ^ 2 * Real.exp (v ^ 2)) :=
    hnonneg_lhs.trans (hC_bound.trans (mul_le_mul_of_nonneg_left hrhs_ub (by positivity)))
  have hfac_pos : 0 < v ^ 2 * Real.exp (v ^ 2) * (w - v) := by positivity
  have hcancel : 3 + 2 * v ^ 2 ≤ C * (2 * Real.exp 2 + 1) := by
    have hdiff_factor : (3 + 2 * v ^ 2) * (v ^ 2 * Real.exp (v ^ 2) * (w - v)) ≤
        (C * (2 * Real.exp 2 + 1)) * (v ^ 2 * Real.exp (v ^ 2) * (w - v)) := by
      linarith
    exact le_of_mul_le_mul_right hdiff_factor hfac_pos
  have h2n : 2 * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  rw [abs_of_nonneg hC_nonneg] at hnC
  dsimp [v] at hcancel
  linarith

private lemma abs_expSource_sub_le_of_le {v w : ℝ} (hvw : v ≤ w) :
    |expSource w - expSource v| ≤
      3 * |w - v| * (w ^ 2 * Real.exp (2 * w ^ 2) + v ^ 2 * Real.exp (2 * v ^ 2)) := by
  rcases eq_or_lt_of_le hvw with rfl | hlt
  · simp
  obtain ⟨c, ⟨hvc, hcw⟩, hslope⟩ := exists_hasDerivAt_eq_slope expSource
    (fun x ↦ (3 * x ^ 2 + 2 * x ^ 4) * Real.exp (x ^ 2)) hlt continuous_expSource.continuousOn
    (fun x _ ↦ hasDerivAt_expSource x)
  have hderiv_le : (3 * c ^ 2 + 2 * c ^ 4) * Real.exp (c ^ 2) ≤
      3 * c ^ 2 * Real.exp (2 * c ^ 2) := by
    have hexp : 1 + c ^ 2 ≤ Real.exp (c ^ 2) := by linarith [Real.add_one_le_exp (c ^ 2)]
    have hpoly : 3 * c ^ 2 + 2 * c ^ 4 ≤ 3 * c ^ 2 * Real.exp (c ^ 2) := by
      calc 3 * c ^ 2 + 2 * c ^ 4 = c ^ 2 * (3 + 2 * c ^ 2) := by ring
        _ ≤ c ^ 2 * (3 * (1 + c ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg c]) (sq_nonneg c)
        _ ≤ c ^ 2 * (3 * Real.exp (c ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) (sq_nonneg c)
        _ = 3 * c ^ 2 * Real.exp (c ^ 2) := by ring
    calc (3 * c ^ 2 + 2 * c ^ 4) * Real.exp (c ^ 2)
        ≤ (3 * c ^ 2 * Real.exp (c ^ 2)) * Real.exp (c ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = 3 * c ^ 2 * Real.exp (2 * c ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, two_mul]
  have hcsq : c ^ 2 ≤ max (w ^ 2) (v ^ 2) := by
    rcases le_total 0 c with hc0 | hc0
    · exact le_max_of_le_left
        (sq_le_sq.2 (by rw [abs_of_nonneg hc0, abs_of_nonneg (hc0.trans hcw.le)]; exact hcw.le))
    · exact le_max_of_le_right
        (sq_le_sq.2 (by rw [abs_of_nonpos hc0, abs_of_nonpos (hvc.le.trans hc0)]; linarith))
  have hmon : c ^ 2 * Real.exp (2 * c ^ 2) ≤
      w ^ 2 * Real.exp (2 * w ^ 2) + v ^ 2 * Real.exp (2 * v ^ 2) := by
    rcases le_max_iff.1 hcsq with hw | hv
    · have h1 : c ^ 2 * Real.exp (2 * c ^ 2) ≤ w ^ 2 * Real.exp (2 * w ^ 2) :=
        mul_le_mul hw (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (sq_nonneg w)
      linarith [mul_nonneg (sq_nonneg v) (Real.exp_pos (2 * v ^ 2)).le]
    · have h1 : c ^ 2 * Real.exp (2 * c ^ 2) ≤ v ^ 2 * Real.exp (2 * v ^ 2) :=
        mul_le_mul hv (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (sq_nonneg v)
      linarith [mul_nonneg (sq_nonneg w) (Real.exp_pos (2 * w ^ 2)).le]
  have hdiff_pos : 0 < w - v := sub_pos.2 hlt
  have hmean : expSource w - expSource v =
      (3 * c ^ 2 + 2 * c ^ 4) * Real.exp (c ^ 2) * (w - v) := by
    rw [eq_div_iff hdiff_pos.ne'] at hslope; linarith
  have hnn : 0 ≤ (3 * c ^ 2 + 2 * c ^ 4) * Real.exp (c ^ 2) * (w - v) := by positivity
  rw [hmean, abs_of_nonneg hnn, abs_of_pos hdiff_pos]
  calc (3 * c ^ 2 + 2 * c ^ 4) * Real.exp (c ^ 2) * (w - v)
      ≤ (3 * c ^ 2 * Real.exp (2 * c ^ 2)) * (w - v) :=
        mul_le_mul_of_nonneg_right hderiv_le hdiff_pos.le
    _ = 3 * (w - v) * (c ^ 2 * Real.exp (2 * c ^ 2)) := by ring
    _ ≤ 3 * (w - v) * (w ^ 2 * Real.exp (2 * w ^ 2) + v ^ 2 * Real.exp (2 * v ^ 2)) :=
        mul_le_mul_of_nonneg_left hmon (by positivity)

/-- **Sharp pointwise repair of `main.tex:945`**: for all `w, v : ℝ`,
`|expSource w - expSource v| ≤ 3 * |w - v| * (w ^ 2 * exp (2 * w ^ 2) + v ^ 2 * exp (2 * v ^ 2))`.
-/
theorem abs_expSource_sub_le (w v : ℝ) :
    |expSource w - expSource v| ≤
      3 * |w - v| * (w ^ 2 * Real.exp (2 * w ^ 2) + v ^ 2 * Real.exp (2 * v ^ 2)) := by
  rcases le_total v w with hvw | hwv
  · exact abs_expSource_sub_le_of_le hvw
  · rw [abs_sub_comm (expSource w), abs_sub_comm w v, add_comm (w ^ 2 * _)]
    exact abs_expSource_sub_le_of_le hwv

private lemma exp_sub_one_pow_six_le {a : ℝ} (ha : 0 ≤ a) :
    (Real.exp a - 1) ^ 6 ≤ Real.exp (6 * a) - 1 := by
  set s : ℝ := Real.exp a - 1
  have hs : 0 ≤ s := sub_nonneg.2 (Real.one_le_exp ha)
  have hexp6 : Real.exp (6 * a) = (s + 1) ^ 6 := by
    rw [show (6 : ℝ) * a = ((6 : ℕ) : ℝ) * a by norm_num, Real.exp_nat_mul]
    simp [s]
  rw [hexp6]
  have hpoly : 0 ≤ (s + 1) ^ 6 - 1 - s ^ 6 := by
    have : (s + 1) ^ 6 - 1 - s ^ 6 =
        6 * s + 15 * s ^ 2 + 20 * s ^ 3 + 15 * s ^ 4 + 6 * s ^ 5 := by ring
    rw [this]
    positivity
  linarith

private lemma eLpNorm_exp_two_mul_sq_sub_one_six_le_ofReal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : OrliczExpSpace Ω}
    (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    eLpNorm (fun x ↦ Real.exp (2 * (u x) ^ 2) - 1) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal ((12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ)) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (2 * (u x) ^ 2) - 1) μ :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub
      continuous_const).comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable u)
  rcases eq_or_ne u 0 with rfl | hu_ne
  · have hae : (fun x ↦ Real.exp (2 * ((0 : OrliczExpSpace Ω) x) ^ 2) - 1) =ᵐ[μ] 0 :=
      (OrliczSpace.coeFn_zero : ⇑(0 : OrliczExpSpace Ω) =ᵐ[μ] 0).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply]; norm_num
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    exact zero_le
  have hr_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
  have h12_le1 : 12 * ‖u‖ ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg u) hu 2
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hpt : ∀ x, (Real.exp (2 * (u x) ^ 2) - 1) ^ 6 ≤
      (12 * ‖u‖ ^ 2) * expSqNFunc (|u x| / ‖u‖) := fun x ↦ by
    have h1 := exp_sub_one_pow_six_le (mul_nonneg zero_le_two (sq_nonneg (u x)))
    have h2 : 6 * (2 * (u x) ^ 2) = (12 * ‖u‖ ^ 2) * (|u x| / ‖u‖) ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp [hr_pos.ne']
      ring
    have h3 : Real.exp ((12 * ‖u‖ ^ 2) * (|u x| / ‖u‖) ^ 2) - 1 =
        expSqNFunc (Real.sqrt (12 * ‖u‖ ^ 2) * (|u x| / ‖u‖)) := by
      rw [expSqNFunc_apply, mul_pow, Real.sq_sqrt (by positivity)]
    refine h1.trans ?_
    rw [h2, h3]
    exact expSqNFunc_sqrt_mul_le (by positivity) h12_le1 _
  have hint : IntegrableOn (fun x ↦ (Real.exp (2 * (u x) ^ 2) - 1) ^ 6)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have hint_dom := (integrableOn_expSqNFunc_div_norm hu_ne).const_mul (12 * ‖u‖ ^ 2)
    refine hint_dom.mono' (hmeas.pow 6) (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ Real.exp (2 * (u x) ^ 2) - 1 :=
      sub_nonneg.2 (Real.one_le_exp (mul_nonneg zero_le_two (sq_nonneg (u x))))
    rw [Real.norm_of_nonneg (pow_nonneg hnn 6)]
    exact hpt x
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
    ENNReal.toReal_ofNat]
  have hlint : ∫⁻ x, ‖Real.exp (2 * (u x) ^ 2) - 1‖ₑ ^ (6 : ℝ) ∂μ ≤
      ENNReal.ofReal (12 * ‖u‖ ^ 2) := by
    have hfn : ∀ x, ‖Real.exp (2 * (u x) ^ 2) - 1‖ₑ ^ (6 : ℝ) =
        ENNReal.ofReal ((Real.exp (2 * (u x) ^ 2) - 1) ^ 6) := fun x ↦ by
      have hnn : 0 ≤ Real.exp (2 * (u x) ^ 2) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (mul_nonneg zero_le_two (sq_nonneg (u x))))
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn,
        ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp_rw [hfn]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ pow_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) 6)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (Real.exp (2 * (u x) ^ 2) - 1) ^ 6
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (12 * ‖u‖ ^ 2) * expSqNFunc (|u x| / ‖u‖) :=
          integral_mono hint ((integrableOn_expSqNFunc_div_norm hu_ne).const_mul _) hpt
      _ = (12 * ‖u‖ ^ 2) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          expSqNFunc (|u x| / ‖u‖) := integral_const_mul _ _
      _ ≤ (12 * ‖u‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (setIntegral_expSqNFunc_div_norm_le_one hu_ne) (by positivity)
      _ = 12 * ‖u‖ ^ 2 := mul_one _
  calc (∫⁻ x, ‖Real.exp (2 * (u x) ^ 2) - 1‖ₑ ^ (6 : ℝ) ∂μ) ^ (1 / (6 : ℝ))
      ≤ (ENNReal.ofReal (12 * ‖u‖ ^ 2)) ^ (1 / (6 : ℝ)) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ((12 * ‖u‖ ^ 2) ^ (1 / (6 : ℝ))) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)

/-- For `u : OrliczExpSpace Ω` with `‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)`,
`fun x ↦ Real.exp (2 * (u x) ^ 2) - 1` belongs to `L^6(Ω)`. -/
theorem exp_two_mul_sq_sub_one_memLp_six {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : OrliczExpSpace Ω} (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    MemLp (fun x ↦ Real.exp (2 * (u x) ^ 2) - 1) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (eLpNorm_exp_two_mul_sq_sub_one_six_le_ofReal hu).trans_lt ENNReal.ofReal_lt_top

/-- Quantitative `L^6` estimate for `fun x ↦ Real.exp (2 * (u x) ^ 2) - 1` when
`‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)`. -/
theorem eLpNorm_exp_two_mul_sq_sub_one_six_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : OrliczExpSpace Ω} (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    (eLpNorm (fun x ↦ Real.exp (2 * (u x) ^ 2) - 1) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) := by
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNorm_exp_two_mul_sq_sub_one_six_le_ofReal hu)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

private lemma expSource_sub_eLpNorm_le_ennreal {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : OrliczExpSpace Ω} (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hv : ‖v‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    eLpNorm (fun x ↦ expSource (u x) - expSource (v x)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal (3 * ‖u - v‖ *
        (Real.sqrt (Real.Gamma 4) * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
          (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) *
            (‖u‖ ^ 2 * (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) +
              ‖v‖ ^ 2 * (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hht632 : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hht663 : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hht362 : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have he_sq3 : ∀ w : OrliczExpSpace Ω,
      eLpNorm (fun x ↦ (w x) ^ 2) 3 μ ≤ eLpNorm (w : _ → ℝ) 6 μ ^ (2 : ℝ) := fun w ↦ by
    refine TauCeti.eLpNorm_le_eLpNorm_rpow (by norm_num)
      ((OrliczSpace.aestronglyMeasurable w).pow 2) ?_
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [show ENNReal.ofReal 2 = 2 by norm_num, show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have he_sq6 : ∀ w : OrliczExpSpace Ω,
      eLpNorm (fun x ↦ (w x) ^ 2) 6 μ ≤ eLpNorm (w : _ → ℝ) 12 μ ^ (2 : ℝ) := fun w ↦ by
    refine TauCeti.eLpNorm_le_eLpNorm_rpow (by norm_num)
      ((OrliczSpace.aestronglyMeasurable w).pow 2) ?_
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [show ENNReal.ofReal 2 = 2 by norm_num, show (12 : ℝ≥0∞) = 2 * 6 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hm_sub : AEStronglyMeasurable (fun x ↦ u x - v x) μ :=
    (OrliczSpace.aestronglyMeasurable u).sub (OrliczSpace.aestronglyMeasurable v)
  have hm_uv : AEStronglyMeasurable (fun x ↦ |u x - v x|) μ :=
    continuous_abs.comp_aestronglyMeasurable hm_sub
  have habs6 : eLpNorm (fun x ↦ |u x - v x|) 6 μ = eLpNorm (⇑(u - v)) 6 μ := by
    rw [← eLpNorm_congr_ae (OrliczSpace.coeFn_sub u v).symm]
    exact eLpNorm_congr_norm_ae hm_uv hm_sub
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have h_quad : ∀ w : OrliczExpSpace Ω,
      eLpNorm (fun x ↦ |u x - v x| * (w x) ^ 2) 2 μ ≤
        eLpNorm (⇑(u - v)) 6 μ * eLpNorm (w : _ → ℝ) 6 μ ^ (2 : ℝ) := fun w ↦ by
    have hmul : eLpNorm (fun x ↦ |u x - v x| * (w x) ^ 2) 2 μ ≤
        (1 : ℝ≥0) * eLpNorm (fun x ↦ |u x - v x|) 6 μ * eLpNorm (fun x ↦ (w x) ^ 2) 3 μ :=
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (p := 6) (q := 3) (r := 2)
        (fun x y : ℝ ↦ x * y) 1 continuous_mul
        (Eventually.of_forall fun x ↦ by simp [one_mul]) (by norm_num)
    simp only [ENNReal.coe_one, one_mul, habs6] at hmul
    exact hmul.trans (mul_le_mul' le_rfl (he_sq3 w))
  have h_exp_term : ∀ w : OrliczExpSpace Ω,
      eLpNorm (fun x ↦ |u x - v x| * (w x) ^ 2 * (Real.exp (2 * (w x) ^ 2) - 1)) 2 μ ≤
        eLpNorm (⇑(u - v)) 6 μ * eLpNorm (w : _ → ℝ) 12 μ ^ (2 : ℝ) *
          eLpNorm (fun x ↦ Real.exp (2 * (w x) ^ 2) - 1) 6 μ := fun w ↦ by
    have hmul1 : eLpNorm (fun x ↦ (|u x - v x| * (w x) ^ 2) * (Real.exp (2 * (w x) ^ 2) - 1)) 2 μ ≤
        (1 : ℝ≥0) * eLpNorm (fun x ↦ |u x - v x| * (w x) ^ 2) 3 μ *
          eLpNorm (fun x ↦ Real.exp (2 * (w x) ^ 2) - 1) 6 μ :=
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (p := 3) (q := 6) (r := 2)
        (fun x y : ℝ ↦ x * y) 1 continuous_mul
        (Eventually.of_forall fun x ↦ by simp [one_mul]) (by norm_num)
    have hmul2 : eLpNorm (fun x ↦ |u x - v x| * (w x) ^ 2) 3 μ ≤
        (1 : ℝ≥0) * eLpNorm (fun x ↦ |u x - v x|) 6 μ * eLpNorm (fun x ↦ (w x) ^ 2) 6 μ :=
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (p := 6) (q := 6) (r := 3)
        (fun x y : ℝ ↦ x * y) 1 continuous_mul
        (Eventually.of_forall fun x ↦ by simp [one_mul]) (by norm_num)
    simp only [ENNReal.coe_one, one_mul, habs6] at hmul1 hmul2
    exact hmul1.trans (mul_le_mul' (hmul2.trans (mul_le_mul' le_rfl (he_sq6 w))) le_rfl)
  have hpt : ∀ x, ‖expSource (u x) - expSource (v x)‖ ≤
      ‖(3 : ℝ) * (|u x - v x| * (u x) ^ 2 + |u x - v x| * (v x) ^ 2 +
        (|u x - v x| * (u x) ^ 2 * (Real.exp (2 * (u x) ^ 2) - 1) +
         |u x - v x| * (v x) ^ 2 * (Real.exp (2 * (v x) ^ 2) - 1)))‖ := fun x ↦ by
    have hsplit : ∀ z : ℝ,
        z ^ 2 * Real.exp (2 * z ^ 2) = z ^ 2 + z ^ 2 * (Real.exp (2 * z ^ 2) - 1) :=
      fun z ↦ by ring
    have hle := abs_expSource_sub_le (u x) (v x)
    rw [hsplit (u x), hsplit (v x)] at hle
    have hnn : 0 ≤ (3 : ℝ) * (|u x - v x| * (u x) ^ 2 + |u x - v x| * (v x) ^ 2 +
        (|u x - v x| * (u x) ^ 2 * (Real.exp (2 * (u x) ^ 2) - 1) +
         |u x - v x| * (v x) ^ 2 * (Real.exp (2 * (v x) ^ 2) - 1))) := by
      have hu_exp : 0 ≤ Real.exp (2 * (u x) ^ 2) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (by positivity))
      have hv_exp : 0 ≤ Real.exp (2 * (v x) ^ 2) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (by positivity))
      positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
    linarith
  have hm_lhs : AEStronglyMeasurable (fun x ↦ expSource (u x) - expSource (v x)) μ :=
    (continuous_expSource.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable u)).sub
      (continuous_expSource.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable v))
  have htri1 : eLpNorm (fun x ↦ (3 : ℝ) * (|u x - v x| * (u x) ^ 2 + |u x - v x| * (v x) ^ 2 +
      (|u x - v x| * (u x) ^ 2 * (Real.exp (2 * (u x) ^ 2) - 1) +
       |u x - v x| * (v x) ^ 2 * (Real.exp (2 * (v x) ^ 2) - 1)))) 2 μ ≤
      3 * (eLpNorm (fun x ↦ |u x - v x| * (u x) ^ 2) 2 μ +
        eLpNorm (fun x ↦ |u x - v x| * (v x) ^ 2) 2 μ +
        (eLpNorm (fun x ↦ |u x - v x| * (u x) ^ 2 * (Real.exp (2 * (u x) ^ 2) - 1)) 2 μ +
         eLpNorm (fun x ↦ |u x - v x| * (v x) ^ 2 * (Real.exp (2 * (v x) ^ 2) - 1)) 2 μ)) := by
    have hsmul : eLpNorm ((3 : ℝ) • fun x ↦ |u x - v x| * (u x) ^ 2 + |u x - v x| * (v x) ^ 2 +
        (|u x - v x| * (u x) ^ 2 * (Real.exp (2 * (u x) ^ 2) - 1) +
         |u x - v x| * (v x) ^ 2 * (Real.exp (2 * (v x) ^ 2) - 1))) 2 μ =
        (3 : ℝ≥0∞) * eLpNorm (fun x ↦ |u x - v x| * (u x) ^ 2 + |u x - v x| * (v x) ^ 2 +
        (|u x - v x| * (u x) ^ 2 * (Real.exp (2 * (u x) ^ 2) - 1) +
         |u x - v x| * (v x) ^ 2 * (Real.exp (2 * (v x) ^ 2) - 1))) 2 μ := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by norm_num)]
      norm_num
    change eLpNorm ((3 : ℝ) • _) 2 μ ≤ _
    rw [hsmul]
    refine mul_le_mul' le_rfl ?_
    exact (eLpNorm_add_le one_le_two).trans
      (add_le_add (eLpNorm_add_le one_le_two) (eLpNorm_add_le one_le_two))
  have h6_bound : ∀ w : OrliczExpSpace Ω,
      eLpNorm (w : _ → ℝ) 6 μ ≤ ENNReal.ofReal (Real.Gamma 4 ^ (1 / 6 : ℝ) * ‖w‖) := fun w ↦ by
    have h := orliczExp_eLpNorm_le_ofReal (show (2 : ℝ) ≤ 6 by norm_num) w
    rwa [show (6 : ℝ) / 2 + 1 = 4 by norm_num, ENNReal.ofReal_ofNat] at h
  have h12_bound : ∀ w : OrliczExpSpace Ω,
      eLpNorm (w : _ → ℝ) 12 μ ≤ ENNReal.ofReal (Real.Gamma 7 ^ (1 / 12 : ℝ) * ‖w‖) := fun w ↦ by
    have h := orliczExp_eLpNorm_le_ofReal (show (2 : ℝ) ≤ 12 by norm_num) w
    rwa [show (12 : ℝ) / 2 + 1 = 7 by norm_num, ENNReal.ofReal_ofNat] at h
  have h_pow2 : ∀ c : ℝ, 0 ≤ c → (ENNReal.ofReal c) ^ (2 : ℝ) = ENNReal.ofReal (c ^ 2) :=
    fun c hc ↦ by rw [ENNReal.ofReal_rpow_of_nonneg hc zero_le_two, Real.rpow_two]
  have hG4_pos : 0 < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
  have hG4 : 0 ≤ Real.Gamma 4 := hG4_pos.le
  have hG7 : 0 ≤ Real.Gamma 7 := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hq_bound : ∀ w : OrliczExpSpace Ω,
      eLpNorm (⇑(u - v)) 6 μ * eLpNorm (w : _ → ℝ) 6 μ ^ (2 : ℝ) ≤
        ENNReal.ofReal (‖u - v‖ * (Real.sqrt (Real.Gamma 4) * ‖w‖ ^ 2)) := fun w ↦ by
    have h1 := h6_bound (u - v)
    have h2 : eLpNorm (w : _ → ℝ) 6 μ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((Real.Gamma 4 ^ (1 / 6 : ℝ) * ‖w‖) ^ 2) :=
      (ENNReal.rpow_le_rpow (h6_bound w) zero_le_two).trans_eq (h_pow2 _ (by positivity))
    refine (mul_le_mul' h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc (Real.Gamma 4 ^ (1 / 6 : ℝ) * ‖u - v‖) * (Real.Gamma 4 ^ (1 / 6 : ℝ) * ‖w‖) ^ 2
        = ‖u - v‖ * ((Real.Gamma 4 ^ (1 / 6 : ℝ) * Real.Gamma 4 ^ (1 / 3 : ℝ)) * ‖w‖ ^ 2) := by
            rw [mul_pow, ← Real.rpow_natCast (Real.Gamma 4 ^ (1 / 6 : ℝ)) 2,
              ← Real.rpow_mul hG4, show (1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num]
            ring
      _ = ‖u - v‖ * (Real.sqrt (Real.Gamma 4) * ‖w‖ ^ 2) := by
            rw [← Real.rpow_add hG4_pos, show (1 / 6 : ℝ) + 1 / 3 = 1 / 2 by norm_num,
              Real.sqrt_eq_rpow]
  have he_term_bound : ∀ w : OrliczExpSpace Ω, ‖w‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ) →
      eLpNorm (⇑(u - v)) 6 μ * eLpNorm (w : _ → ℝ) 12 μ ^ (2 : ℝ) *
        eLpNorm (fun x ↦ Real.exp (2 * (w x) ^ 2) - 1) 6 μ ≤
        ENNReal.ofReal (‖u - v‖ * ((Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) *
          (‖w‖ ^ 2 * (12 * ‖w‖ ^ 2) ^ (1 / 6 : ℝ)))) := fun w hw ↦ by
    have h1 := h6_bound (u - v)
    have h2 : eLpNorm (w : _ → ℝ) 12 μ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((Real.Gamma 7 ^ (1 / 12 : ℝ) * ‖w‖) ^ 2) :=
      (ENNReal.rpow_le_rpow (h12_bound w) zero_le_two).trans_eq (h_pow2 _ (by positivity))
    have h3 := eLpNorm_exp_two_mul_sq_sub_one_six_le_ofReal hw
    refine (mul_le_mul' (mul_le_mul' h1 h2) h3).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.rpow_natCast (Real.Gamma 7 ^ (1 / 12 : ℝ)) 2,
      ← Real.rpow_mul hG7, Real.mul_rpow hG4 hG7]
    norm_num; ring
  have hmain := (eLpNorm_mono_ae hm_lhs (Eventually.of_forall hpt)).trans htri1
  refine hmain.trans ?_
  have hsum : eLpNorm (fun x ↦ |u x - v x| * (u x) ^ 2) 2 μ +
      eLpNorm (fun x ↦ |u x - v x| * (v x) ^ 2) 2 μ +
      (eLpNorm (fun x ↦ |u x - v x| * (u x) ^ 2 * (Real.exp (2 * (u x) ^ 2) - 1)) 2 μ +
       eLpNorm (fun x ↦ |u x - v x| * (v x) ^ 2 * (Real.exp (2 * (v x) ^ 2) - 1)) 2 μ) ≤
      ENNReal.ofReal (‖u - v‖ * (Real.sqrt (Real.Gamma 4) * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
        (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) *
          (‖u‖ ^ 2 * (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) +
            ‖v‖ ^ 2 * (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ)))) := by
    have h1 := (h_quad u).trans (hq_bound u)
    have h2 := (h_quad v).trans (hq_bound v)
    have h3 := (h_exp_term u).trans (he_term_bound u hu)
    have h4 := (h_exp_term v).trans (he_term_bound v hv)
    refine (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine (mul_le_mul' le_rfl hsum).trans_eq ?_
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- For `u, v : OrliczExpSpace Ω` in the `‖·‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)` ball,
`expSource (u ·) - expSource (v ·)` belongs to `L²(Ω)`. -/
theorem expSource_sub_memLp_two {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : OrliczExpSpace Ω} (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hv : ‖v‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    MemLp (fun x ↦ expSource (u x) - expSource (v x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (expSource_sub_eLpNorm_le_ennreal hu hv).trans_lt ENNReal.ofReal_lt_top

/-- Quantitative `L²` Lipschitz bound for `expSource` on the `(1 / 12)^(1 / 2)` Orlicz ball. -/
theorem expSource_sub_norm_L2_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : OrliczExpSpace Ω} (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hv : ‖v‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    (eLpNorm (fun x ↦ expSource (u x) - expSource (v x)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      3 * ‖u - v‖ *
        (Real.sqrt (Real.Gamma 4) * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
          (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) *
            (‖u‖ ^ 2 * (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) +
              ‖v‖ ^ 2 * (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ))) := by
  have hG4 : 0 ≤ Real.Gamma 4 := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hG7 : 0 ≤ Real.Gamma 7 := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hrhs : 0 ≤ 3 * ‖u - v‖ *
      (Real.sqrt (Real.Gamma 4) * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
        (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) *
          (‖u‖ ^ 2 * (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) +
            ‖v‖ ^ 2 * (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ))) := by positivity
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (expSource_sub_eLpNorm_le_ennreal hu hv)
  rwa [ENNReal.toReal_ofReal hrhs] at hle

/-- Uniform ball-radius version of `expSource_sub_norm_L2_le` for `‖u‖, ‖v‖ ≤ M ≤ (1 / 12)^(1 / 2)`.
-/
theorem expSource_sub_norm_L2_le_of_bound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {M : ℝ} (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) {u v : OrliczExpSpace Ω}
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    (eLpNorm (fun x ↦ expSource (u x) - expSource (v x)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      6 * ‖u - v‖ * M ^ 2 *
        (Real.sqrt (Real.Gamma 4) +
          (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) * (12 * M ^ 2) ^ (1 / 6 : ℝ)) := by
  have hu12 : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ) := hu.trans hM
  have hv12 : ‖v‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ) := hv.trans hM
  have hbase := expSource_sub_norm_L2_le hu12 hv12
  have hu2 : ‖u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
  have hv2 : ‖v‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hu6 : (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) ≤ (12 * M ^ 2) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hv6 : (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ) ≤ (12 * M ^ 2) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hG4 : 0 ≤ Real.Gamma 4 := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hG7 : 0 ≤ Real.Gamma 7 := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hterm1 : ‖u‖ ^ 2 * (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) ≤ M ^ 2 * (12 * M ^ 2) ^ (1 / 6 : ℝ) :=
    mul_le_mul hu2 hu6 (by positivity) (sq_nonneg M)
  have hterm2 : ‖v‖ ^ 2 * (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ) ≤ M ^ 2 * (12 * M ^ 2) ^ (1 / 6 : ℝ) :=
    mul_le_mul hv2 hv6 (by positivity) (sq_nonneg M)
  have hmono : Real.sqrt (Real.Gamma 4) * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
      (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) *
        (‖u‖ ^ 2 * (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) +
          ‖v‖ ^ 2 * (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ)) ≤
      2 * M ^ 2 *
        (Real.sqrt (Real.Gamma 4) +
          (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) * (12 * M ^ 2) ^ (1 / 6 : ℝ)) := by
    nlinarith [Real.sqrt_nonneg (Real.Gamma 4), Real.rpow_nonneg (mul_nonneg hG4 hG7) (1 / 6 : ℝ)]
  refine hbase.trans ?_
  calc 3 * ‖u - v‖ * _ ≤ 3 * ‖u - v‖ * (2 * M ^ 2 * _) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 6 * ‖u - v‖ * M ^ 2 * _ := by ring

end ExponentialNemytskii

end Papers.arxiv_2108_07681
