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

public import Papers.arxiv_2110_03429.QuantileHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-Dimensional Errata Counterexamples for Moderate Decreasing Tails

Constructs explicit, compiling one-dimensional counterexamples on $((0, 1), \mathrm{d}x)$ under
standard Lean axioms demonstrating two mathematical discrepancies in `arXiv:2110.03429`:

1. For $\gamma < -1$ and vanishing slowly varying weights such as $V(y) = (\ln(y + e))^{-1}$,
   `thetaProfile` vanishes as $p \to \beta^-$ while $p$-th moments of an
   $\mathrm{MDT}(\beta, \gamma, V)$ random variable remain bounded away from zero, and
   `regionalYoungFenchel` equals $+\infty$ everywhere.
2. For $\gamma = -1$ and $V(y) = (\ln(y + e))^{-1}$, `thetaProfile` converges to $1$ as
   $p \to \beta^-$ while $p^{-1} \mathbf{E}|\xi|^p \to +\infty$.

## Main declarations

- `Papers.«arxiv-2110.03429».counterexample_caseC_thetaProfile_and_theorem2_1`
- `Papers.«arxiv-2110.03429».counterexample_caseB_thetaProfile`

## Source correspondence

- `main.tex` (`arXiv:2110.03429`): Proposition 2.1(B)–(C)
  (`\eqref{theta2}`, `\eqref{comparison}`), Theorem 2.1 (`\eqref{main d1}`,
  `\eqref{moment estimation individual}`).
-/

public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Asymptotics

section CaseCAndCaseB

private noncomputable def ce1RV (ω : ℝ) : ℝ :=
  if ω < 1 / 2 then (1 / 10 : ℝ) * (2 * ω) ^ (-(1 / 4 : ℝ))
  else if 1 / 2 < ω then -((1 / 10 : ℝ) * (2 * (1 - ω)) ^ (-(1 / 4 : ℝ)))
  else 0

private lemma measurable_ce1RV : Measurable ce1RV := by
  refine Measurable.ite measurableSet_Iio ?_ (Measurable.ite measurableSet_Ioi ?_ measurable_const)
  · exact measurable_const.mul ((measurable_const.mul measurable_id).pow_const _)
  · exact (measurable_const.mul
      ((measurable_const.mul (measurable_const.sub measurable_id)).pow_const _)).neg

private lemma ce1RV_of_lt {ω : ℝ} (h : ω < 1 / 2) :
    ce1RV ω = (1 / 10 : ℝ) * (2 * ω) ^ (-(1 / 4 : ℝ)) := by
  rw [ce1RV, ite_eq_left_iff.mpr fun nh ↦ absurd h nh]

private lemma ce1RV_of_gt {ω : ℝ} (h : 1 / 2 < ω) :
    ce1RV ω = -((1 / 10 : ℝ) * (2 * (1 - ω)) ^ (-(1 / 4 : ℝ))) := by
  rw [ce1RV, ite_eq_right_iff.mpr fun h1 ↦ absurd (h.trans h1) (lt_irrefl _),
    ite_eq_left_iff.mpr fun h2 ↦ absurd h h2]

private lemma ce1RV_of_eq_half : ce1RV (1 / 2) = 0 := by
  rw [ce1RV, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (lt_irrefl _),
    ite_eq_right_iff.mpr fun h2 ↦ absurd h2 (lt_irrefl _)]

private lemma tailProb_ce1RV {u : ℝ} (hu : Real.exp 1 ≤ u) :
    tailProb ceUnitProb ce1RV u = (1 / 10000 : ℝ) * u ^ (-4 : ℝ) := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hu1 : 1 < u := lt_of_lt_of_le he hu
  have h10u : 1 < 10 * u := by linarith
  set r : ℝ := (1 / 2 : ℝ) * (10 * u) ^ (-4 : ℝ)
  have hr_pos : 0 < r := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hr_lt : r < 1 / 2 := by
    have hpow : (10 * u) ^ (-4 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h10u (by norm_num)
    dsimp only [r]; linarith
  have hset : {ω | u < ‖ce1RV ω‖} ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioo 0 r ∪ Set.Ioo (1 - r) 1 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union]
    have hiff : ∀ t : ℝ, 0 < t → (u < (1 / 10 : ℝ) * t ^ (-(1 / 4 : ℝ)) ↔ t < 2 * r) := by
      intro t ht
      rw [show (1 / 10 : ℝ) * t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 4 : ℝ)) / 10 by ring,
        lt_div_iff₀ (by norm_num), mul_comm u 10]
      constructor
      · intro hlt
        have h4 := Real.rpow_lt_rpow (by linarith) hlt (show (0 : ℝ) < 4 by norm_num)
        rw [← Real.rpow_mul ht.le] at h4
        norm_num at h4
        rw [Real.rpow_neg_one] at h4
        have hinv : t < ((10 * u) ^ (4 : ℝ))⁻¹ := by
          rw [lt_inv_comm₀ ht (Real.rpow_pos_of_pos (by linarith) _)]
          simpa using h4
        calc t < ((10 * u) ^ (4 : ℝ))⁻¹ := hinv
          _ = (10 * u) ^ (-4 : ℝ) := (Real.rpow_neg (by linarith) 4).symm
          _ = 2 * r := by dsimp only [r]; ring
      · intro hlt
        have h2r : 2 * r = (10 * u) ^ (-4 : ℝ) := by dsimp only [r]; ring
        rw [h2r] at hlt
        have h4 := Real.rpow_lt_rpow_of_neg ht hlt (show -(1 / 4 : ℝ) < 0 by norm_num)
        rw [← Real.rpow_mul (by linarith)] at h4
        norm_num at h4
        exact h4
    constructor
    · rintro ⟨hgt, ⟨h0, h1⟩⟩
      by_cases hhalf : ω < 1 / 2
      · left
        rw [ce1RV_of_lt hhalf,
          abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))] at hgt
        exact ⟨h0, by linarith [(hiff (2 * ω) (by linarith)).mp hgt]⟩
      · right
        push Not at hhalf
        rcases eq_or_lt_of_le hhalf with rfl | hgt_half
        · rw [ce1RV_of_eq_half, abs_zero] at hgt
          linarith
        · rw [ce1RV_of_gt hgt_half, abs_neg,
            abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))] at hgt
          exact ⟨by linarith [(hiff (2 * (1 - ω)) (by linarith)).mp hgt], h1⟩
    · rintro (⟨h0, hlt⟩ | ⟨hgt, h1⟩)
      · have hhalf : ω < 1 / 2 := by linarith
        refine ⟨?_, ⟨h0, by linarith⟩⟩
        rw [ce1RV_of_lt hhalf,
          abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))]
        exact (hiff (2 * ω) (by linarith)).mpr (by linarith)
      · have hgt_half : 1 / 2 < ω := by linarith
        refine ⟨?_, ⟨by linarith, h1⟩⟩
        rw [ce1RV_of_gt hgt_half, abs_neg,
          abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))]
        exact (hiff (2 * (1 - ω)) (by linarith)).mpr (by linarith)
  rw [tailProb_def, Measure.real, ceUnitProb_def,
    Measure.restrict_apply' measurableSet_Ioo, hset]
  have hdisj : Disjoint (Set.Ioo 0 r) (Set.Ioo (1 - r) 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    sub_zero, sub_sub_cancel, ENNReal.toReal_ofReal hr_pos.le]
  have h10 : (10 * u) ^ (-4 : ℝ) = (1 / 10000 : ℝ) * u ^ (-4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    norm_num
  calc r + r = 2 * r := by ring
    _ = (10 * u) ^ (-4 : ℝ) := by dsimp only [r]; ring
    _ = (1 / 10000 : ℝ) * u ^ (-4 : ℝ) := h10

private lemma hasMDT_ce1RV : HasMDT ceUnitProb ce1RV 3 (-2) ceWeight := by
  refine ⟨by norm_num, isSlowlyVarying_ceWeight, ceWeight_continuousOn,
    fun y hy ↦ ceWeight_pos hy, fun u hu ↦ ?_⟩
  rw [tailProb_ce1RV hu]
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hy1 : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  set y : ℝ := Real.log u
  have hypos : 0 < y := zero_lt_one.trans_le hy1
  have hyexp_pos : 0 < y + Real.exp 1 := add_pos hypos (Real.exp_pos 1)
  have hlog_le : Real.log (y + Real.exp 1) ≤ y + Real.exp 1 :=
    (Real.log_le_sub_one_of_pos hyexp_pos).trans (by linarith)
  have hexp_ge : y ^ 3 / 6 ≤ u := by
    have hsum := Real.sum_le_exp_of_nonneg hypos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have heu : Real.exp y = u := Real.exp_log hupos
    rw [heu] at hsum
    nlinarith [sq_nonneg y]
  have hpoly : (1 / 10000 : ℝ) * (y ^ 2 * Real.log (y + Real.exp 1)) ≤ u := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h1 : y ^ 2 * Real.log (y + Real.exp 1) ≤ y ^ 2 * (y + 3) :=
      mul_le_mul_of_nonneg_left (hlog_le.trans (by linarith)) (sq_nonneg y)
    have h2 : y ^ 2 * (y + 3) ≤ 4 * y ^ 3 := by nlinarith [sq_nonneg y]
    linarith
  have hden_pos : 0 < y ^ 2 * Real.log (y + Real.exp 1) :=
    mul_pos (sq_pos_of_pos hypos) (Real.log_pos (by linarith))
  have h1 : (1 / 10000 : ℝ) * u⁻¹ ≤ (y ^ 2 * Real.log (y + Real.exp 1))⁻¹ := by
    rw [← one_div (y ^ 2 * Real.log (y + Real.exp 1)), le_div_iff₀ hden_pos]
    calc (1 / 10000 : ℝ) * u⁻¹ * (y ^ 2 * Real.log (y + Real.exp 1))
        = (1 / 10000 : ℝ) * (y ^ 2 * Real.log (y + Real.exp 1)) * u⁻¹ := by ring
      _ ≤ u * u⁻¹ := mul_le_mul_of_nonneg_right hpoly (inv_nonneg.mpr hupos.le)
      _ = 1 := mul_inv_cancel₀ hupos.ne'
  have hu_pow : u ^ (-4 : ℝ) = u ^ (-3 : ℝ) * u⁻¹ := by
    rw [show (-4 : ℝ) = (-3 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hupos, Real.rpow_neg_one]
  have hy_pow : (y ^ 2 * Real.log (y + Real.exp 1))⁻¹ =
      (Real.log u) ^ (-2 : ℝ) * ceWeight (Real.log u) := by
    rw [mul_inv, ceWeight_apply, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hypos.le, Real.rpow_natCast]
  calc (1 / 10000 : ℝ) * u ^ (-4 : ℝ)
      = u ^ (-3 : ℝ) * ((1 / 10000 : ℝ) * u⁻¹) := by rw [hu_pow]; ring
    _ ≤ u ^ (-3 : ℝ) * (y ^ 2 * Real.log (y + Real.exp 1))⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hupos.le _)
    _ = u ^ (-3 : ℝ) * (Real.log u) ^ (-2 : ℝ) * ceWeight (Real.log u) := by
        rw [hy_pow]; ring

private lemma isWeaklyCentered_ce1RV : IsWeaklyCentered ceUnitProb ce1RV := by
  rw [isWeaklyCentered_real_iff]
  have hint_half : IntegrableOn (fun ω : ℝ ↦ (1 / 10 : ℝ) * (2 * ω) ^ (-(1 / 4 : ℝ)))
      (Set.Ioo 0 1) volume := by
    have h1 : IntervalIntegrable (fun ω : ℝ ↦ ω ^ (-(1 / 4 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
    have h2 : IntegrableOn (fun ω : ℝ ↦ (1 / 10 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) *
        ω ^ (-(1 / 4 : ℝ))) (Set.Ioo 0 1) volume :=
      h1.const_mul _
    refine h2.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [Real.mul_rpow (by norm_num) hω.1.le, mul_assoc]
  have hmp : MeasurePreserving (fun ω : ℝ ↦ 1 - ω) ceUnitProb ceUnitProb := by
    have hpre : (fun ω : ℝ ↦ 1 - ω) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp0 : MeasurePreserving (fun ω : ℝ ↦ 1 - ω)
        (volume.restrict ((fun ω : ℝ ↦ 1 - ω) ⁻¹' Set.Ioo (0 : ℝ) 1))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
        measurableSet_Ioo
    rw [hpre, ← ceUnitProb_def] at hmp0
    exact hmp0
  have hint_other : Integrable (fun ω : ℝ ↦ (1 / 10 : ℝ) * (2 * (1 - ω)) ^ (-(1 / 4 : ℝ)))
      ceUnitProb :=
    (hmp.integrable_comp_emb (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr hint_half
  have hint : Integrable ce1RV ceUnitProb := by
    refine (hint_half.add hint_other).mono' measurable_ce1RV.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun ω hω ↦ ?_
    rw [Real.norm_eq_abs, ce1RV]
    have ha_nn : 0 ≤ (1 / 10 : ℝ) * (2 * ω) ^ (-(1 / 4 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hω.1]) _)
    have hb_nn : 0 ≤ (1 / 10 : ℝ) * (2 * (1 - ω)) ^ (-(1 / 4 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hω.2]) _)
    split_ifs
    · rw [abs_of_nonneg ha_nn]
      exact le_add_of_nonneg_right hb_nn
    · rw [abs_neg, abs_of_nonneg hb_nn]
      exact le_add_of_nonneg_left ha_nn
    · rw [abs_zero]
      exact add_nonneg ha_nn hb_nn
  refine ⟨hint, integral_eq_zero_of_symm_Ioo fun ω _ ↦ ?_⟩
  by_cases hhalf : ω < 1 / 2
  · have h2 : 1 / 2 < 1 - ω := by linarith
    rw [ce1RV_of_lt hhalf, ce1RV_of_gt h2]
    ring_nf
  · push Not at hhalf
    rcases eq_or_lt_of_le hhalf with rfl | hgt
    · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ce1RV_of_eq_half, neg_zero]
    · have h1 : 1 - ω < 1 / 2 := by linarith
      rw [ce1RV_of_gt hgt, ce1RV_of_lt h1]
      ring_nf

private lemma ce1RV_moment_lower_bound {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p < 3) :
    (1 / 20000 : ℝ) ≤ ∫ ω, |ce1RV ω| ^ p ∂ceUnitProb := by
  have hp_pos : 0 < p := by linarith
  have hint_half : IntegrableOn (fun ω : ℝ ↦ ((1 / 10 : ℝ) * (2 * ω) ^ (-(1 / 4 : ℝ))) ^ p)
      (Set.Ioo 0 1) volume := by
    have h1 : IntervalIntegrable (fun ω : ℝ ↦ ω ^ (-(p / 4))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
    have h2 : IntegrableOn (fun ω : ℝ ↦ ((1 / 10 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ p *
        ω ^ (-(p / 4))) (Set.Ioo 0 1) volume := h1.const_mul _
    refine h2.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioo
    dsimp only
    have hpow2 : (2 * ω) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * ω ^ (-(1 / 4 : ℝ)) :=
      Real.mul_rpow zero_le_two hω.1.le
    rw [hpow2, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hω.1.le _),
      ← Real.rpow_mul hω.1.le]
    congr 2; ring
  have hmp : MeasurePreserving (fun ω : ℝ ↦ 1 - ω) ceUnitProb ceUnitProb := by
    have hpre : (fun ω : ℝ ↦ 1 - ω) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp0 : MeasurePreserving (fun ω : ℝ ↦ 1 - ω)
        (volume.restrict ((fun ω : ℝ ↦ 1 - ω) ⁻¹' Set.Ioo (0 : ℝ) 1))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
        measurableSet_Ioo
    rw [hpre, ← ceUnitProb_def] at hmp0
    exact hmp0
  have hint_other :=
    (hmp.integrable_comp_emb (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr hint_half
  have hint : Integrable (fun ω ↦ |ce1RV ω| ^ p) ceUnitProb := by
    refine (hint_half.add hint_other).mono'
      ((measurable_ce1RV.norm.pow_const p).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun ω hω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ce1RV]
    have ha_nn : 0 ≤ ((1 / 10 : ℝ) * (2 * ω) ^ (-(1 / 4 : ℝ))) ^ p :=
      Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hω.1]) _)) _
    have hb_nn : 0 ≤ ((1 / 10 : ℝ) * (2 * (1 - ω)) ^ (-(1 / 4 : ℝ))) ^ p :=
      Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hω.2]) _)) _
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hω.1]) _))]
      exact le_add_of_nonneg_right hb_nn
    · rw [abs_neg,
        abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hω.2]) _))]
      exact le_add_of_nonneg_left ha_nn
    · rw [abs_zero, Real.zero_rpow hp_pos.ne']
      exact add_nonneg ha_nn hb_nn
  have hset_int := setIntegral_le_integral hint
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (s := Set.Ioo (0 : ℝ) (1 / 20000))
  have hsub : Set.Ioo (0 : ℝ) (1 / 20000) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo_right (by norm_num)
  have hge1 : ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 20000), (1 : ℝ) ≤ |ce1RV ω| ^ p := by
    intro ω hω
    have hhalf : ω < 1 / 2 := by linarith [hω.2]
    rw [ce1RV_of_lt hhalf,
      abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hω.1]) _))]
    have h2ω_lt : 2 * ω ≤ (1 / 10 : ℝ) ^ (4 : ℝ) := by
      have : (1 / 10 : ℝ) ^ (4 : ℝ) = 1 / 10000 := by norm_num
      linarith [hω.2]
    have hpow := Real.rpow_le_rpow_of_nonpos (by linarith [hω.1]) h2ω_lt
      (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
    have hbase : 1 ≤ (1 / 10 : ℝ) * (2 * ω) ^ (-(1 / 4 : ℝ)) := by linarith
    exact Real.one_le_rpow hbase hp_pos.le
  have : IsProbabilityMeasure ceUnitProb := isProbabilityMeasure_ceUnitProb
  have hlow : (1 / 20000 : ℝ) ≤ ∫ ω in Set.Ioo (0 : ℝ) (1 / 20000), |ce1RV ω| ^ p ∂ceUnitProb := by
    calc (1 / 20000 : ℝ)
        = ∫ _ in Set.Ioo (0 : ℝ) (1 / 20000), (1 : ℝ) ∂ceUnitProb := by
          rw [setIntegral_const, Measure.real, ceUnitProb_def,
            Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
          norm_num
      _ ≤ ∫ ω in Set.Ioo (0 : ℝ) (1 / 20000), |ce1RV ω| ^ p ∂ceUnitProb :=
          setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_Ioo hge1
  exact hlow.trans hset_int

private lemma tendsto_thetaProfile_caseC :
    Tendsto (fun p ↦ thetaProfile 3 (-2) ceWeight p) (𝓝[<] 3) (𝓝 0) := by
  have hinv : Tendsto (fun p : ℝ ↦ 1 / (3 - p)) (𝓝[<] 3) atTop := by
    have hsub : Tendsto (fun p : ℝ ↦ 3 - p) (𝓝[<] 3) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp ↦ sub_pos.mpr hp⟩
      have hid : Tendsto (fun p : ℝ ↦ p) (𝓝[<] 3) (𝓝 3) := continuousWithinAt_id.tendsto
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).sub hid
    exact hsub.inv_tendsto_nhdsGT_zero.congr fun p ↦ (one_div (3 - p)).symm
  refine (tendsto_ceWeight_atTop.comp hinv).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  exact (thetaProfile_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1) ceWeight p).symm

private lemma regionalYoungFenchel_caseC_eq_top (y : ℝ) :
    regionalYoungFenchel 3 (fun p ↦ Real.log (thetaProfile 3 (-2) ceWeight p)) y = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  have hθ_pos : ∀ᶠ p : ℝ in 𝓝[<] 3, 0 < thetaProfile 3 (-2) ceWeight p := by
    filter_upwards [eventually_nhdsWithin_of_forall fun p (hp : p < 3) ↦ hp] with p hp
    rw [thetaProfile_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1)]
    exact ceWeight_pos (one_div_pos.mpr (sub_pos.mpr hp))
  have hθ_nhds : Tendsto (fun p ↦ thetaProfile 3 (-2) ceWeight p) (𝓝[<] 3) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_thetaProfile_caseC, hθ_pos⟩
  have hlog : Tendsto (fun p ↦ Real.log (thetaProfile 3 (-2) ceWeight p)) (𝓝[<] 3) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hθ_nhds
  have hobj : Tendsto (fun p : ℝ ↦ p * y - Real.log (thetaProfile 3 (-2) ceWeight p))
      (𝓝[<] 3) atTop := by
    have hid : Tendsto (fun p : ℝ ↦ p * y) (𝓝[<] 3) (𝓝 (3 * y)) :=
      (continuousWithinAt_id.tendsto : Tendsto (fun p : ℝ ↦ p) (𝓝[<] 3) (𝓝 3)).mul_const y
    simpa [sub_eq_add_neg] using hid.add_atTop (tendsto_neg_atBot_atTop.comp hlog)
  have hev : ∀ᶠ p : ℝ in 𝓝[<] 3, (2 : ℝ) ≤ p ∧ p < 3 ∧
      r < p * y - Real.log (thetaProfile 3 (-2) ceWeight p) := by
    have h2 : ∀ᶠ p : ℝ in 𝓝[<] 3, (2 : ℝ) < p :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [h2, eventually_nhdsWithin_of_forall fun p (hp : p < 3) ↦ hp,
      hobj.eventually (eventually_gt_atTop r)] with p hp2 hp3 hrp
    exact ⟨hp2.le, hp3, hrp⟩
  obtain ⟨p, hp2, hp3, hrp⟩ := hev.exists
  have hp3' : (p : EReal) < (3 : EReal) := by
    change (p : EReal) < ((3 : ℝ) : EReal)
    exact EReal.coe_lt_coe_iff.mpr hp3
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hrp)
    (le_regionalYoungFenchel (b := (3 : EReal))
      (ν := fun p ↦ Real.log (thetaProfile 3 (-2) ceWeight p)) (y := y) hp2 hp3')

/-- For $\beta = 3$, $\gamma = -2$, and $V(y) = (\ln(y + e))^{-1}$, we have
$\theta[-2]_{3, V}(p) \to 0$ as $p \to 3^-$ and $\tau^*(y) = +\infty$ for all $y \in \mathbb{R}$,
whereas an explicit centered $\mathrm{MDT}(3, -2, V)$ random variable $\xi$ on $(0, 1)$ has
$\mathbf{E}|\xi|^p \ge 1/20000$ for all $p \in [2, 3)$, so
$(p^{-1}\mathbf{E}|\xi|^p) / \theta[-2]_{3,V}(p) \to +\infty$ as $p \to 3^-$. -/
theorem counterexample_caseC_thetaProfile_and_theorem2_1 :
    let V : ℝ → ℝ := fun y ↦ (Real.log (y + Real.exp 1))⁻¹
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    IsProbabilityMeasure μ ∧
      Asymptotics.IsSlowlyVarying V ∧
      ContinuousOn V (Set.Ioi 0) ∧
      (∀ y > 0, 0 < V y) ∧
      Tendsto V atTop (𝓝 0) ∧
      Tendsto (fun p ↦ thetaProfile 3 (-2) V p) (𝓝[<] 3) (𝓝 0) ∧
      (∀ y : ℝ, regionalYoungFenchel 3 (fun p ↦ Real.log (thetaProfile 3 (-2) V p)) y = ⊤) ∧
      ∃ ξ : ℝ → ℝ, Measurable ξ ∧ IsWeaklyCentered μ ξ ∧
        HasMDT μ ξ 3 (-2) V ∧
        (∀ u ≥ Real.exp 1, 0 < tailProb μ ξ u) ∧
        (∃ c > 0, ∀ p ∈ Set.Ico (2 : ℝ) 3, c ≤ ∫ ω, |ξ ω| ^ p ∂μ) ∧
        Tendsto (fun p ↦ (p⁻¹ * ∫ ω, |ξ ω| ^ p ∂μ) / thetaProfile 3 (-2) V p)
          (𝓝[<] 3) atTop := by
  refine ⟨isProbabilityMeasure_ceUnitProb, isSlowlyVarying_ceWeight, ceWeight_continuousOn,
    fun y hy ↦ ceWeight_pos hy, tendsto_ceWeight_atTop, tendsto_thetaProfile_caseC,
    regionalYoungFenchel_caseC_eq_top, ce1RV, measurable_ce1RV, isWeaklyCentered_ce1RV,
    hasMDT_ce1RV, fun u hu ↦ ?_,
    ⟨1 / 20000, by norm_num, fun p hp ↦ ce1RV_moment_lower_bound hp.1 hp.2⟩, ?_⟩
  · change 0 < tailProb ceUnitProb ce1RV u
    rw [tailProb_ce1RV hu]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.exp_pos 1) hu) _)
  · have hθ_pos : ∀ᶠ p : ℝ in 𝓝[<] 3, 0 < thetaProfile 3 (-2) ceWeight p := by
      filter_upwards [eventually_nhdsWithin_of_forall fun p (hp : p < 3) ↦ hp] with p hp
      rw [thetaProfile_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1)]
      exact ceWeight_pos (one_div_pos.mpr (sub_pos.mpr hp))
    have hθ_nhds : Tendsto (fun p ↦ thetaProfile 3 (-2) ceWeight p) (𝓝[<] 3) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_thetaProfile_caseC, hθ_pos⟩
    have hinv : Tendsto (fun p ↦ (1 / 60000 : ℝ) * (thetaProfile 3 (-2) ceWeight p)⁻¹)
        (𝓝[<] 3) atTop :=
      Tendsto.const_mul_atTop (by norm_num) hθ_nhds.inv_tendsto_nhdsGT_zero
    refine tendsto_atTop_mono' (𝓝[<] 3) ?_ hinv
    have h2 : ∀ᶠ p : ℝ in 𝓝[<] 3, (2 : ℝ) < p :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [h2, eventually_nhdsWithin_of_forall fun p (hp : p < 3) ↦ hp, hθ_pos]
      with p hp2 hp3 hθp
    have hp_pos : 0 < p := by linarith
    have hmom := ce1RV_moment_lower_bound hp2.le hp3
    have hnum : (1 / 60000 : ℝ) ≤ p⁻¹ * ∫ ω, |ce1RV ω| ^ p ∂ceUnitProb := by
      have hp_inv : (1 / 3 : ℝ) ≤ p⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) hp_pos]; exact hp3.le
      calc (1 / 60000 : ℝ) = (1 / 3 : ℝ) * (1 / 20000 : ℝ) := by norm_num
        _ ≤ p⁻¹ * ∫ ω, |ce1RV ω| ^ p ∂ceUnitProb :=
            mul_le_mul hp_inv hmom (by norm_num) (inv_nonneg.mpr hp_pos.le)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hθp.le)

private noncomputable def ce2Tail (u : ℝ) : ℝ :=
  u ^ (-3 : ℝ) * (Real.log u)⁻¹ * ceWeight (Real.log u)

private lemma ce2Tail_pos {u : ℝ} (hu : Real.exp 1 ≤ u) : 0 < ce2Tail u := by
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog1 : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  have hlogpos : 0 < Real.log u := zero_lt_one.trans_le hlog1
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hupos _) (inv_pos.mpr hlogpos))
    (ceWeight_pos hlogpos)

private lemma ce2Tail_le_rpow {u : ℝ} (hu : Real.exp 1 ≤ u) : ce2Tail u ≤ u ^ (-3 : ℝ) := by
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog1 : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  have hlogpos : 0 < Real.log u := zero_lt_one.trans_le hlog1
  have hinv1 : (Real.log u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog1
  have hw1 : ceWeight (Real.log u) ≤ 1 := by
    rw [ceWeight_apply]
    refine inv_le_one_of_one_le₀ ?_
    have hlog2 : Real.log (Real.exp 1) ≤ Real.log (Real.log u + Real.exp 1) :=
      Real.log_le_log (Real.exp_pos 1) (by linarith)
    simpa [Real.log_exp] using hlog2
  calc ce2Tail u = u ^ (-3 : ℝ) * ((Real.log u)⁻¹ * ceWeight (Real.log u)) := by
        dsimp only [ce2Tail]; ring
    _ ≤ u ^ (-3 : ℝ) * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hinv1 hw1 (ceWeight_pos hlogpos).le zero_le_one)
          (Real.rpow_nonneg hupos.le _)
    _ = u ^ (-3 : ℝ) := by ring

private lemma ce2Tail_top_lt_one : ce2Tail (Real.exp 1) < 1 := by
  refine lt_of_le_of_lt (ce2Tail_le_rpow le_rfl) ?_
  exact Real.rpow_lt_one_of_one_lt_of_neg (Real.one_lt_exp_iff.mpr zero_lt_one) (by norm_num)

private lemma ce2Tail_continuousOn : ContinuousOn ce2Tail (Set.Ici (Real.exp 1)) := by
  have hpos : ∀ u ∈ Set.Ici (Real.exp 1), 0 < u :=
    fun u hu ↦ lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlogpos : ∀ u ∈ Set.Ici (Real.exp 1), 0 < Real.log u := fun u hu ↦ by
    have h1 : 1 ≤ Real.log u := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
    exact zero_lt_one.trans_le h1
  refine ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hpos u hu).ne').mul
    (ContinuousOn.inv₀ (Real.continuousOn_log.mono fun u hu ↦ (hpos u hu).ne')
      fun u hu ↦ (hlogpos u hu).ne')).mul ?_
  exact ceWeight_continuousOn.comp (Real.continuousOn_log.mono fun u hu ↦ (hpos u hu).ne')
    fun u hu ↦ hlogpos u hu

private lemma ce2Tail_strictAntiOn : StrictAntiOn ce2Tail (Set.Ici (Real.exp 1)) := by
  intro u hu v hv huv
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hvpos : 0 < v := lt_trans hupos huv
  have hlogu1 : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  have hlogupos : 0 < Real.log u := zero_lt_one.trans_le hlogu1
  have hloglt : Real.log u < Real.log v := Real.log_lt_log hupos huv
  have hlogvpos : 0 < Real.log v := lt_trans hlogupos hloglt
  have h1 : v ^ (-3 : ℝ) < u ^ (-3 : ℝ) := Real.rpow_lt_rpow_of_neg hupos huv (by norm_num)
  have h2 : (Real.log v)⁻¹ < (Real.log u)⁻¹ := inv_strictAnti₀ hlogupos hloglt
  have h3 : ceWeight (Real.log v) < ceWeight (Real.log u) := by
    rw [ceWeight_apply, ceWeight_apply]
    exact inv_strictAnti₀ (Real.log_pos (by linarith [Real.exp_pos 1]))
      (Real.log_lt_log (by linarith [Real.exp_pos 1]) (by linarith))
  have h12 : v ^ (-3 : ℝ) * (Real.log v)⁻¹ < u ^ (-3 : ℝ) * (Real.log u)⁻¹ :=
    mul_lt_mul'' h1 h2 (Real.rpow_nonneg hvpos.le _) (inv_nonneg.mpr hlogvpos.le)
  exact mul_lt_mul'' h12 h3 (mul_nonneg (Real.rpow_nonneg hvpos.le _)
    (inv_nonneg.mpr hlogvpos.le)) (ceWeight_pos hlogvpos).le

private lemma tendsto_ce2Tail_atTop : Tendsto ce2Tail atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ u ^ (-3 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with u hu using (ce2Tail_pos hu).le
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with u hu using ce2Tail_le_rpow hu

private lemma tendsto_thetaProfile_caseB :
    Tendsto (fun p ↦ thetaProfile 3 (-1) ceWeight p) (𝓝[<] 3) (𝓝 1) := by
  have hsub : Tendsto (fun p : ℝ ↦ 3 - p) (𝓝[<] 3) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp ↦ sub_pos.mpr hp⟩
    have hid : Tendsto (fun p : ℝ ↦ p) (𝓝[<] 3) (𝓝 3) := continuousWithinAt_id.tendsto
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).sub hid
  have hinv : Tendsto (fun p : ℝ ↦ 1 / (3 - p)) (𝓝[<] 3) atTop :=
    hsub.inv_tendsto_nhdsGT_zero.congr fun p ↦ (one_div (3 - p)).symm
  have hlog_ratio :
      Tendsto (fun t : ℝ ↦ Real.log t / Real.log (t + Real.exp 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.log (t + Real.exp 1) / Real.log t) atTop (𝓝 1) := by
      have h2 : Tendsto (fun t : ℝ ↦ 1 + Real.log (1 + Real.exp 1 / t) / Real.log t)
          atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        exact ((Real.continuousAt_log (by norm_num)).tendsto.comp
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))).div_atTop
          Real.tendsto_log_atTop
      rw [add_zero] at h2
      refine h2.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have heq : 1 + Real.exp 1 / t = (t + Real.exp 1) / t := by field_simp [ht0.ne']
      rw [heq, Real.log_div (by positivity) ht0.ne', sub_div,
        div_self (Real.log_pos ht).ne']
      ring
    have h1_inv : Tendsto (fun t : ℝ ↦ (Real.log (t + Real.exp 1) / Real.log t)⁻¹)
        atTop (𝓝 1) := by
      simpa using h1.inv₀ one_ne_zero
    refine h1_inv.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    rw [inv_div]
  refine (hlog_ratio.comp hinv).congr' ?_
  have hgt2 : ∀ᶠ p : ℝ in 𝓝[<] 3, (2 : ℝ) < p :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hgt2, eventually_nhdsWithin_of_forall fun p (hp : p < 3) ↦ hp] with p hp2 hp3
  dsimp only [Function.comp_apply]
  rw [thetaProfile_of_eq_neg_one, ceWeight_apply]
  have hbp_pos : 0 < 3 - p := sub_pos.mpr hp3
  have hbp_lt1 : 3 - p < 1 := by linarith
  have habs : |Real.log (3 - p)| = Real.log (1 / (3 - p)) := by
    rw [abs_of_neg (Real.log_neg hbp_pos hbp_lt1), one_div, Real.log_inv]
  rw [habs, div_eq_mul_inv]

private lemma caseB_subinterval_integral_ge (k : ℕ) (hk : 1 ≤ k) :
    (1 - Real.exp (-1)) * ((k : ℝ) + 2)⁻¹ ≤
      ∫ u in Set.Ioo (Real.exp (Real.exp k)) (Real.exp (Real.exp (k + 1))),
        u⁻¹ * (Real.log u)⁻¹ * ceWeight (Real.log u) := by
  set a : ℝ := Real.exp (Real.exp k)
  set b : ℝ := Real.exp (Real.exp (k + 1))
  have ha_pos : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ k))
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexpk_gt1 : 1 < Real.exp k := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have ha_gt1 : 1 < a := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
  have hpt : ∀ u ∈ Set.Ioo a b,
      (Real.exp (k + 1) * ((k : ℝ) + 2))⁻¹ * u⁻¹ ≤
        u⁻¹ * (Real.log u)⁻¹ * ceWeight (Real.log u) := by
    intro u hu
    have hupos : 0 < u := lt_trans ha_pos hu.1
    have hlogu_gt1 : 1 < Real.log u := by
      have h1 : Real.log a < Real.log u := Real.log_lt_log ha_pos hu.1
      rw [Real.log_exp] at h1
      linarith
    have hlogu_le : Real.log u ≤ Real.exp (k + 1) := by
      have h1 : Real.log u ≤ Real.log b := Real.log_le_log hupos hu.2.le
      rwa [Real.log_exp] at h1
    have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1_lt_sum : 1 < Real.log u + Real.exp 1 := by linarith [Real.exp_pos 1]
    have hlog2_le : Real.log (Real.log u + Real.exp 1) ≤ (k : ℝ) + 2 := by
      have he_le : Real.exp 1 ≤ Real.exp (k + 1) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsum_le : Real.log u + Real.exp 1 ≤ Real.exp (k + 2) := by
        have h2le : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        calc Real.log u + Real.exp 1 ≤ Real.exp (k + 1) + Real.exp (k + 1) := by linarith
          _ = 2 * Real.exp (k + 1) := by ring
          _ ≤ Real.exp 1 * Real.exp (k + 1) :=
              mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
          _ = Real.exp (k + 2) := by rw [← Real.exp_add]; congr 1; ring
      calc Real.log (Real.log u + Real.exp 1) ≤ Real.log (Real.exp (k + 2)) :=
            Real.log_le_log (by linarith) hsum_le
        _ = (k : ℝ) + 2 := Real.log_exp _
    have hprod_le : Real.log u * Real.log (Real.log u + Real.exp 1) ≤
        Real.exp (k + 1) * ((k : ℝ) + 2) :=
      mul_le_mul hlogu_le hlog2_le (Real.log_pos h1_lt_sum).le (Real.exp_pos _).le
    have hinv_ge : (Real.exp (k + 1) * ((k : ℝ) + 2))⁻¹ ≤
        (Real.log u)⁻¹ * ceWeight (Real.log u) := by
      rw [ceWeight_apply, ← mul_inv]
      exact inv_anti₀ (mul_pos (by linarith) (Real.log_pos h1_lt_sum)) hprod_le
    calc (Real.exp (k + 1) * ((k : ℝ) + 2))⁻¹ * u⁻¹
        = u⁻¹ * (Real.exp (k + 1) * ((k : ℝ) + 2))⁻¹ := mul_comm _ _
      _ ≤ u⁻¹ * ((Real.log u)⁻¹ * ceWeight (Real.log u)) :=
          mul_le_mul_of_nonneg_left hinv_ge (inv_nonneg.mpr hupos.le)
      _ = u⁻¹ * (Real.log u)⁻¹ * ceWeight (Real.log u) := by ring
  have hint_inv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume a b :=
    intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
      rcases Set.mem_uIcc.mp hx with h | h <;> linarith) continuousOn_id
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ u⁻¹ * (Real.log u)⁻¹ * ceWeight (Real.log u))
      (Set.Ioo a b) volume := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹ * (Real.log u)⁻¹ * ceWeight (Real.log u))
        (Set.Icc a b) := by
      have hu_ne : ∀ u ∈ Set.Icc a b, u ≠ 0 := fun u hu ↦ (lt_of_lt_of_le ha_pos hu.1).ne'
      have hlog_gt1 : ∀ u ∈ Set.Icc a b, 1 < Real.log u := fun u hu ↦ by
        have h1 : Real.log a ≤ Real.log u := Real.log_le_log ha_pos hu.1
        rw [Real.log_exp] at h1; linarith
      refine ((continuousOn_id.inv₀ hu_ne).mul
        ((Real.continuousOn_log.mono hu_ne).inv₀ fun u hu ↦
          (zero_lt_one.trans (hlog_gt1 u hu)).ne')).mul ?_
      exact ceWeight_continuousOn.comp (Real.continuousOn_log.mono hu_ne)
        fun u hu ↦ zero_lt_one.trans (hlog_gt1 u hu)
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hmono := setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint_inv |>.const_mul _)
    hint_rhs measurableSet_Ioo hpt
  rw [MeasureTheory.integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha_pos (lt_of_lt_of_le ha_pos hab)] at hmono
  have hlog_ba : Real.log (b / a) = (Real.exp 1 - 1) * Real.exp k := by
    dsimp only [a, b]
    rw [← Real.exp_sub, Real.log_exp, add_comm (k : ℝ) 1, Real.exp_add]
    ring
  rw [hlog_ba] at hmono
  have hident : (Real.exp (k + 1) * ((k : ℝ) + 2))⁻¹ * ((Real.exp 1 - 1) * Real.exp k) =
      (1 - Real.exp (-1)) * ((k : ℝ) + 2)⁻¹ := by
    have hexp_split : Real.exp (k + 1) = Real.exp 1 * Real.exp k := by
      rw [add_comm (k : ℝ) 1, Real.exp_add]
    rw [hexp_split, mul_inv, mul_inv, Real.exp_neg]
    field_simp [(Real.exp_pos (k : ℝ)).ne', (Real.exp_pos (1 : ℝ)).ne']
  rwa [hident] at hmono

private lemma harmonic_tail_unbounded (B : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ B < (1 - Real.exp (-1)) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + 2)⁻¹ := by
  have hc : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hshift : ∀ M : ℕ, ∑ j ∈ Finset.range (M + 2), 1 / ((j : ℝ) + 1) =
      1 + 1 / 2 + ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) + 2)⁻¹ := by
    intro M
    induction M with
    | zero => simp [Finset.sum_range_succ]; norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, ih,
        show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) from by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      push_cast; ring
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hdiv : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) + 2)⁻¹) atTop atTop := by
    have hsub := (hharm.comp (tendsto_add_atTop_nat 2)).atTop_add
      (tendsto_const_nhds (x := -(1 + 1 / 2 : ℝ)))
    refine hsub.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    linarith [hshift M]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Tendsto.const_mul_atTop hc hdiv).eventually (eventually_gt_atTop B))
  refine ⟨max N 1, le_max_right N 1, hN _ (le_max_left N 1)⟩

/-- For $\beta = 3$, $\gamma = -1$, and $V(y) = (\ln(y + e))^{-1}$, the raw profile
$\theta[-1]_{3, V}(p) = |\ln(3 - p)| V((3 - p)^{-1})$ converges to $1$ as $p \to 3^-$,
whereas for an explicit centered $\mathrm{MDT}(3, -1, V)$ random variable $\xi$ on $(0, 1)$
with $T[\xi](u) = u^{-3}(\ln u)^{-1}V(\ln u)$ for $u \ge e$, we have
$p^{-1}\mathbf{E}|\xi|^p \to +\infty$ as $p \to 3^-$. -/
theorem counterexample_caseB_thetaProfile :
    let V : ℝ → ℝ := fun y ↦ (Real.log (y + Real.exp 1))⁻¹
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    Tendsto (fun p ↦ thetaProfile 3 (-1) V p) (𝓝[<] 3) (𝓝 1) ∧
      ∃ ξ : ℝ → ℝ, Measurable ξ ∧ IsWeaklyCentered μ ξ ∧
        HasMDT μ ξ 3 (-1) V ∧
        (∃ c₀ > 0, ∀ u ≥ Real.exp 1,
          c₀ * u ^ (-3 : ℝ) * (Real.log u)⁻¹ * V (Real.log u) ≤ tailProb μ ξ u) ∧
        Tendsto (fun p ↦ p⁻¹ * ∫ ω, |ξ ω| ^ p ∂μ) (𝓝[<] 3) atTop := by
  let ξ := symmQuantileRV ce2Tail
  refine ⟨tendsto_thetaProfile_caseB, ξ,
    measurable_symmQuantileRV ce2Tail_continuousOn ce2Tail_strictAntiOn
      (fun _ hu ↦ ce2Tail_pos hu) tendsto_ce2Tail_atTop,
    isWeaklyCentered_symmQuantileRV_of_le_rpow ce2Tail_continuousOn ce2Tail_strictAntiOn
      (fun _ hu ↦ ce2Tail_pos hu) ce2Tail_top_lt_one tendsto_ce2Tail_atTop
      (fun _ hu ↦ ce2Tail_le_rpow hu),
    ⟨by norm_num, isSlowlyVarying_ceWeight, ceWeight_continuousOn,
      fun y hy ↦ ceWeight_pos hy, fun u hu ↦ by
        change tailProb ceUnitProb (symmQuantileRV ce2Tail) u ≤ _
        rw [tailProb_symmQuantileRV ce2Tail_continuousOn ce2Tail_strictAntiOn
          (fun _ hu' ↦ ce2Tail_pos hu') ce2Tail_top_lt_one tendsto_ce2Tail_atTop hu]
        simp only [ce2Tail, ceWeight_apply, Real.rpow_neg_one]
        exact le_rfl⟩,
    ⟨1, zero_lt_one, fun u hu ↦ by
      change _ ≤ tailProb ceUnitProb (symmQuantileRV ce2Tail) u
      rw [one_mul, tailProb_symmQuantileRV ce2Tail_continuousOn ce2Tail_strictAntiOn
        (fun _ hu' ↦ ce2Tail_pos hu') ce2Tail_top_lt_one tendsto_ce2Tail_atTop hu]
      simp only [ce2Tail, ceWeight_apply]
      exact le_rfl⟩,
    ?_⟩
  rw [tendsto_atTop]
  intro B
  obtain ⟨N, hN1, hNB⟩ := harmonic_tail_unbounded B
  set M : ℝ := Real.exp (Real.exp (N + 1 : ℕ))
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have heM : Real.exp 1 < M := by
    dsimp only [M]
    rw [Real.exp_lt_exp]
    have hN2 : (2 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hN1
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  let g : ℝ → ℝ → ℝ := fun p u ↦ u ^ (p - 1) * ce2Tail u
  let gLim : ℝ → ℝ := fun u ↦ u⁻¹ * (Real.log u)⁻¹ * ceWeight (Real.log u)
  have hgLim_int : IntegrableOn gLim (Set.Ioo (Real.exp 1) M) volume := by
    have hcont : ContinuousOn gLim (Set.Icc (Real.exp 1) M) := by
      have hu_ne : ∀ u ∈ Set.Icc (Real.exp 1) M, u ≠ 0 :=
        fun u hu ↦ (lt_of_lt_of_le (Real.exp_pos 1) hu.1).ne'
      have hlog_pos : ∀ u ∈ Set.Icc (Real.exp 1) M, 0 < Real.log u := fun u hu ↦ by
        have h1 : 1 ≤ Real.log u := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu.1
        exact zero_lt_one.trans_le h1
      refine ((continuousOn_id.inv₀ hu_ne).mul
        ((Real.continuousOn_log.mono hu_ne).inv₀ fun u hu ↦ (hlog_pos u hu).ne')).mul ?_
      exact ceWeight_continuousOn.comp (Real.continuousOn_log.mono hu_ne) hlog_pos
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hdom : Tendsto (fun p : ℝ ↦ ∫ u in Set.Ioo (Real.exp 1) M, g p u)
      (𝓝[<] 3) (𝓝 (∫ u in Set.Ioo (Real.exp 1) M, gLim u)) := by
    refine tendsto_integral_filter_of_dominated_convergence gLim ?_ ?_ hgLim_int ?_
    · filter_upwards [eventually_nhdsWithin_of_forall fun p (hp : p < 3) ↦ hp] with p _
      have hcont : ContinuousOn (g p) (Set.Icc (Real.exp 1) M) :=
        (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Set.Icc (Real.exp 1) M) ↦
          Or.inl (lt_of_lt_of_le (Real.exp_pos 1) hu.1).ne').mul
          (ce2Tail_continuousOn.mono Set.Icc_subset_Ici_self)
      exact (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).aestronglyMeasurable
    · filter_upwards [eventually_nhdsWithin_of_forall fun p (hp : p < 3) ↦ hp] with p hp
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      have hupos : 0 < u := lt_trans (Real.exp_pos 1) hu.1
      have hu1 : 1 < u := lt_trans he hu.1
      have htail_nn : 0 ≤ ce2Tail u := (ce2Tail_pos hu.1.le).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hupos.le _) htail_nn)]
      have hrpow : u ^ (p - 1) ≤ u ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
      calc u ^ (p - 1) * ce2Tail u
          ≤ u ^ (2 : ℝ) * ce2Tail u := mul_le_mul_of_nonneg_right hrpow htail_nn
        _ = gLim u := by
            dsimp only [gLim, ce2Tail]
            rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hupos,
              show (2 : ℝ) + -3 = -1 by norm_num, Real.rpow_neg_one]
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      have hupos : 0 < u := lt_trans (Real.exp_pos 1) hu.1
      have ht1 : Tendsto (fun p : ℝ ↦ u ^ (p - 1) * ce2Tail u) (𝓝[<] 3)
          (𝓝 (u ^ ((3 : ℝ) - 1) * ce2Tail u)) :=
        ((Real.continuousAt_const_rpow hupos.ne').tendsto.comp
          ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds)).mul tendsto_const_nhds
      have hlim_eq : u ^ ((3 : ℝ) - 1) * ce2Tail u = gLim u := by
        dsimp only [gLim, ce2Tail]
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hupos,
          show (3 : ℝ) - 1 + -3 = -1 by norm_num, Real.rpow_neg_one]
      exact hlim_eq ▸ ht1
  have hlim_gt : B < ∫ u in Set.Ioo (Real.exp 1) M, gLim u := by
    have hsum_le : ∑ k ∈ Finset.Icc 1 N, (1 - Real.exp (-1)) * ((k : ℝ) + 2)⁻¹ ≤
        ∫ u in Set.Ioo (Real.exp 1) M, gLim u := by
      have hsub_le : ∑ k ∈ Finset.Icc 1 N,
          ∫ u in Set.Ioo (Real.exp (Real.exp k)) (Real.exp (Real.exp (k + 1))), gLim u ≤
          ∫ u in Set.Ioo (Real.exp 1) M, gLim u := by
        have hdisj : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint
            (fun k ↦ Set.Ioo (Real.exp (Real.exp k)) (Real.exp (Real.exp (k + 1)))) := by
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [Set.disjoint_left]; intro x hxi hxj
            have hle : Real.exp (Real.exp (i + 1)) ≤ Real.exp (Real.exp j) :=
              Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast hlt))
            linarith [hxi.2, hxj.1]
          · rw [Set.disjoint_left]; intro x hxi hxj
            have hle : Real.exp (Real.exp (j + 1)) ≤ Real.exp (Real.exp i) :=
              Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast hgt))
            linarith [hxj.2, hxi.1]
        rw [← integral_biUnion_finset (Finset.Icc 1 N)
          (fun _ _ ↦ measurableSet_Ioo) hdisj
          (fun k hk_mem ↦ hgLim_int.mono_set (by
            intro u hu
            simp only [Set.mem_Ioo] at hu ⊢
            refine ⟨lt_of_le_of_lt ?_ hu.1, lt_of_lt_of_le hu.2 ?_⟩
            · exact Real.exp_le_exp.mpr (by
                rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (Nat.cast_nonneg k))
            · dsimp only [M]
              exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
                (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hk_mem).2))))]
        refine setIntegral_mono_set hgLim_int
          (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
          (Eventually.of_forall fun u hu ↦ by
            simp only [Set.mem_iUnion, exists_prop] at hu
            obtain ⟨k, hk, huk⟩ := hu
            simp only [Finset.mem_Icc] at hk
            refine ⟨lt_of_le_of_lt ?_ huk.1, lt_of_lt_of_le huk.2 ?_⟩
            · exact Real.exp_le_exp.mpr (by
                rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (Nat.cast_nonneg k))
            · dsimp only [M]
              exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
                (by exact_mod_cast Nat.succ_le_succ hk.2)))
        have hupos : 0 < u := lt_trans (Real.exp_pos 1) hu.1
        have hlogpos : 0 < Real.log u := by
          have h2 : 1 ≤ Real.log u := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu.1.le
          exact zero_lt_one.trans_le h2
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hupos.le) (inv_nonneg.mpr hlogpos.le))
          (ceWeight_pos hlogpos).le
      exact (Finset.sum_le_sum fun k hk ↦
        caseB_subinterval_integral_ge k (Finset.mem_Icc.mp hk).1).trans hsub_le
    linarith [Finset.mul_sum (Finset.Icc 1 N) (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) (1 - Real.exp (-1))]
  have h2 : ∀ᶠ p : ℝ in 𝓝[<] 3, (2 : ℝ) < p :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [h2, eventually_nhdsWithin_of_forall fun p (hp : p < 3) ↦ hp,
    hdom.eventually (lt_mem_nhds hlim_gt)] with p hp2 hp3 hdom_p
  have hp_pos : 0 < p := by linarith
  have hmemLp := memLp_symmQuantileRV_of_le_rpow ce2Tail_continuousOn ce2Tail_strictAntiOn
    (fun _ hu ↦ ce2Tail_pos hu) ce2Tail_top_lt_one tendsto_ce2Tail_atTop
    (fun _ hu ↦ ce2Tail_le_rpow hu) (by linarith) hp3
  have hint_p : Integrable (fun ω ↦ |ξ ω| ^ p) ceUnitProb := by
    have h1 := hmemLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using h1
  have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul
    (μ := ceUnitProb) (f := fun ω ↦ |ξ ω|)
    (ae_of_all _ fun _ ↦ abs_nonneg _) hmemLp.aestronglyMeasurable.norm.aemeasurable hp_pos
  have heq_lint : ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂ceUnitProb =
      ENNReal.ofReal (∫ ω, |ξ ω| ^ p ∂ceUnitProb) :=
    (ofReal_integral_eq_lintegral_ofReal hint_p
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  have hge_Ioo : ENNReal.ofReal (∫ u in Set.Ioo (Real.exp 1) M, g p u) ≤
      ENNReal.ofReal (p⁻¹ * ∫ ω, |ξ ω| ^ p ∂ceUnitProb) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le), ← heq_lint, hlc, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne',
      ENNReal.ofReal_one, one_mul]
    have hg_int : IntegrableOn (g p) (Set.Ioo (Real.exp 1) M) volume := by
      have hcont : ContinuousOn (g p) (Set.Icc (Real.exp 1) M) :=
        (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Set.Icc (Real.exp 1) M) ↦
          Or.inl (lt_of_lt_of_le (Real.exp_pos 1) hu.1).ne').mul
          (ce2Tail_continuousOn.mono Set.Icc_subset_Ici_self)
      exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_restrict_of_forall_mem measurableSet_Ioo
      fun u hu ↦ mul_nonneg (Real.rpow_nonneg (lt_trans (Real.exp_pos 1) hu.1).le _)
        (ce2Tail_pos hu.1.le).le)]
    calc ∫⁻ u in Set.Ioo (Real.exp 1) M, ENNReal.ofReal (g p u)
        ≤ ∫⁻ t in Set.Ioo (Real.exp 1) M,
            ceUnitProb {a | t < |ξ a|} * ENNReal.ofReal (t ^ (p - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioo
            fun u (hu : u ∈ Set.Ioo (Real.exp 1) M) ↦ ?_
          have htp := tailProb_symmQuantileRV ce2Tail_continuousOn ce2Tail_strictAntiOn
            (fun _ hu' ↦ ce2Tail_pos hu') ce2Tail_top_lt_one tendsto_ce2Tail_atTop hu.1.le
          rw [tailProb_def, Measure.real] at htp
          have : IsProbabilityMeasure ceUnitProb := isProbabilityMeasure_ceUnitProb
          have hfin : ceUnitProb {ω | u < ‖ξ ω‖} ≠ ⊤ := measure_ne_top _ _
          have hmeas_eq : ceUnitProb {ω | u < |ξ ω|} = ENNReal.ofReal (ce2Tail u) := by
            have h1 := ENNReal.ofReal_toReal hfin
            rw [htp] at h1
            simpa only [Real.norm_eq_abs] using h1.symm
          rw [hmeas_eq, ← ENNReal.ofReal_mul (ce2Tail_pos hu.1.le).le]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [g]; rw [mul_comm])
      _ ≤ ∫⁻ t in Set.Ioi 0,
            ceUnitProb {a | t < |ξ a|} * ENNReal.ofReal (t ^ (p - 1)) :=
          lintegral_mono_set
            (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (Real.exp_pos 1).le))
  have hreal_ge : ∫ u in Set.Ioo (Real.exp 1) M, g p u ≤ p⁻¹ * ∫ ω, |ξ ω| ^ p ∂ceUnitProb :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (inv_nonneg.mpr hp_pos.le)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))).mp hge_Ioo
  rw [ceUnitProb_def] at hreal_ge
  linarith

end CaseCAndCaseB

end Papers.arxiv_2110_03429
