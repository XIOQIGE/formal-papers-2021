module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Papers.arxiv_2104_06112.CircularCauchy
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2104_06112.BenchmarkGenerators
import Papers.arxiv_2104_06112.OneStepTail

/-!
# Theorem 5.2: Exact Bahadur Efficiency for the Circular Cauchy Distribution

This module completes the proof of Theorem 5.2 (`\label{Bahadur-cc}`, exact Bahadur optimality
`= -1` and `≤ -1`) of Section 5 and Section 6.4 in `arXiv:2104.06112v2` under standard Lean axioms
(Theorem 5.3 is proved in `CircularCauchyVariance`):

* **Circular Bahadur–Gupta–Zabell lower bound**: Proves the KL-change-of-measure lower bound
  `> -1 - η` for consistent circular estimators on `openUnitDisc` via
  `InformationTheory.binaryKL_measureReal_le_klDiv` and `klDiv_circularCauchyMeasure`, applied to
  both `circularOneStepEstimator` (`W_n`) and `clampedCircularOneStep` (`Ŵ_n`).
* **Theorem 5.2 (`\label{Bahadur-cc}`, Section 5 & Section 6.4)**: Combines the lower bound with
  `eventually_circular_bahadur_ratio_lt` (`CircularCauchy.lean`) to prove convergence of both
  `liminf_{n → ∞}` and `limsup_{n → ∞}` to `-1` (hence `limsup_{ε → 0⁺} limsup_{n → ∞} ≤ -1`
  and `= -1`) in both `Real.log` and `EReal` formulations, for **both** `circularOneStepEstimator`
  (`W_n`) and `clampedCircularOneStep` (`Ŵ_n`), plus unconditional specializations to
  `shiftedLogGen`, `cayleyGen`, and `shiftedInvGen`.

## Main declarations

* `Papers.«arxiv-2104.06112».tendsto_liminf_and_limsup_circularOneStepEstimator_bahadur`
* `Papers.«arxiv-2104.06112».tendsto_liminf_and_limsup_clampedCircularOneStep_bahadur`
* `Papers.«arxiv-2104.06112».bahadur_upper_bound_circularOneStepEstimator`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_circularOneStepEstimator`
* `Papers.«arxiv-2104.06112».bahadur_upper_bound_clampedCircularOneStep`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_clampedCircularOneStep`
* `Papers.«arxiv-2104.06112».limsup_limsup_circularOneStepEstimator_bahadur_ereal_le`
* `Papers.«arxiv-2104.06112».limsup_limsup_clampedCircularOneStep_bahadur_ereal_le`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_circularOneStepEstimator_shiftedLogGen`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_clampedCircularOneStep_shiftedLogGen`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_circularOneStepEstimator_cayleyGen`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_clampedCircularOneStep_cayleyGen`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_circularOneStepEstimator_shiftedInvGen`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_clampedCircularOneStep_shiftedInvGen`

## Source correspondence

* Section 5 (`2-LDP-GM-revision.tex`, lines 432–449): Theorem 5.2 (`\label{Bahadur-cc}`).
* Section 6.4 (`2-LDP-GM-revision.tex`, lines 907–925): proof of Theorem 5.2.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

private noncomputable def uhpClamp (z : ℂ) : ℂ :=
  (TauCeti.closedUpperHalfPlaneModel.symm z : ℂ)

private theorem continuous_uhpClamp : Continuous uhpClamp := by
  rw [show uhpClamp = fun z : ℂ ↦ (z.re : ℂ) + ((max z.im 0 : ℝ) : ℂ) * Complex.I from
    funext TauCeti.closedUpperHalfPlaneModel_symm_apply]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp ((Complex.continuous_im).max continuous_const)).mul
      continuous_const)

private theorem circular_bgz_lower_eventually (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc)
    {T : (n : ℕ) → (Fin n → ℝ) → ℂ} (hT_meas : ∀ n, Measurable (T n))
    (hT_cons : ∀ w' : ℂ, ∀ hw' : w' ∈ openUnitDisc, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ cauchyUHP (mobiusFromDiscUHP α hw')).real
          {x | δ < ‖T n x - w'‖}) atTop (𝓝 0))
    (hT_pos : ∀ {ε : ℝ}, 0 < ε → ε < 1 - ‖w‖ → ∀ {n : ℕ}, 1 ≤ n →
      0 < (Measure.pi fun _ : Fin n ↦ cauchyUHP (mobiusFromDiscUHP α hw)).real
        {x | ε < ‖T n x - w‖})
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      -1 - η < Real.log ((Measure.pi fun _ : Fin n ↦ cauchyUHP (mobiusFromDiscUHP α hw)).real
          {x | ε < ‖T n x - w‖}) / ((n : ℝ) * circularBahadurSlopeReal ε w) := by
  let θ : ℍ := mobiusFromDiscUHP α hw
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - ‖w‖))]
    with ε (hε_pos : 0 < ε) hε_lt
  rw [mem_Iio] at hε_lt
  have hε_lt_1pw : ε < 1 + ‖w‖ := by linarith [norm_nonneg w]
  let b : ℝ := circularBahadurSlopeReal ε w
  have hb_eq : b = Real.log (1 + ε ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2))) :=
    circularBahadurSlopeReal_eq hw ⟨hε_pos, hε_lt_1pw⟩
  have hb_pos : 0 < b := by
    rw [hb_eq]
    have hden2 : 0 < 1 - (‖w‖ - ε) ^ 2 := by
      nlinarith [norm_nonneg w, hε_pos, hε_lt, hε_lt_1pw]
    exact Real.log_pos (lt_add_of_pos_right 1 (div_pos (sq_pos_of_pos hε_pos) (mul_pos h1w hden2)))
  let g : ℝ → ℝ := fun δ ↦
    Real.log (1 + (ε + δ) ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - (ε + δ)) ^ 2)))
  have hg_cont : ContinuousAt g 0 := by
    dsimp [g]
    have hden0 : (1 - ‖w‖ ^ 2) * (1 - (‖w‖ - (ε + 0)) ^ 2) ≠ 0 := by
      rw [add_zero]
      have hden2 : 0 < 1 - (‖w‖ - ε) ^ 2 := by nlinarith [norm_nonneg w, hε_pos, hε_lt, hε_lt_1pw]
      exact (mul_pos h1w hden2).ne'
    have harg0 : 1 + (ε + 0) ^ 2 / ((1 - ‖w‖ ^ 2) * (1 - (‖w‖ - (ε + 0)) ^ 2)) ≠ 0 := by
      rw [add_zero]
      have hden2 : 0 < 1 - (‖w‖ - ε) ^ 2 := by nlinarith [norm_nonneg w, hε_pos, hε_lt, hε_lt_1pw]
      positivity
    refine ContinuousAt.log ?_ harg0
    refine continuousAt_const.add (ContinuousAt.div ?_ ?_ hden0)
    · exact (continuousAt_const.add continuousAt_id).pow 2
    · exact continuousAt_const.mul
        (continuousAt_const.sub
          ((continuousAt_const.sub (continuousAt_const.add continuousAt_id)).pow 2))
  have hg0 : g 0 = b := by dsimp [g]; rw [add_zero, ← hb_eq]
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 b) := by
    rw [← hg0]; exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_g := hg_tend.eventually (gt_mem_nhds (by nlinarith [hb_pos, hη] : b < (1 + η / 2) * b))
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 - ‖w‖ - ε :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith)))
  obtain ⟨δ, hg_lt, hδ_pos, hδ_lt⟩ := (hev_g.and hev_δ).exists
  let u : ℂ := if w = 0 then 1 else w / (‖w‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; split_ifs with hw0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw0)]
  have hu_mul : (‖w‖ : ℂ) * u = w := by
    dsimp [u]; split_ifs with hw0
    · simp [hw0]
    · exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
  let w' : ℂ := ((‖w‖ - (ε + δ) : ℝ) : ℂ) * u
  have hw'_norm : ‖w'‖ = |‖w‖ - (ε + δ)| := by
    dsimp [w']; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
  have hw'_mem : w' ∈ openUnitDisc := by
    rw [mem_openUnitDisc_iff, hw'_norm, abs_lt]
    constructor <;> linarith [norm_nonneg w]
  have hsub_w : w - w' = ((ε + δ : ℝ) : ℂ) * u := by
    have h1 : (‖w‖ : ℂ) * u - ((‖w‖ - (ε + δ) : ℝ) : ℂ) * u = ((ε + δ : ℝ) : ℂ) * u := by
      push_cast; ring
    dsimp [w']; rwa [hu_mul] at h1
  have hdist_eq : ‖w - w'‖ = ε + δ := by
    rw [hsub_w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
  have hdist : ε < ‖w' - w‖ := by rw [norm_sub_rev, hdist_eq]; linarith
  let K : ℝ := g δ
  have hK_nn : 0 ≤ K := by
    dsimp [K, g]
    have hden2 : 0 < 1 - (‖w‖ - (ε + δ)) ^ 2 := by nlinarith [norm_nonneg w]
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  let θ' : ℍ := mobiusFromDiscUHP α hw'_mem
  let P' : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyUHP θ'
  let P : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyUHP θ
  let A : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {x | ε < ‖T n x - w‖}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_lt measurable_const (((hT_meas n).sub measurable_const).norm)
  let p : ℕ → ℝ := fun n ↦ (P' n).real (A n)
  let q : ℕ → ℝ := fun n ↦ (P n).real (A n)
  let δc : ℝ := (‖w' - w‖ - ε) / 2
  have hδc_pos : 0 < δc := by dsimp [δc]; linarith
  have hp_tend : Tendsto p atTop (𝓝 1) := by
    let B : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {x | δc < ‖T n x - w'‖}
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
      measurableSet_lt measurable_const (((hT_meas n).sub measurable_const).norm)
    have hsub : ∀ n, (B n)ᶜ ⊆ A n := fun n x hx ↦ by
      simp only [B, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
      simp only [A, mem_ofPred_eq]
      have htri : ‖w' - w‖ ≤ ‖T n x - w'‖ + ‖T n x - w‖ := by
        have h := norm_sub_le (w' - T n x) (w - T n x)
        rw [sub_sub_sub_cancel_right, norm_sub_rev w' (T n x), norm_sub_rev w (T n x)] at h
        exact h
      linarith only [hx, htri, hdist, show ‖w' - w‖ - δc = (‖w' - w‖ + ε) / 2 by dsimp [δc]; ring]
    have hlow : ∀ n, 1 - (P' n).real (B n) ≤ p n := fun n ↦ by
      rw [← probReal_compl_eq_one_sub (hB_meas n)]
      exact measureReal_mono (hsub n)
    have hup : ∀ n, p n ≤ 1 := fun n ↦ measureReal_le_one
    have h1 : Tendsto (fun n ↦ 1 - (P' n).real (B n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hT_cons w' hw'_mem δc hδc_pos)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hlow hup
  have hkl_single : InformationTheory.klDiv (cauchyUHP θ') (cauchyUHP θ) = ENNReal.ofReal K := by
    rw [← klDiv_circularCauchyMeasure_eq_klDiv_cauchyUHP α hw'_mem hw,
      klDiv_circularCauchyMeasure hw'_mem hw]
    dsimp [K, g]
    rw [norm_sub_rev w' w, hdist_eq, hw'_norm, sq_abs, mul_comm (1 - ‖w‖ ^ 2)]
  let u_lb : ℕ → ℝ := fun n ↦ (-K / p n - 2 / ((n : ℝ) * p n)) / b
  have hu_tend : Tendsto u_lb atTop (𝓝 (-K / b)) := by
    have hp_inv : Tendsto (fun n ↦ (p n)⁻¹) atTop (𝓝 1) := by
      simpa using hp_tend.inv₀ one_ne_zero
    have hn_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun n ↦ -K / p n) atTop (𝓝 (-K)) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hp_inv
    have ht2 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * p n)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 2 / ((n : ℝ) * p n)) =
          fun n : ℕ ↦ 2 * (n : ℝ)⁻¹ * (p n)⁻¹ := funext fun n ↦ by ring
      rw [heq]
      simpa using (tendsto_const_nhds.mul hn_inv).mul hp_inv
    simpa only [sub_zero] using (ht1.sub ht2).div_const b
  have hev_p : ∀ᶠ n in atTop, 1 / 2 ≤ p n :=
    hp_tend.eventually (Ici_mem_nhds (by norm_num))
  have hev_u_gt : ∀ᶠ n in atTop, -1 - η < u_lb n := by
    have hlt_lim : -1 - η < -K / b := by
      have hdiv : K / b < 1 + η / 2 := (div_lt_iff₀ hb_pos).mpr hg_lt
      rw [neg_div]
      linarith
    exact hu_tend.eventually (lt_mem_nhds hlt_lim)
  filter_upwards [hev_p, hev_u_gt, eventually_ge_atTop 1] with n hpn hn_u hn1
  have hp_pos : 0 < p n := by linarith only [hpn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_le1 : p n ≤ 1 := measureReal_le_one
  have hq_pos : 0 < q n := hT_pos hε_pos hε_lt hn1
  have hq_le1 : q n ≤ 1 := measureReal_le_one
  let pu : unitInterval := ⟨p n, measureReal_nonneg, hp_le1⟩
  let qu : unitInterval := ⟨q n, hq_pos.le, hq_le1⟩
  have hbkl : InformationTheory.binaryKL pu qu ≤ ENNReal.ofReal ((n : ℝ) * K) := by
    have h1 := InformationTheory.binaryKL_measureReal_le_klDiv (P' n) (P n) (hA_meas n)
    have h2 : InformationTheory.klDiv (P' n) (P n) = ENNReal.ofReal ((n : ℝ) * K) := by
      dsimp [P', P]
      rw [InformationTheory.klDiv_pi_const, Fintype.card_fin, hkl_single,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact h1.trans_eq h2
  have hineq : -2 - p n * Real.log (q n) ≤ (n : ℝ) * K := by
    rcases hq_le1.eq_or_lt with hq1 | hq_lt1
    · rw [hq1, Real.log_one, mul_zero, sub_zero]
      linarith [mul_nonneg hn_pos.le hK_nn]
    · rw [InformationTheory.binaryKL_of_pos_of_lt_one pu hq_pos hq_lt1] at hbkl
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn_pos.le hK_nn)).mp hbkl
      change p n * Real.log (p n / q n) + (1 - p n) * Real.log ((1 - p n) / (1 - q n)) ≤
        (n : ℝ) * K at hreal
      have hmul_log : ∀ {t : ℝ}, 0 ≤ t → -1 ≤ t * Real.log t := fun {t} ht ↦ by
        rcases ht.eq_or_lt with rfl | ht_pos
        · simp
        · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
          rw [Real.log_inv] at h
          have hm := mul_le_mul_of_nonneg_left h ht_pos.le
          have hinv : t * (t⁻¹ - 1) = 1 - t := by field_simp [ht_pos.ne']
          nlinarith only [hm, hinv, ht_pos]
      have ht1 : -1 - p n * Real.log (q n) ≤ p n * Real.log (p n / q n) := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne', mul_sub]
        linarith only [hmul_log hp_pos.le]
      have ht2 : -1 ≤ (1 - p n) * Real.log ((1 - p n) / (1 - q n)) := by
        rcases hp_le1.eq_or_lt with hp1 | hp_lt1
        · rw [hp1, sub_self, zero_mul]; norm_num
        · have h1p : 0 < 1 - p n := sub_pos.mpr hp_lt1
          have h1q : 0 < 1 - q n := sub_pos.mpr hq_lt1
          rw [Real.log_div h1p.ne' h1q.ne', mul_sub]
          have hlog_neg : Real.log (1 - q n) ≤ 0 :=
            Real.log_nonpos h1q.le (by linarith only [hq_pos])
          linarith only [hmul_log h1p.le, mul_nonpos_of_nonneg_of_nonpos h1p.le hlog_neg]
      linarith only [hreal, ht1, ht2]
  have hu_le : u_lb n ≤ Real.log (q n) / ((n : ℝ) * b) := by
    have hnp : 0 < (n : ℝ) * p n := mul_pos hn_pos hp_pos
    have hdiv1 : (-K * (n : ℝ) - 2) / ((n : ℝ) * p n) ≤ Real.log (q n) / (n : ℝ) := by
      rw [div_le_div_iff₀ hnp hn_pos]
      nlinarith only [hineq, hn_pos]
    have hlhs : (-K * (n : ℝ) - 2) / ((n : ℝ) * p n) = -K / p n - 2 / ((n : ℝ) * p n) := by
      field_simp [hn_pos.ne', hp_pos.ne']
    rw [hlhs] at hdiv1
    have hdiv2 := div_le_div_of_nonneg_right hdiv1 hb_pos.le
    simpa [u_lb, div_div] using hdiv2
  exact hn_u.trans_le hu_le

private theorem circular_tuple_consistency {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (α : ℍ) (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f)
    {g_map : ℂ → ℂ} (hg_cont : ∀ w' : ℂ, ∀ hw' : w' ∈ openUnitDisc,
      ContinuousAt g_map (mobiusFromDiscUHP α hw' : ℂ) ∧
        g_map (mobiusFromDiscUHP α hw' : ℂ) = w') :
    ∀ w' : ℂ, ∀ hw' : w' ∈ openUnitDisc, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ cauchyUHP (mobiusFromDiscUHP α hw')).real
          {x | δ < ‖g_map (oneStepTuple U f x) - w'‖}) atTop (𝓝 0) := by
  intro w' hw' δ hδ
  let θ' : ℍ := mobiusFromDiscUHP α hw'
  obtain ⟨hc, hval⟩ := hg_cont w' hw'
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.continuousAt_iff.mp hc δ hδ
  have hsub : ∀ n : ℕ,
      {x : Fin n → ℝ | δ < ‖g_map (oneStepTuple U f x) - w'‖} ⊆
        {x : Fin n → ℝ | (ρ / 2) < ‖oneStepTuple U f x - (θ' : ℂ)‖} := by
    intro n x hx
    by_contra hnot
    rw [mem_ofPred_eq, not_lt] at hnot
    have hdist : dist (oneStepTuple U f x) (θ' : ℂ) < ρ := by
      rw [dist_eq_norm]; linarith
    have hres := hρ_ball hdist
    rw [dist_eq_norm, hval] at hres
    change δ < ‖g_map (oneStepTuple U f x) - w'‖ at hx
    linarith
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (hsub n)) ?_
  exact tendsto_oneStepTuple_dist_gt_zero hf hexp θ' (half_pos hρ_pos)

private theorem circular_comp_bahadur_lower_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P)
    (g_map : ℂ → ℂ) (hg_meas : Measurable g_map)
    (hg_cont : ∀ w' : ℂ, ∀ hw' : w' ∈ openUnitDisc,
      ContinuousAt g_map (mobiusFromDiscUHP α hw' : ℂ) ∧
        g_map (mobiusFromDiscUHP α hw' : ℂ) = w')
    (T_est : ℕ → Ω → ℂ)
    (hT_eq : ∀ n ω,
      T_est n ω = g_map (oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω))
    (hT_pos : ∀ {ε : ℝ}, 0 < ε → ε < 1 - ‖w‖ → ∀ {n : ℕ}, 1 ≤ n →
      0 < P.real {ω | ε < ‖T_est n ω - w‖})
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      -1 - η < Real.log (P.real {ω | ε < ‖T_est n ω - w‖}) /
        ((n : ℝ) * circularBahadurSlopeReal ε w) := by
  have : IsProbabilityMeasure (circularCauchyMeasure w) :=
    isProbabilityMeasure_circularCauchyMeasure hw
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  have hind_X : iIndepFun X P :=
    hind.comp (fun _ ↦ circularToRealObs α) (fun _ ↦ measurable_circularToRealObs α)
  have hlaw_X : ∀ k, HasLaw (X k) (cauchyUHP θ) P := fun k ↦ hasLaw_circularToRealObs α hw (hlaw k)
  let T : (n : ℕ) → (Fin n → ℝ) → ℂ := fun _ x ↦ g_map (oneStepTuple U f x)
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦ hg_meas.comp (measurable_oneStepTuple hf n)
  have hmeas_eq : ∀ {ε : ℝ}, ∀ {n : ℕ},
      P.real {ω | ε < ‖T_est n ω - w‖} =
        (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real {x | ε < ‖T n x - w‖} := by
    intro ε n
    have hS : MeasurableSet (g_map ⁻¹' {z : ℂ | ε < ‖z - w‖}) :=
      hg_meas (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
    have h1 : {ω | ε < ‖T_est n ω - w‖} =
        {ω | oneStepEstimator U f X n ω ∈ g_map ⁻¹' {z : ℂ | ε < ‖z - w‖}} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, hT_eq n ω, X]
    have h2 : {x : Fin n → ℝ | ε < ‖T n x - w‖} =
        {x : Fin n → ℝ | oneStepTuple U f x ∈ g_map ⁻¹' {z : ℂ | ε < ‖z - w‖}} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, T]
    rw [h1, h2]
    exact oneStep_measureReal_eq_pi hf θ n hind_X hlaw_X hS
  have hT_pos' : ∀ {ε : ℝ}, 0 < ε → ε < 1 - ‖w‖ → ∀ {n : ℕ}, 1 ≤ n →
      0 < (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real {x | ε < ‖T n x - w‖} := by
    intro ε hε0 hε1 n hn
    rw [← hmeas_eq]
    exact hT_pos hε0 hε1 hn
  have hbgz := circular_bgz_lower_eventually α hw hT_meas
    (circular_tuple_consistency α hf hw hexp hg_cont) hT_pos' hη
  refine hbgz.mono fun ε hev ↦ hev.mono fun n hn ↦ ?_
  rwa [hmeas_eq]

private theorem circularOneStepEstimator_bahadur_lower_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      -1 - η < Real.log (P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖}) /
        ((n : ℝ) * circularBahadurSlopeReal ε w) := by
  refine circular_comp_bahadur_lower_eventually α hf hw hexp hind hlaw (mobiusToDisc α)
    (measurable_mobiusToDisc α) ?_ (circularOneStepEstimator α U f Xtilde)
    (circularOneStepEstimator_apply α U f Xtilde)
    (fun {_} hε0 hε1 {_} hn ↦
      circularOneStepEstimator_tail_prob_pos α hf hw hn hε0.le hε1 hind hlaw) hη
  intro w' hw'
  refine ⟨?_, mobiusToDisc_mobiusFromDiscUHP α hw'⟩
  rw [show mobiusToDisc α = fun z : ℂ ↦ (z - (α : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) from
    funext (mobiusToDisc_apply α)]
  exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
    (sub_conj_ne_zero_of_im_nonneg (mobiusFromDiscUHP α hw').im_pos.le α)

private theorem clampedCircularOneStep_bahadur_lower_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      -1 - η < Real.log (P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖}) /
        ((n : ℝ) * circularBahadurSlopeReal ε w) := by
  refine circular_comp_bahadur_lower_eventually α hf hw hexp hind hlaw
    (fun z : ℂ ↦ mobiusToDisc α (TauCeti.closedUpperHalfPlaneModel.symm z : ℂ))
    ((measurable_mobiusToDisc α).comp
      (show Continuous (fun z : ℂ ↦ (TauCeti.closedUpperHalfPlaneModel.symm z : ℂ)) from
        continuous_uhpClamp).measurable)
    ?_ (clampedCircularOneStep α U f Xtilde) (clampedCircularOneStep_apply α U f Xtilde)
    (fun {_} hε0 hε1 {_} hn ↦
      clampedCircularOneStep_tail_prob_pos α hf hw hn hε0.le hε1 hind hlaw) hη
  intro w' hw'
  let θ' : ℍ := mobiusFromDiscUHP α hw'
  have hclamp : (TauCeti.closedUpperHalfPlaneModel.symm (θ' : ℂ) : ℂ) = (θ' : ℂ) :=
    TauCeti.coe_closedUpperHalfPlaneModel_symm_of_im_nonneg θ'.im_pos.le
  have hmob_cont : ContinuousAt (mobiusToDisc α) (θ' : ℂ) := by
    rw [show mobiusToDisc α = fun z : ℂ ↦ (z - (α : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) from
      funext (mobiusToDisc_apply α)]
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_conj_ne_zero_of_im_nonneg θ'.im_pos.le α)
  refine ⟨?_, ?_⟩
  · change ContinuousAt
      (mobiusToDisc α ∘ fun z : ℂ ↦ (TauCeti.closedUpperHalfPlaneModel.symm z : ℂ)) (θ' : ℂ)
    exact hmob_cont.comp_of_eq
      (show Continuous (fun z : ℂ ↦ (TauCeti.closedUpperHalfPlaneModel.symm z : ℂ)) from
        continuous_uhpClamp).continuousAt hclamp
  · rw [hclamp]; exact mobiusToDisc_mobiusFromDiscUHP α hw'

/-- Convergence to `-1` of both `liminf_{n → ∞}` and `limsup_{n → ∞}` of the real circular
Bahadur ratio for `circularOneStepEstimator` (`W_n`). -/
theorem tendsto_liminf_and_limsup_circularOneStepEstimator_bahadur {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          Real.log (P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖}) /
            ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop)
        (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          Real.log (P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖}) /
            ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop)
        (𝓝[>] 0) (𝓝 (-1)) := by
  let a : ℝ → ℕ → ℝ := fun ε n ↦
    Real.log (P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖}) /
      ((n : ℝ) * circularBahadurSlopeReal ε w)
  have hboth : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |liminf (a ε) atTop - (-1)| < δ ∧ |limsup (a ε) atTop - (-1)| < δ := fun δ hδ ↦ by
    have hup := eventually_circular_bahadur_ratio_lt α hf hw hexp hind hlaw (half_pos hδ)
    have hdn := circularOneStepEstimator_bahadur_lower_eventually α hf hw hexp hind hlaw
      (half_pos hδ)
    filter_upwards [hup, hdn] with ε hev_up hev_dn
    have hev := hev_dn.and hev_up
    have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (a ε) :=
      ⟨-1 + δ / 2, eventually_map.mpr (hev.mono fun _ h ↦ h.2.1.le)⟩
    have hbdd_dn : IsBoundedUnder (· ≥ ·) atTop (a ε) :=
      ⟨-1 - δ / 2, eventually_map.mpr (hev.mono fun _ h ↦ h.1.le)⟩
    have hli_ge : -1 - δ / 2 ≤ liminf (a ε) atTop :=
      le_liminf_of_le hbdd_up.isCoboundedUnder_flip (hev.mono fun _ h ↦ h.1.le)
    have hls_le : limsup (a ε) atTop ≤ -1 + δ / 2 :=
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (hev.mono fun _ h ↦ h.1.le))
        (hev.mono fun _ h ↦ h.2.1.le)
    have hli_le_ls : liminf (a ε) atTop ≤ limsup (a ε) atTop := liminf_le_limsup hbdd_up hbdd_dn
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ (hboth δ hδ).mono fun _ h ↦ h.1,
    Metric.tendsto_nhds.mpr fun δ hδ ↦ (hboth δ hδ).mono fun _ h ↦ h.2⟩

/-- Convergence to `-1` of both `liminf_{n → ∞}` and `limsup_{n → ∞}` of the real circular
Bahadur ratio for `clampedCircularOneStep` (`Ŵ_n`). -/
theorem tendsto_liminf_and_limsup_clampedCircularOneStep_bahadur {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          Real.log (P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖}) /
            ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop)
        (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          Real.log (P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖}) /
            ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop)
        (𝓝[>] 0) (𝓝 (-1)) := by
  let a : ℝ → ℕ → ℝ := fun ε n ↦
    Real.log (P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖}) /
      ((n : ℝ) * circularBahadurSlopeReal ε w)
  have hboth : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |liminf (a ε) atTop - (-1)| < δ ∧ |limsup (a ε) atTop - (-1)| < δ := fun δ hδ ↦ by
    have hup := eventually_circular_bahadur_ratio_lt α hf hw hexp hind hlaw (half_pos hδ)
    have hdn := clampedCircularOneStep_bahadur_lower_eventually α hf hw hexp hind hlaw
      (half_pos hδ)
    filter_upwards [hup, hdn] with ε hev_up hev_dn
    have hev := hev_dn.and hev_up
    have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (a ε) :=
      ⟨-1 + δ / 2, eventually_map.mpr (hev.mono fun _ h ↦ h.2.2.le)⟩
    have hbdd_dn : IsBoundedUnder (· ≥ ·) atTop (a ε) :=
      ⟨-1 - δ / 2, eventually_map.mpr (hev.mono fun _ h ↦ h.1.le)⟩
    have hli_ge : -1 - δ / 2 ≤ liminf (a ε) atTop :=
      le_liminf_of_le hbdd_up.isCoboundedUnder_flip (hev.mono fun _ h ↦ h.1.le)
    have hls_le : limsup (a ε) atTop ≤ -1 + δ / 2 :=
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (hev.mono fun _ h ↦ h.1.le))
        (hev.mono fun _ h ↦ h.2.2.le)
    have hli_le_ls : liminf (a ε) atTop ≤ limsup (a ε) atTop := liminf_le_limsup hbdd_up hbdd_dn
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ (hboth δ hδ).mono fun _ h ↦ h.1,
    Metric.tendsto_nhds.mpr fun δ hδ ↦ (hboth δ hδ).mono fun _ h ↦ h.2⟩

/-- **Theorem 5.2 (`\label{Bahadur-cc}`, raw `W_n`, `Real.log`)**:
`limsup_{ε → 0⁺} limsup_{n → ∞} log P(‖W_n - w‖ > ε) / (n b̃(ε, w)) ≤ -1`. -/
theorem bahadur_upper_bound_circularOneStepEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) ≤ -1 :=
  (tendsto_liminf_and_limsup_circularOneStepEstimator_bahadur α hf hw hexp hind hlaw).2.limsup_eq.le

/-- **Exact Bahadur efficiency (`= -1`) of `circularOneStepEstimator` (`W_n`)**. -/
theorem bahadur_efficiency_circularOneStepEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) = -1 :=
  (tendsto_liminf_and_limsup_circularOneStepEstimator_bahadur α hf hw hexp hind hlaw).2.limsup_eq

/-- **Theorem 5.2 (`\label{Bahadur-cc}`, UHP-clamped `Ŵ_n`, `Real.log`)**:
`limsup_{ε → 0⁺} limsup_{n → ∞} log P(‖Ŵ_n - w‖ > ε) / (n b̃(ε, w)) ≤ -1`. -/
theorem bahadur_upper_bound_clampedCircularOneStep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) ≤ -1 :=
  (tendsto_liminf_and_limsup_clampedCircularOneStep_bahadur α hf hw hexp hind hlaw).2.limsup_eq.le

/-- **Exact Bahadur efficiency (`= -1`) of `clampedCircularOneStep` (`Ŵ_n`)**. -/
theorem bahadur_efficiency_clampedCircularOneStep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) = -1 :=
  (tendsto_liminf_and_limsup_clampedCircularOneStep_bahadur α hf hw hexp hind hlaw).2.limsup_eq

private theorem tendsto_liminf_and_limsup_circular_ereal_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (T_est : ℕ → Ω → ℂ) (w : ℂ) (hw : w ∈ openUnitDisc)
    (hpos : ∀ {ε : ℝ}, 0 < ε → ε < 1 - ‖w‖ → ∀ {n : ℕ}, 1 ≤ n →
      0 < P.real {ω | ε < ‖T_est n ω - w‖})
    (hdn : ∀ {η : ℝ}, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      -1 - η < Real.log (P.real {ω | ε < ‖T_est n ω - w‖}) /
        ((n : ℝ) * circularBahadurSlopeReal ε w))
    (hup : ∀ {η : ℝ}, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Real.log (P.real {ω | ε < ‖T_est n ω - w‖}) /
        ((n : ℝ) * circularBahadurSlopeReal ε w) < -1 + η) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖T_est n ω - w‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖T_est n ω - w‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) := by
  let a : ℝ → ℕ → ℝ := fun ε n ↦
    Real.log (P.real {ω | ε < ‖T_est n ω - w‖}) / ((n : ℝ) * circularBahadurSlopeReal ε w)
  let A : ℝ → ℕ → EReal := fun ε n ↦
    ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P {ω | ε < ‖T_est n ω - w‖})
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  have heq_ev : ∀ {ε : ℝ}, 0 < ε → ε < 1 - ‖w‖ →
      (fun n ↦ A ε n) =ᶠ[atTop] fun n ↦ ((a ε n : ℝ) : EReal) := by
    intro ε hε0 hε1
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [A, a]
    rw [ENNReal.log_pos_real' (hpos hε0 hε1 hn), ← EReal.coe_mul, inv_mul_eq_div]; rfl
  have hboth : ∀ {s : Set EReal}, s ∈ 𝓝 (-1 : EReal) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), liminf (A ε) atTop ∈ s ∧ limsup (A ε) atTop ∈ s := by
    intro s hs
    have h1 : ((-1 : ℝ) : EReal) = (-1 : EReal) := by norm_num
    have hs_real : ((↑) : ℝ → EReal) ⁻¹' s ∈ 𝓝 (-1 : ℝ) := by
      refine EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.preimage_mem_nhds ?_
      simpa [h1] using hs
    rcases Metric.mem_nhds_iff.mp hs_real with ⟨δ, hδ, hball⟩
    filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - ‖w‖)),
        hdn (half_pos hδ), hup (half_pos hδ)]
      with ε (hε0 : 0 < ε) hε1 hev_dn hev_up
    have hevA : ∀ᶠ n : ℕ in atTop,
        ((-1 - δ / 2 : ℝ) : EReal) ≤ A ε n ∧ A ε n ≤ ((-1 + δ / 2 : ℝ) : EReal) := by
      filter_upwards [heq_ev hε0 hε1, hev_dn, hev_up] with n hn_eq hn_dn hn_up
      rw [hn_eq, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨hn_dn.le, hn_up.le⟩
    have hli_ge : ((-1 - δ / 2 : ℝ) : EReal) ≤ liminf (A ε) atTop :=
      le_liminf_of_le (by isBoundedDefault) (hevA.mono fun _ h ↦ h.1)
    have hls_le : limsup (A ε) atTop ≤ ((-1 + δ / 2 : ℝ) : EReal) :=
      limsup_le_of_le (by isBoundedDefault) (hevA.mono fun _ h ↦ h.2)
    have hli_le_ls : liminf (A ε) atTop ≤ limsup (A ε) atTop :=
      liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
    have hli_lt_top : liminf (A ε) atTop < ⊤ :=
      lt_of_le_of_lt (hli_le_ls.trans hls_le) (EReal.coe_lt_top _)
    have hli_gt_bot : ⊥ < liminf (A ε) atTop :=
      lt_of_lt_of_le (EReal.bot_lt_coe _) hli_ge
    have hls_lt_top : limsup (A ε) atTop < ⊤ :=
      lt_of_le_of_lt hls_le (EReal.coe_lt_top _)
    have hls_gt_bot : ⊥ < limsup (A ε) atTop :=
      lt_of_lt_of_le (EReal.bot_lt_coe _) (hli_ge.trans hli_le_ls)
    lift liminf (A ε) atTop to ℝ using ⟨hli_lt_top.ne, hli_gt_bot.ne'⟩ with x_li hx_li
    lift limsup (A ε) atTop to ℝ using ⟨hls_lt_top.ne, hls_gt_bot.ne'⟩ with x_ls hx_ls
    rw [EReal.coe_le_coe_iff] at hli_ge hls_le hli_le_ls
    have hx_li_ball : x_li ∈ Metric.ball (-1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hx_ls_ball : x_ls ∈ Metric.ball (-1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    exact ⟨hball hx_li_ball, hball hx_ls_ball⟩
  exact ⟨tendsto_nhds.mpr fun s ho hs ↦ (hboth (ho.mem_nhds hs)).mono fun _ h ↦ h.1,
    tendsto_nhds.mpr fun s ho hs ↦ (hboth (ho.mem_nhds hs)).mono fun _ h ↦ h.2⟩

/-- `EReal` convergence to `-1` of `liminf_{n → ∞}` and `limsup_{n → ∞}` for
`circularOneStepEstimator` (`W_n`). -/
theorem tendsto_liminf_and_limsup_circularOneStepEstimator_bahadur_ereal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) :=
  tendsto_liminf_and_limsup_circular_ereal_aux (circularOneStepEstimator α U f Xtilde) w hw
    (fun {_} hε0 hε1 {_} hn ↦
      circularOneStepEstimator_tail_prob_pos α hf hw hn hε0.le hε1 hind hlaw)
    (fun {_} hη ↦ circularOneStepEstimator_bahadur_lower_eventually α hf hw hexp hind hlaw hη)
    (fun {_} hη ↦ (eventually_circular_bahadur_ratio_lt α hf hw hexp hind hlaw hη).mono fun _ hn ↦
      hn.mono fun _ h ↦ h.1)

/-- **Theorem 5.2 (`\label{Bahadur-cc}`, raw `W_n`, `EReal` formulation)**:
`limsup_{ε → 0⁺} limsup_{n → ∞} ((n b̃(ε, w))⁻¹ : EReal) * ENNReal.log P(‖W_n - w‖ > ε) ≤ -1`. -/
theorem limsup_limsup_circularOneStepEstimator_bahadur_ereal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖})) atTop)
      (𝓝[>] 0) ≤ (-1 : EReal) :=
  (tendsto_liminf_and_limsup_circularOneStepEstimator_bahadur_ereal α hf hw hexp hind hlaw).2
    |>.limsup_eq.le

/-- `EReal` convergence to `-1` of `liminf_{n → ∞}` and `limsup_{n → ∞}` for
`clampedCircularOneStep` (`Ŵ_n`). -/
theorem tendsto_liminf_and_limsup_clampedCircularOneStep_bahadur_ereal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) :=
  tendsto_liminf_and_limsup_circular_ereal_aux (clampedCircularOneStep α U f Xtilde) w hw
    (fun {_} hε0 hε1 {_} hn ↦ clampedCircularOneStep_tail_prob_pos α hf hw hn hε0.le hε1 hind hlaw)
    (fun {_} hη ↦ clampedCircularOneStep_bahadur_lower_eventually α hf hw hexp hind hlaw hη)
    (fun {_} hη ↦ (eventually_circular_bahadur_ratio_lt α hf hw hexp hind hlaw hη).mono fun _ hn ↦
      hn.mono fun _ h ↦ h.2)

/-- **Theorem 5.2 (`\label{Bahadur-cc}`, clamped `Ŵ_n`, `EReal` formulation)**:
`limsup_{ε → 0⁺} limsup_{n → ∞} ((n b̃(ε, w))⁻¹ : EReal) * ENNReal.log P(‖Ŵ_n - w‖ > ε) ≤ -1`. -/
theorem limsup_limsup_clampedCircularOneStep_bahadur_ereal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {w : ℂ} (hw : w ∈ openUnitDisc)
    (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        ((((n : ℝ) * circularBahadurSlopeReal ε w)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖})) atTop)
      (𝓝[>] 0) ≤ (-1 : EReal) :=
  (tendsto_liminf_and_limsup_clampedCircularOneStep_bahadur_ereal α hf hw hexp hind hlaw).2
    |>.limsup_eq.le

/-- Unconditional exact Bahadur optimality (`= -1`) of raw `circularOneStepEstimator` for
`shiftedLogGen γ` (`γ ∈ closedUHP`). -/
theorem bahadur_efficiency_circularOneStepEstimator_shiftedLogGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {γ : ℂ} (hγ : γ ∈ closedUHP) {w : ℂ} (hw : w ∈ openUnitDisc)
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω |
          ε < ‖circularOneStepEstimator α (shiftedLogDomain γ) (shiftedLogGen γ) Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_circularOneStepEstimator α (isQuasiArithmeticGenerator_shiftedLogGen hγ) hw
    (hasExpMoment_shiftedLogGen hγ _) hind hlaw

/-- Unconditional exact Bahadur optimality (`= -1`) of clamped `clampedCircularOneStep` for
`shiftedLogGen γ` (`γ ∈ closedUHP`). -/
theorem bahadur_efficiency_clampedCircularOneStep_shiftedLogGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℍ) {γ : ℂ} (hγ : γ ∈ closedUHP) {w : ℂ} (hw : w ∈ openUnitDisc)
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω |
          ε < ‖clampedCircularOneStep α (shiftedLogDomain γ) (shiftedLogGen γ) Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_clampedCircularOneStep α (isQuasiArithmeticGenerator_shiftedLogGen hγ) hw
    (hasExpMoment_shiftedLogGen hγ _) hind hlaw

/-- Unconditional exact Bahadur optimality (`= -1`) of raw `circularOneStepEstimator` for
`cayleyGen β` (`β : ℍ`). -/
theorem bahadur_efficiency_circularOneStepEstimator_cayleyGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α β : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω |
          ε < ‖circularOneStepEstimator α {z : ℂ | -(3 * β.im / 4) < z.im}
            (cayleyGen β) Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_circularOneStepEstimator α (isQuasiArithmeticGenerator_cayleyGen β) hw
    (hasExpMoment_cayleyGen β _) hind hlaw

/-- Unconditional exact Bahadur optimality (`= -1`) of clamped `clampedCircularOneStep` for
`cayleyGen β` (`β : ℍ`). -/
theorem bahadur_efficiency_clampedCircularOneStep_cayleyGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α β : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω |
          ε < ‖clampedCircularOneStep α {z : ℂ | -(3 * β.im / 4) < z.im}
            (cayleyGen β) Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_clampedCircularOneStep α (isQuasiArithmeticGenerator_cayleyGen β) hw
    (hasExpMoment_cayleyGen β _) hind hlaw

/-- Unconditional exact Bahadur optimality (`= -1`) of raw `circularOneStepEstimator` for
`shiftedInvGen γ` (`γ : ℍ`). -/
theorem bahadur_efficiency_circularOneStepEstimator_shiftedInvGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α γ : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω |
          ε < ‖circularOneStepEstimator α {z : ℂ | -(3 * γ.im / 4) < z.im}
            (shiftedInvGen γ) Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_circularOneStepEstimator α (isQuasiArithmeticGenerator_shiftedInvGen γ) hw
    (hasExpMoment_shiftedInvGen γ _) hind hlaw

/-- Unconditional exact Bahadur optimality (`= -1`) of clamped `clampedCircularOneStep` for
`shiftedInvGen γ` (`γ : ℍ`). -/
theorem bahadur_efficiency_clampedCircularOneStep_shiftedInvGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α γ : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) {Xtilde : ℕ → Ω → ℝ}
    (hind : iIndepFun Xtilde P) (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω |
          ε < ‖clampedCircularOneStep α {z : ℂ | -(3 * γ.im / 4) < z.im}
            (shiftedInvGen γ) Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_clampedCircularOneStep α (isQuasiArithmeticGenerator_shiftedInvGen γ) hw
    (hasExpMoment_shiftedInvGen γ _) hind hlaw

end Papers.arxiv_2104_06112
