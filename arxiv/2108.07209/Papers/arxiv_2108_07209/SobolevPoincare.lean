module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Dyda, Juha Lehrbäck, Antti V.
   Vähäkangas, "Fractional Poincar\'e and localized Hardy inequalities on metric spaces",
   arXiv:2108.07209, https://arxiv.org/abs/2108.07209, DOI:
   https://doi.org/10.1515/acv-2021-0069. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07209.SobolevOscillation

import PaperLib.Analysis.MetricMeasure.MaximalFunction
import PaperLib.Analysis.MetricMeasure.PoincareInequality
import TauCeti.MeasureTheory.Integral.Average

/-!
# Fractional Sobolev–Poincaré Inequality

This module formalizes Theorem 3.4 (`\label{t.qp_impro}`) of Bartłomiej Dyda, Juha Lehrbäck,
and Antti V. Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`, Section 3, lines 958–1123), proving the fractional
$(s, p^*, p, p)$-Sobolev–Poincaré inequality ($p^* = Qp / (Q - sp)$) via Maz'ya truncation and
the pointwise maximal oscillation estimate, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.supportsFractionalPoincareWith_sobolev`:
  fractional $(s, p^*, p, p)$-Sobolev–Poincaré inequality with dilation $\lambda = 2$ and
  explicit constant `sobolevPoincareConst Q p s σ c_D c_Q c_σ`.
* `IsOpenBallDoublingWith.supportsFractionalPoincareWith_sobolev_of_decay`:
  corollary starting from reverse doubling decay `IsReverseDoublingDecayWith κ c_R μ`.
* `Papers.arxiv_2108_07209.supportsFractionalPoincareWith_sobolev_real`: concrete non-vacuity
  witness on `(ℝ, volume)`.

## Source correspondence

* `main.tex`, Section 3 (`\label{s.sobo}`, lines 958–1123):
  * Theorem 3.4 (`\label{t.qp_impro}`):
    `IsOpenBallDoublingWith.supportsFractionalPoincareWith_sobolev` (and `..._of_decay`).

## Formalization Notes

None.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

section SobolevProofHelpers

private lemma lintegral_fractionalSlobodeckijGrad_rpow_eq_doubleKernelEnergy
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) (s p : ℝ) (hp : 0 < p)
    (A : Set X) (u : X → ℝ) :
    ∫⁻ y in A, fractionalSlobodeckijGrad μ s p A u y ^ p ∂μ =
      doubleKernelEnergy μ p (fun yz : X × X ↦
        (ENNReal.ofReal (dist yz.1 yz.2) ^ (s * p) * μ (ball yz.1 (dist yz.1 yz.2)))⁻¹) A u := by
  rw [doubleKernelEnergy_def]; refine lintegral_congr fun y ↦ ?_
  rw [fractionalSlobodeckijGrad_rpow μ s hp A u y]
  exact lintegral_congr fun z ↦ div_eq_mul_inv _ _

private lemma measurable_sobolevKernel {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ)
    (s p : ℝ) :
    Measurable fun yz : X × X ↦
      (ENNReal.ofReal (dist yz.1 yz.2) ^ (s * p) * μ (ball yz.1 (dist yz.1 yz.2)))⁻¹ := by
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have : SecondCountableTopology X := IsOpenBallDoubling.toSecondCountableTopology μ
  have : SigmaFinite μ := IsOpenBallDoubling.toSigmaFinite μ
  have hopen : IsOpen {q : (X × X) × X | dist q.2 q.1.1 < dist q.1.1 q.1.2} :=
    isOpen_lt (continuous_snd.dist (continuous_fst.comp continuous_fst))
      ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst))
  have hball_meas : Measurable fun yz : X × X ↦ μ (ball yz.1 (dist yz.1 yz.2)) := by
    simpa [ball, preimage] using measurable_measure_prodMk_left hopen.measurableSet
  exact (((ENNReal.measurable_ofReal.comp measurable_dist).pow_const (s * p)).mul hball_meas).inv

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
private lemma exists_truncation_eq_on_ball {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {x₀ : X} {r : ℝ} {u : X → ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ ball x₀ (2 * r), |u x| ≤ M) :
    ∃ u' : X → ℝ, Measurable u' ∧ (∃ M : ℝ, ∀ x : X, ‖u' x‖ ≤ M) ∧
      IntegrableOnBalls μ u' ∧ (∀ x ∈ ball x₀ (2 * r), u' x = u x) := by
  obtain ⟨M₀, hM₀⟩ := hu_bdd
  let M : ℝ := max M₀ 0; let u' : X → ℝ := fun x ↦ max (-M) (min M (u x))
  have hu'_meas : Measurable u' := measurable_const.max (measurable_const.min hu_meas)
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hu'_bdd : ∀ x : X, ‖u' x‖ ≤ M := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact ⟨u', hu'_meas, ⟨M, hu'_bdd⟩,
    IntegrableOnBalls.of_bound (fun z {_} hρ ↦ hD.measure_ball_lt_top z hρ)
      hu'_meas.aestronglyMeasurable M hu'_bdd,
    fun x hx ↦ by
      have habs : -M ≤ u x ∧ u x ≤ M := abs_le.mp ((hM₀ x hx).trans (le_max_left M₀ 0))
      dsimp [u']; rw [min_eq_right habs.2, max_eq_right habs.1]⟩

private lemma level_set_measure_eq_zero_of_lintegral_eq_zero {c_D : ℝ≥0} {p s : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hp : 1 ≤ p) (hs : 0 < s) {x₀ : X} {r : ℝ} (hr : 0 < r)
    {u : X → ℝ} (hu_meas : Measurable u) (hu_bdd : ∃ M : ℝ, ∀ x ∈ ball x₀ (2 * r), |u x| ≤ M)
    (hI0 : ∫⁻ y in ball x₀ (2 * r),
      fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ = 0) {t : ℝ} (ht : 0 < t) :
    μ {x ∈ ball x₀ r | t < |u x - ⨍ w in ball x₀ (2 * r), u w ∂μ|} = 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let B : Set X := ball x₀ r; let B₀ : Set X := ball x₀ (2 * r)
  have hB0_meas : MeasurableSet B₀ := isOpen_ball.measurableSet
  obtain ⟨u', hu'_meas, _, hu'_int, hu'_eq⟩ := exists_truncation_eq_on_ball hD hu_meas hu_bdd
  have hpoinc_p := hD.supportsFractionalPoincareWith_one (s := s) (q := p) (p := p) (t := p)
    hp hp hp (le_min le_rfl le_rfl) hs
  have hI0' : (∫⁻ x in B₀, fractionalSlobodeckijGrad μ s p B₀ u' x ^ p ∂μ) = 0 := by
    refine (lintegral_congr_ae ((ae_restrict_mem hB0_meas).mono fun y hy ↦ ?_)).trans hI0
    simp only [fractionalSlobodeckijGrad_apply]; congr 2
    refine lintegral_congr_ae ((ae_restrict_mem hB0_meas).mono fun z hz ↦ ?_)
    dsimp only; rw [hu'_eq y hy, hu'_eq z hz]
  have hosc0 : (⨍⁻ x in B₀, ‖u' x - ⨍ w in B₀, u' w ∂μ‖ₑ ^ p ∂μ) ^ (1 / p) = 0 := by
    refine nonpos_iff_eq_zero.mp
      ((hpoinc_p.2.2 x₀ (by positivity : 0 < 2 * r) hu'_int).trans_eq ?_)
    rw [one_mul, setLAverage_eq, hI0', ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos), mul_zero]
  have hosc_in : ∫⁻ x in B₀, ‖u' x - ⨍ w in B₀, u' w ∂μ‖ₑ ^ p ∂μ = 0 := by
    have h1 : ⨍⁻ x in B₀, ‖u' x - ⨍ w in B₀, u' w ∂μ‖ₑ ^ p ∂μ = 0 :=
      (ENNReal.rpow_eq_zero_iff.mp hosc0).elim And.left
        fun h ↦ absurd h.2 (not_lt.mpr (one_div_nonneg.mpr hp_pos.le))
    rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at h1
    exact h1.resolve_right (hD.measure_ball_ne_top x₀ (by positivity))
  have hae_const : u' =ᵐ[μ.restrict B₀] fun _ ↦ ⨍ w in B₀, u' w ∂μ := by
    filter_upwards [(lintegral_eq_zero_iff
      (((hu'_meas.sub measurable_const).eNorm).pow_const p)).mp hosc_in] with x hx
    exact (ENNReal.rpow_eq_zero_iff.mp hx).elim (fun h ↦ sub_eq_zero.mp (eNorm_eq_zero.mp h.1))
      fun h ↦ absurd h.2 (not_lt.mpr hp_pos.le)
  have havg_eq : (⨍ w in B₀, u' w ∂μ) = ⨍ w in B₀, u w ∂μ :=
    setAverage_congr_fun hB0_meas (.of_forall hu'_eq)
  have hae_B : ∀ᵐ x ∂(μ.restrict B), u x = ⨍ w in B₀, u w ∂μ := by
    have hae_B' := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (show r ≤ 2 * r by linarith)) hae_const
    filter_upwards [hae_B', ae_restrict_mem isOpen_ball.measurableSet] with x hx1 hx2
    rw [← hu'_eq x (ball_subset_ball (show r ≤ 2 * r by linarith) hx2), hx1, havg_eq]
  rw [ae_iff] at hae_B
  rw [show {x ∈ ball x₀ r | t < |u x - ⨍ w in ball x₀ (2 * r), u w ∂μ|} =
      {x | t < |u x - ⨍ w in B₀, u w ∂μ|} ∩ B by ext x; simp [B, B₀, and_comm],
    ← Measure.restrict_apply' isOpen_ball.measurableSet]
  exact measure_mono_null (fun x hx ↦ by
    simp only [mem_ofPred_eq] at hx ⊢; intro heq; simp [heq] at hx; linarith) hae_B

private lemma mazya_weak_level_bound_of_lt_ediam [BorelSpace X]
    {c_D c_Q c_σ : ℝ≥0} {Q p s σ : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hRD : IsQuantReverseDoublingWith σ c_σ μ)
    (hQD : IsQuantDoublingWith Q c_Q μ) (hp : 1 ≤ p) (hs : 0 < s) (hspQ : s * p < Q)
    {x₀ : X} {r : ℝ} (hr : 0 < r) (hdiam : ENNReal.ofReal r < 2 * ediam (univ : Set X))
    {u : X → ℝ} (hu_meas : Measurable u) (hu_bdd : ∃ M : ℝ, ∀ x ∈ ball x₀ (2 * r), |u x| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    let pStar : ℝ := Q * p / (Q - s * p)
    μ {x ∈ ball x₀ r | t < |u x - ⨍ w in ball x₀ (2 * r), u w ∂μ|} * ENNReal.ofReal (t ^ pStar) ≤
      ENNReal.ofReal ((c_D : ℝ) ^ 3 * sobolevOscillationConst Q p s σ c_D c_Q c_σ ^ pStar) *
        ENNReal.ofReal (r ^ (s * pStar)) * μ (ball x₀ r) ^ (1 - pStar / p) *
        (∫⁻ y in ball x₀ (2 * r),
          fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ) ^ (pStar / p) := by
  intro pStar
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hQ_pos : 0 < Q := hQD.exp_pos
  have hσ_pos : 0 < σ := hRD.exp_pos; have hcD_pos : 0 < c_D := hD.pos
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp_pos) (sub_pos.mpr hspQ)
  let B : Set X := ball x₀ r; let B₀ : Set X := ball x₀ (2 * r)
  let g₀ : X → ℝ≥0∞ := fractionalSlobodeckijGrad μ s p B₀ u
  let I₀ : ℝ≥0∞ := ∫⁻ y in B₀, g₀ y ^ p ∂μ
  rcases eq_or_ne I₀ 0 with hI0_0 | hI0_ne0
  · rw [level_set_measure_eq_zero_of_lintegral_eq_zero hD hp hs hr hu_meas hu_bdd hI0_0 ht,
      zero_mul]
    exact zero_le
  · rcases eq_or_ne I₀ ∞ with hI0_top | hI0_ntop
    · rw [show (∫⁻ y in ball x₀ (2 * r),
          fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ) = I₀ from rfl,
        hI0_top, ENNReal.top_rpow_of_pos (div_pos hpStar_pos hp_pos)]
      have hk1 := sobolevOscillationConst_pos hQ_pos hp_pos hs hspQ hσ_pos hcD_pos
        (c_Q := c_Q) (c_σ := c_σ)
      have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD_pos
      have hf1 : ENNReal.ofReal ((c_D : ℝ) ^ 3 *
          sobolevOscillationConst Q p s σ c_D c_Q c_σ ^ pStar) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hf2 : ENNReal.ofReal (r ^ (s * pStar)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hf3 : μ B ^ (1 - pStar / p) ≠ 0 :=
        (ENNReal.rpow_pos (hD.measure_ball_pos x₀ hr) (hD.measure_ball_ne_top x₀ hr)).ne'
      rw [ENNReal.mul_top (mul_ne_zero (mul_ne_zero hf1 hf2) hf3)]; exact le_top
    · obtain ⟨u', hu'_meas, _, hu'_int, hu'_eq⟩ := exists_truncation_eq_on_ball hD hu_meas hu_bdd
      have hB0_meas : MeasurableSet B₀ := isOpen_ball.measurableSet
      have havg_eq : (⨍ w in B₀, u' w ∂μ) = ⨍ w in B₀, u w ∂μ :=
        setAverage_congr_fun hB0_meas (.of_forall hu'_eq)
      have hg_eq : ∀ y ∈ B₀, fractionalSlobodeckijGrad μ s p B₀ u' y = g₀ y := fun y hy ↦ by
        simp only [g₀, fractionalSlobodeckijGrad_apply]; congr 1
        refine lintegral_congr_ae ((ae_restrict_mem hB0_meas).mono fun z hz ↦ ?_)
        dsimp only; rw [hu'_eq y hy, hu'_eq z hz]
      have hI_eq : (∫⁻ y in B₀, fractionalSlobodeckijGrad μ s p B₀ u' y ^ p ∂μ) = I₀ :=
        lintegral_congr_ae ((ae_restrict_mem hB0_meas).mono fun y hy ↦ by
          dsimp only; rw [hg_eq y hy])
      have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
      have : SecondCountableTopology X := IsOpenBallDoubling.toSecondCountableTopology μ
      have : IsLocallyFiniteMeasure μ := IsOpenBallDoubling.toIsLocallyFiniteMeasure μ
      have : μ.IsOpenPosMeasure := IsOpenBallDoubling.toIsOpenPosMeasure μ
      have hae_leb : ∀ᵐ x ∂μ, IsOpenBallLebesguePoint μ u' x :=
        hD.isDoublingMeasureWith.ae_isOpenBallLebesguePoint fun x ↦
          ⟨ball x 1, ball_mem_nhds x zero_lt_one, hu'_int x zero_lt_one⟩
      let M_fun : X → ℝ≥0∞ := ballUncenteredMaximalFunction μ B₀ (fun y ↦ g₀ y ^ p)
      have hB0_ind_fin : ∫⁻ y, ‖B₀.indicator (fun z ↦ g₀ z ^ p) y‖ₑ ∂μ ≠ ∞ := by
        have heq : ∫⁻ y, ‖B₀.indicator (fun z ↦ g₀ z ^ p) y‖ₑ ∂μ = I₀ := by
          have hpt : (fun y ↦ ‖B₀.indicator (fun z ↦ g₀ z ^ p) y‖ₑ) =
              B₀.indicator (fun z ↦ g₀ z ^ p) := by ext y; by_cases hy : y ∈ B₀ <;> simp [hy]
          rw [hpt, lintegral_indicator isOpen_ball.measurableSet]
        rwa [heq]
      have hae_M : ∀ᵐ x ∂μ, M_fun x < ∞ :=
        (hD.isDoublingMeasureWith.ae_uncenteredMaximalFunction_lt_top hB0_ind_fin).mono fun x hx ↦
          (ballUncenteredMaximalFunction_le_uncenteredMaximalFunction_indicator
            μ B₀ (fun z ↦ g₀ z ^ p) x).trans_lt hx
      let K₁ : ℝ := sobolevOscillationConst Q p s σ c_D c_Q c_σ
      have hK₁_pos : 0 < K₁ := sobolevOscillationConst_pos hQ_pos hp_pos hs hspQ hσ_pos hcD_pos
        (c_Q := c_Q) (c_σ := c_σ)
      let avg_g : ℝ≥0∞ := ⨍⁻ y in B₀, g₀ y ^ p ∂μ
      have havg_pos : 0 < avg_g := by
        dsimp only [avg_g]; rw [setLAverage_eq]
        exact ENNReal.div_pos hI0_ne0 (hD.measure_ball_ne_top x₀ (by positivity))
      have havg_top : avg_g < ∞ := by
        dsimp only [avg_g]; rw [setLAverage_eq]
        exact ENNReal.div_lt_top hI0_ntop (hD.measure_ball_ne_zero x₀ (by positivity))
      let tau : ℝ := t ^ pStar / (K₁ ^ pStar * r ^ (s * pStar) * avg_g.toReal ^ (s * pStar / Q))
      have havg_toReal_pos : 0 < avg_g.toReal := ENNReal.toReal_pos havg_pos.ne' havg_top.ne
      have htau_pos : 0 < tau := by dsimp [tau]; positivity
      have hsub_ae : ∀ᵐ x ∂μ, x ∈ {z ∈ B | t < |u z - ⨍ w in B₀, u w ∂μ|} →
          x ∈ {z ∈ B₀ | ENNReal.ofReal tau < M_fun z} := by
        filter_upwards [hae_leb, hae_M] with x hx_leb hx_M hx_set
        have hx_B0 : x ∈ B₀ := ball_subset_ball (by linarith) hx_set.1
        refine ⟨hx_B0, ?_⟩
        have hMeq : ballUncenteredMaximalFunction μ B₀
            (fun y ↦ fractionalSlobodeckijGrad μ s p B₀ u' y ^ p) x = M_fun x := by
          simp only [M_fun, ballUncenteredMaximalFunction_apply]
          refine iSup_congr fun c ↦ iSup_congr fun ρ ↦ iSup_congr fun _ ↦
            iSup_congr fun _ ↦ iSup_congr fun hsub ↦ ?_
          exact setLAverage_congr_fun isOpen_ball.measurableSet fun y hy ↦ by rw [hg_eq y (hsub hy)]
        have hosc := enorm_sub_setAverage_ball_le_sobolev_maximal hD hRD hQD hp hs hspQ hr hdiam
          hu'_int (hI_eq ▸ pos_iff_ne_zero.mpr hI0_ne0) (hI_eq ▸ lt_top_iff_ne_top.mpr hI0_ntop)
          hx_set.1 hx_leb (by rwa [hMeq])
        have hosc' : ‖u x - ⨍ w in B₀, u w ∂μ‖ₑ ≤
            ENNReal.ofReal K₁ * ENNReal.ofReal (r ^ s) *
              avg_g ^ (s / Q) * M_fun x ^ (1 / pStar) := by
          rw [← hu'_eq x hx_B0, ← havg_eq]; refine hosc.trans_eq ?_
          rw [setLAverage_congr_fun isOpen_ball.measurableSet (fun y hy ↦ by rw [hg_eq y hy]),
            hMeq]
        have ht_lt : ENNReal.ofReal t < ‖u x - ⨍ w in B₀, u w ∂μ‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht hx_set.2)).mpr hx_set.2
        have hrpow := ENNReal.rpow_lt_rpow (ht_lt.trans_le hosc') hpStar_pos
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpStar_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hpStar_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hpStar_pos.le,
          ← ENNReal.rpow_mul (M_fun x), one_div_mul_cancel hpStar_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_pos hK₁_pos,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr s),
          ← Real.rpow_mul hr.le, ← ENNReal.rpow_mul, div_mul_eq_mul_div,
          ← ENNReal.ofReal_toReal havg_top.ne, ENNReal.ofReal_rpow_of_pos havg_toReal_pos,
          ENNReal.ofReal_rpow_of_pos ht] at hrpow
        have htau_eq : ENNReal.ofReal tau *
            (ENNReal.ofReal (K₁ ^ pStar) * ENNReal.ofReal (r ^ (s * pStar)) *
              ENNReal.ofReal (avg_g.toReal ^ (s * pStar / Q))) = ENNReal.ofReal (t ^ pStar) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [tau]; field_simp [hK₁_pos.ne', (Real.rpow_pos_of_pos hr _).ne',
            (Real.rpow_pos_of_pos havg_toReal_pos _).ne']
        by_contra hnot; push Not at hnot; refine hrpow.not_ge ?_
        calc (ENNReal.ofReal (K₁ ^ pStar) * ENNReal.ofReal (r ^ (s * pStar)) *
              ENNReal.ofReal (avg_g.toReal ^ (s * pStar / Q))) * M_fun x
          _ ≤ (ENNReal.ofReal (K₁ ^ pStar) * ENNReal.ofReal (r ^ (s * pStar)) *
                ENNReal.ofReal (avg_g.toReal ^ (s * pStar / Q))) * ENNReal.ofReal tau := by gcongr
          _ = ENNReal.ofReal (t ^ pStar) := by rw [mul_comm, htau_eq]
      have hmeas_le : μ {x ∈ B | t < |u x - ⨍ w in B₀, u w ∂μ|} ≤
          μ {x ∈ B₀ | ENNReal.ofReal tau < M_fun x} := measure_mono_ae hsub_ae
      have hweak_M' : ENNReal.ofReal tau * μ {x ∈ B₀ | ENNReal.ofReal tau < M_fun x} ≤
          (c_D : ℝ≥0∞) ^ 3 * I₀ :=
        (hD.mul_measure_ball_inter_lt_ballUncenteredMaximalFunction_le
          x₀ (by positivity : 0 < 2 * r) htau_pos (fun y ↦ g₀ y ^ p)).trans
          (mul_le_mul_right (by simpa only [eNorm_eq_self] using
            (lintegral_mono_set fun _ hx ↦ hx.1 :
              ∫⁻ x in {x ∈ B₀ | ENNReal.ofReal tau < M_fun x}, g₀ x ^ p ∂μ ≤ I₀)) _)
      have hratio_tau : ENNReal.ofReal (t ^ pStar) / ENNReal.ofReal tau =
          ENNReal.ofReal (K₁ ^ pStar) * ENNReal.ofReal (r ^ (s * pStar)) *
            avg_g ^ (s * pStar / Q) := by
        rw [← ENNReal.ofReal_toReal havg_top.ne, ENNReal.ofReal_rpow_of_pos havg_toReal_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_div_of_pos htau_pos]
        congr 1; dsimp [tau]; field_simp [ht.ne', hK₁_pos.ne', (Real.rpow_pos_of_pos hr _).ne',
          (Real.rpow_pos_of_pos havg_toReal_pos _).ne']
      have hexp_rel : s * pStar / Q + 1 = pStar / p := by
        dsimp [pStar]; field_simp [hQ_pos.ne', hp_pos.ne', (sub_pos.mpr hspQ).ne']; ring
      have hI0_merge3 :
          avg_g ^ (s * pStar / Q) * I₀ ≤ μ B ^ (1 - pStar / p) * I₀ ^ (pStar / p) := by
        have hμB0_le : μ B₀ ^ (1 - pStar / p) ≤ μ B ^ (1 - pStar / p) := by
          rw [show 1 - pStar / p = -(s * pStar / Q) by linarith, ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr
            (ENNReal.rpow_le_rpow (measure_mono (ball_subset_ball (by linarith))) (by positivity))
        calc avg_g ^ (s * pStar / Q) * I₀
          _ = (μ B₀) ^ (-(s * pStar / Q)) * (I₀ ^ (s * pStar / Q) * I₀ ^ (1 : ℝ)) := by
              dsimp only [avg_g]; rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.rpow_one,
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow,
                ← ENNReal.rpow_neg, mul_assoc]
          _ = μ B₀ ^ (1 - pStar / p) * I₀ ^ (pStar / p) := by
              rw [← ENNReal.rpow_add _ _ hI0_ne0 hI0_ntop, hexp_rel,
                show -(s * pStar / Q) = 1 - pStar / p by linarith]
          _ ≤ μ B ^ (1 - pStar / p) * I₀ ^ (pStar / p) := by gcongr
      have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD_pos
      calc μ {x ∈ B | t < |u x - ⨍ w in B₀, u w ∂μ|} * ENNReal.ofReal (t ^ pStar)
        _ ≤ μ {x ∈ B₀ | ENNReal.ofReal tau < M_fun x} * ENNReal.ofReal (t ^ pStar) := by gcongr
        _ = (ENNReal.ofReal (t ^ pStar) / ENNReal.ofReal tau) *
              (ENNReal.ofReal tau * μ {x ∈ B₀ | ENNReal.ofReal tau < M_fun x}) := by
            rw [mul_comm (μ _), ← mul_assoc,
              ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr htau_pos).ne' ENNReal.ofReal_ne_top]
        _ ≤ ((c_D : ℝ≥0∞) ^ 3 * ENNReal.ofReal (K₁ ^ pStar)) * ENNReal.ofReal (r ^ (s * pStar)) *
              (avg_g ^ (s * pStar / Q) * I₀) := by
            rw [hratio_tau]; exact (mul_le_mul_right hweak_M' _).trans_eq (by ring)
        _ ≤ ENNReal.ofReal ((c_D : ℝ) ^ 3 * K₁ ^ pStar) * ENNReal.ofReal (r ^ (s * pStar)) *
              μ B ^ (1 - pStar / p) * I₀ ^ (pStar / p) := by
            rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
              ← ENNReal.ofReal_mul (by positivity)]
            exact (mul_le_mul_right hI0_merge3 _).trans_eq (by ring)

private lemma mazya_weak_level_bound [BorelSpace X]
    {c_D c_Q c_σ : ℝ≥0} {Q p s σ : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hRD : IsQuantReverseDoublingWith σ c_σ μ)
    (hQD : IsQuantDoublingWith Q c_Q μ) (hp : 1 ≤ p) (hs : 0 < s) (hspQ : s * p < Q)
    {x₀ : X} {r : ℝ} (hr : 0 < r)
    {u : X → ℝ} (hu_meas : Measurable u) (hu_bdd : ∃ M : ℝ, ∀ x ∈ ball x₀ (2 * r), |u x| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    let pStar : ℝ := Q * p / (Q - s * p)
    μ {x ∈ ball x₀ r | t < |u x - ⨍ w in ball x₀ (2 * r), u w ∂μ|} * ENNReal.ofReal (t ^ pStar) ≤
      ENNReal.ofReal ((c_D : ℝ) ^ 3 * sobolevOscillationConst Q p s σ c_D c_Q c_σ ^ pStar) *
        ENNReal.ofReal (r ^ (s * pStar)) * μ (ball x₀ r) ^ (1 - pStar / p) *
        (∫⁻ y in ball x₀ (2 * r),
          fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ) ^ (pStar / p) := by
  intro pStar
  by_cases hdiam : ENNReal.ofReal r < 2 * ediam (univ : Set X)
  · exact mazya_weak_level_bound_of_lt_ediam hD hRD hQD hp hs hspQ hr hdiam hu_meas hu_bdd ht
  · push Not at hdiam
    have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hQ_pos : 0 < Q := hQD.exp_pos
    have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp_pos) (sub_pos.mpr hspQ)
    rcases eq_or_lt_of_le (zero_le : 0 ≤ ediam (univ : Set X)) with hd0 | hd_pos
    · have hdist0 : ∀ y z : X, dist y z = 0 := fun y z ↦ by
        have hed : edist y z = 0 := nonpos_iff_eq_zero.mp
          ((edist_le_ediam_of_mem (mem_univ y) (mem_univ z)).trans_eq hd0.symm)
        rw [dist_edist, hed, ENNReal.toReal_zero]
      have hB_univ : ball x₀ r = univ := by ext z; simp [mem_ball, hdist0 z x₀, hr]
      have hB0_univ : ball x₀ (2 * r) = univ := by
        ext z; simp [mem_ball, hdist0 z x₀, show 0 < 2 * r by positivity]
      let c_avg : ℝ := ⨍ w in ball x₀ (2 * r), u w ∂μ
      by_cases hae_c : ∀ᵐ z ∂μ, u z = c_avg
      · have h0 : μ {x ∈ ball x₀ r | t < |u x - c_avg|} = 0 := by
          refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_c)
          simp only [mem_ofPred_eq, hB_univ, mem_univ, true_and] at hx ⊢
          intro hxc; rw [hxc, sub_self, abs_zero] at hx; linarith
        rw [h0, zero_mul]; exact zero_le
      · have hpos_diff : ∀ y : X, μ {z : X | u y ≠ u z} ≠ 0 := fun y h0 ↦ hae_c (by
          have hae_uy : ∀ᵐ z ∂μ, u z = u y :=
            ae_iff.mpr (by convert h0 using 2; ext z; exact ne_comm)
          have havg_uy : c_avg = u y := by
            dsimp only [c_avg]
            rw [setAverage_congr_fun isOpen_ball.measurableSet (hae_uy.mono fun z hz _ ↦ hz),
              setAverage_const (hD.measure_ball_ne_zero x₀ (by positivity))
                (hD.measure_ball_ne_top x₀ (by positivity))]
          exact hae_uy.mono fun z hz ↦ hz.trans havg_uy.symm)
        have hg_top : ∀ y : X, fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y = ∞ :=
          fun y ↦ by
            have hint_top : (∫⁻ z in ball x₀ (2 * r), ‖u y - u z‖ₑ ^ p /
                (ENNReal.ofReal (dist y z) ^ (s * p) * μ (ball y (dist y z))) ∂μ) = ∞ := by
              refine top_unique ?_
              have hle : (∫⁻ _ in {z : X | u y ≠ u z}, (∞ : ℝ≥0∞) ∂μ) ≤
                  ∫⁻ z in ball x₀ (2 * r), ‖u y - u z‖ₑ ^ p /
                    (ENNReal.ofReal (dist y z) ^ (s * p) * μ (ball y (dist y z))) ∂μ := by
                rw [hB0_univ, Measure.restrict_univ]
                have hmeas_ne : MeasurableSet {z : X | u y ≠ u z} := by
                  convert (hu_meas (measurableSet_singleton (u y))).compl using 1
                  ext z; exact ne_comm
                refine (setLIntegral_le_lintegral {z : X | u y ≠ u z} _).trans'
                  (setLIntegral_mono' hmeas_ne fun z hz ↦ ?_)
                have hne : ‖u y - u z‖ₑ ^ p ≠ 0 := by
                  rw [ne_eq, ENNReal.rpow_eq_zero_iff]; push Not
                  exact ⟨by simp [sub_eq_zero.not.mpr hz], fun _ ↦ by linarith⟩
                simp only [hdist0 y z, ENNReal.ofReal_zero,
                  ENNReal.zero_rpow_of_pos (mul_pos hs hp_pos), zero_mul, ENNReal.div_zero hne,
                  le_rfl]
              rwa [setLIntegral_const, ENNReal.top_mul (hpos_diff y)] at hle
            simp only [fractionalSlobodeckijGrad_apply, hint_top,
              ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)]
        have hI_top : (∫⁻ y in ball x₀ (2 * r),
            fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ) = ∞ := by
          simp only [hg_top, ENNReal.top_rpow_of_pos hp_pos, setLIntegral_const]
          exact ENNReal.top_mul (by simpa using hD.measure_ball_ne_zero x₀ (by positivity))
        rw [hI_top, ENNReal.top_rpow_of_pos (div_pos hpStar_pos hp_pos)]
        have hk1 := sobolevOscillationConst_pos hQ_pos hp_pos hs hspQ (hRD.exp_pos) hD.pos
          (c_Q := c_Q) (c_σ := c_σ)
        have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hD.pos
        rw [ENNReal.mul_top (mul_ne_zero (mul_ne_zero
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne')
          (ENNReal.rpow_pos (hD.measure_ball_pos x₀ hr)
            (hD.measure_ball_ne_top x₀ hr)).ne')]
        exact le_top
    · have hd_top : ediam (univ : Set X) ≠ ∞ := fun htop ↦ by
        rw [htop, ENNReal.mul_top two_ne_zero] at hdiam
        exact absurd hdiam (not_le.mpr ENNReal.ofReal_lt_top)
      let D : ℝ := (ediam (univ : Set X)).toReal
      have hD_pos : 0 < D := ENNReal.toReal_pos hd_pos.ne' hd_top
      have h2D_le : 2 * D ≤ r := (ENNReal.ofReal_le_ofReal_iff hr.le).mp (by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hd_top]
        exact hdiam)
      let r₁ : ℝ := (3 / 2) * D
      have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
      have hr₁_lt_r : r₁ < r := by dsimp [r₁]; linarith
      have hr₁_diam : ENNReal.ofReal r₁ < 2 * ediam (univ : Set X) := by
        rw [← ENNReal.ofReal_toReal hd_top, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul zero_le_two]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp [r₁]; linarith)
      have hball_univ : ∀ ρ : ℝ, r₁ ≤ ρ → ball x₀ ρ = univ := fun ρ hρ ↦ by
        ext z; simp only [mem_ball, mem_univ, iff_true, dist_edist]
        have hle : (edist z x₀).toReal ≤ D := ENNReal.toReal_mono hd_top
          (edist_le_ediam_of_mem (mem_univ z) (mem_univ x₀))
        dsimp [r₁] at hρ; linarith
      have hB1 : ball x₀ r₁ = ball x₀ r :=
        (hball_univ r₁ le_rfl).trans (hball_univ r hr₁_lt_r.le).symm
      have h2B1 : ball x₀ (2 * r₁) = ball x₀ (2 * r) :=
        (hball_univ (2 * r₁) (by dsimp [r₁]; linarith)).trans
          (hball_univ (2 * r) (by dsimp [r₁]; linarith)).symm
      have hmain₁ := mazya_weak_level_bound_of_lt_ediam hD hRD hQD hp hs hspQ hr₁_pos hr₁_diam
        hu_meas (h2B1 ▸ hu_bdd) ht
      rw [hB1, h2B1] at hmain₁
      refine hmain₁.trans ?_
      have hrpow_le : ENNReal.ofReal (r₁ ^ (s * pStar)) ≤ ENNReal.ofReal (r ^ (s * pStar)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr₁_pos.le hr₁_lt_r.le (by positivity))
      gcongr

end SobolevProofHelpers

section SobolevPoincare

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Fractional Sobolev–Poincaré inequality** (`\label{t.qp_impro}`, `main.tex` lines 958–979):
on an open-ball doubling metric measure space `(X, d, μ)` satisfying quantitative doubling with
exponent `Q > s * p` and quantitative reverse doubling with exponent `σ > 0`, for `1 ≤ p`,
`0 < s < 1`, and `p^* = Q * p / (Q - s * p)`, `(X, d, μ)` supports a fractional
`(s, p^*, p, p)`-Poincaré inequality with dilation `λ = 2` and explicit constant
`sobolevPoincareConst Q p s σ c_D c_Q c_σ`. -/
theorem IsOpenBallDoublingWith.supportsFractionalPoincareWith_sobolev
    {c_D c_Q c_σ : ℝ≥0} {Q p s σ : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hRD : IsQuantReverseDoublingWith σ c_σ μ)
    (hQD : IsQuantDoublingWith Q c_Q μ) (hp : 1 ≤ p) (hs0 : 0 < s) (_hs1 : s < 1)
    (hspQ : s * p < Q) :
    SupportsFractionalPoincareWith s (Q * p / (Q - s * p)) p p
      (sobolevPoincareConst Q p s σ c_D c_Q c_σ) 2 μ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hQ_pos : 0 < Q := hQD.exp_pos
  have hσ_pos : 0 < σ := hRD.exp_pos; have hcD_pos : 0 < c_D := hD.pos
  let pStar : ℝ := Q * p / (Q - s * p)
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp_pos) (sub_pos.mpr hspQ)
  have hp_le_pStar : p ≤ pStar := by
    dsimp [pStar]; rw [le_div_iff₀ (sub_pos.mpr hspQ)]
    nlinarith [mul_pos hs0 (sq_pos_of_pos hp_pos)]
  refine ⟨sobolevPoincareConst_pos hQ_pos hp_pos hs0 hspQ hσ_pos hcD_pos, one_le_two,
    fun x₀ {r} hr u hu ↦ ?_⟩
  let B : Set X := ball x₀ r; let B₀ : Set X := ball x₀ (2 * r)
  let K : X × X → ℝ≥0∞ := fun yz ↦
    (ENNReal.ofReal (dist yz.1 yz.2) ^ (s * p) * μ (ball yz.1 (dist yz.1 yz.2)))⁻¹
  let C_mazya : ℝ := (c_D : ℝ) ^ 3 * sobolevOscillationConst Q p s σ c_D c_Q c_σ ^ pStar
  have hk1_pos : 0 < sobolevOscillationConst Q p s σ c_D c_Q c_σ :=
    sobolevOscillationConst_pos hQ_pos hp_pos hs0 hspQ hσ_pos hcD_pos (c_Q := c_Q) (c_σ := c_σ)
  have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD_pos
  have hCm_pos : 0 < C_mazya := by dsimp [C_mazya]; positivity
  have hμB_pos : 0 < μ B := hD.measure_ball_pos x₀ hr
  have hμB_top : μ B ≠ ∞ := hD.measure_ball_ne_top x₀ hr
  have hμB_toReal_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hμB_pos.ne' hμB_top
  let C₁ : ℝ≥0 := Real.toNNReal (C_mazya * r ^ (s * pStar) * (μ B).toReal ^ (1 - pStar / p))
  have hC₁_coe : (C₁ : ℝ≥0∞) = ENNReal.ofReal C_mazya * ENNReal.ofReal (r ^ (s * pStar)) *
      μ B ^ (1 - pStar / p) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hμB_toReal_pos, ENNReal.ofReal_toReal hμB_top]
  have hweak : SupportsWeakKernelPoincareWith p pStar 2 C₁ μ K x₀ r := by
    rw [supportsWeakKernelPoincareWith_iff_bounded_measurable one_le_two]
    intro v hv_meas hv_bdd
    refine (iInf_le _ (⨍ w in B₀, v w ∂μ)).trans (iSup₂_le fun t ht ↦ ?_)
    rw [← lintegral_fractionalSlobodeckijGrad_rpow_eq_doubleKernelEnergy μ s p hp_pos B₀ v, hC₁_coe]
    exact mazya_weak_level_bound hD hRD hQD hp hs0 hspQ hr hv_meas hv_bdd ht
  have hstrong : SupportsStrongKernelPoincareWith p pStar 2
      (truncationConst p pStar * C₁) μ K x₀ r :=
    hweak.toStrong hp_pos hp_le_pStar one_le_two (measurable_sobolevKernel hD s p)
      hμB_pos.ne' (hD.measure_ball_ne_top x₀ (by positivity))
  have hosc_B := hstrong.setLIntegral_sub_setAverage_le (hp.trans hp_le_pStar) one_le_two
    (hD.measure_ball_ne_top x₀ (by positivity)) (hu x₀ (by positivity))
  rw [← lintegral_fractionalSlobodeckijGrad_rpow_eq_doubleKernelEnergy μ s p hp_pos B₀ u] at hosc_B
  let g₀ : X → ℝ≥0∞ := fractionalSlobodeckijGrad μ s p B₀ u
  have hI0_le : (∫⁻ y in B₀, g₀ y ^ p ∂μ) ≤
      (c_D : ℝ≥0∞) * μ B * ⨍⁻ y in B₀, g₀ y ^ p ∂μ := by
    rw [← measure_mul_setLAverage _ (hD.measure_ball_ne_top x₀ (by positivity))]
    have h2B := hD.measure_ball_two_mul_le x₀ hr; gcongr
  have hosc_avg : ⨍⁻ x in B, ‖u x - ⨍ w in B, u w ∂μ‖ₑ ^ pStar ∂μ ≤
      (2 : ℝ≥0∞) ^ pStar * (truncationConst p pStar : ℝ≥0∞) *
        ENNReal.ofReal C_mazya * ENNReal.ofReal (r ^ (s * pStar)) *
        (c_D : ℝ≥0∞) ^ (pStar / p) * (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (pStar / p) := by
    have h1 : (∫⁻ y in B₀, g₀ y ^ p ∂μ) ^ (pStar / p) ≤
        ((c_D : ℝ≥0∞) ^ (pStar / p) * μ B ^ (pStar / p)) *
          (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (pStar / p) := by
      refine (ENNReal.rpow_le_rpow hI0_le (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hμB_cancel : μ B ^ (1 - pStar / p) * μ B ^ (pStar / p) * (μ B)⁻¹ = 1 := by
      rw [← ENNReal.rpow_add _ _ hμB_pos.ne' hμB_top, sub_add_cancel, ENNReal.rpow_one,
        ENNReal.mul_inv_cancel hμB_pos.ne' hμB_top]
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, mul_comm (μ B)⁻¹ _]; dsimp only [B, g₀]
    calc (∫⁻ x in ball x₀ r, ‖u x - ⨍ w in ball x₀ r, u w ∂μ‖ₑ ^ pStar ∂μ) * (μ (ball x₀ r))⁻¹
      _ ≤ ((2 : ℝ≥0∞) ^ pStar * ((truncationConst p pStar * C₁ : ℝ≥0) : ℝ≥0∞) *
            (((c_D : ℝ≥0∞) ^ (pStar / p) * μ B ^ (pStar / p)) *
              (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (pStar / p))) * (μ B)⁻¹ :=
          mul_le_mul_left (hosc_B.trans (mul_le_mul_right h1 _)) _
      _ = (2 : ℝ≥0∞) ^ pStar * (truncationConst p pStar : ℝ≥0∞) *
            ENNReal.ofReal C_mazya * ENNReal.ofReal (r ^ (s * pStar)) *
            (c_D : ℝ≥0∞) ^ (pStar / p) * (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (pStar / p) := by
          calc _ = (2 : ℝ≥0∞) ^ pStar * (truncationConst p pStar : ℝ≥0∞) *
                ENNReal.ofReal C_mazya * ENNReal.ofReal (r ^ (s * pStar)) *
                (c_D : ℝ≥0∞) ^ (pStar / p) * (μ B ^ (1 - pStar / p) * μ B ^ (pStar / p) * (μ B)⁻¹) *
                (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (pStar / p) := by rw [ENNReal.coe_mul, hC₁_coe]; ring
            _ = _ := by rw [hμB_cancel, mul_one]
  refine (ENNReal.rpow_le_rpow hosc_avg (one_div_nonneg.mpr hpStar_pos.le)).trans_eq ?_
  have hexp_cD : pStar / p * (1 / pStar) = 1 / p := by field_simp [hpStar_pos.ne', hp_pos.ne']
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpStar_pos.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpStar_pos.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpStar_pos.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpStar_pos.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpStar_pos.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpStar_pos.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, hexp_cD, ← ENNReal.rpow_mul, hexp_cD,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
    ← Real.rpow_mul hr.le, mul_assoc s, mul_one_div_cancel hpStar_pos.ne', mul_one,
    ENNReal.ofReal_rpow_of_pos hCm_pos,
    ← ENNReal.ofReal_coe_nnreal (p := sobolevPoincareConst Q p s σ c_D c_Q c_σ),
    coe_sobolevPoincareConst hQ_pos hp_pos hs0 hspQ hσ_pos hcD_pos]
  have hC_rpow : C_mazya ^ (1 / pStar) =
      ((c_D : ℝ) ^ 3) ^ (1 / pStar) * sobolevOscillationConst Q p s σ c_D c_Q c_σ := by
    dsimp [C_mazya]
    rw [Real.mul_rpow (pow_nonneg hcD_r.le 3) (Real.rpow_nonneg hk1_pos.le _),
      ← Real.rpow_mul hk1_pos.le, mul_one_div_cancel hpStar_pos.ne', Real.rpow_one]
  have ht_coe : (truncationConst p pStar : ℝ≥0∞) ^ (1 / pStar) =
      ENNReal.ofReal ((truncationConst p pStar : ℝ) ^ (1 / pStar)) := by
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity),
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow]
  have hcD_coe : (c_D : ℝ≥0∞) ^ (1 / p) = ENNReal.ofReal ((c_D : ℝ) ^ (1 / p)) := by
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity),
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow]
  have ht_nn : 0 ≤ (truncationConst p pStar : ℝ) ^ (1 / pStar) :=
    Real.rpow_nonneg (NNReal.coe_nonneg _) _
  rw [hC_rpow, ht_coe, hcD_coe, ← ENNReal.ofReal_ofNat]
  calc (ENNReal.ofReal 2 * ENNReal.ofReal ((truncationConst p pStar : ℝ) ^ (1 / pStar)) *
        ENNReal.ofReal (((c_D : ℝ) ^ 3) ^ (1 / pStar) *
          sobolevOscillationConst Q p s σ c_D c_Q c_σ) *
        ENNReal.ofReal (r ^ s) * ENNReal.ofReal ((c_D : ℝ) ^ (1 / p))) *
        (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (1 / p)
    _ = ENNReal.ofReal (2 * (truncationConst p pStar : ℝ) ^ (1 / pStar) *
          ((c_D : ℝ) ^ 3) ^ (1 / pStar) * sobolevOscillationConst Q p s σ c_D c_Q c_σ *
          (c_D : ℝ) ^ (1 / p)) * ENNReal.ofReal (r ^ s) *
          (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (1 / p) := by
        congr 1
        rw [show ∀ a b c d e : ℝ≥0∞, a * b * c * d * e = (a * b * c * e) * d by intros; ring]
        congr 1
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = _ := by rw [sobolevOscillationConst_def]

/-- Corollary of `supportsFractionalPoincareWith_sobolev` starting from reverse doubling decay
`IsReverseDoublingDecayWith κ c_R μ` via `IsReverseDoublingDecayWith.isQuantReverseDoublingWith`. -/
theorem IsOpenBallDoublingWith.supportsFractionalPoincareWith_sobolev_of_decay
    {c_D c_R c_Q : ℝ≥0} {κ Q p s : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hRD : IsReverseDoublingDecayWith κ c_R μ)
    (hQD : IsQuantDoublingWith Q c_Q μ) (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hspQ : s * p < Q) :
    let σ : ℝ := Real.log (c_R : ℝ) / Real.log κ
    let c_σ : ℝ≥0 := c_R⁻¹ * (4 : ℝ≥0) ^ σ
    SupportsFractionalPoincareWith s (Q * p / (Q - s * p)) p p
      (sobolevPoincareConst Q p s σ c_D c_Q c_σ) 2 μ :=
  hD.supportsFractionalPoincareWith_sobolev hRD.isQuantReverseDoublingWith hQD hp hs0 hs1 hspQ

end SobolevPoincare

section RealWitness

/-- Concrete non-vacuity witness on `(ℝ, volume)`: for `1 ≤ p`, `0 < s < 1`, and `s * p < 1`,
`(ℝ, volume)` satisfies the fractional `(s, p / (1 - s * p), p, p)`-Sobolev–Poincaré inequality
with dilation `λ = 2` and explicit positive constant. -/
theorem supportsFractionalPoincareWith_sobolev_real {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) (hsp : s * p < 1) :
    ∃ c_P : ℝ≥0, SupportsFractionalPoincareWith s (1 * p / (1 - s * p)) p p c_P 2
      (volume : Measure ℝ) := by
  have hD := isOpenBallDoublingWith_two_volume_real
  have hRD := hD.isReverseDoublingDecayWith (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hQD := hD.isQuantDoublingWith zero_lt_one (le_of_eq (div_self (Real.log_pos one_lt_two).ne'))
  exact ⟨_, hD.supportsFractionalPoincareWith_sobolev_of_decay hRD hQD hp hs0 hs1 hsp⟩

end RealWitness

end Papers.arxiv_2108_07209
