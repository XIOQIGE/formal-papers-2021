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


public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2104_06112.BahadurMLE
public import Papers.arxiv_2104_06112.Defs
public import Papers.arxiv_2104_06112.OneStepTail
public import Papers.arxiv_2104_06112.QuasiArithmeticLDP
import Mathlib.Probability.Independence.InfinitePi

/-!
# Exact Bahadur Efficiency of the One-Step Cauchy Estimator (Theorem 4.1)

This module establishes Theorem 4.1 (`\label{main}`) and exact Bahadur optimality (`= -1`) of the
one-step estimator `oneStepEstimator` (`Z_n`) in `arXiv:2104.06112v2` under standard Lean axioms,
building on the tail positivity and MLE proximity bounds in `OneStepTail`:

* Establishes the Bahadur upper bound `bahadur_upper_bound_oneStepEstimator`
  (`limsup_{ε → 0⁺} limsup_{n → ∞} ≤ -1` and `EReal` counterpart) under the single-parameter
  hypothesis `HasExpMoment θ f`.
* Upgrades the upper bound via `HasExpMoment.mono_theta` and the Bahadur–Gupta–Zabell lower bound
  to exact Bahadur optimality (`= -1`) in `bahadur_efficiency_oneStepEstimator` and
  `tendsto_liminf_and_limsup_oneStepEstimator_bahadur_ereal`.
* Specializes exact Bahadur optimality unconditionally to `shiftedLogGen`, `cayleyGen`, and
  `shiftedInvGen`.

## Main declarations

* `Papers.«arxiv-2104.06112».eventually_oneStepEstimator_bahadur_ratio_lt`
* `Papers.«arxiv-2104.06112».tendsto_oneStepTuple_dist_gt_zero`
* `Papers.«arxiv-2104.06112».tendsto_liminf_and_limsup_oneStepEstimator_bahadur`
* `Papers.«arxiv-2104.06112».bahadur_upper_bound_oneStepEstimator`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_oneStepEstimator`
* `Papers.«arxiv-2104.06112».tendsto_liminf_and_limsup_oneStepEstimator_bahadur_ereal`
* `Papers.«arxiv-2104.06112».limsup_limsup_oneStepEstimator_bahadur_ereal_le`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_oneStepEstimator_shiftedLogGen`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_oneStepEstimator_cayleyGen`
* `Papers.«arxiv-2104.06112».bahadur_efficiency_oneStepEstimator_shiftedInvGen`

## Source correspondence

* Section 4 (`2-LDP-GM-revision.tex`, lines 360–367) and Section 6.2 (`2-LDP-GM-revision.tex`,
  lines 733–749): Theorem 4.1 (`\label{main}`).
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### 3. Theorem 4.1 (`\label{main}`), exact Bahadur optimality (`= -1`), and benchmarks -/

private theorem nhdsWithin_Ioi_comap_const_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun ε : ℝ ↦ c * ε) := continuous_const.mul continuous_id
    simpa [mul_zero] using hcont.continuousWithinAt (s := Ioi 0) (x := 0).tendsto
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_pos hc hε

/-- Eventually-small-radius and eventually-large-`n` Bahadur upper bound for `oneStepEstimator`:
for every `η > 0`, eventually as `ε → 0⁺` and `n → ∞`,
`Real.log (P.real {ω | ε < ‖Z_n ω - θ‖}) / (n * b(ε, θ)) < -1 + η`. -/
theorem eventually_oneStepEstimator_bahadur_ratio_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ) <
        -1 + η := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have him : 0 < θ.im := θ.im_pos
  have hcont_c1 : ContinuousAt (fun s : ℝ ↦ (-1 + η / 2) * (1 - s) ^ 2) 0 :=
    continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)
  have htend_c1 :
      Tendsto (fun s : ℝ ↦ (-1 + η / 2) * (1 - s) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (-1 + η / 2)) := by
    have h0 : (-1 + η / 2) * (1 - (0 : ℝ)) ^ 2 = -1 + η / 2 := by ring
    conv_rhs => rw [← h0]
    exact hcont_c1.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (-1 + η / 2) * (1 - s) ^ 2 < -1 + 5 * η / 8 :=
    htend_c1.eventually (gt_mem_nhds (by linarith))
  rcases (h1.and (h2.and h3)).exists with ⟨c₁, hc₁_pos, hc₁_half, hc₁_lim⟩
  have h1c₁_pos : 0 < 1 - c₁ := by linarith
  rcases oneStepEstimator_sub_cauchyMLE_subexponential hf θ hexp hind hlaw with
    ⟨c_diff, hc_diff, ε_diff, hε_diff, hdiff_tail⟩
  have hmle_ev := (nhdsWithin_Ioi_comap_const_mul h1c₁_pos).eventually
    (eventually_cauchyMLE_bahadur_ratio_mem_Ioo θ hind hlaw (half_pos hη))
  have hslope_lim := tendsto_bahadurSlopeReal_div_sq θ
  have hslope_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      bahadurSlopeReal ε θ / ε ^ 2 < 1 / (2 * θ.im ^ 2) := by
    have hlt : (1 : ℝ) / (4 * θ.im ^ 2) < 1 / (2 * θ.im ^ 2) := by
      refine div_lt_div_of_pos_left one_pos (by positivity) ?_
      nlinarith [sq_pos_of_pos him]
    exact hslope_lim.eventually (gt_mem_nhds hlt)
  have hslope_c1 : Tendsto
      (fun ε : ℝ ↦ (-1 + η / 2) * (bahadurSlopeReal ((1 - c₁) * ε) θ / bahadurSlopeReal ε θ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-1 + η / 2) * (1 - c₁) ^ 2)) := by
    have hdiv_num := (hslope_lim.comp (nhdsWithin_Ioi_comap_const_mul h1c₁_pos)).mul_const
      ((1 - c₁) ^ 2)
    have hnum_simp : (1 : ℝ) / (4 * θ.im ^ 2) * (1 - c₁) ^ 2 =
        (1 - c₁) ^ 2 / (4 * θ.im ^ 2) := by ring
    rw [hnum_simp] at hdiv_num
    have hden_ne : (1 : ℝ) / (4 * θ.im ^ 2) ≠ 0 := by positivity
    have hdiv := hdiv_num.div hslope_lim hden_ne
    have hlim_simp : ((1 - c₁) ^ 2 / (4 * θ.im ^ 2)) / (1 / (4 * θ.im ^ 2)) =
        (1 - c₁) ^ 2 := by
      field_simp [him.ne']
    rw [hlim_simp] at hdiv
    have hmul := (tendsto_const_nhds (x := -1 + η / 2)).mul hdiv
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε_ne : ε ≠ 0 := hε.ne'
    have h1c_ne : 1 - c₁ ≠ 0 := h1c₁_pos.ne'
    dsimp only [Pi.div_apply, Function.comp_apply]
    field_simp [hε_ne, h1c_ne]
  have hev_ratio := hslope_c1.eventually (gt_mem_nhds hc₁_lim)
  let ε_cap : ℝ := min (ε_diff / c₁) (c_diff * c₁ * θ.im ^ 2 / 2)
  have hε_cap_pos : 0 < ε_cap := lt_min (div_pos hε_diff hc₁_pos) (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε_cap_pos),
    hmle_ev, hslope_small, hev_ratio]
    with ε (hε_pos : 0 < ε) hε_lt hmle_n hslope_ub hratio_lt
  have hε_diff_lt : c₁ * ε < ε_diff := by
    have h1 : ε < ε_diff / c₁ := hε_lt.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ hc₁_pos] at h1
    linarith
  have hε_c_lt : ε < c_diff * c₁ * θ.im ^ 2 / 2 := hε_lt.trans_le (min_le_right _ _)
  rcases hdiff_tail (c₁ * ε) ⟨mul_pos hc₁_pos hε_pos, hε_diff_lt⟩ with ⟨C_d, hC_d_pos, hdiff_n⟩
  have hb_pos : 0 < bahadurSlopeReal ε θ := by
    rw [bahadurSlopeReal_eq θ hε_pos.le]
    exact Real.log_pos (by linarith [show 0 < ε ^ 2 / (4 * θ.im * (θ.im + ε)) by positivity])
  have hb1_pos : 0 < bahadurSlopeReal ((1 - c₁) * ε) θ := by
    rw [bahadurSlopeReal_eq θ (mul_pos h1c₁_pos hε_pos).le]
    have hpos : 0 < ((1 - c₁) * ε) ^ 2 / (4 * θ.im * (θ.im + (1 - c₁) * ε)) := by positivity
    exact Real.log_pos (by linarith [hpos])
  have hb_lt_diff : 2 * bahadurSlopeReal ε θ < c_diff * (c₁ * ε) := by
    have h1 : bahadurSlopeReal ε θ < ε ^ 2 / (2 * θ.im ^ 2) := by
      have hmul := mul_lt_mul_of_pos_right hslope_ub (sq_pos_of_pos hε_pos)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hε_pos.ne')] at hmul
      linarith [show (1 : ℝ) / (2 * θ.im ^ 2) * ε ^ 2 = ε ^ 2 / (2 * θ.im ^ 2) by ring]
    have h2 : 2 * bahadurSlopeReal ε θ < ε * (ε / θ.im ^ 2) := by
      have hsq : 2 * (ε ^ 2 / (2 * θ.im ^ 2)) = ε * (ε / θ.im ^ 2) := by ring
      linarith [h1, hsq]
    have h4 : ε / θ.im ^ 2 < c_diff * c₁ / 2 :=
      (div_lt_div_iff₀ (sq_pos_of_pos him) two_pos).mpr (by nlinarith)
    nlinarith [h2, h4, hε_pos]
  have hc_ge : bahadurSlopeReal ε θ * (1 - 3 * η / 4) ≤ c_diff * (c₁ * ε) := by
    nlinarith [hb_pos, hη]
  have hlog_tend : Tendsto
      (fun n : ℕ ↦ (Real.log (max C_d 1 + 1)) / ((n : ℝ) * bahadurSlopeReal ε θ))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := Real.log (max C_d 1 + 1) / bahadurSlopeReal ε θ)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by dsimp only [Function.comp_apply]; field_simp
  have hev_log := hlog_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 4))
  filter_upwards [eventually_ge_atTop 3, hmle_n, hev_log] with n hn3 hmle_ioo hn_log
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnb_pos : 0 < (n : ℝ) * bahadurSlopeReal ε θ := mul_pos hn_pos hb_pos
  have hn1b_pos : 0 < (n : ℝ) * bahadurSlopeReal ((1 - c₁) * ε) θ := mul_pos hn_pos hb1_pos
  have hsub_ev : {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} ⊆
      {ω | c₁ * ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ∪
        {ω | (1 - c₁) * ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} := by
    intro ω hω
    by_contra hnot
    rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_lt, not_lt] at hnot
    have htri : ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ≤
        ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖ +
          ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖ := by
      have h := norm_add_le (oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ))
        ((cauchyMLE X n ω : ℂ) - (θ : ℂ))
      rwa [sub_add_sub_cancel] at h
    have hω' : ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ := hω
    linarith only [hnot.1, hnot.2, htri, hω', show c₁ * ε + (1 - c₁) * ε = ε by ring]
  have hdiff_le : P.real {ω | c₁ * ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ≤
      C_d * Real.exp (-c_diff * (n : ℝ) * (c₁ * ε)) := hdiff_n n
  have hrate1 : -c_diff * (n : ℝ) * (c₁ * ε) ≤
      (n : ℝ) * bahadurSlopeReal ε θ * (-1 + 3 * η / 4) := by
    have hm := mul_le_mul_of_nonneg_left hc_ge hn_pos.le
    nlinarith only [hm]
  have hdiff_exp : P.real {ω | c₁ * ε < ‖oneStepEstimator U f X n ω - (cauchyMLE X n ω : ℂ)‖} ≤
      max C_d 1 * Real.exp ((n : ℝ) * bahadurSlopeReal ε θ * (-1 + 3 * η / 4)) :=
    hdiff_le.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hrate1)
      (Real.exp_pos _).le (by positivity))
  have hmle_pos : 0 < P.real {ω | (1 - c₁) * ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} :=
    cauchyMLE_tail_prob_pos θ hn3 (mul_pos h1c₁_pos hε_pos) hind hlaw
  have hmle_log : Real.log (P.real {ω | (1 - c₁) * ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖}) ≤
      (-1 + η / 2) * ((n : ℝ) * bahadurSlopeReal ((1 - c₁) * ε) θ) :=
    (div_le_iff₀ hn1b_pos).mp hmle_ioo.2.le
  have hmle_exp1 : P.real {ω | (1 - c₁) * ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤
      Real.exp ((-1 + η / 2) * ((n : ℝ) * bahadurSlopeReal ((1 - c₁) * ε) θ)) :=
    (Real.log_le_iff_le_exp hmle_pos).mp hmle_log
  have hrate2 : (-1 + η / 2) * ((n : ℝ) * bahadurSlopeReal ((1 - c₁) * ε) θ) ≤
      (n : ℝ) * bahadurSlopeReal ε θ * (-1 + 3 * η / 4) := by
    have hmul := mul_le_mul_of_nonneg_left hratio_lt.le hnb_pos.le
    have hlhs : (n : ℝ) * bahadurSlopeReal ε θ *
        ((-1 + η / 2) * (bahadurSlopeReal ((1 - c₁) * ε) θ / bahadurSlopeReal ε θ)) =
        (-1 + η / 2) * ((n : ℝ) * bahadurSlopeReal ((1 - c₁) * ε) θ) := by
      field_simp [hb_pos.ne']
    nlinarith only [hmul, hlhs, hnb_pos, hη]
  have hmle_exp : P.real {ω | (1 - c₁) * ε < ‖(cauchyMLE X n ω : ℂ) - (θ : ℂ)‖} ≤
      Real.exp ((n : ℝ) * bahadurSlopeReal ε θ * (-1 + 3 * η / 4)) :=
    hmle_exp1.trans (Real.exp_le_exp.mpr hrate2)
  have htot : P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} ≤
      (max C_d 1 + 1) * Real.exp ((n : ℝ) * bahadurSlopeReal ε θ * (-1 + 3 * η / 4)) := by
    have hu := (measureReal_mono (μ := P) hsub_ev).trans (measureReal_union_le (μ := P) _ _)
    linarith only [hu, hdiff_exp, hmle_exp]
  have hZ_pos : 0 < P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} :=
    oneStepEstimator_tail_prob_pos hf θ hn1 hε_pos.le hind hlaw
  have hC_tot_pos : 0 < max C_d 1 + 1 := by positivity
  have hlog_ub : Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) ≤
      Real.log (max C_d 1 + 1) + (n : ℝ) * bahadurSlopeReal ε θ * (-1 + 3 * η / 4) := by
    calc Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖})
      _ ≤ Real.log ((max C_d 1 + 1) *
          Real.exp ((n : ℝ) * bahadurSlopeReal ε θ * (-1 + 3 * η / 4))) :=
        Real.log_le_log hZ_pos htot
      _ = Real.log (max C_d 1 + 1) + (n : ℝ) * bahadurSlopeReal ε θ * (-1 + 3 * η / 4) := by
        rw [Real.log_mul hC_tot_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hdiv_ub : Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
        ((n : ℝ) * bahadurSlopeReal ε θ) ≤
      Real.log (max C_d 1 + 1) / ((n : ℝ) * bahadurSlopeReal ε θ) + (-1 + 3 * η / 4) := by
    refine (div_le_div_of_nonneg_right hlog_ub hnb_pos.le).trans_eq ?_
    field_simp [hnb_pos.ne']
  linarith only [hdiv_ub, hn_log]

/-- Consistency in probability of `oneStepTuple U f` under every `cauchyUHP θ'`, deduced from a
single parameter `HasExpMoment θ f` via `HasExpMoment.mono_theta` and Eq. (6.6). -/
theorem tendsto_oneStepTuple_dist_gt_zero {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ₀ : ℍ} (hexp₀ : HasExpMoment θ₀ f)
    (θ' : ℍ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ').real
        {x | δ < ‖oneStepTuple U f x - (θ' : ℂ)‖}) atTop (𝓝 0) := by
  let P' : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ cauchyUHP θ'
  let X' : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hind' : iIndepFun X' P' :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ cauchyUHP θ')
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hlaw' : ∀ j, HasLaw (X' j) (cauchyUHP θ') P' := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      MeasureTheory.Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ cauchyUHP θ') j⟩
  have hpi_eq : ∀ n : ℕ,
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ').real
          {x | δ < ‖oneStepTuple U f x - (θ' : ℂ)‖} =
        P'.real {ω | δ < ‖oneStepEstimator U f X' n ω - (θ' : ℂ)‖} := by
    intro n
    have hopen : IsOpen {z : ℂ | δ < ‖z - (θ' : ℂ)‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    exact (oneStep_measureReal_eq_pi hf θ' n hind' hlaw' hopen.measurableSet).symm
  simp_rw [hpi_eq]
  have hexp' : HasExpMoment θ' f := hexp₀.mono_theta hf θ'
  rcases oneStepEstimator_sub_cauchyMLE_subexponential hf θ' hexp' hind' hlaw' with
    ⟨c, hc_pos, ε₀, hε₀_pos, hdiff_tail⟩
  let δ' : ℝ := min (δ / 2) (ε₀ / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos hε₀_pos)
  have hδ'_mem : δ' ∈ Set.Ioo 0 ε₀ :=
    ⟨hδ'_pos, (min_le_right _ _).trans_lt (half_lt_self hε₀_pos)⟩
  rcases hdiff_tail δ' hδ'_mem with ⟨C_d, hC_d_pos, hdiff_n⟩
  rcases cauchyMLE_dist_ge_bound θ' hδ'_pos hind' hlaw' with ⟨β, hβ, C_m, hC_m_pos, hmle_n⟩
  have htend1 : Tendsto (fun n : ℕ ↦ C_d * Real.exp (-c * (n : ℝ) * δ')) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℝ ↦ (-c * δ') * n) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id
    have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) * δ')) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (hlin.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        ring_nf
    simpa only [mul_zero] using (tendsto_const_nhds (x := C_d)).mul hexp1
  have htend2 : Tendsto (fun n : ℕ ↦ C_m * β ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C_m)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using htend1.add htend2)
  have hsub : {ω | δ < ‖oneStepEstimator U f X' n ω - (θ' : ℂ)‖} ⊆
      {ω | δ' < ‖oneStepEstimator U f X' n ω - (cauchyMLE X' n ω : ℂ)‖} ∪
        {ω | δ' ≤ ‖(cauchyMLE X' n ω : ℂ) - (θ' : ℂ)‖} := by
    intro ω hω
    by_contra hnot
    rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_lt, not_le] at hnot
    have htri : ‖oneStepEstimator U f X' n ω - (θ' : ℂ)‖ ≤
        ‖oneStepEstimator U f X' n ω - (cauchyMLE X' n ω : ℂ)‖ +
          ‖(cauchyMLE X' n ω : ℂ) - (θ' : ℂ)‖ := by
      have h := norm_add_le (oneStepEstimator U f X' n ω - (cauchyMLE X' n ω : ℂ))
        ((cauchyMLE X' n ω : ℂ) - (θ' : ℂ))
      rwa [sub_add_sub_cancel] at h
    have hω' : δ < ‖oneStepEstimator U f X' n ω - (θ' : ℂ)‖ := hω
    linarith [min_le_left (δ / 2) (ε₀ / 2)]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add (hdiff_n n) (hmle_n n))

private theorem oneStep_bahadur_lower_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      -1 - η < Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
        ((n : ℝ) * bahadurSlopeReal ε θ) := by
  filter_upwards [self_mem_nhdsWithin] with ε (hε_pos : 0 < ε)
  have him : 0 < θ.im := θ.im_pos
  have hb_pos : 0 < bahadurSlopeReal ε θ := by
    rw [bahadurSlopeReal_eq θ hε_pos.le]
    exact Real.log_pos (by linarith [show 0 < ε ^ 2 / (4 * θ.im * (θ.im + ε)) by positivity])
  have hbgz := bahadur_gupta_zabell_lower_bound
    (T := fun n x ↦ oneStepTuple U f x) (fun n ↦ measurable_oneStepTuple hf n)
    (fun θ' _ hδ ↦ tendsto_oneStepTuple_dist_gt_zero hf hexp θ' hδ) θ hε_pos
  have hb_ereal : -(bahadurSlope ε θ : EReal) = ((-bahadurSlopeReal ε θ : ℝ) : EReal) := by
    rw [bahadurSlope_eq θ hε_pos.le, ← bahadurSlopeReal_eq θ hε_pos.le,
      EReal.coe_ennreal_ofReal, max_eq_left hb_pos.le, EReal.coe_neg]
  have hlt_liminf : ((-(1 + η) * bahadurSlopeReal ε θ : ℝ) : EReal) <
      liminf (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((Measure.pi fun _ : Fin n ↦ cauchyUHP θ)
            {x | ε < ‖oneStepTuple U f x - (θ : ℂ)‖})) atTop := by
    refine lt_of_lt_of_le ?_ hbgz
    rw [hb_ereal, EReal.coe_lt_coe_iff]
    nlinarith
  have hev_lb := Filter.eventually_lt_of_lt_liminf hlt_liminf
  have hopen_ε : IsOpen {z : ℂ | ε < ‖z - (θ : ℂ)‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  filter_upwards [eventually_ge_atTop 1, hev_lb] with n hn1 hlb_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnb_pos : 0 < (n : ℝ) * bahadurSlopeReal ε θ := mul_pos hn_pos hb_pos
  have hprob_pos : 0 < P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} :=
    oneStepEstimator_tail_prob_pos hf θ hn1 hε_pos.le hind hlaw
  have hmeas_eq : (Measure.pi fun _ : Fin n ↦ cauchyUHP θ)
        {x | ε < ‖oneStepTuple U f x - (θ : ℂ)‖} =
      P {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} := by
    have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
    have hpi : HasLaw (fun ω (j : Fin n) ↦ X j ω) (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) P :=
      (hind.precomp Fin.val_injective).hasLaw_pi fun j ↦ hlaw j
    have hmeas : MeasurableSet {x : Fin n → ℝ | ε < ‖oneStepTuple U f x - (θ : ℂ)‖} :=
      measurable_oneStepTuple hf n hopen_ε.measurableSet
    have hpre : {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} =
        (fun ω (j : Fin n) ↦ X j ω) ⁻¹' {x | ε < ‖oneStepTuple U f x - (θ : ℂ)‖} := by
      ext ω; simp [oneStepEstimator_apply, oneStepTuple_apply]
    rw [hpre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hmeas, hpi.map_eq]
  rw [hmeas_eq, ENNReal.log_pos_real' hprob_pos, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlb_n
  rw [lt_div_iff₀ hnb_pos]
  have hmul := mul_lt_mul_of_pos_left hlb_n hn_pos
  have hmul_rhs :
      (n : ℝ) * ((n : ℝ)⁻¹ * Real.log (P {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}).toReal) =
        Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) := by
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]; rfl
  have hmul_lhs : (n : ℝ) * (-(1 + η) * bahadurSlopeReal ε θ) =
      (-1 - η) * ((n : ℝ) * bahadurSlopeReal ε θ) := by ring
  linarith

/-- Convergence to `-1` of both `liminf_{n → ∞}` and `limsup_{n → ∞}` of the real Bahadur ratio
for `oneStepEstimator` under `HasExpMoment θ f`. -/
theorem tendsto_liminf_and_limsup_oneStepEstimator_bahadur {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
            ((n : ℝ) * bahadurSlopeReal ε θ)) atTop)
        (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
            ((n : ℝ) * bahadurSlopeReal ε θ)) atTop)
        (𝓝[>] 0) (𝓝 (-1)) := by
  let a : ℝ → ℕ → ℝ := fun ε n ↦
    Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
      ((n : ℝ) * bahadurSlopeReal ε θ)
  have hboth : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |liminf (a ε) atTop - (-1)| < δ ∧ |limsup (a ε) atTop - (-1)| < δ := by
    intro δ hδ
    have hup := eventually_oneStepEstimator_bahadur_ratio_lt hf θ hexp hind hlaw (half_pos hδ)
    have hdn := oneStep_bahadur_lower_eventually hf θ hexp hind hlaw (half_pos hδ)
    filter_upwards [hup, hdn] with ε hev_up hev_dn
    have hev := hev_dn.and hev_up
    have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (a ε) :=
      ⟨-1 + δ / 2, eventually_map.mpr (hev.mono fun _ h ↦ h.2.le)⟩
    have hbdd_dn : IsBoundedUnder (· ≥ ·) atTop (a ε) :=
      ⟨-1 - δ / 2, eventually_map.mpr (hev.mono fun _ h ↦ h.1.le)⟩
    have hcob_ge : IsCoboundedUnder (· ≥ ·) atTop (a ε) := hbdd_up.isCoboundedUnder_flip
    have hcob_le : IsCoboundedUnder (· ≤ ·) atTop (a ε) :=
      isCoboundedUnder_le_of_eventually_le atTop (hev.mono fun _ h ↦ h.1.le)
    have hli_ge : -1 - δ / 2 ≤ liminf (a ε) atTop :=
      le_liminf_of_le hcob_ge (hev.mono fun _ h ↦ h.1.le)
    have hls_le : limsup (a ε) atTop ≤ -1 + δ / 2 :=
      limsup_le_of_le hcob_le (hev.mono fun _ h ↦ h.2.le)
    have hli_le_ls : liminf (a ε) atTop ≤ limsup (a ε) atTop :=
      liminf_le_limsup hbdd_up hbdd_dn
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ (hboth δ hδ).mono fun _ h ↦ h.1,
    Metric.tendsto_nhds.mpr fun δ hδ ↦ (hboth δ hδ).mono fun _ h ↦ h.2⟩

/-- **Theorem 4.1 (`\label{main}`, printed `Real.log` upper bound)**: for every quasi-arithmetic
generator `f` satisfying `HasExpMoment θ f`,
`limsup_{ε → 0⁺} limsup_{n → ∞} log P(‖Z_n - θ‖ > ε) / (n b(ε, θ)) ≤ -1`. -/
theorem bahadur_upper_bound_oneStepEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hexp : HasExpMoment θ f) {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ)) atTop) (𝓝[>] 0) ≤ -1 :=
  (tendsto_liminf_and_limsup_oneStepEstimator_bahadur hf θ hexp hind hlaw).2.limsup_eq.le

/-- **Exact Bahadur efficiency (`= -1`) of `oneStepEstimator`** under `HasExpMoment θ f`. -/
theorem bahadur_efficiency_oneStepEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hexp : HasExpMoment θ f) {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ)) atTop) (𝓝[>] 0) = -1 :=
  (tendsto_liminf_and_limsup_oneStepEstimator_bahadur hf θ hexp hind hlaw).2.limsup_eq

/-- `EReal` convergence to `-1` of `liminf_{n → ∞}` and `limsup_{n → ∞}` of the Bahadur ratio
for `oneStepEstimator`. -/
theorem tendsto_liminf_and_limsup_oneStepEstimator_bahadur_ereal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto
        (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
          ((((n : ℝ) * bahadurSlopeReal ε θ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) ∧
      Tendsto
        (fun ε : ℝ ↦ limsup (fun n : ℕ ↦
          ((((n : ℝ) * bahadurSlopeReal ε θ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖})) atTop)
        (𝓝[>] 0) (𝓝 (-1 : EReal)) := by
  let a : ℝ → ℕ → ℝ := fun ε n ↦
    Real.log (P.real {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
      ((n : ℝ) * bahadurSlopeReal ε θ)
  let A : ℝ → ℕ → EReal := fun ε n ↦
    ((((n : ℝ) * bahadurSlopeReal ε θ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖})
  have heq_ev : ∀ {ε : ℝ}, 0 < ε → (fun n ↦ A ε n) =ᶠ[atTop] fun n ↦ ((a ε n : ℝ) : EReal) := by
    intro ε hε
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp := oneStepEstimator_tail_prob_pos hf θ hn hε.le hind hlaw
    dsimp [A, a]
    rw [ENNReal.log_pos_real' hp, ← EReal.coe_mul, inv_mul_eq_div]
    rfl
  have hboth : ∀ {s : Set EReal}, s ∈ 𝓝 (-1 : EReal) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), liminf (A ε) atTop ∈ s ∧ limsup (A ε) atTop ∈ s := by
    intro s hs
    have h1 : ((-1 : ℝ) : EReal) = (-1 : EReal) := by norm_num
    have hs_real : ((↑) : ℝ → EReal) ⁻¹' s ∈ 𝓝 (-1 : ℝ) := by
      refine EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.preimage_mem_nhds ?_
      simpa [h1] using hs
    rcases Metric.mem_nhds_iff.mp hs_real with ⟨δ, hδ, hball⟩
    filter_upwards [self_mem_nhdsWithin,
        oneStep_bahadur_lower_eventually hf θ hexp hind hlaw (half_pos hδ),
        eventually_oneStepEstimator_bahadur_ratio_lt hf θ hexp hind hlaw (half_pos hδ)]
      with ε (hε : 0 < ε) hev_dn hev_up
    have hevA : ∀ᶠ n : ℕ in atTop,
        ((-1 - δ / 2 : ℝ) : EReal) ≤ A ε n ∧ A ε n ≤ ((-1 + δ / 2 : ℝ) : EReal) := by
      filter_upwards [heq_ev hε, hev_dn, hev_up] with n hn_eq hn_dn hn_up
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
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hx_ls_ball : x_ls ∈ Metric.ball (-1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact ⟨hball hx_li_ball, hball hx_ls_ball⟩
  exact ⟨tendsto_nhds.mpr fun s ho hs ↦ (hboth (ho.mem_nhds hs)).mono fun _ h ↦ h.1,
    tendsto_nhds.mpr fun s ho hs ↦ (hboth (ho.mem_nhds hs)).mono fun _ h ↦ h.2⟩

/-- **Theorem 4.1 (`\label{main}`, `EReal` formulation)**:
`limsup_{ε → 0⁺} limsup_{n → ∞} ((n b(ε, θ))⁻¹ : EReal) * ENNReal.log P(‖Z_n - θ‖ > ε) ≤ -1`
(in fact equal to `-1`). -/
theorem limsup_limsup_oneStepEstimator_bahadur_ereal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        ((((n : ℝ) * bahadurSlopeReal ε θ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖})) atTop)
      (𝓝[>] 0) ≤ (-1 : EReal) :=
  (tendsto_liminf_and_limsup_oneStepEstimator_bahadur_ereal hf θ hexp hind hlaw).2.limsup_eq.le

/-- Unconditional exact Bahadur optimality (`= -1`) of `oneStepEstimator` for `shiftedLogGen γ`
(`γ ∈ closedUHP`). -/
theorem bahadur_efficiency_oneStepEstimator_shiftedLogGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℂ} (hγ : γ ∈ closedUHP) (θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω |
          ε < ‖oneStepEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X n ω - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_oneStepEstimator (isQuasiArithmeticGenerator_shiftedLogGen hγ) θ
    (hasExpMoment_shiftedLogGen hγ θ) hind hlaw

/-- Unconditional exact Bahadur optimality (`= -1`) of `oneStepEstimator` for `cayleyGen β`
(`β ∈ ℍ`). -/
theorem bahadur_efficiency_oneStepEstimator_cayleyGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β θ : ℍ) {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖oneStepEstimator {z : ℂ | -(3 * β.im / 4) < z.im}
          (cayleyGen β) X n ω - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_oneStepEstimator (isQuasiArithmeticGenerator_cayleyGen β) θ
    (hasExpMoment_cayleyGen β θ) hind hlaw

/-- Unconditional exact Bahadur optimality (`= -1`) of `oneStepEstimator` for `shiftedInvGen γ`
(`γ ∈ ℍ`). -/
theorem bahadur_efficiency_oneStepEstimator_shiftedInvGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (γ θ : ℍ) {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    limsup (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < ‖oneStepEstimator {z : ℂ | -(3 * γ.im / 4) < z.im}
          (shiftedInvGen γ) X n ω - (θ : ℂ)‖}) /
          ((n : ℝ) * bahadurSlopeReal ε θ)) atTop) (𝓝[>] 0) = -1 :=
  bahadur_efficiency_oneStepEstimator (isQuasiArithmeticGenerator_shiftedInvGen γ) θ
    (hasExpMoment_shiftedInvGen γ θ) hind hlaw

end Papers.arxiv_2104_06112
