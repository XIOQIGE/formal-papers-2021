module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Non-Parametric Quickest Mean Change Detection", arXiv:2108.11348 (v1),
   https://arxiv.org/abs/2108.11348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11348.MCTDelayLemmas

import PaperLib.Probability.Concentration.Hoeffding

/-!
# Asymptotic Delay Optimality of the Mean-Change Test

This module formalizes Theorem 3.6 (`\label{mct:delay,est_stat}`) and the accompanying small-`Δ`
remark (`R₀ → 1`) from Section III-C.2 of Yuchen Liang and Venugopal V. Veeravalli,
*Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`).

## Main declarations

- `mct_wadd_le`: non-asymptotic non-stationary Lorden delay upper bound
  `WADD(P₀, P₁, τ(b)) ≤ (b + 1) / Δ` via `sprt_finite`, `walds_non_stat`, and `ν = 1` shift
  dominance.
- `mct_wadd_ge_of_stationary_eq`: direct Hoeffding delay lower bound
  `(1 - ε) * b / Δ ≤ WADD(P₀, P₁_star, τ(b))` for stationary `P₁_star` with mean `η`.
- `dirac_mem_boundedMeanThresholdClass`: membership and mean of `Measure.dirac η` in
  `boundedMeanThresholdClass η`.
- `mct_delay`: Theorem 3.6 (`\label{mct:delay,est_stat}`), characterizing the asymptotic worst-case
  delay `|ln α| * σ₀Sq / (2 * Δ^2 * R₀^2)` across both non-stationary post-change sequences in
  `boundedMeanThresholdClass η` and stationary mean-`η` sequences.
- `mct_delay_remark_smallDelta`: Section III-C.2 Remark (lines 752–758) showing `R₀ → 1` and
  convergence of the delay coefficient to `σ₀Sq / (2 * Δ^2)` as `Δ → 0+`.

## Source correspondence

From `amain.tex` (`arXiv:2108.11348v1`):

- Section III-C.2 Theorem 3.6 (`\label{mct:delay,est_stat}`, lines 697–728): `mct_wadd_le`,
  `mct_wadd_ge_of_stationary_eq`, `mct_delay`.
- Section III-C.2 Remark (lines 752–758): `mct_delay_remark_smallDelta`.

## Formalization Notes

None in this module (the stationary lower bound in `mct_delay` is proved directly via Hoeffding's
inequality without external renewal black boxes).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11348

private lemma coe_nat_eq_some : ∀ n : ℕ, (n : WithTop ℕ) = WithTop.some n
  | 0 => rfl
  | k + 1 => by rw [Nat.cast_succ, coe_nat_eq_some k]; rfl

private lemma r0Param_pos_of_pos (μ₀ : ℝ) {σ₀Sq Δ : ℝ} (hσ : 0 < σ₀Sq) (hΔ : 0 < Δ) :
    0 < r0Param μ₀ σ₀Sq Δ := by
  rw [r0Param_def]
  have hmax : 0 ≤ max μ₀ (1 - μ₀) := by
    by_cases h : 0 ≤ μ₀
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (by linarith)
  exact div_pos hσ (by positivity)

/-! ### Theorem 3.6 (`\label{mct:delay,est_stat}`): MCT worst-case delay -/

section Theorem36

/-- Non-asymptotic MCT worst-case delay upper bound: for
`∀ t, P₁ t ∈ boundedMeanThresholdClass η`, `0 ≤ μ₀ + η`, `μ₀ < η`, and `0 < b`,
`wadd (fun _ ↦ P₀) P₁ (mctRule μ₀ η b) ≤ ofReal ((b + 1) / Δ)`. -/
theorem mct_wadd_le {μ₀ η b : ℝ} {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {P₁ : ℕ → Measure ℝ} (hP₁ : ∀ t, P₁ t ∈ boundedMeanThresholdClass η)
    (hsum_nn : 0 ≤ μ₀ + η) (hη : μ₀ < η) (hb : 0 < b) :
    wadd (fun _ ↦ P₀) P₁ (mctRule μ₀ η b) ≤ ENNReal.ofReal ((b + 1) / deltaGap μ₀ η) := by
  have _ : ∀ k, IsProbabilityMeasure (P₁ k) :=
    fun k ↦ (mem_boundedMeanThresholdClass_iff.mp (hP₁ k)).1
  let Δ := deltaGap μ₀ η
  have hΔ : 0 < Δ := by dsimp [Δ]; rw [deltaGap_def]; linarith
  have harl_one_le : ∀ Q₁ : ℕ → Measure ℝ, (∀ t, Q₁ t ∈ boundedMeanThresholdClass η) →
      arl (changePointMeasure (fun _ ↦ P₀) Q₁ 1) (mctRule μ₀ η b) ≤
        ENNReal.ofReal ((b + 1) / Δ) := by
    intro Q₁ hQ₁
    have _ : ∀ k, IsProbabilityMeasure (Q₁ k) :=
      fun k ↦ (mem_boundedMeanThresholdClass_iff.mp (hQ₁ k)).1
    let P := changePointMeasure (fun _ ↦ P₀) Q₁ 1
    let Z := mctIncrement μ₀ η
    have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ measurable_mctIncrement μ₀ η k
    have hindep : iIndepFun Z P := mctIncrement_iIndepFun (fun _ ↦ P₀) Q₁ μ₀ η
    have hZ_supp : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Icc (-((μ₀ + η) / 2)) (1 - (μ₀ + η) / 2) :=
      fun k ↦ mctIncrement_ae_mem_Icc hQ₁ k
    have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦ by
      refine Integrable.of_bound (hZ_meas k).aestronglyMeasurable (1 + (μ₀ + η) / 2) ?_
      filter_upwards [hZ_supp k] with ω hω
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hZ_mean : ∀ k, Δ ≤ ∫ ω, Z k ω ∂P := fun k ↦ by
      change Δ ≤ ∫ ω, mctIncrement μ₀ η k ω ∂changePointMeasure (fun _ ↦ P₀) Q₁ 1
      rw [mctIncrement_integral_eq hQ₁ k]
      dsimp [Δ]; rw [deltaGap_def]
      linarith [(mem_boundedMeanThresholdClass_iff.mp (hQ₁ k)).2.2]
    have hZ_L1 : ∃ C : ℝ, ∀ k, ∫ ω, |Z k ω| ∂P ≤ C := by
      refine ⟨1 + (μ₀ + η) / 2, fun k ↦ ?_⟩
      have hle : (fun ω ↦ |Z k ω|) ≤ᵐ[P] fun _ ↦ 1 + (μ₀ + η) / 2 := by
        filter_upwards [hZ_supp k] with ω hω
        rw [abs_le]; exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
      simpa using integral_mono_ae (hZ_int k).abs (integrable_const _) hle
    have hT_st : IsStoppingTime (prefixFiltration Z hZ_meas) (mctRule μ₀ η b) := by
      rw [mctRule_def]
      exact isStoppingTime_cusumStoppingTime
        (fun n ↦ (measurable_prefixFiltration_succ Z hZ_meas n).stronglyMeasurable) b
    obtain ⟨harl_ne_top, hae_fin, _⟩ := sprt_finite (P₀ := fun _ ↦ P₀) hQ₁ hη hb
    have harl_lt : ∫⁻ ω, ENat.toENNReal (mctRule μ₀ η b ω) ∂P ≠ ⊤ := by
      simpa only [arl_def] using harl_ne_top
    obtain ⟨hS_int, hwald⟩ := walds_non_stat hZ_meas hindep hZ_int hZ_mean hZ_L1 hT_st harl_lt
    have hS_ae_le : ∀ᵐ ω ∂P, stoppedValue (partialSumProcess Z) (mctRule μ₀ η b) ω ≤ b + 1 := by
      filter_upwards [hae_fin, ae_all_iff.mpr hZ_supp] with ω hfin hsupp
      have h1 : (1 : WithTop ℕ) ≤ mctRule μ₀ η b ω := by
        rw [mctRule_def]; exact one_le_cusumStoppingTime hb ω
      lift mctRule μ₀ η b ω to ℕ using hfin with m hm'
      have hm : mctRule μ₀ η b ω = (m : WithTop ℕ) := hm'.symm.trans (coe_nat_eq_some m).symm
      have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp h1
      have hlt : (((m - 1 : ℕ) : WithTop ℕ)) < mctRule μ₀ η b ω := by
        rw [hm]; exact WithTop.coe_lt_coe.mpr (Nat.sub_lt hm1 Nat.zero_lt_one)
      have hW_lt : mctProcess μ₀ η (m - 1) ω < b := by
        rw [mctProcess_def]
        exact cusumProcess_lt_of_lt_cusumStoppingTime (mctRule_def _ _ _ ▸ hlt)
      have hS_pred_le : partialSumProcess Z (m - 1) ω ≤ mctProcess μ₀ η (m - 1) ω := by
        rw [mctProcess_def, partialSumProcess_def]
        exact sum_range_le_cusumProcess Z (m - 1) ω
      have huntop : (mctRule μ₀ η b ω).untopA = m := by
        rw [hm]; rfl
      have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
      have hval : stoppedValue (partialSumProcess Z) (mctRule μ₀ η b) ω =
          partialSumProcess Z (m - 1) ω + Z (m - 1) ω := by
        change partialSumProcess Z (mctRule μ₀ η b ω).untopA ω = _
        conv_lhs => rw [huntop, ← hsub, partialSumProcess_succ]
      have hZm : Z (m - 1) ω ≤ 1 := by linarith [(hsupp (m - 1)).2]
      linarith
    have hES_le : ∫ ω, stoppedValue (partialSumProcess Z) (mctRule μ₀ η b) ω ∂P ≤ b + 1 := by
      simpa using integral_mono_ae hS_int (integrable_const (b + 1)) hS_ae_le
    have htoReal : (arl P (mctRule μ₀ η b)).toReal ≤ (b + 1) / Δ := by
      rw [arl_def]
      exact (le_div_iff₀' hΔ).mpr (hwald.trans hES_le)
    rw [← ENNReal.ofReal_toReal harl_ne_top]
    exact ENNReal.ofReal_le_ofReal htoReal
  rw [wadd_def]
  refine iSup₂_le fun ν hν ↦ ?_
  have hg_meas : Measurable fun x : ℝ ↦ x - (μ₀ + η) / 2 := measurable_id.sub measurable_const
  have hle_shift := condDelayEssSup_cusumStoppingTime_le_arl_one hg_meas b (fun _ ↦ P₀) P₁ hν
  have hmct_eq : mctRule μ₀ η b =
      cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ (fun x : ℝ ↦ x - (μ₀ + η) / 2) (ω n)) b := by
    rw [mctRule_def]
    congr 1; funext n ω
    exact mctIncrement_apply μ₀ η n ω
  rw [← hmct_eq] at hle_shift
  exact hle_shift.trans (harl_one_le (fun j ↦ P₁ (ν - 1 + j)) fun j ↦ hP₁ _)

/-- Hoeffding delay lower bound for stationary `P₁_star ∈ boundedMeanThresholdClass η` with
exact mean `∫ x, x ∂P₁_star = η`. -/
theorem mct_wadd_ge_of_stationary_eq {μ₀ η ε : ℝ} {P₀ P₁_star : Measure ℝ}
    [IsProbabilityMeasure P₀] (hP₁ : P₁_star ∈ boundedMeanThresholdClass η)
    (hmean₁ : ∫ x, x ∂P₁_star = η) (hη : μ₀ < η) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ b in atTop,
      ENNReal.ofReal ((1 - ε) * b / deltaGap μ₀ η) ≤
        wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η b) := by
  have _ : IsProbabilityMeasure P₁_star := (mem_boundedMeanThresholdClass_iff.mp hP₁).1
  let P := changePointMeasure (fun _ ↦ P₀) (fun _ ↦ P₁_star) 1
  let Z := mctIncrement μ₀ η
  let Δ := deltaGap μ₀ η
  have hΔ : 0 < Δ := by dsimp [Δ]; rw [deltaGap_def]; linarith
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let c : ℝ := 2 * δ ^ 2 * Δ / (1 - δ)
  have hc : 0 < c := by positivity
  have hpoly_lim : Tendsto (fun b : ℝ ↦
      ((1 - δ) * b / Δ + 1) ^ 2 * Real.exp (-c * b)) atTop (𝓝 0) := by
    let g : ℝ → ℝ := fun u ↦ (u + 1) ^ 2 * Real.exp (-u)
    have h2 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hg_eq : g = fun u ↦
        u ^ 2 * Real.exp (-u) + 2 * (u * Real.exp (-u)) + Real.exp (-u) := by
      funext u; dsimp [g]; ring
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      rw [hg_eq]
      simpa using (h2.add (h1.const_mul 2)).add h0
    have hl : Tendsto (fun b : ℝ ↦ c * b) atTop atTop :=
      tendsto_id.const_mul_atTop hc
    have hlim_sub := (hg_lim.comp hl).const_mul (((1 - δ) / Δ / c + 1) ^ 2)
    simp only [mul_zero] at hlim_sub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sub
      (eventually_atTop.mpr ⟨0, fun _ _ ↦ by positivity⟩) (eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩)
    have hlin : (1 - δ) * b / Δ + 1 ≤ ((1 - δ) / Δ / c + 1) * (c * b + 1) := by
      have hcalc : ((1 - δ) / Δ / c + 1) * (c * b + 1) - ((1 - δ) * b / Δ + 1) =
          (1 - δ) / Δ / c + c * b := by
        field_simp [hc.ne', hΔ.ne']; ring
      have hnn : 0 ≤ (1 - δ) / Δ / c + c * b := by positivity
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    rw [mul_pow] at hsq
    calc ((1 - δ) * b / Δ + 1) ^ 2 * Real.exp (-c * b)
        ≤ (((1 - δ) / Δ / c + 1) ^ 2 * (c * b + 1) ^ 2) * Real.exp (-c * b) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = ((1 - δ) / Δ / c + 1) ^ 2 * g (c * b) := by
          dsimp [g]; ring_nf
  have hev_prob := hpoly_lim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  have hev_b : ∀ᶠ b : ℝ in atTop, 4 * Δ / (ε * (1 - δ)) ≤ b := eventually_ge_atTop _
  have hev_b1 : ∀ᶠ b : ℝ in atTop, 1 ≤ (1 - δ) * b / Δ :=
    ((tendsto_id.const_mul_atTop (div_pos h1δ hΔ)).congr fun b ↦ by
      dsimp [id]; ring).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_prob, hev_b, hev_b1] with
    b hb hpoly hb_big hb1
  let n : ℕ := Nat.floor ((1 - δ) * b / Δ)
  have hn_pos : 1 ≤ n := Nat.le_floor (by simpa using hb1)
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hindep : iIndepFun Z P := mctIncrement_iIndepFun (fun _ ↦ P₀) (fun _ ↦ P₁_star) μ₀ η
  have hmeas : ∀ k, AEMeasurable (Z k) P := fun k ↦ (measurable_mctIncrement μ₀ η k).aemeasurable
  have hmem : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Icc (-((μ₀ + η) / 2)) (1 - (μ₀ + η) / 2) :=
    fun k ↦ mctIncrement_ae_mem_Icc (fun _ ↦ hP₁) k
  have hmean_eq : ∀ k, ∫ ω, Z k ω ∂P = Δ := fun k ↦ by
    change ∫ ω, mctIncrement μ₀ η k ω ∂changePointMeasure (fun _ ↦ P₀) (fun _ ↦ P₁_star) 1 = Δ
    rw [mctIncrement_integral_eq (fun _ ↦ hP₁) k, hmean₁]
    dsimp [Δ]; rw [deltaGap_def]; ring
  let E : ℕ → ℕ → Set (ℕ → ℝ) := fun k t ↦
    {ω | δ * b ≤ ∑ i ∈ Finset.Ico k t, (Z i ω - ∫ ω', Z i ω' ∂P)}
  have hsub : {ω : ℕ → ℝ | mctRule μ₀ η b ω ≤ (n : WithTop ℕ)} ⊆
      ⋃ k ∈ Finset.range (n + 1), ⋃ t ∈ Finset.range (n + 1), E k t := by
    intro ω hω
    change mctRule μ₀ η b ω ≤ (n : WithTop ℕ) at hω
    rw [mctRule_def, cusumStoppingTime_le_iff] at hω
    obtain ⟨t, htn, hW⟩ := hω
    rw [cusumProcess_eq_sup'_sum_Ico] at hW
    obtain ⟨k, hk_range, hk_ge⟩ :=
      (Finset.le_sup'_iff Finset.nonempty_range_add_one).mp hW
    have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    have hkt_pos : k < t := by
      by_contra hge
      have hkt_eq : k = t := by omega
      rw [hkt_eq, Finset.Ico_self, Finset.sum_empty] at hk_ge
      linarith
    have hsum_mean : ∑ i ∈ Finset.Ico k t, ∫ ω', Z i ω' ∂P ≤ (1 - δ) * b := by
      simp_rw [hmean_eq]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcard_le : ((t - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : t - k ≤ n)
      have hn_le : (n : ℝ) ≤ (1 - δ) * b / Δ := Nat.floor_le (by positivity)
      calc ((t - k : ℕ) : ℝ) * Δ ≤ (n : ℝ) * Δ := mul_le_mul_of_nonneg_right hcard_le hΔ.le
        _ ≤ ((1 - δ) * b / Δ) * Δ := mul_le_mul_of_nonneg_right hn_le hΔ.le
        _ = (1 - δ) * b := div_mul_cancel₀ _ hΔ.ne'
    have hω_in : ω ∈ E k t := by
      change δ * b ≤ ∑ i ∈ Finset.Ico k t, (Z i ω - ∫ ω', Z i ω' ∂P)
      rw [Finset.sum_sub_distrib]; linarith
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), hω_in⟩⟩
  have hE_le : ∀ k t : ℕ, k ≤ n → t ≤ n → P.real (E k t) ≤ Real.exp (-c * b) := by
    intro k t _ htn
    by_cases hkt : k < t
    · have hhoeff := hoeffding_sum_sub_integral_ge_le (s := Finset.Ico k t)
        hindep (fun i _ ↦ hmeas i) (fun i _ ↦ hmem i)
        (by linarith : -((μ₀ + η) / 2) ≤ 1 - (μ₀ + η) / 2) (by positivity : 0 ≤ δ * b)
      have hcard_pos : (0 : ℝ) < (Finset.Ico k t).card := by
        rw [Nat.card_Ico]; exact Nat.cast_pos.mpr (by omega)
      have hcard_le : ((Finset.Ico k t).card : ℝ) ≤ (1 - δ) * b / Δ := by
        rw [Nat.card_Ico]
        exact (show ((t - k : ℕ) : ℝ) ≤ n by exact_mod_cast (by omega : t - k ≤ n)).trans
          (Nat.floor_le (by positivity))
      have hdiff_sq : (1 - (μ₀ + η) / 2 - -((μ₀ + η) / 2)) ^ 2 = (1 : ℝ) := by ring
      rw [hdiff_sq, mul_one] at hhoeff
      refine hhoeff.trans (Real.exp_le_exp.mpr ?_)
      rw [div_le_iff₀ hcard_pos]
      calc -2 * (δ * b) ^ 2 = -c * b * ((1 - δ) * b / Δ) := by
            dsimp [c]; field_simp [h1δ.ne', hΔ.ne']
        _ ≤ -c * b * ((Finset.Ico k t).card : ℝ) :=
            mul_le_mul_of_nonpos_left hcard_le (by nlinarith)
    · have hE_empty : E k t = ∅ := by
        ext ω; simp only [E, Finset.Ico_eq_empty_of_le (not_lt.mp hkt), Finset.sum_empty,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        positivity
      rw [hE_empty, measureReal_empty]
      exact (Real.exp_pos _).le
  have hP_le_union : P.real {ω : ℕ → ℝ | mctRule μ₀ η b ω ≤ (n : WithTop ℕ)} ≤ ε / 4 := by
    have h1 : P.real {ω : ℕ → ℝ | mctRule μ₀ η b ω ≤ (n : WithTop ℕ)} ≤
        ∑ k ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1), P.real (E k t) := by
      refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      exact Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    have h2 : ∑ k ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1), P.real (E k t) ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c * b) := by
      calc ∑ k ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1), P.real (E k t)
          ≤ ∑ _k ∈ Finset.range (n + 1), ∑ _t ∈ Finset.range (n + 1), Real.exp (-c * b) :=
            Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun t ht ↦
              hE_le k t (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c * b) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h3 : ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c * b) ≤
        ((1 - δ) * b / Δ + 1) ^ 2 * Real.exp (-c * b) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (Real.exp_pos _).le
      have hn_le : (n : ℝ) ≤ (1 - δ) * b / Δ := Nat.floor_le (by positivity)
      push_cast; linarith
    exact (h1.trans (h2.trans h3)).trans hpoly.le
  have hP_gt_ge : ENNReal.ofReal (1 - ε / 4) ≤
      P {ω : ℕ → ℝ | (n : WithTop ℕ) < mctRule μ₀ η b ω} := by
    have hm_le : MeasurableSet {ω : ℕ → ℝ | mctRule μ₀ η b ω ≤ (n : WithTop ℕ)} :=
      obsFiltration.le n _ ((isStoppingTime_mctRule μ₀ η b).measurableSet_le n)
    have hcompl : {ω : ℕ → ℝ | (n : WithTop ℕ) < mctRule μ₀ η b ω} =
        ({ω : ℕ → ℝ | mctRule μ₀ η b ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω; simp [not_le]
    have hreal_ge : 1 - ε / 4 ≤ P.real {ω : ℕ → ℝ | (n : WithTop ℕ) < mctRule μ₀ η b ω} := by
      rw [hcompl, measureReal_compl hm_le, probReal_univ]; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hreal_ge
  have harl_ge : ENNReal.ofReal ((n : ℝ) * (1 - ε / 4)) ≤ arl P (mctRule μ₀ η b) := by
    have hstep : (n : ℝ≥0∞) * P {ω | (n : WithTop ℕ) < mctRule μ₀ η b ω} ≤
        arl P (mctRule μ₀ η b) := by
      rw [arl_def, ← setLIntegral_const {ω | (n : WithTop ℕ) < mctRule μ₀ η b ω} (n : ℝ≥0∞)]
      refine (setLIntegral_mono' (obsFiltration.le n _
          ((isStoppingTime_mctRule μ₀ η b).measurableSet_gt n)) fun ω hω ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hω' : (n : WithTop ℕ) ≤ mctRule μ₀ η b ω := hω.le
      cases hτ : mctRule μ₀ η b ω with
      | top =>
        change (n : ℝ≥0∞) ≤ ENat.toENNReal (⊤ : ℕ∞)
        rw [ENat.toENNReal_top]
        exact le_top
      | coe m =>
        have hle : (n : WithTop ℕ) ≤ (m : WithTop ℕ) :=
          hω'.trans_eq (hτ.trans (coe_nat_eq_some m).symm)
        have hm_le : n ≤ m := WithTop.coe_le_coe.mp hle
        change (n : ℝ≥0∞) ≤ ENat.toENNReal (m : ℕ∞)
        rw [ENat.toENNReal_coe, Nat.cast_le]
        exact hm_le
    rw [ENNReal.ofReal_mul hn_real_pos.le, ENNReal.ofReal_natCast]
    exact (mul_le_mul_of_nonneg_left hP_gt_ge _root_.zero_le).trans hstep
  have h_n_ge : (1 - δ) * b / Δ - 1 ≤ n := by
    linarith [Nat.lt_floor_add_one ((1 - δ) * b / Δ)]
  have h_eps_ineq : (1 - ε) * b / Δ ≤ (n : ℝ) * (1 - ε / 4) := by
    have hb_ge : 4 * Δ / (ε * (1 - δ)) ≤ b := hb_big
    have hkey : 1 ≤ (ε / 4) * ((1 - δ) * b / Δ) := by
      have h1 : 4 * Δ ≤ ε * ((1 - δ) * b) := by
        have h' := (div_le_iff₀ (mul_pos hε h1δ)).mp hb_ge
        linarith
      have h2 : (1 - δ) * b / Δ * Δ = (1 - δ) * b := div_mul_cancel₀ _ hΔ.ne'
      nlinarith
    have hdiff : (1 - ε / 4) * ((1 - δ) * b / Δ - 1) - (1 - ε) * b / Δ =
        ((ε / 4) * ((1 - δ) * b / Δ) - 1) + (ε / 4) + (ε ^ 2 / 4) * (b / Δ) := by
      dsimp [δ]; ring
    have h_pos1 : 0 ≤ (1 - ε / 4) * ((1 - δ) * b / Δ - 1) - (1 - ε) * b / Δ := by
      rw [hdiff]
      have hsq : 0 ≤ (ε ^ 2 / 4) * (b / Δ) := by positivity
      linarith
    have h_mono : (1 - ε / 4) * ((1 - δ) * b / Δ - 1) ≤ (n : ℝ) * (1 - ε / 4) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h_n_ge (by linarith)
    linarith
  refine (ENNReal.ofReal_le_ofReal h_eps_ineq).trans (harl_ge.trans ?_)
  exact arl_one_le_wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η b)

/-- Stationary Dirac distribution `Measure.dirac η` lies in `boundedMeanThresholdClass η` with
exact mean `η` whenever `0 ≤ η ≤ 1`. -/
theorem dirac_mem_boundedMeanThresholdClass {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    Measure.dirac η ∈ boundedMeanThresholdClass η ∧ ∫ x, x ∂Measure.dirac η = η := by
  refine ⟨mem_boundedMeanThresholdClass_iff.mpr ⟨inferInstance, ?_, ?_⟩, ?_⟩
  · filter_upwards [(ae_dirac_iff measurableSet_Icc).mpr ⟨h0, h1⟩] with x hx; exact hx
  · simp
  · simp

private lemma tendsto_one_of_squeeze_nhdsGT (f : ℝ → ℝ)
    (hf : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ α in 𝓝[>] (0 : ℝ), 1 - ε ≤ f α ∧ f α ≤ 1 + ε) :
    Tendsto f (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε' := min (ε / 2) (1 / 2)
  filter_upwards [hf ε' ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩] with α hα
  rw [Real.dist_eq, abs_lt]
  have hle : ε' ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith

/-- **Theorem 3.6 (`mct_delay`, `\label{mct:delay,est_stat}`)**: under `[0, 1]`-bounded pre-change
law `P₀` with mean `μ₀ < η ≤ 1` and variance `0 < σ₀Sq`, if `b α → ∞` solves the threshold
equation `mctThresholdEq μ₀ σ₀Sq Δ (b α) = α`, then both the non-stationary supremum delay over
`boundedMeanThresholdClass η` and every stationary delay with mean `η` satisfy
`WADD(P₀, P₁, τ(b α)) / (|ln α| * σ₀Sq / (2 * Δ^2 * R₀^2)) → 1` as `α → 0+`. -/
theorem mct_delay {P₀ : Measure ℝ} [IsProbabilityMeasure P₀] {μ₀ η : ℝ}
    (hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1)
    (hmean : ∫ x, x ∂P₀ = μ₀) (hσ : 0 < variance id P₀) (hη : μ₀ < η) (hη1 : η ≤ 1)
    {b : ℝ → ℝ}
    (hb_eq : ∀ᶠ α in 𝓝[>] 0, mctThresholdEq μ₀ (variance id P₀) (deltaGap μ₀ η) (b α) = α)
    (hb_lim : Tendsto b (𝓝[>] 0) atTop) :
    let σ₀Sq := variance id P₀
    let Δ := deltaGap μ₀ η
    let R₀ := r0Param μ₀ σ₀Sq Δ
    let rate (α : ℝ) : ℝ := |Real.log α| * σ₀Sq / (2 * Δ ^ 2 * R₀ ^ 2)
    let worstWadd (α : ℝ) : ℝ≥0∞ := ⨆ (P₁ : ℕ → Measure ℝ)
      (_ : ∀ t, P₁ t ∈ boundedMeanThresholdClass η), wadd (fun _ ↦ P₀) P₁ (mctRule μ₀ η (b α))
    Tendsto (fun α ↦ (worstWadd α).toReal / rate α) (𝓝[>] 0) (𝓝 1) ∧
      ∀ P₁_star ∈ boundedMeanThresholdClass η, ∫ x, x ∂P₁_star = η →
        Tendsto (fun α ↦
          (wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η (b α))).toReal / rate α)
          (𝓝[>] 0) (𝓝 1) := by
  intro σ₀Sq Δ R₀ rate worstWadd
  have hΔ : 0 < Δ := by dsimp [Δ]; rw [deltaGap_def]; linarith
  have hR₀ : 0 < R₀ := r0Param_pos_of_pos μ₀ hσ hΔ
  have hμ₀_nn : 0 ≤ μ₀ := by
    rw [← hmean]
    exact integral_nonneg_of_ae (hsupp.mono fun _ hx ↦ hx.1)
  have hsum_nn : 0 ≤ μ₀ + η := by linarith
  have h_b_ratio : Tendsto (fun α : ℝ ↦ (b α / Δ) / rate α) (𝓝[>] 0) (𝓝 1) := by
    refine (thr_set2 hσ hΔ hb_eq hb_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
    have hlog_ne : |Real.log α| ≠ 0 := (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne).ne'
    dsimp [rate, R₀, Δ, σ₀Sq]
    rw [mctThresholdApprox_def]
    field_simp [hΔ.ne', hσ.ne', hR₀.ne', hlog_ne]
  have h_dirac := dirac_mem_boundedMeanThresholdClass (by linarith : 0 ≤ η) hη1
  have htend_stat : ∀ P₁_star ∈ boundedMeanThresholdClass η, ∫ x, x ∂P₁_star = η →
      Tendsto (fun α ↦
        (wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η (b α))).toReal / rate α)
        (𝓝[>] 0) (𝓝 1) := by
    intro P₁_star hP₁ hmean₁
    refine tendsto_one_of_squeeze_nhdsGT _ fun ε hε ↦ ?_
    let δ := ε / 2
    have hδ : 0 < δ := div_pos hε.1 two_pos
    have hδ1 : δ < 1 := by dsimp [δ]; linarith [hε.1, hε.2]
    have h_ge := (mct_wadd_ge_of_stationary_eq (P₀ := P₀) hP₁ hmean₁ hη hδ hδ1).filter_mono hb_lim
    have hr_lo : ∀ᶠ α in 𝓝[>] 0, (1 - ε) / (1 - δ) ≤ (b α / Δ) / rate α :=
      h_b_ratio.eventually (le_mem_nhds (by
        rw [div_lt_one (by linarith : 0 < 1 - δ)]; dsimp [δ]; linarith [hε.1, hε.2]))
    have hr_hi : ∀ᶠ α in 𝓝[>] 0, (b α / Δ) / rate α ≤ 1 + ε / 2 :=
      h_b_ratio.eventually (ge_mem_nhds (by linarith [hε.1]))
    have hb_inv : ∀ᶠ α in 𝓝[>] 0, 1 / (b α) ≤ (ε / 2) / (1 + ε / 2) :=
      (tendsto_const_nhds.div_atTop hb_lim).comp tendsto_id |>.eventually
        (ge_mem_nhds (div_pos (by linarith [hε.1]) (by linarith [hε.1])))
    filter_upwards [h_ge, hr_lo, hr_hi, hb_inv, hb_lim.eventually (eventually_gt_atTop 0),
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with
      α hα_ge hlo hhi hbinv hbα hα_ioo
    have hrate_pos : 0 < rate α := by
      have hlog_pos : 0 < |Real.log α| := abs_pos.mpr (Real.log_neg hα_ioo.1 hα_ioo.2).ne
      dsimp [rate]; positivity
    have h_le : wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η (b α)) ≤
        ENNReal.ofReal ((b α + 1) / Δ) :=
      mct_wadd_le (fun _ ↦ hP₁) hsum_nn hη hbα
    have htop : wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η (b α)) ≠ ⊤ :=
      (h_le.trans_lt ENNReal.ofReal_lt_top).ne
    have h_lo' : (1 - δ) * b α / Δ ≤
        (wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η (b α))).toReal := by
      have hm := ENNReal.toReal_mono htop hα_ge
      rwa [ENNReal.toReal_ofReal (by positivity)] at hm
    have h_hi' : (wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η (b α))).toReal ≤
        (b α + 1) / Δ := by
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at hm
    refine ⟨?_, ?_⟩
    · calc 1 - ε = ((1 - ε) / (1 - δ)) * (1 - δ) := by
            field_simp [(by linarith : 1 - δ ≠ 0)]
        _ ≤ ((b α / Δ) / rate α) * (1 - δ) := mul_le_mul_of_nonneg_right hlo (by linarith)
        _ = ((1 - δ) * b α / Δ) / rate α := by ring
        _ ≤ (wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η (b α))).toReal / rate α :=
            div_le_div_of_nonneg_right h_lo' hrate_pos.le
    · have h1_div_b : (b α + 1) / Δ = (b α / Δ) * (1 + 1 / b α) := by
        field_simp [hbα.ne', hΔ.ne']
      have hprod : (1 + ε / 2) * (1 + (ε / 2) / (1 + ε / 2)) = 1 + ε := by
        rw [mul_one_add, mul_div_cancel₀ _ (by linarith [hε.1] : 1 + ε / 2 ≠ 0)]; ring
      calc (wadd (fun _ ↦ P₀) (fun _ ↦ P₁_star) (mctRule μ₀ η (b α))).toReal / rate α
          ≤ ((b α + 1) / Δ) / rate α := div_le_div_of_nonneg_right h_hi' hrate_pos.le
        _ = ((b α / Δ) / rate α) * (1 + 1 / b α) := by rw [h1_div_b]; ring
        _ ≤ (1 + ε / 2) * (1 + (ε / 2) / (1 + ε / 2)) :=
            mul_le_mul hhi (by linarith) (by positivity) (by linarith [hε.1])
        _ = 1 + ε := hprod
  have htend_worst : Tendsto (fun α ↦ (worstWadd α).toReal / rate α) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_one_of_squeeze_nhdsGT _ fun ε hε ↦ ?_
    have h_stat_ev := (htend_stat (Measure.dirac η) h_dirac.1 h_dirac.2).eventually
      (Icc_mem_nhds (by linarith [hε.1] : 1 - ε < 1) (by linarith [hε.1] : 1 < 1 + ε))
    have hr_hi : ∀ᶠ α in 𝓝[>] 0, (b α / Δ) / rate α ≤ 1 + ε / 2 :=
      h_b_ratio.eventually (ge_mem_nhds (by linarith [hε.1]))
    have hb_inv : ∀ᶠ α in 𝓝[>] 0, 1 / (b α) ≤ (ε / 2) / (1 + ε / 2) :=
      (tendsto_const_nhds.div_atTop hb_lim).comp tendsto_id |>.eventually
        (ge_mem_nhds (div_pos (by linarith [hε.1]) (by linarith [hε.1])))
    filter_upwards [h_stat_ev, hr_hi, hb_inv, hb_lim.eventually (eventually_gt_atTop 0),
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with
      α hstat hhi hbinv hbα hα_ioo
    have hrate_pos : 0 < rate α := by
      have hlog_pos : 0 < |Real.log α| := abs_pos.mpr (Real.log_neg hα_ioo.1 hα_ioo.2).ne
      dsimp [rate]; positivity
    have h_le : worstWadd α ≤ ENNReal.ofReal ((b α + 1) / Δ) :=
      iSup₂_le fun P₁ hP₁ ↦ mct_wadd_le hP₁ hsum_nn hη hbα
    have htop : worstWadd α ≠ ⊤ := (h_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hdirac_le : wadd (fun _ ↦ P₀) (fun _ ↦ Measure.dirac η) (mctRule μ₀ η (b α)) ≤
        worstWadd α :=
      le_iSup₂_of_le (fun _ ↦ Measure.dirac η) (fun _ ↦ h_dirac.1) le_rfl
    have h_hi' : (worstWadd α).toReal ≤ (b α + 1) / Δ := by
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at hm
    have h1_div_b : (b α + 1) / Δ = (b α / Δ) * (1 + 1 / b α) := by
      field_simp [hbα.ne', hΔ.ne']
    have hprod : (1 + ε / 2) * (1 + (ε / 2) / (1 + ε / 2)) = 1 + ε := by
      rw [mul_one_add, mul_div_cancel₀ _ (by linarith [hε.1] : 1 + ε / 2 ≠ 0)]; ring
    refine ⟨hstat.1.trans (div_le_div_of_nonneg_right
      (ENNReal.toReal_mono htop hdirac_le) hrate_pos.le), ?_⟩
    calc (worstWadd α).toReal / rate α
        ≤ ((b α + 1) / Δ) / rate α := div_le_div_of_nonneg_right h_hi' hrate_pos.le
      _ = ((b α / Δ) / rate α) * (1 + 1 / b α) := by rw [h1_div_b]; ring
      _ ≤ (1 + ε / 2) * (1 + (ε / 2) / (1 + ε / 2)) :=
          mul_le_mul hhi (by linarith) (by positivity) (by linarith [hε.1])
      _ = 1 + ε := hprod
  exact ⟨htend_worst, htend_stat⟩

/-- **Remark (lines 752–758)**: as `Δ → 0+`, `r0Param μ₀ σ₀Sq Δ → 1` and the MCT delay rate
`σ₀Sq / (2 * Δ^2 * R₀^2)` matches the small-`Δ` optimal rate `σ₀Sq / (2 * Δ^2)`. -/
theorem mct_delay_remark_smallDelta {μ₀ σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) :
    Tendsto (fun Δ : ℝ ↦ r0Param μ₀ σ₀Sq Δ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun Δ : ℝ ↦
        (σ₀Sq / (2 * Δ ^ 2 * r0Param μ₀ σ₀Sq Δ ^ 2)) / (σ₀Sq / (2 * Δ ^ 2)))
        (𝓝[>] 0) (𝓝 1) := by
  have hden : Tendsto (fun Δ : ℝ ↦ σ₀Sq + Δ * max μ₀ (1 - μ₀) / 3) (𝓝[>] 0) (𝓝 σ₀Sq) := by
    have hc : Continuous fun Δ : ℝ ↦ σ₀Sq + Δ * max μ₀ (1 - μ₀) / 3 := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have hR₀ : Tendsto (fun Δ : ℝ ↦ r0Param μ₀ σ₀Sq Δ) (𝓝[>] 0) (𝓝 1) := by
    simp_rw [r0Param_def]
    have hdiv : Tendsto (fun Δ : ℝ ↦ σ₀Sq / (σ₀Sq + Δ * max μ₀ (1 - μ₀) / 3))
        (𝓝[>] 0) (𝓝 (σ₀Sq / σ₀Sq)) :=
      (tendsto_const_nhds (x := σ₀Sq)).div hden hσ.ne'
    simpa [div_self hσ.ne'] using hdiv
  refine ⟨hR₀, ?_⟩
  have hinv := (hR₀.pow 2).inv₀ (by norm_num)
  rw [one_pow, inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hR₀.eventually_ne one_ne_zero] with Δ hΔ hR₀_ne
  have hΔ_ne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔ
  field_simp [hσ.ne', hΔ_ne, hR₀_ne]

end Theorem36

end Papers.arxiv_2108_11348
