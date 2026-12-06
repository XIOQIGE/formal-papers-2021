module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.AdaptiveConsistency

/-!
# Plug-In Estimator Consistency and Unconditional Edge-Count Concentration

This module completes the proof of Lemma 4.6 (`main.tex:637–675`) and establishes the
unconditional multiplicative Chernoff concentration bounds for $A_{\mathcal{V}}$ and
$A_{D, D^c}$ under both $\mathbb{P}_0$ and $\mathbb{P}_S$ from Section 3 and Section 4 of
Mingao Yuan and Zuofeng Shang, *Heterogeneous Dense Subhypergraph Detection* (`arXiv:2104.04047v1`).

## Main declarations

- `Papers.arxiv_2104_04047.rank1_adaptiveEdgeEstimator_deterministic_bounds`: deterministic
  relative perturbation bounds for $\widehat{p}_{D, m}$ from $A_{\mathcal{V}}$ and $A_{D, D^c}$
  concentration.
- `Papers.arxiv_2104_04047.rank1lemma2_adaptiveEdgeEstimator_consistency`: uniform relative
  consistency $\widehat{p}_{D, m} = (1 + o_P(1)) \mathbb{E}_0[A_D]$ over
  $n_k^{1 / (m + 1)} \le |D| \le n_k$.
- `Papers.arxiv_2104_04047.rank1_adaptiveEdgeEstimator_ge_eventually`: one-sided uniform lower
  consistency $\widehat{p}_{D, m} \ge (1 - \eta) \mathbb{E}_0[A_D]$ over subfamilies of
  $m \le |D| \le n_k$.
- `Papers.arxiv_2104_04047.nullExpectedEdges_rankOneProb_univ_ge`,
  `Papers.arxiv_2104_04047.nullExpectedOddCut_rankOneProb_ge`,
  `Papers.arxiv_2104_04047.nullExpectedOddCut_rankOneProb_ge_of_floor`,
  `Papers.arxiv_2104_04047.rank1_nullMeasure_subEdgeCount_univ_concentrates`: unconditional null
  expectation lower bounds and multiplicative Chernoff concentration for $A_{\mathcal{V}}$.

## Source correspondence

- `main.tex`:
  - Section 3 (`main.tex:450–523`):
    `nullExpectedEdges_rankOneProb_univ_ge`, `nullExpectedOddCut_rankOneProb_ge`,
    `nullExpectedOddCut_rankOneProb_ge_of_floor`,
    `rank1_nullMeasure_subEdgeCount_univ_concentrates`.
  - Section 4 (Lemma 4.6, `main.tex:637–675`):
    `rank1_adaptiveEdgeEstimator_deterministic_bounds`,
    `rank1lemma2_adaptiveEdgeEstimator_consistency`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

section PlugInConsistencyBounds

private lemma alg_cancel_helper (M WDm WVm F Fm : ℝ) (hM : M ≠ 0) (hWVm : WVm ≠ 0) (hFm : Fm ≠ 0) :
    (M * WDm * WVm / (F * Fm)) / (M * (WVm / Fm)) = WDm / F := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have h :
      M * WDm * WVm * (F⁻¹ * Fm⁻¹) * (M⁻¹ * (WVm⁻¹ * Fm)) =
        (WDm * F⁻¹) * (M * M⁻¹) * (WVm * WVm⁻¹) * (Fm * Fm⁻¹) := by
    ring
  rw [h, mul_inv_cancel₀ hM, mul_inv_cancel₀ hWVm, mul_inv_cancel₀ hFm, mul_one, mul_one, mul_one]

private lemma alg_est_helper (ym yIdm xm xIdm mm : ℝ) (hyIdm : yIdm ≠ 0) (hxIdm : xIdm ≠ 0) :
    ((ym / yIdm) / (xm / xIdm)) * (yIdm / (mm * xIdm)) = ym / (mm * xm) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have h :
      ym * yIdm⁻¹ * (xm⁻¹ * xIdm) * (yIdm * (mm⁻¹ * xIdm⁻¹)) =
        ym * (mm⁻¹ * xm⁻¹) * (yIdm * yIdm⁻¹) * (xIdm * xIdm⁻¹) := by
    ring
  rw [h, mul_inv_cancel₀ hyIdm, mul_inv_cancel₀ hxIdm, mul_one, mul_one]

private lemma alg_yId_div_xId_helper (mr WD WV WVm F : ℝ) (hWVm : WVm ≠ 0) (hF : F ≠ 0) :
    (mr * WD * WVm / F) / (WV * WVm / F) = mr * (WD / WV) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have h :
      mr * WD * WVm * F⁻¹ * (WV⁻¹ * WVm⁻¹ * F) =
        mr * (WD * WV⁻¹) * (WVm * WVm⁻¹) * (F * F⁻¹) := by
    ring
  rw [h, mul_inv_cancel₀ hWVm, mul_inv_cancel₀ hF, mul_one, mul_one]

private lemma card_mul_wMin_le_weightSum {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : (D.card : ℝ) * wMin W ≤ weightSum W D := by
  rw [weightSum_def]
  calc
    (D.card : ℝ) * wMin W = ∑ _i ∈ D, wMin W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ D, (W i : ℝ) := Finset.sum_le_sum fun i _ ↦ wMin_le W i

private lemma weightSum_le_card_mul_wMax {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : weightSum W D ≤ (D.card : ℝ) * wMax W := by
  rw [weightSum_def]
  calc
    ∑ i ∈ D, (W i : ℝ) ≤ ∑ _i ∈ D, wMax W := Finset.sum_le_sum fun i _ ↦ le_wMax W i
    _ = (D.card : ℝ) * wMax W := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma yId_pow_div_m_pow_mul_xId_pow {m : ℕ} (hm : 1 ≤ m) {WV : ℝ} (WD : ℝ) (hWV : WV ≠ 0) :
    ((m : ℝ) * WD * WV ^ (m - 1) / (m.factorial : ℝ)) ^ m /
        ((m : ℝ) ^ m * (WV ^ m / (m.factorial : ℝ)) ^ (m - 1)) =
      WD ^ m / (m.factorial : ℝ) := by
  have hWV_swap : (WV ^ (m - 1)) ^ m = (WV ^ m) ^ (m - 1) := pow_right_comm WV (m - 1) m
  have hfact_pow : (m.factorial : ℝ) ^ m = (m.factorial : ℝ) * (m.factorial : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [div_pow ((m : ℝ) * WD * WV ^ (m - 1)), div_pow (WV ^ m), mul_pow ((m : ℝ) * WD),
    mul_pow (m : ℝ) WD, hWV_swap, hfact_pow]
  exact alg_cancel_helper ((m : ℝ) ^ m) (WD ^ m) ((WV ^ m) ^ (m - 1)) (m.factorial : ℝ)
    ((m.factorial : ℝ) ^ (m - 1)) (pow_ne_zero m (Nat.cast_pos.mpr hm).ne')
    (pow_ne_zero (m - 1) (pow_ne_zero m hWV))
    (pow_ne_zero (m - 1) (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne')

/-- Deterministic sandwich bound showing that whenever $A_{\mathcal{V}}$ and $A_{D, D^c}$ are
close to their null expectations and $W_D^m / m!$ is close to $\mathbb{E}_0[A_D]$, the adaptive
plug-in estimator $\widehat{p}_{D, m}$ is within $(1 \pm \eta)$ of $\mathbb{E}_0[A_D]$.
Also gives the lower bound $\widehat{p}_{D, m} \ge (1 - \eta) \mathbb{E}_0[A_D]$ for **all**
$1 \le |D| \le n_k$ (without requiring $|D| \ge n_k^{1 / (m + 1)}$). -/
lemma rank1_adaptiveEdgeEstimator_deterministic_bounds {m N n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n ∧ n < N)
    (W : Fin N → unitInterval) (hwMin : 0 < wMin W) {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hlow : |((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * (1 - δ) - 1| < η)
    (hupp : |((1 + δ) * (1 + δ)) ^ m / (((1 - δ) / (1 + δ) - 2 * δ) ^ (m - 1)) * (1 + δ) - 1| < η)
    (hYX : (m : ℝ) * (((n : ℝ) / (N : ℝ)) * (wMax W / wMin W)) ≤ δ / ((1 + δ) * (1 + δ)))
    (hW_univ : |((weightSum W Finset.univ) ^ m / (m.factorial : ℝ)) /
      nullExpectedEdges (rankOneProb (m := m) W) Finset.univ - 1| ≤ δ)
    (D : Finset (Fin N)) (hD1 : 1 ≤ D.card) (hDn : D.card ≤ n)
    (hCut_rat : |nullExpectedOddCut (rankOneProb (m := m) W) D /
      ((m : ℝ) * weightSum W D * (weightSum W Finset.univ) ^ (m - 1) / (m.factorial : ℝ)) - 1| ≤ δ)
    (ω : HypergraphSample m N)
    (hAV_good : |subEdgeCount Finset.univ ω /
      nullExpectedEdges (rankOneProb (m := m) W) Finset.univ - 1| ≤ δ)
    (hCut_D : |oddCutEdgeCount D ω /
      nullExpectedOddCut (rankOneProb (m := m) W) D - 1| ≤ δ) :
    (1 - η) * ((weightSum W D) ^ m / (m.factorial : ℝ)) ≤ adaptiveEdgeEstimator D ω ∧
      (|((weightSum W D) ^ m / (m.factorial : ℝ)) /
          nullExpectedEdges (rankOneProb (m := m) W) D - 1| ≤ δ →
        |adaptiveEdgeEstimator D ω /
          nullExpectedEdges (rankOneProb (m := m) W) D - 1| ≤ η) := by
  have hm1 : 1 ≤ m := by omega
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  have hrx_pos : 0 < (1 - δ) / (1 + δ) := div_pos h1m_pos h1p_pos
  have hrxy_pos : 0 < (1 - δ) / (1 + δ) - 2 * δ := by
    have : (1 - δ) / (1 + δ) - 2 * δ = (1 - 3 * δ - 2 * δ ^ 2) / (1 + δ) := by
      field_simp [h1p_pos.ne']
      ring
    rw [this]
    exact div_pos (by nlinarith) h1p_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let WV := weightSum W Finset.univ
  let WD := weightSum W D
  let xId := WV ^ m / (m.factorial : ℝ)
  let yId := (m : ℝ) * WD * WV ^ (m - 1) / (m.factorial : ℝ)
  let x := subEdgeCount Finset.univ ω
  let y := oddCutEdgeCount D ω
  let x0 := nullExpectedEdges (rankOneProb (m := m) W) Finset.univ
  let y0 := nullExpectedOddCut (rankOneProb (m := m) W) D
  let eD := nullExpectedEdges (rankOneProb (m := m) W) D
  have hWV_ge : (N : ℝ) * wMin W ≤ WV := by
    simpa [WV] using card_mul_wMin_le_weightSum W (Finset.univ : Finset (Fin N))
  have hWV_pos : 0 < WV := (mul_pos hN_pos hwMin).trans_le hWV_ge
  have hWD_pos : 0 < WD :=
    (mul_pos (Nat.cast_pos.mpr hD1) hwMin).trans_le (card_mul_wMin_le_weightSum W D)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hxId_pos : 0 < xId := div_pos (pow_pos hWV_pos m) hfact_pos
  have hyId_pos : 0 < yId :=
    div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hm1) hWD_pos) (pow_pos hWV_pos (m - 1))) hfact_pos
  have hxId_x0 : -δ ≤ xId / x0 - 1 ∧ xId / x0 - 1 ≤ δ := abs_le.mp hW_univ
  have hy0_yId : -δ ≤ y0 / yId - 1 ∧ y0 / yId - 1 ≤ δ := abs_le.mp hCut_rat
  have hx_x0 : -δ ≤ x / x0 - 1 ∧ x / x0 - 1 ≤ δ := abs_le.mp hAV_good
  have hy_y0 : -δ ≤ y / y0 - 1 ∧ y / y0 - 1 ≤ δ := abs_le.mp hCut_D
  have hx0_pos : 0 < x0 := by
    by_contra hle
    push Not at hle
    have hx0_eq : x0 = 0 := le_antisymm hle (nullExpectedEdges_nonneg _ _)
    have : xId / x0 - 1 = -1 := by rw [hx0_eq, div_zero, zero_sub]
    linarith [hxId_x0.2]
  have hy0_pos : 0 < y0 :=
    (mul_pos h1m_pos hyId_pos).trans_le ((le_div_iff₀ hyId_pos).mp (by linarith [hy0_yId.1]))
  have hry_low : (1 - δ) * (1 - δ) ≤ y / yId := by
    have hy_ge : (1 - δ) * y0 ≤ y := (le_div_iff₀ hy0_pos).mp (by linarith [hy_y0.1])
    have hy0_ge : (1 - δ) * yId ≤ y0 := (le_div_iff₀ hyId_pos).mp (by linarith [hy0_yId.1])
    rw [le_div_iff₀ hyId_pos]
    exact (by ring : (1 - δ) * (1 - δ) * yId = (1 - δ) * ((1 - δ) * yId)).trans_le
      ((mul_le_mul_of_nonneg_left hy0_ge h1m_pos.le).trans hy_ge)
  have hry_upp : y / yId ≤ (1 + δ) * (1 + δ) := by
    have hy_le : y ≤ (1 + δ) * y0 := (div_le_iff₀ hy0_pos).mp (by linarith [hy_y0.2])
    have hy0_le : y0 ≤ (1 + δ) * yId := (div_le_iff₀ hyId_pos).mp (by linarith [hy0_yId.2])
    rw [div_le_iff₀ hyId_pos]
    exact (hy_le.trans (mul_le_mul_of_nonneg_left hy0_le h1p_pos.le)).trans_eq (by ring)
  have hx0_ge : xId / (1 + δ) ≤ x0 := by
    rw [div_le_iff₀ h1p_pos]
    have := (div_le_iff₀ hx0_pos).mp (by linarith [hxId_x0.2] : xId / x0 ≤ 1 + δ)
    linarith
  have hx0_le : x0 ≤ xId / (1 - δ) := by
    rw [le_div_iff₀ h1m_pos]
    have := (le_div_iff₀ hx0_pos).mp (by linarith [hxId_x0.1] : 1 - δ ≤ xId / x0)
    linarith
  have hrx_low : (1 - δ) / (1 + δ) ≤ x / xId := by
    have hx_ge : (1 - δ) * x0 ≤ x := (le_div_iff₀ hx0_pos).mp (by linarith [hx_x0.1])
    rw [le_div_iff₀ hxId_pos]
    exact (by ring : ((1 - δ) / (1 + δ)) * xId = (1 - δ) * (xId / (1 + δ))).trans_le
      ((mul_le_mul_of_nonneg_left hx0_ge h1m_pos.le).trans hx_ge)
  have hrx_upp : x / xId ≤ (1 + δ) / (1 - δ) := by
    have hx_le : x ≤ (1 + δ) * x0 := (div_le_iff₀ hx0_pos).mp (by linarith [hx_x0.2])
    rw [div_le_iff₀ hxId_pos]
    exact (hx_le.trans (mul_le_mul_of_nonneg_left hx0_le h1p_pos.le)).trans_eq (by ring)
  have hyId_div_xId : yId / xId ≤ δ / ((1 + δ) * (1 + δ)) := by
    have hEq : yId / xId = (m : ℝ) * (WD / WV) := by
      dsimp only [yId, xId]
      have hpow : WV ^ m = WV * WV ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm1]
      rw [hpow]
      exact alg_yId_div_xId_helper (m : ℝ) WD WV (WV ^ (m - 1)) (m.factorial : ℝ)
        (pow_ne_zero (m - 1) hWV_pos.ne') hfact_pos.ne'
    have hWD_le : WD ≤ (n : ℝ) * wMax W :=
      (weightSum_le_card_mul_wMax W D).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hDn) (wMax_nonneg _))
    have hWD_div : WD / WV ≤ ((n : ℝ) / (N : ℝ)) * (wMax W / wMin W) := by
      rw [div_mul_div_comm]
      exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (wMax_nonneg _)) hWD_le
        (mul_pos hN_pos hwMin) hWV_ge
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hWD_div (Nat.cast_nonneg m)).trans hYX
  have hy_div_xId : y / xId ≤ δ := by
    rw [(div_mul_div_cancel₀ hyId_pos.ne').symm]
    exact (mul_le_mul hry_upp hyId_div_xId (div_nonneg hyId_pos.le hxId_pos.le)
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hrxy_low : (1 - δ) / (1 + δ) - 2 * δ ≤ (x - 2 * y) / xId := by
    rw [show (x - 2 * y) / xId = x / xId - 2 * (y / xId) by ring]
    linarith [hrx_low, hy_div_xId]
  have h2y_lt_x : 2 * y < x := by
    have := (div_pos_iff_of_pos_right hxId_pos).mp (hrxy_pos.trans_le hrxy_low)
    linarith [this]
  have hsand := adaptiveRootDiff_sandwich hm1 (oddCutEdgeCount_nonneg D ω) h2y_lt_x
  rw [← adaptiveEdgeEstimator_def] at hsand
  have hyId_id : yId ^ m / ((m : ℝ) ^ m * xId ^ (m - 1)) = WD ^ m / (m.factorial : ℝ) :=
    yId_pow_div_m_pow_mul_xId_pow hm1 WD hWV_pos.ne'
  have hlow_est :
      ((y / yId) ^ m / (x / xId) ^ (m - 1)) * (WD ^ m / (m.factorial : ℝ)) =
        y ^ m / ((m : ℝ) ^ m * x ^ (m - 1)) := by
    rw [← hyId_id, div_pow y yId, div_pow x xId]
    exact alg_est_helper (y ^ m) (yId ^ m) (x ^ (m - 1)) (xId ^ (m - 1)) ((m : ℝ) ^ m)
      (pow_ne_zero _ hyId_pos.ne') (pow_ne_zero _ hxId_pos.ne')
  have hupp_est :
      ((y / yId) ^ m / ((x - 2 * y) / xId) ^ (m - 1)) * (WD ^ m / (m.factorial : ℝ)) =
        y ^ m / ((m : ℝ) ^ m * (x - 2 * y) ^ (m - 1)) := by
    rw [← hyId_id, div_pow y yId, div_pow (x - 2 * y) xId]
    exact alg_est_helper (y ^ m) (yId ^ m) ((x - 2 * y) ^ (m - 1)) (xId ^ (m - 1)) ((m : ℝ) ^ m)
      (pow_ne_zero _ hyId_pos.ne') (pow_ne_zero _ hxId_pos.ne')
  have h1_low :
      ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) ≤
        (y / yId) ^ m / (x / xId) ^ (m - 1) :=
    div_le_div₀ (pow_nonneg (div_nonneg (oddCutEdgeCount_nonneg D ω) hyId_pos.le) m)
      (pow_le_pow_left₀ (mul_nonneg h1m_pos.le h1m_pos.le) hry_low m)
      (pow_pos (hrx_pos.trans_le hrx_low) (m - 1))
      (pow_le_pow_left₀ (hrx_pos.le.trans hrx_low) hrx_upp (m - 1))
  have hWDm_nn : 0 ≤ WD ^ m / (m.factorial : ℝ) := div_nonneg (pow_nonneg hWD_pos.le m) hfact_pos.le
  have h_est_low :
      ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * (1 - δ) *
          (WD ^ m / (m.factorial : ℝ)) ≤
        adaptiveEdgeEstimator D ω := by
    have hmul1 :
        ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * (1 - δ) ≤
          (y / yId) ^ m / (x / xId) ^ (m - 1) := by
      have hnonneg :
          0 ≤ ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) := by positivity
      calc
        ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * (1 - δ)
          ≤ ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hnonneg
        _ = ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) := mul_one _
        _ ≤ (y / yId) ^ m / (x / xId) ^ (m - 1) := h1_low
    exact ((mul_le_mul_of_nonneg_right hmul1 hWDm_nn).trans_eq hlow_est).trans hsand.1
  refine ⟨?_, ?_⟩
  · have hcoef :
        1 - η ≤ ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * (1 - δ) := by
      linarith [(abs_lt.mp hlow).1]
    exact (mul_le_mul_of_nonneg_right hcoef hWDm_nn).trans h_est_low
  · intro hWD_eD_abs
    have hWD_eD : -δ ≤ (WD ^ m / (m.factorial : ℝ)) / eD - 1 ∧
        (WD ^ m / (m.factorial : ℝ)) / eD - 1 ≤ δ := abs_le.mp hWD_eD_abs
    have heD_pos : 0 < eD := by
      by_contra hle
      push Not at hle
      have heD_eq : eD = 0 := le_antisymm hle (nullExpectedEdges_nonneg _ _)
      have : (WD ^ m / (m.factorial : ℝ)) / eD - 1 = -1 := by rw [heD_eq, div_zero, zero_sub]
      linarith [hWD_eD.2]
    have hratio_ge :
        ((1 - δ) * (1 - δ)) ^ m / (((1 + δ) / (1 - δ)) ^ (m - 1)) * (1 - δ) ≤
          adaptiveEdgeEstimator D ω / eD := by
      have h2 : 1 - δ ≤ (WD ^ m / (m.factorial : ℝ)) / eD := by linarith [hWD_eD.1]
      refine ((mul_le_mul h1_low h2 h1m_pos.le (div_nonneg
        (pow_nonneg (div_nonneg (oddCutEdgeCount_nonneg D ω) hyId_pos.le) m)
        (pow_nonneg (hrx_pos.le.trans hrx_low) (m - 1)))).trans_eq
        (by rw [← mul_div_assoc, hlow_est])).trans (div_le_div_of_nonneg_right hsand.1 heD_pos.le)
    have hratio_le :
        adaptiveEdgeEstimator D ω / eD ≤
          ((1 + δ) * (1 + δ)) ^ m / (((1 - δ) / (1 + δ) - 2 * δ) ^ (m - 1)) * (1 + δ) := by
      have h1 :
          (y / yId) ^ m / ((x - 2 * y) / xId) ^ (m - 1) ≤
            ((1 + δ) * (1 + δ)) ^ m / (((1 - δ) / (1 + δ) - 2 * δ) ^ (m - 1)) :=
        div_le_div₀ (pow_nonneg (mul_nonneg h1p_pos.le h1p_pos.le) m)
          (pow_le_pow_left₀ (div_nonneg (oddCutEdgeCount_nonneg D ω) hyId_pos.le) hry_upp m)
          (pow_pos hrxy_pos (m - 1)) (pow_le_pow_left₀ hrxy_pos.le hrxy_low (m - 1))
      have h2 : (WD ^ m / (m.factorial : ℝ)) / eD ≤ 1 + δ := by linarith [hWD_eD.2]
      refine ((div_le_div_of_nonneg_right hsand.2 heD_pos.le).trans_eq
        (by rw [← mul_div_assoc, hupp_est])).trans
        (mul_le_mul h1 h2 (div_nonneg hWDm_nn heD_pos.le)
          (div_nonneg (pow_nonneg (mul_nonneg h1p_pos.le h1p_pos.le) m)
            (pow_nonneg hrxy_pos.le (m - 1))))
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp hlow).1, hratio_ge],
      by linarith [(abs_lt.mp hupp).2, hratio_le]⟩

/-- **Uniform relative consistency of the adaptive plug-in estimator $\widehat{p}_{D, m}$**
(Lemma 4.6 of Yuan–Shang): under `RankOneHeterogeneityCond`, $n_k \to \infty$, and
$n_k / N_k \to 0$, if $A_{\mathcal{V}} = (1 + o_P(1)) \mathbb{E}_0[A_{\mathcal{V}}]$ and
$A_{D, D^c} = (1 + o_P(1)) \mathbb{E}_0[A_{D, D^c}]$ uniformly over
$n_k^{1 / (m + 1)} \le |D| \le n_k$ under a probability measure sequence $\mu_k$ (covering both
$H_0$ and $H_1$), then $\widehat{p}_{D, m} = (1 + o_P(1)) \mathbb{E}_0[A_D]$ uniformly over
$n_k^{1 / (m + 1)} \le |D| \le n_k$. -/
theorem rank1lemma2_adaptiveEdgeEstimator_consistency {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm)
    (μ : ∀ k, Measure (HypergraphSample m (N k))) [∀ k, IsProbabilityMeasure (μ k)]
    (hAV : ∀ δ > 0, Filter.Tendsto (fun k ↦ (μ k).real {ω |
      |subEdgeCount Finset.univ ω / nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1|
        > δ}) Filter.atTop (nhds 0))
    (hCut : ∀ δ > 0, Filter.Tendsto (fun k ↦ (μ k).real {ω | ∃ D : Finset (Fin (N k)),
      (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) ∧ D.card ≤ n k ∧
      |oddCutEdgeCount D ω / nullExpectedOddCut (rankOneProb (m := m) (W k)) D - 1| > δ})
      Filter.atTop (nhds 0)) :
    ∀ η > 0, Filter.Tendsto (fun k ↦ (μ k).real {ω | ∃ D : Finset (Fin (N k)),
      (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) ∧ D.card ≤ n k ∧
      |adaptiveEdgeEstimator D ω / nullExpectedEdges (rankOneProb (m := m) (W k)) D - 1| > η})
      Filter.atTop (nhds 0) := by
  intro η hη
  have hm1 : 1 ≤ m := by omega
  let fLow (s : ℝ) : ℝ := ((1 - s) * (1 - s)) ^ m / (((1 + s) / (1 - s)) ^ (m - 1)) * (1 - s)
  let fUpp (s : ℝ) : ℝ :=
    ((1 + s) * (1 + s)) ^ m / (((1 - s) / (1 + s) - 2 * s) ^ (m - 1)) * (1 + s)
  have hcont_low : ContinuousAt fLow 0 := by
    dsimp only [fLow]
    exact ContinuousAt.mul (ContinuousAt.div (by fun_prop)
      (ContinuousAt.pow (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (m - 1))
      (by norm_num)) (by fun_prop)
  have hcont_upp : ContinuousAt fUpp 0 := by
    dsimp only [fUpp]
    exact ContinuousAt.mul (ContinuousAt.div (by fun_prop)
      (ContinuousAt.pow
        (ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
          (by fun_prop))
        (m - 1))
      (by norm_num)) (by fun_prop)
  have hfLow0 : fLow 0 = 1 := by simp [fLow]
  have hfUpp0 : fUpp 0 = 1 := by simp [fUpp]
  rcases Metric.continuousAt_iff.mp hcont_low η hη with ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases Metric.continuousAt_iff.mp hcont_upp η hη with ⟨δ₂, hδ₂_pos, hδ₂⟩
  let δ : ℝ := min (1 / 8) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_lt_eighth : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_low : |fLow δ - 1| < η := by
    have hd : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    simpa [Real.dist_eq, hfLow0] using hδ₁ hd
  have hδ_upp : |fUpp δ - 1| < η := by
    have hd : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    simpa [Real.dist_eq, hfUpp0] using hδ₂ hd
  have hW_ratio_ev :=
    rank1_weightSum_pow_div_nullExpectedEdges_tendsto_one hm W hn_top hRank1 hδ_pos
  have hCut_ratio_ev :=
    rank1_nullExpectedOddCut_div_tendsto_one hm W hn hnoN hRank1 hδ_pos
  have hrat_tendsto := hRank1.tendsto_div_mul_wMax_div_wMin hm hn
  have hYX_ev :
      ∀ᶠ k in Filter.atTop,
        (m : ℝ) * (((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))) ≤
          δ / ((1 + δ) * (1 + δ)) := by
    have hlim := hrat_tendsto.const_mul (m : ℝ)
    rw [mul_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds (by positivity))).mono fun _ hk ↦ hk.le
  have hsub_ev :
      ∀ᶠ k in Filter.atTop,
        (μ k).real {ω | ∃ D : Finset (Fin (N k)),
            (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) ∧ D.card ≤ n k ∧
            |adaptiveEdgeEstimator D ω / nullExpectedEdges (rankOneProb (m := m) (W k)) D - 1|
              > η} ≤
          (μ k).real {ω | |subEdgeCount Finset.univ ω /
            nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1| > δ} +
          (μ k).real {ω | ∃ D : Finset (Fin (N k)),
            (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) ∧ D.card ≤ n k ∧
            |oddCutEdgeCount D ω / nullExpectedOddCut (rankOneProb (m := m) (W k)) D - 1| > δ} := by
    filter_upwards [hW_ratio_ev, hCut_ratio_ev, hYX_ev,
      hn_top.eventually (Filter.eventually_ge_atTop 1),
      hRank1.eventually_wMin_pos] with k hW_rat hCut_rat hYX hn1 hwMin
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω ⟨D, hD_low, hD_upp, hbad⟩
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, gt_iff_lt, not_or, not_lt, not_exists,
      not_and] at hgood
    rcases hgood with ⟨hAV_good, hCut_good⟩
    have hCut_D := hCut_good D hD_low hD_upp
    have hn_rpow_ge1 : (1 : ℝ) ≤ (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    have hD1 : 1 ≤ D.card := by exact_mod_cast hn_rpow_ge1.trans hD_low
    have hUniv_low :
        (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤
          ((Finset.univ : Finset (Fin (N k))).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hD_low.trans (by exact_mod_cast (hD_upp.trans (hn k).2.le))
    have hdet := rank1_adaptiveEdgeEstimator_deterministic_bounds hm (hn k) (W k) hwMin hδ_pos
      hδ_lt_eighth hδ_low hδ_upp hYX (hW_rat Finset.univ hUniv_low) D hD1 hD_upp
      (hCut_rat D hD1 hD_upp) ω hAV_good hCut_D
    exact hbad.not_ge (hdet.2 (hW_rat D hD_low))
  have hsum_zero :
      Filter.Tendsto (fun k ↦
        (μ k).real {ω | |subEdgeCount Finset.univ ω /
          nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1| > δ} +
        (μ k).real {ω | ∃ D : Finset (Fin (N k)),
          (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) ∧ D.card ≤ n k ∧
          |oddCutEdgeCount D ω / nullExpectedOddCut (rankOneProb (m := m) (W k)) D - 1| > δ})
        Filter.atTop (nhds 0) := by
    simpa using (hAV δ hδ_pos).add (hCut δ hδ_pos)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hsub_ev hsum_zero

/-- **One-sided lower consistency over all subsets $m \le |D| \le n_k$**: whenever $A_{\mathcal{V}}$
concentrates around $\mathbb{E}_0[A_{\mathcal{V}}]$ and $A_{D, D^c}$ concentrates uniformly on a
subfamily $\mathcal{F}_k \subseteq \{D : m \le |D| \le n_k\}$, we have
$\widehat{p}_{D, m}(\omega) \ge (1 - \eta) \mathbb{E}_0[A_D]$ uniformly on $\mathcal{F}_k$
(using $\mathbb{E}_0[A_D] \le W_D^m / m!$ without needing $|D| \ge n_k^{1 / (m + 1)}$). -/
theorem rank1_adaptiveEdgeEstimator_ge_eventually {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm)
    (μ : ∀ k, Measure (HypergraphSample m (N k))) [∀ k, IsProbabilityMeasure (μ k)]
    (ℱ : ∀ k, Finset (Finset (Fin (N k))))
    (hℱ : ∀ k, ∀ D ∈ ℱ k, m ≤ D.card ∧ D.card ≤ n k)
    (hAV : ∀ δ > 0, Filter.Tendsto (fun k ↦ (μ k).real {ω |
      |subEdgeCount Finset.univ ω / nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1|
        > δ}) Filter.atTop (nhds 0))
    (hCut : ∀ δ > 0, Filter.Tendsto (fun k ↦ (μ k).real {ω | ∃ D ∈ ℱ k,
      |oddCutEdgeCount D ω / nullExpectedOddCut (rankOneProb (m := m) (W k)) D - 1| > δ})
      Filter.atTop (nhds 0)) :
    ∀ η > 0, Filter.Tendsto (fun k ↦ (μ k).real {ω | ∃ D ∈ ℱ k,
      adaptiveEdgeEstimator D ω < (1 - η) * nullExpectedEdges (rankOneProb (m := m) (W k)) D})
      Filter.atTop (nhds 0) := by
  suffices h_lt_one :
      ∀ η ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto (fun k ↦ (μ k).real {ω | ∃ D ∈ ℱ k,
        adaptiveEdgeEstimator D ω < (1 - η) * nullExpectedEdges (rankOneProb (m := m) (W k)) D})
        Filter.atTop (nhds 0) by
    intro η hη
    let η' : ℝ := min η (1 / 2)
    have hη' : η' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono ?_)
      (h_lt_one η' hη')
    intro ω ⟨D, hDℱ, hlt⟩
    refine ⟨D, hDℱ, hlt.trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left η (1 / 2)])
      (nullExpectedEdges_nonneg _ _)
  rintro η ⟨hη, hη1⟩
  have hm1 : 1 ≤ m := by omega
  let fLow (s : ℝ) : ℝ := ((1 - s) * (1 - s)) ^ m / (((1 + s) / (1 - s)) ^ (m - 1)) * (1 - s)
  let fUpp (s : ℝ) : ℝ :=
    ((1 + s) * (1 + s)) ^ m / (((1 - s) / (1 + s) - 2 * s) ^ (m - 1)) * (1 + s)
  have hcont_low : ContinuousAt fLow 0 := by
    dsimp only [fLow]
    exact ContinuousAt.mul (ContinuousAt.div (by fun_prop)
      (ContinuousAt.pow (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (m - 1))
      (by norm_num)) (by fun_prop)
  have hcont_upp : ContinuousAt fUpp 0 := by
    dsimp only [fUpp]
    exact ContinuousAt.mul (ContinuousAt.div (by fun_prop)
      (ContinuousAt.pow
        (ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
          (by fun_prop))
        (m - 1))
      (by norm_num)) (by fun_prop)
  have hfLow0 : fLow 0 = 1 := by simp [fLow]
  have hfUpp0 : fUpp 0 = 1 := by simp [fUpp]
  rcases Metric.continuousAt_iff.mp hcont_low η hη with ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases Metric.continuousAt_iff.mp hcont_upp η hη with ⟨δ₂, hδ₂_pos, hδ₂⟩
  let δ : ℝ := min (1 / 8) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_lt_eighth : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_low : |fLow δ - 1| < η := by
    have hd : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    simpa [Real.dist_eq, hfLow0] using hδ₁ hd
  have hδ_upp : |fUpp δ - 1| < η := by
    have hd : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    simpa [Real.dist_eq, hfUpp0] using hδ₂ hd
  have hW_ratio_ev :=
    rank1_weightSum_pow_div_nullExpectedEdges_tendsto_one hm W hn_top hRank1 hδ_pos
  have hCut_ratio_ev :=
    rank1_nullExpectedOddCut_div_tendsto_one hm W hn hnoN hRank1 hδ_pos
  have hrat_tendsto := hRank1.tendsto_div_mul_wMax_div_wMin hm hn
  have hYX_ev :
      ∀ᶠ k in Filter.atTop,
        (m : ℝ) * (((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))) ≤
          δ / ((1 + δ) * (1 + δ)) := by
    have hlim := hrat_tendsto.const_mul (m : ℝ)
    rw [mul_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds (by positivity))).mono fun _ hk ↦ hk.le
  have hsub_ev :
      ∀ᶠ k in Filter.atTop,
        (μ k).real {ω | ∃ D ∈ ℱ k,
            adaptiveEdgeEstimator D ω <
              (1 - η) * nullExpectedEdges (rankOneProb (m := m) (W k)) D} ≤
          (μ k).real {ω | |subEdgeCount Finset.univ ω /
            nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1| > δ} +
          (μ k).real {ω | ∃ D ∈ ℱ k,
            |oddCutEdgeCount D ω / nullExpectedOddCut (rankOneProb (m := m) (W k)) D - 1| > δ} := by
    filter_upwards [hW_ratio_ev, hCut_ratio_ev, hYX_ev,
      hn_top.eventually (Filter.eventually_ge_atTop 1),
      hRank1.eventually_wMin_pos] with k hW_rat hCut_rat hYX hn1 hwMin
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω ⟨D, hDℱ, hbad⟩
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, gt_iff_lt, not_or, not_lt, not_exists,
      not_and] at hgood
    rcases hgood with ⟨hAV_good, hCut_good⟩
    rcases hℱ k D hDℱ with ⟨hDm, hDn⟩
    have hD1 : 1 ≤ D.card := hm1.trans hDm
    have hCut_D := hCut_good D hDℱ
    have hn_rpow_ge1 : (1 : ℝ) ≤ (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    have hUniv_low :
        (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤
          ((Finset.univ : Finset (Fin (N k))).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      have hn_ge1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hn1
      have h_le_n : (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (n k : ℝ) := by
        calc
          (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (n k : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1
              ((div_le_one (by positivity)).mpr
                (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]))
          _ = (n k : ℝ) := Real.rpow_one _
      exact h_le_n.trans (by exact_mod_cast (hn k).2.le)
    have hdet := rank1_adaptiveEdgeEstimator_deterministic_bounds hm (hn k) (W k) hwMin hδ_pos
      hδ_lt_eighth hδ_low hδ_upp hYX (hW_rat Finset.univ hUniv_low) D hD1 hDn
      (hCut_rat D hD1 hDn) ω hAV_good hCut_D
    have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hexp_le_WDm :
        nullExpectedEdges (rankOneProb (m := m) (W k)) D ≤
          (weightSum (W k) D) ^ m / (m.factorial : ℝ) :=
      (le_div_iff₀ hfact_pos).mpr
        ((mul_comm _ (m.factorial : ℝ)).trans_le
          (factorial_mul_nullExpectedEdges_le_weightSum_pow m (W k) D))
    have h1η_nn : 0 ≤ 1 - η := by linarith
    linarith [mul_le_mul_of_nonneg_left hexp_le_WDm h1η_nn, hdet.1]
  have hsum_zero :
      Filter.Tendsto (fun k ↦
        (μ k).real {ω | |subEdgeCount Finset.univ ω /
          nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1| > δ} +
        (μ k).real {ω | ∃ D ∈ ℱ k,
          |oddCutEdgeCount D ω / nullExpectedOddCut (rankOneProb (m := m) (W k)) D - 1| > δ})
        Filter.atTop (nhds 0) := by
    simpa using (hAV δ hδ_pos).add (hCut δ hδ_pos)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hsub_ev hsum_zero


/-! ### Unconditional Chernoff concentration under $\mathbb{P}_0$ and $\mathbb{P}_S$ -/

/-- Two-sided multiplicative Chernoff concentration for any edge-subset sum under
`nullMeasure p`. -/
theorem nullMeasure_real_abs_sum_div_sub_one_gt_le {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (s : Finset (Hyperedge m N))
    {μ δ : ℝ} (hμ_eq : ∑ e ∈ s, (p e : ℝ) = μ) (hμ : 0 < μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nullMeasure p).real {ω | |(∑ e ∈ s, (ω e : ℝ)) / μ - 1| > δ} ≤
      Real.exp (-μ * klRate δ) + Real.exp (-μ * klRate (-δ)) := by
  have hsum : (∑ e ∈ s, ∫ ω, (ω e : ℝ) ∂(nullMeasure p)) = μ := by
    simpa [integral_cast_eval_nullMeasure] using hμ_eq
  have hupp :=
    (iIndepFun_cast_eval_nullMeasure p).measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (s := s) (fun e _ ↦ aemeasurable_cast_eval_nullMeasure p e)
      (fun e _ ↦ ae_mem_Icc_cast_eval_nullMeasure p e) hδ0.le
  have hlow :=
    (iIndepFun_cast_eval_nullMeasure p).measureReal_sum_le_one_sub_mul_le_exp_bennettRate
      (s := s) (fun e _ ↦ aemeasurable_cast_eval_nullMeasure p e)
      (fun e _ ↦ ae_mem_Icc_cast_eval_nullMeasure p e) hδ0.le hδ1
  rw [hsum, ← klRate_def] at hupp hlow
  have hsub :
      {ω : HypergraphSample m N | |(∑ e ∈ s, (ω e : ℝ)) / μ - 1| > δ} ⊆
        {ω | (1 + δ) * μ ≤ ∑ e ∈ s, (ω e : ℝ)} ∪
          {ω | ∑ e ∈ s, (ω e : ℝ) ≤ (1 - δ) * μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, gt_iff_lt, lt_abs] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases hω with hgt | hlt
    · left
      have h1 : δ + 1 < (∑ e ∈ s, (ω e : ℝ)) / μ := by linarith
      exact ((lt_div_iff₀ hμ).mp h1).le.trans_eq' (by ring)
    · right
      have h1 : (∑ e ∈ s, (ω e : ℝ)) / μ < 1 - δ := by linarith
      exact ((div_lt_iff₀ hμ).mp h1).le
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add hupp hlow)

/-- Two-sided multiplicative Chernoff concentration for $A_D$ under `nullMeasure p`. -/
theorem nullMeasure_real_abs_subEdgeCount_div_sub_one_gt_le {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (D : Finset (Fin N))
    {δ : ℝ} (hμ : 0 < nullExpectedEdges p D) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nullMeasure p).real {ω | |subEdgeCount D ω / nullExpectedEdges p D - 1| > δ} ≤
      Real.exp (-nullExpectedEdges p D * klRate δ) +
        Real.exp (-nullExpectedEdges p D * klRate (-δ)) := by
  simpa only [subEdgeCount_def] using
    nullMeasure_real_abs_sum_div_sub_one_gt_le p (subHyperedges m D)
      (nullExpectedEdges_def p D).symm hμ hδ0 hδ1

/-- Two-sided multiplicative Chernoff concentration for $A_{D, D^c}$ under `nullMeasure p`. -/
theorem nullMeasure_real_abs_oddCutEdgeCount_div_sub_one_gt_le {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (D : Finset (Fin N))
    {δ : ℝ} (hμ : 0 < nullExpectedOddCut p D) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nullMeasure p).real {ω | |oddCutEdgeCount D ω / nullExpectedOddCut p D - 1| > δ} ≤
      Real.exp (-nullExpectedOddCut p D * klRate δ) +
        Real.exp (-nullExpectedOddCut p D * klRate (-δ)) := by
  simpa only [oddCutEdgeCount_def] using
    nullMeasure_real_abs_sum_div_sub_one_gt_le p (oddCutHyperedges m D)
      (nullExpectedOddCut_def p D).symm hμ hδ0 hδ1

private lemma div_pow_le_choose {N m : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) :
    ((N : ℝ) / (m : ℝ)) ^ m ≤ (N.choose m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  suffices h : (N : ℝ) ^ m * (m.factorial : ℝ) ≤ (N.descFactorial m : ℝ) * (m : ℝ) ^ m by
    have hdesc : (N.descFactorial m : ℝ) = (N.choose m : ℝ) * (m.factorial : ℝ) := by
      have h1 : N.descFactorial m = N.choose m * m.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
      exact_mod_cast h1
    rw [div_pow, div_le_iff₀ (pow_pos hm_pos m)]
    rw [hdesc] at h
    have h1 :
        (N : ℝ) ^ m * (m.factorial : ℝ) ≤
          ((N.choose m : ℝ) * (m : ℝ) ^ m) * (m.factorial : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right h1 hfact_pos
  have hdesc_prod :
      (N.descFactorial m : ℝ) = ∏ j ∈ Finset.range m, ((N - j : ℕ) : ℝ) := by
    clear hm hN hm_pos hfact_pos
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.descFactorial_succ]
      push_cast; ring
  have hfact_prod :
      (m.factorial : ℝ) = ∏ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) := by
    clear hm hN hm_pos hfact_pos hdesc_prod
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ', Nat.factorial_succ]
      have hsub_eq :
          ∏ x ∈ Finset.range k, (((k + 1) - (x + 1) : ℕ) : ℝ) =
            ∏ x ∈ Finset.range k, ((k - x : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        congr 1; omega
      rw [hsub_eq, ← ih, Nat.sub_zero]
      push_cast; ring
  have hpow_N : (N : ℝ) ^ m = ∏ _j ∈ Finset.range m, (N : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  have hpow_m : (m : ℝ) ^ m = ∏ _j ∈ Finset.range m, (m : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow_N, hfact_prod, hdesc_prod, hpow_m, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hterm :
      ∀ j ∈ Finset.range m,
        (N : ℝ) * ((m - j : ℕ) : ℝ) ≤ ((N - j : ℕ) : ℝ) * (m : ℝ) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    rw [Nat.cast_sub (hjm.le.trans hN), Nat.cast_sub hjm.le]
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [mul_nonneg hj_nn (sub_nonneg.mpr hmN)]
  revert hterm
  induction (Finset.range m) using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hterm
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hterm a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hterm j (Finset.mem_insert_of_mem hj))
      (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- Lower bound on $\mathbb{E}_0[A_{\mathcal{V}}]$ under rank-1 edge probabilities. -/
theorem nullExpectedEdges_rankOneProb_univ_ge {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N)
    (W : Fin N → unitInterval) :
    ((N : ℝ) / (m : ℝ)) ^ m * (wMin W) ^ m ≤
      nullExpectedEdges (rankOneProb (m := m) W) Finset.univ := by
  have h1 := nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow (m := m) W Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact (mul_le_mul_of_nonneg_right (div_pow_le_choose hm hN)
    (pow_nonneg (wMin_nonneg W) m)).trans h1

/-- Lower bound on $\mathbb{E}_0[A_{D, D^c}]$ under rank-1 edge probabilities. -/
theorem nullExpectedOddCut_rankOneProb_ge {m N : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {D : Finset (Fin N)} (hDc : m - 1 ≤ N - D.card) :
    (D.card : ℝ) * (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ m ≤
      nullExpectedOddCut (rankOneProb (m := m) W) D := by
  have hm1 : 1 ≤ m := by omega
  have h1 := weightSum_mul_nullExpectedEdges_compl_le_nullExpectedOddCut hm1 W D
  have hWD := card_mul_wMin_le_weightSum W D
  have hcompl := nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow (m := m - 1) W Dᶜ
  have hcard_compl : Dᶜ.card = N - D.card := by simp [Finset.card_compl]
  rw [hcard_compl] at hcompl
  have hch := div_pow_le_choose (by omega : 1 ≤ m - 1) hDc
  have hcompl' :
      (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ (m - 1) ≤
        nullExpectedEdges (rankOneProb (m := m - 1) W) Dᶜ :=
    (mul_le_mul_of_nonneg_right hch (pow_nonneg (wMin_nonneg W) (m - 1))).trans hcompl
  have hcompl'_nn :
      0 ≤ (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ (m - 1) :=
    mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
      (pow_nonneg (wMin_nonneg W) _)
  have hmul := mul_le_mul hWD hcompl' hcompl'_nn (weightSum_nonneg W D)
  have hpow : (wMin W) * (wMin W) ^ (m - 1) = (wMin W) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  have halg :
      (D.card : ℝ) * wMin W *
          ((((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ (m - 1)) =
        (D.card : ℝ) * (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ m := by
    rw [← hpow]; ring
  rw [← halg]
  exact hmul.trans h1

/-- When $\mathbb{E}_0[A_D]$ exceeds the regularization floor and `RankOneHeterogeneityCond` holds,
$\mathbb{E}_0[A_{D, D^c}] \ge c_m |D| \log^2(N / |D|)$. -/
theorem nullExpectedOddCut_rankOneProb_ge_of_floor {m N n : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {δm : ℝ} (hδm0 : 0 ≤ δm) (hδm1 : δm < 1)
    (hwMin : 0 < wMin W) (hn1 : 1 ≤ n) (h2nN : 2 * n ≤ N)
    (hRank : 1 ≤ ((N : ℝ) / (n : ℝ)) ^ ((m : ℝ) - 1 - δm) * (wMin W) ^ m)
    {D : Finset (Fin N)} (hDm : m ≤ D.card) (hDn : D.card ≤ n)
    (hfloor : ((D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1)) *
      (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) ≤
      nullExpectedEdges (rankOneProb (m := m) W) D) :
    (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) *
        (D.card : ℝ) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ 2 ≤
      nullExpectedOddCut (rankOneProb (m := m) W) D := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm1.trans hDm)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hDN : D.card < N := by omega
  have hlog_pos : 0 < Real.log ((N : ℝ) / (D.card : ℝ)) :=
    Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN))
  have hWD_pow :
      ((D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1)) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) ≤
        (weightSum W D) ^ m := by
    have hfact1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h1 := factorial_mul_nullExpectedEdges_le_weightSum_pow m W D
    nlinarith [nullExpectedEdges_nonneg (rankOneProb (m := m) W) D]
  have hWD_ge :
      (D.card : ℝ) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ 2 /
          (N : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) ≤
        weightSum W D := by
    have hrpow := Real.rpow_le_rpow (by positivity) hWD_pow
      (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [← Real.rpow_natCast (weightSum W D) m,
      ← Real.rpow_mul (weightSum_nonneg W D), mul_one_div_cancel hm_pos.ne',
      Real.rpow_one] at hrpow
    have hnum_eq :
        ((D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1)) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) =
          (((D.card : ℝ) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ 2) ^ m) /
            (N : ℝ) ^ (m - 1) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 m, div_mul_eq_mul_div]
    rw [hnum_eq, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((D.card : ℝ) * _) m,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one,
      ← Real.rpow_natCast (N : ℝ) (m - 1), ← Real.rpow_mul hN_pos.le,
      Nat.cast_sub hm1, Nat.cast_one, mul_one_div] at hrpow
    exact hrpow
  have hexp_pos : 0 < (m : ℝ) - 1 - δm := by linarith
  have hNwMin : 1 ≤ (N : ℝ) ^ ((m : ℝ) - 1 - δm) * (wMin W) ^ m := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnr_ge1 : 1 ≤ (n : ℝ) ^ ((m : ℝ) - 1 - δm) := Real.one_le_rpow hn_ge1 hexp_pos.le
    rw [Real.div_rpow hN_pos.le hn_pos.le, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)] at hRank
    linarith
  have hwMin_sub_ge :
      (N : ℝ) ^ (-(((m : ℝ) - 1 - δm) * ((m : ℝ) - 1) / (m : ℝ))) ≤ (wMin W) ^ (m - 1) := by
    have h1 : (N : ℝ) ^ (-((m : ℝ) - 1 - δm)) ≤ (wMin W) ^ m := by
      rw [Real.rpow_neg hN_pos.le,
        inv_le_comm₀ (Real.rpow_pos_of_pos hN_pos _) (pow_pos hwMin m)]
      have hmul := mul_le_mul_of_nonneg_right hNwMin (inv_nonneg.mpr (pow_pos hwMin m).le)
      rw [mul_assoc, mul_inv_cancel₀ (pow_pos hwMin m).ne', mul_one, one_mul] at hmul
      exact hmul
    have hexp_w_nn : (0 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) :=
      div_nonneg (by linarith) hm_pos.le
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) h1 hexp_w_nn
    rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_natCast (wMin W) m,
      ← Real.rpow_mul hwMin.le] at hrpow
    have hexp_w : (m : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
      field_simp [hm_pos.ne']
    rw [hexp_w, Real.rpow_natCast] at hrpow
    refine hrpow.trans_eq' ?_
    congr 1; ring
  have hcompl := nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow (m := m - 1) W Dᶜ
  have hcard_compl : Dᶜ.card = N - D.card := by simp [Finset.card_compl]
  rw [hcard_compl] at hcompl
  have hch := div_pow_le_choose (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ N - D.card)
  have hDc_ge_half : (N : ℝ) / 2 ≤ ((N - D.card : ℕ) : ℝ) := by
    have hsub : ((N - D.card : ℕ) : ℝ) = (N : ℝ) - (D.card : ℝ) := by
      exact_mod_cast Nat.cast_sub hDN.le
    have hDn_r : (D.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDn
    have h2n_r : 2 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2nN
    linarith
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_ge :
      (1 / (2 * ((m - 1 : ℕ) : ℝ))) * (N : ℝ) ≤
        ((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hm1_pos]
    nlinarith
  have hpow_N :
      (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) * (N : ℝ) ^ ((m : ℝ) - 1) ≤
        (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase_ge (m - 1)
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [mul_pow, ← Real.rpow_natCast (N : ℝ) (m - 1)] at h1
    simpa only [hm_sub] using h1
  have hN_net_ge1 :
      1 ≤ (N : ℝ) ^ (-(((m : ℝ) - 1) / (m : ℝ))) * (N : ℝ) ^ ((m : ℝ) - 1) *
        (N : ℝ) ^ (-(((m : ℝ) - 1 - δm) * ((m : ℝ) - 1) / (m : ℝ))) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    have hexp_eq :
        -(((m : ℝ) - 1) / (m : ℝ)) + ((m : ℝ) - 1) +
          -(((m : ℝ) - 1 - δm) * ((m : ℝ) - 1) / (m : ℝ)) =
          ((m : ℝ) - 1) * δm / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    rw [hexp_eq]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N))
      (div_nonneg (mul_nonneg (by linarith) hδm0) hm_pos.le)
  have hmain := weightSum_mul_nullExpectedEdges_compl_le_nullExpectedOddCut hm1 W D
  calc
    (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) *
        (D.card : ℝ) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ 2
      = ((D.card : ℝ) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ 2) *
          ((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) * 1) := by ring
    _ ≤ ((D.card : ℝ) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ 2) *
          ((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) *
            ((N : ℝ) ^ (-(((m : ℝ) - 1) / (m : ℝ))) * (N : ℝ) ^ ((m : ℝ) - 1) *
              (N : ℝ) ^ (-(((m : ℝ) - 1 - δm) * ((m : ℝ) - 1) / (m : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_net_ge1 (by positivity))
          (by positivity)
    _ = ((D.card : ℝ) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ 2 /
            (N : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ))) *
          (((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) * (N : ℝ) ^ ((m : ℝ) - 1)) *
            (N : ℝ) ^ (-(((m : ℝ) - 1 - δm) * ((m : ℝ) - 1) / (m : ℝ)))) := by
        rw [Real.rpow_neg hN_pos.le, div_eq_mul_inv]; ring
    _ ≤ weightSum W D *
          ((((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * (wMin W) ^ (m - 1)) :=
        mul_le_mul hWD_ge (mul_le_mul hpow_N hwMin_sub_ge (by positivity) (by positivity))
          (by positivity) (weightSum_nonneg W D)
    _ ≤ weightSum W D * nullExpectedEdges (rankOneProb (m := m - 1) W) Dᶜ :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hch (pow_nonneg (wMin_nonneg W) (m - 1))).trans hcompl)
          (weightSum_nonneg W D)
    _ ≤ nullExpectedOddCut (rankOneProb (m := m) W) D := hmain

private lemma rank1_den_tendsto_atTop {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) :
    Filter.Tendsto (fun k ↦ (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm))
      Filter.atTop Filter.atTop := by
  have hm1 : 1 ≤ m := by omega
  have hhh1 : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k :=
    Eventually.of_forall fun k ↦ ⟨hm1.trans (hn k).1, (hn k).2⟩
  have hbranch2 := hRank1.tendsto_wMax_div_wMin_pow_div_wMin_mul_rpow hhh1
  have hpos : ∀ᶠ k in Filter.atTop,
      ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm))⁻¹ ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hRank1.eventually_wMin_pos] with k hwMin
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hm1.trans (hn k).1)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hn k).2; omega)
    exact inv_pos.mpr (mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _))
  have hle_rat : ∀ᶠ k in Filter.atTop,
      ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm))⁻¹ ≤
        (wMax (W k) / wMin (W k)) ^ m /
          ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)) := by
    filter_upwards [hRank1.eventually_wMin_pos] with k hwMin
    have hN0 : 0 < N k := by have := (hn k).2; omega
    have hw_le : wMin (W k) ≤ wMax (W k) :=
      (wMin_le (W k) ⟨0, hN0⟩).trans (le_wMax (W k) ⟨0, hN0⟩)
    have hge1 : 1 ≤ (wMax (W k) / wMin (W k)) ^ m :=
      one_le_pow₀ ((one_le_div hwMin).mpr hw_le)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hge1 (by positivity)
  have hinv_zero :
      Filter.Tendsto (fun k ↦
          ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm))⁻¹)
        Filter.atTop (nhds 0) :=
    squeeze_zero'
      (Eventually.of_forall fun k ↦ inv_nonneg.mpr
        (mul_nonneg (pow_nonneg (wMin_nonneg _) m) (Real.rpow_nonneg (by positivity) _)))
      hle_rat hbranch2
  exact (Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_iff.mpr ⟨hinv_zero, hpos⟩)).congr fun k ↦ inv_inv _

/-- Under `RankOneHeterogeneityCond`, $A_{\mathcal{V}}$ concentrates around
$\mathbb{E}_0[A_{\mathcal{V}}]$ under $\mathbb{P}_0$. -/
theorem rank1_nullMeasure_subEdgeCount_univ_concentrates {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) :
    ∀ δ > 0, Filter.Tendsto (fun k ↦ (nullMeasure (rankOneProb (m := m) (W k))).real {ω |
      |subEdgeCount Finset.univ ω /
        nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1| > δ})
      Filter.atTop (nhds 0) := by
  intro δ hδ
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hkl_pos : 0 < min (klRate δ') (klRate (-δ')) :=
    lt_min (klRate_pos hδ'0)
      (lt_of_lt_of_le (by positivity) (sq_div_two_le_klRate_neg hδ'0.le hδ'1))
  have hm1 : 1 ≤ m := by omega
  have hRank_unfold := hRank1
  rw [rankOneHeterogeneityCond_def] at hRank_unfold
  have hexp_le : (m : ℝ) - 1 - δm ≤ (m : ℝ) := by
    have h1 := hRank_unfold.1; split_ifs at h1
    · linarith
    · linarith [h1.1]
  have hden_atTop := rank1_den_tendsto_atTop hm W hn hRank1
  have hEV_atTop :
      Filter.Tendsto (fun k ↦ nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ)
        Filter.atTop Filter.atTop := by
    have hmul := hden_atTop.const_mul_atTop (by positivity : 0 < (1 / (m : ℝ)) ^ m)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hmul
    filter_upwards [hRank1.eventually_wMin_pos] with k hwMin
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hm1.trans (hn k).1)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hn k).2; omega)
    have hNn_ge1 : (1 : ℝ) ≤ (N k : ℝ) / (n k : ℝ) :=
      (one_le_div hn_pos).mpr (by exact_mod_cast (hn k).2.le)
    have hrpow_le : ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) ≤ (N k : ℝ) ^ m := by
      have h1 : ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) ≤ ((N k : ℝ) / (n k : ℝ)) ^ m := by
        rw [← Real.rpow_natCast ((N k : ℝ) / (n k : ℝ)) m]
        exact Real.rpow_le_rpow_of_exponent_le hNn_ge1 hexp_le
      have hdiv_le : (N k : ℝ) / (n k : ℝ) ≤ (N k : ℝ) :=
        div_le_self hN_pos.le (by exact_mod_cast (hm1.trans (hn k).1))
      exact h1.trans (pow_le_pow_left₀ (by positivity) hdiv_le m)
    have hlow :
        (1 / (m : ℝ)) ^ m *
            ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)) ≤
          ((N k : ℝ) / (m : ℝ)) ^ m * (wMin (W k)) ^ m := by
      rw [div_eq_mul_inv, mul_pow, one_pow, one_mul]
      calc
        ((m : ℝ)⁻¹) ^ m * ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm))
          ≤ ((m : ℝ)⁻¹) ^ m * ((wMin (W k)) ^ m * (N k : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
              (by positivity)
        _ = ((N k : ℝ) / (m : ℝ)) ^ m * (wMin (W k)) ^ m := by
          rw [div_eq_mul_inv, mul_pow]; ring
    exact hlow.trans
      (nullExpectedEdges_rankOneProb_univ_ge hm1
        (by have := (hn k).1; have := (hn k).2; omega) (W k))
  have hexp_tendsto :
      Filter.Tendsto (fun k ↦
          2 * Real.exp (-min (klRate δ') (klRate (-δ')) *
            nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ))
        Filter.atTop (nhds 0) := by
    have hneg :
        Filter.Tendsto (fun k ↦
            -min (klRate δ') (klRate (-δ')) *
              nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ)
          Filter.atTop Filter.atBot := by
      simpa only [neg_mul, Function.comp_def] using
        tendsto_neg_atTop_atBot.comp (hEV_atTop.const_mul_atTop hkl_pos)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_tendsto
  filter_upwards [Filter.tendsto_atTop.mp hEV_atTop 1] with k hEV1
  have hEV_pos : 0 < nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ := by linarith
  have hmono :
      (nullMeasure (rankOneProb (m := m) (W k))).real {ω |
          |subEdgeCount Finset.univ ω /
            nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1| > δ} ≤
        (nullMeasure (rankOneProb (m := m) (W k))).real {ω |
          |subEdgeCount Finset.univ ω /
            nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ - 1| > δ'} :=
    measureReal_mono fun _ hω ↦ (min_le_left δ (1 / 2)).trans_lt hω
  have hch := nullMeasure_real_abs_subEdgeCount_div_sub_one_gt_le
    (rankOneProb (m := m) (W k)) Finset.univ hEV_pos hδ'0 hδ'1
  have h1 :
      Real.exp (-nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ * klRate δ') ≤
        Real.exp (-min (klRate δ') (klRate (-δ')) *
          nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left (klRate δ') (klRate (-δ'))])
  have h2 :
      Real.exp (-nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ * klRate (-δ')) ≤
        Real.exp (-min (klRate δ') (klRate (-δ')) *
          nullExpectedEdges (rankOneProb (m := m) (W k)) Finset.univ) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right (klRate δ') (klRate (-δ'))])
  linarith [hmono.trans hch]

end PlugInConsistencyBounds

end Papers.arxiv_2104_04047
