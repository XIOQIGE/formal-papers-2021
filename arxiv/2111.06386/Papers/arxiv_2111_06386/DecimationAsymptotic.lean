module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2111_06386.DecimationDetector
public import Papers.arxiv_2111_06386.Defs
public import Papers.arxiv_2111_06386.OverlayCodes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2111_06386.AddNoiseAsymptotic
import Papers.arxiv_2111_06386.AddNoiseTargeted
import Papers.arxiv_2111_06386.DecimationModification
import Papers.arxiv_2111_06386.GaussianPosterior

/-!
# Code Modification 2: Asymptotic Corollary (`cor:2ndcode`) and Helpers

Formalizes overlay-code pullback/restriction (`overlayCode_embed`, `overlayCode_restrict`),
upper and asymptotic lower bounds on `targetedAuthExponentParam`, second-moment integrability of
`addNoiseEncoder`, and the asymptotic order-of-magnitude corollary for repaired Code Modification 2
(`decimationModification_asymptotic_eventually` and `decimationModification_asymptotic_exists`,
corresponding to `code:decimate_alt` and `cor:2ndcode`) from Graves, Beemer, Kliewer, Kosut, and
Yu, *"Keyless Authentication for AWGN Channels"*, `arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.overlayCode_embed`,
  `Papers.arxiv_2111_06386.overlayCode_restrict`: pulling back and restricting an `(r, K, γ)`-
  overlay code along an injection or subset (`main.tex:608`).
- `Papers.arxiv_2111_06386.zero_mem_uniformOverlayLevels`,
  `Papers.arxiv_2111_06386.targetedAuthExponentParam_le_div_add`: upper bound
  `λ ≤ ρ_Δ / (ρ_Dec + ρ_Δ)` when `0 ∈ K`.
- `Papers.arxiv_2111_06386.integrable_sq_addNoiseEncoder`: coordinatewise second-moment
  integrability for `addNoiseEncoder` (and hence `decimateCodeFull`).
- `Papers.arxiv_2111_06386.decimationModification_asymptotic_eventually`: full two-stage
  high-probability asymptotic guarantee (`≥ 1 - (2 + √(2/π)) e^{-n} → 1` over
  `addNoiseShiftMeasure` and `≥ 1 - e^{-n} - e^{-n/2}` over uniform `powersetCard` subsets) for
  rate, power, decoding error, and untargeted false-authentication bounds (`code:decimate_alt`,
  `cor:2ndcode`, `main.tex:877-901`, `928-948`).
- `Papers.arxiv_2111_06386.decimationModification_asymptotic_exists`: existential asymptotic
  corollary yielding a concrete shift `t` and decimated subset `MDagger` for sufficiently large
  `n`.

## Source correspondence

In `main.tex`:
- Section `sec:results`, Remark 2 after `def:overlay` (lines 607–609): `overlayCode_embed`,
  `overlayCode_restrict`.
- Section `sec:results`, Code Modification Corollary `code:decimate_alt` (lines 877–901) and
  Corollary `cor:2ndcode` (lines 928–948): `decimationModification_asymptotic_eventually`,
  `decimationModification_asymptotic_exists`.

## Formalization Notes

In `cor:2ndcode` (`main.tex`, line 931), the printed hypothesis
$r_{\mathcal{H}} = \Omega(n^{-1}\log n)$ does not prevent $\sqrt{2 n e^{-n r_{\mathcal{H}}}} \to
\infty$ (e.g. $r_{\mathcal{H}}(n) = \frac{\log n}{2n}$, `counterexample_cor_2ndcode_slow_rate`),
and absorbing the linear-in-$n$ prefactor of `thm:2ndcode` into $e^{-O(n \rho_{\Delta}^2)}$
additionally requires $\log n = o(n \rho_{\Delta}^2)$ (satisfied in the capacity proof
`main.tex:1005-1006`). Both asymptotic theorems assume $0 < r_0 \le r_{\mathcal{H}_n}$ and
$\log n / (n \rho_{\Delta,n}^2) \to 0$. See `Papers/arxiv_2111_06386/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. Overlay code embedding, restriction, and uniform level `0` -/

/-- Pulling back an `(r, K, γ)`-overlay code along an injection `ι : M ↪ M₀` yields a
`((log |M|) / n, K, γ)`-overlay code on `M` whenever `0 < (log |M|) / n`. -/
theorem overlayCode_embed {M M₀ : Type*} [Fintype M] [Fintype M₀] {n : ℕ}
    (ι : M ↪ M₀) {r γ : ℝ} {K : Finset ℝ} {f : M₀ → Fin n → ℝ}
    (hf : IsOverlayCode r K γ f)
    (hr' : 0 < Real.log (Fintype.card M : ℝ) / (n : ℝ)) :
    IsOverlayCode (Real.log (Fintype.card M : ℝ) / (n : ℝ)) K γ (fun m ↦ f (ι m)) where
  subset_Ico := hf.subset_Ico
  pos_rate := hr'
  half_lt_gamma := hf.half_lt_gamma
  gamma_lt_one := hf.gamma_lt_one
  range_subset m i := hf.range_subset (ι m) i
  rate_ge := le_rfl
  level_count m k hk := hf.level_count (ι m) k hk
  pairwise_overlap m m' hmm' :=
    hf.pairwise_overlap (ι m) (ι m') fun h ↦ hmm' (ι.injective h)

/-- Restricting an `(r, K, γ)`-overlay code to a subset `S : Finset M₀` yields a
`((log |S|) / n, K, γ)`-overlay code on `S` (`main.tex:608`). -/
theorem overlayCode_restrict {M₀ : Type*} [Fintype M₀] {n : ℕ}
    (S : Finset M₀) {r γ : ℝ} {K : Finset ℝ} {f : M₀ → Fin n → ℝ}
    (hf : IsOverlayCode r K γ f)
    (hr' : 0 < Real.log (S.card : ℝ) / (n : ℝ)) :
    IsOverlayCode (Real.log (S.card : ℝ) / (n : ℝ)) K γ (fun m : S ↦ f m.1) := by
  have hcard : Real.log (Fintype.card S : ℝ) / (n : ℝ) = Real.log (S.card : ℝ) / (n : ℝ) := by
    rw [Fintype.card_coe]
  rw [← hcard]
  exact overlayCode_embed ⟨Subtype.val, Subtype.val_injective⟩ hf (hcard ▸ hr')

/-- When `1 ≤ L`, the zero resource level belongs to `uniformOverlayLevels L`. -/
theorem zero_mem_uniformOverlayLevels {L : ℕ} (hL : 1 ≤ L) :
    (0 : ℝ) ∈ uniformOverlayLevels L := by
  rw [uniformOverlayLevels_def]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, by simp⟩

/-! ### 2. Upper bound on `targetedAuthExponentParam` and encoder second moments -/

/-- When `0 ∈ K` and `K ⊂ [0, 1)`, the exponent parameter satisfies
`0 ≤ λ ≤ ρ_Δ / (ρ_Dec + ρ_Δ)` (in particular `λ ≤ ρ_Δ / ρ_Dec` and `λ ≤ 1`). -/
theorem targetedAuthExponentParam_le_div_add {ρDec ρDelta ρAdv δ γ : ℝ} {K : Finset ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 ≤ ρDelta) (hρAdv : 0 < ρAdv) (hδ : 0 ≤ δ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hK_ico : ∀ k ∈ K, k ∈ Set.Ico (0 : ℝ) 1) (h0 : (0 : ℝ) ∈ K) :
    0 ≤ targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ ∧
      targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ ≤ ρDelta / (ρDec + ρDelta) := by
  have hK_ne : K.Nonempty := ⟨0, h0⟩
  rw [targetedAuthExponentParam_eq_max_min' ρDec ρDelta ρAdv δ K γ hK_ne]
  refine ⟨le_max_left _ _, max_le (div_nonneg hρDelta (by positivity)) ?_⟩
  have hterm_le :
      1 - (1 + δ) * ((0 : ℝ) ^ 2 * ρDelta + ρDec) /
          (γ * residualAdvVar ρDec ρDelta ρAdv 0 +
            (1 - γ) * residualAdvVar ρDec ρDelta ρAdv (overlayNextLevel K 0)) ≤
        ρDelta / (ρDec + ρDelta) := by
    let d₀ := overlayNextLevel K 0
    have hd₀_mem : d₀ ∈ overlayExtendedLevels K :=
      (overlayNextLevel_mem_and_gt (K := K) zero_lt_one).1
    have hd₀_bounds : 0 ≤ d₀ ∧ d₀ ≤ 1 := by
      rw [overlayExtendedLevels_def, Finset.mem_insert] at hd₀_mem
      rcases hd₀_mem with hd₀_eq | hK
      · rw [hd₀_eq]; exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨(hK_ico d₀ hK).1, (hK_ico d₀ hK).2.le⟩
    have hd₀_sq : d₀ ^ 2 ≤ 1 := by nlinarith only [hd₀_bounds.1, hd₀_bounds.2]
    have hτ0 : residualAdvVar ρDec ρDelta ρAdv 0 = ρDec := by
      rw [residualAdvVar_def]; simp
    have hτd₀_pos : 0 < residualAdvVar ρDec ρDelta ρAdv d₀ := by
      rw [residualAdvVar_def]; positivity
    have hτd₀_le : residualAdvVar ρDec ρDelta ρAdv d₀ ≤ ρDelta + ρDec := by
      rw [residualAdvVar_def]
      have hfrac : d₀ ^ 2 * ρDelta * ρAdv / (d₀ ^ 2 * ρDelta + ρAdv) ≤ ρDelta := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : d₀ ^ 2 * ρDelta * ρAdv ≤ 1 * ρDelta * ρAdv :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd₀_sq hρDelta) hρAdv.le
        have h2 : 0 ≤ d₀ ^ 2 * ρDelta ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith only [h1, h2]
      linarith only [hfrac]
    let den := γ * residualAdvVar ρDec ρDelta ρAdv 0 +
      (1 - γ) * residualAdvVar ρDec ρDelta ρAdv d₀
    have hden_pos : 0 < den := by
      dsimp only [den]; rw [hτ0]
      let m := min ρDec (residualAdvVar ρDec ρDelta ρAdv d₀)
      have hm_pos : 0 < m := lt_min hρDec hτd₀_pos
      have h1 : γ * m ≤ γ * ρDec := mul_le_mul_of_nonneg_left (min_le_left _ _) hγ0
      have h2 : (1 - γ) * m ≤ (1 - γ) * residualAdvVar ρDec ρDelta ρAdv d₀ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hγ1)
      have hm_eq : γ * m + (1 - γ) * m = m := by ring
      linarith only [hm_pos, h1, h2, hm_eq]
    have hden_le : den ≤ ρDec + ρDelta := by
      dsimp only [den]; rw [hτ0]
      have h1 : γ * ρDec ≤ γ * (ρDec + ρDelta) :=
        mul_le_mul_of_nonneg_left (by linarith only [hρDelta]) hγ0
      have h2 : (1 - γ) * residualAdvVar ρDec ρDelta ρAdv d₀ ≤ (1 - γ) * (ρDec + ρDelta) :=
        mul_le_mul_of_nonneg_left (by linarith only [hτd₀_le]) (sub_nonneg.mpr hγ1)
      have heq : γ * (ρDec + ρDelta) + (1 - γ) * (ρDec + ρDelta) = ρDec + ρDelta := by ring
      linarith only [h1, h2, heq]
    have hnum_ge : ρDec ≤ (1 + δ) * ((0 : ℝ) ^ 2 * ρDelta + ρDec) := by
      have h1 : (0 : ℝ) ^ 2 * ρDelta + ρDec = ρDec := by ring
      rw [h1]; nlinarith only [hδ, hρDec]
    have hfrac_ge : ρDec / (ρDec + ρDelta) ≤
        (1 + δ) * ((0 : ℝ) ^ 2 * ρDelta + ρDec) / den :=
      (div_le_div_iff₀ (by positivity) hden_pos).mpr
        (by nlinarith only [hnum_ge, hden_le, hρDec, hden_pos])
    have hsub_eq : 1 - ρDec / (ρDec + ρDelta) = ρDelta / (ρDec + ρDelta) := by
      field_simp [(by positivity : ρDec + ρDelta ≠ 0)]; ring
    linarith only [hfrac_ge, hsub_eq]
  exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ h0)).trans hterm_le

/-- Coordinatewise second-moment integrability under `addNoiseEncoder` (and hence under
`decimateCodeFull`). -/
theorem integrable_sq_addNoiseEncoder {M : Type*} [MeasurableSpace M] {n : ℕ}
    (H : DeterministicCode M n) (ρDelta : ℝ) (f t : M → Fin n → ℝ) (m : M) (i : Fin n) :
    Integrable (fun y : Fin n → ℝ ↦ (y i) ^ 2) (addNoiseEncoder H ρDelta f t m) := by
  rw [addNoiseEncoder_def]
  let ρ : Fin n → ℝ := fun j ↦ (f m j) ^ 2 * ρDelta
  have hmeas_map : Measurable (fun (g : Fin n → ℝ) (j : Fin n) ↦ H.encoder m j + t m j + g j) :=
    measurable_pi_iff.mpr fun _ ↦ by fun_prop
  rw [integrable_map_measure (by fun_prop : Measurable fun y : Fin n → ℝ ↦
    (y i) ^ 2).aestronglyMeasurable hmeas_map.aemeasurable]
  have heval : MeasurePreserving (Function.eval i) (heteroGaussian ρ)
      (gaussianReal 0 (ρ i).toNNReal) := by
    rw [heteroGaussian_def]
    exact measurePreserving_eval (fun j : Fin n ↦ gaussianReal 0 (ρ j).toNNReal) i
  have hint_1d : Integrable (fun u : ℝ ↦ (H.encoder m i + t m i + u) ^ 2)
      (gaussianReal 0 (ρ i).toNNReal) := by
    have hexp : (fun u : ℝ ↦ (H.encoder m i + t m i + u) ^ 2) = fun u : ℝ ↦
        (H.encoder m i + t m i) ^ 2 + 2 * (H.encoder m i + t m i) * u + u ^ 2 := by
      ext u; ring
    rw [hexp]
    have hintu : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 (ρ i).toNNReal) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have hintu2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 (ρ i).toNNReal) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact ((integrable_const _).add (hintu.const_mul _)).add hintu2
  have hcomp := heval.integrable_comp_of_integrable hint_1d
  simpa only [Function.comp_def, Function.eval] using hcomp

/-! ### 3. Asymptotic Code Modification 2 (`code:decimate_alt` and `cor:2ndcode`) -/

private lemma tendsto_mul_div_add_const_zero' {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (a b c : ℝ) (hc : 0 < c) :
    Tendsto (fun n ↦ a * g n / (b * g n + c)) atTop (𝓝 0) := by
  simpa [Pi.div_def, zero_div, hc.ne'] using
    (hg.const_mul a).div ((hg.const_mul b).add tendsto_const_nhds) (by linarith : b * 0 + c ≠ 0)

private lemma eventually_le_targetedAuthExponentParam {ρDec ρAdv γ : ℝ} {L : ℕ}
    (hρDec : 0 < ρDec) (hρAdv : 0 < ρAdv) (hγ0 : 0 ≤ γ) (hγ2 : γ < 1) (hL : 1 ≤ L)
    {ρDelta δ : ℕ → ℝ}
    (hρDelta_pos : ∀ n, 0 < ρDelta n) (hρDelta_lim : Tendsto ρDelta atTop (𝓝 0))
    (hδ_ratio : Tendsto (fun n ↦ δ n / ρDelta n) atTop (𝓝 0)) :
    ∃ c_lam : ℝ, 0 < c_lam ∧
      ∀ᶠ n in atTop, c_lam * ρDelta n ≤
        targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) (uniformOverlayLevels L) γ := by
  let K := uniformOverlayLevels L
  have hK_ico := uniformOverlayLevels_subset_Ico L
  have hK_ne : K.Nonempty := ⟨0, zero_mem_uniformOverlayLevels hL⟩
  let A_k (k : ℝ) : ℝ := (1 - γ) * ((overlayNextLevel K k) ^ 2 - k ^ 2)
  have hAk_pos : ∀ k ∈ K, 0 < A_k k := fun k hk ↦ by
    have hk0 := (hK_ico k hk).1
    have hdk := (overlayNextLevel_mem_and_gt (K := K) (hK_ico k hk).2).2
    have hsq : k ^ 2 < (overlayNextLevel K k) ^ 2 := by nlinarith only [hk0, hdk]
    exact mul_pos (sub_pos.mpr hγ2) (sub_pos.mpr hsq)
  let c_lam : ℝ := K.inf' hK_ne fun k ↦ A_k k / (2 * (ρAdv + ρDec))
  have hc_lam_pos : 0 < c_lam :=
    (Finset.lt_inf'_iff hK_ne).mpr fun k hk ↦ div_pos (hAk_pos k hk) (by positivity)
  have hev_each : ∀ k ∈ K, ∀ᶠ n : ℕ in atTop,
      c_lam * ρDelta n ≤
        1 - (1 + δ n) * (k ^ 2 * ρDelta n + ρDec) /
          (γ * residualAdvVar ρDec (ρDelta n) ρAdv k +
            (1 - γ) * residualAdvVar ρDec (ρDelta n) ρAdv (overlayNextLevel K k)) := by
    intro k hk
    let dk := overlayNextLevel K k
    let errFn (n : ℕ) : ℝ :=
      (δ n / ρDelta n) * (k ^ 2 * ρDelta n + ρDec) +
        γ * k ^ 4 * ρDelta n / (k ^ 2 * ρDelta n + ρAdv) +
        (1 - γ) * dk ^ 4 * ρDelta n / (dk ^ 2 * ρDelta n + ρAdv)
    have herr_lim : Tendsto errFn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (δ n / ρDelta n) * (k ^ 2 * ρDelta n + ρDec)) atTop (𝓝 0) := by
        simpa using hδ_ratio.mul ((hρDelta_lim.const_mul (k ^ 2)).add tendsto_const_nhds)
      have h2 := tendsto_mul_div_add_const_zero' hρDelta_lim (γ * k ^ 4) (k ^ 2) ρAdv hρAdv
      have h3 :=
        tendsto_mul_div_add_const_zero' hρDelta_lim ((1 - γ) * dk ^ 4) (dk ^ 2) ρAdv hρAdv
      simpa using (h1.add h2).add h3
    filter_upwards [herr_lim.eventually (Iio_mem_nhds (half_pos (hAk_pos k hk)))] with n hn_err
    have hρn := hρDelta_pos n
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ2
    let den := γ * residualAdvVar ρDec (ρDelta n) ρAdv k +
      (1 - γ) * residualAdvVar ρDec (ρDelta n) ρAdv dk
    have hden_pos : 0 < den := by
      dsimp only [den]; rw [residualAdvVar_def, residualAdvVar_def]
      have htau_k : 0 < k ^ 2 * ρDelta n * ρAdv / (k ^ 2 * ρDelta n + ρAdv) + ρDec := by positivity
      have htau_dk : 0 < dk ^ 2 * ρDelta n * ρAdv / (dk ^ 2 * ρDelta n + ρAdv) + ρDec := by
        positivity
      nlinarith only [hγ0, h1γ, htau_k, htau_dk]
    have hden_le : den ≤ ρAdv + ρDec := by
      have htau_le (a : ℝ) : residualAdvVar ρDec (ρDelta n) ρAdv a ≤ ρAdv + ρDec := by
        rw [residualAdvVar_def]
        have h1 : a ^ 2 * ρDelta n * ρAdv / (a ^ 2 * ρDelta n + ρAdv) ≤ ρAdv := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hρn, hρAdv, sq_nonneg a]
        linarith only [h1]
      dsimp only [den]
      have h1 : γ * residualAdvVar ρDec (ρDelta n) ρAdv k ≤ γ * (ρAdv + ρDec) :=
        mul_le_mul_of_nonneg_left (htau_le k) hγ0
      have h2 : (1 - γ) * residualAdvVar ρDec (ρDelta n) ρAdv dk ≤ (1 - γ) * (ρAdv + ρDec) :=
        mul_le_mul_of_nonneg_left (htau_le dk) h1γ.le
      have heq : γ * (ρAdv + ρDec) + (1 - γ) * (ρAdv + ρDec) = ρAdv + ρDec := by ring
      linarith only [h1, h2, heq]
    have hnum_id :
        den - (1 + δ n) * (k ^ 2 * ρDelta n + ρDec) = (A_k k - errFn n) * ρDelta n := by
      dsimp only [den, A_k, dk, errFn]; rw [residualAdvVar_def, residualAdvVar_def]
      field_simp [(by positivity : k ^ 2 * ρDelta n + ρAdv ≠ 0),
        (by positivity : dk ^ 2 * ρDelta n + ρAdv ≠ 0), hρn.ne']; ring
    have hstep1 : c_lam * ρDelta n ≤ (A_k k / 2) * ρDelta n / den := by
      rw [le_div_iff₀ hden_pos]
      have h1 : c_lam * (2 * (ρAdv + ρDec)) ≤ A_k k :=
        (le_div_iff₀ (by positivity)).mp (Finset.inf'_le _ hk)
      have h2 : c_lam * den ≤ c_lam * (ρAdv + ρDec) :=
        mul_le_mul_of_nonneg_left hden_le hc_lam_pos.le
      have h3 : c_lam * (ρAdv + ρDec) ≤ A_k k / 2 := by linarith only [h1]
      exact (mul_le_mul_of_nonneg_right (h2.trans h3) hρn.le).trans_eq' (by ring)
    have hstep2 :
        (A_k k / 2) * ρDelta n / den ≤ 1 - (1 + δ n) * (k ^ 2 * ρDelta n + ρDec) / den := by
      rw [one_sub_div hden_pos.ne', hnum_id, div_le_div_iff_of_pos_right hden_pos]
      nlinarith only [hn_err, hρn, hden_pos]
    exact hstep1.trans hstep2
  refine ⟨c_lam, hc_lam_pos, ?_⟩
  filter_upwards [(eventually_all_finset K).mpr hev_each] with n hn
  rw [targetedAuthExponentParam_eq_max_min' ρDec (ρDelta n) ρAdv (δ n) K γ hK_ne]
  refine le_max_of_le_right ((Finset.le_min'_iff _ _).mpr fun y hy ↦ ?_)
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩; exact hn k hk

private lemma addNoisePowerBound_le_uniform {ωH rH ρDelta ωBar rBar C₁ : ℝ}
    {K : Finset ℝ} {L n : ℕ} (hn1 : 1 ≤ n) (hL : 1 ≤ L)
    (hK_card : K.card = L) (hKt_card : (overlayExtendedLevels K).card = L + 1)
    (hωH_nn : 0 ≤ ωH) (hωn : ωH ≤ ωBar) (hrH_nn : 0 ≤ rH) (hrn_hi : rH ≤ rBar)
    (hρDelta_pos : 0 < ρDelta) (hρ1 : ρDelta ≤ 1)
    (hC₁ : C₁ = 2 * Real.sqrt (2 * ωBar * (rBar + 1)) +
      (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) + 1) :
    addNoisePowerBound ωH rH ρDelta K n ≤ ωH + C₁ * Real.sqrt ρDelta := by
  rw [addNoisePowerBound_def]
  have hωBar_nn : 0 ≤ ωBar := hωH_nn.trans hωn
  have hrBar_nn : 0 ≤ rBar := hrH_nn.trans hrn_hi
  have hsqrt_term :
      2 * Real.sqrt (2 * ωH * ρDelta * (rH + 1)) ≤
        (2 * Real.sqrt (2 * ωBar * (rBar + 1))) * Real.sqrt ρDelta := by
    have hmul1 : 2 * ωH * (rH + 1) ≤ 2 * ωBar * (rBar + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hωn zero_le_two) (add_le_add hrn_hi le_rfl)
        (by linarith only [hrH_nn]) (mul_nonneg zero_le_two hωBar_nn)
    have h1 : 2 * ωH * ρDelta * (rH + 1) ≤ (2 * ωBar * (rBar + 1)) * ρDelta := by
      calc 2 * ωH * ρDelta * (rH + 1) = (2 * ωH * (rH + 1)) * ρDelta := by ring
        _ ≤ (2 * ωBar * (rBar + 1)) * ρDelta :=
            mul_le_mul_of_nonneg_right hmul1 hρDelta_pos.le
    calc 2 * Real.sqrt (2 * ωH * ρDelta * (rH + 1))
        ≤ 2 * Real.sqrt ((2 * ωBar * (rBar + 1)) * ρDelta) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) zero_le_two
      _ = (2 * Real.sqrt (2 * ωBar * (rBar + 1))) * Real.sqrt ρDelta := by
            have hnn : 0 ≤ 2 * ωBar * (rBar + 1) :=
              mul_nonneg (mul_nonneg zero_le_two hωBar_nn) (by linarith only [hrBar_nn])
            rw [Real.sqrt_mul hnn]; ring
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hlog_div : Real.log (L : ℝ) / (n : ℝ) ≤ Real.log (L : ℝ) :=
    div_le_self hlogL_nn (by exact_mod_cast hn1)
  have hbrack :
      1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
          (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)) ≤
        1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ)) := by
    rw [hKt_card, hK_card]
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hrn_hi (le_refl (1 : ℝ))) hlog_div)
      (by positivity : 0 ≤ 8 * ((L + 1 : ℕ) : ℝ))
    linarith only [hmul]
  have hρ_le_sqrt : ρDelta ≤ Real.sqrt ρDelta :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left hρDelta_pos.le hρ1)
  have hlin_term :
      ρDelta * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
          (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ))) ≤
        (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) * Real.sqrt ρDelta := by
    have hpos_rhs : 0 ≤ 1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ)) := by
      have h1 : 0 ≤ rBar + 1 + Real.log (L : ℝ) := by linarith only [hrBar_nn, hlogL_nn]
      positivity
    calc ρDelta * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
          (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)))
        ≤ ρDelta * (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hbrack hρDelta_pos.le
      _ ≤ Real.sqrt ρDelta *
          (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) :=
            mul_le_mul_of_nonneg_right hρ_le_sqrt hpos_rhs
      _ = (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) * Real.sqrt ρDelta :=
            mul_comm _ _
  rw [hC₁]
  linarith only [hsqrt_term, hlin_term, Real.sqrt_nonneg ρDelta]

private lemma decimationGridBoundRepaired_le_mul
    {ωH rH ρDec ρDelta δ lam ωTotBar rBar Mθ : ℝ} {K : Finset ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hρDec : 0 < ρDec) (hρ1 : ρDelta ≤ 1)
    (hδ_pos : 0 < δ) (hδ1 : δ < 1) (hlam_nn : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hrH_nn : 0 ≤ rH) (hrn_hi : rH ≤ rBar)
    (hωbar_tot : addNoisePowerBound ωH rH ρDelta K n ≤ ωTotBar)
    (hMθ_def : Mθ = max 1 (3 * (ωTotBar + (1 + ρDec) * (4 + 2 * rBar))))
    (hn_Mθ : 4 * Mθ ≤ (n : ℝ)) :
    decimationGridBoundRepaired ωH rH ρDec ρDelta δ K lam n ≤ Mθ * (n : ℝ) := by
  rw [decimationGridBoundRepaired_def, decimationGridBound_def]
  have hMθ_ge1 : 1 ≤ Mθ := by rw [hMθ_def]; exact le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hrBar_nn : 0 ≤ rBar := hrH_nn.trans hrn_hi
  have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith only [hlam_nn, hlam1]
  have h1 : 1 + δ + 2 * lam ^ 2 + 2 * rH ≤ 4 + 2 * rBar := by
    linarith only [hδ1, hlam_sq, hrn_hi]
  have h1_nn : 0 ≤ 1 + δ + 2 * lam ^ 2 + 2 * rH := by
    have hsq := sq_nonneg lam
    linarith only [hδ_pos, hsq, hrH_nn]
  have h2 : (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH) ≤
      (1 + ρDec) * (4 + 2 * rBar) :=
    mul_le_mul (by linarith only [hρ1]) h1 h1_nn (add_nonneg zero_le_one hρDec.le)
  have hpar : addNoisePowerBound ωH rH ρDelta K n +
      (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH) ≤
      ωTotBar + (1 + ρDec) * (4 + 2 * rBar) := by
    linarith only [hωbar_tot, h2]
  have h3_le : 3 * (ωTotBar + (1 + ρDec) * (4 + 2 * rBar)) ≤ Mθ := by
    rw [hMθ_def]; exact le_max_right _ _
  have hrad_le : 3 * (n : ℝ) * (addNoisePowerBound ωH rH ρDelta K n +
      (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH)) ≤ (Mθ * (n : ℝ)) ^ 2 := by
    calc 3 * (n : ℝ) * (addNoisePowerBound ωH rH ρDelta K n +
            (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH))
        = (n : ℝ) * (3 * (addNoisePowerBound ωH rH ρDelta K n +
            (ρDelta + ρDec) * (1 + δ + 2 * lam ^ 2 + 2 * rH))) := by ring
      _ ≤ (n : ℝ) * (3 * (ωTotBar + (1 + ρDec) * (4 + 2 * rBar))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hpar]) hn_pos.le
      _ ≤ (n : ℝ) * Mθ := mul_le_mul_of_nonneg_left h3_le hn_pos.le
      _ ≤ (n : ℝ) * Mθ * (Mθ * (n : ℝ)) :=
          le_mul_of_one_le_right (mul_nonneg hn_pos.le (by linarith only [hMθ_ge1]))
            (by nlinarith only [hMθ_ge1, hn_Mθ])
      _ = (Mθ * (n : ℝ)) ^ 2 := by ring
  refine max_le (by nlinarith only [hMθ_ge1, hn_Mθ]) ?_
  exact (Real.sqrt_le_sqrt hrad_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (by linarith only [hMθ_ge1]) hn_pos.le))

/-- Full two-stage high-probability asymptotic guarantee for repaired Code Modification 2
(`code:decimate_alt` / `cor:2ndcode`, `main.tex:877-901`, `928-948`): with probability at least
`1 - (2 + √(2/π)) e^{-n} → 1` over `addNoiseShiftMeasure`, uniform decimation of size `β n` yields
a valid code `J` with probability at least `1 - e^{-n} - e^{-n/2}`. -/
theorem decimationModification_asymptotic_eventually
    {ρDec ρAdv γ r0 rBar ωBar : ℝ} {L : ℕ}
    (hρDec : 0 < ρDec) (hρAdv : 0 < ρAdv)
    (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1) (hL : 1 ≤ L)
    (hr0 : 0 < r0) (hr0Bar : r0 ≤ rBar)
    {ρDelta δ : ℕ → ℝ}
    (hρDelta_pos : ∀ n, 0 < ρDelta n) (hρDelta_lim : Tendsto ρDelta atTop (𝓝 0))
    (hρDelta_log :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (ρDelta n) ^ 2)) atTop (𝓝 0))
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt_one : ∀ n, δ n < 1)
    (hδ_ratio : Tendsto (fun n ↦ δ n / ρDelta n) atTop (𝓝 0))
    {M : ℕ → Type*} [∀ n, MeasurableSpace (M n)] [∀ n, MeasurableSingletonClass (M n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] [∀ n, Nonempty (M n)]
    (H : ∀ n, DeterministicCode (M n) n) (f : ∀ n, M n → Fin n → ℝ)
    (hf : ∀ᶠ n in atTop,
      IsOverlayCode (codeRate (H n).toStochasticCode) (uniformOverlayLevels L) γ (f n))
    (hω_bdd : ∀ᶠ n in atTop, codePower (H n).toStochasticCode ≤ ωBar)
    (hr_lo : ∀ᶠ n in atTop, r0 ≤ codeRate (H n).toStochasticCode)
    (hr_hi : ∀ᶠ n in atTop, codeRate (H n).toStochasticCode ≤ rBar) :
    ∃ (C₀ C₁ C₂ c₂ c₄ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₂ ∧ 0 < c₄ ∧
      let β (n : ℕ) : ℕ :=
        decimatedSize (decimatedTargetRate (codeRate (H n).toStochasticCode) γ
          (targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) (uniformOverlayLevels L) γ)
          (decimationGridBoundRepaired (codePower (H n).toStochasticCode)
            (codeRate (H n).toStochasticCode) ρDec (ρDelta n) (δ n) (uniformOverlayLevels L)
            (targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) (uniformOverlayLevels L) γ) n)
          (uniformOverlayLevels L) n) n
      let goodEvent (n : ℕ) : Set (M n → Fin n → ℝ) :=
        {t : M n → Fin n → ℝ |
          1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
            ((((Finset.univ : Finset (M n)).powersetCard (β n)).filter fun MDagger : Finset (M n) ↦
              let J := decimateCodeFull (H n) ρDec (ρDelta n) (δ n) (uniformOverlayLevels L)
                (f n) t MDagger
              MDagger.Nonempty ∧
              codeRate (H n).toStochasticCode -
                  C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤
                codeRate J ∧
              codePower J ≤ codePower (H n).toStochasticCode + C₁ * Real.sqrt (ρDelta n) ∧
              codeErrorProb J ρDec ≤
                codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
                  C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
              falseAuthProb J ρDec ρAdv ≤ Real.exp (-c₄ * (n : ℝ) * (ρDelta n) ^ 2)).card : ℝ) /
            (((Finset.univ : Finset (M n)).powersetCard (β n)).card : ℝ)}
      (∀ᶠ n : ℕ in atTop,
        1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
          (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real (goodEvent n)) ∧
      Tendsto (fun n ↦ (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real (goodEvent n))
        atTop (𝓝 1) := by
  classical
  let K := uniformOverlayLevels L
  have hK_card : K.card = L := card_uniformOverlayLevels L
  have hK_ico := uniformOverlayLevels_subset_Ico L
  have h0_mem : (0 : ℝ) ∈ K := zero_mem_uniformOverlayLevels hL
  have h1_notK : (1 : ℝ) ∉ K := fun h1 ↦ lt_irrefl (1 : ℝ) (hK_ico 1 h1).2
  have hKt_card : (overlayExtendedLevels K).card = L + 1 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem h1_notK, hK_card]
  have hγ0 : 0 ≤ γ := by linarith only [hγ1]
  have hrBar_pos : 0 < rBar := hr0.trans_le hr0Bar
  obtain ⟨c_lam, hc_lam_pos, hev_lam_all⟩ :=
    eventually_le_targetedAuthExponentParam hρDec hρAdv hγ0 hγ2 hL
      hρDelta_pos hρDelta_lim hδ_ratio
  set C₁ : ℝ := 2 * Real.sqrt (2 * ωBar * (rBar + 1)) +
    (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) + 1
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  set ωTotBar : ℝ := ωBar + C₁
  set Mθ : ℝ := max 1 (3 * (ωTotBar + (1 + ρDec) * (4 + 2 * rBar)))
  have hMθ_ge1 : 1 ≤ Mθ := le_max_left _ _
  set C₀ : ℝ := max ((1 - γ) / (4 * ρDec ^ 2)) (rBar + 5) + 1
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  set C₂ : ℝ := (L : ℝ) + 2
  set c₂ : ℝ := min (1 / (16 * ((L + 1 : ℕ) : ℝ))) (r0 / 8)
  set c₄ : ℝ := (1 / (32 * ((L + 1 : ℕ) : ℝ))) * (1 - γ) * c_lam ^ 2
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (by positivity)
  have hc₄_pos : 0 < c₄ := mul_pos (mul_pos (by positivity) (sub_pos.mpr hγ2))
    (sq_pos_of_pos hc_lam_pos)
  refine ⟨C₀, C₁, C₂, c₂, c₄, hC₀_pos, hC₁_pos, by dsimp only [C₂]; positivity,
    hc₂_pos, hc₄_pos, ?_⟩
  intro β goodEvent
  have hev_n : ∀ᶠ n : ℕ in atTop,
      max (max 3 (2 * (L + 1))) (max (Nat.ceil (4 * Mθ)) (Nat.ceil (1 / (4 * ρDec)))) ≤ n :=
    eventually_ge_atTop _
  have hev_ρ1 : ∀ᶠ n : ℕ in atTop, ρDelta n ≤ 1 := hρDelta_lim.eventually (Iic_mem_nhds zero_lt_one)
  have hev_rate_loss : ∀ᶠ n : ℕ in atTop,
      2 * C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤ r0 / 2 := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using h1
    have hsum_lim :
        Tendsto (fun n : ℕ ↦ 2 * C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)))
          atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ (ρDelta n) ^ 2) atTop (𝓝 0) := by
        simpa using hρDelta_lim.pow 2
      simpa using (hsq.add hlog_div).const_mul (2 * C₀)
    exact (hsum_lim.eventually (Iio_mem_nhds (by positivity : 0 < r0 / 2))).mono fun _ h ↦ h.le
  have hev_sqrt_exp : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (2 * (n : ℝ)) ≤ Real.exp ((r0 / 8) * (n : ℝ)) := by
    have hlim : Tendsto (fun x : ℝ ↦ x * Real.exp (-(r0 / 4) * x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun y ↦ by simp
      have h3 := (h1.comp (tendsto_id.const_mul_atTop (by positivity : 0 < r0 / 4))).const_mul
        ((r0 / 4)⁻¹)
      simpa using h3.congr fun x ↦ by
        simp only [Function.comp_apply, id_eq]; field_simp [hr0.ne']
    filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have hpos_exp : 0 < Real.exp ((r0 / 4) * (n : ℝ)) := Real.exp_pos _
    have hn_le : 2 * (n : ℝ) ≤ Real.exp ((r0 / 4) * (n : ℝ)) := by
      have hmul : (n : ℝ) * Real.exp (-(r0 / 4) * (n : ℝ)) < 1 / 2 := hn
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos_exp] at hmul
      linarith only [hmul]
    rw [Real.sqrt_le_iff]; refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]; exact hn_le.trans_eq (congrArg Real.exp (by ring))
  have hev_log_abs : ∀ᶠ n : ℕ in atTop,
      Real.log (3 * (n : ℝ)) ≤ c₄ * (n : ℝ) * (ρDelta n) ^ 2 := by
    filter_upwards [eventually_ge_atTop 3,
      hρDelta_log.eventually (Iio_mem_nhds (half_pos hc₄_pos))] with n hn3 hn_rat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlog3 : Real.log (3 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) hn_pos.ne']
      linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3n]
    have hden_pos : 0 < (n : ℝ) * (ρDelta n) ^ 2 := mul_pos hn_pos (sq_pos_of_pos (hρDelta_pos n))
    have h1 : Real.log (n : ℝ) ≤ (c₄ / 2) * ((n : ℝ) * (ρDelta n) ^ 2) :=
      (div_le_iff₀ hden_pos).mp hn_rat.le
    linarith only [hlog3, h1]
  have hev_outer :
      ∀ᶠ n : ℕ in atTop,
        1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
          (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real (goodEvent n) := by
    filter_upwards [hf, hω_bdd, hr_lo, hr_hi, hev_n, hev_ρ1, hev_lam_all, hev_rate_loss,
      hev_sqrt_exp, hev_log_abs] with
      n hfn hωn hrn_lo hrn_hi hn_ge hρ1 hlam hloss hsqrt_exp hlog_abs
    have hn3 : 3 ≤ n := (le_max_left 3 _).trans ((le_max_left _ _).trans hn_ge)
    have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hn2Lt : 2 * (L + 1) ≤ n := (le_max_right 3 _).trans ((le_max_left _ _).trans hn_ge)
    have hn_Mθ : 4 * Mθ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans hn_ge)))
    have hn_ρDec : 1 / (4 * ρDec) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hn_le_2nm1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [hnm1_cast]; linarith only [h3n]
    set rH := codeRate (H n).toStochasticCode
    set ωH := codePower (H n).toStochasticCode
    set ℓ := overlayBlockSize K n
    set lam := targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) K γ
    set θ := decimationGridBoundRepaired ωH rH ρDec (ρDelta n) (δ n) K lam n
    set rDagger := decimatedTargetRate rH γ lam θ K n
    have hlam_bounds := targetedAuthExponentParam_le_div_add hρDec (hρDelta_pos n).le hρAdv
      (hδ_pos n).le hγ0 hγ2.le hK_ico h0_mem
    have hlam_nn : 0 ≤ lam := hlam_bounds.1
    have hlam_le_div : lam ≤ ρDelta n / ρDec :=
      hlam_bounds.2.trans (div_le_div_of_nonneg_left (hρDelta_pos n).le hρDec
        (by linarith only [(hρDelta_pos n).le]))
    have hlam_le_one : lam ≤ 1 := by
      have hden_pos : 0 < ρDec + ρDelta n := add_pos hρDec (hρDelta_pos n)
      exact hlam_bounds.2.trans ((div_le_one hden_pos).mpr (by linarith only [hρDec.le]))
    have hωH_nn : 0 ≤ ωH := by
      obtain ⟨m₀⟩ := ‹∀ k, Nonempty (M k)› n
      exact (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le).trans
        ((codewordPower_deterministic (H n) m₀).symm.le.trans
          (codewordPower_le_codePower _ m₀))
    have hωbar_le : addNoisePowerBound ωH rH (ρDelta n) K n ≤ ωH + C₁ * Real.sqrt (ρDelta n) :=
      addNoisePowerBound_le_uniform hn1 hL hK_card hKt_card hωH_nn hωn hfn.pos_rate.le hrn_hi
        (hρDelta_pos n) hρ1 rfl
    have hωbar_tot : addNoisePowerBound ωH rH (ρDelta n) K n ≤ ωTotBar := by
      have hsqrt_le1 : Real.sqrt (ρDelta n) ≤ 1 := Real.sqrt_le_one.mpr hρ1
      have h1 : C₁ * Real.sqrt (ρDelta n) ≤ C₁ := mul_le_of_le_one_right hC₁_pos.le hsqrt_le1
      dsimp only [ωTotBar]; linarith only [hωbar_le, hωn, h1]
    have hθ_le : θ ≤ Mθ * (n : ℝ) :=
      decimationGridBoundRepaired_le_mul hn1 hρDec hρ1 (hδ_pos n) (hδ_lt_one n)
        hlam_nn hlam_le_one hfn.pos_rate.le hrn_hi hωbar_tot rfl hn_Mθ
    have hθ_ge1 : 1 ≤ θ := by
      dsimp only [θ]; rw [decimationGridBoundRepaired_def, decimationGridBound_def]
      exact le_max_left _ _
    have hlog_n_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have hexp1 : Real.exp 1 ≤ (n : ℝ) :=
        Real.exp_one_lt_d9.le.trans (by linarith only [h3n])
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
    have hlog4_le : Real.log (4 * (n : ℝ) * θ) ≤ 3 * Real.log (n : ℝ) := by
      have h4nθ : 4 * (n : ℝ) * θ ≤ (n : ℝ) ^ 3 := by
        have h1 : 4 * (n : ℝ) * θ ≤ 4 * Mθ * (n : ℝ) ^ 2 := by
          nlinarith only [hθ_le, hn_pos]
        have h2 : 4 * Mθ * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hn_Mθ (sq_nonneg _)
        linarith only [h1, h2]
      have hlog := Real.log_le_log (by positivity) h4nθ
      rwa [Real.log_pow, Nat.cast_ofNat] at hlog
    have hlam_term :
        (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 ≤
          ((1 - γ) / (4 * ρDec ^ 2)) * (ρDelta n) ^ 2 := by
      have hℓ_le : (ℓ : ℝ) ≤ (n : ℝ) := by
        dsimp only [ℓ]; rw [overlayBlockSize_def]; exact_mod_cast Nat.div_le_self n _
      have hlam_sq : lam ^ 2 ≤ (ρDelta n / ρDec) ^ 2 :=
        pow_le_pow_left₀ hlam_nn hlam_le_div 2
      have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ2.le
      calc (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2
          ≤ (1 - γ) * (n : ℝ) / (4 * (n : ℝ)) * (ρDelta n / ρDec) ^ 2 := by
            refine mul_le_mul ?_ hlam_sq (sq_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hℓ_le h1γ_nn) (by positivity)
        _ = ((1 - γ) / (4 * ρDec ^ 2)) * (ρDelta n) ^ 2 := by
            field_simp [hn_pos.ne', hρDec.ne']
    have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
      div_nonneg (by linarith only [hlog_n_ge1]) hn_pos.le
    have hloss_n :
        (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 +
            (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ) ≤
          C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) := by
      have hnum_le : rH + 2 + Real.log (4 * (n : ℝ) * θ) ≤ (rBar + 5) * Real.log (n : ℝ) := by
        have h1 : 2 ≤ 2 * Real.log (n : ℝ) := by linarith only [hlog_n_ge1]
        have h2 : rH ≤ rH * Real.log (n : ℝ) :=
          le_mul_of_one_le_right hfn.pos_rate.le hlog_n_ge1
        have h3 : rH * Real.log (n : ℝ) ≤ rBar * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hrn_hi (by linarith only [hlog_n_ge1])
        linarith only [h1, h2, h3, hlog4_le]
      have hdiv_le : (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ) ≤
          (rBar + 5) * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hnum_le hn_pos.le
      have hcA : (1 - γ) / (4 * ρDec ^ 2) ≤ C₀ := by
        dsimp only [C₀]; linarith only [le_max_left ((1 - γ) / (4 * ρDec ^ 2)) (rBar + 5)]
      have hcB : rBar + 5 ≤ C₀ := by
        dsimp only [C₀]; linarith only [le_max_right ((1 - γ) / (4 * ρDec ^ 2)) (rBar + 5)]
      calc (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 +
              (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ)
          ≤ C₀ * (ρDelta n) ^ 2 + C₀ * (Real.log (n : ℝ) / (n : ℝ)) :=
            add_le_add (hlam_term.trans (mul_le_mul_of_nonneg_right hcA (sq_nonneg _)))
              (hdiv_le.trans (mul_le_mul_of_nonneg_right hcB hlog_nn))
        _ = C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hloss_half : C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤ r0 / 4 := by
      have hX_nn : 0 ≤ C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) :=
        mul_nonneg hC₀_pos.le (add_nonneg (sq_nonneg _) hlog_nn)
      linarith only [hloss, hX_nn]
    have hr_hyp :
        (1 - γ) * (ℓ : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 +
          (2 + Real.log (4 * (n : ℝ) * θ)) / ((n - 1 : ℕ) : ℝ) ≤ rH := by
      have hlog_4nθ_nn : 0 ≤ Real.log (4 * (n : ℝ) * θ) :=
        Real.log_nonneg (by nlinarith only [hθ_ge1, h1n])
      have hnum2_nn : 0 ≤ 2 + Real.log (4 * (n : ℝ) * θ) := by linarith only [hlog_4nθ_nn]
      have hnum2_le : 2 + Real.log (4 * (n : ℝ) * θ) ≤ rH + 2 + Real.log (4 * (n : ℝ) * θ) := by
        linarith only [hfn.pos_rate]
      have hdiv_comp :
          (1 - γ) * (ℓ : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 +
              (2 + Real.log (4 * (n : ℝ) * θ)) / ((n - 1 : ℕ) : ℝ) ≤
            2 * ((1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 +
              (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ)) := by
        have h1 : (1 - γ) * (ℓ : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) * lam ^ 2 ≤
            2 * ((1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2) := by
          rw [show 2 * ((1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2) =
              (1 - γ) * (ℓ : ℝ) / (2 * (n : ℝ)) * lam ^ 2 by ring]
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
            (mul_nonneg (sub_nonneg.mpr hγ2.le) (Nat.cast_nonneg _)) (by positivity)
            (by linarith only [hn_le_2nm1])) (sq_nonneg _)
        have h2 : (2 + Real.log (4 * (n : ℝ) * θ)) / ((n - 1 : ℕ) : ℝ) ≤
            2 * ((rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hnm1_pos hn_pos]
          calc (2 + Real.log (4 * (n : ℝ) * θ)) * (n : ℝ)
              ≤ (2 + Real.log (4 * (n : ℝ) * θ)) * (2 * ((n - 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hn_le_2nm1 hnum2_nn
            _ ≤ (rH + 2 + Real.log (4 * (n : ℝ) * θ)) * (2 * ((n - 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right hnum2_le (by positivity)
            _ = 2 * (rH + 2 + Real.log (4 * (n : ℝ) * θ)) * ((n - 1 : ℕ) : ℝ) := by ring
        linarith only [h1, h2]
      linarith only [hdiv_comp, hloss_n, hloss, hrn_lo, hr0]
    have hrD_ge : r0 / 2 ≤ rDagger := by
      have hrel : rDagger = rH - (1 - γ) * (ℓ : ℝ) / (4 * (n : ℝ)) * lam ^ 2 -
          (rH + 2 + Real.log (2 * θ)) / (n : ℝ) := by
        dsimp only [rDagger]; rw [decimatedTargetRate_def]; field_simp [hn_pos.ne']; ring
      have hlog24 : Real.log (2 * θ) ≤ Real.log (4 * (n : ℝ) * θ) :=
        Real.log_le_log (by positivity) (by nlinarith only [hθ_ge1, h1n])
      have hsub_le : (rH + 2 + Real.log (2 * θ)) / (n : ℝ) ≤
          (rH + 2 + Real.log (4 * (n : ℝ) * θ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hlog24]) hn_pos.le
      linarith only [hrel, hsub_le, hloss_n, hloss_half, hrn_lo, hr0]
    have hℓ_lb : (n : ℝ) / (2 * ((L + 1 : ℕ) : ℝ)) ≤ (ℓ : ℝ) := by
      have hnat : n ≤ ℓ * (2 * (L + 1)) := by
        dsimp only [ℓ]; rw [overlayBlockSize_def, hKt_card]
        have hdiv := Nat.div_add_mod n (L + 1)
        have hmod := Nat.mod_lt n (by omega : 0 < L + 1)
        have hq2 : 2 ≤ n / (L + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hn2Lt
        nlinarith only [hdiv, hmod, hq2]
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
    have hterm1 : Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rDagger)) ≤
        1 * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) := by
      rw [one_mul]
      have hrate_le : -(n : ℝ) * rDagger ≤ -(n : ℝ) * (r0 / 2) := by
        have h1 := mul_le_mul_of_nonneg_left hrD_ge hn_pos.le; linarith only [h1]
      calc Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * rDagger))
          ≤ Real.sqrt (2 * (n : ℝ) * Real.exp (-(n : ℝ) * (r0 / 2))) :=
            Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_le) (by positivity))
        _ = Real.sqrt (2 * (n : ℝ)) * Real.exp (-(r0 / 4) * (n : ℝ)) := by
            rw [Real.sqrt_mul (by positivity),
              show -(n : ℝ) * (r0 / 2) = (-(r0 / 4) * (n : ℝ)) + (-(r0 / 4) * (n : ℝ)) by ring,
              Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]
        _ ≤ Real.exp ((r0 / 8) * (n : ℝ)) * Real.exp (-(r0 / 4) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_exp (Real.exp_nonneg _)
        _ = Real.exp (-(r0 / 8) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hc2_le : c₂ ≤ r0 / 8 := min_le_right _ _
            have hδ_sq : (δ n) ^ 2 ≤ 1 := by
              rw [sq]; exact (mul_le_mul_of_nonneg_left (hδ_lt_one n).le (hδ_pos n).le).trans
                (by linarith only [hδ_lt_one n])
            have h1 : c₂ * (n : ℝ) * (δ n) ^ 2 ≤ (r0 / 8) * (n : ℝ) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc2_le hn_pos.le) hδ_sq
                (sq_nonneg _) (by positivity)
            linarith only [h1]
    have hterm2 :
        ((overlayExtendedLevels K).card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * (δ n) ^ 2) ≤
          ((L : ℝ) + 1) * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) := by
      rw [hKt_card]; push_cast
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hc2_le : c₂ ≤ 1 / (16 * ((L + 1 : ℕ) : ℝ)) := min_le_left _ _
      have h1 : c₂ * (n : ℝ) ≤ (1 / 8 : ℝ) * (ℓ : ℝ) := by
        have h2 : (1 / (16 * ((L + 1 : ℕ) : ℝ))) * (n : ℝ) =
            (1 / 8 : ℝ) * ((n : ℝ) / (2 * ((L + 1 : ℕ) : ℝ))) := by ring
        have h3 := mul_le_mul_of_nonneg_right hc2_le hn_pos.le
        have h4 := mul_le_mul_of_nonneg_left hℓ_lb (by norm_num : (0 : ℝ) ≤ 1 / 8)
        linarith only [h2, h3, h4]
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (δ n))
      linarith only [hmul]
    have hpref_le : 2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec)) ≤ 3 * (n : ℝ) := by
      have hsq_ge : (1 / 4 : ℝ) ≤ (n : ℝ) * ρDec := by
        rw [div_le_iff₀ (mul_pos (by norm_num) hρDec)] at hn_ρDec
        linarith only [hn_ρDec]
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt ((n : ℝ) * ρDec) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hsq_ge
      have hinv_le : 1 / (2 * Real.sqrt ((n : ℝ) * ρDec)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hsqrt_ge]
      linarith only [hinv_le, h1n]
    have hlam_sq : (c_lam * ρDelta n) ^ 2 ≤ lam ^ 2 := by
      have hnn : 0 ≤ c_lam * ρDelta n := mul_nonneg hc_lam_pos.le (hρDelta_pos n).le
      exact sq_le_sq.mpr
        (by rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hlam)]; exact hlam)
    have hexp_decay :
        Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) ≤
          Real.exp (-2 * c₄ * (n : ℝ) * (ρDelta n) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ2.le
      have h1 : 2 * c₄ * (n : ℝ) * (ρDelta n) ^ 2 =
          (1 / 8 : ℝ) * ((n : ℝ) / (2 * ((L + 1 : ℕ) : ℝ))) *
            (1 - γ) * (c_lam * ρDelta n) ^ 2 := by
        dsimp only [c₄]; ring
      have hstepA : (1 / 8 : ℝ) * ((n : ℝ) / (2 * ((L + 1 : ℕ) : ℝ))) * (1 - γ) ≤
          (1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hℓ_lb (by norm_num : (0 : ℝ) ≤ 1 / 8)) h1γ
      have h2 := mul_le_mul hstepA hlam_sq (sq_nonneg _) (by positivity)
      linarith only [h1, h2, show -(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2 =
        -((1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) * lam ^ 2) by ring]
    have h3n_le : 3 * (n : ℝ) ≤ Real.exp (c₄ * (n : ℝ) * (ρDelta n) ^ 2) := by
      have := Real.exp_le_exp.mpr hlog_abs
      rwa [Real.exp_log (by positivity)] at this
    have hnonasymp := decimationModification_nonasymptotic hn2 (H n) hρDec (hρDelta_pos n) hρAdv
      (hδ_pos n) (hδ_lt_one n) hfn hr_hyp
    refine hnonasymp.trans (measureReal_mono ?_ (measure_ne_top _ _))
    intro t ht
    simp only [mem_ofPred_eq] at ht ⊢
    refine ht.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _))
    intro MDagger hMD
    rw [Finset.mem_filter] at hMD ⊢
    rcases hMD with ⟨hMD_pow, hrate_J, hpow_J, herr_J, hauth_J⟩
    have hMD_card : MDagger.card = β n := (Finset.mem_powersetCard.mp hMD_pow).2
    have hrate_J' : rH - C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤
        codeRate (decimateCodeFull (H n) ρDec (ρDelta n) (δ n) K (f n) t MDagger) := by
      linarith only [hrate_J, hloss_n]
    have hMD_ne : MDagger.Nonempty := by
      rw [Finset.card_pos.symm, hMD_card]
      have hrate_pos : 0 < codeRate (decimateCodeFull (H n) ρDec (ρDelta n) (δ n) K (f n) t
          MDagger) := by
        linarith only [hrate_J', hrn_lo, hloss_half, hr0]
      by_contra h0
      have h0' : β n = 0 := Nat.eq_zero_of_not_pos h0
      rw [decimateCodeFull_rate, hMD_card, h0', Nat.cast_zero, Real.log_zero,
        zero_div] at hrate_pos
      exact lt_irrefl 0 hrate_pos
    have herr_J' :
        codeErrorProb (decimateCodeFull (H n) ρDec (ρDelta n) (δ n) K (f n) t MDagger) ρDec ≤
          codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
            C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) := by
      dsimp only [C₂]; linarith only [herr_J, hterm1, hterm2]
    have hauth_J' :
        falseAuthProb (decimateCodeFull (H n) ρDec (ρDelta n) (δ n) K (f n) t MDagger)
            ρDec ρAdv ≤
          Real.exp (-c₄ * (n : ℝ) * (ρDelta n) ^ 2) := by
      calc falseAuthProb (decimateCodeFull (H n) ρDec (ρDelta n) (δ n) K (f n) t MDagger)
              ρDec ρAdv
          ≤ (2 * (n : ℝ) + 1 / (2 * Real.sqrt ((n : ℝ) * ρDec))) *
              Real.exp (-(1 - γ) / 8 * (ℓ : ℝ) * lam ^ 2) := hauth_J
        _ ≤ (3 * (n : ℝ)) * Real.exp (-2 * c₄ * (n : ℝ) * (ρDelta n) ^ 2) :=
            mul_le_mul hpref_le hexp_decay (Real.exp_nonneg _) (by positivity)
        _ ≤ Real.exp (c₄ * (n : ℝ) * (ρDelta n) ^ 2) *
              Real.exp (-2 * c₄ * (n : ℝ) * (ρDelta n) ^ 2) :=
            mul_le_mul_of_nonneg_right h3n_le (Real.exp_nonneg _)
        _ = Real.exp (-c₄ * (n : ℝ) * (ρDelta n) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    exact ⟨hMD_pow, hMD_ne, hrate_J', hpow_J.trans hωbar_le, herr_J', hauth_J'⟩
  refine ⟨hev_outer, ?_⟩
  have hlo_lim :
      Tendsto (fun n : ℕ ↦ 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)))
        atTop (𝓝 1) := by
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hexp_lim.const_mul (2 + Real.sqrt (2 / Real.pi)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds hev_outer
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Existential asymptotic corollary for repaired Code Modification 2 (`code:decimate_alt` /
`cor:2ndcode`, `main.tex:877-901`, `928-948`), extracting a concrete shift `t` and nonempty
decimated subset `MDagger` of size `β n` for all sufficiently large `n`. -/
theorem decimationModification_asymptotic_exists
    {ρDec ρAdv γ r0 rBar ωBar : ℝ} {L : ℕ}
    (hρDec : 0 < ρDec) (hρAdv : 0 < ρAdv)
    (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1) (hL : 1 ≤ L)
    (hr0 : 0 < r0) (hr0Bar : r0 ≤ rBar)
    {ρDelta δ : ℕ → ℝ}
    (hρDelta_pos : ∀ n, 0 < ρDelta n) (hρDelta_lim : Tendsto ρDelta atTop (𝓝 0))
    (hρDelta_log :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) * (ρDelta n) ^ 2)) atTop (𝓝 0))
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt_one : ∀ n, δ n < 1)
    (hδ_ratio : Tendsto (fun n ↦ δ n / ρDelta n) atTop (𝓝 0))
    {M : ℕ → Type*} [∀ n, MeasurableSpace (M n)] [∀ n, MeasurableSingletonClass (M n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] [∀ n, Nonempty (M n)]
    (H : ∀ n, DeterministicCode (M n) n) (f : ∀ n, M n → Fin n → ℝ)
    (hf : ∀ᶠ n in atTop,
      IsOverlayCode (codeRate (H n).toStochasticCode) (uniformOverlayLevels L) γ (f n))
    (hω_bdd : ∀ᶠ n in atTop, codePower (H n).toStochasticCode ≤ ωBar)
    (hr_lo : ∀ᶠ n in atTop, r0 ≤ codeRate (H n).toStochasticCode)
    (hr_hi : ∀ᶠ n in atTop, codeRate (H n).toStochasticCode ≤ rBar) :
    ∃ (C₀ C₁ C₂ c₂ c₄ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₂ ∧ 0 < c₄ ∧
      ∀ᶠ n in atTop, ∃ (t : M n → Fin n → ℝ) (MDagger : Finset (M n)),
        MDagger.Nonempty ∧
        MDagger.card = decimatedSize (decimatedTargetRate (codeRate (H n).toStochasticCode) γ
          (targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) (uniformOverlayLevels L) γ)
          (decimationGridBoundRepaired (codePower (H n).toStochasticCode)
            (codeRate (H n).toStochasticCode) ρDec (ρDelta n) (δ n) (uniformOverlayLevels L)
            (targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) (uniformOverlayLevels L) γ) n)
          (uniformOverlayLevels L) n) n ∧
        let J := decimateCodeFull (H n) ρDec (ρDelta n) (δ n) (uniformOverlayLevels L) (f n) t
          MDagger
        codeRate (H n).toStochasticCode - C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤
          codeRate J ∧
        codePower J ≤ codePower (H n).toStochasticCode + C₁ * Real.sqrt (ρDelta n) ∧
        codeErrorProb J ρDec ≤
          codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
            C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
        falseAuthProb J ρDec ρAdv ≤ Real.exp (-c₄ * (n : ℝ) * (ρDelta n) ^ 2) := by
  obtain ⟨C₀, C₁, C₂, c₂, c₄, hC₀_pos, hC₁_pos, hC₂_pos, hc₂_pos, hc₄_pos, hev, _⟩ :=
    decimationModification_asymptotic_eventually hρDec hρAdv hγ1 hγ2 hL hr0 hr0Bar
      hρDelta_pos hρDelta_lim hρDelta_log hδ_pos hδ_lt_one hδ_ratio H f hf hω_bdd hr_lo hr_hi
  refine ⟨C₀, C₁, C₂, c₂, c₄, hC₀_pos, hC₁_pos, hC₂_pos, hc₂_pos, hc₄_pos, ?_⟩
  let β (n : ℕ) : ℕ :=
    decimatedSize (decimatedTargetRate (codeRate (H n).toStochasticCode) γ
      (targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) (uniformOverlayLevels L) γ)
      (decimationGridBoundRepaired (codePower (H n).toStochasticCode)
        (codeRate (H n).toStochasticCode) ρDec (ρDelta n) (δ n) (uniformOverlayLevels L)
        (targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) (uniformOverlayLevels L) γ) n)
      (uniformOverlayLevels L) n) n
  let goodFilter (n : ℕ) (t : M n → Fin n → ℝ) : Finset (Finset (M n)) :=
    ((Finset.univ : Finset (M n)).powersetCard (β n)).filter fun MDagger : Finset (M n) ↦
      let J := decimateCodeFull (H n) ρDec (ρDelta n) (δ n) (uniformOverlayLevels L)
        (f n) t MDagger
      MDagger.Nonempty ∧
      codeRate (H n).toStochasticCode - C₀ * ((ρDelta n) ^ 2 + Real.log (n : ℝ) / (n : ℝ)) ≤
        codeRate J ∧
      codePower J ≤ codePower (H n).toStochasticCode + C₁ * Real.sqrt (ρDelta n) ∧
      codeErrorProb J ρDec ≤
        codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
          C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
      falseAuthProb J ρDec ρAdv ≤ Real.exp (-c₄ * (n : ℝ) * (ρDelta n) ^ 2)
  let goodEvent (n : ℕ) : Set (M n → Fin n → ℝ) :=
    {t : M n → Fin n → ℝ |
      1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
        ((goodFilter n t).card : ℝ) /
          (((Finset.univ : Finset (M n)).powersetCard (β n)).card : ℝ)}
  have hexp_n_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hexp_n2_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ) / 2) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using h1.atBot_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
    exact Real.tendsto_exp_atBot.comp hneg
  have houter_pos :
      ∀ᶠ n : ℕ in atTop, 0 < 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) := by
    have hlim :
        Tendsto (fun n : ℕ ↦ 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)))
          atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (hexp_n_lim.const_mul (2 + Real.sqrt (2 / Real.pi)))
    exact hlim.eventually (Ioi_mem_nhds zero_lt_one)
  have hinner_pos :
      ∀ᶠ n : ℕ in atTop, 0 < 1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) := by
    have hlim :
        Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2))
          atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hexp_n_lim).sub hexp_n2_lim
    exact hlim.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hev, houter_pos, hinner_pos] with n hn_outer hn_opos hn_ipos
  change 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
    (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real (goodEvent n) at hn_outer
  have hmeas_pos : 0 < (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real (goodEvent n) :=
    hn_opos.trans_le hn_outer
  have hne_outer : (goodEvent n).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hmeas_pos
    exact lt_irrefl 0 hmeas_pos
  rcases hne_outer with ⟨t, ht⟩
  change 1 - Real.exp (-(n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
    ((goodFilter n t).card : ℝ) /
      (((Finset.univ : Finset (M n)).powersetCard (β n)).card : ℝ) at ht
  have hcard_pos : (0 : ℝ) < ((goodFilter n t).card : ℝ) := by
    have hlt := hn_ipos.trans_le ht
    by_contra hle
    push Not at hle
    have hnonpos := div_nonpos_of_nonpos_of_nonneg hle
      (Nat.cast_nonneg (((Finset.univ : Finset (M n)).powersetCard (β n)).card))
    linarith
  obtain ⟨MDagger, hMD⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  dsimp only [goodFilter] at hMD
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hMD
  exact ⟨t, MDagger, hMD.2.1, hMD.1.2, hMD.2.2⟩

end Papers.arxiv_2111_06386

end
