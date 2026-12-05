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

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2111_06386.Defs
public import Papers.arxiv_2111_06386.OverlayCodes

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2111_06386.AddNoiseModification
import Papers.arxiv_2111_06386.AddNoiseTargeted
import Papers.arxiv_2111_06386.GaussianPosterior
import TauCeti.MeasureTheory.Measure.Real

/-!
# Code Modification 1: Asymptotic Corollary (`cor:1stcode`)

Formalizes the asymptotic order-of-magnitude corollary for Code Modification 1 (`addNoiseCode`)
from Graves, Beemer, Kliewer, Kosut, and Yu, *"Keyless Authentication for AWGN Channels"*,
`arXiv:2111.06386`, together with the cardinality and `[0, 1)`-membership properties of
`uniformOverlayLevels`.

## Main declarations

- `Papers.arxiv_2111_06386.card_uniformOverlayLevels`:
  cardinality `(uniformOverlayLevels L).card = L`.
- `Papers.arxiv_2111_06386.uniformOverlayLevels_subset_Ico`: every level in
  `uniformOverlayLevels L` lies in `[0, 1)`.
- `Papers.arxiv_2111_06386.addNoiseModification_asymptotic`: high-probability asymptotic
  guarantee (`≥ 1 - (2 + √(2/π)) e^{-n} → 1`) for rate preservation, power, decoding error, and
  targeted false authentication bounds when `ρ_Δ = o(1)` and `δ = o(ρ_Δ)` (`cor:1stcode`).
- `Papers.arxiv_2111_06386.addNoiseModification_asymptotic_exists`: existential extraction
  from `addNoiseModification_asymptotic` yielding a shift realization `t` for all large `n`.

## Source correspondence

In `main.tex`:
- Section `sec:results`, Corollary `cor:1stcode` (lines 789–817):
  `addNoiseModification_asymptotic`, `addNoiseModification_asymptotic_exists`,
  `card_uniformOverlayLevels`, `uniformOverlayLevels_subset_Ico`.

## Formalization Notes

In `cor:1stcode` (`main.tex`, line 808), the statement omits a
positive lower bound on `r_H`, without which the error term `√((n / 2) e^{-n r_H})` from
`thm:1stcode` (line 1204) diverges as `n → ∞` when `n = 2(k+1)` and `|M| = 2`, and the
`2` prefactor on `targetedFalseAuthProb` requires `n ρ_Δ² → ∞` to absorb into `e^{-O(n ρ_Δ²)}`.
`addNoiseModification_asymptotic` includes the repaired hypothesis `0 < r0 ≤ r_H` eventually
for large `n` and `n * (ρDelta n) ^ 2 → ∞`.
See `Papers/arxiv_2111_06386/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-- Cardinality of the uniform overlay level set `uniformOverlayLevels L`. -/
theorem card_uniformOverlayLevels (L : ℕ) :
    (uniformOverlayLevels L).card = L := by
  rw [uniformOverlayLevels_def,
    Finset.card_image_of_injective _ fun a b hab ↦ ?_, Finset.card_range]
  have hden : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hden)
    (by simpa [div_eq_mul_inv] using hab))

/-- Every level in `uniformOverlayLevels L` lies in `[0, 1)`. -/
theorem uniformOverlayLevels_subset_Ico (L : ℕ) :
    ∀ k ∈ uniformOverlayLevels L, k ∈ Set.Ico (0 : ℝ) 1 := by
  intro k hk
  rw [uniformOverlayLevels_def] at hk
  rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast (show j < L + 1 by omega)

private lemma tendsto_mul_div_add_const_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (a b c : ℝ) (hc : 0 < c) :
    Tendsto (fun n ↦ a * f n / (b * f n + c)) atTop (𝓝 0) := by
  simpa [Pi.div_def, zero_div, hc.ne'] using
    (hf.const_mul a).div ((hf.const_mul b).add tendsto_const_nhds) (by linarith : b * 0 + c ≠ 0)

private lemma eventually_le_targetedAuthExponentParam_add {ρDec ρAdv γ : ℝ} {L : ℕ}
    (hρDec : 0 < ρDec) (hρAdv : 0 < ρAdv) (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1)
    (hL : 1 ≤ L) {ρDelta δ : ℕ → ℝ}
    (hρDelta_pos : ∀ n, 0 < ρDelta n) (hρDelta_lim : Tendsto ρDelta atTop (𝓝 0))
    (hδ_ratio : Tendsto (fun n ↦ δ n / ρDelta n) atTop (𝓝 0)) :
    ∃ c_lam : ℝ, 0 < c_lam ∧
      ∀ᶠ n : ℕ in atTop, c_lam * ρDelta n ≤
        targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) (uniformOverlayLevels L) γ := by
  have hγ0 : 0 < γ := by linarith
  let K := uniformOverlayLevels L
  have hK_ico := uniformOverlayLevels_subset_Ico L
  have hK_ne : K.Nonempty := by
    rw [← Finset.card_pos, card_uniformOverlayLevels]; omega
  let A_k (k : ℝ) : ℝ := (1 - γ) * ((overlayNextLevel K k) ^ 2 - k ^ 2)
  have hAk_pos : ∀ k ∈ K, 0 < A_k k := fun k hk ↦ by
    have hk0 := (hK_ico k hk).1
    have hdk := (overlayNextLevel_mem_and_gt (K := K) (hK_ico k hk).2).2
    have hsq : k ^ 2 < (overlayNextLevel K k) ^ 2 := by nlinarith
    exact mul_pos (sub_pos.mpr hγ2) (sub_pos.mpr hsq)
  let c_lam : ℝ := K.inf' hK_ne fun k ↦ A_k k / (2 * (ρAdv + ρDec))
  have hc_lam_pos : 0 < c_lam :=
    (Finset.lt_inf'_iff hK_ne).mpr fun k hk ↦ div_pos (hAk_pos k hk) (by positivity)
  have hev_lam_each : ∀ k ∈ K, ∀ᶠ n : ℕ in atTop,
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
      have h2 := tendsto_mul_div_add_const_zero hρDelta_lim (γ * k ^ 4) (k ^ 2) ρAdv hρAdv
      have h3 :=
        tendsto_mul_div_add_const_zero hρDelta_lim ((1 - γ) * dk ^ 4) (dk ^ 2) ρAdv hρAdv
      simpa using (h1.add h2).add h3
    filter_upwards [herr_lim.eventually (Iio_mem_nhds (half_pos (hAk_pos k hk)))] with n hn_err
    have hρn := hρDelta_pos n
    let den := γ * residualAdvVar ρDec (ρDelta n) ρAdv k +
      (1 - γ) * residualAdvVar ρDec (ρDelta n) ρAdv dk
    have hden_pos : 0 < den := by
      dsimp only [den]; rw [residualAdvVar_def, residualAdvVar_def]; positivity
    have hden_le : den ≤ ρAdv + ρDec := by
      have htau_le (a : ℝ) : residualAdvVar ρDec (ρDelta n) ρAdv a ≤ ρAdv + ρDec := by
        rw [residualAdvVar_def]
        have h1 : a ^ 2 * ρDelta n * ρAdv / (a ^ 2 * ρDelta n + ρAdv) ≤ ρAdv := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg a]
        linarith
      dsimp only [den]; nlinarith [htau_le k, htau_le dk]
    have hnum_id :
        den - (1 + δ n) * (k ^ 2 * ρDelta n + ρDec) = (A_k k - errFn n) * ρDelta n := by
      dsimp only [den, A_k, dk, errFn]; rw [residualAdvVar_def, residualAdvVar_def]
      field_simp [(by positivity : k ^ 2 * ρDelta n + ρAdv ≠ 0),
        (by positivity : dk ^ 2 * ρDelta n + ρAdv ≠ 0), hρn.ne']; ring
    have hstep1 : c_lam * ρDelta n ≤ (A_k k / 2) * ρDelta n / den := by
      rw [le_div_iff₀ hden_pos]
      have h1 : c_lam * (2 * (ρAdv + ρDec)) ≤ A_k k :=
        (le_div_iff₀ (by positivity)).mp (Finset.inf'_le _ hk)
      nlinarith [mul_nonneg hc_lam_pos.le hρn.le]
    have hstep2 :
        (A_k k / 2) * ρDelta n / den ≤ 1 - (1 + δ n) * (k ^ 2 * ρDelta n + ρDec) / den := by
      rw [one_sub_div hden_pos.ne', hnum_id, div_le_div_iff_of_pos_right hden_pos]; nlinarith
    exact hstep1.trans hstep2
  refine ⟨c_lam, hc_lam_pos, ?_⟩
  filter_upwards [(eventually_all_finset K).mpr hev_lam_each] with n hn
  rw [targetedAuthExponentParam_eq_max_min' ρDec (ρDelta n) ρAdv (δ n) K γ hK_ne]
  refine le_max_of_le_right ((Finset.le_min'_iff _ _).mpr fun y hy ↦ ?_)
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩; exact hn k hk

private lemma tendsto_addNoise_error_zero :
    Tendsto (fun n : ℕ ↦ (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)))
      atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.comp
    tendsto_natCast_atTop_atTop).const_mul (2 + Real.sqrt (2 / Real.pi))

/-- Asymptotic corollary for Code Modification 1 (`cor:1stcode`, `main.tex:789-817`), with
repaired positive rate lower bound `0 < r0 ≤ r_{H_n}` eventually and `n * ρ_{Δ,n}² → ∞`. -/
theorem addNoiseModification_asymptotic
    {ρDec ρAdv γ r0 rBar ωBar : ℝ} {L : ℕ}
    (hρDec : 0 < ρDec) (hρAdv : 0 < ρAdv)
    (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1) (hL : 1 ≤ L)
    (hr0 : 0 < r0) (hωBar : 0 ≤ ωBar)
    {ρDelta δ : ℕ → ℝ}
    (hρDelta_pos : ∀ n, 0 < ρDelta n) (hρDelta_lim : Tendsto ρDelta atTop (𝓝 0))
    (hρDelta_n : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ρDelta n) ^ 2) atTop atTop)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt_one : ∀ n, δ n < 1)
    (hδ_ratio : Tendsto (fun n ↦ δ n / ρDelta n) atTop (𝓝 0))
    {M : ℕ → Type*} [∀ n, MeasurableSpace (M n)] [∀ n, MeasurableSingletonClass (M n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    (H : ∀ n, DeterministicCode (M n) n) (f : ∀ n, M n → Fin n → ℝ)
    (hf : ∀ᶠ n in atTop,
      IsOverlayCode (codeRate (H n).toStochasticCode) (uniformOverlayLevels L) γ (f n))
    (hω_bdd : ∀ᶠ n in atTop, codePower (H n).toStochasticCode ≤ ωBar)
    (hr_lo : ∀ᶠ n in atTop, r0 ≤ codeRate (H n).toStochasticCode)
    (hr_hi : ∀ᶠ n in atTop, codeRate (H n).toStochasticCode ≤ rBar) :
    ∃ (C₁ C₂ c₂ c₃ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      let goodEvent (n : ℕ) : Set (M n → Fin n → ℝ) :=
        {t : M n → Fin n → ℝ |
          let J := addNoiseCode (H n) ρDec (ρDelta n) (δ n) (uniformOverlayLevels L) (f n) t
          codeRate J = codeRate (H n).toStochasticCode ∧
          codePower J ≤ codePower (H n).toStochasticCode + C₁ * Real.sqrt (ρDelta n) ∧
          codeErrorProb J ρDec ≤
            codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
              C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
          targetedFalseAuthProb J ρDec ρAdv ≤ Real.exp (-c₃ * (n : ℝ) * (ρDelta n) ^ 2)}
      (∀ᶠ n : ℕ in atTop,
        1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
          (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real (goodEvent n)) ∧
      Tendsto (fun n ↦ (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real (goodEvent n))
        atTop (𝓝 1) := by
  classical
  let K := uniformOverlayLevels L
  let rH := fun n ↦ codeRate (H n).toStochasticCode
  let ωH := fun n ↦ codePower (H n).toStochasticCode
  let ℓ := fun n ↦ overlayBlockSize K n
  have hK_card : K.card = L := card_uniformOverlayLevels L
  have hK_ico := uniformOverlayLevels_subset_Ico L
  have h1_notK : (1 : ℝ) ∉ K := fun h1 ↦ lt_irrefl (1 : ℝ) (hK_ico 1 h1).2
  have hKt_card : (overlayExtendedLevels K).card = L + 1 := by
    rw [overlayExtendedLevels_def, Finset.card_insert_of_notMem h1_notK, hK_card]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨_, hr0_n, hrBar_n⟩ := (hr_lo.and hr_hi).exists
  have hr0_le : r0 ≤ rBar := hr0_n.trans hrBar_n
  have hrBar_pos : 0 < rBar := hr0.trans_le hr0_le
  let C₁ : ℝ := 2 * Real.sqrt (2 * ωBar * (rBar + 1)) +
    (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) + 1
  let C₂ : ℝ := (L : ℝ) + 1
  let c₂ : ℝ := min (1 / (16 * ((L + 1 : ℕ) : ℝ))) (r0 / 4)
  obtain ⟨c_lam, hc_lam_pos, hev_lam_all⟩ :=
    eventually_le_targetedAuthExponentParam_add hρDec hρAdv hγ1 hγ2 hL
      hρDelta_pos hρDelta_lim hδ_ratio
  let c₃ : ℝ := (1 / (32 * ((L + 1 : ℕ) : ℝ))) * (1 - γ) * c_lam ^ 2
  have hc₃_pos : 0 < c₃ :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr hγ2)) (sq_pos_of_pos hc_lam_pos)
  have hC₁_pos : 0 < C₁ := by
    have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
    dsimp only [C₁]; positivity
  have hev_n1 : ∀ᶠ n : ℕ in atTop, max 1 (2 * (L + 1)) ≤ n := eventually_ge_atTop _
  have hev_ρ1 : ∀ᶠ n : ℕ in atTop, ρDelta n ≤ 1 := hρDelta_lim.eventually (Iic_mem_nhds zero_lt_one)
  have hev_log2 : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ c₃ * (n : ℝ) * (ρDelta n) ^ 2 := by
    filter_upwards [hρDelta_n.eventually_ge_atTop (Real.log 2 / c₃)] with n hn
    have h1 := (div_le_iff₀ hc₃_pos).mp hn
    linarith [show c₃ * ((n : ℝ) * (ρDelta n) ^ 2) = c₃ * (n : ℝ) * (ρDelta n) ^ 2 by ring]
  have hev_sqrt_exp : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n : ℝ) / 2) ≤ Real.exp ((r0 / 4) * (n : ℝ)) := by
    have hlim : Tendsto (fun x : ℝ ↦ x * Real.exp (-(r0 / 2) * x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun y ↦ by simp
      have h3 := (h1.comp (tendsto_id.const_mul_atTop (by positivity : 0 < r0 / 2))).const_mul
        ((r0 / 2)⁻¹)
      simpa using h3.congr fun x ↦ by
        simp only [Function.comp_apply, id_eq]; field_simp [hr0.ne']
    filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))] with n hn
    have hpos_exp : 0 < Real.exp ((r0 / 2) * (n : ℝ)) := Real.exp_pos _
    have hn_le : (n : ℝ) / 2 ≤ Real.exp ((r0 / 2) * (n : ℝ)) := by
      have hmul : (n : ℝ) * Real.exp (-(r0 / 2) * (n : ℝ)) < 2 := hn
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos_exp] at hmul; linarith
    rw [Real.sqrt_le_iff]; refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]; exact hn_le.trans_eq (congrArg Real.exp (by ring))
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
        (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real
          {t : M n → Fin n → ℝ |
            let J := addNoiseCode (H n) ρDec (ρDelta n) (δ n) K (f n) t
            codeRate J = codeRate (H n).toStochasticCode ∧
            codePower J ≤ codePower (H n).toStochasticCode + C₁ * Real.sqrt (ρDelta n) ∧
            codeErrorProb J ρDec ≤
              codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
                C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
            targetedFalseAuthProb J ρDec ρAdv ≤
              Real.exp (-c₃ * (n : ℝ) * (ρDelta n) ^ 2)} := by
    filter_upwards [hf, hω_bdd, hr_lo, hr_hi, hev_n1, hev_ρ1, hev_log2, hev_sqrt_exp,
      hev_lam_all] with n hfn hωn hrn_lo hrn_hi hn_ge hρ1 hlog2 hsqrt_exp hlam
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn_ge
    have hn2Lt : 2 * (L + 1) ≤ n := (le_max_right 1 _).trans hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hthm := addNoiseModification_nonasymptotic hn1 (H n) hρDec (hρDelta_pos n) hρAdv
      (hδ_pos n) (hδ_lt_one n) hfn
    have hℓ_lb : (n : ℝ) / (2 * ((L + 1 : ℕ) : ℝ)) ≤ (ℓ n : ℝ) := by
      have hnat : n ≤ ℓ n * (2 * (L + 1)) := by
        dsimp only [ℓ]; rw [overlayBlockSize_def, hKt_card]
        have hdiv := Nat.div_add_mod n (L + 1)
        have hmod := Nat.mod_lt n (by omega : 0 < L + 1)
        have hq2 : 2 ≤ n / (L + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hn2Lt
        nlinarith
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
    have hsub :
        {t : M n → Fin n → ℝ |
          let J := addNoiseCode (H n) ρDec (ρDelta n) (δ n) K (f n) t
          codeRate J = rH n ∧
          codePower J ≤ ωH n + 2 * Real.sqrt (2 * ωH n * ρDelta n * (rH n + 1)) +
            ρDelta n * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
              (rH n + 1 + Real.log (K.card : ℝ) / (n : ℝ))) ∧
          codeErrorProb J ρDec ≤ codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
            Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH n)) +
            (K.card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * (δ n) ^ 2) ∧
          targetedFalseAuthProb J ρDec ρAdv ≤
            Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * (1 - γ) *
              (targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) K γ) ^ 2) +
            Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * γ *
              (targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) K γ) ^ 2)} ⊆
        {t : M n → Fin n → ℝ |
          let J := addNoiseCode (H n) ρDec (ρDelta n) (δ n) K (f n) t
          codeRate J = codeRate (H n).toStochasticCode ∧
          codePower J ≤ codePower (H n).toStochasticCode + C₁ * Real.sqrt (ρDelta n) ∧
          codeErrorProb J ρDec ≤
            codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
              C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
          targetedFalseAuthProb J ρDec ρAdv ≤
            Real.exp (-c₃ * (n : ℝ) * (ρDelta n) ^ 2)} := by
      rintro t ⟨hrate_eq, hω_le, hε_le, hα_le⟩
      refine ⟨hrate_eq, ?_, ?_, ?_⟩
      · have hωn_nn : 0 ≤ ωH n := by
          obtain ⟨m₀⟩ := ‹∀ k, Nonempty (M k)› n
          exact (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le).trans
            ((codewordPower_deterministic (H n) m₀).symm.le.trans
              (codewordPower_le_codePower _ m₀))
        have hsqrt_term :
            2 * Real.sqrt (2 * ωH n * ρDelta n * (rH n + 1)) ≤
              (2 * Real.sqrt (2 * ωBar * (rBar + 1))) * Real.sqrt (ρDelta n) := by
          have hrate_pos : 0 < rH n := hfn.pos_rate
          have h1 : 2 * ωH n * ρDelta n * (rH n + 1) ≤ (2 * ωBar * (rBar + 1)) * ρDelta n := by
            have hmul1 : 2 * ωH n * (rH n + 1) ≤ 2 * ωBar * (rBar + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hωn zero_le_two)
                (add_le_add hrn_hi le_rfl) (by positivity) (by positivity)
            calc
              2 * ωH n * ρDelta n * (rH n + 1) = (2 * ωH n * (rH n + 1)) * ρDelta n := by ring
              _ ≤ (2 * ωBar * (rBar + 1)) * ρDelta n :=
                  mul_le_mul_of_nonneg_right hmul1 (hρDelta_pos n).le
          calc
            2 * Real.sqrt (2 * ωH n * ρDelta n * (rH n + 1))
              ≤ 2 * Real.sqrt ((2 * ωBar * (rBar + 1)) * ρDelta n) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) zero_le_two
            _ = (2 * Real.sqrt (2 * ωBar * (rBar + 1))) * Real.sqrt (ρDelta n) := by
                  rw [Real.sqrt_mul (by positivity)]; ring
        have hlin_term :
            ρDelta n * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
              (rH n + 1 + Real.log (K.card : ℝ) / (n : ℝ))) ≤
            (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) *
              Real.sqrt (ρDelta n) := by
          have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
          have hlog_div : Real.log (L : ℝ) / (n : ℝ) ≤ Real.log (L : ℝ) :=
            div_le_self hlog_nn (by exact_mod_cast hn1)
          have hbrack :
              1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
                (rH n + 1 + Real.log (K.card : ℝ) / (n : ℝ)) ≤
              1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ)) := by
            rw [hKt_card, hK_card]
            have hmul := mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add hrn_hi (le_refl (1 : ℝ))) hlog_div)
              (by positivity : 0 ≤ 8 * ((L + 1 : ℕ) : ℝ))
            linarith
          have hρ_le_sqrt : ρDelta n ≤ Real.sqrt (ρDelta n) :=
            Real.le_sqrt_of_sq_le (by
              rw [sq]; exact mul_le_of_le_one_left (hρDelta_pos n).le hρ1)
          calc
            ρDelta n * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
                (rH n + 1 + Real.log (K.card : ℝ) / (n : ℝ)))
              ≤ ρDelta n * (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) :=
                  mul_le_mul_of_nonneg_left hbrack (hρDelta_pos n).le
            _ ≤ Real.sqrt (ρDelta n) *
                (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) :=
                  mul_le_mul_of_nonneg_right hρ_le_sqrt (by positivity)
            _ = (1 + 8 * ((L + 1 : ℕ) : ℝ) * (rBar + 1 + Real.log (L : ℝ))) *
                Real.sqrt (ρDelta n) :=
                  mul_comm _ _
        dsimp only [C₁]; linarith [Real.sqrt_nonneg (ρDelta n)]
      · have hterm1 :
            Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH n)) ≤
              1 * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) := by
          rw [one_mul]
          have hrate_le : -(n : ℝ) * rH n ≤ -(n : ℝ) * r0 := by
            have h1 := mul_le_mul_of_nonneg_left hrn_lo hn_pos.le
            linarith
          calc
            Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH n))
              ≤ Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * r0)) :=
                  Real.sqrt_le_sqrt
                    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_le) (by positivity))
            _ = Real.sqrt ((n : ℝ) / 2) * Real.exp (-(r0 / 2) * (n : ℝ)) := by
                  rw [Real.sqrt_mul (by positivity),
                    show -(n : ℝ) * r0 = (-(r0 / 2) * (n : ℝ)) + (-(r0 / 2) * (n : ℝ)) by ring,
                    Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]
            _ ≤ Real.exp ((r0 / 4) * (n : ℝ)) * Real.exp (-(r0 / 2) * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsqrt_exp (Real.exp_nonneg _)
            _ = Real.exp (-(r0 / 4) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hc2_le : c₂ ≤ r0 / 4 := min_le_right _ _
                  have hδ_sq : (δ n) ^ 2 ≤ 1 := by
                    rw [sq]
                    exact (mul_le_mul_of_nonneg_left (hδ_lt_one n).le (hδ_pos n).le).trans
                      (by linarith [hδ_lt_one n])
                  have h1 : c₂ * (n : ℝ) * (δ n) ^ 2 ≤ (r0 / 4) * (n : ℝ) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hc2_le hn_pos.le) hδ_sq
                      (sq_nonneg _) (by positivity)
                  linarith
        have hterm2 :
            (K.card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * (δ n) ^ 2) ≤
              (L : ℝ) * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) := by
          rw [hK_card]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL_pos.le
          have hc2_le : c₂ ≤ 1 / (16 * ((L + 1 : ℕ) : ℝ)) := min_le_left _ _
          have h1 : c₂ * (n : ℝ) ≤ (1 / 8 : ℝ) * (ℓ n : ℝ) := by
            have h2 : (1 / (16 * ((L + 1 : ℕ) : ℝ))) * (n : ℝ) =
                (1 / 8 : ℝ) * ((n : ℝ) / (2 * ((L + 1 : ℕ) : ℝ))) := by ring
            have h3 := mul_le_mul_of_nonneg_right hc2_le hn_pos.le
            have h4 := mul_le_mul_of_nonneg_left hℓ_lb (by norm_num : (0 : ℝ) ≤ 1 / 8)
            linarith
          have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (δ n))
          linarith
        dsimp only [C₂]; linarith
      · set lam := targetedAuthExponentParam ρDec (ρDelta n) ρAdv (δ n) K γ
        have hlam_sq : (c_lam * ρDelta n) ^ 2 ≤ lam ^ 2 := by
          have hnn : 0 ≤ c_lam * ρDelta n := mul_nonneg hc_lam_pos.le (hρDelta_pos n).le
          exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hlam)]; exact hlam)
        have hexp_mon :
            Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * γ * lam ^ 2) ≤
              Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * (1 - γ) * lam ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have h1γ_lt_γ : 1 - γ ≤ γ := by linarith
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1γ_lt_γ
              (by positivity : 0 ≤ (1 / 8 : ℝ) * (ℓ n : ℝ)))
            (sq_nonneg lam)
          linarith only [hmul]
        have hbound1 :
            Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * (1 - γ) * lam ^ 2) ≤
              Real.exp (-2 * c₃ * (n : ℝ) * (ρDelta n) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          dsimp only [c₃]
          have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ2.le
          have h1 :
              2 * ((1 / (32 * ((L + 1 : ℕ) : ℝ))) * (1 - γ) * c_lam ^ 2) * (n : ℝ) *
                  (ρDelta n) ^ 2 =
                (1 / 8 : ℝ) * ((n : ℝ) / (2 * ((L + 1 : ℕ) : ℝ))) *
                  (1 - γ) * (c_lam * ρDelta n) ^ 2 := by
            ring
          have hstepA : (1 / 8 : ℝ) * ((n : ℝ) / (2 * ((L + 1 : ℕ) : ℝ))) * (1 - γ) ≤
              (1 / 8 : ℝ) * (ℓ n : ℝ) * (1 - γ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hℓ_lb (by norm_num : (0 : ℝ) ≤ 1 / 8)) h1γ
          have h2 := mul_le_mul hstepA hlam_sq (sq_nonneg _) (by positivity)
          simpa only [neg_mul] using neg_le_neg (h1.trans_le h2)
        have h2_le : (2 : ℝ) ≤ Real.exp (c₃ * (n : ℝ) * (ρDelta n) ^ 2) := by
          have hexp := Real.exp_le_exp.mpr hlog2
          rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
        calc
          targetedFalseAuthProb
              (addNoiseCode (H n) ρDec (ρDelta n) (δ n) K (f n) t) ρDec ρAdv
            ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * (1 - γ) * lam ^ 2) +
                Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * γ * lam ^ 2) := hα_le
          _ ≤ Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * (1 - γ) * lam ^ 2) +
                Real.exp (-(1 / 8 : ℝ) * (ℓ n : ℝ) * (1 - γ) * lam ^ 2) :=
              add_le_add le_rfl hexp_mon
          _ ≤ 2 * Real.exp (-2 * c₃ * (n : ℝ) * (ρDelta n) ^ 2) := by
              rw [two_mul]; exact add_le_add hbound1 hbound1
          _ ≤ Real.exp (c₃ * (n : ℝ) * (ρDelta n) ^ 2) *
                Real.exp (-2 * c₃ * (n : ℝ) * (ρDelta n) ^ 2) :=
              mul_le_mul_of_nonneg_right h2_le (Real.exp_nonneg _)
          _ = Real.exp (-c₃ * (n : ℝ) * (ρDelta n) ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
    exact hthm.trans (measureReal_mono hsub (measure_ne_top _ _))
  refine ⟨C₁, C₂, c₂, c₃, hC₁_pos, by dsimp [C₂]; positivity,
    lt_min (by positivity) (by positivity), hc₃_pos, hev_lb, ?_⟩
  have hg_lim :
      Tendsto (fun n : ℕ ↦ 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)))
        atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_addNoise_error_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_lim tendsto_const_nhds hev_lb
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Existential extraction from `addNoiseModification_asymptotic` (`cor:1stcode`,
`main.tex:789-817`), yielding a shift realization `t` satisfying the asymptotic bounds for all
sufficiently large `n`. -/
theorem addNoiseModification_asymptotic_exists
    {ρDec ρAdv γ r0 rBar ωBar : ℝ} {L : ℕ}
    (hρDec : 0 < ρDec) (hρAdv : 0 < ρAdv)
    (hγ1 : (1 / 2 : ℝ) < γ) (hγ2 : γ < 1) (hL : 1 ≤ L)
    (hr0 : 0 < r0) (hωBar : 0 ≤ ωBar)
    {ρDelta δ : ℕ → ℝ}
    (hρDelta_pos : ∀ n, 0 < ρDelta n) (hρDelta_lim : Tendsto ρDelta atTop (𝓝 0))
    (hρDelta_n : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ρDelta n) ^ 2) atTop atTop)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt_one : ∀ n, δ n < 1)
    (hδ_ratio : Tendsto (fun n ↦ δ n / ρDelta n) atTop (𝓝 0))
    {M : ℕ → Type*} [∀ n, MeasurableSpace (M n)] [∀ n, MeasurableSingletonClass (M n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    (H : ∀ n, DeterministicCode (M n) n) (f : ∀ n, M n → Fin n → ℝ)
    (hf : ∀ᶠ n in atTop,
      IsOverlayCode (codeRate (H n).toStochasticCode) (uniformOverlayLevels L) γ (f n))
    (hω_bdd : ∀ᶠ n in atTop, codePower (H n).toStochasticCode ≤ ωBar)
    (hr_lo : ∀ᶠ n in atTop, r0 ≤ codeRate (H n).toStochasticCode)
    (hr_hi : ∀ᶠ n in atTop, codeRate (H n).toStochasticCode ≤ rBar) :
    ∃ (C₁ C₂ c₂ c₃ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ᶠ n in atTop, ∃ t : M n → Fin n → ℝ,
        let J := addNoiseCode (H n) ρDec (ρDelta n) (δ n) (uniformOverlayLevels L) (f n) t
        codeRate J = codeRate (H n).toStochasticCode ∧
        codePower J ≤ codePower (H n).toStochasticCode + C₁ * Real.sqrt (ρDelta n) ∧
        codeErrorProb J ρDec ≤
          codeErrorProb (H n).toStochasticCode (ρDec + ρDelta n) +
            C₂ * Real.exp (-c₂ * (n : ℝ) * (δ n) ^ 2) ∧
        targetedFalseAuthProb J ρDec ρAdv ≤ Real.exp (-c₃ * (n : ℝ) * (ρDelta n) ^ 2) := by
  obtain ⟨C₁, C₂, c₂, c₃, hC₁, hC₂, hc₂, hc₃, hev_meas, _⟩ :=
    addNoiseModification_asymptotic hρDec hρAdv hγ1 hγ2 hL hr0 hωBar hρDelta_pos hρDelta_lim
      hρDelta_n hδ_pos hδ_lt_one hδ_ratio H f hf hω_bdd hr_lo hr_hi
  have hev_pos : ∀ᶠ n : ℕ in atTop,
      0 < 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) := by
    filter_upwards [tendsto_addNoise_error_zero.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    linarith
  refine ⟨C₁, C₂, c₂, c₃, hC₁, hC₂, hc₂, hc₃, ?_⟩
  filter_upwards [hev_meas, hev_pos] with n hn_meas hn_pos
  by_contra hemp
  have hlt : (0 : ℝ) < (addNoiseShiftMeasure (M n) n (ρDelta n) (f n)).real ∅ :=
    (hn_pos.trans_le hn_meas).trans_le
      (measureReal_mono (fun t ht ↦ hemp ⟨t, ht⟩) (measure_ne_top _ _))
  rw [measureReal_empty] at hlt
  exact lt_irrefl 0 hlt

end Papers.arxiv_2111_06386

end
