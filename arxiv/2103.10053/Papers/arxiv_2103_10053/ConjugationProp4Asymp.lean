module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.ConjugationDbar
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Large-$\lambda$ Asymptotic Expansion of $T(\lambda, \lambda_0)$ (`Proposition 4.1(5)`)

This module formalizes the large-$\lambda$ expansion (4.14) (`HDE.tex:582–585`) of
`Proposition 4.1(5)` for $T(\lambda, \lambda_0)$ from Lin Deng and Zhenyun Qin, *"Soliton
resolution for the Harry Dym equation with weighted Sobolev initial data"* (`arXiv:2103.10053v1`).
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Filter MeasureTheory Set
open scoped Asymptotics

private lemma continuousOn_etaFunc {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    ContinuousOn (etaFunc r lam0) (Icc (-lam0) lam0) := by
  have hden_pos : 0 < 1 - ‖r lam0‖ ^ 2 := by
    nlinarith [norm_nonneg (r lam0), hr_lt1 lam0 ⟨by linarith, le_rfl⟩]
  have hnum_cont : ContinuousOn
      (fun s : ℝ ↦ (1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) (Icc (-lam0) lam0) :=
    (continuousOn_const.sub ((continuous_norm.comp_continuousOn hr_cont).pow 2)).div_const _
  have hlog : ContinuousOn
      (fun s : ℝ ↦ Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2))) (Icc (-lam0) lam0) :=
    Real.continuousOn_log.comp hnum_cont fun s hs ↦
      (div_pos (by nlinarith [norm_nonneg (r s), hr_lt1 s hs]) hden_pos).ne'
  have heq : etaFunc r lam0 = fun s : ℝ ↦
      -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) := by
    ext s; rw [etaFunc_apply]
  rw [heq]
  exact continuousOn_const.mul hlog

private lemma exists_bound_etaFunc {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-lam0) lam0, |etaFunc r lam0 s| ≤ M := by
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_etaFunc hlam0 hr_cont hr_lt1)
  exact ⟨max M₀ 0, le_max_right _ _, fun s hs ↦ by
    rw [← Real.norm_eq_abs]
    exact le_trans (hM₀ s hs) (le_max_left M₀ 0)⟩


/-! ### Large-$\lambda$ asymptotic expansion (`Proposition 4.1(5)`) -/

/-- Coefficient of $i / \lambda$ in the large-$\lambda$ expansion of $T(\lambda, \lambda_0)$
from (4.14) (`HDE.tex:584`):
$2\sum_{z \in \Delta_{\lambda_0}^-} \mathrm{Im}(z) - \int_{-\lambda_0}^{\lambda_0} \eta(s)\,ds
- 2\nu\lambda_0$. -/
noncomputable def conjugationAsymptoticCoeff (poles : Finset ℂ) (r : ℝ → ℂ)
    (lam0 : ℝ) : ℂ :=
  2 * (((∑ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), z.im : ℝ) : ℂ)) -
    (((∫ s in (-lam0)..lam0, etaFunc r lam0 s : ℝ) : ℂ)) -
    ((2 * nuParam r lam0 * lam0 : ℝ) : ℂ)

private lemma mul_asymptotic_step {lam : ℂ} {R : ℝ} (hR : 0 < R) (hlam : R ≤ ‖lam‖)
    {X Y c₁ c₂ : ℂ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hX : ‖X - (1 + c₁ / lam)‖ ≤ M₁ * ‖lam‖⁻¹ ^ 2)
    (hY : ‖Y - (1 + c₂ / lam)‖ ≤ M₂ * ‖lam‖⁻¹ ^ 2) :
    ‖X * Y - (1 + (c₁ + c₂) / lam)‖ ≤
      (‖c₁‖ * ‖c₂‖ + M₁ * (1 + ‖c₂‖ / R + M₂ / R ^ 2) + (1 + ‖c₁‖ / R) * M₂) *
        ‖lam‖⁻¹ ^ 2 := by
  have hnorm_pos : 0 < ‖lam‖ := lt_of_lt_of_le hR hlam
  have hinv_le : ‖lam‖⁻¹ ≤ R⁻¹ := (inv_le_inv₀ hnorm_pos hR).mpr hlam
  let E₁ : ℂ := X - (1 + c₁ / lam)
  let E₂ : ℂ := Y - (1 + c₂ / lam)
  have hid : X * Y - (1 + (c₁ + c₂) / lam) =
      (c₁ * c₂) / lam ^ 2 + E₁ * Y + (1 + c₁ / lam) * E₂ := by dsimp [E₁, E₂]; ring
  have h1 : ‖(c₁ * c₂) / lam ^ 2‖ ≤ (‖c₁‖ * ‖c₂‖) * ‖lam‖⁻¹ ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv, inv_pow]
  have hY_b : ‖Y‖ ≤ 1 + ‖c₂‖ / R + M₂ / R ^ 2 := by
    rw [show Y = (1 + c₂ / lam) + E₂ by dsimp [E₂]; ring]
    have ht1 : ‖1 + c₂ / lam‖ ≤ 1 + ‖c₂‖ / R := by
      have := norm_add_le (1 : ℂ) (c₂ / lam)
      rw [norm_one, norm_div] at this
      linarith [div_le_div_of_nonneg_left (norm_nonneg c₂) hR hlam]
    have ht2 : ‖E₂‖ ≤ M₂ / R ^ 2 := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact le_trans hY (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hnorm_pos.le) hinv_le 2) hM₂)
    linarith [norm_add_le (1 + c₂ / lam) E₂]
  have hc1_b : ‖1 + c₁ / lam‖ ≤ 1 + ‖c₁‖ / R := by
    have := norm_add_le (1 : ℂ) (c₁ / lam)
    rw [norm_one, norm_div] at this
    linarith [div_le_div_of_nonneg_left (norm_nonneg c₁) hR hlam]
  have h2 : ‖E₁ * Y‖ ≤ M₁ * (1 + ‖c₂‖ / R + M₂ / R ^ 2) * ‖lam‖⁻¹ ^ 2 := by
    rw [norm_mul]
    calc ‖E₁‖ * ‖Y‖ ≤ (M₁ * ‖lam‖⁻¹ ^ 2) * (1 + ‖c₂‖ / R + M₂ / R ^ 2) :=
          mul_le_mul hX hY_b (norm_nonneg _) (by positivity)
      _ = M₁ * (1 + ‖c₂‖ / R + M₂ / R ^ 2) * ‖lam‖⁻¹ ^ 2 := by ring
  have h3 : ‖(1 + c₁ / lam) * E₂‖ ≤ (1 + ‖c₁‖ / R) * M₂ * ‖lam‖⁻¹ ^ 2 := by
    rw [norm_mul]
    calc ‖1 + c₁ / lam‖ * ‖E₂‖ ≤ (1 + ‖c₁‖ / R) * (M₂ * ‖lam‖⁻¹ ^ 2) :=
          mul_le_mul hc1_b hY (norm_nonneg _) (by positivity)
      _ = (1 + ‖c₁‖ / R) * M₂ * ‖lam‖⁻¹ ^ 2 := by ring
  rw [hid]
  linarith [norm_add_le ((c₁ * c₂) / lam ^ 2 + E₁ * Y) ((1 + c₁ / lam) * E₂),
    norm_add_le ((c₁ * c₂) / lam ^ 2) (E₁ * Y), h1, h2, h3]

private lemma blaschke_prod_asymptotic (S : Finset ℂ) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hS : ∀ z ∈ S, ‖z‖ < lam0) :
    ∃ M₁ ≥ 0, ∀ lam : ℂ, max (2 * lam0) 1 ≤ ‖lam‖ →
      ‖(∏ z ∈ S, blaschkeFactor z lam) -
          (1 + (I * (2 * ((∑ z ∈ S, z.im : ℝ) : ℂ))) / lam)‖ ≤ M₁ * ‖lam‖⁻¹ ^ 2 := by
  classical
  let R₁ : ℝ := max (2 * lam0) 1
  have hR₁ : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun lam _ ↦ by simp⟩
  | @insert z s hz ih =>
    have hz_lt : ‖z‖ < lam0 := hS z (Finset.mem_insert_self z s)
    obtain ⟨Ms, hMs, ihs⟩ := ih fun w hw ↦ hS w (Finset.mem_insert_of_mem hw)
    let cs : ℂ := I * (2 * ((∑ w ∈ s, w.im : ℝ) : ℂ))
    let cz : ℂ := I * (2 * (z.im : ℂ))
    let Mz : ℝ := 4 * lam0 ^ 2
    refine ⟨‖cs‖ * ‖cz‖ + Ms * (1 + ‖cz‖ / R₁ + Mz / R₁ ^ 2) + (1 + ‖cs‖ / R₁) * Mz,
      by positivity, fun lam hlam ↦ ?_⟩
    have h2lam0 : 2 * lam0 ≤ ‖lam‖ := le_trans (le_max_left _ _) hlam
    have hnorm_pos : 0 < ‖lam‖ := by linarith
    have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
    have hden_ge : ‖lam‖ / 2 ≤ ‖lam - z‖ := by
      have htri := norm_add_le (lam - z) z
      rw [sub_add_cancel] at htri
      linarith
    have hden_ne : lam - z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hfz : ‖blaschkeFactor z lam - (1 + cz / lam)‖ ≤ Mz * ‖lam‖⁻¹ ^ 2 := by
      have hid : blaschkeFactor z lam - (1 + cz / lam) =
          z * (z - starRingEnd ℂ z) / (lam * (lam - z)) := by
        rw [blaschkeFactor_apply, ← show z - starRingEnd ℂ z = cz by
          apply Complex.ext <;> [simp [cz]; (simp [cz]; ring)]]
        field_simp [hlam_ne, hden_ne]; ring
      have hconj_b : ‖z - starRingEnd ℂ z‖ ≤ 2 * lam0 := by
        linarith [norm_sub_le z (starRingEnd ℂ z), Complex.norm_conj z, hz_lt]
      rw [hid, norm_div, norm_mul, norm_mul]
      calc ‖z‖ * ‖z - starRingEnd ℂ z‖ / (‖lam‖ * ‖lam - z‖)
          ≤ (lam0 * (2 * lam0)) / (‖lam‖ * (‖lam‖ / 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul hz_lt.le hconj_b (norm_nonneg _) hlam0.le)
              (by positivity) (mul_le_mul_of_nonneg_left hden_ge hnorm_pos.le)
        _ = Mz * ‖lam‖⁻¹ ^ 2 := by dsimp [Mz]; field_simp [hnorm_pos.ne']; ring
    have hstep := mul_asymptotic_step hR₁ hlam hMs (by positivity) (ihs lam hlam) hfz
    rw [Finset.prod_insert hz, mul_comm (blaschkeFactor z lam), Finset.sum_insert hz]
    have hc : cs + cz = I * (2 * ((z.im + ∑ w ∈ s, w.im : ℝ) : ℂ)) := by
      dsimp [cs, cz]; push_cast; ring
    rw [hc] at hstep
    exact hstep

private lemma cpow_ratio_asymptotic (r : ℝ → ℂ) {lam0 : ℝ} (hlam0 : 0 < lam0) :
    let ν : ℝ := nuParam r lam0
    let M₂ : ℝ := |ν| * (25 / 4 * lam0 ^ 2 + 5 / 2 * lam0 ^ 2) + (15 / 4 * |ν| * lam0) ^ 2
    0 ≤ M₂ ∧ ∀ lam : ℂ, max (5 * lam0) (5 * |ν| * lam0) ≤ ‖lam‖ → 0 < ‖lam‖ →
      ‖((lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))) ^ (I * (ν : ℂ)) -
          (1 + (I * (-((2 * ν * lam0 : ℝ) : ℂ))) / lam)‖ ≤ M₂ * ‖lam‖⁻¹ ^ 2 := by
  intro ν M₂
  refine ⟨by positivity, fun lam hlam hnorm_pos ↦ ?_⟩
  have h5lam0 : 5 * lam0 ≤ ‖lam‖ := le_trans (le_max_left _ _) hlam
  have h5nu : 5 * |ν| * lam0 ≤ ‖lam‖ := le_trans (le_max_right _ _) hlam
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
  have hden_ge : 4 / 5 * ‖lam‖ ≤ ‖lam + (lam0 : ℂ)‖ := by
    have htri := norm_add_le (lam + (lam0 : ℂ)) (-(lam0 : ℂ))
    rw [show lam + (lam0 : ℂ) + -(lam0 : ℂ) = lam by ring, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlam0] at htri
    linarith
  have hden_ne : lam + (lam0 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let u : ℂ := -(2 * (lam0 : ℂ)) / (lam + (lam0 : ℂ))
  have hratio : (lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ)) = 1 + u := by
    dsimp [u]; field_simp [hden_ne]; ring
  have hu_b : ‖u‖ ≤ (5 / 2 * lam0) * ‖lam‖⁻¹ := by
    dsimp [u]
    rw [norm_div, norm_neg, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam0]
    calc 2 * lam0 / ‖lam + (lam0 : ℂ)‖ ≤ (2 * lam0) / (4 / 5 * ‖lam‖) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (5 / 2 * lam0) * ‖lam‖⁻¹ := by ring
  have hu_half : ‖u‖ ≤ 1 / 2 := by
    calc ‖u‖ ≤ (5 / 2 * lam0) * ‖lam‖⁻¹ := hu_b
      _ ≤ (5 / 2 * lam0) * (5 * lam0)⁻¹ :=
          mul_le_mul_of_nonneg_left ((inv_le_inv₀ hnorm_pos (by positivity)).mpr h5lam0)
            (by positivity)
      _ = 1 / 2 := by field_simp [hlam0.ne']
  have h1pu_ne : 1 + u ≠ 0 := fun h0 ↦ by
    have htri := norm_sub_le (1 + u) u
    rw [add_sub_cancel_right, norm_one, h0, norm_zero] at htri
    linarith
  rw [hratio, Complex.cpow_def_of_ne_zero h1pu_ne]
  let Z : ℂ := Complex.log (1 + u) * (I * (ν : ℂ))
  let c₂ : ℂ := I * (-((2 * ν * lam0 : ℝ) : ℂ))
  have hlog_sub : ‖Complex.log (1 + u) - u‖ ≤ (25 / 4 * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 := by
    have hl := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hu_half (by norm_num))
    have hinv1mu : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsq : ‖u‖ ^ 2 ≤ (25 / 4 * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg u) hu_b 2
      linarith [show ((5 / 2 * lam0) * ‖lam‖⁻¹) ^ 2 = (25 / 4 * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 by ring]
    calc ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := hl
      _ ≤ ‖u‖ ^ 2 * 2 / 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv1mu (sq_nonneg _)) (by norm_num)
      _ = ‖u‖ ^ 2 := by ring
      _ ≤ (25 / 4 * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 := hsq
  have hu_sub : ‖u - (-2 * (lam0 : ℂ) / lam)‖ ≤ (5 / 2 * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 := by
    rw [show u - (-2 * (lam0 : ℂ) / lam) = 2 * (lam0 : ℂ) ^ 2 / (lam * (lam + (lam0 : ℂ))) by
      dsimp [u]; field_simp [hlam_ne, hden_ne]; ring, norm_div, norm_mul, norm_mul, norm_ofNat,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0]
    calc 2 * lam0 ^ 2 / (‖lam‖ * ‖lam + (lam0 : ℂ)‖)
        ≤ 2 * lam0 ^ 2 / (‖lam‖ * (4 / 5 * ‖lam‖)) := div_le_div_of_nonneg_left (by positivity)
            (by positivity) (mul_le_mul_of_nonneg_left hden_ge hnorm_pos.le)
      _ = (5 / 2 * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 := by field_simp [hnorm_pos.ne']; ring
  have hZ_diff : ‖Z - c₂ / lam‖ ≤ (|ν| * (25 / 4 * lam0 ^ 2 + 5 / 2 * lam0 ^ 2)) * ‖lam‖⁻¹ ^ 2 := by
    rw [show Z - c₂ / lam = (I * (ν : ℂ)) *
        ((Complex.log (1 + u) - u) + (u - (-2 * (lam0 : ℂ) / lam))) by
      dsimp [Z, c₂]; push_cast; ring, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc |ν| * ‖Complex.log (1 + u) - u + (u - -2 * (lam0 : ℂ) / lam)‖
        ≤ |ν| * ((25 / 4 * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 + (5 / 2 * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _)
            (add_le_add hlog_sub hu_sub)) (abs_nonneg _)
      _ = (|ν| * (25 / 4 * lam0 ^ 2 + 5 / 2 * lam0 ^ 2)) * ‖lam‖⁻¹ ^ 2 := by ring
  have hZ_b : ‖Z‖ ≤ (15 / 4 * |ν| * lam0) * ‖lam‖⁻¹ := by
    dsimp [Z]; rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.log (1 + u)‖ * |ν| ≤ (3 / 2 * ‖u‖) * |ν| :=
          mul_le_mul_of_nonneg_right (Complex.norm_log_one_add_half_le_self hu_half) (abs_nonneg _)
      _ ≤ (3 / 2 * ((5 / 2 * lam0) * ‖lam‖⁻¹)) * |ν| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_b (by norm_num)) (abs_nonneg _)
      _ = (15 / 4 * |ν| * lam0) * ‖lam‖⁻¹ := by ring
  have hZ_le1 : ‖Z‖ ≤ 1 := by
    by_cases hν : ν = 0
    · simp [Z, hν]
    · have hν_pos : 0 < |ν| := abs_pos.mpr hν
      calc ‖Z‖ ≤ (15 / 4 * |ν| * lam0) * ‖lam‖⁻¹ := hZ_b
        _ ≤ (15 / 4 * |ν| * lam0) * (5 * |ν| * lam0)⁻¹ := mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ hnorm_pos (by positivity)).mpr h5nu) (by positivity)
        _ = 3 / 4 := by field_simp [hν_pos.ne', hlam0.ne']; ring
        _ ≤ 1 := by norm_num
  have hZ_sq : ‖Z‖ ^ 2 ≤ (15 / 4 * |ν| * lam0) ^ 2 * ‖lam‖⁻¹ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg Z) hZ_b 2
  change ‖Complex.exp Z - (1 + c₂ / lam)‖ ≤ M₂ * ‖lam‖⁻¹ ^ 2
  rw [show Complex.exp Z - (1 + c₂ / lam) = (Complex.exp Z - 1 - Z) + (Z - c₂ / lam) by ring]
  calc ‖Complex.exp Z - 1 - Z + (Z - c₂ / lam)‖
      ≤ ‖Complex.exp Z - 1 - Z‖ + ‖Z - c₂ / lam‖ := norm_add_le _ _
    _ ≤ ‖Z‖ ^ 2 + (|ν| * (25 / 4 * lam0 ^ 2 + 5 / 2 * lam0 ^ 2)) * ‖lam‖⁻¹ ^ 2 :=
        add_le_add (Complex.norm_exp_sub_one_sub_id_le hZ_le1) hZ_diff
    _ ≤ (15 / 4 * |ν| * lam0) ^ 2 * ‖lam‖⁻¹ ^ 2 +
          (|ν| * (25 / 4 * lam0 ^ 2 + 5 / 2 * lam0 ^ 2)) * ‖lam‖⁻¹ ^ 2 :=
        add_le_add hZ_sq le_rfl
    _ = M₂ * ‖lam‖⁻¹ ^ 2 := by dsimp [M₂]; ring

private lemma exp_cauchyIntegral_asymptotic {r : ℝ → ℂ} {lam0 M_η : ℝ} (hlam0 : 0 < lam0)
    (hM_η : 0 ≤ M_η) (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1)
    (heta_b : ∀ s ∈ Icc (-lam0) lam0, |etaFunc r lam0 s| ≤ M_η) :
    let M₃ : ℝ := 4 * M_η * lam0 ^ 2 + (4 * lam0 * M_η) ^ 2
    0 ≤ M₃ ∧ ∀ lam : ℂ, max (2 * lam0) (4 * lam0 * M_η) ≤ ‖lam‖ → 0 < ‖lam‖ →
      ‖Complex.exp (I * ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam)) -
          (1 + (I * (-((∫ s in (-lam0)..lam0, etaFunc r lam0 s : ℝ) : ℂ))) / lam)‖ ≤
        M₃ * ‖lam‖⁻¹ ^ 2 := by
  intro M₃
  refine ⟨by positivity, fun lam hlam hnorm_pos ↦ ?_⟩
  have h2lam0 : 2 * lam0 ≤ ‖lam‖ := le_trans (le_max_left _ _) hlam
  have h4eta : 4 * lam0 * M_η ≤ ‖lam‖ := le_trans (le_max_right _ _) hlam
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
  have hden_ge : ∀ s ∈ Icc (-lam0) lam0, ‖lam‖ / 2 ≤ ‖(s : ℂ) - lam‖ := fun s hs ↦ by
    have htri := norm_sub_le ((s : ℂ) - lam) (s : ℂ)
    have hs_b : ‖(s : ℂ)‖ ≤ lam0 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hs
    simp only [sub_sub_cancel_left, norm_neg] at htri; linarith
  have heta_cont := continuousOn_etaFunc hlam0 hr_cont hr_lt1
  have hc_err : ContinuousOn (fun s : ℝ ↦
      ((etaFunc r lam0 s : ℝ) : ℂ) * ((s : ℂ) / (lam * ((s : ℂ) - lam)))) (Icc (-lam0) lam0) :=
    (Complex.continuous_ofReal.comp_continuousOn heta_cont).mul
      (Complex.continuous_ofReal.continuousOn.div
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.sub continuousOn_const))
        fun s hs ↦ mul_ne_zero hlam_ne (norm_ne_zero_iff.mp (by linarith [hden_ge s hs])))
  let J : ℂ := ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam)
  let J_err : ℂ := ∫ s in (-lam0)..lam0,
    ((etaFunc r lam0 s : ℝ) : ℂ) * ((s : ℂ) / (lam * ((s : ℂ) - lam)))
  let c₃ : ℂ := I * (-((∫ s in (-lam0)..lam0, etaFunc r lam0 s : ℝ) : ℂ))
  have hc_main : IntervalIntegrable (fun s : ℝ ↦ ((etaFunc r lam0 s : ℝ) : ℂ) * (-lam⁻¹))
      volume (-lam0) lam0 :=
    ((Complex.continuous_ofReal.comp_continuousOn heta_cont).mul
      continuousOn_const).intervalIntegrable_of_Icc (by linarith)
  have hJ_split : J = -(((∫ s in (-lam0)..lam0, etaFunc r lam0 s : ℝ) : ℂ)) / lam + J_err := by
    have hid : EqOn (fun s : ℝ ↦ ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam))
        (fun s : ℝ ↦ ((etaFunc r lam0 s : ℝ) : ℂ) * (-lam⁻¹) +
          ((etaFunc r lam0 s : ℝ) : ℂ) * ((s : ℂ) / (lam * ((s : ℂ) - lam))))
        (Set.uIcc (-lam0) lam0) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hsub_ne : (s : ℂ) - lam ≠ 0 := norm_ne_zero_iff.mp (by linarith [hden_ge s hs])
      field_simp [hlam_ne, hsub_ne]; ring
    dsimp [J, J_err]
    rw [intervalIntegral.integral_congr hid,
      intervalIntegral.integral_add hc_main (hc_err.intervalIntegrable_of_Icc (by linarith)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    ring
  have hJ_err_b : ‖J_err‖ ≤ (4 * M_η * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 := by
    have hpt : ∀ s ∈ Set.uIoc (-lam0) lam0,
        ‖((etaFunc r lam0 s : ℝ) : ℂ) * ((s : ℂ) / (lam * ((s : ℂ) - lam)))‖ ≤
          (2 * M_η * lam0) * ‖lam‖⁻¹ ^ 2 := fun s hs ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hs
      have hsIcc := Ioc_subset_Icc_self hs
      have hs_le : ‖(s : ℂ)‖ ≤ lam0 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hsIcc
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |etaFunc r lam0 s| * (‖(s : ℂ)‖ / (‖lam‖ * ‖(s : ℂ) - lam‖))
          ≤ M_η * (lam0 / (‖lam‖ * (‖lam‖ / 2))) := mul_le_mul (heta_b s hsIcc)
            (div_le_div₀ hlam0.le hs_le (by positivity)
              (mul_le_mul_of_nonneg_left (hden_ge s hsIcc) hnorm_pos.le)) (by positivity) hM_η
        _ = (2 * M_η * lam0) * ‖lam‖⁻¹ ^ 2 := by field_simp [hnorm_pos.ne']
    have hlen := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (show 0 ≤ lam0 - (-lam0) by linarith)] at hlen
    calc ‖J_err‖ ≤ (2 * M_η * lam0) * ‖lam‖⁻¹ ^ 2 * (lam0 - (-lam0)) := hlen
      _ = (4 * M_η * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 := by ring
  have hJ_b : ‖I * J‖ ≤ (4 * lam0 * M_η) * ‖lam‖⁻¹ := by
    have hpt : ∀ s ∈ Set.uIoc (-lam0) lam0,
        ‖((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam)‖ ≤ (2 * M_η) * ‖lam‖⁻¹ := fun s hs ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hs
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      calc |etaFunc r lam0 s| / ‖(s : ℂ) - lam‖ ≤ M_η / (‖lam‖ / 2) :=
            div_le_div₀ hM_η (heta_b s (Ioc_subset_Icc_self hs)) (by positivity)
              (hden_ge s (Ioc_subset_Icc_self hs))
        _ = (2 * M_η) * ‖lam‖⁻¹ := by ring
    have hlen := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (show 0 ≤ lam0 - (-lam0) by linarith)] at hlen
    rw [norm_mul, norm_I, one_mul]
    calc ‖J‖ ≤ (2 * M_η) * ‖lam‖⁻¹ * (lam0 - (-lam0)) := hlen
      _ = (4 * lam0 * M_η) * ‖lam‖⁻¹ := by ring
  have hIJ_le1 : ‖I * J‖ ≤ 1 := by
    by_cases hM0 : 4 * lam0 * M_η = 0
    · linarith [show ‖I * J‖ ≤ 0 by simpa [hM0] using hJ_b]
    · have hpos : 0 < 4 * lam0 * M_η := lt_of_le_of_ne (by positivity) (Ne.symm hM0)
      calc ‖I * J‖ ≤ (4 * lam0 * M_η) * ‖lam‖⁻¹ := hJ_b
        _ ≤ (4 * lam0 * M_η) * (4 * lam0 * M_η)⁻¹ := mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ hnorm_pos hpos).mpr h4eta) (by positivity)
        _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hIJ_sq : ‖I * J‖ ^ 2 ≤ (4 * lam0 * M_η) ^ 2 * ‖lam‖⁻¹ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg (I * J)) hJ_b 2
  have hdiff_eq : I * J - c₃ / lam = I * J_err := by dsimp [c₃]; rw [hJ_split]; ring
  change ‖Complex.exp (I * J) - (1 + c₃ / lam)‖ ≤ M₃ * ‖lam‖⁻¹ ^ 2
  rw [show Complex.exp (I * J) - (1 + c₃ / lam) =
    (Complex.exp (I * J) - 1 - I * J) + (I * J - c₃ / lam) by ring, hdiff_eq]
  calc ‖Complex.exp (I * J) - 1 - I * J + I * J_err‖
      ≤ ‖Complex.exp (I * J) - 1 - I * J‖ + ‖I * J_err‖ := norm_add_le _ _
    _ = ‖Complex.exp (I * J) - 1 - I * J‖ + ‖J_err‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ ‖I * J‖ ^ 2 + (4 * M_η * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 :=
        add_le_add (Complex.norm_exp_sub_one_sub_id_le hIJ_le1) hJ_err_b
    _ ≤ (4 * lam0 * M_η) ^ 2 * ‖lam‖⁻¹ ^ 2 + (4 * M_η * lam0 ^ 2) * ‖lam‖⁻¹ ^ 2 :=
        add_le_add hIJ_sq le_rfl
    _ = M₃ * ‖lam‖⁻¹ ^ 2 := by dsimp [M₃]; ring

/-- Quantitative and `Asymptotics.IsBigO` large-$\lambda$ expansion of $T(\lambda, \lambda_0)$
(`Proposition 4.1(5)`, `HDE.tex:584`). -/
theorem prop4_1_item5_asymptotic (poles : Finset ℂ) {r : ℝ → ℂ} {lam0 : ℝ}
    (hlam0 : 0 < lam0) (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    (∃ C R : ℝ, 0 < R ∧ ∀ lam : ℂ, R ≤ ‖lam‖ →
      ‖conjugationT poles r lam0 lam -
          (1 + (I / lam) * conjugationAsymptoticCoeff poles r lam0)‖ ≤ C * ‖lam‖⁻¹ ^ 2) ∧
      (fun lam : ℂ ↦ conjugationT poles r lam0 lam -
          (1 + (I / lam) * conjugationAsymptoticCoeff poles r lam0))
        =O[cocompact ℂ] fun lam : ℂ ↦ lam ^ (-2 : ℤ) := by
  have hquant : ∃ C R : ℝ, 0 < R ∧ ∀ lam : ℂ, R ≤ ‖lam‖ →
      ‖conjugationT poles r lam0 lam -
          (1 + (I / lam) * conjugationAsymptoticCoeff poles r lam0)‖ ≤ C * ‖lam‖⁻¹ ^ 2 := by
    let S : Finset ℂ := poles.filter (fun z ↦ ‖z‖ < lam0)
    obtain ⟨M₁, hM₁, hS_b⟩ := blaschke_prod_asymptotic S hlam0 fun z hz ↦
      (Finset.mem_filter.mp hz).2
    obtain ⟨M_η, hM_η, heta_b⟩ := exists_bound_etaFunc hlam0 hr_cont hr_lt1
    obtain ⟨hM₂, hf2_fn⟩ := cpow_ratio_asymptotic r hlam0
    obtain ⟨hM₃, hf3_fn⟩ := exp_cauchyIntegral_asymptotic hlam0 hM_η hr_cont hr_lt1 heta_b
    let ν : ℝ := nuParam r lam0
    let M₂ : ℝ := |ν| * (25 / 4 * lam0 ^ 2 + 5 / 2 * lam0 ^ 2) + (15 / 4 * |ν| * lam0) ^ 2
    let M₃ : ℝ := 4 * M_η * lam0 ^ 2 + (4 * lam0 * M_η) ^ 2
    let R : ℝ := max (5 * lam0) (max (5 * |ν| * lam0) (max (4 * lam0 * M_η) 1))
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    let c₁ : ℂ := I * (2 * ((∑ z ∈ S, z.im : ℝ) : ℂ))
    let c₂ : ℂ := I * (-((2 * ν * lam0 : ℝ) : ℂ))
    let c₃ : ℂ := I * (-((∫ s in (-lam0)..lam0, etaFunc r lam0 s : ℝ) : ℂ))
    let M₁₂ : ℝ := ‖c₁‖ * ‖c₂‖ + M₁ * (1 + ‖c₂‖ / R + M₂ / R ^ 2) + (1 + ‖c₁‖ / R) * M₂
    let C : ℝ := ‖c₁ + c₂‖ * ‖c₃‖ + M₁₂ * (1 + ‖c₃‖ / R + M₃ / R ^ 2) +
      (1 + ‖c₁ + c₂‖ / R) * M₃
    refine ⟨C, R, hR_pos, fun lam hlam ↦ ?_⟩
    have hnorm_pos : 0 < ‖lam‖ := lt_of_lt_of_le hR_pos hlam
    have h5lam0 : 5 * lam0 ≤ ‖lam‖ := le_trans (le_max_left _ _) hlam
    have h5nu : 5 * |ν| * lam0 ≤ ‖lam‖ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlam)
    have h4eta : 4 * lam0 * M_η ≤ ‖lam‖ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlam))
    have h1_ge : 1 ≤ ‖lam‖ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlam))
    have h2lam0 : 2 * lam0 ≤ ‖lam‖ := by linarith
    have h1 := hS_b lam (max_le h2lam0 h1_ge)
    have h2 := hf2_fn lam (max_le h5lam0 h5nu) hnorm_pos
    have h3 := hf3_fn lam (max_le h2lam0 h4eta) hnorm_pos
    have h12 := mul_asymptotic_step hR_pos hlam hM₁ hM₂ h1 h2
    have h123 := mul_asymptotic_step hR_pos hlam (by positivity) hM₃ h12 h3
    have hcoeff : c₁ + c₂ + c₃ = I * conjugationAsymptoticCoeff poles r lam0 := by
      dsimp [c₁, c₂, c₃, conjugationAsymptoticCoeff]; ring
    rw [conjugationT_apply, deltaConjugation_apply]
    rw [show (∏ z ∈ S, blaschkeFactor z lam) *
        (((lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))) ^ (I * (ν : ℂ)) *
          Complex.exp (I * ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam))) =
        ((∏ z ∈ S, blaschkeFactor z lam) *
          ((lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))) ^ (I * (ν : ℂ))) *
          Complex.exp (I * ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam))
      by ring, ← show (c₁ + c₂ + c₃) / lam = (I / lam) * conjugationAsymptoticCoeff poles r lam0
      by rw [hcoeff]; ring]
    exact h123
  refine ⟨hquant, ?_⟩
  rcases hquant with ⟨C, R, hR_pos, hbound⟩
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  refine Metric.mem_cocompact_of_closedBall_compl_subset (0 : ℂ) ⟨R, fun lam hlam ↦ ?_⟩
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hlam
  rw [Set.mem_ofPred_eq, show ‖lam ^ (-2 : ℤ)‖ = ‖lam‖⁻¹ ^ 2 by
    rw [norm_zpow, zpow_neg, zpow_two, mul_inv, ← sq]]
  exact le_trans (hbound lam hlam.le) (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))


end Papers.arxiv_2103_10053
