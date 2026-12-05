/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02254.Setup

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Remark 3.5 — Sharp Repairs and Off-Diagonal Counterexample

Formalization of `Remark 3.5` (`main.tex:883-898`, `\label{33}`)
for Mayer–Urbański (*The exact value of Hausdorff dimension of escaping sets of class
$\mathcal{B}$ meromorphic functions*), built on `Papers.arxiv-2103.02254.Setup`:

1. **Sharp positive repairs**:
   - `remark3_5_repaired_contraction`: `‖deriv g w‖ ≤ 1 / 2` holds under the sharp
     diagonal / non-increasing pole condition `‖a_j‖ ≤ ‖a_k‖`.
   - `remark3_5_uniform_scale_contraction`: `‖deriv g w‖ ≤ 1 / 2` also holds under a
     uniform pole-scale bound `poleScale f a_j ≤ C` once `R ^ (1 + 1 / μ) ≥ 96 * C`.
2. **Off-diagonal counterexample**:
   - `exists_inClassB_remark3_5_offDiagonal_counterexample`: explicit transcendental
     meromorphic function $f(z) = \sum_{n=0}^{\infty} 2^{n+4} / (z - 4^{n+4})$ satisfying all
     standing hypotheses of Section 3 (`ValueDistribution.IsTranscendental f`, `InClassB f`,
     `¬ IsMeromorphicAsymptoticValue f ∞`, all poles simple), for which off-diagonal inverse
     branches $g_{j,k} : U_k(R) \to U_j(R)$ satisfy `1 / 2 < ‖deriv g_{j,k} a_k‖` (and in fact
     tend to $\infty$ as $j \to \infty$ for fixed $k$), refuting the unrestricted off-diagonal
     claim `|g'_{j,k}(z)| ≤ 1 / 2`.

## Main declarations

* `remark3_5_repaired_contraction`
* `remark3_5_uniform_scale_contraction`
* `exists_inClassB_remark3_5_offDiagonal_counterexample`

## Source correspondence

Corresponds to `main.tex`, Section 3.2 (`\label{33}`,
`(3.13)` / `\label{32}`, `Remark 3.5`).

## Formalization notes

* **Remark 3.5 (`main.tex:883-898`, `\label{33}`)**: Substituting `|b_j| ≤ K 2^M R₀ |a_j|` into
  `|g'_{j,k}(z)| ≤ L |b_j| / |a_k|^{1 + 1/M}` does *not* eliminate `|a_j| / |a_k|`; the claimed
  uniform bound `|g'_{j,k}(z)| ≤ 1 / 2` for all `(j, k)` fails off-diagonal whenever `|b_j| → ∞`,
  witnessed by `exists_inClassB_remark3_5_offDiagonal_counterexample`. Sharp repairs hold
  whenever `‖a_j‖ ≤ ‖a_k‖` (`remark3_5_repaired_contraction`), under bounded pole scales
  (`remark3_5_uniform_scale_contraction`), or for the self-paired ratio
  `poleScale f a_j / ‖a_j‖ ^ (1 + 1/μ)` (`poleScale_div_norm_rpow_le_self_contraction`).
-/

public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter MeasureTheory Metric OnePoint Set Topology ValueDistribution
open scoped ENNReal NNReal Topology

section Remark35

/-- **Repaired Remark 3.5 (`main.tex:883-898`).** Whenever `‖a_j‖ ≤ ‖a_k‖` (in particular for
diagonal branches `a_j = a_k`), the inverse branch `g : poleTract f a_k R → poleTract f a_j R`
is a uniform contraction with `‖deriv g w‖ ≤ 1 / 2` once
`R ≥ max ((32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀)
  ((384 * max 1 (zeroAvoidanceThreshold f R₀)) ^ μ)`. -/
theorem remark3_5_repaired_contraction {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ} (hμ : 1 ≤ μ) {R : ℝ}
    (hR₁ : 1 ≤ R) (hR32 : (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ ≤ R)
    (hR384 : (384 * max 1 (zeroAvoidanceThreshold f R₀)) ^ μ ≤ R) {a_j a_k : ℂ}
    (haj : a_j ∈ meromorphicPolesLE f μ) (hak : a_k ∈ meromorphicPolesLE f μ)
    (haj0 : a_j ≠ 0) (hak0 : a_k ≠ 0) (hRa_k : R < ‖a_k‖) (hak_ge2 : 2 ≤ ‖a_k‖)
    (h_aj_le_ak : ‖a_j‖ ≤ ‖a_k‖) (hUk_ext : poleTract f a_k R ⊆ exteriorDisk R)
    {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (poleTract f a_k R))
    (hg_maps : MapsTo g (poleTract f a_k R) (poleTract f a_j R))
    (hg_inv : ∀ w ∈ poleTract f a_k R, meroEval f (g w) = w) {w : ℂ}
    (hw : w ∈ poleTract f a_k R) :
    ‖deriv g w‖ ≤ 1 / 2 := by
  have hderiv := norm_deriv_inverse_branch_on_poleTract_le hfB hR₀ hS hμ hR32 haj hak hak0
    hak_ge2 hUk_ext hg_an hg_maps hg_inv hw
  set Rz := zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := zeroAvoidanceThreshold_pos f hR₀
  have haj_pole : a_j ∈ meromorphicPoles f :=
    mem_meromorphicPoles_iff.mpr (mem_meromorphicPolesLE_iff.mp haj).1
  have hscale := poleScale_le_four_max_mul_norm hfB hR₀ hS haj_pole haj0
  have ha_k_pos : 0 < ‖a_k‖ := (zero_lt_one.trans_le hR₁).trans hRa_k
  have hμ_pos : 0 < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have hR_pow : 384 * max 1 Rz ≤ R ^ (1 / (μ : ℝ)) := by
    have h1 : (384 * max 1 Rz : ℝ) = ((384 * max 1 Rz) ^ μ) ^ (1 / (μ : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : (μ : ℝ) * (1 / (μ : ℝ)) = 1 := by field_simp [hμ_pos.ne']
      rw [hexp, Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hR384 (by positivity)
  have hden_split : ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) = ‖a_k‖ * ‖a_k‖ ^ (1 / (μ : ℝ)) := by
    rw [Real.rpow_add ha_k_pos, Real.rpow_one]
  have hrpow_le : R ^ (1 / (μ : ℝ)) ≤ ‖a_k‖ ^ (1 / (μ : ℝ)) :=
    Real.rpow_le_rpow (zero_le_one.trans hR₁) hRa_k.le (by positivity)
  have hnum : 48 * poleScale f a_j ≤ 192 * max 1 Rz * ‖a_k‖ := by
    have h1 := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 48)
    have h2 : 192 * max 1 Rz * ‖a_j‖ ≤ 192 * max 1 Rz * ‖a_k‖ :=
      mul_le_mul_of_nonneg_left h_aj_le_ak (by positivity)
    linarith
  have hden_pos : 0 < ‖a_k‖ * (384 * max 1 Rz) := by positivity
  have hden_le : ‖a_k‖ * (384 * max 1 Rz) ≤ ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) := by
    rw [hden_split]
    exact mul_le_mul_of_nonneg_left (hR_pow.trans hrpow_le) ha_k_pos.le
  calc ‖deriv g w‖
      ≤ 48 * poleScale f a_j / ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) := hderiv
    _ ≤ (192 * max 1 Rz * ‖a_k‖) / (‖a_k‖ * (384 * max 1 Rz)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_le
    _ = 1 / 2 := by
        have hm_ne : max 1 Rz ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 Rz)).ne'
        field_simp [ha_k_pos.ne', hm_ne]
        norm_num

/-- **Repaired Remark 3.5 under uniform pole scale bound.** Whenever `poleScale f a_j ≤ C` and
`R ^ (1 + 1 / (μ : ℝ)) ≥ 96 * C`, any inverse branch `g : poleTract f a_k R → poleTract f a_j R`
with `R < ‖a_k‖` satisfies `‖deriv g w‖ ≤ 1 / 2`. -/
theorem remark3_5_uniform_scale_contraction {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ} (hμ : 1 ≤ μ) {R C : ℝ}
    (hR₁ : 1 ≤ R) (hR32 : (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ ≤ R) (hC : 0 < C)
    (hRC : 96 * C ≤ R ^ (1 + 1 / (μ : ℝ))) {a_j a_k : ℂ} (haj : a_j ∈ meromorphicPolesLE f μ)
    (hak : a_k ∈ meromorphicPolesLE f μ) (hak0 : a_k ≠ 0) (hRa_k : R < ‖a_k‖)
    (hak_ge2 : 2 ≤ ‖a_k‖) (hscale_j : poleScale f a_j ≤ C)
    (hUk_ext : poleTract f a_k R ⊆ exteriorDisk R) {g : ℂ → ℂ}
    (hg_an : AnalyticOnNhd ℂ g (poleTract f a_k R))
    (hg_maps : MapsTo g (poleTract f a_k R) (poleTract f a_j R))
    (hg_inv : ∀ w ∈ poleTract f a_k R, meroEval f (g w) = w) {w : ℂ}
    (hw : w ∈ poleTract f a_k R) :
    ‖deriv g w‖ ≤ 1 / 2 := by
  have hderiv := norm_deriv_inverse_branch_on_poleTract_le hfB hR₀ hS hμ hR32 haj hak hak0
    hak_ge2 hUk_ext hg_an hg_maps hg_inv hw
  have hrpow : R ^ (1 + 1 / (μ : ℝ)) ≤ ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) :=
    Real.rpow_le_rpow (zero_le_one.trans hR₁) hRa_k.le (by positivity)
  have hden_le : 96 * C ≤ ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) := hRC.trans hrpow
  calc ‖deriv g w‖
      ≤ 48 * poleScale f a_j / ‖a_k‖ ^ (1 + 1 / (μ : ℝ)) := hderiv
    _ ≤ (48 * C) / (96 * C) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hden_le
    _ = 1 / 2 := by field_simp [hC.ne']; norm_num

private noncomputable def cexTerm (n : ℕ) (z : ℂ) : ℂ :=
  (2 : ℂ) ^ (n + 4) / (z - (4 : ℂ) ^ (n + 4))

private noncomputable def cexDerivTerm (n : ℕ) (z : ℂ) : ℂ :=
  -((2 : ℂ) ^ (n + 4)) / (z - (4 : ℂ) ^ (n + 4)) ^ 2

private noncomputable def cexFun (z : ℂ) : ℂ :=
  ∑' n : ℕ, cexTerm n z

private lemma cexTerm_norm_le_of_ge {n : ℕ} {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hlow : c * (4 : ℝ) ^ (n + 4) ≤ ‖z - (4 : ℂ) ^ (n + 4)‖) :
    ‖cexTerm n z‖ ≤ c⁻¹ * (1 / 2 : ℝ) ^ (n + 4) := by
  rw [cexTerm, norm_div, Complex.norm_pow, Complex.norm_ofNat]
  calc (2 : ℝ) ^ (n + 4) / ‖z - (4 : ℂ) ^ (n + 4)‖
      ≤ (2 : ℝ) ^ (n + 4) / (c * (4 : ℝ) ^ (n + 4)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
    _ = c⁻¹ * (1 / 2 : ℝ) ^ (n + 4) := by
        rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num, div_pow]; ring

private lemma cexDerivTerm_norm_le_of_ge {n : ℕ} {z : ℂ}
    (hlow : (1 / 2 : ℝ) * (4 : ℝ) ^ (n + 4) ≤ ‖z - (4 : ℂ) ^ (n + 4)‖) :
    ‖cexDerivTerm n z‖ ≤ 4 * (1 / 8 : ℝ) ^ (n + 4) := by
  rw [cexDerivTerm, norm_div, norm_neg, Complex.norm_pow, Complex.norm_ofNat, norm_pow]
  have hsq : (1 / 4 : ℝ) * (16 : ℝ) ^ (n + 4) ≤ ‖z - (4 : ℂ) ^ (n + 4)‖ ^ 2 := by
    calc (1 / 4 : ℝ) * (16 : ℝ) ^ (n + 4)
        = ((1 / 2 : ℝ) * (4 : ℝ) ^ (n + 4)) ^ 2 := by
          rw [mul_pow, show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (n + 4),
            pow_mul]
          norm_num
      _ ≤ ‖z - (4 : ℂ) ^ (n + 4)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
  calc (2 : ℝ) ^ (n + 4) / ‖z - (4 : ℂ) ^ (n + 4)‖ ^ 2
      ≤ (2 : ℝ) ^ (n + 4) / ((1 / 4 : ℝ) * (16 : ℝ) ^ (n + 4)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = 4 * (1 / 8 : ℝ) ^ (n + 4) := by
        rw [show (1 / 8 : ℝ) = 2 / 16 by norm_num, div_pow]; ring

private lemma cex_hasDerivAt_const_div_sub (c a z : ℂ) (hz : z ≠ a) :
    HasDerivAt (fun w : ℂ ↦ c / (w - a)) (-c / (z - a) ^ 2) z := by
  have hne : z - a ≠ 0 := sub_ne_zero.mpr hz
  rw [hasDerivAt_iff_tendsto]
  have hev : (fun w : ℂ ↦ ‖w - z‖⁻¹ * ‖c / (w - a) - c / (z - a) - (w - z) • (-c / (z - a) ^ 2)‖)
      =ᶠ[𝓝 z] fun w : ℂ ↦ ‖c‖ / (‖w - a‖ * ‖z - a‖ ^ 2) * ‖w - z‖ := by
    filter_upwards [(continuousAt_id.sub continuousAt_const).eventually_ne hne] with w hw
    have hw' : w - a ≠ 0 := hw
    by_cases hwz : w = z
    · subst hwz; simp
    · have hwz' : w - z ≠ 0 := sub_ne_zero.mpr hwz
      have hid : c / (w - a) - c / (z - a) - (w - z) • (-c / (z - a) ^ 2) =
          (w - z) ^ 2 * c / ((w - a) * (z - a) ^ 2) := by
        rw [smul_eq_mul]; field_simp [hw', hne]; ring
      rw [hid, norm_div, norm_mul, norm_pow, norm_mul, norm_pow, pow_two, pow_two]
      calc ‖w - z‖⁻¹ * (‖w - z‖ * ‖w - z‖ * ‖c‖ / (‖w - a‖ * (‖z - a‖ * ‖z - a‖)))
          = (‖w - z‖⁻¹ * ‖w - z‖) * (‖c‖ / (‖w - a‖ * (‖z - a‖ * ‖z - a‖)) * ‖w - z‖) := by ring
        _ = ‖c‖ / (‖w - a‖ * (‖z - a‖ * ‖z - a‖)) * ‖w - z‖ := by
            rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwz'), one_mul]
  have hcont : ContinuousAt (fun w : ℂ ↦ ‖c‖ / (‖w - a‖ * ‖z - a‖ ^ 2) * ‖w - z‖) z :=
    ContinuousAt.mul (continuousAt_const.div
      ((continuousAt_id.sub continuousAt_const).norm.mul continuousAt_const)
      (mul_ne_zero (norm_ne_zero_iff.mpr hne) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))))
      (continuousAt_id.sub continuousAt_const).norm
  have hlim : Tendsto (fun w : ℂ ↦ ‖c‖ / (‖w - a‖ * ‖z - a‖ ^ 2) * ‖w - z‖) (𝓝 z) (𝓝 0) := by
    simpa [sub_self, norm_zero, mul_zero] using hcont.tendsto
  exact hlim.congr' hev.symm

private lemma cexFun_tail_local (z₀ : ℂ) :
    ∃ N : ℕ, 2 * (‖z₀‖ + 1) < (4 : ℝ) ^ (N + 4) ∧
      (∀ n ≥ N, ∀ z ∈ Metric.ball z₀ 1,
        (1 / 2 : ℝ) * (4 : ℝ) ^ (n + 4) ≤ ‖z - (4 : ℂ) ^ (n + 4)‖) ∧
      (∀ z ∈ Metric.ball z₀ 1, Summable (fun n ↦ cexTerm n z) ∧
        HasDerivAt (fun w ↦ ∑' k : ℕ, cexTerm (N + k) w)
          (∑' k : ℕ, cexDerivTerm (N + k) z) z) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * (‖z₀‖ + 1)) (by norm_num : (1 : ℝ) < 4)
  have hN4 : 2 * (‖z₀‖ + 1) < (4 : ℝ) ^ (N + 4) :=
    hN.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlow_mem : ∀ n ≥ N, ∀ z ∈ Metric.ball z₀ 1,
      (1 / 2 : ℝ) * (4 : ℝ) ^ (n + 4) ≤ ‖z - (4 : ℂ) ^ (n + 4)‖ := by
    intro n hn z hz
    have h4_le : 2 * (‖z₀‖ + 1) ≤ (4 : ℝ) ^ (n + 4) :=
      hN4.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hz_lt : ‖z‖ < ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
      calc ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
        _ < 1 + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + 1 := by ring
    have hnorm4 : ‖(4 : ℂ) ^ (n + 4)‖ = (4 : ℝ) ^ (n + 4) := by norm_num
    have htri := norm_sub_norm_le ((4 : ℂ) ^ (n + 4)) z
    rw [norm_sub_rev, hnorm4] at htri
    linarith
  have hu_sum : Summable (fun k : ℕ ↦ 4 * (1 / 8 : ℝ) ^ (N + k + 4)) := by
    have hg : Summable (fun k : ℕ ↦ (1 / 8 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hg.mul_left (4 * (1 / 8 : ℝ) ^ (N + 4))).congr fun k ↦ by rw [pow_add, pow_add]; ring
  have hterm_sum : ∀ z ∈ Metric.ball z₀ 1, Summable (fun n ↦ cexTerm n z) := by
    intro z hz
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (N + k + 4)) ?_ ?_
    · have hg : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (hg.mul_left (2 * (1 / 2 : ℝ) ^ (N + 4))).congr fun k ↦ by rw [pow_add, pow_add]; ring
    · intro k
      have hk := cexTerm_norm_le_of_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (hlow_mem (N + k) (by omega) z hz)
      simpa [Nat.add_comm k N] using hk
  refine ⟨N, hN4, hlow_mem, fun z hz ↦ ⟨hterm_sum z hz, ?_⟩⟩
  refine hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball (convex_ball z₀ 1).isPreconnected
    (fun k w hw ↦ ?_) (fun k w hw ↦ ?_) hz ?_ hz
  · have hne : w ≠ (4 : ℂ) ^ (N + k + 4) := sub_ne_zero.mp <| norm_pos_iff.mp <|
      lt_of_lt_of_le (by positivity) (hlow_mem (N + k) (by omega) w hw)
    exact cex_hasDerivAt_const_div_sub ((2 : ℂ) ^ (N + k + 4)) ((4 : ℂ) ^ (N + k + 4)) w hne
  · exact cexDerivTerm_norm_le_of_ge (hlow_mem (N + k) (by omega) w hw)
  · exact ((summable_nat_add_iff N).mpr (hterm_sum z hz)).congr fun n ↦ by rw [Nat.add_comm N n]

private lemma cexFun_meromorphic_and_poles :
    MeromorphicOn cexFun Set.univ ∧
    (∀ n : ℕ, (4 : ℂ) ^ (n + 4) ∈ meromorphicPoles cexFun ∧
      poleMultiplicity cexFun ((4 : ℂ) ^ (n + 4)) = 1 ∧
      poleScale cexFun ((4 : ℂ) ^ (n + 4)) = (2 : ℝ) ^ (n + 4)) ∧
    (∀ z : ℂ, (∀ n : ℕ, z ≠ (4 : ℂ) ^ (n + 4)) →
      AnalyticAt ℂ cexFun z ∧ poleMultiplicity cexFun z = 0 ∧
      HasDerivAt cexFun (∑' n : ℕ, cexDerivTerm n z) z) := by
  have hlocal : ∀ z₀ : ℂ, ∃ N : ℕ, 2 * (‖z₀‖ + 1) < (4 : ℝ) ^ (N + 4) ∧
      AnalyticOnNhd ℂ (fun w ↦ ∑' k : ℕ, cexTerm (N + k) w) (Metric.ball z₀ 1) ∧
      (∀ w ∈ Metric.ball z₀ 1,
        cexFun w = (∑ i ∈ Finset.range N, cexTerm i w) + ∑' k : ℕ, cexTerm (N + k) w ∧
        HasDerivAt (fun u ↦ ∑' k : ℕ, cexTerm (N + k) u)
          (∑' k : ℕ, cexDerivTerm (N + k) w) w) := by
    intro z₀
    obtain ⟨N, hN4, _, hball⟩ := cexFun_tail_local z₀
    refine ⟨N, hN4, DifferentiableOn.analyticOnNhd ?_ isOpen_ball, fun w hw ↦ ?_⟩
    · intro w hw
      exact (hball w hw).2.differentiableAt.differentiableWithinAt
    · have hsum_split := ((hball w hw).1.sum_add_tsum_nat_add N).symm
      have htsum_comm : (∑' k : ℕ, cexTerm (k + N) w) = ∑' k : ℕ, cexTerm (N + k) w :=
        tsum_congr fun k ↦ by rw [Nat.add_comm]
      exact ⟨hsum_split.trans (congrArg _ htsum_comm), (hball w hw).2⟩
  have hmer : MeromorphicOn cexFun Set.univ := fun z₀ _ ↦ by
    obtain ⟨N, _, htail_an, hsplit⟩ := hlocal z₀
    have heq : cexFun =ᶠ[𝓝 z₀]
        fun w ↦ (∑ i ∈ Finset.range N, cexTerm i w) + ∑' k : ℕ, cexTerm (N + k) w := by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with w hw
      exact (hsplit w hw).1
    have hfin_mer : MeromorphicAt (fun w ↦ ∑ i ∈ Finset.range N, cexTerm i w) z₀ :=
      MeromorphicAt.fun_sum fun i _ ↦
        (MeromorphicAt.const _ z₀).fun_div ((MeromorphicAt.id z₀).fun_sub (.const _ z₀))
    exact (hfin_mer.add (htail_an z₀ (Metric.mem_ball_self zero_lt_one)).meromorphicAt).congr
      (nhdsWithin_le_nhds heq.symm)
  refine ⟨hmer, ?_, ?_⟩
  · intro k
    set a := (4 : ℂ) ^ (k + 4)
    obtain ⟨N, hN4, htail_an, hsplit⟩ := hlocal a
    have hnorm_a : ‖a‖ = (4 : ℝ) ^ (k + 4) := by simp [a]
    have hk_lt_N : k < N := by
      by_contra hge
      have hle : (4 : ℝ) ^ (N + 4) ≤ (4 : ℝ) ^ (k + 4) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos4 : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 4) := by positivity
      linarith [hnorm_a]
    let rest : ℂ → ℂ := fun w ↦
      (∑ i ∈ (Finset.range N).erase k, cexTerm i w) + ∑' m : ℕ, cexTerm (N + m) w
    have hrest_an : AnalyticAt ℂ rest a := by
      refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun i hi ↦ ?_)
        (htail_an a (Metric.mem_ball_self zero_lt_one))
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hne : a - (4 : ℂ) ^ (i + 4) ≠ 0 := by
        intro h0
        have heq_norm : (4 : ℝ) ^ (k + 4) = (4 : ℝ) ^ (i + 4) := by
          simpa [a] using congrArg norm (sub_eq_zero.mp h0)
        have : k + 4 = i + 4 :=
          (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 4)).injective heq_norm
        omega
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hne
    have heq_a : cexFun =ᶠ[𝓝 a] fun w ↦ (2 : ℂ) ^ (k + 4) / (w - a) + rest w := by
      filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with w hw
      rw [(hsplit w hw).1, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk_lt_N)]
      dsimp [rest, cexTerm, a]
      ring
    have hord : meromorphicOrderAt cexFun a = (-1 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (hmer a (mem_univ a))]
      refine ⟨fun w ↦ (2 : ℂ) ^ (k + 4) + (w - a) * rest w,
        analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hrest_an),
        by simp, ?_⟩
      filter_upwards [nhdsWithin_le_nhds heq_a, self_mem_nhdsWithin] with w hw hne
      have hw_ne : w - a ≠ 0 := sub_ne_zero.mpr hne
      rw [hw]
      simp only [zpow_neg, zpow_one, smul_eq_mul]
      field_simp [hw_ne]
    have hm1 : poleMultiplicity cexFun a = 1 := by
      rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hmer (mem_univ a), hord]
      rfl
    have htrail_lim : Tendsto (fun w : ℂ ↦ (w - a) ^ (1 : ℤ) * cexFun w)
        (𝓝[≠] a) (𝓝 ((2 : ℂ) ^ (k + 4))) := by
      have h1 : Tendsto (fun w : ℂ ↦ (2 : ℂ) ^ (k + 4) + (w - a) * rest w)
          (𝓝[≠] a) (𝓝 ((2 : ℂ) ^ (k + 4))) := by
        have hcont : ContinuousAt (fun w : ℂ ↦ (2 : ℂ) ^ (k + 4) + (w - a) * rest w) a :=
          continuousAt_const.add
            ((continuousAt_id.sub continuousAt_const).mul hrest_an.continuousAt)
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds heq_a, self_mem_nhdsWithin] with w hw hne
      have hw_ne : w - a ≠ 0 := sub_ne_zero.mpr hne
      rw [hw]
      simp only [zpow_one]
      field_simp [hw_ne]
    have htrail : meromorphicTrailingCoeffAt cexFun a = (2 : ℂ) ^ (k + 4) := by
      have h2 := (hmer a (mem_univ a)).tendsto_nhds_meromorphicTrailingCoeffAt
      rw [hord] at h2
      simpa only [neg_neg, smul_eq_mul] using tendsto_nhds_unique h2 htrail_lim
    have ha_pole : a ∈ meromorphicPoles cexFun :=
      mem_meromorphicPoles_iff.mpr (by rw [hm1]; exact one_pos)
    have hps : poleScale cexFun a = (2 : ℝ) ^ (k + 4) := by
      have hpow := poleScale_pow_poleMultiplicity ha_pole
      rw [hm1, pow_one, htrail, Complex.norm_pow, Complex.norm_ofNat] at hpow
      exact hpow
    exact ⟨ha_pole, hm1, hps⟩
  · intro z₀ hz₀
    obtain ⟨N, _, htail_an, hsplit⟩ := hlocal z₀
    have heq : cexFun =ᶠ[𝓝 z₀]
        fun w ↦ (∑ i ∈ Finset.range N, cexTerm i w) + ∑' k : ℕ, cexTerm (N + k) w := by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with w hw
      exact (hsplit w hw).1
    have han_fin : AnalyticAt ℂ (fun w ↦ ∑ i ∈ Finset.range N, cexTerm i w) z₀ :=
      Finset.analyticAt_fun_sum _ fun i _ ↦
        analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (hz₀ i))
    have han : AnalyticAt ℂ cexFun z₀ :=
      (han_fin.add (htail_an z₀ (Metric.mem_ball_self zero_lt_one))).congr heq.symm
    have hsum_deriv : Summable (fun n ↦ cexDerivTerm n z₀) := by
      obtain ⟨N', _, hlow', _⟩ := cexFun_tail_local z₀
      rw [← summable_nat_add_iff N']
      refine Summable.of_norm_bounded (g := fun k ↦ 4 * (1 / 8 : ℝ) ^ (N' + k + 4)) ?_ ?_
      · have hg : Summable (fun k : ℕ ↦ (1 / 8 : ℝ) ^ k) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (hg.mul_left (4 * (1 / 8 : ℝ) ^ (N' + 4))).congr fun k ↦ by
          rw [pow_add, pow_add]; ring
      · intro k
        have hk := cexDerivTerm_norm_le_of_ge
          (hlow' (N' + k) (by omega) z₀ (Metric.mem_ball_self zero_lt_one))
        simpa [Nat.add_comm k N'] using hk
    have hd_sum : HasDerivAt (fun w ↦ ∑ i ∈ Finset.range N, cexTerm i w)
        (∑ i ∈ Finset.range N, cexDerivTerm i z₀) z₀ :=
      HasDerivAt.fun_sum fun i _ ↦
        cex_hasDerivAt_const_div_sub ((2 : ℂ) ^ (i + 4)) ((4 : ℂ) ^ (i + 4)) z₀ (hz₀ i)
    have hd := hd_sum.add (hsplit z₀ (Metric.mem_ball_self zero_lt_one)).2
    have htsum_eq : (∑ i ∈ Finset.range N, cexDerivTerm i z₀) + ∑' k : ℕ, cexDerivTerm (N + k) z₀ =
        ∑' n : ℕ, cexDerivTerm n z₀ := by
      have hcomm : (∑' k : ℕ, cexDerivTerm (N + k) z₀) = ∑' k : ℕ, cexDerivTerm (k + N) z₀ :=
        tsum_congr fun k ↦ by rw [Nat.add_comm]
      rw [hcomm, hsum_deriv.sum_add_tsum_nat_add N]
    rw [htsum_eq] at hd
    exact ⟨han, poleMultiplicity_eq_zero_of_analyticAt han, hd.congr_of_eventuallyEq heq⟩

private lemma cex_dist_other_ge {n m : ℕ} {z : ℂ} (hm : m ≠ n)
    (hz : ‖z - (4 : ℂ) ^ (n + 4)‖ ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (n + 4)) :
    (1 / 2 : ℝ) * (4 : ℝ) ^ (max n m + 4) ≤ ‖z - (4 : ℂ) ^ (m + 4)‖ := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · rw [max_eq_left hlt.le]
    have h4 : (4 : ℝ) ^ (m + 4) ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (n + 4) := by
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : m + 4 + 1 ≤ n + 4)
      rw [pow_succ] at hp; linarith
    have htri := norm_sub_norm_le ((4 : ℂ) ^ (n + 4) - (4 : ℂ) ^ (m + 4))
      ((4 : ℂ) ^ (n + 4) - z)
    have htri0 := norm_sub_norm_le ((4 : ℂ) ^ (n + 4)) ((4 : ℂ) ^ (m + 4))
    have hsq : ((4 : ℂ) ^ (n + 4) - (4 : ℂ) ^ (m + 4)) - ((4 : ℂ) ^ (n + 4) - z) =
        z - (4 : ℂ) ^ (m + 4) := by ring
    rw [hsq, norm_sub_rev (4 ^ (n + 4)) z] at htri
    have hna : ‖(4 : ℂ) ^ (m + 4)‖ = (4 : ℝ) ^ (m + 4) := by norm_num
    have hnb : ‖(4 : ℂ) ^ (n + 4)‖ = (4 : ℝ) ^ (n + 4) := by norm_num
    rw [hna, hnb] at htri0
    linarith
  · rw [max_eq_right hgt.le]
    have h4 : (4 : ℝ) ^ (n + 4) ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (m + 4) := by
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : n + 4 + 1 ≤ m + 4)
      rw [pow_succ] at hp; linarith
    have htri := norm_sub_norm_le ((4 : ℂ) ^ (m + 4) - (4 : ℂ) ^ (n + 4))
      (z - (4 : ℂ) ^ (n + 4))
    have htri0 := norm_sub_norm_le ((4 : ℂ) ^ (m + 4)) ((4 : ℂ) ^ (n + 4))
    have hsq : ((4 : ℂ) ^ (m + 4) - (4 : ℂ) ^ (n + 4)) - (z - (4 : ℂ) ^ (n + 4)) =
        (4 : ℂ) ^ (m + 4) - z := by ring
    rw [hsq, norm_sub_rev ((4 : ℂ) ^ (m + 4)) z] at htri
    have hna : ‖(4 : ℂ) ^ (n + 4)‖ = (4 : ℝ) ^ (n + 4) := by norm_num
    have hnb : ‖(4 : ℂ) ^ (m + 4)‖ = (4 : ℝ) ^ (m + 4) := by norm_num
    rw [hna, hnb] at htri0
    have hpos_m : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 4) := by positivity
    linarith

private lemma finset_sum_pow_two_le (n : ℕ) :
    ∑ m ∈ Finset.range n, (2 : ℝ) ^ (m + 4) ≤ (2 : ℝ) ^ (n + 4) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,
      show (2 : ℝ) ^ (k + 1 + 4) = 2 * (2 : ℝ) ^ (k + 4) by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; ring]
    linarith

private lemma cexFun_norm_le_of_outside_disks {z : ℂ}
    (houtside : ∀ n : ℕ, (2 : ℝ) ^ (n + 4) ≤ ‖z - (4 : ℂ) ^ (n + 4)‖) :
    ‖cexFun z‖ ≤ 3 / 2 := by
  have hsum_half : ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (m + 4) = 1 / 4 := by
    have h0 : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (m + 4)
        = (2 * (1 / 2 : ℝ) ^ 4) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
          rw [← tsum_mul_left]; congr 1; ext m; rw [pow_add]; ring
      _ = 1 / 4 := by rw [h0]; norm_num
  have hgeom_sum : Summable (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (m + 4)) := by
    have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact (hg.mul_left (2 * (1 / 2 : ℝ) ^ 4)).congr fun m ↦ by rw [pow_add]; ring
  by_cases hnear : ∃ n₀ : ℕ, ‖z - (4 : ℂ) ^ (n₀ + 4)‖ < (1 / 4 : ℝ) * (4 : ℝ) ^ (n₀ + 4)
  · obtain ⟨n₀, hn₀⟩ := hnear
    let rTerm : ℕ → ℂ := fun m ↦ if m = n₀ then 0 else cexTerm m z
    have hr_norm : ∀ m : ℕ, ‖rTerm m‖ ≤ 2 * (1 / 2 : ℝ) ^ (m + 4) := fun m ↦ by
      dsimp [rTerm]; split_ifs with hm
      · rw [norm_zero]; positivity
      · have hlow : (1 / 2 : ℝ) * (4 : ℝ) ^ (m + 4) ≤ ‖z - (4 : ℂ) ^ (m + 4)‖ :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.add_le_add_right (le_max_right n₀ m) 4)) (by positivity)).trans
            (cex_dist_other_ge hm hn₀.le)
        simpa using cexTerm_norm_le_of_ge (by norm_num : (0 : ℝ) < 1 / 2) hlow
    have hr_sum : Summable rTerm := Summable.of_norm_bounded hgeom_sum hr_norm
    have hsplit : cexFun z = cexTerm n₀ z + ∑' m : ℕ, rTerm m := by
      have h1 : (fun m ↦ (if m = n₀ then cexTerm n₀ z else 0) + rTerm m) = fun m ↦ cexTerm m z := by
        ext m; dsimp [rTerm]; split_ifs with hm <;> [rw [hm, add_zero]; rw [zero_add]]
      have h0_sum : Summable (fun m : ℕ ↦ if m = n₀ then cexTerm n₀ z else 0) :=
        summable_of_ne_finset_zero (s := {n₀}) fun m hm ↦ by simp [Finset.notMem_singleton.mp hm]
      rw [cexFun, ← h1, h0_sum.tsum_add hr_sum, tsum_ite_eq]
    have h0_le1 : ‖cexTerm n₀ z‖ ≤ 1 := by
      rw [cexTerm, norm_div, Complex.norm_pow, Complex.norm_ofNat]
      exact div_le_one_of_le₀ (houtside n₀) (norm_nonneg _)
    have hr_le : ‖∑' m : ℕ, rTerm m‖ ≤ 1 / 4 :=
      (norm_tsum_le_tsum_norm hr_sum.norm).trans
        ((hr_sum.norm.tsum_le_tsum hr_norm hgeom_sum).trans_eq hsum_half)
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  · push Not at hnear
    have hnorm_all : ∀ m : ℕ, ‖cexTerm m z‖ ≤ 2 * (2 * (1 / 2 : ℝ) ^ (m + 4)) := fun m ↦ by
      have h1 := cexTerm_norm_le_of_ge (by norm_num : (0 : ℝ) < 1 / 4) (hnear m)
      norm_num at h1 ⊢; linarith
    have hsum_2 := hgeom_sum.mul_left 2
    have hcex_sum : Summable (fun m ↦ cexTerm m z) := Summable.of_norm_bounded hsum_2 hnorm_all
    calc ‖cexFun z‖ ≤ ∑' m : ℕ, ‖cexTerm m z‖ := norm_tsum_le_tsum_norm hcex_sum.norm
      _ ≤ ∑' m : ℕ, 2 * (2 * (1 / 2 : ℝ) ^ (m + 4)) :=
          hcex_sum.norm.tsum_le_tsum hnorm_all hsum_2
      _ = 2 * ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (m + 4) := tsum_mul_left
      _ ≤ 3 / 2 := by rw [hsum_half]; norm_num

private lemma cexFun_deriv_ne_zero_in_disk {n : ℕ} {z : ℂ}
    (hz_ball : z ∈ Metric.ball ((4 : ℂ) ^ (n + 4)) ((2 : ℝ) ^ (n + 4)))
    (hz_ne : z ≠ (4 : ℂ) ^ (n + 4)) :
    deriv cexFun z ≠ 0 := by
  have hz_lt2 : ‖z - (4 : ℂ) ^ (n + 4)‖ < (2 : ℝ) ^ (n + 4) := mem_ball_iff_norm.mp hz_ball
  have h2_le_4 : 4 * (2 : ℝ) ^ (n + 4) ≤ (4 : ℝ) ^ (n + 4) := by
    have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := by
      have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (n + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    calc 4 * (2 : ℝ) ^ (n + 4) ≤ (2 : ℝ) ^ (n + 4) * (2 : ℝ) ^ (n + 4) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (4 : ℝ) ^ (n + 4) := by rw [← mul_pow]; norm_num
  have hlow_other : ∀ m ≠ n, (1 / 2 : ℝ) * (4 : ℝ) ^ (max n m + 4) ≤ ‖z - (4 : ℂ) ^ (m + 4)‖ :=
    fun m hm ↦ cex_dist_other_ge hm (by linarith)
  have hz_not_pole : ∀ m : ℕ, z ≠ (4 : ℂ) ^ (m + 4) := fun m heq ↦ by
    rcases eq_or_ne m n with rfl | hm
    · exact hz_ne heq
    · have hp : 0 < ‖z - (4 : ℂ) ^ (m + 4)‖ := lt_of_lt_of_le (by positivity) (hlow_other m hm)
      rw [heq, sub_self, norm_zero] at hp; exact lt_irrefl 0 hp
  have hd_eq := (cexFun_meromorphic_and_poles.2.2 z hz_not_pole).2.2.deriv
  let bnd : ℕ → ℝ := fun m ↦
    if m < n then 4 * (2 : ℝ) ^ (m + 4) / (16 : ℝ) ^ (n + 4)
    else if m = n then 0 else 4 * (1 / 8 : ℝ) ^ (m + 4)
  have hbnd_sum : Summable bnd := by
    have htail : Summable (fun m : ℕ ↦ 4 * (1 / 8 : ℝ) ^ (m + 4)) := by
      have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      exact (hg.mul_left (4 * (1 / 8 : ℝ) ^ 4)).congr fun m ↦ by rw [pow_add]; ring
    refine htail.of_nonneg_of_le (fun m ↦ by dsimp [bnd]; split_ifs <;> positivity) (fun m ↦ ?_)
    dsimp [bnd]; split_ifs with hlt heq
    · have h16_le : (16 : ℝ) ^ (m + 4) ≤ (16 : ℝ) ^ (n + 4) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc 4 * (2 : ℝ) ^ (m + 4) / (16 : ℝ) ^ (n + 4)
          ≤ 4 * (2 : ℝ) ^ (m + 4) / (16 : ℝ) ^ (m + 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h16_le
        _ = 4 * (1 / 8 : ℝ) ^ (m + 4) := by
            rw [show (1 / 8 : ℝ) = 2 / 16 by norm_num, div_pow]; ring
    · positivity
    · exact le_rfl
  let restDeriv : ℕ → ℂ := fun m ↦ if m = n then 0 else cexDerivTerm m z
  have hr_bound : ∀ m : ℕ, ‖restDeriv m‖ ≤ bnd m := fun m ↦ by
    dsimp [restDeriv, bnd]
    by_cases hlt : m < n
    · have hm : m ≠ n := hlt.ne
      simp only [hlt, hm, ↓reduceIte]
      have hlow := hlow_other m hm
      rw [max_eq_left hlt.le] at hlow
      rw [cexDerivTerm, norm_div, norm_neg, Complex.norm_pow, Complex.norm_ofNat, norm_pow]
      have hsq : (1 / 4 : ℝ) * (16 : ℝ) ^ (n + 4) ≤ ‖z - (4 : ℂ) ^ (m + 4)‖ ^ 2 := by
        calc (1 / 4 : ℝ) * (16 : ℝ) ^ (n + 4) = ((1 / 2 : ℝ) * (4 : ℝ) ^ (n + 4)) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (n + 4) 2, pow_mul]; norm_num
          _ ≤ ‖z - (4 : ℂ) ^ (m + 4)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
      calc (2 : ℝ) ^ (m + 4) / ‖z - (4 : ℂ) ^ (m + 4)‖ ^ 2
          ≤ (2 : ℝ) ^ (m + 4) / ((1 / 4 : ℝ) * (16 : ℝ) ^ (n + 4)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        _ = 4 * (2 : ℝ) ^ (m + 4) / (16 : ℝ) ^ (n + 4) := by ring
    · by_cases hm : m = n
      · simp [hm]
      · simp only [hlt, hm, ↓reduceIte]
        have hlow := hlow_other m hm
        rw [max_eq_right (by omega : n ≤ m)] at hlow
        exact cexDerivTerm_norm_le_of_ge hlow
  have hr_sum : Summable restDeriv := Summable.of_norm_bounded hbnd_sum hr_bound
  have hderiv_split : deriv cexFun z = cexDerivTerm n z + ∑' m : ℕ, restDeriv m := by
    have h1 : (fun m ↦ (if m = n then cexDerivTerm n z else 0) + restDeriv m) =
        fun m ↦ cexDerivTerm m z := by
      ext m; dsimp [restDeriv]; split_ifs with hm <;> [rw [hm, add_zero]; rw [zero_add]]
    have h0 : Summable (fun m : ℕ ↦ if m = n then cexDerivTerm n z else 0) :=
      summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by simp [Finset.notMem_singleton.mp hm]
    rw [hd_eq, ← h1, h0.tsum_add hr_sum, tsum_ite_eq]
  have htail_sum : ∑' m : ℕ, bnd m ≤ 8 * (1 / 8 : ℝ) ^ (n + 4) := by
    rw [← hbnd_sum.sum_add_tsum_nat_add (n + 1)]
    have hfin_le : ∑ m ∈ Finset.range (n + 1), bnd m ≤ 4 * (1 / 8 : ℝ) ^ (n + 4) := by
      rw [Finset.sum_range_succ, show bnd n = 0 by simp [bnd], add_zero]
      have heq : ∑ m ∈ Finset.range n, bnd m =
          (4 / (16 : ℝ) ^ (n + 4)) * ∑ m ∈ Finset.range n, (2 : ℝ) ^ (m + 4) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp [bnd, Finset.mem_range.mp hm]; ring
      rw [heq]
      calc (4 / (16 : ℝ) ^ (n + 4)) * ∑ m ∈ Finset.range n, (2 : ℝ) ^ (m + 4)
          ≤ (4 / (16 : ℝ) ^ (n + 4)) * (2 : ℝ) ^ (n + 4) :=
            mul_le_mul_of_nonneg_left (finset_sum_pow_two_le n) (by positivity)
        _ = 4 * (1 / 8 : ℝ) ^ (n + 4) := by
            rw [show (1 / 8 : ℝ) = 2 / 16 by norm_num, div_pow]; ring
    have htail_le : ∑' k : ℕ, bnd (k + (n + 1)) ≤ 4 * (1 / 8 : ℝ) ^ (n + 4) := by
      have h0 : ∑' k : ℕ, (1 / 8 : ℝ) ^ k = 8 / 7 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have heq : ∑' k : ℕ, bnd (k + (n + 1)) = ∑' k : ℕ, 4 * (1 / 8 : ℝ) ^ (k + (n + 1) + 4) := by
        congr 1; ext k; simp [bnd, show ¬ k + (n + 1) < n by omega, show k + (n + 1) ≠ n by omega]
      rw [heq]
      calc ∑' k : ℕ, 4 * (1 / 8 : ℝ) ^ (k + (n + 1) + 4)
          = (4 * (1 / 8 : ℝ) ^ (n + 5)) * ∑' k : ℕ, (1 / 8 : ℝ) ^ k := by
            rw [← tsum_mul_left]; congr 1; ext k
            rw [show k + (n + 1) + 4 = (n + 5) + k by omega, pow_add]; ring
        _ = (4 / 7) * (1 / 8 : ℝ) ^ (n + 4) := by rw [h0, pow_succ]; ring
        _ ≤ 4 * (1 / 8 : ℝ) ^ (n + 4) := by gcongr; norm_num
    linarith
  have hmain_gt : (1 / 2 : ℝ) ^ (n + 4) < ‖cexDerivTerm n z‖ := by
    rw [cexDerivTerm, norm_div, norm_neg, Complex.norm_pow, Complex.norm_ofNat, norm_pow]
    have hsq_pos : 0 < ‖z - (4 : ℂ) ^ (n + 4)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)) 2
    have hsq_lt : ‖z - (4 : ℂ) ^ (n + 4)‖ ^ 2 < ((2 : ℝ) ^ (n + 4)) ^ 2 :=
      pow_lt_pow_left₀ hz_lt2 (norm_nonneg _) (by norm_num)
    have h2ne : (2 : ℝ) ^ (n + 4) ≠ 0 := by positivity
    calc (1 / 2 : ℝ) ^ (n + 4) = (2 : ℝ) ^ (n + 4) / ((2 : ℝ) ^ (n + 4)) ^ 2 := by
          rw [one_div, inv_pow, sq]; field_simp [h2ne]
      _ < (2 : ℝ) ^ (n + 4) / ‖z - (4 : ℂ) ^ (n + 4)‖ ^ 2 :=
          div_lt_div_of_pos_left (by positivity) hsq_pos hsq_lt
  have h8_lt_half : 8 * (1 / 8 : ℝ) ^ (n + 4) < (1 / 2 : ℝ) ^ (n + 4) := by
    have h4pow : (8 : ℝ) < (4 : ℝ) ^ (n + 4) := by
      have : (4 : ℝ) ^ 4 ≤ (4 : ℝ) ^ (n + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
    calc 8 * (1 / 8 : ℝ) ^ (n + 4)
        = (8 / (4 : ℝ) ^ (n + 4)) * (1 / 2 : ℝ) ^ (n + 4) := by
          rw [show (1 / 8 : ℝ) = (1 / 4) * (1 / 2) by norm_num, mul_pow, one_div, inv_pow]; ring
      _ < 1 * (1 / 2 : ℝ) ^ (n + 4) :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr h4pow) (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 4) := one_mul _
  have hr_norm_lt : ‖∑' m : ℕ, restDeriv m‖ < ‖cexDerivTerm n z‖ :=
    (norm_tsum_le_tsum_norm hr_sum.norm).trans_lt
      (((hr_sum.norm.tsum_le_tsum hr_bound hbnd_sum).trans htail_sum).trans_lt
        (h8_lt_half.trans hmain_gt))
  intro hd0
  rw [hderiv_split] at hd0
  have hneg_eq : cexDerivTerm n z = -∑' m : ℕ, restDeriv m := eq_neg_of_add_eq_zero_left hd0
  have : ‖cexDerivTerm n z‖ = ‖∑' m : ℕ, restDeriv m‖ := by rw [hneg_eq, norm_neg]
  linarith

private lemma cexFun_inClassB_and_no_av_infty :
    InClassB cexFun ∧ ¬ IsMeromorphicAsymptoticValue cexFun (∞ : OnePoint ℂ) := by
  have hm := cexFun_meromorphic_and_poles.1
  have hcircle_out : ∀ (k : ℕ) {z : ℂ}, ‖z‖ = 2 * (4 : ℝ) ^ (k + 4) →
      ∀ n : ℕ, (2 : ℝ) ^ (n + 4) ≤ ‖z - (4 : ℂ) ^ (n + 4)‖ := fun k z hz n ↦ by
    have hnorm4 : ‖(4 : ℂ) ^ (n + 4)‖ = (4 : ℝ) ^ (n + 4) := by norm_num
    have h2_le_4 : (2 : ℝ) ^ (n + 4) ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ (n + 4) := by
      have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n + 4)
      calc (2 : ℝ) ^ (n + 4)
          ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (n + 4) * (2 : ℝ) ^ (n + 4)) := by nlinarith
        _ = (1 / 2 : ℝ) * (4 : ℝ) ^ (n + 4) := by rw [← mul_pow]; norm_num
    rcases le_or_gt n k with hnk | hkn
    · have h4_le : (4 : ℝ) ^ (n + 4) ≤ (4 : ℝ) ^ (k + 4) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have htri := norm_sub_norm_le z ((4 : ℂ) ^ (n + 4))
      rw [hz, hnorm4] at htri
      linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (n + 4) by positivity]
    · have h4_le : (4 : ℝ) ^ (k + 4) ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (n + 4) := by
        have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : k + 4 + 1 ≤ n + 4)
        rw [pow_succ] at hp; linarith
      have htri := norm_sub_norm_le ((4 : ℂ) ^ (n + 4)) z
      rw [norm_sub_rev, hz, hnorm4] at htri; linarith
  have hcurve_hits : ∀ (γ : ℝ → ℂ) (hγc : Continuous γ)
      (hγ_inf : Tendsto γ atTop (Bornology.cobounded ℂ))
      (T : ℝ), ∃ t ≥ T, (∀ n : ℕ, γ t ≠ (4 : ℂ) ^ (n + 4)) ∧ ‖cexFun (γ t)‖ ≤ 3 / 2 := by
    intro γ hγc hγ_inf T
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖γ T‖ + 1) (by norm_num : (1 : ℝ) < 4)
    have htarget : ‖γ T‖ ≤ 2 * (4 : ℝ) ^ (k + 4) := by
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : k ≤ k + 4)
      linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (k + 4) by positivity]
    have hivt := intermediate_value_Ici (a := T) (f := fun s : ℝ ↦ ‖γ s‖)
      hγc.norm.continuousOn (tendsto_norm_atTop_iff_cobounded.mpr hγ_inf)
    obtain ⟨t, htT, ht_norm⟩ := hivt (Set.mem_Ici.mpr htarget)
    have hout := hcircle_out k ht_norm
    refine ⟨t, htT, fun n heq ↦ ?_, cexFun_norm_le_of_outside_disks hout⟩
    have h1 := hout n; rw [heq, sub_self, norm_zero] at h1
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (n + 4) by positivity]
  have hsing_bdd : finiteSingularValues cexFun ⊆ Metric.closedBall 0 (3 / 2) := by
    intro w hw
    rw [finiteSingularValues_def, mem_union, mem_meromorphicCriticalValues_iff] at hw
    rw [mem_closedBall_zero_iff]
    rcases hw with ⟨c, hc, rfl⟩ | hw_av
    · rw [mem_meromorphicCriticalPoints_iff] at hc
      rcases hc with ⟨_, hc0, hcd⟩
      have hc_not_pole : ∀ n : ℕ, c ≠ (4 : ℂ) ^ (n + 4) := fun n heq ↦ by
        rw [heq, (cexFun_meromorphic_and_poles.2.1 n).2.1] at hc0; exact one_ne_zero hc0
      have hc_an := (cexFun_meromorphic_and_poles.2.2 c hc_not_pole).1
      have hmev_eq : meroEval cexFun =ᶠ[𝓝 c] cexFun := by
        filter_upwards [hc_an.eventually_analyticAt] with w hw
        exact meroEval_eq_of_analyticAt hm hw
      have hderiv_c : deriv cexFun c = 0 := by rwa [← hmev_eq.deriv_eq]
      have hout : ∀ n : ℕ, (2 : ℝ) ^ (n + 4) ≤ ‖c - (4 : ℂ) ^ (n + 4)‖ := fun n ↦ by
        by_contra hlt
        exact cexFun_deriv_ne_zero_in_disk (mem_ball_iff_norm.mpr (not_le.mp hlt)) (hc_not_pole n)
          hderiv_c
      rw [meroEval_eq_of_analyticAt hm hc_an]; exact cexFun_norm_le_of_outside_disks hout
    · rw [mem_finiteAsymptoticValues_iff_exists_pole_free_curve hm] at hw_av
      obtain ⟨γ, hγc, hγ_inf, _, hγw⟩ := hw_av
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hγw (Metric.ball_mem_nhds w hε))
      obtain ⟨t, htT, ht_np, ht_le⟩ := hcurve_hits γ hγc hγ_inf T
      have ht_an := (cexFun_meromorphic_and_poles.2.2 (γ t) ht_np).1
      have hdist : ‖w - meroEval cexFun (γ t)‖ < ε := by
        simpa [dist_eq_norm, norm_sub_rev] using hT t htT
      rw [meroEval_eq_of_analyticAt hm ht_an] at hdist
      calc ‖w‖ ≤ ‖w - cexFun (γ t)‖ + ‖cexFun (γ t)‖ := by
            simpa using norm_add_le (w - cexFun (γ t)) (cexFun (γ t))
        _ ≤ 3 / 2 + ε := by linarith
  refine ⟨inClassB_iff.mpr ⟨hm, isBounded_closedBall.subset hsing_bdd⟩, ?_⟩
  rw [isMeromorphicAsymptoticValue_iff]
  rintro ⟨_, γ, hγc, hγ_inf, hγ_lim⟩
  have hopen : IsOpen (((↑) '' Metric.closedBall (0 : ℂ) (3 / 2) : Set (OnePoint ℂ))ᶜ) :=
    ((isCompact_closedBall (0 : ℂ) (3 / 2)).image OnePoint.continuous_coe).isClosed.isOpen_compl
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (hγ_lim (hopen.mem_nhds OnePoint.infty_notMem_image_coe))
  obtain ⟨t, htT, ht_np, ht_le⟩ := hcurve_hits γ hγc hγ_inf T
  have ht_an := (cexFun_meromorphic_and_poles.2.2 (γ t) ht_np).1
  apply hT t htT
  dsimp only
  rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt ht_an.continuousAt]
  exact ⟨cexFun (γ t), mem_closedBall_zero_iff.mpr ht_le, rfl⟩

private lemma cexFun_sphere_norm_le (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.sphere ((4 : ℂ) ^ (k + 4)) ((1 / 4 : ℝ) * (4 : ℝ) ^ (k + 4))) :
    (∀ n : ℕ, z ≠ (4 : ℂ) ^ (n + 4)) ∧ ‖cexFun z‖ ≤ 8 * (1 / 2 : ℝ) ^ (k + 4) := by
  let a_k : ℂ := (4 : ℂ) ^ (k + 4)
  let r_k : ℝ := (1 / 4 : ℝ) * (4 : ℝ) ^ (k + 4)
  have hr_k_pos : 0 < r_k := by positivity
  have hzd : ‖z - a_k‖ = r_k := mem_sphere_iff_norm.mp hz
  have hlow_other : ∀ m ≠ k, (1 / 2 : ℝ) * (4 : ℝ) ^ (max k m + 4) ≤ ‖z - (4 : ℂ) ^ (m + 4)‖ :=
    fun m hm ↦ cex_dist_other_ge hm hzd.le
  have hnot_pole : ∀ n : ℕ, z ≠ (4 : ℂ) ^ (n + 4) := fun n heq ↦ by
    rcases eq_or_ne n k with rfl | hn
    · rw [heq, sub_self, norm_zero] at hzd; linarith
    · have hp : 0 < ‖z - (4 : ℂ) ^ (n + 4)‖ := lt_of_lt_of_le (by positivity) (hlow_other n hn)
      rw [heq, sub_self, norm_zero] at hp; exact lt_irrefl 0 hp
  refine ⟨hnot_pole, ?_⟩
  let bnd : ℕ → ℝ := fun m ↦
    if m < k then 2 * (2 : ℝ) ^ (m + 4) / (4 : ℝ) ^ (k + 4)
    else if m = k then 4 * (1 / 2 : ℝ) ^ (k + 4)
    else 2 * (1 / 2 : ℝ) ^ (m + 4)
  have hbnd_sum : Summable bnd := by
    have hg : Summable (fun m : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (m + 4)) := by
      have := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      exact (this.mul_left (4 * (1 / 2 : ℝ) ^ 4)).congr fun m ↦ by rw [pow_add]; ring
    refine hg.of_nonneg_of_le (fun m ↦ by dsimp [bnd]; split_ifs <;> positivity) (fun m ↦ ?_)
    dsimp [bnd]; split_ifs with hlt heq
    · have h4 : (4 : ℝ) ^ (m + 4) ≤ (4 : ℝ) ^ (k + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 2 * (2 : ℝ) ^ (m + 4) / (4 : ℝ) ^ (k + 4)
          ≤ 2 * (2 : ℝ) ^ (m + 4) / (4 : ℝ) ^ (m + 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h4
        _ = 2 * (1 / 2 : ℝ) ^ (m + 4) := by
            rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num, div_pow]; ring
        _ ≤ 4 * (1 / 2 : ℝ) ^ (m + 4) := by gcongr; norm_num
    · subst heq; exact le_rfl
    · gcongr; norm_num
  have hterm_le : ∀ m : ℕ, ‖cexTerm m z‖ ≤ bnd m := fun m ↦ by
    dsimp [bnd]; split_ifs with hlt heq
    · have hlow := hlow_other m (ne_of_lt hlt)
      rw [max_eq_left hlt.le] at hlow
      rw [cexTerm, norm_div, Complex.norm_pow, Complex.norm_ofNat]
      calc (2 : ℝ) ^ (m + 4) / ‖z - (4 : ℂ) ^ (m + 4)‖
          ≤ (2 : ℝ) ^ (m + 4) / ((1 / 2 : ℝ) * (4 : ℝ) ^ (k + 4)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
        _ = 2 * (2 : ℝ) ^ (m + 4) / (4 : ℝ) ^ (k + 4) := by ring
    · subst heq
      simpa using cexTerm_norm_le_of_ge (by norm_num : (0 : ℝ) < 1 / 4) hzd.ge
    · have hlow := hlow_other m heq
      rw [max_eq_right (by omega : k ≤ m)] at hlow
      simpa using cexTerm_norm_le_of_ge (by norm_num : (0 : ℝ) < 1 / 2) hlow
  have hcex_sum : Summable (fun m ↦ cexTerm m z) := Summable.of_norm_bounded hbnd_sum hterm_le
  calc ‖cexFun z‖ ≤ ∑' m : ℕ, ‖cexTerm m z‖ := norm_tsum_le_tsum_norm hcex_sum.norm
    _ ≤ ∑' m : ℕ, bnd m := hcex_sum.norm.tsum_le_tsum hterm_le hbnd_sum
    _ = (∑ m ∈ Finset.range (k + 1), bnd m) + ∑' m : ℕ, bnd (m + (k + 1)) :=
        (hbnd_sum.sum_add_tsum_nat_add (k + 1)).symm
    _ ≤ (2 * (1 / 2 : ℝ) ^ (k + 4) + 4 * (1 / 2 : ℝ) ^ (k + 4)) +
          2 * (1 / 2 : ℝ) ^ (k + 4) := by
        refine add_le_add ?_ ?_
        · rw [Finset.sum_range_succ, show bnd k = 4 * (1 / 2 : ℝ) ^ (k + 4) by simp [bnd]]
          refine add_le_add ?_ le_rfl
          have heq : ∑ m ∈ Finset.range k, bnd m =
              (2 / (4 : ℝ) ^ (k + 4)) * ∑ m ∈ Finset.range k, (2 : ℝ) ^ (m + 4) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
            simp [bnd, Finset.mem_range.mp hm]; ring
          rw [heq]
          calc (2 / (4 : ℝ) ^ (k + 4)) * ∑ m ∈ Finset.range k, (2 : ℝ) ^ (m + 4)
              ≤ (2 / (4 : ℝ) ^ (k + 4)) * (2 : ℝ) ^ (k + 4) :=
                mul_le_mul_of_nonneg_left (finset_sum_pow_two_le k) (by positivity)
            _ = 2 * (1 / 2 : ℝ) ^ (k + 4) := by
                rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num, div_pow]; ring
        · have htail_eq : ∑' m : ℕ, bnd (m + (k + 1)) =
              ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (m + (k + 1) + 4) := by
            congr 1; ext m
            simp [bnd, show ¬ m + (k + 1) < k by omega, show m + (k + 1) ≠ k by omega]
          have h0 : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          rw [htail_eq]
          refine le_of_eq ?_
          calc ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (m + (k + 1) + 4)
              = (2 * (1 / 2 : ℝ) ^ (k + 5)) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
                rw [← tsum_mul_left]
                congr 1; ext m
                rw [show m + (k + 1) + 4 = (k + 5) + m by omega, pow_add]; ring
            _ = 2 * (1 / 2 : ℝ) ^ (k + 4) := by
                rw [h0, show k + 5 = (k + 4) + 1 by rfl, pow_succ]; ring
    _ = 8 * (1 / 2 : ℝ) ^ (k + 4) := by ring

private lemma cexFun_poleTract_subset_ext {k : ℕ} {R : ℝ} (hR : 0 < R)
    (hk_pow : max (8 / R) (2 * R) < (2 : ℝ) ^ (k + 4)) :
    poleTract cexFun ((4 : ℂ) ^ (k + 4)) R ⊆ exteriorDisk R := by
  have ⟨hm, hpoles_spec, hnonpoles⟩ := cexFun_meromorphic_and_poles
  let a_k : ℂ := (4 : ℂ) ^ (k + 4)
  have hak_pole : a_k ∈ meromorphicPoles cexFun := (hpoles_spec k).1
  let r_k : ℝ := (1 / 4 : ℝ) * (4 : ℝ) ^ (k + 4)
  have hr_k_pos : 0 < r_k := by positivity
  have h8_lt_R : 8 * (1 / 2 : ℝ) ^ (k + 4) < R := by
    have hlt := lt_of_le_of_lt (le_max_left (8 / R) (2 * R)) hk_pow
    have hpow_pos : 0 < (2 : ℝ) ^ (k + 4) := by positivity
    rw [div_lt_iff₀ hR] at hlt
    calc 8 * (1 / 2 : ℝ) ^ (k + 4) = 8 / (2 : ℝ) ^ (k + 4) := by
          rw [one_div, inv_pow, div_eq_mul_inv]
      _ < R := (div_lt_iff₀ hpow_pos).mpr (by linarith)
  have hUk_sub_ball : poleTract cexFun a_k R ⊆ Metric.ball a_k r_k := by
    have hsub_union :
        poleTract cexFun a_k R ⊆ Metric.ball a_k r_k ∪ (Metric.closedBall a_k r_k)ᶜ := by
      intro z hz
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have hle_dist : r_k ≤ ‖z - a_k‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hnot.1
      have hdist_le : ‖z - a_k‖ ≤ r_k := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hnot.2
      have hzs : z ∈ Metric.sphere a_k r_k :=
        mem_sphere_iff_norm.mpr (le_antisymm hdist_le hle_dist)
      obtain ⟨hnp, hle8⟩ := cexFun_sphere_norm_le k hzs
      have hzan := (hnonpoles z hnp).1
      have hW := poleTract_subset_meroExteriorPreimage cexFun a_k R hz
      rw [mem_meroExteriorPreimage_iff] at hW
      rcases hW with hp | hnorm
      · exact hp.ne' (hnonpoles z hnp).2.1
      · rw [meroEval_eq_of_analyticAt hm hzan] at hnorm
        linarith
    have hdisj : Disjoint (Metric.ball a_k r_k) (Metric.closedBall a_k r_k)ᶜ :=
      disjoint_compl_right_iff_subset.mpr Metric.ball_subset_closedBall
    exact (isConnected_poleTract hak_pole R).isPreconnected.subset_left_of_subset_union
      isOpen_ball isClosed_closedBall.isOpen_compl hdisj
      hsub_union ⟨a_k, self_mem_poleTract hak_pole R, Metric.mem_ball_self hr_k_pos⟩
  intro w hw
  have hwb := hUk_sub_ball hw
  have htri := norm_sub_norm_le a_k (a_k - w)
  have hna : ‖a_k‖ = (4 : ℝ) ^ (k + 4) := by simp [a_k]
  have hwd : ‖w - a_k‖ < r_k := mem_ball_iff_norm.mp hwb
  have h2_le_4 : (2 : ℝ) ^ (k + 4) ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ (k + 4) := by
    have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k + 4)
    calc (2 : ℝ) ^ (k + 4)
        ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 4) * (2 : ℝ) ^ (k + 4)) := by nlinarith
      _ = (1 / 2 : ℝ) * (4 : ℝ) ^ (k + 4) := by rw [← mul_pow]; norm_num
  have h2R_lt : 2 * R < (2 : ℝ) ^ (k + 4) := lt_of_le_of_lt (le_max_right _ _) hk_pow
  rw [mem_exteriorDisk_iff]
  have hsub_eq : a_k - (a_k - w) = w := by ring
  rw [hsub_eq, norm_sub_rev, hna] at htri
  dsimp [r_k] at hwd
  linarith

/-- **Counterexample to Remark 3.5 (`main.tex:883-898`, `\label{33}`).**
The Mittag-Leffler series `cexFun z = ∑' n : ℕ, 2^(n+4) / (z - 4^(n+4))` satisfies every
standing assumption of Section 3 (`ValueDistribution.IsTranscendental`, `InClassB`,
`¬ IsMeromorphicAsymptoticValue f ∞`, and all poles simple), yet for every threshold `R ≥ 2 * R₀`
(with `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`) there exist poles `a_k, a_j` with
`poleTract f a_k R ⊆ exteriorDisk R` and an inverse branch
`g : poleTract f a_k R → poleTract f a_j R` satisfying `1 / 2 < ‖deriv g a_k‖`. -/
theorem exists_inClassB_remark3_5_offDiagonal_counterexample :
    ∃ f : ℂ → ℂ,
      ValueDistribution.IsTranscendental f ∧
      InClassB f ∧
      ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) ∧
      (∀ a ∈ meromorphicPoles f, poleMultiplicity f a = 1) ∧
      ∀ {R₀ R : ℝ}, 0 < R₀ → closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀ →
        2 * R₀ ≤ R →
        ∃ a_k ∈ meromorphicPoles f, ∃ a_j ∈ meromorphicPoles f,
          poleTract f a_k R ⊆ exteriorDisk R ∧
          ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (poleTract f a_k R) ∧
            MapsTo g (poleTract f a_k R) (poleTract f a_j R) ∧
            (∀ w ∈ poleTract f a_k R, meroEval f (g w) = w) ∧
            1 / 2 < ‖deriv g a_k‖ := by
  have ⟨hm, hpoles_spec, hnonpoles⟩ := cexFun_meromorphic_and_poles
  have hpoles_inf : (meromorphicPoles cexFun).Infinite := by
    have hinj : Function.Injective (fun n : ℕ ↦ (4 : ℂ) ^ (n + 4)) := fun m n hmn ↦ by
      have heq : (4 : ℝ) ^ (m + 4) = (4 : ℝ) ^ (n + 4) := by simpa using congrArg norm hmn
      have := (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 4)).injective heq; omega
    exact Set.infinite_range_of_injective hinj |>.mono fun z hz ↦ by
      obtain ⟨n, rfl⟩ := hz; exact (hpoles_spec n).1
  have htr : ValueDistribution.IsTranscendental cexFun :=
    isTranscendental_of_infinite_meromorphicPoles (fun z ↦ (hm z (mem_univ z))) hpoles_inf
  have ⟨hinB, hno_av⟩ := cexFun_inClassB_and_no_av_infty
  have hsimple : ∀ a ∈ meromorphicPoles cexFun, poleMultiplicity cexFun a = 1 := by
    intro a ha
    by_cases hex : ∃ n : ℕ, a = (4 : ℂ) ^ (n + 4)
    · obtain ⟨n, rfl⟩ := hex; exact (hpoles_spec n).2.1
    · push Not at hex
      have h0 := (hnonpoles a hex).2.1
      have hpos := mem_meromorphicPoles_iff.mp ha
      omega
  refine ⟨cexFun, htr, hinB, hno_av, hsimple, ?_⟩
  intro R₀ R hR₀ hS_cl h2R₀
  have hR_pos : 0 < R := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (8 / R) (2 * R)) (by norm_num : (1 : ℝ) < 2)
  have hk_pow : max (8 / R) (2 * R) < (2 : ℝ) ^ (k + 4) :=
    hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  let a_k : ℂ := (4 : ℂ) ^ (k + 4)
  have hak_pole : a_k ∈ meromorphicPoles cexFun := (hpoles_spec k).1
  have hUk_ext : poleTract cexFun a_k R ⊆ exteriorDisk R :=
    cexFun_poleTract_subset_ext hR_pos hk_pow
  obtain ⟨j, hj⟩ :=
    pow_unbounded_of_one_lt (6 * (4 : ℝ) ^ (2 * (k + 4))) (by norm_num : (1 : ℝ) < 2)
  have hj_pow : 6 * (4 : ℝ) ^ (2 * (k + 4)) < (2 : ℝ) ^ (j + 4) :=
    hj.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  let a_j : ℂ := (4 : ℂ) ^ (j + 4)
  have haj_pole : a_j ∈ meromorphicPoles cexFun := (hpoles_spec j).1
  have hm_j : poleMultiplicity cexFun a_j = 1 := (hpoles_spec j).2.1
  have hps_j : poleScale cexFun a_j = (2 : ℝ) ^ (j + 4) := (hpoles_spec j).2.2
  have hR₀_le_R : R₀ ≤ R := by linarith
  have h2mR₀ : (2 : ℝ) ^ poleMultiplicity cexFun a_j * R₀ ≤ R := by
    rw [hm_j, pow_one]; exact h2R₀
  obtain ⟨branches, hbr, -, -⟩ :=
    exists_poleTract_inverse_branches hinB hR₀ hS_cl haj_pole hR₀_le_R
      (isOpen_poleTract hm a_k R)
      (isSimplyConnected_poleTract hinB hR₀ hS_cl hak_pole hR₀_le_R)
      (fun w hw ↦ mem_exteriorDisk_iff.mp (hUk_ext hw))
  let idx0 : Fin (poleMultiplicity cexFun a_j) := ⟨0, by omega⟩
  have hbr_an := (hbr idx0).1
  have hbr_maps :
      MapsTo (branches idx0) (poleTract cexFun a_k R) (poleTract cexFun a_j R) :=
    (hbr idx0).2.2.1.mono_right sdiff_subset
  have hbr_inv := (hbr idx0).2.2.2
  refine ⟨a_k, hak_pole, a_j, haj_pole, hUk_ext, branches idx0, hbr_an, hbr_maps, hbr_inv, ?_⟩
  have hlow_deriv := (norm_deriv_inverse_branch_bounds hinB hR₀ hS_cl haj_pole h2mR₀
    (isOpen_poleTract hm a_k R) (fun w hw ↦ mem_exteriorDisk_iff.mp (hUk_ext hw))
    hbr_an hbr_maps hbr_inv (self_mem_poleTract hak_pole R)).1
  have hnorm_ak : ‖a_k‖ = (4 : ℝ) ^ (k + 4) := by simp [a_k]
  have hpow_ak :
      ‖a_k‖ ^ (1 + 1 / (poleMultiplicity cexFun a_j : ℝ)) = (4 : ℝ) ^ (2 * (k + 4)) := by
    rw [hm_j, Nat.cast_one, div_one, one_add_one_eq_two, hnorm_ak, Real.rpow_two, ← pow_mul,
      mul_comm]
  rw [hps_j, hpow_ak, hm_j, Nat.cast_one, mul_one] at hlow_deriv
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (2 * (k + 4)) := by positivity
  have hhalf_lt : 1 / 2 < (2 : ℝ) ^ (j + 4) / (12 * (4 : ℝ) ^ (2 * (k + 4))) := by
    calc (1 / 2 : ℝ) = (6 * (4 : ℝ) ^ (2 * (k + 4))) / (12 * (4 : ℝ) ^ (2 * (k + 4))) := by
          field_simp [h4pos.ne']; ring
      _ < (2 : ℝ) ^ (j + 4) / (12 * (4 : ℝ) ^ (2 * (k + 4))) := by
          gcongr
  exact hhalf_lt.trans_le hlow_deriv

end Remark35

end Papers.arxiv_2103_02254

