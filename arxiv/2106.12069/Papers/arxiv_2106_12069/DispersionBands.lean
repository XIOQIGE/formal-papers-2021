/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junaid Majeed Bhat, Gaëtan Cane, Cédric
   Bernardin, Abhishek Dhar, "Heat Transport in an Ordered Harmonic Chain in Presence of a
   Uniform Magnetic Field", arXiv:2106.12069, https://arxiv.org/abs/2106.12069, DOI:
   https://doi.org/10.1007/s10955-021-02848-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12069.Defs
public import PaperLib.Analysis.SpecialFunctions.TrigonometricAveraging
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Infinite-Chain Dispersion Bands, Thermodynamic Transmission, and Heat Current

Infinite-chain phonon dispersion branches `bandFreq`, inverse wavenumber `bandWavenumber`,
thermodynamic limiting transmission `thermoBandTransmission` / `thermoTransmission`, and
thermodynamic heat current `thermoHeatCurrent` for a uniform charged harmonic chain in a
perpendicular magnetic field:

1. **Dispersion branches and spectral gap**: nonnegativity, strict monotonicity on `[0, π]`,
   quadratic dispersion relation, derivatives, symmetric branch identities, spectral gap
   characterization `|e * B| > √(2 * m * k)`, upper-band left endpoint `|e * B| / m` (with a
   concrete witness documenting the missing factor of `2` in the source formula), and inverse
   wavenumber `bandWavenumber`.
2. **Thermodynamic transmission and heat current**: equivalence of `thermoHeatCurrent` with both
   frequency-band integrals and wavenumber `q ∈ (0, π)` integrals for fixed and free boundary
   conditions.
3. **Closed-form evaluations**: exact free-boundary current for arbitrary magnetic field `B` and
   zero-field Rieder–Lebowitz–Lieb closed forms for both boundary conditions.
4. **Low-frequency asymptotics**: all four `ω → 0⁺` power laws (`ω^{3/2}` and `ω^{1/2}` for
   `e * B ≠ 0`, `ω^2` and `ω^0` for `B = 0`), plus a divergence witness for the swapped
   free-boundary scaling claim.
5. **Magnetic-field dependence**: evenness in `B`, strict monotonic decrease in `|B|` when
   `T_R < T_L`, continuity in `B` (including `B → 0`), and `1 / B^2` decay as `|B| → ∞`.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`):
- `\label{sec:size_current}` (`\eqref{eq:defq}`, `\eqref{eq:fund1}`, `\eqref{currth}`,
  `\eqref{currthf}`, Fig. `\ref{spec}`, Fig. `\ref{tau_plts1}`, Fig. `\ref{curmag}`):
  dispersion bands, spectral gap, thermodynamic transmission, heat current, closed forms,
  small-`ω` asymptotics, and magnetic-field monotonicity / `1 / B^2` decay.

## Formalization Notes

- Upper-band left endpoint (`\label{sec:size_current}`, line 583): the source writes
  `[\omega^+(0), \omega^+(\pi)] = [B/(2m), (B + \sqrt{B^2 + 16m})/(2m)]`, whereas
  `2 m \omega^+(0) = B + \sqrt{B^2} = 2 B` gives `\omega^+(0) = B / m`;
  `bandFreq_upper_zero_ne_half` witnesses `\omega^+(0) = 2 ≠ 1` at `m = k = e = 1, B = 2`.
- Swapped small-`ω` exponents (`\label{sec:size_current}`, line 509): the source prose swaps
  "free and open" vs. fixed boundary conditions, claiming `\omega^{3/2}` for free BC and
  `\omega^{1/2}` for open BC (whereas lines 583 and 648 give `\omega^{3/2}` for fixed BC and
  `\omega^{1/2}` for free BC); `tendsto_thermoTransmission_free_div_rpow_three_halves_atTop`
  proves `ω^{-3/2} * \mathcal{T}_\infty^{\mathrm{free}}(ω) → +∞` as `ω → 0⁺`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_12069

/-! ### 1. Infinite-Chain Dispersion Branches and Spectral Gap -/

private lemma cos_lt_one_of_mem_Ioc {q : ℝ} (hq : q ∈ Set.Ioc 0 Real.pi) : Real.cos q < 1 := by
  simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2⟩ hq.1

private lemma radicand_nonneg {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (e B q : ℝ) :
    0 ≤ (e * B) ^ 2 + 8 * m * k * (1 - Real.cos q) := by
  have hcos : 0 ≤ 1 - Real.cos q := sub_nonneg.mpr (Real.cos_le_one q)
  positivity

private lemma radicand_pos_Ioo {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 Real.pi) : 0 < (e * B) ^ 2 + 8 * m * k * (1 - Real.cos q) := by
  have hcos : Real.cos q < 1 := cos_lt_one_of_mem_Ioc ⟨hq.1, hq.2.le⟩
  have h1 : 0 < 8 * m * k * (1 - Real.cos q) := by positivity
  linarith [sq_nonneg (e * B)]

private lemma abs_le_sqrt_radicand {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (e B q : ℝ) :
    |e * B| ≤ Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hcos : 0 ≤ 1 - Real.cos q := sub_nonneg.mpr (Real.cos_le_one q)
  linarith [show 0 ≤ 8 * m * k * (1 - Real.cos q) by positivity]

/-- Both dispersion branches `bandFreq m k e B s q` are nonnegative for `0 < m` and `0 ≤ k`. -/
theorem bandFreq_nonneg {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (e B : ℝ) (s : Bool) (q : ℝ) :
    0 ≤ bandFreq m k e B s q := by
  have hle := abs_le_sqrt_radicand hm.le hk e B q
  cases s with
  | true =>
    rw [bandFreq_true]; exact div_nonneg (by linarith [neg_le_abs (e * B)]) (by positivity)
  | false =>
    rw [bandFreq_false]; exact div_nonneg (by linarith [le_abs_self (e * B)]) (by positivity)

/-- Both dispersion branches `bandFreq m k e B s q` are strictly positive on `(0, π]`. -/
theorem bandFreq_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool) {q : ℝ}
    (hq : q ∈ Set.Ioc 0 Real.pi) : 0 < bandFreq m k e B s q := by
  have hcos : Real.cos q < 1 := cos_lt_one_of_mem_Ioc hq
  have hlt : |e * B| < Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have h1 : 0 < 8 * m * k * (1 - Real.cos q) := by positivity
    linarith
  cases s with
  | true =>
    rw [bandFreq_true]; exact div_pos (by linarith [neg_le_abs (e * B)]) (by positivity)
  | false =>
    rw [bandFreq_false]; exact div_pos (by linarith [le_abs_self (e * B)]) (by positivity)

/-- Continuity of the dispersion branch `bandFreq m k e B s` in `q`. -/
theorem continuous_bandFreq (m k e B : ℝ) (s : Bool) : Continuous (bandFreq m k e B s) := by
  have h : bandFreq m k e B s = fun q ↦ ((if s then (1 : ℝ) else -1) * e * B +
      Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) / (2 * m) := by
    ext q; rw [bandFreq_def]
  rw [h]
  exact (continuous_const.add ((continuous_const.add
    (continuous_const.mul (continuous_const.sub Real.continuous_cos))).sqrt)).div_const _

/-- Quadratic dispersion equation satisfied by both branches `bandFreq m k e B s q`. -/
theorem bandFreq_quadratic {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (e B : ℝ) (s : Bool) (q : ℝ) :
    m * bandFreq m k e B s q ^ 2 - (if s then (1 : ℝ) else -1) * e * B * bandFreq m k e B s q =
      2 * k * (1 - Real.cos q) := by
  have hRsq := Real.sq_sqrt (radicand_nonneg hm.le hk e B q)
  cases s with
  | true =>
    rw [bandFreq_true]; simp only [↓reduceIte]
    calc _ = (Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) ^ 2 - (e * B) ^ 2) /
          (4 * m) := by field_simp [hm.ne']; ring
      _ = _ := by rw [hRsq]; field_simp [hm.ne']; ring
  | false =>
    rw [bandFreq_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    calc _ = (Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) ^ 2 - (e * B) ^ 2) /
          (4 * m) := by field_simp [hm.ne']; ring
      _ = _ := by rw [hRsq]; field_simp [hm.ne']; ring

/-- Cosine formula in terms of frequency along branch `s`. -/
theorem cos_eq_of_bandFreq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool) (q : ℝ) :
    Real.cos q = 1 - (m * bandFreq m k e B s q ^ 2 -
      (if s then (1 : ℝ) else -1) * e * B * bandFreq m k e B s q) / (2 * k) := by
  rw [bandFreq_quadratic hm hk.le e B s q]; field_simp [hk.ne']; ring

/-- Derivative of `bandFreq m k e B s` wherever the square-root radicand is strictly positive. -/
theorem hasDerivAt_bandFreq_of_radicand_pos {m : ℝ} (hm : m ≠ 0) {k e B q : ℝ} (s : Bool)
    (hpos : 0 < (e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) :
    HasDerivAt (bandFreq m k e B s)
      (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) q := by
  have hfun : bandFreq m k e B s = fun t ↦ ((if s then (1 : ℝ) else -1) * e * B +
      Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos t))) / (2 * m) := by
    ext t; rw [bandFreq_def]
  rw [hfun]
  have hcos : HasDerivAt (fun t : ℝ ↦ (e * B) ^ 2 + 8 * m * k * (1 - Real.cos t))
      (8 * m * k * Real.sin q) q :=
    ((hasDerivAt_const q ((e * B) ^ 2)).add
      (((hasDerivAt_const q (1 : ℝ)).sub (Real.hasDerivAt_cos q)).const_mul
        (8 * m * k))).congr_deriv (by ring)
  refine (((hcos.sqrt hpos.ne').const_add _).div_const (2 * m)).congr_deriv ?_
  have hR : Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hm, hR]; ring

/-- Derivative of `bandFreq m k e B s` on `(0, π)`. -/
theorem hasDerivAt_bandFreq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (bandFreq m k e B s)
      (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) q :=
  hasDerivAt_bandFreq_of_radicand_pos hm.ne' s (radicand_pos_Ioo hm hk e B hq)

/-- Derivative of `bandFreq m k e B s` everywhere on `ℝ` when `e * B ≠ 0`. -/
theorem hasDerivAt_bandFreq_of_ne_zero {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) {e B : ℝ}
    (hB : e * B ≠ 0) (s : Bool) (q : ℝ) :
    HasDerivAt (bandFreq m k e B s)
      (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) q :=
  hasDerivAt_bandFreq_of_radicand_pos hm.ne' s <| by
    have hcos : 0 ≤ 8 * m * k * (1 - Real.cos q) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one q))
    linarith [sq_pos_of_ne_zero hB]

/-- Each dispersion branch `bandFreq m k e B s` is strictly increasing on `[0, π]`. -/
theorem strictMonoOn_bandFreq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool) :
    StrictMonoOn (bandFreq m k e B s) (Set.Icc 0 Real.pi) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hcos : Real.cos q₂ < Real.cos q₁ := Real.strictAntiOn_cos hq₁ hq₂ hlt
  have hrad_lt : (e * B) ^ 2 + 8 * m * k * (1 - Real.cos q₁) <
      (e * B) ^ 2 + 8 * m * k * (1 - Real.cos q₂) := by
    have hpos : 0 < 8 * m * k * (Real.cos q₁ - Real.cos q₂) :=
      mul_pos (by positivity) (sub_pos.mpr hcos)
    linarith
  have hsqrt_lt : Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q₁)) <
      Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q₂)) :=
    Real.sqrt_lt_sqrt (radicand_nonneg hm.le hk.le e B q₁) hrad_lt
  cases s <;> simp only [bandFreq_true, bandFreq_false] <;>
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Negating `B` swaps the two dispersion branches `true ↔ false`. -/
theorem bandFreq_swap_neg_B (m k e B : ℝ) (s : Bool) (q : ℝ) :
    bandFreq m k e (-B) s q = bandFreq m k e B (!s) q := by
  cases s <;> simp [bandFreq_true, bandFreq_false]

/-- Sum identity across the two dispersion branches. -/
theorem bandFreq_add (m k e B q : ℝ) :
    bandFreq m k e B true q + bandFreq m k e B false q =
      Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) / m := by
  rw [bandFreq_true, bandFreq_false, ← add_div]
  rw [show e * B + Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) +
      (-e * B + Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) =
      2 * Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- Product identity across the two dispersion branches (`0 < m`, `0 ≤ k`). -/
theorem bandFreq_mul {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (e B q : ℝ) :
    bandFreq m k e B true q * bandFreq m k e B false q = 2 * k * (1 - Real.cos q) / m := by
  rw [bandFreq_true, bandFreq_false]
  set R : ℝ := Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))
  have hRsq : R ^ 2 = (e * B) ^ 2 + 8 * m * k * (1 - Real.cos q) :=
    Real.sq_sqrt (radicand_nonneg hm.le hk e B q)
  rw [show (e * B + R) / (2 * m) * ((-e * B + R) / (2 * m)) =
      (R ^ 2 - (e * B) ^ 2) / (4 * m ^ 2) by field_simp [hm.ne']; ring, hRsq]
  field_simp [hm.ne']; ring

/-- Value of `bandFreq m k e B s 0`. -/
theorem bandFreq_zero (m k e B : ℝ) (s : Bool) :
    bandFreq m k e B s 0 = ((if s then (1 : ℝ) else -1) * e * B + |e * B|) / (2 * m) := by
  rw [bandFreq_def]; simp [Real.cos_zero, Real.sqrt_sq_eq_abs]

/-- Left endpoints of the two bands when `0 ≤ e * B`. -/
theorem bandFreq_zero_of_nonneg (m k : ℝ) {e B : ℝ} (hB : 0 ≤ e * B) :
    bandFreq m k e B false 0 = 0 ∧ bandFreq m k e B true 0 = e * B / m := by
  rw [bandFreq_zero m k e B false, bandFreq_zero m k e B true, abs_of_nonneg hB]
  exact ⟨by simp, by simp; ring⟩

/-- Left endpoints of the two bands when `e * B ≤ 0`. -/
theorem bandFreq_zero_of_nonpos (m k : ℝ) {e B : ℝ} (hB : e * B ≤ 0) :
    bandFreq m k e B true 0 = 0 ∧ bandFreq m k e B false 0 = -(e * B) / m := by
  rw [bandFreq_zero m k e B true, bandFreq_zero m k e B false, abs_of_nonpos hB]
  exact ⟨by simp, by simp; ring⟩

/-- Right endpoint of `bandFreq m k e B s` at `q = π`. -/
theorem bandFreq_pi (m k e B : ℝ) (s : Bool) :
    bandFreq m k e B s Real.pi =
      ((if s then (1 : ℝ) else -1) * e * B + Real.sqrt ((e * B) ^ 2 + 16 * m * k)) /
        (2 * m) := by
  rw [bandFreq_def, Real.cos_pi]; ring_nf

/-- Witness at `m = k = e = 1` and `B = 2` that `\omega^+(0) = 2`, whereas `B / (2 * m) = 1`. -/
theorem bandFreq_upper_zero_ne_half :
    bandFreq 1 1 1 2 true 0 = 2 ∧ bandFreq 1 1 1 2 true 0 ≠ (2 : ℝ) / (2 * 1) := by
  have h := (bandFreq_zero_of_nonneg 1 1 (by norm_num : (0 : ℝ) ≤ 1 * 2)).2
  rw [h]; norm_num

private lemma disjoint_band_Icc_iff_of_nonneg {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {e B : ℝ}
    (hB : 0 ≤ e * B) :
    Disjoint (Set.Icc (bandFreq m k e B false 0) (bandFreq m k e B false Real.pi))
        (Set.Icc (bandFreq m k e B true 0) (bandFreq m k e B true Real.pi)) ↔
      Real.sqrt (2 * m * k) < e * B := by
  have ht_lt := strictMonoOn_bandFreq hm hk e B true ⟨le_rfl, Real.pi_pos.le⟩
    ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
  have h0 := bandFreq_zero_of_nonneg m k hB
  have hdisj : Disjoint (Set.Icc (bandFreq m k e B false 0) (bandFreq m k e B false Real.pi))
      (Set.Icc (bandFreq m k e B true 0) (bandFreq m k e B true Real.pi)) ↔
      bandFreq m k e B false Real.pi < bandFreq m k e B true 0 := by
    refine ⟨fun h ↦ ?_, fun _ ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]⟩
    by_contra hnot; push Not at hnot
    exact Set.disjoint_left.mp h ⟨by rw [h0.1, h0.2]; exact div_nonneg hB hm.le, hnot⟩
      ⟨le_rfl, ht_lt.le⟩
  rw [hdisj, h0.2, bandFreq_pi]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (-1 * e * B + Real.sqrt ((e * B) ^ 2 + 16 * m * k)) / (2 * m) < e * B / m ↔
      Real.sqrt ((e * B) ^ 2 + 16 * m * k) < 3 * (e * B) by
    rw [show e * B / m = 2 * (e * B) / (2 * m) by field_simp [hm.ne'],
      div_lt_div_iff_of_pos_right (by positivity)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  refine ⟨fun hsqrt ↦ ?_, fun hgt ↦ ?_⟩
  · have hBpos : 0 < e * B := by
      have : 0 < Real.sqrt ((e * B) ^ 2 + 16 * m * k) := Real.sqrt_pos.mpr (by positivity)
      linarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * (e * B))] at hsqrt
    have hsq := (Real.sqrt_lt_sqrt_iff (by positivity)).mp hsqrt
    exact (Real.sqrt_lt' hBpos).mpr (by linarith)
  · have hBpos : 0 < e * B := lt_of_le_of_lt (Real.sqrt_nonneg _) hgt
    have hsq := (Real.sqrt_lt' hBpos).mp hgt
    rw [Real.sqrt_lt' (by positivity)]; linarith

/-- Spectral gap characterization: the two bulk frequency bands `[ω⁻(0), ω⁻(π)]` and
`[ω⁺(0), ω⁺(π)]` are disjoint if and only if `√(2 * m * k) < |e * B|`. -/
theorem disjoint_band_Icc_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) :
    Disjoint (Set.Icc (bandFreq m k e B false 0) (bandFreq m k e B false Real.pi))
        (Set.Icc (bandFreq m k e B true 0) (bandFreq m k e B true Real.pi)) ↔
      Real.sqrt (2 * m * k) < |e * B| := by
  rcases le_or_gt 0 (e * B) with hB | hB
  · rw [abs_of_nonneg hB]; exact disjoint_band_Icc_iff_of_nonneg hm hk hB
  · have hswap : Disjoint (Set.Icc (bandFreq m k e B false 0) (bandFreq m k e B false Real.pi))
          (Set.Icc (bandFreq m k e B true 0) (bandFreq m k e B true Real.pi)) ↔
        Disjoint (Set.Icc (bandFreq m k e (-B) false 0) (bandFreq m k e (-B) false Real.pi))
          (Set.Icc (bandFreq m k e (-B) true 0) (bandFreq m k e (-B) true Real.pi)) := by
      simp only [bandFreq_swap_neg_B, Bool.not_false, Bool.not_true]; exact disjoint_comm
    rw [hswap, disjoint_band_Icc_iff_of_nonneg hm hk (by nlinarith), abs_of_neg hB, mul_neg]

/-- Complementary spectral-overlap characterization: the two bulk frequency bands overlap iff
`|e * B| ≤ √(2 * m * k)`. -/
theorem nonempty_inter_band_Icc_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) :
    (Set.Icc (bandFreq m k e B false 0) (bandFreq m k e B false Real.pi) ∩
        Set.Icc (bandFreq m k e B true 0) (bandFreq m k e B true Real.pi)).Nonempty ↔
      |e * B| ≤ Real.sqrt (2 * m * k) := by
  rw [← Set.not_disjoint_iff_nonempty_inter, disjoint_band_Icc_iff hm hk e B, not_lt]

/-- Inverse wavenumber `q^s(ω)` on dispersion branch `s`. -/
noncomputable def bandWavenumber (m k e B : ℝ) (s : Bool) (ω : ℝ) : ℝ :=
  Real.arccos (1 - (m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω) / (2 * k))

theorem bandWavenumber_def (m k e B : ℝ) (s : Bool) (ω : ℝ) :
    bandWavenumber m k e B s ω =
      Real.arccos (1 - (m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * B * ω) / (2 * k)) := by
  rfl

@[simp, grind =] theorem bandWavenumber_true (m k e B ω : ℝ) :
    bandWavenumber m k e B true ω = Real.arccos (1 - (m * ω ^ 2 - e * B * ω) / (2 * k)) := by
  rw [bandWavenumber_def]; simp

@[simp, grind =] theorem bandWavenumber_false (m k e B ω : ℝ) :
    bandWavenumber m k e B false ω = Real.arccos (1 - (m * ω ^ 2 + e * B * ω) / (2 * k)) := by
  rw [bandWavenumber_def]; simp

/-- Negating `B` swaps the inverse wavenumber branches `true ↔ false`. -/
theorem bandWavenumber_swap_neg_B (m k e B : ℝ) (s : Bool) (ω : ℝ) :
    bandWavenumber m k e (-B) s ω = bandWavenumber m k e B (!s) ω := by
  cases s <;> simp [mul_neg]; ring_nf

/-- `bandWavenumber m k e B s ω` always lies in `[0, π]`. -/
theorem bandWavenumber_mem_Icc (m k e B : ℝ) (s : Bool) (ω : ℝ) :
    bandWavenumber m k e B s ω ∈ Set.Icc 0 Real.pi := by
  rw [bandWavenumber_def]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Left inverse property `bandWavenumber (bandFreq q) = q` on `[0, π]`. -/
theorem bandWavenumber_bandFreq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool)
    {q : ℝ} (hq : q ∈ Set.Icc 0 Real.pi) :
    bandWavenumber m k e B s (bandFreq m k e B s q) = q := by
  rw [bandWavenumber_def, ← cos_eq_of_bandFreq hm hk e B s q, Real.arccos_cos hq.1 hq.2]

/-- Right inverse property `bandFreq (bandWavenumber ω) = ω` on `[ω^s(0), ω^s(π)]`. -/
theorem bandFreq_bandWavenumber {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool)
    {ω : ℝ} (hω : ω ∈ Set.Icc (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    bandFreq m k e B s (bandWavenumber m k e B s ω) = ω := by
  obtain ⟨q, hq, hfeq⟩ := intermediate_value_Icc Real.pi_pos.le
    (continuous_bandFreq m k e B s).continuousOn hω
  rw [← hfeq, bandWavenumber_bandFreq hm hk e B s hq]

/-- For interior band frequencies `ω ∈ (ω^s(0), ω^s(π))`,
`bandWavenumber m k e B s ω ∈ (0, π)`. -/
theorem bandWavenumber_mem_Ioo {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    bandWavenumber m k e B s ω ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨q, hq, hfeq⟩ := intermediate_value_Icc Real.pi_pos.le
    (continuous_bandFreq m k e B s).continuousOn ⟨hω.1.le, hω.2.le⟩
  have hq0 : 0 < q := lt_of_le_of_ne hq.1 fun heq ↦ by rw [← heq] at hfeq; exact hω.1.ne hfeq
  have hqpi : q < Real.pi := lt_of_le_of_ne hq.2 fun heq ↦ by
    rw [heq] at hfeq; exact hω.2.ne hfeq.symm
  rw [← hfeq, bandWavenumber_bandFreq hm hk e B s hq]; exact ⟨hq0, hqpi⟩

/-- Sine of the inverse wavenumber along branch `s` equals `sin q` for `q ∈ [0, π]`. -/
theorem sin_bandWavenumber_bandFreq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool)
    {q : ℝ} (hq : q ∈ Set.Icc 0 Real.pi) :
    Real.sin (bandWavenumber m k e B s (bandFreq m k e B s q)) = Real.sin q := by
  rw [bandWavenumber_bandFreq hm hk e B s hq]

/-- Square-root formula for `sin (bandWavenumber m k e B s ω)` via `Real.sin_arccos`. -/
theorem sin_bandWavenumber_eq_sqrt (m k e B : ℝ) (s : Bool) (ω : ℝ) :
    Real.sin (bandWavenumber m k e B s ω) = Real.sqrt (1 - (1 - (m * ω ^ 2 -
      (if s then (1 : ℝ) else -1) * e * B * ω) / (2 * k)) ^ 2) := by
  rw [bandWavenumber_def, Real.sin_arccos]

/-- Positivity of `sin (bandWavenumber m k e B s ω)` for interior band frequencies. -/
theorem sin_bandWavenumber_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    0 < Real.sin (bandWavenumber m k e B s ω) :=
  Real.sin_pos_of_pos_of_lt_pi (bandWavenumber_mem_Ioo hm hk e B s hω).1
    (bandWavenumber_mem_Ioo hm hk e B s hω).2

/-- Continuity of `bandWavenumber m k e B s` in `ω`. -/
theorem continuous_bandWavenumber (m k e B : ℝ) (s : Bool) :
    Continuous (bandWavenumber m k e B s) := by
  have h : bandWavenumber m k e B s = fun ω ↦ Real.arccos (1 - (m * ω ^ 2 -
      (if s then (1 : ℝ) else -1) * e * B * ω) / (2 * k)) := by
    ext ω; rw [bandWavenumber_def]
  rw [h]
  exact Real.continuous_arccos.comp (continuous_const.sub (((continuous_const.mul
    (continuous_pow 2)).sub (continuous_const.mul continuous_id)).div_const _))

/-! ### 2. Thermodynamic Transmission and Heat Current -/

/-- Single-band positive-frequency thermodynamic transmission contribution
`\mathcal{T}_\infty^s(ω)` supported on the open frequency band `(ω^s(0), ω^s(π))`. -/
noncomputable def thermoBandTransmission (m k e γ B : ℝ) (bc : ChainBoundary) (s : Bool)
    (ω : ℝ) : ℝ :=
  if ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) then
    match bc with
    | .fixed => (γ / (2 * Real.pi)) *
        (k * ω * Real.sin (bandWavenumber m k e B s ω) / (k ^ 2 + γ ^ 2 * ω ^ 2))
    | .free => (γ / (2 * Real.pi)) *
        (Real.sin (bandWavenumber m k e B s ω) /
          (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * ω))
  else 0

theorem thermoBandTransmission_def (m k e γ B : ℝ) (bc : ChainBoundary) (s : Bool) (ω : ℝ) :
    thermoBandTransmission m k e γ B bc s ω =
      if ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) then
        match bc with
        | .fixed => (γ / (2 * Real.pi)) *
            (k * ω * Real.sin (bandWavenumber m k e B s ω) / (k ^ 2 + γ ^ 2 * ω ^ 2))
        | .free => (γ / (2 * Real.pi)) *
            (Real.sin (bandWavenumber m k e B s ω) /
              (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * ω))
      else 0 := by rfl

theorem thermoBandTransmission_of_notMem {m k e γ B : ℝ} {bc : ChainBoundary} {s : Bool} {ω : ℝ}
    (hω : ω ∉ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    thermoBandTransmission m k e γ B bc s ω = 0 := by
  rw [thermoBandTransmission_def, ite_eq_right_iff.mpr fun h ↦ absurd h hω]

theorem thermoBandTransmission_fixed_of_mem {m k e γ B : ℝ} {s : Bool} {ω : ℝ}
    (hω : ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    thermoBandTransmission m k e γ B .fixed s ω = (γ / (2 * Real.pi)) *
      (k * ω * Real.sin (bandWavenumber m k e B s ω) / (k ^ 2 + γ ^ 2 * ω ^ 2)) := by
  rw [thermoBandTransmission_def, ite_eq_left_iff.mpr fun h ↦ absurd hω h]

theorem thermoBandTransmission_free_of_mem {m k e γ B : ℝ} {s : Bool} {ω : ℝ}
    (hω : ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)) :
    thermoBandTransmission m k e γ B .free s ω = (γ / (2 * Real.pi)) *
      (Real.sin (bandWavenumber m k e B s ω) /
        (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * ω)) := by
  rw [thermoBandTransmission_def, ite_eq_left_iff.mpr fun h ↦ absurd hω h]

@[simp, grind =] theorem thermoBandTransmission_zero_gamma (m k e B : ℝ) (bc : ChainBoundary)
    (s : Bool) (ω : ℝ) : thermoBandTransmission m k e 0 B bc s ω = 0 := by
  rw [thermoBandTransmission_def]
  by_cases hω : ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h]; cases bc <;> simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω]

theorem thermoBandTransmission_swap_neg_B (m k e γ B : ℝ) (bc : ChainBoundary) (s : Bool)
    (ω : ℝ) : thermoBandTransmission m k e γ (-B) bc s ω =
      thermoBandTransmission m k e γ B bc (!s) ω := by
  rw [thermoBandTransmission_def, thermoBandTransmission_def]
  simp only [bandFreq_swap_neg_B, bandWavenumber_swap_neg_B]
  cases bc <;> cases s <;> simp [mul_neg]

private lemma mass_bandFreq_sub {m : ℝ} (hm : 0 < m) (k e B : ℝ) (s : Bool) (q : ℝ) :
    m * bandFreq m k e B s q - (if s then (1 : ℝ) else -1) * e * B =
      (Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) -
        (if s then (1 : ℝ) else -1) * e * B) / 2 := by
  cases s <;> simp only [bandFreq_true, bandFreq_false, ↓reduceIte, Bool.false_eq_true] <;>
    (field_simp [hm.ne']; ring)

private lemma freeDenom_pos_of_mem_Ioo {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {γ : ℝ} (_hγ : 0 ≤ γ)
    (e B : ℝ) (s : Bool) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) :
    0 < -(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * bandFreq m k e B s q := by
  have hcos : Real.cos q < 1 := cos_lt_one_of_mem_Ioc ⟨hq.1, hq.2.le⟩
  have hlt : |e * B| < Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have h1 : 0 < 8 * m * k * (1 - Real.cos q) := by positivity
    linarith
  have hωpos : 0 < bandFreq m k e B s q := bandFreq_pos hm hk e B s ⟨hq.1, hq.2.le⟩
  have hm_sub : 0 < m * bandFreq m k e B s q - (if s then (1 : ℝ) else -1) * e * B := by
    rw [mass_bandFreq_sub hm]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      linarith [le_abs_self (e * B), neg_le_abs (e * B)]
  have hγterm : 0 ≤ (γ ^ 2 / k) * bandFreq m k e B s q := by positivity
  linarith

private lemma freeDenom_pos_of_ne_zero {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    {e B : ℝ} (hB : e * B ≠ 0) (s : Bool) (q : ℝ) :
    0 < -(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * bandFreq m k e B s q := by
  have hle := abs_le_sqrt_radicand hm.le hk.le e B q
  have hωnn : 0 ≤ bandFreq m k e B s q := bandFreq_nonneg hm hk.le e B s q
  have hm_nn : 0 ≤ m * bandFreq m k e B s q - (if s then (1 : ℝ) else -1) * e * B := by
    rw [mass_bandFreq_sub hm]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      linarith [le_abs_self (e * B), neg_le_abs (e * B)]
  rcases hm_nn.eq_or_lt with heq1 | hlt1
  · have hωpos : 0 < bandFreq m k e B s q := lt_of_le_of_ne hωnn fun h0 ↦ by
      rw [← h0, mul_zero, zero_sub] at heq1
      exact hB (by cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at heq1 <;> linarith)
    have h2 : 0 < (γ ^ 2 / k) * bandFreq m k e B s q := by positivity
    linarith
  · have h2 : 0 ≤ (γ ^ 2 / k) * bandFreq m k e B s q := by positivity
    linarith

/-- Nonnegativity of `thermoBandTransmission` for `0 < m`, `0 < k`, and `0 ≤ γ`. -/
theorem thermoBandTransmission_nonneg {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e B : ℝ) (bc : ChainBoundary) (s : Bool) (ω : ℝ) :
    0 ≤ thermoBandTransmission m k e γ B bc s ω := by
  by_cases hω : ω ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi)
  · have hsin : 0 ≤ Real.sin (bandWavenumber m k e B s ω) :=
      (sin_bandWavenumber_pos hm hk e B s hω).le
    have hωpos : 0 < ω := (bandFreq_nonneg hm hk.le e B s 0).trans_lt hω.1
    cases bc with
    | fixed => rw [thermoBandTransmission_fixed_of_mem hω]; positivity
    | free =>
      rw [thermoBandTransmission_free_of_mem hω]
      obtain ⟨q, hq, hfeq⟩ := intermediate_value_Icc Real.pi_pos.le
        (continuous_bandFreq m k e B s).continuousOn ⟨hω.1.le, hω.2.le⟩
      have hq0 : 0 < q := lt_of_le_of_ne hq.1 fun heq ↦ by rw [← heq] at hfeq; exact hω.1.ne hfeq
      have hqpi : q < Real.pi := lt_of_le_of_ne hq.2 fun heq ↦ by
        rw [heq] at hfeq; exact hω.2.ne hfeq.symm
      have hden := freeDenom_pos_of_mem_Ioo hm hk hγ e B s ⟨hq0, hqpi⟩
      rw [hfeq] at hden
      exact mul_nonneg (by positivity) (div_nonneg hsin hden.le)
  · rw [thermoBandTransmission_of_notMem hω]

/-- Total thermodynamic transmission `\mathcal{T}_\infty(ω)` summed over both bands and extended
evenly to negative frequencies. -/
noncomputable def thermoTransmission (m k e γ B : ℝ) (bc : ChainBoundary) (ω : ℝ) : ℝ :=
  thermoBandTransmission m k e γ B bc true |ω| +
    thermoBandTransmission m k e γ B bc false |ω|

theorem thermoTransmission_def (m k e γ B : ℝ) (bc : ChainBoundary) (ω : ℝ) :
    thermoTransmission m k e γ B bc ω = thermoBandTransmission m k e γ B bc true |ω| +
      thermoBandTransmission m k e γ B bc false |ω| := by rfl

@[simp, grind =] theorem thermoTransmission_neg (m k e γ B : ℝ) (bc : ChainBoundary) (ω : ℝ) :
    thermoTransmission m k e γ B bc (-ω) = thermoTransmission m k e γ B bc ω := by
  simp [thermoTransmission_def]

@[simp, grind =] theorem thermoTransmission_abs (m k e γ B : ℝ) (bc : ChainBoundary) (ω : ℝ) :
    thermoTransmission m k e γ B bc |ω| = thermoTransmission m k e γ B bc ω := by
  simp [thermoTransmission_def]

@[simp, grind =] theorem thermoTransmission_zero_gamma (m k e B : ℝ) (bc : ChainBoundary)
    (ω : ℝ) : thermoTransmission m k e 0 B bc ω = 0 := by simp [thermoTransmission_def]

theorem thermoTransmission_neg_B (m k e γ B : ℝ) (bc : ChainBoundary) (ω : ℝ) :
    thermoTransmission m k e γ (-B) bc ω = thermoTransmission m k e γ B bc ω := by
  simp only [thermoTransmission_def, thermoBandTransmission_swap_neg_B, Bool.not_true,
    Bool.not_false, add_comm]

theorem thermoTransmission_nonneg {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e B : ℝ) (bc : ChainBoundary) (ω : ℝ) : 0 ≤ thermoTransmission m k e γ B bc ω := by
  rw [thermoTransmission_def]
  exact add_nonneg (thermoBandTransmission_nonneg hm hk hγ e B bc true _)
    (thermoBandTransmission_nonneg hm hk hγ e B bc false _)

/-- Infinite-chain Landauer thermodynamic heat current `J_\infty`. -/
noncomputable def thermoHeatCurrent (m k e γ B : ℝ) (bc : ChainBoundary) (T_L T_R : ℝ) : ℝ :=
  (T_L - T_R) * ∫ ω : ℝ, thermoTransmission m k e γ B bc ω

theorem thermoHeatCurrent_def (m k e γ B : ℝ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ B bc T_L T_R =
      (T_L - T_R) * ∫ ω : ℝ, thermoTransmission m k e γ B bc ω := by rfl

@[simp, grind =] theorem thermoHeatCurrent_self (m k e γ B : ℝ) (bc : ChainBoundary) (T : ℝ) :
    thermoHeatCurrent m k e γ B bc T T = 0 := by rw [thermoHeatCurrent_def, sub_self, zero_mul]

@[simp, grind =] theorem thermoHeatCurrent_zero_gamma (m k e B : ℝ) (bc : ChainBoundary)
    (T_L T_R : ℝ) : thermoHeatCurrent m k e 0 B bc T_L T_R = 0 := by
  rw [thermoHeatCurrent_def]; simp

theorem thermoHeatCurrent_neg_B (m k e γ B : ℝ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ (-B) bc T_L T_R = thermoHeatCurrent m k e γ B bc T_L T_R := by
  rw [thermoHeatCurrent_def, thermoHeatCurrent_def]; simp_rw [thermoTransmission_neg_B]

private lemma bandFreq_deriv_nonneg_uIoo {k : ℝ} (hk : 0 < k) (m e B : ℝ) {q : ℝ}
    (hq : q ∈ Set.uIoo (0 : ℝ) Real.pi) :
    0 ≤ 2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) := by
  have hq' : q ∈ Set.Ioo 0 Real.pi := by simpa [Real.pi_pos.le] using hq
  exact div_nonneg (mul_nonneg (by positivity)
    (Real.sin_pos_of_pos_of_lt_pi hq'.1 hq'.2).le) (Real.sqrt_nonneg _)

private lemma bandFreq_integral_comp_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ) (s : Bool)
    (g : ℝ → ℝ) :
    ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi), g ω =
      ∫ q in (0 : ℝ)..Real.pi, g (bandFreq m k e B s q) *
        (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) :=
  (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := Real.pi)
    (f := bandFreq m k e B s)
    (f' := fun q ↦ 2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)))
    (g := g) (continuous_bandFreq m k e B s).continuousOn
    (fun _ hq ↦ hasDerivAt_bandFreq hm hk e B s (by simpa [Real.pi_pos.le] using hq))
    (fun _ hq ↦ bandFreq_deriv_nonneg_uIoo hk m e B hq)).symm

/-- Change of variables `ω = bandFreq m k e B s q` for the single-band transmission integral. -/
theorem thermoBandTransmission_integral_eq_q_integral {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (e γ B : ℝ) (bc : ChainBoundary) (s : Bool) :
    ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
        thermoBandTransmission m k e γ B bc s ω =
      ∫ q in (0 : ℝ)..Real.pi,
        thermoBandTransmission m k e γ B bc s (bandFreq m k e B s q) *
          (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) :=
  bandFreq_integral_comp_eq hm hk e B s (thermoBandTransmission m k e γ B bc s)

private lemma thermoBandTransmission_q_mem {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (e B : ℝ)
    (s : Bool) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) :
    bandFreq m k e B s q ∈ Set.Ioo (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) :=
  ⟨strictMonoOn_bandFreq hm hk e B s ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1,
    strictMonoOn_bandFreq hm hk e B s ⟨hq.1.le, hq.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hq.2⟩

private lemma thermoBandTransmission_q_fixed_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (e γ B : ℝ) (s : Bool) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) :
    thermoBandTransmission m k e γ B .fixed s (bandFreq m k e B s q) *
        (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) =
      (γ * k ^ 2 / Real.pi) * (bandFreq m k e B s q * Real.sin q ^ 2 /
        ((k ^ 2 + γ ^ 2 * bandFreq m k e B s q ^ 2) *
          Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)))) := by
  rw [@thermoBandTransmission_fixed_of_mem m k e γ B s _
      (thermoBandTransmission_q_mem hm hk e B s hq),
    sin_bandWavenumber_bandFreq hm hk e B s ⟨hq.1.le, hq.2.le⟩]
  have hd : k ^ 2 + γ ^ 2 * bandFreq m k e B s q ^ 2 ≠ 0 := by positivity
  have hR : Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) ≠ 0 :=
    (Real.sqrt_pos.mpr (radicand_pos_Ioo hm hk e B hq)).ne'
  field_simp [Real.pi_ne_zero, hd, hR]

private lemma bandFreq_of_mul_eq_zero {m k e B : ℝ} (hB : e * B = 0) (s : Bool) (q : ℝ) :
    bandFreq m k e B s q = Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) / (2 * m) := by
  cases s with
  | true => rw [bandFreq_true, hB, zero_add]
  | false => rw [bandFreq_false, neg_mul, hB, neg_zero, zero_add]

private lemma fixed_q_denom_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (γ q : ℝ) :
    0 < k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m := by
  have h1 : 0 ≤ 2 * γ ^ 2 * k * (1 - Real.cos q) / m :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one q))) hm.le
  linarith [sq_pos_of_pos hk]

private lemma intervalIntegrable_thermoBandTransmission_q {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {γ : ℝ} (hγ : 0 ≤ γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    IntervalIntegrable (fun q ↦ thermoBandTransmission m k e γ B bc s (bandFreq m k e B s q) *
      (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))))
      volume 0 Real.pi := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · simp only [thermoBandTransmission_zero_gamma, zero_mul]; exact intervalIntegrable_const
  · by_cases hB : e * B = 0
    · cases bc with
      | fixed =>
        have hcont : Continuous (fun q : ℝ ↦ (γ * k ^ 2 / (2 * Real.pi * m)) *
            (Real.sin q ^ 2 / (k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m))) := by
          fun_prop (disch := intro q; exact (fixed_q_denom_pos hm hk γ q).ne')
        refine (hcont.intervalIntegrable 0 Real.pi).congr_uIoo ?_
        rw [uIoo_of_le Real.pi_pos.le]; intro q hq; dsimp only
        rw [thermoBandTransmission_q_fixed_eq hm hk e γ B s hq]
        have hR_pos := Real.sqrt_pos.mpr (radicand_pos_Ioo hm hk e B hq)
        have hω_sq : bandFreq m k e B s q ^ 2 = 2 * k * (1 - Real.cos q) / m := by
          have hqeq := bandFreq_quadratic hm hk.le e B s q
          rw [mul_assoc _ e B, hB, mul_zero, zero_mul, sub_zero] at hqeq
          field_simp [hm.ne']; linarith
        rw [hω_sq, bandFreq_of_mul_eq_zero hB s q]
        have hR' : Real.sqrt (e ^ 2 * B ^ 2 + k * m * (1 - Real.cos q) * 8) ≠ 0 := by
          convert hR_pos.ne' using 2; ring
        field_simp [hm.ne', Real.pi_ne_zero, hR_pos.ne', hR']
      | free =>
        have hcont : Continuous
            (fun q : ℝ ↦ (γ / (4 * Real.pi * (γ ^ 2 / k + m))) * (1 + Real.cos q)) := by
          fun_prop
        refine (hcont.intervalIntegrable 0 Real.pi).congr_uIoo ?_
        rw [uIoo_of_le Real.pi_pos.le]; intro q hq; dsimp only
        rw [@thermoBandTransmission_free_of_mem m k e γ B s _
            (thermoBandTransmission_q_mem hm hk e B s hq),
          sin_bandWavenumber_bandFreq hm hk e B s ⟨hq.1.le, hq.2.le⟩]
        have hrad := radicand_pos_Ioo hm hk e B hq
        set R := Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))
        have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad
        have hR2 : R ^ 2 = 8 * m * k * (1 - Real.cos q) := by
          dsimp [R]; rw [Real.sq_sqrt hrad.le, hB, zero_pow two_ne_zero, zero_add]
        have hcos_ne : 1 - Real.cos q ≠ 0 := by linarith [cos_lt_one_of_mem_Ioc ⟨hq.1, hq.2.le⟩]
        have hc_pos : 0 < γ ^ 2 / k + m := by positivity
        rw [mul_assoc _ e B, hB, mul_zero, zero_add, bandFreq_of_mul_eq_zero hB s q]
        change _ = (γ / (2 * Real.pi)) * (Real.sin q / ((γ ^ 2 / k + m) * (R / (2 * m)))) *
          (2 * k * Real.sin q / R)
        field_simp [Real.pi_ne_zero, hm.ne', hc_pos.ne', hR_pos.ne']
        rw [hR2, show Real.sin q ^ 2 = (1 - Real.cos q) * (1 + Real.cos q) by
          rw [Real.sin_sq]; ring]
        field_simp [hm.ne', hcos_ne, hc_pos.ne']; ring
    · have hrad_ne : ∀ q : ℝ, Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)) ≠ 0 :=
        fun q ↦ (Real.sqrt_pos.mpr (by
          have hcos : 0 ≤ 8 * m * k * (1 - Real.cos q) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one q))
          linarith [sq_pos_of_ne_zero hB])).ne'
      have hf'_cont : Continuous (fun q : ℝ ↦ 2 * k * Real.sin q /
          Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) :=
        (continuous_const.mul Real.continuous_sin).div ((continuous_const.add
          (continuous_const.mul (continuous_const.sub Real.continuous_cos))).sqrt) hrad_ne
      cases bc with
      | fixed =>
        have hg_cont : Continuous (fun q : ℝ ↦ (γ / (2 * Real.pi)) *
            (k * bandFreq m k e B s q * Real.sin q /
              (k ^ 2 + γ ^ 2 * bandFreq m k e B s q ^ 2))) :=
          continuous_const.mul (((continuous_const.mul (continuous_bandFreq m k e B s)).mul
            Real.continuous_sin).div (continuous_const.add
            (continuous_const.mul ((continuous_bandFreq m k e B s).pow 2))) fun _ ↦ by positivity)
        refine ((hg_cont.mul hf'_cont).intervalIntegrable 0 Real.pi).congr_uIoo ?_
        rw [uIoo_of_le Real.pi_pos.le]; intro q hq; dsimp only [Pi.mul_apply]
        rw [@thermoBandTransmission_fixed_of_mem m k e γ B s _
            (thermoBandTransmission_q_mem hm hk e B s hq),
          sin_bandWavenumber_bandFreq hm hk e B s ⟨hq.1.le, hq.2.le⟩]
      | free =>
        have hg_cont : Continuous (fun q : ℝ ↦ (γ / (2 * Real.pi)) *
            (Real.sin q / (-(if s then (1 : ℝ) else -1) * e * B +
              (γ ^ 2 / k + m) * bandFreq m k e B s q))) :=
          continuous_const.mul (Real.continuous_sin.div (continuous_const.add
            (continuous_const.mul (continuous_bandFreq m k e B s)))
            fun q ↦ (freeDenom_pos_of_ne_zero hm hk hγpos hB s q).ne')
        refine ((hg_cont.mul hf'_cont).intervalIntegrable 0 Real.pi).congr_uIoo ?_
        rw [uIoo_of_le Real.pi_pos.le]; intro q hq; dsimp only [Pi.mul_apply]
        rw [@thermoBandTransmission_free_of_mem m k e γ B s _
            (thermoBandTransmission_q_mem hm hk e B s hq),
          sin_bandWavenumber_bandFreq hm hk e B s ⟨hq.1.le, hq.2.le⟩]

/-- Interval integrability of `thermoBandTransmission` on `[ω^s(0), ω^s(π)]`. -/
theorem intervalIntegrable_thermoBandTransmission {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 ≤ γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    IntervalIntegrable (thermoBandTransmission m k e γ B bc s) volume
      (bandFreq m k e B s 0) (bandFreq m k e B s Real.pi) :=
  (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := (0 : ℝ)) (b := Real.pi)
    (f := bandFreq m k e B s)
    (f' := fun q ↦ 2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)))
    (g := thermoBandTransmission m k e γ B bc s) (continuous_bandFreq m k e B s).continuousOn
    (fun _ hq ↦ hasDerivAt_bandFreq hm hk e B s (by simpa [Real.pi_pos.le] using hq))
    (fun _ hq ↦ bandFreq_deriv_nonneg_uIoo hk m e B hq)).mp
    (intervalIntegrable_thermoBandTransmission_q hm hk hγ e B bc s)

/-- Global Lebesgue integrability of `thermoBandTransmission` on `ℝ`. -/
theorem integrable_thermoBandTransmission {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    Integrable (thermoBandTransmission m k e γ B bc s) := by
  have hle := (strictMonoOn_bandFreq hm hk e B s).monotoneOn
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos.le
  have hind := (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (intervalIntegrable_thermoBandTransmission hm hk hγ e B bc s))
  rwa [Set.indicator_eq_self.mpr fun ω hω ↦ by
    by_contra hnot
    exact hω (thermoBandTransmission_of_notMem fun hmem ↦
      hnot (Set.Ioo_subset_Ioc_self hmem))] at hind

private lemma thermoBandTransmission_abs_eq_add {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    (e γ B : ℝ) (bc : ChainBoundary) (s : Bool) (ω : ℝ) :
    thermoBandTransmission m k e γ B bc s |ω| = thermoBandTransmission m k e γ B bc s ω +
      thermoBandTransmission m k e γ B bc s (-ω) := by
  have h0 : 0 ≤ bandFreq m k e B s 0 := bandFreq_nonneg hm hk e B s 0
  rcases lt_trichotomy ω 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg, thermoBandTransmission_of_notMem fun h ↦ absurd (h0.trans_lt h.1)
      hneg.not_gt, zero_add]
  · rw [abs_zero, neg_zero, thermoBandTransmission_of_notMem fun h ↦ absurd h.1 h0.not_gt,
      add_zero]
  · rw [abs_of_pos hpos,
      thermoBandTransmission_of_notMem (ω := -ω) fun h ↦ by linarith [h.1, h0], add_zero]

private lemma integrable_thermoBandTransmission_abs {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 ≤ γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    Integrable (fun ω : ℝ ↦ thermoBandTransmission m k e γ B bc s |ω|) := by
  have hs := integrable_thermoBandTransmission hm hk hγ e B bc s
  rw [show (fun ω : ℝ ↦ thermoBandTransmission m k e γ B bc s |ω|) = fun ω ↦
      thermoBandTransmission m k e γ B bc s ω + thermoBandTransmission m k e γ B bc s (-ω) by
      ext ω; exact thermoBandTransmission_abs_eq_add hm hk.le e γ B bc s ω]
  exact hs.add (MeasureTheory.Integrable.comp_neg hs)

/-- Global Lebesgue integrability of `thermoTransmission` on `ℝ`. -/
theorem integrable_thermoTransmission {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e B : ℝ) (bc : ChainBoundary) : Integrable (thermoTransmission m k e γ B bc) := by
  rw [show thermoTransmission m k e γ B bc = fun ω ↦
      thermoBandTransmission m k e γ B bc true |ω| +
        thermoBandTransmission m k e γ B bc false |ω| by ext ω; rw [thermoTransmission_def]]
  exact (integrable_thermoBandTransmission_abs hm hk hγ e B bc true).add
    (integrable_thermoBandTransmission_abs hm hk hγ e B bc false)

private lemma integral_thermoBandTransmission_abs_eq {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 ≤ γ) (e B : ℝ) (bc : ChainBoundary) (s : Bool) :
    (∫ ω : ℝ, thermoBandTransmission m k e γ B bc s |ω|) =
      2 * ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
        thermoBandTransmission m k e γ B bc s ω := by
  have hint := integrable_thermoBandTransmission hm hk hγ e B bc s
  rw [show (∫ ω : ℝ, thermoBandTransmission m k e γ B bc s |ω|) = ∫ ω : ℝ,
      thermoBandTransmission m k e γ B bc s ω + thermoBandTransmission m k e γ B bc s (-ω) by
      congr 1; ext ω; exact thermoBandTransmission_abs_eq_add hm hk.le e γ B bc s ω,
    MeasureTheory.integral_add hint (MeasureTheory.Integrable.comp_neg hint),
    MeasureTheory.integral_neg_eq_self (thermoBandTransmission m k e γ B bc s) volume]
  rw [intervalIntegral.integral_eq_integral_of_support_subset (fun ω hω ↦
    Set.Ioo_subset_Ioc_self <| by by_contra h; exact hω (thermoBandTransmission_of_notMem h))]
  ring

private lemma thermoHeatCurrent_eq_band_sum {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e B : ℝ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ B bc T_L T_R = (T_L - T_R) * 2 *
      ((∫ ω in (bandFreq m k e B true 0)..(bandFreq m k e B true Real.pi),
          thermoBandTransmission m k e γ B bc true ω) +
        (∫ ω in (bandFreq m k e B false 0)..(bandFreq m k e B false Real.pi),
          thermoBandTransmission m k e γ B bc false ω)) := by
  rw [thermoHeatCurrent_def, show (∫ ω : ℝ, thermoTransmission m k e γ B bc ω) =
      (∫ ω : ℝ, thermoBandTransmission m k e γ B bc true |ω|) +
        (∫ ω : ℝ, thermoBandTransmission m k e γ B bc false |ω|) by
      simpa only [thermoTransmission_def] using MeasureTheory.integral_add
        (integrable_thermoBandTransmission_abs hm hk hγ e B bc true)
        (integrable_thermoBandTransmission_abs hm hk hγ e B bc false),
    integral_thermoBandTransmission_abs_eq hm hk hγ e B bc true,
    integral_thermoBandTransmission_abs_eq hm hk hγ e B bc false]; ring

/-- Equivalence of `thermoHeatCurrent` with the sum of `q ∈ (0, π)` branch integrals. -/
theorem thermoHeatCurrent_eq_q_integral {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e B : ℝ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ B bc T_L T_R = (T_L - T_R) * 2 *
      ((∫ q in (0 : ℝ)..Real.pi,
          thermoBandTransmission m k e γ B bc true (bandFreq m k e B true q) *
            (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)))) +
        (∫ q in (0 : ℝ)..Real.pi,
          thermoBandTransmission m k e γ B bc false (bandFreq m k e B false q) *
            (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))))) := by
  rw [thermoHeatCurrent_eq_band_sum hm hk hγ e B bc T_L T_R,
    thermoBandTransmission_integral_eq_q_integral hm hk e γ B bc true,
    thermoBandTransmission_integral_eq_q_integral hm hk e γ B bc false]

/-- Single-band fixed-BC change-of-variables equivalence to the wavenumber integral. -/
theorem thermoBandTransmission_integral_fixed_eq_q_integral {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (e γ B : ℝ) (s : Bool) :
    ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
        k * ω * Real.sin (bandWavenumber m k e B s ω) / (k ^ 2 + γ ^ 2 * ω ^ 2) =
      ∫ q in (0 : ℝ)..Real.pi,
        (2 * k * Real.sin q / Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))) *
          (k * bandFreq m k e B s q * Real.sin q /
            (k ^ 2 + γ ^ 2 * bandFreq m k e B s q ^ 2)) := by
  rw [bandFreq_integral_comp_eq hm hk e B s
    (fun ω ↦ k * ω * Real.sin (bandWavenumber m k e B s ω) / (k ^ 2 + γ ^ 2 * ω ^ 2))]
  refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun q hq ↦ ?_
  rw [sin_bandWavenumber_bandFreq hm hk e B s ⟨hq.1.le, hq.2.le⟩, mul_comm]

/-- Fixed-BC thermodynamic heat current expressed as the sum of two frequency-band integrals. -/
theorem thermoHeatCurrent_fixed_eq_band_integrals {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 ≤ γ) (e B T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ B .fixed T_L T_R = (T_L - T_R) * (γ / Real.pi) *
      ((∫ ω in (bandFreq m k e B true 0)..(bandFreq m k e B true Real.pi),
          k * ω * Real.sin (bandWavenumber m k e B true ω) / (k ^ 2 + γ ^ 2 * ω ^ 2)) +
        (∫ ω in (bandFreq m k e B false 0)..(bandFreq m k e B false Real.pi),
          k * ω * Real.sin (bandWavenumber m k e B false ω) / (k ^ 2 + γ ^ 2 * ω ^ 2))) := by
  have hband (s : Bool) : ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
      thermoBandTransmission m k e γ B .fixed s ω = (γ / (2 * Real.pi)) *
      ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
        k * ω * Real.sin (bandWavenumber m k e B s ω) / (k ^ 2 + γ ^ 2 * ω ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le
      ((strictMonoOn_bandFreq hm hk e B s).monotoneOn
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos.le) fun _ hω ↦
      thermoBandTransmission_fixed_of_mem hω
  rw [thermoHeatCurrent_eq_band_sum hm hk hγ e B .fixed T_L T_R, hband true, hband false]; ring

/-- Unit-coupling (`k = 1`, `e = 1`) specialization of the fixed-BC band-integral current. -/
theorem thermoHeatCurrent_fixed_eq_band_integrals_unit {m γ : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ)
    (B T_L T_R : ℝ) :
    thermoHeatCurrent m 1 1 γ B .fixed T_L T_R = (T_L - T_R) * (γ / Real.pi) *
      ((∫ ω in (bandFreq m 1 1 B true 0)..(bandFreq m 1 1 B true Real.pi),
          ω * Real.sin (bandWavenumber m 1 1 B true ω) / (1 + γ ^ 2 * ω ^ 2)) +
        (∫ ω in (bandFreq m 1 1 B false 0)..(bandFreq m 1 1 B false Real.pi),
          ω * Real.sin (bandWavenumber m 1 1 B false ω) / (1 + γ ^ 2 * ω ^ 2))) := by
  simpa using thermoHeatCurrent_fixed_eq_band_integrals hm one_pos hγ 1 B T_L T_R

/-- Free-BC thermodynamic heat current expressed as the sum of two frequency-band integrals. -/
theorem thermoHeatCurrent_free_eq_band_integrals {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 ≤ γ) (e B T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ B .free T_L T_R = (T_L - T_R) * (γ / Real.pi) *
      ((∫ ω in (bandFreq m k e B true 0)..(bandFreq m k e B true Real.pi),
          Real.sin (bandWavenumber m k e B true ω) / (-(e * B) + (γ ^ 2 / k + m) * ω)) +
        (∫ ω in (bandFreq m k e B false 0)..(bandFreq m k e B false Real.pi),
          Real.sin (bandWavenumber m k e B false ω) / (e * B + (γ ^ 2 / k + m) * ω))) := by
  have hband (s : Bool) : ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
      thermoBandTransmission m k e γ B .free s ω = (γ / (2 * Real.pi)) *
      ∫ ω in (bandFreq m k e B s 0)..(bandFreq m k e B s Real.pi),
        Real.sin (bandWavenumber m k e B s ω) /
          (-(if s then (1 : ℝ) else -1) * e * B + (γ ^ 2 / k + m) * ω) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le
      ((strictMonoOn_bandFreq hm hk e B s).monotoneOn
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos.le) fun _ hω ↦
      thermoBandTransmission_free_of_mem hω
  rw [thermoHeatCurrent_eq_band_sum hm hk hγ e B .free T_L T_R, hband true, hband false]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_neg, neg_mul]; ring

/-- Unit-coupling (`k = 1`, `e = 1`) specialization of the free-BC band-integral current. -/
theorem thermoHeatCurrent_free_eq_band_integrals_unit {m γ : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ)
    (B T_L T_R : ℝ) :
    thermoHeatCurrent m 1 1 γ B .free T_L T_R = (T_L - T_R) * (γ / Real.pi) *
      ((∫ ω in (bandFreq m 1 1 B true 0)..(bandFreq m 1 1 B true Real.pi),
          Real.sin (bandWavenumber m 1 1 B true ω) / (-B + (γ ^ 2 + m) * ω)) +
        (∫ ω in (bandFreq m 1 1 B false 0)..(bandFreq m 1 1 B false Real.pi),
          Real.sin (bandWavenumber m 1 1 B false ω) / (B + (γ ^ 2 + m) * ω))) := by
  simpa using thermoHeatCurrent_free_eq_band_integrals hm one_pos hγ 1 B T_L T_R

/-- Combined two-branch `q ∈ (0, π)` integral representation for fixed boundary conditions. -/
theorem thermoHeatCurrent_fixed_eq_combined_q_integral {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 ≤ γ) (e B T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ B .fixed T_L T_R =
      (T_L - T_R) * (2 * γ * k ^ 2 / (Real.pi * m)) *
        ∫ q in (0 : ℝ)..Real.pi,
          Real.sin q ^ 2 * (k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) /
            ((k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) ^ 2 + (k * γ * e * B / m) ^ 2) := by
  rw [thermoHeatCurrent_eq_q_integral hm hk hγ e B .fixed T_L T_R,
    ← intervalIntegral.integral_add
      (intervalIntegrable_thermoBandTransmission_q hm hk hγ e B .fixed true)
      (intervalIntegrable_thermoBandTransmission_q hm hk hγ e B .fixed false),
    ← intervalIntegral.integral_const_mul]
  symm; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun q hq ↦ ?_
  rw [thermoBandTransmission_q_fixed_eq hm hk e γ B true hq,
    thermoBandTransmission_q_fixed_eq hm hk e γ B false hq]
  set ω₁ := bandFreq m k e B true q; set ω₂ := bandFreq m k e B false q
  set R := Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (radicand_pos_Ioo hm hk e B hq)
  have hR_sq := Real.sq_sqrt (radicand_nonneg hm.le hk.le e B q)
  have hadd := bandFreq_add m k e B q; have hmul := bandFreq_mul hm hk.le e B q
  have hsq : ω₁ ^ 2 + ω₂ ^ 2 = (e * B) ^ 2 / m ^ 2 + 4 * k * (1 - Real.cos q) / m := by
    rw [show ω₁ ^ 2 + ω₂ ^ 2 = (ω₁ + ω₂) ^ 2 - 2 * (ω₁ * ω₂) by ring, hadd, hmul, div_pow, hR_sq]
    field_simp [hm.ne']; ring
  have hd1 : k ^ 2 + γ ^ 2 * ω₁ ^ 2 ≠ 0 := by positivity
  have hd2 : k ^ 2 + γ ^ 2 * ω₂ ^ 2 ≠ 0 := by positivity
  have hA : (k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) ^ 2 + (k * γ * e * B / m) ^ 2 ≠ 0 :=
    ne_of_gt <| add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (fixed_q_denom_pos hm hk γ q)) (sq_nonneg _)
  have hden : (k ^ 2 + γ ^ 2 * ω₁ ^ 2) * (k ^ 2 + γ ^ 2 * ω₂ ^ 2) =
      (k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) ^ 2 + (k * γ * e * B / m) ^ 2 := by
    rw [show (k ^ 2 + γ ^ 2 * ω₁ ^ 2) * (k ^ 2 + γ ^ 2 * ω₂ ^ 2) =
        k ^ 4 + k ^ 2 * γ ^ 2 * (ω₁ ^ 2 + ω₂ ^ 2) + γ ^ 4 * (ω₁ * ω₂) ^ 2 by ring, hsq, hmul]
    field_simp [hm.ne']; ring
  have hfrac : ω₁ / (k ^ 2 + γ ^ 2 * ω₁ ^ 2) + ω₂ / (k ^ 2 + γ ^ 2 * ω₂ ^ 2) =
      (R / m) * (k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) /
        ((k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) ^ 2 + (k * γ * e * B / m) ^ 2) := by
    rw [div_add_div _ _ hd1 hd2, hden]; congr 1
    rw [show ω₁ * (k ^ 2 + γ ^ 2 * ω₂ ^ 2) + (k ^ 2 + γ ^ 2 * ω₁ ^ 2) * ω₂ =
        (ω₁ + ω₂) * (k ^ 2 + γ ^ 2 * (ω₁ * ω₂)) by ring, hadd, hmul]; ring
  rw [show (γ * k ^ 2 / Real.pi) * (ω₁ * Real.sin q ^ 2 / ((k ^ 2 + γ ^ 2 * ω₁ ^ 2) * R)) +
      (γ * k ^ 2 / Real.pi) * (ω₂ * Real.sin q ^ 2 / ((k ^ 2 + γ ^ 2 * ω₂ ^ 2) * R)) =
      (γ * k ^ 2 / (Real.pi * R)) * Real.sin q ^ 2 *
        (ω₁ / (k ^ 2 + γ ^ 2 * ω₁ ^ 2) + ω₂ / (k ^ 2 + γ ^ 2 * ω₂ ^ 2)) by
      field_simp [Real.pi_ne_zero, hR_pos.ne', hd1, hd2], hfrac]
  field_simp [Real.pi_ne_zero, hR_pos.ne', hm.ne', hA]

/-- Combined two-branch `q ∈ (0, π)` integral representation for free boundary conditions. -/
theorem thermoHeatCurrent_free_eq_combined_q_integral {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 ≤ γ) (e B T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ B .free T_L T_R =
      (T_L - T_R) * (γ * k * (γ ^ 2 + m * k) / Real.pi) *
        ∫ q in (0 : ℝ)..Real.pi,
          Real.sin q ^ 2 / ((γ * e * B) ^ 2 / 2 + (γ ^ 2 + m * k) ^ 2 * (1 - Real.cos q)) := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · simp [thermoHeatCurrent_zero_gamma]
  · rw [thermoHeatCurrent_eq_q_integral hm hk hγpos.le e B .free T_L T_R,
      ← intervalIntegral.integral_add
        (intervalIntegrable_thermoBandTransmission_q hm hk hγpos.le e B .free true)
        (intervalIntegrable_thermoBandTransmission_q hm hk hγpos.le e B .free false),
      ← intervalIntegral.integral_const_mul]
    symm; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun q hq ↦ ?_
    rw [@thermoBandTransmission_free_of_mem m k e γ B true _
        (thermoBandTransmission_q_mem hm hk e B true hq),
      @thermoBandTransmission_free_of_mem m k e γ B false _
        (thermoBandTransmission_q_mem hm hk e B false hq),
      sin_bandWavenumber_bandFreq hm hk e B true ⟨hq.1.le, hq.2.le⟩,
      sin_bandWavenumber_bandFreq hm hk e B false ⟨hq.1.le, hq.2.le⟩]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_neg, neg_mul]
    set R := Real.sqrt ((e * B) ^ 2 + 8 * m * k * (1 - Real.cos q)); set c := γ ^ 2 / k + m
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (radicand_pos_Ioo hm hk e B hq)
    have hR_sq := Real.sq_sqrt (radicand_nonneg hm.le hk.le e B q)
    have hd1 : -(e * B) + c * bandFreq m k e B true q ≠ 0 := by
      simpa [c] using (freeDenom_pos_of_mem_Ioo hm hk hγpos.le e B true hq).ne'
    have hd2 : e * B + c * bandFreq m k e B false q ≠ 0 := by
      simpa [c] using (freeDenom_pos_of_mem_Ioo hm hk hγpos.le e B false hq).ne'
    have hcos_pos : 0 < 1 - Real.cos q := by linarith [cos_lt_one_of_mem_Ioc ⟨hq.1, hq.2.le⟩]
    have hdsum : (γ * e * B) ^ 2 / 2 + (γ ^ 2 + m * k) ^ 2 * (1 - Real.cos q) ≠ 0 := by positivity
    have hbt : -(e * B) + c * bandFreq m k e B true q =
        (c * R + (c - 2 * m) * (e * B)) / (2 * m) := by
      rw [bandFreq_true]; dsimp only [R]; field_simp [hm.ne']; ring
    have hbf : e * B + c * bandFreq m k e B false q = (c * R - (c - 2 * m) * (e * B)) / (2 * m) :=
      by rw [bandFreq_false]; dsimp only [R]; field_simp [hm.ne']; ring
    have hden_prod : (-(e * B) + c * bandFreq m k e B true q) *
        (e * B + c * bandFreq m k e B false q) =
        (m * ((γ * e * B) ^ 2 + 2 * (γ ^ 2 + m * k) ^ 2 * (1 - Real.cos q))) / (m ^ 2 * k) := by
      rw [hbt, hbf, show (c * R + (c - 2 * m) * (e * B)) / (2 * m) *
          ((c * R - (c - 2 * m) * (e * B)) / (2 * m)) =
          (c ^ 2 * R ^ 2 - (c - 2 * m) ^ 2 * (e * B) ^ 2) / (4 * m ^ 2) by ring, hR_sq]
      dsimp only [c]; field_simp [hm.ne', hk.ne']; ring
    have hinv_sum : (-(e * B) + c * bandFreq m k e B true q)⁻¹ +
        (e * B + c * bandFreq m k e B false q)⁻¹ = (c * R / m) /
        ((m * ((γ * e * B) ^ 2 + 2 * (γ ^ 2 + m * k) ^ 2 * (1 - Real.cos q))) / (m ^ 2 * k)) := by
      rw [inv_add_inv hd1 hd2, show (-(e * B) + c * bandFreq m k e B true q) +
        (e * B + c * bandFreq m k e B false q) = c * R / m by
          rw [hbt, hbf]; field_simp [hm.ne']; ring, hden_prod]
    rw [show (γ / (2 * Real.pi)) * (Real.sin q / (-(e * B) + c * bandFreq m k e B true q)) *
          (2 * k * Real.sin q / R) +
        (γ / (2 * Real.pi)) * (Real.sin q / (e * B + c * bandFreq m k e B false q)) *
          (2 * k * Real.sin q / R) = (γ * k / (Real.pi * R)) * Real.sin q ^ 2 *
          ((-(e * B) + c * bandFreq m k e B true q)⁻¹ +
            (e * B + c * bandFreq m k e B false q)⁻¹) by
        field_simp [Real.pi_ne_zero, hR_pos.ne', hd1, hd2], hinv_sum]
    dsimp only [c]; field_simp [Real.pi_ne_zero, hR_pos.ne', hm.ne', hk.ne', hdsum]

/-! ### 3. Closed-Form Evaluations (Free BC and Zero-Field RLL Limits) -/

/-- Exact closed-form evaluation of `thermoHeatCurrent` for free boundary conditions and
arbitrary magnetic field `B : ℝ`. -/
theorem thermoHeatCurrent_free_closed_form {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B T_L T_R : ℝ) :
    let a : ℝ := 1 + (γ * e * B) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)
    thermoHeatCurrent m k e γ B .free T_L T_R =
      (T_L - T_R) * (k * γ / (γ ^ 2 + m * k)) * (a - Real.sqrt (a ^ 2 - 1)) := by
  intro a
  rw [thermoHeatCurrent_free_eq_combined_q_integral hm hk hγ.le e B T_L T_R]
  have hcpos : 0 < γ ^ 2 + m * k := by positivity
  have hc2 : (γ ^ 2 + m * k) ^ 2 ≠ 0 := pow_ne_zero 2 hcpos.ne'
  simp_rw [show ∀ q : ℝ, Real.sin q ^ 2 / ((γ * e * B) ^ 2 / 2 +
      (γ ^ 2 + m * k) ^ 2 * (1 - Real.cos q)) =
      ((γ ^ 2 + m * k) ^ 2)⁻¹ * (Real.sin q ^ 2 / (a - Real.cos q)) by
    intro q; dsimp only [a]; field_simp [hc2]; ring, intervalIntegral.integral_const_mul]
  by_cases hB : γ * e * B = 0
  · have ha1 : a = 1 := by dsimp [a]; rw [hB]; norm_num
    rw [ha1, Real.integral_sin_sq_div_one_sub_cos]; norm_num
    field_simp [Real.pi_ne_zero, hcpos.ne']
  · have ha_gt : 1 < a := by
      dsimp [a]; linarith [show 0 < (γ * e * B) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2) by positivity]
    rw [Real.integral_sin_sq_div_sub_cos ha_gt]; field_simp [Real.pi_ne_zero, hcpos.ne']

/-- Zero-field RLL closed form for free boundary conditions (`B = 0`). -/
theorem thermoHeatCurrent_free_zero_B {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ 0 .free T_L T_R = (T_L - T_R) * (k * γ / (m * k + γ ^ 2)) := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · simp
  · have h := thermoHeatCurrent_free_closed_form hm hk hγpos e 0 T_L T_R
    dsimp only at h; rw [h]; simp [add_comm]

/-- Zero-field RLL closed form for fixed boundary conditions (`B = 0`). -/
theorem thermoHeatCurrent_fixed_zero_B {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e T_L T_R : ℝ) :
    thermoHeatCurrent m k e γ 0 .fixed T_L T_R =
      (T_L - T_R) *
        (2 * k * γ / (2 * γ ^ 2 + m * k + Real.sqrt (m * k * (m * k + 4 * γ ^ 2)))) := by
  rw [thermoHeatCurrent_fixed_eq_combined_q_integral hm hk hγ.le e 0 T_L T_R]
  set a : ℝ := 1 + m * k / (2 * γ ^ 2)
  have ha_gt : 1 < a := by dsimp [a]; linarith [show 0 < m * k / (2 * γ ^ 2) by positivity]
  have hpt : ∀ q : ℝ, Real.sin q ^ 2 * (k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) /
      ((k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) ^ 2 + (k * γ * e * 0 / m) ^ 2) =
      (m / (2 * γ ^ 2 * k)) * (Real.sin q ^ 2 / (a - Real.cos q)) := fun q ↦ by
    have hpos := fixed_q_denom_pos hm hk γ q
    have hden_eq : k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m =
        (2 * γ ^ 2 * k / m) * (a - Real.cos q) := by dsimp [a]; field_simp [hm.ne', hγ.ne']; ring
    have ha_sub_ne : a - Real.cos q ≠ 0 := by linarith [Real.cos_le_one q]
    rw [mul_zero, zero_div, zero_pow two_ne_zero, add_zero, hden_eq]
    field_simp [hm.ne', hk.ne', hγ.ne', hpos.ne', ha_sub_ne]
  simp_rw [hpt, intervalIntegral.integral_const_mul, Real.integral_sin_sq_div_sub_cos ha_gt]
  set S : ℝ := Real.sqrt (m * k * (m * k + 4 * γ ^ 2))
  have hS_sq : S ^ 2 = m * k * (m * k + 4 * γ ^ 2) := Real.sq_sqrt (by positivity)
  have ha_sq : Real.sqrt (a ^ 2 - 1) = S / (2 * γ ^ 2) := by
    rw [show a ^ 2 - 1 = (S / (2 * γ ^ 2)) ^ 2 by
      dsimp [a]; rw [div_pow, hS_sq]; field_simp [hγ.ne']; ring, Real.sqrt_sq (by positivity)]
  have hsum_pos : 0 < 2 * γ ^ 2 + m * k + S := by positivity
  have hrat : a - S / (2 * γ ^ 2) = (2 * γ ^ 2) / (2 * γ ^ 2 + m * k + S) := by
    dsimp [a]; rw [eq_div_iff hsum_pos.ne']
    rw [show (1 + m * k / (2 * γ ^ 2) - S / (2 * γ ^ 2)) * (2 * γ ^ 2 + m * k + S) =
        ((2 * γ ^ 2 + m * k) ^ 2 - S ^ 2) / (2 * γ ^ 2) by field_simp [hγ.ne']; ring, hS_sq]
    field_simp [hγ.ne']; ring
  rw [ha_sq, hrat]; field_simp [Real.pi_ne_zero, hm.ne', hk.ne', hγ.ne', hsum_pos.ne']

/-! ### 4. Small-Frequency Asymptotics and Swapped-Exponent Witness -/

private lemma sin_bandWavenumber_of_pos_mul {m k : ℝ} (_hm : 0 < m) (hk : 0 < k) {e B : ℝ}
    (_hB : 0 < e * B) {ω : ℝ} (hω : 0 < ω) :
    Real.sin (bandWavenumber m k e B false ω) =
      Real.sqrt ω * Real.sqrt (((m * ω + e * B) / (2 * k)) *
        (2 - (m * ω ^ 2 + e * B * ω) / (2 * k))) := by
  rw [sin_bandWavenumber_eq_sqrt]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, sub_neg_eq_add]
  rw [show 1 - (1 - (m * ω ^ 2 + e * B * ω) / (2 * k)) ^ 2 =
      ω * (((m * ω + e * B) / (2 * k)) * (2 - (m * ω ^ 2 + e * B * ω) / (2 * k))) by
    field_simp [hk.ne']; ring, Real.sqrt_mul hω.le]

private lemma sin_bandWavenumber_of_zero_B (m : ℝ) {k : ℝ} (hk : 0 < k) (e : ℝ) (s : Bool)
    {ω : ℝ} (hω : 0 < ω) :
    Real.sin (bandWavenumber m k e 0 s ω) =
      ω * Real.sqrt ((m / (2 * k)) * (2 - m * ω ^ 2 / (2 * k))) := by
  rw [sin_bandWavenumber_eq_sqrt]
  rw [show 1 - (1 - (m * ω ^ 2 - (if s then (1 : ℝ) else -1) * e * 0 * ω) / (2 * k)) ^ 2 =
      ω ^ 2 * ((m / (2 * k)) * (2 - m * ω ^ 2 / (2 * k))) by simp; field_simp [hk.ne']; ring,
    Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]

private lemma thermoTransmission_eventually_eq_of_pos_B {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {e B : ℝ} (hB : 0 < e * B) (γ : ℝ) (bc : ChainBoundary) :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), thermoTransmission m k e γ B bc ω =
      thermoBandTransmission m k e γ B bc false ω ∧
        ω ∈ Set.Ioo (bandFreq m k e B false 0) (bandFreq m k e B false Real.pi) := by
  have h0 := bandFreq_zero_of_nonneg m k hB.le
  have hpi : 0 < bandFreq m k e B false Real.pi := by
    simpa [h0.1] using strictMonoOn_bandFreq hm hk e B false ⟨le_rfl, Real.pi_pos.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
  filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hB hm) hpi)] with ω hω
  have hmem_f : ω ∈ Set.Ioo (bandFreq m k e B false 0) (bandFreq m k e B false Real.pi) :=
    ⟨by rw [h0.1]; exact hω.1, hω.2.trans_le (min_le_right _ _)⟩
  have hnot_t : ω ∉ Set.Ioo (bandFreq m k e B true 0) (bandFreq m k e B true Real.pi) :=
    fun h ↦ by have hlt := hω.2.trans_le (min_le_left _ _); rw [h0.2] at h; linarith [h.1]
  exact ⟨by rw [thermoTransmission_def, abs_of_pos hω.1,
    thermoBandTransmission_of_notMem hnot_t, zero_add], hmem_f⟩

/-- Fixed-BC small-`ω` scaling (`e * B ≠ 0`): `\mathcal{T}_\infty(ω) \sim C \omega^{3/2}`. -/
theorem tendsto_thermoTransmission_fixed_B_ne_zero {m k e γ B : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (hB : e * B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ω ^ (-(3 / 2 : ℝ)) * thermoTransmission m k e γ B .fixed ω)
      (𝓝[>] 0) (𝓝 (γ * Real.sqrt (|e * B| / k) / (2 * Real.pi * k))) := by
  wlog hBpos : 0 < e * B generalizing B
  · have hneg : 0 < e * (-B) := by
      rcases lt_or_gt_of_ne hB with hlt | hgt <;> [linarith; exact absurd hgt hBpos]
    simpa only [thermoTransmission_neg_B, mul_neg, abs_neg] using this hneg.ne' hneg
  rw [abs_of_pos hBpos]
  let G : ℝ → ℝ := fun ω ↦ (γ / (2 * Real.pi)) * (k * Real.sqrt (((m * ω + e * B) / (2 * k)) *
      (2 - (m * ω ^ 2 + e * B * ω) / (2 * k))) / (k ^ 2 + γ ^ 2 * ω ^ 2))
  have hG_cont : ContinuousAt G 0 := continuousAt_const.mul
    (ContinuousAt.div (continuousAt_const.mul (ContinuousAt.sqrt (by fun_prop)))
      (by fun_prop) (by positivity))
  have hval : G 0 = γ * Real.sqrt (e * B / k) / (2 * Real.pi * k) := by
    dsimp [G]; simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [show e * B / (2 * k) * (2 - 0 / (2 * k)) = e * B / k by field_simp [hk.ne']; ring]
    field_simp [Real.pi_ne_zero, hk.ne']
  refine (hval ▸ hG_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [thermoTransmission_eventually_eq_of_pos_B hm hk hBpos γ .fixed,
    self_mem_nhdsWithin] with ω ⟨htrans, hmem⟩ (hω : 0 < ω)
  rw [htrans, thermoBandTransmission_fixed_of_mem hmem,
    sin_bandWavenumber_of_pos_mul hm hk hBpos hω]
  have hrpow : ω ^ (-(3 / 2 : ℝ)) * (ω * Real.sqrt ω) = 1 := by
    rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add_one hω.ne', ← Real.rpow_add hω]; norm_num
  rw [show G ω = (ω ^ (-(3 / 2 : ℝ)) * (ω * Real.sqrt ω)) * G ω by rw [hrpow, one_mul]]
  dsimp [G]; ring

/-- Free-BC small-`ω` scaling (`e * B ≠ 0`): `\mathcal{T}_\infty(ω) \sim C \omega^{1/2}`. -/
theorem tendsto_thermoTransmission_free_B_ne_zero {m k e γ B : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (hB : e * B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ω ^ (-(1 / 2 : ℝ)) * thermoTransmission m k e γ B .free ω)
      (𝓝[>] 0) (𝓝 (γ / (2 * Real.pi * Real.sqrt (k * |e * B|)))) := by
  wlog hBpos : 0 < e * B generalizing B
  · have hneg : 0 < e * (-B) := by
      rcases lt_or_gt_of_ne hB with hlt | hgt <;> [linarith; exact absurd hgt hBpos]
    simpa only [thermoTransmission_neg_B, mul_neg, abs_neg] using this hneg.ne' hneg
  rw [abs_of_pos hBpos]
  let G : ℝ → ℝ := fun ω ↦ (γ / (2 * Real.pi)) * (Real.sqrt (((m * ω + e * B) / (2 * k)) *
      (2 - (m * ω ^ 2 + e * B * ω) / (2 * k))) / (e * B + (γ ^ 2 / k + m) * ω))
  have hG_cont : ContinuousAt G 0 := continuousAt_const.mul
    (ContinuousAt.div (ContinuousAt.sqrt (by fun_prop)) (by fun_prop) (by simpa using hBpos.ne'))
  have hval : G 0 = γ / (2 * Real.pi * Real.sqrt (k * (e * B))) := by
    dsimp [G]; simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [show e * B / (2 * k) * (2 - 0 / (2 * k)) = e * B / k by field_simp [hk.ne']; ring,
      Real.sqrt_div hBpos.le, Real.sqrt_mul hk.le]
    nth_rw 2 [← Real.mul_self_sqrt hBpos.le]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hk).ne', (Real.sqrt_pos.mpr hBpos).ne']
  refine (hval ▸ hG_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [thermoTransmission_eventually_eq_of_pos_B hm hk hBpos γ .free,
    self_mem_nhdsWithin] with ω ⟨htrans, hmem⟩ (hω : 0 < ω)
  rw [htrans, thermoBandTransmission_free_of_mem hmem,
    sin_bandWavenumber_of_pos_mul hm hk hBpos hω]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul]
  have hrpow : ω ^ (-(1 / 2 : ℝ)) * Real.sqrt ω = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hω]; norm_num
  rw [show G ω = (ω ^ (-(1 / 2 : ℝ)) * Real.sqrt ω) * G ω by rw [hrpow, one_mul]]
  dsimp [G]; ring

private lemma thermoTransmission_eventually_eq_zero_B {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (e γ : ℝ) (bc : ChainBoundary) :
    ∀ᶠ ω in 𝓝[>] (0 : ℝ), thermoTransmission m k e γ 0 bc ω =
      2 * thermoBandTransmission m k e γ 0 bc true ω ∧
        ω ∈ Set.Ioo (bandFreq m k e 0 true 0) (bandFreq m k e 0 true Real.pi) := by
  filter_upwards [Ioo_mem_nhdsGT (bandFreq_pos hm hk e 0 true ⟨Real.pi_pos, le_rfl⟩)] with ω hω
  refine ⟨?_, ⟨by simpa [bandFreq_zero] using hω.1, hω.2⟩⟩
  rw [thermoTransmission_def, abs_of_pos hω.1,
    show thermoBandTransmission m k e γ 0 bc false ω =
      thermoBandTransmission m k e γ 0 bc true ω by
      simpa using thermoBandTransmission_swap_neg_B m k e γ 0 bc false ω]
  ring

/-- Fixed-BC zero-field small-`ω` scaling (`B = 0`): `\mathcal{T}_\infty(ω) \sim C \omega^2`. -/
theorem tendsto_thermoTransmission_fixed_zero_B {m k e γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) :
    Tendsto (fun ω : ℝ ↦ ω ^ (-2 : ℝ) * thermoTransmission m k e γ 0 .fixed ω)
      (𝓝[>] 0) (𝓝 (γ * Real.sqrt (m / k) / (Real.pi * k))) := by
  let G : ℝ → ℝ := fun ω ↦ (γ / Real.pi) *
    (k * Real.sqrt ((m / (2 * k)) * (2 - m * ω ^ 2 / (2 * k))) / (k ^ 2 + γ ^ 2 * ω ^ 2))
  have hG_cont : ContinuousAt G 0 := continuousAt_const.mul
    (ContinuousAt.div (continuousAt_const.mul (ContinuousAt.sqrt (by fun_prop)))
      (by fun_prop) (by positivity))
  have hval : G 0 = γ * Real.sqrt (m / k) / (Real.pi * k) := by
    dsimp [G]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, sub_zero, add_zero]
    rw [show (m / (2 * k)) * 2 = m / k by field_simp [hk.ne']]
    field_simp [Real.pi_ne_zero, hk.ne']
  refine (hval ▸ hG_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [thermoTransmission_eventually_eq_zero_B hm hk e γ .fixed,
    self_mem_nhdsWithin] with ω ⟨htrans, hmem⟩ (hω : 0 < ω)
  rw [htrans, thermoBandTransmission_fixed_of_mem hmem,
    sin_bandWavenumber_of_zero_B m hk e true hω]
  have hrpow : ω ^ (-2 : ℝ) * (ω * ω) = 1 := by
    rw [← sq, Real.rpow_neg hω.le, Real.rpow_two]; exact inv_mul_cancel₀ (pow_ne_zero 2 hω.ne')
  rw [show G ω = (ω ^ (-2 : ℝ) * (ω * ω)) * G ω by rw [hrpow, one_mul]]; dsimp [G]; ring

/-- Free-BC zero-field small-`ω` scaling (`B = 0`): `\mathcal{T}_\infty(ω) \sim C \omega^0`. -/
theorem tendsto_thermoTransmission_free_zero_B {m k e γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) :
    Tendsto (fun ω : ℝ ↦ thermoTransmission m k e γ 0 .free ω)
      (𝓝[>] 0) (𝓝 (γ * Real.sqrt (m / k) / (Real.pi * (γ ^ 2 / k + m)))) := by
  let G : ℝ → ℝ := fun ω ↦ (γ / Real.pi) *
    (Real.sqrt ((m / (2 * k)) * (2 - m * ω ^ 2 / (2 * k))) / (γ ^ 2 / k + m))
  have hG_cont : ContinuousAt G 0 :=
    continuousAt_const.mul (ContinuousAt.div_const (ContinuousAt.sqrt (by fun_prop)) _)
  have hval : G 0 = γ * Real.sqrt (m / k) / (Real.pi * (γ ^ 2 / k + m)) := by
    dsimp [G]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, sub_zero]
    rw [show (m / (2 * k)) * 2 = m / k by field_simp [hk.ne']]; field_simp [Real.pi_ne_zero]
  refine (hval ▸ hG_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [thermoTransmission_eventually_eq_zero_B hm hk e γ .free,
    self_mem_nhdsWithin] with ω ⟨htrans, hmem⟩ (hω : 0 < ω)
  rw [htrans, thermoBandTransmission_free_of_mem hmem,
    sin_bandWavenumber_of_zero_B m hk e true hω]
  simp only [mul_zero, zero_add]
  dsimp [G]; field_simp [Real.pi_ne_zero, hω.ne', (show 0 < γ ^ 2 / k + m by positivity).ne']

/-- For free boundary conditions and `e * B ≠ 0`,
`ω ^ (-(3/2)) * \mathcal{T}_\infty^{\mathrm{free}}(ω)` diverges to `+∞` as `ω → 0⁺`. -/
theorem tendsto_thermoTransmission_free_div_rpow_three_halves_atTop {m k e γ B : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ) (hB : e * B ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ω ^ (-(3 / 2 : ℝ)) * thermoTransmission m k e γ B .free ω)
      (𝓝[>] 0) atTop := by
  have hLpos : 0 < γ / (2 * Real.pi * Real.sqrt (k * |e * B|)) :=
    div_pos hγ (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hk (abs_pos.mpr hB))))
  refine (tendsto_inv_nhdsGT_zero.atTop_mul_pos hLpos
    (tendsto_thermoTransmission_free_B_ne_zero hm hk hγ hB)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hω]; norm_num

/-! ### 5. Magnetic-Field Dependence: Monotonicity, Continuity, and `1 / B^2` Decay -/

/-- For `0 < m`, `0 < k`, `e ≠ 0`, `0 < γ`, and `T_R < T_L`, `thermoHeatCurrent` is strictly
decreasing on `[0, ∞)` in `B` for both fixed and free boundary conditions. -/
theorem strictAntiOn_thermoHeatCurrent {m k e γ T_L T_R : ℝ} (hm : 0 < m) (hk : 0 < k)
    (he : e ≠ 0) (hγ : 0 < γ) (hT : T_R < T_L) (bc : ChainBoundary) :
    StrictAntiOn (fun B : ℝ ↦ thermoHeatCurrent m k e γ B bc T_L T_R) (Set.Ici 0) := by
  intro B₁ hB₁ B₂ _ hlt; dsimp only
  have hsq_lt : B₁ ^ 2 < B₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hB₁]
  cases bc with
  | fixed =>
    rw [thermoHeatCurrent_fixed_eq_combined_q_integral hm hk hγ.le e B₁ T_L T_R,
      thermoHeatCurrent_fixed_eq_combined_q_integral hm hk hγ.le e B₂ T_L T_R]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos (sub_pos.mpr hT) (by positivity))
    let A : ℝ → ℝ := fun q ↦ k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m
    have hA_cont : Continuous A := by dsimp [A]; fun_prop
    let F : ℝ → ℝ → ℝ := fun B q ↦ Real.sin q ^ 2 * A q / (A q ^ 2 + (k * γ * e * B / m) ^ 2)
    have hcont (B : ℝ) : Continuous (F B) := ((Real.continuous_sin.pow 2).mul hA_cont).div
      ((hA_cont.pow 2).add continuous_const) fun q ↦ ne_of_gt
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (fixed_q_denom_pos hm hk γ q)) (sq_nonneg _))
    have hden_lt (q : ℝ) :
        A q ^ 2 + (k * γ * e * B₁ / m) ^ 2 < A q ^ 2 + (k * γ * e * B₂ / m) ^ 2 := by
      have hc : 0 < (k * γ * e / m) ^ 2 := sq_pos_of_ne_zero (by positivity)
      rw [show (k * γ * e * B₁ / m) ^ 2 = (k * γ * e / m) ^ 2 * B₁ ^ 2 by ring,
        show (k * γ * e * B₂ / m) ^ 2 = (k * γ * e / m) ^ 2 * B₂ ^ 2 by ring]; nlinarith
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.pi_pos
      (hcont B₂).continuousOn (hcont B₁).continuousOn
      (fun q _ ↦ div_le_div_of_nonneg_left
        (mul_nonneg (sq_nonneg _) (fixed_q_denom_pos hm hk γ q).le)
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (fixed_q_denom_pos hm hk γ q)) (sq_nonneg _))
        (hden_lt q).le)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        div_lt_div_of_pos_left
          (by rw [Real.sin_pi_div_two, one_pow, one_mul]; exact fixed_q_denom_pos hm hk γ _)
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos (fixed_q_denom_pos hm hk γ _)) (sq_nonneg _))
          (hden_lt _)⟩
  | free =>
    rw [thermoHeatCurrent_free_closed_form hm hk hγ e B₁ T_L T_R,
      thermoHeatCurrent_free_closed_form hm hk hγ e B₂ T_L T_R]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos (sub_pos.mpr hT) (by positivity))
    set a₁ : ℝ := 1 + (γ * e * B₁) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)
    set a₂ : ℝ := 1 + (γ * e * B₂) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)
    have ha₁ : 1 ≤ a₁ := by
      dsimp [a₁]; linarith [show 0 ≤ (γ * e * B₁) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2) by positivity]
    have ha_lt : a₁ < a₂ := by
      dsimp [a₁, a₂]
      have hc : 0 < (γ * e) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2) :=
        div_pos (sq_pos_of_ne_zero (mul_ne_zero hγ.ne' he)) (by positivity)
      rw [show (γ * e * B₁) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2) =
          ((γ * e) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)) * B₁ ^ 2 by ring,
        show (γ * e * B₂) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2) =
          ((γ * e) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)) * B₂ ^ 2 by ring]; nlinarith
    have hinv (a : ℝ) (ha : 1 ≤ a) :
        a - Real.sqrt (a ^ 2 - 1) = (a + Real.sqrt (a ^ 2 - 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left
        (by linear_combination -(Real.sq_sqrt (by nlinarith : 0 ≤ a ^ 2 - 1)))
    rw [hinv a₁ ha₁, hinv a₂ (ha₁.trans ha_lt.le)]
    refine inv_strictAnti₀ (by linarith [Real.sqrt_nonneg (a₁ ^ 2 - 1)]) ?_
    linarith [Real.sqrt_lt_sqrt (by nlinarith : 0 ≤ a₁ ^ 2 - 1)
      (by nlinarith : a₁ ^ 2 - 1 < a₂ ^ 2 - 1)]

/-- Continuity of `thermoHeatCurrent m k e γ B bc T_L T_R` as a function of `B : ℝ`. -/
theorem continuous_thermoHeatCurrent_B {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e : ℝ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    Continuous (fun B : ℝ ↦ thermoHeatCurrent m k e γ B bc T_L T_R) := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · simp [continuous_const]
  · cases bc with
    | fixed =>
      rw [show (fun B : ℝ ↦ thermoHeatCurrent m k e γ B .fixed T_L T_R) = fun B ↦
          (T_L - T_R) * (2 * γ * k ^ 2 / (Real.pi * m)) * ∫ q in (0 : ℝ)..Real.pi,
            Real.sin q ^ 2 * (k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) /
              ((k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m) ^ 2 +
                (k * γ * e * B / m) ^ 2) by
          ext B; exact thermoHeatCurrent_fixed_eq_combined_q_integral hm hk hγpos.le e B T_L T_R]
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
          continuous_const)
      exact Continuous.div (((Real.continuous_sin.comp continuous_snd).pow 2).mul
        (continuous_const.add ((continuous_const.mul (continuous_const.sub
          (Real.continuous_cos.comp continuous_snd))).div_const _)))
        (((continuous_const.add ((continuous_const.mul (continuous_const.sub
          (Real.continuous_cos.comp continuous_snd))).div_const _)).pow 2).add
          (((continuous_const.mul continuous_fst).div_const _).pow 2)) fun p ↦ ne_of_gt
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (fixed_q_denom_pos hm hk γ p.2)) (sq_nonneg _))
    | free =>
      rw [show (fun B : ℝ ↦ thermoHeatCurrent m k e γ B .free T_L T_R) = fun B ↦
          (T_L - T_R) * (k * γ / (γ ^ 2 + m * k)) *
            ((1 + (γ * e * B) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)) -
              Real.sqrt ((1 + (γ * e * B) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)) ^ 2 - 1)) by
          ext B; exact thermoHeatCurrent_free_closed_form hm hk hγpos e B T_L T_R]
      fun_prop

/-- Limit `B → 0` of `thermoHeatCurrent` equals its zero-field value. -/
theorem tendsto_thermoHeatCurrent_nhds_zero {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (e : ℝ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    Tendsto (fun B : ℝ ↦ thermoHeatCurrent m k e γ B bc T_L T_R) (𝓝 0)
      (𝓝 (thermoHeatCurrent m k e γ 0 bc T_L T_R)) :=
  (continuous_thermoHeatCurrent_B hm hk hγ e bc T_L T_R).continuousAt

/-- Asymptotic `1 / B^2` scaling of `thermoHeatCurrent` as `B → +∞`:
`B ^ 2 * J_\infty(B) → (T_L - T_R) * k * (2 γ^2 + m k) / (γ e^2)` for fixed BC and
`(T_L - T_R) * k * (γ^2 + m k) / (γ e^2)` for free BC. -/
theorem tendsto_mul_sq_thermoHeatCurrent_atTop {m k e γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (he : e ≠ 0) (hγ : 0 < γ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    Tendsto (fun B : ℝ ↦ B ^ 2 * thermoHeatCurrent m k e γ B bc T_L T_R) atTop
      (𝓝 ((T_L - T_R) * match bc with
        | .fixed => k * (2 * γ ^ 2 + m * k) / (γ * e ^ 2)
        | .free => k * (γ ^ 2 + m * k) / (γ * e ^ 2))) := by
  cases bc with
  | fixed =>
    let A : ℝ → ℝ := fun q ↦ k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m
    have hA_cont : Continuous A := by dsimp [A]; fun_prop
    set c₁ : ℝ := (k * γ * e / m) ^ 2; have hc₁ : 0 < c₁ := sq_pos_of_ne_zero (by positivity)
    set C : ℝ := (T_L - T_R) * (2 * γ * k ^ 2 / (Real.pi * m))
    set M : ℝ := k ^ 2 + 4 * γ ^ 2 * k / m
    have hA_bd (q : ℝ) : k ^ 2 ≤ A q ∧ A q ≤ M := by
      have h1 := sub_nonneg.mpr (Real.cos_le_one q)
      have h2 : 1 - Real.cos q ≤ 2 := by linarith [Real.neg_one_le_cos q]
      have h3 : 2 * γ ^ 2 * k * (1 - Real.cos q) / m ≤ 4 * γ ^ 2 * k / m := by
        rw [div_le_div_iff_of_pos_right hm]; nlinarith [show 0 ≤ γ ^ 2 * k by positivity]
      exact ⟨by dsimp [A]; linarith [show 0 ≤ 2 * γ ^ 2 * k * (1 - Real.cos q) / m by positivity],
        by dsimp [A, M]; linarith⟩
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have htarget_int : ∫ q in (0 : ℝ)..Real.pi, Real.sin q ^ 2 * A q / c₁ =
        (Real.pi / 2) * (k ^ 2 + 2 * γ ^ 2 * k / m) / c₁ := by
      rw [show (fun q : ℝ ↦ Real.sin q ^ 2 * A q / c₁) = fun q ↦
          ((k ^ 2 + 2 * γ ^ 2 * k / m) / c₁) * Real.sin q ^ 2 -
            ((2 * γ ^ 2 * k / m) / c₁) * (Real.sin q ^ 2 * Real.cos q) by ext q; dsimp [A]; ring,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
          (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show ∫ q in (0 : ℝ)..Real.pi, Real.sin q ^ 2 = Real.pi / 2 by rw [integral_sin_sq]; simp,
        show ∫ q in (0 : ℝ)..Real.pi, Real.sin q ^ 2 * Real.cos q = 0 by
          rw [integral_sin_sq_mul_cos]; simp]; ring
    have hlim_eq : C * ((Real.pi / 2) * (k ^ 2 + 2 * γ ^ 2 * k / m) / c₁) =
        (T_L - T_R) * (k * (2 * γ ^ 2 + m * k) / (γ * e ^ 2)) := by
      dsimp [C, c₁]; field_simp [Real.pi_ne_zero, hm.ne', hk.ne', hγ.ne', he]; ring
    have hI_lim : Tendsto (fun B : ℝ ↦ ∫ q in (0 : ℝ)..Real.pi,
        Real.sin q ^ 2 * A q * (B ^ 2 / (A q ^ 2 + c₁ * B ^ 2))) atTop
        (𝓝 (∫ q in (0 : ℝ)..Real.pi, Real.sin q ^ 2 * A q / c₁)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by simpa using (tendsto_pow_atTop
        (by norm_num : 2 ≠ 0)).inv_tendsto_atTop.const_mul (Real.pi * M ^ 3 / c₁ ^ 2))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB1
      have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
      have hInt1 : IntervalIntegrable
          (fun q ↦ Real.sin q ^ 2 * A q * (B ^ 2 / (A q ^ 2 + c₁ * B ^ 2))) volume 0 Real.pi :=
        Continuous.intervalIntegrable (((Real.continuous_sin.pow 2).mul hA_cont).mul
          (continuous_const.div ((hA_cont.pow 2).add continuous_const) fun q ↦
            ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos
              (lt_of_lt_of_le (sq_pos_of_pos hk) (hA_bd q).1)) (by positivity)))) 0 Real.pi
      have hInt2 : IntervalIntegrable (fun q ↦ Real.sin q ^ 2 * A q / c₁) volume 0 Real.pi :=
        (((Real.continuous_sin.pow 2).mul hA_cont).div_const _).intervalIntegrable 0 Real.pi
      rw [norm_norm, ← intervalIntegral.integral_sub hInt1 hInt2]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M ^ 3 / c₁ ^ 2 * (B ^ 2)⁻¹)
        fun q _ ↦ ?_).trans (by rw [sub_zero, abs_of_pos Real.pi_pos]; exact le_of_eq (by ring))
      have hA_pos := lt_of_lt_of_le (sq_pos_of_pos hk) (hA_bd q).1
      have hden_pos : 0 < A q ^ 2 + c₁ * B ^ 2 := by positivity
      rw [show Real.sin q ^ 2 * A q * (B ^ 2 / (A q ^ 2 + c₁ * B ^ 2)) -
          Real.sin q ^ 2 * A q / c₁ =
          -(Real.sin q ^ 2 * A q ^ 3 / (c₁ * (A q ^ 2 + c₁ * B ^ 2))) by
          field_simp [hc₁.ne', hden_pos.ne']; ring,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      calc Real.sin q ^ 2 * A q ^ 3 / (c₁ * (A q ^ 2 + c₁ * B ^ 2))
          ≤ M ^ 3 / (c₁ ^ 2 * B ^ 2) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity)
              (by have : 0 ≤ c₁ * A q ^ 2 := mul_nonneg hc₁.le (sq_nonneg _); linarith)
            simpa using mul_le_mul (Real.sin_sq_le_one q)
              (pow_le_pow_left₀ hA_pos.le (hA_bd q).2 3) (by positivity) zero_le_one
        _ = M ^ 3 / c₁ ^ 2 * (B ^ 2)⁻¹ := by ring
    have hmul_lim := hI_lim.const_mul C
    rw [htarget_int, hlim_eq] at hmul_lim
    refine hmul_lim.congr fun B ↦ ?_
    rw [thermoHeatCurrent_fixed_eq_combined_q_integral hm hk hγ.le e B T_L T_R]; dsimp only [C]
    rw [mul_left_comm (B ^ 2)]; congr 1; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun q _ ↦ by
      dsimp [A, c₁]; ring
  | free =>
    set r : ℝ := (γ * e) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)
    have hr : 0 < r := div_pos (sq_pos_of_ne_zero (mul_ne_zero hγ.ne' he)) (by positivity)
    let D : ℝ → ℝ := fun B ↦ (B ^ 2)⁻¹ + r + Real.sqrt (((B ^ 2)⁻¹ + r) ^ 2 - (B ^ 2)⁻¹ ^ 2)
    have hinv : Tendsto (fun B : ℝ ↦ (B ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
    have hD_lim : Tendsto D atTop (𝓝 (2 * r)) := by
      have h1 : Tendsto (fun B : ℝ ↦ (B ^ 2)⁻¹ + r) atTop (𝓝 r) := by
        simpa using hinv.add (tendsto_const_nhds (x := r))
      have h2 : Tendsto (fun B : ℝ ↦ Real.sqrt (((B ^ 2)⁻¹ + r) ^ 2 - (B ^ 2)⁻¹ ^ 2))
          atTop (𝓝 r) := by simpa [Real.sqrt_sq hr.le] using ((h1.pow 2).sub (hinv.pow 2)).sqrt
      simpa [D, two_mul] using h1.add h2
    have hquot := (hD_lim.inv₀ (by positivity)).const_mul
      ((T_L - T_R) * (k * γ / (γ ^ 2 + m * k)))
    rw [show (T_L - T_R) * (k * γ / (γ ^ 2 + m * k)) * (2 * r)⁻¹ =
        (T_L - T_R) * (k * (γ ^ 2 + m * k) / (γ * e ^ 2)) by
      dsimp [r]; field_simp [hm.ne', hk.ne', hγ.ne', he]] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB1
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    rw [thermoHeatCurrent_free_closed_form hm hk hγ e B T_L T_R]
    set a : ℝ := 1 + (γ * e * B) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)
    have ha_eq : a = 1 + r * B ^ 2 := by dsimp [a, r]; ring
    have ha_ge : 1 ≤ a := by rw [ha_eq]; linarith [mul_nonneg hr.le (sq_nonneg B)]
    have hD_eq : B ^ 2 * D B = a + Real.sqrt (a ^ 2 - 1) := by
      dsimp [D]
      rw [mul_add, mul_add, show B ^ 2 * (B ^ 2)⁻¹ + B ^ 2 * r = a by
          rw [ha_eq]; field_simp [hBpos.ne'],
        show B ^ 2 * Real.sqrt (((B ^ 2)⁻¹ + r) ^ 2 - (B ^ 2)⁻¹ ^ 2) = Real.sqrt (a ^ 2 - 1) by
          nth_rw 1 [← Real.sqrt_sq (sq_nonneg B)]
          rw [← Real.sqrt_mul (by positivity), ha_eq]; congr 1; field_simp [hBpos.ne']]
    have hinv_eq : (D B)⁻¹ = B ^ 2 * (a - Real.sqrt (a ^ 2 - 1)) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [show B ^ 2 * (a - Real.sqrt (a ^ 2 - 1)) * D B =
          (a - Real.sqrt (a ^ 2 - 1)) * (B ^ 2 * D B) by ring, hD_eq]
      linear_combination -(Real.sq_sqrt (by nlinarith : 0 ≤ a ^ 2 - 1))
    rw [hinv_eq]; ring

/-- Asymptotic `1 / B^2` scaling of `thermoHeatCurrent` as `B → -∞` (by evenness in `B`). -/
theorem tendsto_mul_sq_thermoHeatCurrent_atBot {m k e γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (he : e ≠ 0) (hγ : 0 < γ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    Tendsto (fun B : ℝ ↦ B ^ 2 * thermoHeatCurrent m k e γ B bc T_L T_R) atBot
      (𝓝 ((T_L - T_R) * match bc with
        | .fixed => k * (2 * γ ^ 2 + m * k) / (γ * e ^ 2)
        | .free => k * (γ ^ 2 + m * k) / (γ * e ^ 2))) := by
  have h := (tendsto_mul_sq_thermoHeatCurrent_atTop hm hk he hγ bc T_L T_R).comp
    tendsto_neg_atBot_atTop
  refine h.congr fun B ↦ ?_
  dsimp only [Function.comp_apply]; rw [neg_sq, thermoHeatCurrent_neg_B]

/-- Vanishing of the thermodynamic heat current `J_\infty(B) → 0` as `B → ∞`. -/
theorem tendsto_thermoHeatCurrent_atTop {m k e γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (he : e ≠ 0) (hγ : 0 < γ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    Tendsto (fun B : ℝ ↦ thermoHeatCurrent m k e γ B bc T_L T_R) atTop (𝓝 0) := by
  have h1 := ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).mul
    (tendsto_mul_sq_thermoHeatCurrent_atTop hm hk he hγ bc T_L T_R)
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB1
  have hBne : B ≠ 0 := (lt_of_lt_of_le zero_lt_one hB1).ne'
  simp only [Pi.inv_apply]; field_simp [hBne]

end Papers.arxiv_2106_12069
