module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irena Papst, Kevin P. O'Keeffe, Steven H.
   Strogatz, "Modeling the interplay between seasonal flu outcomes and individual vaccination
   decisions", arXiv:2101.07926 (v1), https://arxiv.org/abs/2101.07926. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07926.DecisionModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive Vaccine Cost Dynamics (`r > 0`)

This module formalizes the positive-cost (`0 < r ≤ 1`) dynamical results of Papst, O'Keeffe, and
Strogatz (`arXiv:2101.07926v1`, Section 4.1, Figures 2–4):

1. **Impossibility of lasting herd immunity (`r > 0`)**:
   Whenever $p \ge p_{\mathrm{crit}} = \frac{1}{s}\left(1 - \frac{1}{\mathcal{R}_0}\right)$ and
   $p > 0$, no epidemic occurs and $G_{\mathcal{R}_0, r, s}(p) = (1 - r) p < p$
   (`vaccinationMap_lt_self_of_ge_threshold`). Consequently, there are no fixed points in
   $[p_{\mathrm{crit}}, 1]$ (`no_fixedPoint_ge_herdImmunityThreshold`), any consecutive block of
   $m$ years at or above $p_{\mathrm{crit}}$ decays geometrically by $(1 - r)^m$
   (`herdImmunity_consecutive_decay`), every orbit eventually drops below $p_{\mathrm{crit}}$
   (`exists_drop_below_herdImmunityThreshold`, `not_eventually_ge_herdImmunityThreshold`), and
   any convergent trajectory has limit strictly below $p_{\mathrm{crit}}$
   (`tendsto_vaccinationOrbit_lt_herdImmunityThreshold`).
2. **Unique sub-threshold fixed point (Region I)**:
   For $\mathcal{R}_0 > 1$, $r \in (0, 1]$, and $s \in (0, 1]$, there is a unique fixed point
   $p^* \in [0, 1]$ of $G_{\mathcal{R}_0, r, s}$ (`existsUnique_fixedPoint_positive_cost`), and
   it lies strictly inside $(0, \min(1, p_{\mathrm{crit}}))$ (`fixedPoint_positive_cost_bounds`).
   The boundary case $s = 0$ also admits a unique closed-form fixed point in $(0, 1)$
   (`existsUnique_fixedPoint_zero_efficacy`).
3. **Biennial oscillations about herd immunity (Region II, Figures 2 & 3)**:
   When $p_{\mathrm{crit}} < 1$ and $G_{\mathcal{R}_0, r, s}((1 - r) p_{\mathrm{crit}}) >
   p_{\mathrm{crit}}$, there exists an exact period-2 orbit $(p_1^*, p_2^*)$ straddling
   $p_{\mathrm{crit}}$ with $p_1^* = (1 - r) p_2^* < p_{\mathrm{crit}} < p_2^*$
   (`exists_periodTwo_oscillation_of_overshoot`), witnessed concretely at the Figure 3
   parameters $\mathcal{R}_0 = 7 / 5$, $r = 11 / 20$, $s = 9 / 10$
   (`fig3_overshoot_and_periodTwo_witness`).
4. **Arbitrarily long transient herd immunity (Figure 4)**:
   At $\mathcal{R}_0 = 7 / 5$, $s = 3 / 5$, and $p_0 = 0$, for every target duration
   $N \in \mathbb{N}$ there exists a small positive cost threshold $r_0 \in (0, 1]$ such that for
   all $r \in (0, r_0)$ the trajectory stays strictly above $p_{\mathrm{crit}} = 10 / 21$ for at
   least $N$ consecutive years before eventually dropping below $p_{\mathrm{crit}}$
   (`transient_herdImmunity_length_arbitrarily_long`).

## Main declarations

* `Papers.arxiv_2101_07926.vaccinationMap_lt_self_of_ge_threshold`,
  `no_fixedPoint_ge_herdImmunityThreshold`, `herdImmunity_consecutive_decay`,
  `exists_drop_below_herdImmunityThreshold`, `not_eventually_ge_herdImmunityThreshold`,
  `tendsto_vaccinationOrbit_lt_herdImmunityThreshold`.
* `Papers.arxiv_2101_07926.existsUnique_fixedPoint_zero_efficacy`,
  `fixedPoint_positive_cost_bounds`, `existsUnique_fixedPoint_positive_cost`.
* `Papers.arxiv_2101_07926.exists_periodTwo_oscillation_of_overshoot`,
  `fig3_overshoot_and_periodTwo_witness`, `transient_herdImmunity_length_arbitrarily_long`.

## Source correspondence

* `Papst_etal_2021_flu-vaccine-decisions.tex` (`arXiv:2101.07926v1`):
  - Section 4.1 (``, Model predictions, `r > 0` regime):
    `vaccinationMap_lt_self_of_ge_threshold`, `no_fixedPoint_ge_herdImmunityThreshold`,
    `herdImmunity_consecutive_decay`, `exists_drop_below_herdImmunityThreshold`,
    `not_eventually_ge_herdImmunityThreshold`,
    `tendsto_vaccinationOrbit_lt_herdImmunityThreshold`.
  - Figure 2 (``, Region I & Region II):
    `existsUnique_fixedPoint_zero_efficacy`, `fixedPoint_positive_cost_bounds`,
    `existsUnique_fixedPoint_positive_cost`, `exists_periodTwo_oscillation_of_overshoot`.
  - Figure 3 (``, $\mathcal{R}_0 = 1.4, r = 0.55, s = 0.9$):
    `fig3_overshoot_and_periodTwo_witness`.
  - Figure 4 (``, $\mathcal{R}_0 = 1.4, p_0 = 0$):
    `transient_herdImmunity_length_arbitrarily_long`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter ODE Real Set
open scoped Topology

namespace Papers.arxiv_2101_07926

/-! ### 1. Impossibility of Lasting Herd Immunity (`r > 0`) -/

section NoLastingHerdImmunity

/-- When `0 < R₀`, `0 < r`, `s ∈ (0, 1]`, `p ∈ (0, 1]`, and `herdImmunityThreshold R₀ s ≤ p`, no
epidemic occurs and vaccination coverage strictly contracts: `vaccinationMap R₀ r s p = (1 - r) * p`
and `vaccinationMap R₀ r s p < p`. -/
theorem vaccinationMap_lt_self_of_ge_threshold {R₀ r s p : ℝ} (hR₀ : 0 < R₀) (hr : 0 < r)
    (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (hp_pos : 0 < p)
    (hpc : herdImmunityThreshold R₀ s ≤ p) :
    vaccinationMap R₀ r s p = (1 - r) * p ∧ vaccinationMap R₀ r s p < p := by
  have heq : vaccinationMap R₀ r s p = (1 - r) * p := vaccinationMap_eq_of_ge hR₀ hs hp hpc
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith

/-- For `1 < R₀`, `r ∈ (0, 1]`, `s ∈ (0, 1]`, and `p ∈ [0, 1]`, `vaccinationMap R₀ r s` has no
fixed point in `[herdImmunityThreshold R₀ s, 1]`. -/
theorem no_fixedPoint_ge_herdImmunityThreshold {R₀ r s p : ℝ} (hR₀ : 1 < R₀)
    (hr : r ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1)
    (hpc : herdImmunityThreshold R₀ s ≤ p) :
    vaccinationMap R₀ r s p ≠ p := by
  have hp_pos : 0 < p := (herdImmunityThreshold_pos hR₀ hs.1).trans_le hpc
  exact (vaccinationMap_lt_self_of_ge_threshold (zero_lt_one.trans hR₀) hr.1 hs hp hp_pos hpc).2.ne

/-- If `vaccinationOrbit R₀ r s p₀ (n + k) ≥ herdImmunityThreshold R₀ s` for all `k < m`, then
coverage decays geometrically over those `m` steps:
`vaccinationOrbit R₀ r s p₀ (n + m) = (1 - r) ^ m * vaccinationOrbit R₀ r s p₀ n`. -/
theorem herdImmunity_consecutive_decay {R₀ r s p₀ : ℝ} (hR₀ : 0 < R₀)
    (hr : r ∈ Icc 0 1) (hs : s ∈ Ioc 0 1) (hp₀ : p₀ ∈ Icc 0 1) (n m : ℕ)
    (hge : ∀ k < m, herdImmunityThreshold R₀ s ≤ vaccinationOrbit R₀ r s p₀ (n + k)) :
    vaccinationOrbit R₀ r s p₀ (n + m) = (1 - r) ^ m * vaccinationOrbit R₀ r s p₀ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : vaccinationOrbit R₀ r s p₀ (n + (m + 1)) =
        vaccinationMap R₀ r s (vaccinationOrbit R₀ r s p₀ (n + m)) := by
      rw [← Nat.add_assoc, vaccinationOrbit_succ]
    have hmem : vaccinationOrbit R₀ r s p₀ (n + m) ∈ Icc 0 1 :=
      vaccinationOrbit_mem_unitInterval hR₀ hr ⟨hs.1.le, hs.2⟩ hp₀ (n + m)
    have hge_m : herdImmunityThreshold R₀ s ≤ vaccinationOrbit R₀ r s p₀ (n + m) :=
      hge m (Nat.lt_succ_self m)
    rw [hstep, vaccinationMap_eq_of_ge hR₀ hs hmem hge_m,
      ih fun k hk ↦ hge k (Nat.lt_succ_of_lt hk), pow_succ']
    ring

/-- For `1 < R₀`, `r ∈ (0, 1]`, `s ∈ (0, 1]`, `p₀ ∈ [0, 1]`, and any year `n`, there exists
`m : ℕ` such that `vaccinationOrbit R₀ r s p₀ (n + m) < herdImmunityThreshold R₀ s`. -/
theorem exists_drop_below_herdImmunityThreshold {R₀ r s p₀ : ℝ} (hR₀ : 1 < R₀)
    (hr : r ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) (hp₀ : p₀ ∈ Icc 0 1) (n : ℕ) :
    ∃ m : ℕ, vaccinationOrbit R₀ r s p₀ (n + m) < herdImmunityThreshold R₀ s := by
  by_contra h
  push Not at h
  have hpc_pos : 0 < herdImmunityThreshold R₀ s := herdImmunityThreshold_pos hR₀ hs.1
  have hpow : Tendsto (fun m : ℕ ↦ (1 - r) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr.2) (sub_lt_self 1 hr.1)
  have hmul : Tendsto (fun m : ℕ ↦ (1 - r) ^ m * vaccinationOrbit R₀ r s p₀ n) atTop (𝓝 0) := by
    simpa using hpow.mul_const (vaccinationOrbit R₀ r s p₀ n)
  obtain ⟨m, hm⟩ := (hmul.eventually (eventually_lt_nhds hpc_pos)).exists
  have hdec := herdImmunity_consecutive_decay (zero_lt_one.trans hR₀) ⟨hr.1.le, hr.2⟩ hs hp₀ n m
    fun k _ ↦ h k
  linarith [h m]

/-- When `1 < R₀`, `r ∈ (0, 1]`, `s ∈ (0, 1]`, and `p₀ ∈ [0, 1]`, a trajectory cannot remain at or
above `herdImmunityThreshold R₀ s` from some year onward. -/
theorem not_eventually_ge_herdImmunityThreshold {R₀ r s p₀ : ℝ} (hR₀ : 1 < R₀)
    (hr : r ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) (hp₀ : p₀ ∈ Icc 0 1) :
    ¬ (∀ᶠ n in atTop, herdImmunityThreshold R₀ s ≤ vaccinationOrbit R₀ r s p₀ n) := by
  intro hev
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨m, hm⟩ := exists_drop_below_herdImmunityThreshold hR₀ hr hs hp₀ N
  linarith [hN (N + m) (Nat.le_add_right N m)]

/-- If `vaccinationOrbit R₀ r s p₀` converges to `L` under `1 < R₀`, `r ∈ (0, 1]`, `s ∈ (0, 1]`,
and `p₀ ∈ [0, 1]`, then `L ∈ [0, 1]`, `vaccinationMap R₀ r s L = L`, and
`L < herdImmunityThreshold R₀ s`. -/
theorem tendsto_vaccinationOrbit_lt_herdImmunityThreshold {R₀ r s p₀ L : ℝ} (hR₀ : 1 < R₀)
    (hr : r ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) (hp₀ : p₀ ∈ Icc 0 1)
    (hL : Tendsto (vaccinationOrbit R₀ r s p₀) atTop (𝓝 L)) :
    L ∈ Icc 0 1 ∧ vaccinationMap R₀ r s L = L ∧ L < herdImmunityThreshold R₀ s := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hr_cc : r ∈ Icc 0 1 := ⟨hr.1.le, hr.2⟩
  have hs_cc : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  have horb_mem : ∀ n : ℕ, vaccinationOrbit R₀ r s p₀ n ∈ Icc 0 1 :=
    vaccinationOrbit_mem_unitInterval hR₀_pos hr_cc hs_cc hp₀
  have hL_mem : L ∈ Icc 0 1 := isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall horb_mem)
  have hcont : ContinuousWithinAt (vaccinationMap R₀ r s) (Icc 0 1) L :=
    continuousOn_vaccinationMap hR₀_pos hs_cc L hL_mem
  have hmap_tend : Tendsto (fun n ↦ vaccinationMap R₀ r s (vaccinationOrbit R₀ r s p₀ n))
      atTop (𝓝 (vaccinationMap R₀ r s L)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hL, Eventually.of_forall horb_mem⟩)
  have hshift : Tendsto (fun n ↦ vaccinationOrbit R₀ r s p₀ (n + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hmap_tend' : Tendsto (fun n ↦ vaccinationOrbit R₀ r s p₀ (n + 1))
      atTop (𝓝 (vaccinationMap R₀ r s L)) := by
    simpa only [vaccinationOrbit_succ] using hmap_tend
  have hfix : vaccinationMap R₀ r s L = L := tendsto_nhds_unique hmap_tend' hshift
  have hlt : L < herdImmunityThreshold R₀ s := by
    by_contra hle
    push Not at hle
    exact no_fixedPoint_ge_herdImmunityThreshold hR₀ hr hs hL_mem hle hfix
  exact ⟨hL_mem, hfix, hlt⟩

end NoLastingHerdImmunity

/-! ### 2. Unique Sub-Threshold Fixed Point (`r > 0`, Region I) -/

section UniqueSubThresholdFixedPoint

/-- Boundary case `s = 0` (Figure 2, left edge): when `1 < R₀` and `r ∈ (0, 1]`, the map
`vaccinationMap R₀ r 0` has a unique fixed point in `[0, 1]`, given explicitly by
`sirFinalSize R₀ 0 / (sirFinalSize R₀ 0 * (2 - r) + r) ∈ (0, 1)`. -/
theorem existsUnique_fixedPoint_zero_efficacy {R₀ r : ℝ} (hR₀ : 1 < R₀) (hr : r ∈ Ioc 0 1) :
    ∃! p : ℝ, p ∈ Icc 0 1 ∧ vaccinationMap R₀ r 0 p = p := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  set f₀ : ℝ := sirFinalSize R₀ 0
  have hf₀_pos : 0 < f₀ :=
    (sirFinalSize_pos_iff hR₀_pos ⟨le_rfl, zero_le_one⟩).mpr (by linarith)
  have hf₀_lt : f₀ < 1 := by
    simpa [f₀] using sirFinalSize_lt_sub_one hR₀_pos ⟨le_rfl, zero_lt_one⟩
  set denom : ℝ := f₀ * (2 - r) + r
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    nlinarith [hr.1, hr.2]
  have hiff : ∀ p : ℝ, vaccinationMap R₀ r 0 p = p ↔ p = f₀ / denom := by
    intro p
    have hf_eq : infectedSusceptibleFrac R₀ 0 p = f₀ := by
      rw [infectedSusceptibleFrac_eq_div (by norm_num : (0 : ℝ) * p < 1)]
      simp [f₀]
    have hsub : vaccinationMap R₀ r 0 p - p = f₀ - denom * p := by
      rw [vaccinationMap_sub_self, hf_eq]
      dsimp [denom]
      ring
    constructor
    · intro hfix
      have hz : f₀ - denom * p = 0 := by linarith [hsub]
      exact eq_div_of_mul_eq hdenom_pos.ne' (by linarith)
    · intro hp_eq
      have hmul : denom * p = f₀ := by
        rw [hp_eq]
        exact mul_div_cancel₀ f₀ hdenom_pos.ne'
      linarith [hsub]
  refine ⟨f₀ / denom, ⟨⟨div_nonneg hf₀_pos.le hdenom_pos.le, ?_⟩, (hiff _).mpr rfl⟩, ?_⟩
  · rw [div_le_one hdenom_pos]
    dsimp [denom]
    nlinarith [hr.1, hr.2]
  · intro p ⟨_, hp_fix⟩
    exact (hiff p).mp hp_fix

private lemma vaccinationMap_zero_pos {R₀ r s : ℝ} (hR₀ : 1 < R₀) :
    0 < vaccinationMap R₀ r s 0 := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hsub := vaccinationMap_sub_self R₀ r s 0
  have hf0 : infectedSusceptibleFrac R₀ s 0 = sirFinalSize R₀ 0 := by
    rw [infectedSusceptibleFrac_eq_div (by norm_num : s * (0 : ℝ) < 1)]
    simp
  have hpos : 0 < sirFinalSize R₀ 0 :=
    (sirFinalSize_pos_iff hR₀_pos ⟨le_rfl, zero_le_one⟩).mpr (by linarith)
  linarith

private lemma vaccinationMap_one_lt_one {R₀ r s : ℝ} (hR₀ : 1 < R₀)
    (hr : r ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) :
    vaccinationMap R₀ r s 1 < 1 := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hs_cc : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  have hp_cc : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hf_nn : 0 ≤ infectedSusceptibleFrac R₀ s 1 :=
    infectedSusceptibleFrac_nonneg hR₀_pos hs_cc hp_cc
  have hf_lt : infectedSusceptibleFrac R₀ s 1 < 1 :=
    infectedSusceptibleFrac_lt_one hR₀_pos hs_cc hp_cc
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  rw [vaccinationMap_def]
  have h1 : (1 - infectedSusceptibleFrac R₀ s 1) * (1 - r) * (1 - s) * 1 ≤
      1 * (1 - r) * (1 - s) * 1 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) h1r) h1s) zero_le_one
  linarith [hr.1]

/-- Any fixed point `p ∈ [0, 1]` of `vaccinationMap R₀ r s` for `1 < R₀`, `r ∈ (0, 1]`, and
`s ∈ (0, 1]` lies strictly inside `(0, min 1 (herdImmunityThreshold R₀ s))`. -/
theorem fixedPoint_positive_cost_bounds {R₀ r s p : ℝ} (hR₀ : 1 < R₀)
    (hr : r ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1)
    (hfix : vaccinationMap R₀ r s p = p) :
    0 < p ∧ p < min 1 (herdImmunityThreshold R₀ s) := by
  have hp_pos : 0 < p := by
    rcases eq_or_lt_of_le hp.1 with rfl | hpos
    · linarith [vaccinationMap_zero_pos (r := r) (s := s) hR₀]
    · exact hpos
  have hp_lt_one : p < 1 := by
    rcases eq_or_lt_of_le hp.2 with rfl | hlt
    · linarith [vaccinationMap_one_lt_one hR₀ hr hs]
    · exact hlt
  have hp_lt_pc : p < herdImmunityThreshold R₀ s := by
    by_contra hle
    push Not at hle
    exact no_fixedPoint_ge_herdImmunityThreshold hR₀ hr hs hp hle hfix
  exact ⟨hp_pos, lt_min hp_lt_one hp_lt_pc⟩

/-- **Existence and uniqueness of the sub-threshold fixed point** (Section 4.1, Region I):
for `1 < R₀`, `r ∈ (0, 1]`, and `s ∈ (0, 1]`, `vaccinationMap R₀ r s` has a unique fixed point in
`[0, 1]`. -/
theorem existsUnique_fixedPoint_positive_cost {R₀ r s : ℝ} (hR₀ : 1 < R₀)
    (hr : r ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) :
    ∃! p : ℝ, p ∈ Icc 0 1 ∧ vaccinationMap R₀ r s p = p := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hs_cc : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  set c : ℝ := min 1 (herdImmunityThreshold R₀ s)
  have hc_pos : 0 < c := lt_min zero_lt_one (herdImmunityThreshold_pos hR₀ hs.1)
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_le_pc : c ≤ herdImmunityThreshold R₀ s := min_le_right _ _
  let g : ℝ → ℝ := fun p ↦ vaccinationMap R₀ r s p - p
  have hg_cont : ContinuousOn g (Icc 0 c) :=
    ((continuousOn_vaccinationMap hR₀_pos hs_cc).sub continuousOn_id).mono
      (Icc_subset_Icc_right hc_le_one)
  have hg0 : 0 < g 0 := by
    dsimp [g]
    linarith [vaccinationMap_zero_pos (r := r) (s := s) hR₀]
  have hgc : g c < 0 := by
    dsimp [g]
    rcases le_total (herdImmunityThreshold R₀ s) 1 with hpc1 | h1pc
    · have hc_eq : c = herdImmunityThreshold R₀ s := min_eq_right hpc1
      have hc_mem : c ∈ Icc 0 1 := ⟨hc_pos.le, hc_le_one⟩
      have hlt := (vaccinationMap_lt_self_of_ge_threshold hR₀_pos hr.1 hs hc_mem hc_pos
        (hc_eq ▸ le_rfl)).2
      linarith
    · have hc_eq : c = 1 := min_eq_left h1pc
      rw [hc_eq]
      linarith [vaccinationMap_one_lt_one hR₀ hr hs]
  obtain ⟨p₀, hp₀_c, hgp₀⟩ := intermediate_value_Icc' hc_pos.le hg_cont ⟨hgc.le, hg0.le⟩
  have hp₀_mem : p₀ ∈ Icc 0 1 := ⟨hp₀_c.1, hp₀_c.2.trans hc_le_one⟩
  have hp₀_fix : vaccinationMap R₀ r s p₀ = p₀ := sub_eq_zero.mp hgp₀
  refine ⟨p₀, ⟨hp₀_mem, hp₀_fix⟩, ?_⟩
  intro p ⟨hp_mem, hp_fix⟩
  by_contra hne
  suffices hmono : ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 →
      vaccinationMap R₀ r s a = a → vaccinationMap R₀ r s b = b → a < b → False by
    rcases lt_trichotomy p p₀ with hlt | rfl | hgt
    · exact hmono p p₀ hp_mem hp₀_mem hp_fix hp₀_fix hlt
    · exact hne rfl
    · exact hmono p₀ p hp₀_mem hp_mem hp₀_fix hp_fix hgt
  intro a b ha hb ha_fix hb_fix hab
  obtain ⟨ha_pos, ha_lt_c⟩ := fixedPoint_positive_cost_bounds hR₀ hr hs ha ha_fix
  obtain ⟨hb_pos, hb_lt_c⟩ := fixedPoint_positive_cost_bounds hR₀ hr hs hb hb_fix
  set α : ℝ := 1 + (1 - r) * (1 - s)
  have heq_a : infectedSusceptibleFrac R₀ s a * (1 - α * a) = r * a := by
    have hsub := vaccinationMap_sub_self R₀ r s a
    rw [ha_fix, sub_self] at hsub
    dsimp [α]
    linarith
  have heq_b : infectedSusceptibleFrac R₀ s b * (1 - α * b) = r * b := by
    have hsub := vaccinationMap_sub_self R₀ r s b
    rw [hb_fix, sub_self] at hsub
    dsimp [α]
    linarith
  have hfb_pos : 0 < infectedSusceptibleFrac R₀ s b :=
    infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hb (hb_lt_c.trans_le hc_le_pc)
  have ha_mem_c : a ∈ Icc 0 (min 1 (herdImmunityThreshold R₀ s)) := ⟨ha.1, ha_lt_c.le⟩
  have hb_mem_c : b ∈ Icc 0 (min 1 (herdImmunityThreshold R₀ s)) := ⟨hb.1, hb_lt_c.le⟩
  have hfb_lt_fa : infectedSusceptibleFrac R₀ s b < infectedSusceptibleFrac R₀ s a :=
    infectedSusceptibleFrac_strictAntiOn hR₀ hs ha_mem_c hb_mem_c hab
  have h1ab_pos : 0 < 1 - α * b := by
    by_contra hle
    push Not at hle
    have h1 : infectedSusceptibleFrac R₀ s b * (1 - α * b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfb_pos.le hle
    have h2 : 0 < r * b := mul_pos hr.1 hb_pos
    linarith
  have hdiv_a : infectedSusceptibleFrac R₀ s a * (1 / a - α) = r := by
    have h1 : (1 - α * a) / a = 1 / a - α := by field_simp [ha_pos.ne']
    calc infectedSusceptibleFrac R₀ s a * (1 / a - α)
      _ = (infectedSusceptibleFrac R₀ s a * (1 - α * a)) / a := by rw [← h1]; ring
      _ = (r * a) / a := by rw [heq_a]
      _ = r := mul_div_cancel_right₀ r ha_pos.ne'
  have hdiv_b : infectedSusceptibleFrac R₀ s b * (1 / b - α) = r := by
    have h1 : (1 - α * b) / b = 1 / b - α := by field_simp [hb_pos.ne']
    calc infectedSusceptibleFrac R₀ s b * (1 / b - α)
      _ = (infectedSusceptibleFrac R₀ s b * (1 - α * b)) / b := by rw [← h1]; ring
      _ = (r * b) / b := by rw [heq_b]
      _ = r := mul_div_cancel_right₀ r hb_pos.ne'
  have hterm_b_pos : 0 < 1 / b - α := by
    have h1 : 1 / b - α = (1 - α * b) / b := by field_simp [hb_pos.ne']
    rw [h1]
    exact div_pos h1ab_pos hb_pos
  have hterm_lt : 1 / b - α < 1 / a - α :=
    sub_lt_sub_right (one_div_lt_one_div_of_lt ha_pos hab) α
  have hstrict : infectedSusceptibleFrac R₀ s b * (1 / b - α) <
      infectedSusceptibleFrac R₀ s a * (1 / a - α) :=
    mul_lt_mul'' hfb_lt_fa hterm_lt hfb_pos.le hterm_b_pos.le
  linarith

end UniqueSubThresholdFixedPoint

/-! ### 3. Biennial Oscillations & Concrete Witnesses (Figures 2, 3, and 4) -/

section OscillationsAndWitnesses

/-- **Existence of an exact period-2 oscillation straddling herd immunity** (Section 4.1,
Region II, Figures 2 & 3): when `1 < R₀`, `r ∈ (0, 1)`, `s ∈ (0, 1]`,
`herdImmunityThreshold R₀ s < 1`, and dropping from `p_crit` to `(1 - r) * p_crit` produces an
epidemic large enough to overshoot `p_crit` in the following year, there exist `p₁, p₂ ∈ [0, 1]`
with `p₁ = (1 - r) * p₂ < herdImmunityThreshold R₀ s < p₂`, `vaccinationMap R₀ r s p₁ = p₂`, and
`vaccinationMap R₀ r s p₂ = p₁`. -/
theorem exists_periodTwo_oscillation_of_overshoot {R₀ r s : ℝ} (hR₀ : 1 < R₀)
    (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioc 0 1) (hpc1 : herdImmunityThreshold R₀ s < 1)
    (h_over : herdImmunityThreshold R₀ s <
      vaccinationMap R₀ r s ((1 - r) * herdImmunityThreshold R₀ s)) :
    ∃ p₁ p₂ : ℝ,
      p₁ ∈ Icc 0 1 ∧ p₂ ∈ Icc 0 1 ∧
      p₁ < herdImmunityThreshold R₀ s ∧ herdImmunityThreshold R₀ s < p₂ ∧
      vaccinationMap R₀ r s p₁ = p₂ ∧ vaccinationMap R₀ r s p₂ = p₁ ∧
      p₁ = (1 - r) * p₂ ∧ p₁ ≠ p₂ := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hr_cc : r ∈ Icc 0 1 := ⟨hr.1.le, hr.2.le⟩
  have hs_cc : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  set pc : ℝ := herdImmunityThreshold R₀ s
  have hpc_pos : 0 < pc := herdImmunityThreshold_pos hR₀ hs.1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have h1r_lt : 1 - r < 1 := sub_lt_self 1 hr.1
  set q₀ : ℝ := (1 - r) * pc
  have hq₀_pos : 0 < q₀ := mul_pos h1r_pos hpc_pos
  have hq₀_lt_pc : q₀ < pc := mul_lt_of_lt_one_left hpc_pos h1r_lt
  have hsub_unit : Icc q₀ pc ⊆ Icc 0 1 := Icc_subset_Icc hq₀_pos.le hpc1.le
  let H : ℝ → ℝ := fun q ↦ (1 - r) * vaccinationMap R₀ r s q - q
  have hH_cont : ContinuousOn H (Icc q₀ pc) :=
    ((continuousOn_const.mul (continuousOn_vaccinationMap hR₀_pos hs_cc)).sub
      continuousOn_id).mono hsub_unit
  have hH_q₀ : 0 < H q₀ := by
    dsimp [H]
    have hmul : (1 - r) * pc < (1 - r) * vaccinationMap R₀ r s q₀ :=
      mul_lt_mul_of_pos_left h_over h1r_pos
    dsimp [q₀]
    linarith
  have hH_pc : H pc < 0 := by
    dsimp [H]
    have hpc_mem : pc ∈ Icc 0 1 := ⟨hpc_pos.le, hpc1.le⟩
    rw [vaccinationMap_eq_of_ge hR₀_pos hs hpc_mem le_rfl]
    nlinarith
  obtain ⟨p₁, hp₁_Icc, hHp₁⟩ := intermediate_value_Icc' hq₀_lt_pc.le hH_cont ⟨hH_pc.le, hH_q₀.le⟩
  have hp₁_ne_q₀ : p₁ ≠ q₀ := fun h ↦ by rw [h] at hHp₁; linarith
  have hp₁_ne_pc : p₁ ≠ pc := fun h ↦ by rw [h] at hHp₁; linarith
  have hq₀_lt_p₁ : q₀ < p₁ := lt_of_le_of_ne hp₁_Icc.1 (Ne.symm hp₁_ne_q₀)
  have hp₁_lt_pc : p₁ < pc := lt_of_le_of_ne hp₁_Icc.2 hp₁_ne_pc
  have hp₁_mem : p₁ ∈ Icc 0 1 := hsub_unit hp₁_Icc
  set p₂ : ℝ := vaccinationMap R₀ r s p₁
  have hp₂_mem : p₂ ∈ Icc 0 1 := vaccinationMap_mem_unitInterval hR₀_pos hr_cc hs_cc hp₁_mem
  have hp₁_eq : p₁ = (1 - r) * p₂ := by
    dsimp [H, p₂] at hHp₁
    linarith
  have hpc_lt_p₂ : pc < p₂ := by
    have hmul : (1 - r) * pc < (1 - r) * p₂ := by
      dsimp [q₀] at hq₀_lt_p₁
      linarith
    exact lt_of_mul_lt_mul_left hmul h1r_pos.le
  have hp₂_map : vaccinationMap R₀ r s p₂ = p₁ := by
    rw [vaccinationMap_eq_of_ge hR₀_pos hs hp₂_mem hpc_lt_p₂.le, ← hp₁_eq]
  exact ⟨p₁, p₂, hp₁_mem, hp₂_mem, hp₁_lt_pc, hpc_lt_p₂, rfl, hp₂_map, hp₁_eq,
    (hp₁_lt_pc.trans hpc_lt_p₂).ne⟩

private lemma one_add_add_sq_add_cube_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t ≤ Real.exp t := fun t _ ↦ by
    linarith [Real.add_one_le_exp t]
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    let g : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
    have hg_cont : Continuous g := by fun_prop
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.exp u - (1 + u)) u := by
      intro u
      have hd := (Real.hasDerivAt_exp u).sub
        (((hasDerivAt_const u 1).add (hasDerivAt_id' u)).add
          (((hasDerivAt_id' u).pow 2).div_const 2))
      convert hd using 1
      ring
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont.continuousOn
        (fun u _ ↦ (hg_deriv u).hasDerivWithinAt) fun u hu ↦ by
          rw [interior_Ici] at hu
          linarith [h1 u hu.le]
    have h0t := hg_mono le_rfl ht ht
    dsimp [g] at h0t
    rw [Real.exp_zero] at h0t
    linarith
  let g₃ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
  have hg₃_cont : Continuous g₃ := by fun_prop
  have hg₃_deriv : ∀ u : ℝ, HasDerivAt g₃ (Real.exp u - (1 + u + u ^ 2 / 2)) u := by
    intro u
    have hd := (Real.hasDerivAt_exp u).sub
      ((((hasDerivAt_const u 1).add (hasDerivAt_id' u)).add
        (((hasDerivAt_id' u).pow 2).div_const 2)).add
        (((hasDerivAt_id' u).pow 3).div_const 6))
    convert hd using 1
    ring
  have hg₃_mono : MonotoneOn g₃ (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg₃_cont.continuousOn
      (fun u _ ↦ (hg₃_deriv u).hasDerivWithinAt) fun u hu ↦ by
        rw [interior_Ici] at hu
        linarith [h2 u hu.le]
  have h0x := hg₃_mono le_rfl hx hx
  dsimp [g₃] at h0x
  rw [Real.exp_zero] at h0x
  linarith

private lemma one_add_add_sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := one_add_add_sq_add_cube_le_exp hx
  have hcube : 0 ≤ x ^ 3 / 6 := by positivity
  linarith

/-- **Concrete Figure 3 period-2 witness**: at `R₀ = 7 / 5`, `r = 11 / 20`, `s = 9 / 10`, the
critical vaccination threshold is `20 / 63 < 1`, the overshoot condition holds at
`(1 - 11 / 20) * (20 / 63) = 1 / 7`, and there exists an exact period-2 orbit `(p₁, p₂)` in
`[0, 1]` straddling `20 / 63` (`p₁ = (9 / 20) * p₂ < 20 / 63 < p₂`). -/
theorem fig3_overshoot_and_periodTwo_witness :
    herdImmunityThreshold (7 / 5) (9 / 10) = 20 / 63 ∧
      20 / 63 <
        vaccinationMap (7 / 5) (11 / 20) (9 / 10)
          ((1 - 11 / 20) * herdImmunityThreshold (7 / 5) (9 / 10)) ∧
      ∃ p₁ p₂ : ℝ,
        p₁ ∈ Icc 0 1 ∧ p₂ ∈ Icc 0 1 ∧
        p₁ < 20 / 63 ∧ 20 / 63 < p₂ ∧
        vaccinationMap (7 / 5) (11 / 20) (9 / 10) p₁ = p₂ ∧
        vaccinationMap (7 / 5) (11 / 20) (9 / 10) p₂ = p₁ ∧
        p₁ = (9 / 20) * p₂ ∧ p₁ ≠ p₂ := by
  have hpc : herdImmunityThreshold (7 / 5) (9 / 10) = 20 / 63 := by
    rw [herdImmunityThreshold_def]
    norm_num
  have hq₀_eq : (1 - (11 / 20 : ℝ)) * (20 / 63) = 1 / 7 := by norm_num
  set f : ℝ := infectedSusceptibleFrac (7 / 5) (9 / 10) (1 / 7)
  have hf_div : f = sirFinalSize (7 / 5) (9 / 70) / (61 / 70) := by
    dsimp [f]
    rw [infectedSusceptibleFrac_eq_div (by norm_num : (9 / 10 : ℝ) * (1 / 7) < 1)]
    norm_num
  have hf_gt : 3 / 10 < f := by
    let ψ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-(61 / 50) * t) - t
    have hψ_cont : Continuous ψ := by fun_prop
    have hψ_lo : 0 < ψ (3 / 10) := by
      dsimp [ψ]
      have hexp_ge : 10 / 7 < Real.exp (183 / 500) := by
        have hq := one_add_add_sq_div_two_le_exp (x := 183 / 500) (by norm_num)
        linarith [show (10 / 7 : ℝ) < 1 + 183 / 500 + (183 / 500) ^ 2 / 2 by norm_num]
      have hexp_neg : Real.exp (-(61 / 50) * (3 / 10)) < 7 / 10 := by
        have hrew : -(61 / 50 : ℝ) * (3 / 10) = -(183 / 500) := by norm_num
        rw [hrew, Real.exp_neg]
        have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 10 / 7) hexp_ge
        linarith [show (10 / 7 : ℝ)⁻¹ = 7 / 10 by norm_num]
      linarith
    have hψ_hi : ψ 1 < 0 := by
      dsimp [ψ]
      linarith [exp_pos (-(61 / 50) * 1)]
    obtain ⟨f', hf'_mem, hψf'⟩ :=
      intermediate_value_Icc' (by norm_num : (3 / 10 : ℝ) ≤ 1) hψ_cont.continuousOn
        ⟨hψ_hi.le, hψ_lo.le⟩
    have hf'_gt : 3 / 10 < f' := by
      refine lt_of_le_of_ne hf'_mem.1 fun h ↦ ?_
      rw [← h] at hψf'
      linarith
    have hf'_pos : 0 < f' := by linarith
    set y' : ℝ := (61 / 70) * f'
    have hy'_pos : 0 < y' := mul_pos (by norm_num) hf'_pos
    have hy'_eq : y' = (1 - 9 / 70) * (1 - Real.exp (-(7 / 5) * y')) := by
      have hf'_eq : f' = 1 - Real.exp (-(61 / 50) * f') := by
        dsimp [ψ] at hψf'
        linarith
      have harg : -(61 / 50 : ℝ) * f' = -(7 / 5) * y' := by
        dsimp [y']
        ring
      rw [harg] at hf'_eq
      calc y' = (61 / 70) * f' := rfl
        _ = (1 - 9 / 70) * (1 - Real.exp (-(7 / 5) * y')) := by
          rw [hf'_eq]
          norm_num
    have hy'_sir : y' = sirFinalSize (7 / 5) (9 / 70) :=
      (sirFinalSize_unique_pos (by norm_num) ⟨by norm_num, by norm_num⟩ hy'_pos hy'_eq).2
    have hf_eq_f' : f = f' := by
      rw [hf_div, ← hy'_sir]
      dsimp [y']
      ring
    linarith
  have h_over : 20 / 63 <
      vaccinationMap (7 / 5) (11 / 20) (9 / 10)
        ((1 - 11 / 20) * herdImmunityThreshold (7 / 5) (9 / 10)) := by
    rw [hpc, hq₀_eq, vaccinationMap_def]
    dsimp [f] at hf_gt
    linarith
  have h_over' : herdImmunityThreshold (7 / 5) (9 / 10) <
      vaccinationMap (7 / 5) (11 / 20) (9 / 10)
        ((1 - 11 / 20) * herdImmunityThreshold (7 / 5) (9 / 10)) := by
    conv_lhs => rw [hpc]
    exact h_over
  obtain ⟨p₁, p₂, hp₁, hp₂, hlt₁, hlt₂, hmap₁, hmap₂, hrel, hne⟩ :=
    exists_periodTwo_oscillation_of_overshoot (R₀ := 7 / 5) (r := 11 / 20) (s := 9 / 10)
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by rw [hpc]; norm_num) h_over'
  rw [hpc] at hlt₁ hlt₂
  have hrel' : p₁ = (9 / 20) * p₂ := by linarith
  exact ⟨hpc, h_over, p₁, p₂, hp₁, hp₂, hlt₁, hlt₂, hmap₁, hmap₂, hrel', hne⟩

private lemma sirFinalSize_seven_fifths_zero_gt_half :
    1 / 2 < sirFinalSize (7 / 5) 0 := by
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-(7 / 5) * t) - t
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_lo : 0 < φ (1 / 2) := by
    dsimp [φ]
    have hexp_ge : 2 < Real.exp (7 / 10) := by
      have hc := one_add_add_sq_add_cube_le_exp (x := 7 / 10) (by norm_num)
      linarith [show (2 : ℝ) < 1 + 7 / 10 + (7 / 10) ^ 2 / 2 + (7 / 10) ^ 3 / 6 by norm_num]
    have hexp_neg : Real.exp (-(7 / 5) * (1 / 2)) < 1 / 2 := by
      have hrew : -(7 / 5 : ℝ) * (1 / 2) = -(7 / 10) := by norm_num
      rw [hrew, Real.exp_neg]
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hexp_ge
      linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    linarith
  have hφ_hi : φ 1 < 0 := by
    dsimp [φ]
    linarith [exp_pos (-(7 / 5) * 1)]
  obtain ⟨y', hy'_mem, hφy'⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hφ_cont.continuousOn
      ⟨hφ_hi.le, hφ_lo.le⟩
  have hy'_gt : 1 / 2 < y' := by
    refine lt_of_le_of_ne hy'_mem.1 fun h ↦ ?_
    rw [← h] at hφy'
    linarith
  have hy'_eq : y' = (1 - 0) * (1 - Real.exp (-(7 / 5) * y')) := by
    dsimp [φ] at hφy'
    linarith
  have hy'_sir : y' = sirFinalSize (7 / 5) 0 :=
    (sirFinalSize_unique_pos (by norm_num) ⟨le_rfl, zero_le_one⟩ (by linarith) hy'_eq).2
  linarith

/-- **Arbitrarily long transient herd immunity** (Section 4.1 & Figure 4): at `R₀ = 7 / 5`,
`s = 3 / 5` (`herdImmunityThreshold (7 / 5) (3 / 5) = 10 / 21`), and `p₀ = 0`, for every target
number of years `N : ℕ` there exists `r₀ ∈ (0, 1]` such that for every `r ∈ (0, r₀)` the
trajectory stays strictly above `herdImmunityThreshold (7 / 5) (3 / 5)` for all years
`k ∈ Finset.Icc 1 N` before eventually dropping below `herdImmunityThreshold (7 / 5) (3 / 5)` at
some year `m > N`. -/
theorem transient_herdImmunity_length_arbitrarily_long (N : ℕ) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioo 0 r₀,
      (∀ k ∈ Finset.Icc 1 N,
        herdImmunityThreshold (7 / 5) (3 / 5) < vaccinationOrbit (7 / 5) r (3 / 5) 0 k) ∧
      (∃ m : ℕ, N < m ∧
        vaccinationOrbit (7 / 5) r (3 / 5) 0 m < herdImmunityThreshold (7 / 5) (3 / 5)) := by
  have hpc : herdImmunityThreshold (7 / 5) (3 / 5) = 10 / 21 := by
    rw [herdImmunityThreshold_def]
    norm_num
  have hphi0 : 1 / 2 < sirFinalSize (7 / 5) 0 := sirFinalSize_seven_fifths_zero_gt_half
  let g : ℝ → ℝ := fun r ↦ (1 - r) ^ N * (1 / 2)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : 10 / 21 < g 0 := by
    dsimp [g]
    norm_num
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
    (g 0 - 10 / 21) (sub_pos.mpr hg0)
  set r₀ : ℝ := min 1 (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (half_pos hδ_pos)
  refine ⟨r₀, ⟨hr₀_pos, min_le_left _ _⟩, fun r hr ↦ ?_⟩
  have hr_lt1 : r < 1 := hr.2.trans_le (min_le_left _ _)
  have hr_unit : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr_lt1.le⟩
  have hr_dist : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
  have hgr_gt : 10 / 21 < (1 - r) ^ N * (1 / 2) := by
    have hd := hδ hr_dist
    rw [Real.dist_eq, abs_lt] at hd
    dsimp [g] at hd
    linarith [hd.1]
  have horb1 : vaccinationOrbit (7 / 5) r (3 / 5) 0 1 = sirFinalSize (7 / 5) 0 := by
    rw [vaccinationOrbit_succ, vaccinationOrbit_zero, vaccinationMap_def,
      infectedSusceptibleFrac_eq_div (by norm_num : (3 / 5 : ℝ) * 0 < 1)]
    simp
  have hstay : ∀ j : ℕ, j < N →
      10 / 21 < vaccinationOrbit (7 / 5) r (3 / 5) 0 (1 + j) ∧
        vaccinationOrbit (7 / 5) r (3 / 5) 0 (1 + j) =
          (1 - r) ^ j * vaccinationOrbit (7 / 5) r (3 / 5) 0 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.add_zero, pow_zero, one_mul, horb1]
      exact ⟨by linarith, rfl⟩
    | succ j ih =>
      intro hjN
      obtain ⟨hprev_gt, hprev_eq⟩ := ih (Nat.lt_of_succ_lt hjN)
      have hstep : vaccinationOrbit (7 / 5) r (3 / 5) 0 (1 + (j + 1)) =
          vaccinationMap (7 / 5) r (3 / 5) (vaccinationOrbit (7 / 5) r (3 / 5) 0 (1 + j)) := by
        rw [← Nat.add_assoc, vaccinationOrbit_succ]
      have hmem : vaccinationOrbit (7 / 5) r (3 / 5) 0 (1 + j) ∈ Icc 0 1 :=
        vaccinationOrbit_mem_unitInterval (by norm_num) ⟨hr.1.le, hr_lt1.le⟩
          ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ (1 + j)
      have heq : vaccinationOrbit (7 / 5) r (3 / 5) 0 (1 + (j + 1)) =
          (1 - r) ^ (j + 1) * vaccinationOrbit (7 / 5) r (3 / 5) 0 1 := by
        rw [hstep, vaccinationMap_eq_of_ge (by norm_num) ⟨by norm_num, by norm_num⟩ hmem
          (by rw [hpc]; exact hprev_gt.le), hprev_eq, pow_succ']
        ring
      have hpow_le : (1 - r) ^ N ≤ (1 - r) ^ (j + 1) :=
        pow_le_pow_of_le_one (sub_nonneg.mpr hr_lt1.le) (sub_le_self 1 hr.1.le) hjN.le
      have hpow_pos : 0 < (1 - r) ^ (j + 1) := pow_pos (sub_pos.mpr hr_lt1) _
      have hgt : 10 / 21 < vaccinationOrbit (7 / 5) r (3 / 5) 0 (1 + (j + 1)) := by
        rw [heq, horb1]
        have h1 : (1 - r) ^ N * (1 / 2) ≤ (1 - r) ^ (j + 1) * (1 / 2) :=
          mul_le_mul_of_nonneg_right hpow_le (by norm_num)
        have h2 : (1 - r) ^ (j + 1) * (1 / 2) < (1 - r) ^ (j + 1) * sirFinalSize (7 / 5) 0 :=
          mul_lt_mul_of_pos_left hphi0 hpow_pos
        linarith
      exact ⟨hgt, heq⟩
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hk
    have hk_eq : k = 1 + (k - 1) := by omega
    rw [hpc, hk_eq]
    exact (hstay (k - 1) (by omega)).1
  · obtain ⟨d, hd⟩ := exists_drop_below_herdImmunityThreshold (R₀ := 7 / 5) (r := r) (s := 3 / 5)
      (p₀ := 0) (by norm_num) hr_unit ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ (N + 1)
    exact ⟨N + 1 + d, by omega, hd⟩

end OscillationsAndWitnesses

end Papers.arxiv_2101_07926
