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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Analytical Criteria and Global Convergence in the Costless Regime ($r = 0$)

This module formalizes the complete zero-cost ($r = 0$) dynamical analysis of Papst, O'Keeffe,
and Strogatz (`arXiv:2101.07926v1`, Section 4.1, Figures 5–6, and the Appendix Equations
(A1)–(A7)):

1. **Fixed-point classification and threshold comparison (Equations (A1)–(A7))**:
   `subthresholdFixedPoint s = 1 / (2 - s)` ($p^*$),
   `criticalEfficacy R₀ = 1 - 1 / (2 * R₀ - 1)` ($s_{\mathrm{crit}}$), the ordering equivalence
   `subthresholdFixedPoint_lt_herdImmunityThreshold_iff` ($p^* < p_{\mathrm{crit}} \iff
   s < s_{\mathrm{crit}}$), the complete fixed-point characterization
   `vaccinationMap_zero_cost_fixedPoint_iff`, and forward invariance of the herd-immunity interval
   `[p_crit, 1]` (`herdImmunityInterval_fixed_and_trapped`).
2. **Regions II and III (immediate and one-step springboard herd immunity)**:
   `regionII_stays_at_initial` ($p_0 \ge p_{\mathrm{crit}}$) and
   `regionIII_springboard_herdImmunity` ($p_0 < p_{\mathrm{crit}} \le p_1$).
3. **Analytical monotonicity of the epidemic-to-threshold ratio**:
   rigorous calculus proofs that $H(f) = (-\ln(1 - f) - f) / f^2 > 1/2$ is strictly increasing on
   $(0, 1)$ (`one_half_lt_auxRatio`, `auxRatio_strictMonoOn`) and
   $Q(s, f) = H(f)(1 - (2 - s) f)$ is strictly decreasing on $(0, 1)$ for $s \in [0, 1]$
   (`one_sub_mul_auxRatio_strictAntiOn`).
4. **Unconditional global convergence in Region IV
   (`regionIV_monotone_tendsto_herdImmunityThreshold`)**:
   proof that whenever $s \ge s_{\mathrm{crit}}$, $p_0 < p_{\mathrm{crit}}$, and
   $p_1 < p_{\mathrm{crit}}$, the trajectory $(p_n)_{n \ge 0}$ is strictly increasing, stays
   strictly below $p_{\mathrm{crit}}$, and converges to the optimal herd-immunity threshold
   $p_{\mathrm{crit}}$.
5. **Global convergence in Region I, Figure 5 & 6 witnesses, and Appendix erratum**:
   geometric convergence to $p^*$ whenever $s < s_{\mathrm{crit}}$, $p_0 < p_{\mathrm{crit}}$, and
   $p_1 < p_{\mathrm{crit}}$ (`regionI_tendsto_subthresholdFixedPoint`), unconditional convergence
   for all $p_0 < p_{\mathrm{crit}}$ at the influenza estimate $\mathcal{R}_0 = 7/5$
   (`regionI_seven_fifths_unconditional`, Figure 5), concrete trajectories for Figure 6
   (`fig6_springboard_and_optimal_witness`), and the exact counterexample
   `appendix_regionI_overshoot_counterexample` to the Appendix's unguarded Region I claim.

## Main declarations

* `Papers.arxiv_2101_07926.subthresholdFixedPoint`, `subthresholdFixedPoint_def`,
  `criticalEfficacy`, `criticalEfficacy_def`, `criticalEfficacy_mem_Ioo`,
  `subthresholdFixedPoint_mem_Ioo`, `subthresholdFixedPoint_mem_unit_Ioo`,
  `subthresholdFixedPoint_lt_herdImmunityThreshold_iff`,
  `herdImmunityThreshold_le_subthresholdFixedPoint_iff`,
  `herdImmunityThreshold_lt_one_of_criticalEfficacy_le`,
  `vaccinationMap_zero_cost_fixedPoint_iff`, `herdImmunityInterval_fixed_and_trapped`.
* `Papers.arxiv_2101_07926.regionII_stays_at_initial`,
  `regionIII_springboard_herdImmunity`.
* `Papers.arxiv_2101_07926.auxRatio`, `auxRatio_def`, `one_half_lt_auxRatio`,
  `auxRatio_strictMonoOn`, `one_sub_mul_auxRatio_strictAntiOn`,
  `herdImmunityThreshold_sub_eq_auxRatio`,
  `herdImmunityThreshold_sub_vaccinationMap_zero_cost`,
  `vaccinationMap_zero_cost_sub_subthresholdFixedPoint`,
  `vaccinationMap_zero_cost_eq_add_mul`.
* `Papers.arxiv_2101_07926.regionIV_monotone_tendsto_herdImmunityThreshold`.
* `Papers.arxiv_2101_07926.regionI_tendsto_subthresholdFixedPoint`,
  `sirFinalSize_seven_fifths_zero_lt`, `regionI_seven_fifths_unconditional`,
  `fig6_springboard_and_optimal_witness`, `appendix_regionI_overshoot_counterexample`.

## Source correspondence

* `Papst_etal_2021_flu-vaccine-decisions.tex` (`arXiv:2101.07926v1`):
  - Section 4.1 & Figure 5 (``): `regionII_stays_at_initial`,
    `regionIII_springboard_herdImmunity`, `regionIV_monotone_tendsto_herdImmunityThreshold`,
    `regionI_seven_fifths_unconditional`.
  - Section 4.1 & Figure 6 (``):
    `fig6_springboard_and_optimal_witness`.
  - Appendix (``), Equations (A1)–(A7): `subthresholdFixedPoint`,
    `criticalEfficacy`, `subthresholdFixedPoint_lt_herdImmunityThreshold_iff`,
    `vaccinationMap_zero_cost_fixedPoint_iff`, `herdImmunityInterval_fixed_and_trapped`,
    `regionIV_monotone_tendsto_herdImmunityThreshold`, `regionI_tendsto_subthresholdFixedPoint`.

## Formalization Notes

In the Appendix (`arXiv:2101.07926v1`, line 297), the paper states that for $r = 0$, $p^*$ is
stable with basin of attraction $[0, p_{\mathrm{crit}})$ whenever $s < s_{\mathrm{crit}}$, and
defines Region I as all $(p_0, s)$ satisfying $p_0 < p_{\mathrm{crit}}$ and
$s < s_{\mathrm{crit}}$, claiming that every such trajectory never surpasses $p_{\mathrm{crit}}$
and converges to $p^*$. While this holds unconditionally for $\mathcal{R}_0 = 7/5$ (Figure 5,
proved in `regionI_seven_fifths_unconditional`), for larger $\mathcal{R}_0$ a trajectory starting
well below $p^*$ can overshoot $p_{\mathrm{crit}}$ in a single step ($p_1 > p_{\mathrm{crit}}$)
and remain trapped in Region III. See `README.md#formalization-notes` and
`appendix_regionI_overshoot_counterexample` ($\mathcal{R}_0 = 2$, $s = 13/20$, $p_0 = 0$).
-/

@[expose] public section

noncomputable section

open Filter ODE Real Set
open scoped Topology

namespace Papers.arxiv_2101_07926

/-! ### 1. Fixed-Point Classification and Threshold Comparison (`r = 0`, Appendix (A1)–(A7)) -/

section ZeroCostFixedPoints

/-- The interior fixed point $p^* = \frac{1}{2 - s}$ of the costless ($r = 0$) vaccination map
(Appendix Equation (A4)). -/
def subthresholdFixedPoint (s : ℝ) : ℝ :=
  1 / (2 - s)

/-- Definitional unfolding of `subthresholdFixedPoint`. -/
theorem subthresholdFixedPoint_def (s : ℝ) :
    subthresholdFixedPoint s = 1 / (2 - s) := rfl

/-- The critical vaccine success threshold $s_{\mathrm{crit}} = 1 - \frac{1}{2\mathcal{R}_0 - 1}$
separating the subthreshold regime ($s < s_{\mathrm{crit}}$, $p^* < p_{\mathrm{crit}}$) from the
optimal herd-immunity regime ($s \ge s_{\mathrm{crit}}$, $p_{\mathrm{crit}} \le p^*$) (Appendix
Equation (A7)). -/
def criticalEfficacy (R₀ : ℝ) : ℝ :=
  1 - 1 / (2 * R₀ - 1)

/-- Definitional unfolding of `criticalEfficacy`. -/
theorem criticalEfficacy_def (R₀ : ℝ) :
    criticalEfficacy R₀ = 1 - 1 / (2 * R₀ - 1) := rfl

/-- For `1 < R₀`, `criticalEfficacy R₀` lies strictly in `(0, 1)`. -/
theorem criticalEfficacy_mem_Ioo {R₀ : ℝ} (hR₀ : 1 < R₀) :
    criticalEfficacy R₀ ∈ Ioo 0 1 := by
  rw [criticalEfficacy_def]
  have hden : 1 < 2 * R₀ - 1 := by linarith
  have hpos : 0 < 1 / (2 * R₀ - 1) := one_div_pos.mpr (zero_lt_one.trans hden)
  have hlt : 1 / (2 * R₀ - 1) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
  exact ⟨by linarith, by linarith⟩

/-- For `s ∈ (0, 1)`, `subthresholdFixedPoint s ∈ (1 / 2, 1)`. -/
theorem subthresholdFixedPoint_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 1) :
    subthresholdFixedPoint s ∈ Ioo (1 / 2) 1 := by
  rw [subthresholdFixedPoint_def]
  have hden : 1 < 2 - s := by linarith [hs.2]
  have hden2 : 2 - s < 2 := by linarith [hs.1]
  have h1 : (1 : ℝ) / 2 < 1 / (2 - s) := one_div_lt_one_div_of_lt (by linarith [hs.2]) hden2
  have h2 : 1 / (2 - s) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
  exact ⟨h1, h2⟩

/-- When `1 < R₀`, `s ∈ (0, 1]`, and `s < criticalEfficacy R₀`, `subthresholdFixedPoint s` lies
strictly in `(0, 1)`. -/
theorem subthresholdFixedPoint_mem_unit_Ioo {R₀ s : ℝ} (hR₀ : 1 < R₀)
    (hs : s ∈ Ioc 0 1) (hsc : s < criticalEfficacy R₀) :
    subthresholdFixedPoint s ∈ Ioo 0 1 := by
  have hs1 : s < 1 := hsc.trans (criticalEfficacy_mem_Ioo hR₀).2
  have hmem := subthresholdFixedPoint_mem_Ioo ⟨hs.1, hs1⟩
  exact ⟨by linarith [hmem.1], hmem.2⟩

/-- **Threshold comparison equivalence** (Appendix Equations (A4)–(A7)): for `1 < R₀` and
`s ∈ (0, 1]`, `subthresholdFixedPoint s < herdImmunityThreshold R₀ s ↔ s < criticalEfficacy R₀`. -/
theorem subthresholdFixedPoint_lt_herdImmunityThreshold_iff {R₀ s : ℝ}
    (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) :
    subthresholdFixedPoint s < herdImmunityThreshold R₀ s ↔ s < criticalEfficacy R₀ := by
  rw [subthresholdFixedPoint_def, herdImmunityThreshold_def, criticalEfficacy_def]
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have h2s_pos : 0 < 2 - s := by linarith [hs.2]
  have h2R_pos : 0 < 2 * R₀ - 1 := by linarith
  have hpc_eq : (1 / s) * (1 - 1 / R₀) = (R₀ - 1) / (s * R₀) := by
    field_simp [hs.1.ne', hR₀_pos.ne']
  have hsc_eq : 1 - 1 / (2 * R₀ - 1) = (2 * R₀ - 2) / (2 * R₀ - 1) := by
    field_simp [h2R_pos.ne']
    ring
  rw [hpc_eq, hsc_eq, div_lt_div_iff₀ h2s_pos (mul_pos hs.1 hR₀_pos), lt_div_iff₀ h2R_pos]
  constructor <;> intro h <;> nlinarith

/-- Complementary threshold comparison: for `1 < R₀` and `s ∈ (0, 1]`,
`herdImmunityThreshold R₀ s ≤ subthresholdFixedPoint s ↔ criticalEfficacy R₀ ≤ s`. -/
theorem herdImmunityThreshold_le_subthresholdFixedPoint_iff {R₀ s : ℝ}
    (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) :
    herdImmunityThreshold R₀ s ≤ subthresholdFixedPoint s ↔ criticalEfficacy R₀ ≤ s := by
  rw [← not_lt, subthresholdFixedPoint_lt_herdImmunityThreshold_iff hR₀ hs, not_lt]

/-- For `1 < R₀` and `s ∈ (0, 1]` with `criticalEfficacy R₀ ≤ s`, the herd-immunity threshold
satisfies `herdImmunityThreshold R₀ s < 1`. -/
theorem herdImmunityThreshold_lt_one_of_criticalEfficacy_le {R₀ s : ℝ}
    (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) (hsc : criticalEfficacy R₀ ≤ s) :
    herdImmunityThreshold R₀ s < 1 := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rw [herdImmunityThreshold_def]
    have hpos : 0 < 1 / R₀ := one_div_pos.mpr (zero_lt_one.trans hR₀)
    linarith
  · have hle := (herdImmunityThreshold_le_subthresholdFixedPoint_iff hR₀ hs).mpr hsc
    exact hle.trans_lt (subthresholdFixedPoint_mem_Ioo ⟨hs.1, hs1⟩).2

/-- **Complete fixed-point classification for $r = 0$** (Appendix Equation (A3)): for `1 < R₀`,
`s ∈ (0, 1]`, and `p ∈ [0, 1]`, `vaccinationMap R₀ 0 s p = p` if and only if either
`herdImmunityThreshold R₀ s ≤ p` or `p = subthresholdFixedPoint s`. -/
theorem vaccinationMap_zero_cost_fixedPoint_iff {R₀ s p : ℝ}
    (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) :
    vaccinationMap R₀ 0 s p = p ↔
      herdImmunityThreshold R₀ s ≤ p ∨ p = subthresholdFixedPoint s := by
  rw [← sub_eq_zero, vaccinationMap_zero_cost_sub_self, mul_eq_zero]
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have h2s_ne : 2 - s ≠ 0 := by linarith [hs.2]
  have hf_iff : infectedSusceptibleFrac R₀ s p = 0 ↔ herdImmunityThreshold R₀ s ≤ p := by
    constructor
    · intro hf0
      by_contra hlt
      push Not at hlt
      linarith [infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hp hlt]
    · exact infectedSusceptibleFrac_eq_zero_of_ge hR₀_pos hs hp
  have hp_iff : 1 - (2 - s) * p = 0 ↔ p = subthresholdFixedPoint s := by
    rw [subthresholdFixedPoint_def]
    constructor <;> intro h
    · exact eq_div_of_mul_eq h2s_ne (by linarith)
    · rw [h, mul_one_div_cancel h2s_ne, sub_self]
  exact or_congr hf_iff hp_iff

/-- **Invariance of the herd-immunity interval $[p_{\mathrm{crit}}, 1]$ when $r = 0$** (Appendix):
every point `p ∈ [0, 1]` with `herdImmunityThreshold R₀ s ≤ p` is fixed by `vaccinationMap R₀ 0 s`,
so once an orbit enters `[p_crit, 1]` at step `n₀`, it stays constant at `p_{n₀}` forever. -/
theorem herdImmunityInterval_fixed_and_trapped {R₀ s : ℝ} (hR₀ : 0 < R₀) (hs : s ∈ Ioc 0 1) :
    (∀ p ∈ Icc 0 1, herdImmunityThreshold R₀ s ≤ p → vaccinationMap R₀ 0 s p = p) ∧
      (∀ p₀ ∈ Icc 0 1, ∀ n₀ : ℕ,
        herdImmunityThreshold R₀ s ≤ vaccinationOrbit R₀ 0 s p₀ n₀ →
        ∀ k : ℕ, vaccinationOrbit R₀ 0 s p₀ (n₀ + k) = vaccinationOrbit R₀ 0 s p₀ n₀) := by
  have hfix : ∀ p ∈ Icc 0 1, herdImmunityThreshold R₀ s ≤ p → vaccinationMap R₀ 0 s p = p := by
    intro p hp hpc
    rw [vaccinationMap_eq_of_ge hR₀ hs hp hpc]
    ring
  refine ⟨hfix, fun p₀ hp₀ n₀ hn₀ k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, vaccinationOrbit_succ, ih]
    exact hfix _ (vaccinationOrbit_mem_unitInterval hR₀ ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2⟩
      hp₀ n₀) hn₀

end ZeroCostFixedPoints

/-! ### 2. Regions II and III: Immediate and One-Step Springboard Herd Immunity -/

section RegionsIIAndIII

/-- **Region II** (Section 4.1, Figure 5, and Appendix): when `r = 0` and
`herdImmunityThreshold R₀ s ≤ p₀`, the population remains at `p₀` for all `n ≥ 0`. -/
theorem regionII_stays_at_initial {R₀ s p₀ : ℝ} (hR₀ : 0 < R₀) (hs : s ∈ Ioc 0 1)
    (hp₀ : p₀ ∈ Icc 0 1) (hpc : herdImmunityThreshold R₀ s ≤ p₀) :
    (∀ n : ℕ, vaccinationOrbit R₀ 0 s p₀ n = p₀) ∧
      Tendsto (vaccinationOrbit R₀ 0 s p₀) atTop (𝓝 p₀) := by
  have hconst : ∀ n : ℕ, vaccinationOrbit R₀ 0 s p₀ n = p₀ := by
    intro n
    have h := (herdImmunityInterval_fixed_and_trapped hR₀ hs).2 p₀ hp₀ 0 hpc n
    simpa using h
  exact ⟨hconst, tendsto_const_nhds.congr fun n ↦ (hconst n).symm⟩

/-- **Region III** (Section 4.1, Figures 5–6, and Appendix): when `r = 0`,
`p₀ < herdImmunityThreshold R₀ s`, and `herdImmunityThreshold R₀ s ≤ p₁`, the first epidemic
propels coverage into `[p_crit, 1]` and the orbit remains constant at `p₁` for all `n ≥ 1`. -/
theorem regionIII_springboard_herdImmunity {R₀ s p₀ : ℝ} (hR₀ : 0 < R₀) (hs : s ∈ Ioc 0 1)
    (hp₀ : p₀ ∈ Icc 0 1) (_hp₀_lt : p₀ < herdImmunityThreshold R₀ s)
    (hp₁_ge : herdImmunityThreshold R₀ s ≤ vaccinationOrbit R₀ 0 s p₀ 1) :
    (∀ n : ℕ, 1 ≤ n → vaccinationOrbit R₀ 0 s p₀ n = vaccinationOrbit R₀ 0 s p₀ 1) ∧
      Tendsto (vaccinationOrbit R₀ 0 s p₀) atTop (𝓝 (vaccinationOrbit R₀ 0 s p₀ 1)) := by
  have hconst : ∀ n : ℕ, 1 ≤ n →
      vaccinationOrbit R₀ 0 s p₀ n = vaccinationOrbit R₀ 0 s p₀ 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (herdImmunityInterval_fixed_and_trapped hR₀ hs).2 p₀ hp₀ 1 hp₁_ge k
  refine ⟨hconst, tendsto_atTop'.mpr fun U hU ↦ ⟨1, fun n hn ↦ ?_⟩⟩
  rw [hconst n hn]
  exact mem_of_mem_nhds hU

end RegionsIIAndIII

/-! ### 3. Analytical Monotonicity and Residual Identities -/

section AnalyticalRatios

/-- Auxiliary logarithmic ratio $H(f) = \frac{-\ln(1 - f) - f}{f^2}$ for $f \in (0, 1)$. -/
def auxRatio (f : ℝ) : ℝ :=
  (-Real.log (1 - f) - f) / f ^ 2

/-- Definitional unfolding of `auxRatio`. -/
theorem auxRatio_def (f : ℝ) :
    auxRatio f = (-Real.log (1 - f) - f) / f ^ 2 := rfl

private lemma continuousOn_log_one_sub {b : ℝ} (hb : b < 1) :
    ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Icc 0 b) :=
  ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun _ hx ↦
    (sub_pos.mpr (hx.2.trans_lt hb)).ne'

private lemma continuousOn_auxRatio_Ioo :
    ContinuousOn auxRatio (Ioo 0 1) := by
  have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Ioo 0 1) :=
    ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun _ hx ↦ (sub_pos.mpr hx.2).ne'
  exact (hlog.neg.sub continuousOn_id).div (continuousOn_id.pow 2)
    fun _ hx ↦ (sq_pos_of_pos hx.1).ne'

private lemma log_bound_quad {f : ℝ} (hf : f ∈ Ioo 0 1) :
    f ^ 2 / 2 < -Real.log (1 - f) - f := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x - x ^ 2 / 2
  have hg_cont : ContinuousOn g (Icc 0 f) :=
    (((continuousOn_log_one_sub hf.2).neg.sub continuousOn_id).sub
      ((continuousOn_id.pow 2).div_const 2))
  have hg_deriv : ∀ x ∈ interior (Icc 0 f), HasDerivAt g (x ^ 2 / (1 - x)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2, hf.2]
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log h1x
    have hd2 : HasDerivAt (fun t ↦ t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    convert (hd1.neg.sub (hasDerivAt_id' x)).sub hd2 using 1
    field_simp [h1x]
    ring
  have hg_mono : StrictMonoOn g (Icc 0 f) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 f) hg_cont fun x hx ↦ ?_
    rw [(hg_deriv x hx).deriv]
    rw [interior_Icc] at hx
    exact div_pos (sq_pos_of_pos hx.1) (by linarith [hx.2, hf.2])
  have h0f : g 0 < g f := hg_mono ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0f
  dsimp [g] at h0f
  linarith

private lemma psi_pos {f : ℝ} (hf : f ∈ Ioo 0 1) :
    0 < f ^ 2 / (1 - f) + 2 * (Real.log (1 - f) + f) := by
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / (1 - x) + 2 * (Real.log (1 - x) + x)
  have hden : ContinuousOn (fun x : ℝ ↦ 1 - x) (Icc 0 f) :=
    continuousOn_const.sub continuousOn_id
  have hψ_cont : ContinuousOn ψ (Icc 0 f) :=
    ((continuousOn_id.pow 2).div hden fun _ hx ↦ (sub_pos.mpr (hx.2.trans_lt hf.2)).ne').add
      (continuousOn_const.mul ((continuousOn_log_one_sub hf.2).add continuousOn_id))
  have hψ_deriv : ∀ x ∈ interior (Icc 0 f), HasDerivAt ψ (x ^ 2 / (1 - x) ^ 2) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2, hf.2]
    have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hd1 : HasDerivAt (fun t ↦ t ^ 2 / (1 - t))
        ((2 * x * (1 - x) - x ^ 2 * (-1)) / (1 - x) ^ 2) x :=
      hd_num.div ((hasDerivAt_id' x).const_sub 1) h1x
    have hd2 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log h1x
    have hd3 := hd1.add ((hd2.add (hasDerivAt_id' x)).const_mul 2)
    refine hd3.congr_deriv ?_
    field_simp [h1x]
    ring
  have hψ_mono : StrictMonoOn ψ (Icc 0 f) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 f) hψ_cont fun x hx ↦ ?_
    rw [(hψ_deriv x hx).deriv]
    rw [interior_Icc] at hx
    exact div_pos (sq_pos_of_pos hx.1) (sq_pos_of_pos (by linarith [hx.2, hf.2]))
  have h0f : ψ 0 < ψ f := hψ_mono ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0] at h0f
  dsimp [ψ] at h0f
  exact h0f

/-- Lower bound `1 / 2 < auxRatio f` for all `f ∈ (0, 1)`. -/
theorem one_half_lt_auxRatio {f : ℝ} (hf : f ∈ Ioo 0 1) :
    1 / 2 < auxRatio f := by
  rw [auxRatio_def, lt_div_iff₀ (sq_pos_of_pos hf.1)]
  linarith [log_bound_quad hf]

/-- `auxRatio` is strictly increasing on `(0, 1)`. -/
theorem auxRatio_strictMonoOn :
    StrictMonoOn auxRatio (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) continuousOn_auxRatio_Ioo fun f hf ↦ ?_
  rw [interior_Ioo] at hf
  have h1f : 1 - f ≠ 0 := by linarith [hf.2]
  have hf_ne : f ≠ 0 := hf.1.ne'
  have hd_num : HasDerivAt (fun t ↦ -Real.log (1 - t) - t) (-(-1 / (1 - f)) - 1) f :=
    (((hasDerivAt_id' f).const_sub 1).log h1f).neg.sub (hasDerivAt_id' f)
  have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * f) f := by
    simpa using hasDerivAt_pow 2 f
  have hd : HasDerivAt auxRatio
      ((f ^ 2 / (1 - f) + 2 * (Real.log (1 - f) + f)) / f ^ 3) f := by
    refine (hd_num.div hd_den (sq_pos_of_pos hf.1).ne').congr_deriv ?_
    field_simp [h1f, hf_ne]
    ring
  rw [hd.deriv]
  exact div_pos (psi_pos hf) (pow_pos hf.1 3)

private lemma omega₁_neg {f : ℝ} (hf : f ∈ Ioo 0 1) :
    -Real.log (1 - f) - f / (1 - f) < 0 := by
  let ω₁ : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x / (1 - x)
  have hcont : ContinuousOn ω₁ (Icc 0 f) :=
    (continuousOn_log_one_sub hf.2).neg.sub
      (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ (sub_pos.mpr (hx.2.trans_lt hf.2)).ne')
  have hderiv : ∀ x ∈ interior (Icc 0 f), HasDerivAt ω₁ (-x / (1 - x) ^ 2) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2, hf.2]
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log h1x
    have hd2 : HasDerivAt (fun t ↦ t / (1 - t)) ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
      (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) h1x
    refine (hd1.neg.sub hd2).congr_deriv ?_
    field_simp [h1x]
    ring
  have hanti : StrictAntiOn ω₁ (Icc 0 f) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 f) hcont fun x hx ↦ ?_
    rw [(hderiv x hx).deriv]
    rw [interior_Icc] at hx
    exact div_neg_of_neg_of_pos (by linarith [hx.1]) (sq_pos_of_pos (by linarith [hx.2, hf.2]))
  have h0f : ω₁ f < ω₁ 0 := hanti ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1
  have h0 : ω₁ 0 = 0 := by simp [ω₁]
  rw [h0] at h0f
  exact h0f

private lemma omega_neg {f : ℝ} (hf : f ∈ Ioo 0 1) :
    (2 - f) * Real.log (1 - f) + 2 * f < 0 := by
  let ω : ℝ → ℝ := fun x ↦ (2 - x) * Real.log (1 - x) + 2 * x
  have hcont : ContinuousOn ω (Icc 0 f) :=
    ((continuousOn_const.sub continuousOn_id).mul (continuousOn_log_one_sub hf.2)).add
      (continuousOn_const.mul continuousOn_id)
  have hderiv : ∀ x ∈ interior (Icc 0 f),
      HasDerivAt ω (-Real.log (1 - x) - x / (1 - x)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2, hf.2]
    have hd1 : HasDerivAt (fun t ↦ 2 - t) (-1) x := (hasDerivAt_id' x).const_sub 2
    have hd2 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log h1x
    have hd3 : HasDerivAt (fun t ↦ 2 * t) (2 * 1) x := (hasDerivAt_id' x).const_mul 2
    refine ((hd1.mul hd2).add hd3).congr_deriv ?_
    field_simp [h1x]
    ring
  have hanti : StrictAntiOn ω (Icc 0 f) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 f) hcont fun x hx ↦ ?_
    rw [(hderiv x hx).deriv]
    rw [interior_Icc] at hx
    exact omega₁_neg ⟨hx.1, hx.2.trans hf.2⟩
  have h0f : ω f < ω 0 := hanti ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1
  have h0 : ω 0 = 0 := by simp [ω]
  rw [h0] at h0f
  exact h0f

private lemma auxPieceA_strictAntiOn :
    StrictAntiOn (fun f ↦ auxRatio f * (1 - f)) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun f ↦ auxRatio f * (1 - f)) (Ioo 0 1) :=
    continuousOn_auxRatio_Ioo.mul (continuousOn_const.sub continuousOn_id)
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun f hf ↦ ?_
  rw [interior_Ioo] at hf
  have h1f : 1 - f ≠ 0 := by linarith [hf.2]
  have hf_ne : f ≠ 0 := hf.1.ne'
  have hd_num : HasDerivAt (fun t ↦ (-Real.log (1 - t) - t) * (1 - t))
      ((-(-1 / (1 - f)) - 1) * (1 - f) + (-Real.log (1 - f) - f) * (-1)) f :=
    ((((hasDerivAt_id' f).const_sub 1).log h1f).neg.sub (hasDerivAt_id' f)).mul
      ((hasDerivAt_id' f).const_sub 1)
  have hd_den : HasDerivAt (fun t ↦ t ^ 2) (2 * f ^ (2 - 1)) f := hasDerivAt_pow 2 f
  have hd_eq : (fun t ↦ auxRatio t * (1 - t)) =
      fun t ↦ ((-Real.log (1 - t) - t) * (1 - t)) / t ^ 2 := by
    ext t
    rw [auxRatio_def]
    ring
  rw [hd_eq]
  have hd : HasDerivAt (fun t ↦ ((-Real.log (1 - t) - t) * (1 - t)) / t ^ 2)
      (((2 - f) * Real.log (1 - f) + 2 * f) / f ^ 3) f := by
    refine (hd_num.div hd_den (sq_pos_of_pos hf.1).ne').congr_deriv ?_
    field_simp [h1f, hf_ne]
    ring
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (omega_neg hf) (pow_pos hf.1 3)

private lemma auxPieceB_strictMonoOn :
    StrictMonoOn (fun f ↦ auxRatio f * f) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun f ↦ auxRatio f * f) (Ioo 0 1) :=
    continuousOn_auxRatio_Ioo.mul continuousOn_id
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont fun f hf ↦ ?_
  rw [interior_Ioo] at hf
  have h1f : 1 - f ≠ 0 := by linarith [hf.2]
  have hf_ne : f ≠ 0 := hf.1.ne'
  have hd_num : HasDerivAt (fun t ↦ -Real.log (1 - t) - t) (-(-1 / (1 - f)) - 1) f :=
    (((hasDerivAt_id' f).const_sub 1).log h1f).neg.sub (hasDerivAt_id' f)
  have hd_eq : EqOn (fun t ↦ auxRatio t * t) (fun t ↦ (-Real.log (1 - t) - t) / t) (Ioo 0 1) := by
    intro t ht
    dsimp only
    rw [auxRatio_def]
    field_simp [ht.1.ne']
  have hd : HasDerivAt (fun t ↦ (-Real.log (1 - t) - t) / t)
      (-(-Real.log (1 - f) - f / (1 - f)) / f ^ 2) f := by
    refine (hd_num.div (hasDerivAt_id' f) hf_ne).congr_deriv ?_
    field_simp [h1f, hf_ne]
    ring
  rw [(hd.congr_of_eventuallyEq (hd_eq.eventuallyEq_of_mem (Ioo_mem_nhds hf.1 hf.2))).deriv]
  exact div_pos (neg_pos.mpr (omega₁_neg hf)) (sq_pos_of_pos hf.1)

/-- For every `s ∈ [0, 1]`, the modulated ratio $Q(s, f) = H(f)(1 - (2 - s) f)$ is strictly
decreasing on `(0, 1)`. -/
theorem one_sub_mul_auxRatio_strictAntiOn {s : ℝ} (hs : s ∈ Icc 0 1) :
    StrictAntiOn (fun f ↦ auxRatio f * (1 - (2 - s) * f)) (Ioo 0 1) := by
  intro f₁ hf₁ f₂ hf₂ hf
  dsimp only
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hA : auxRatio f₂ * (1 - f₂) < auxRatio f₁ * (1 - f₁) :=
    auxPieceA_strictAntiOn hf₁ hf₂ hf
  have hB : auxRatio f₁ * f₁ ≤ auxRatio f₂ * f₂ :=
    (auxPieceB_strictMonoOn hf₁ hf₂ hf).le
  have hmulB : (1 - s) * (auxRatio f₁ * f₁) ≤ (1 - s) * (auxRatio f₂ * f₂) :=
    mul_le_mul_of_nonneg_left hB h1s
  have hid₁ : auxRatio f₁ * (1 - (2 - s) * f₁) =
      auxRatio f₁ * (1 - f₁) - (1 - s) * (auxRatio f₁ * f₁) := by ring
  have hid₂ : auxRatio f₂ * (1 - (2 - s) * f₂) =
      auxRatio f₂ * (1 - f₂) - (1 - s) * (auxRatio f₂ * f₂) := by ring
  linarith

/-- **Exact threshold-distance identity**: when `1 < R₀`, `s ∈ (0, 1]`, `p ∈ [0, 1]`, and
`p < herdImmunityThreshold R₀ s`, letting `f := infectedSusceptibleFrac R₀ s p`, we have
`herdImmunityThreshold R₀ s - p = (1 / (s * R₀)) * f * auxRatio f`. -/
theorem herdImmunityThreshold_sub_eq_auxRatio {R₀ s p : ℝ}
    (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1)
    (hpc : p < herdImmunityThreshold R₀ s) :
    let f := infectedSusceptibleFrac R₀ s p
    herdImmunityThreshold R₀ s - p = (1 / (s * R₀)) * f * auxRatio f := by
  intro f
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hs_mem : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  have hf_pos : 0 < f := infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hp hpc
  have hf_lt : f < 1 := infectedSusceptibleFrac_lt_one hR₀_pos hs_mem hp
  have hsp_lt_pc : s * p < 1 - 1 / R₀ := by
    have hm := mul_lt_mul_of_pos_left hpc hs.1
    rw [herdImmunityThreshold_def] at hm
    have hid : s * ((1 / s) * (1 - 1 / R₀)) = 1 - 1 / R₀ := by field_simp [hs.1.ne']
    linarith
  have hsp_lt1 : s * p < 1 := hsp_lt_pc.trans (sub_lt_self 1 (one_div_pos.mpr hR₀_pos))
  have hphi_eq : sirFinalSize R₀ (s * p) = f * (1 - s * p) := by
    have hdiv := infectedSusceptibleFrac_eq_div (R₀ := R₀) (s := s) (p := p) hsp_lt1
    have h1sp_ne : 1 - s * p ≠ 0 := (sub_pos.mpr hsp_lt1).ne'
    change f = sirFinalSize R₀ (s * p) / (1 - s * p) at hdiv
    exact (div_eq_iff h1sp_ne).mp hdiv.symm
  have hexp_eq : 1 - f = Real.exp (-R₀ * (f * (1 - s * p))) := by
    have hexp := infectedSusceptibleFrac_eq_one_sub_exp hR₀_pos hs_mem hp
    change f = 1 - Real.exp (-R₀ * sirFinalSize R₀ (s * p)) at hexp
    rw [hphi_eq] at hexp
    linarith
  have hlog_eq : Real.log (1 - f) = -R₀ * (f * (1 - s * p)) := by
    rw [hexp_eq, Real.log_exp]
  rw [auxRatio_def, herdImmunityThreshold_def, hlog_eq]
  field_simp [hs.1.ne', hR₀_pos.ne', hf_pos.ne']
  ring

/-- **Exact one-step distance-to-threshold formula** for `r = 0`: under `1 < R₀`, `s ∈ (0, 1]`,
`p ∈ [0, 1]`, and `p < herdImmunityThreshold R₀ s`,
`herdImmunityThreshold R₀ s - vaccinationMap R₀ 0 s p` equals
`f * ((1 / (s * R₀)) * (auxRatio f * (1 - (2 - s) * f)) -`
`(1 - (2 - s) * herdImmunityThreshold R₀ s))`. -/
theorem herdImmunityThreshold_sub_vaccinationMap_zero_cost {R₀ s p : ℝ}
    (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1)
    (hpc : p < herdImmunityThreshold R₀ s) :
    let f := infectedSusceptibleFrac R₀ s p
    let p_crit := herdImmunityThreshold R₀ s
    p_crit - vaccinationMap R₀ 0 s p =
      f * ((1 / (s * R₀)) * (auxRatio f * (1 - (2 - s) * f)) - (1 - (2 - s) * p_crit)) := by
  intro f p_crit
  have hdist := herdImmunityThreshold_sub_eq_auxRatio hR₀ hs hp hpc
  have hstep := vaccinationMap_zero_cost_sub_self R₀ s p
  change p_crit - p = (1 / (s * R₀)) * f * auxRatio f at hdist
  change vaccinationMap R₀ 0 s p - p = f * (1 - (2 - s) * p) at hstep
  have hstep2 : vaccinationMap R₀ 0 s p - p =
      f * (1 - (2 - s) * p_crit) + (2 - s) * f * (p_crit - p) := by
    rw [hstep]; ring
  calc p_crit - vaccinationMap R₀ 0 s p
    _ = (p_crit - p) - (vaccinationMap R₀ 0 s p - p) := by ring
    _ = (1 / (s * R₀)) * f * auxRatio f -
          (f * (1 - (2 - s) * p_crit) + (2 - s) * f * ((1 / (s * R₀)) * f * auxRatio f)) := by
        rw [hstep2, hdist]
    _ = f * ((1 / (s * R₀)) * (auxRatio f * (1 - (2 - s) * f)) - (1 - (2 - s) * p_crit)) := by
        ring

/-- **Exact contraction factor about `subthresholdFixedPoint s`**: for `s ≤ 1`,
`vaccinationMap R₀ 0 s p - subthresholdFixedPoint s` equals
`(1 - (2 - s) * f) * (p - subthresholdFixedPoint s)`. -/
theorem vaccinationMap_zero_cost_sub_subthresholdFixedPoint {R₀ s p : ℝ} (hs : s ≤ 1) :
    vaccinationMap R₀ 0 s p - subthresholdFixedPoint s =
      (1 - (2 - s) * infectedSusceptibleFrac R₀ s p) * (p - subthresholdFixedPoint s) := by
  have h2s_ne : 2 - s ≠ 0 := by linarith
  have hstep := vaccinationMap_zero_cost_sub_self R₀ s p
  rw [subthresholdFixedPoint_def]
  apply mul_left_cancel₀ h2s_ne
  have hid : (2 - s) * (p - 1 / (2 - s)) = (2 - s) * p - 1 := by
    field_simp [h2s_ne]
  calc (2 - s) * (vaccinationMap R₀ 0 s p - 1 / (2 - s))
    _ = (2 - s) * (vaccinationMap R₀ 0 s p - p) + (2 - s) * (p - 1 / (2 - s)) := by ring
    _ = (2 - s) * (infectedSusceptibleFrac R₀ s p * (1 - (2 - s) * p)) + ((2 - s) * p - 1) := by
        rw [hstep, hid]
    _ = (1 - (2 - s) * infectedSusceptibleFrac R₀ s p) * ((2 - s) * p - 1) := by ring
    _ = (1 - (2 - s) * infectedSusceptibleFrac R₀ s p) * ((2 - s) * (p - 1 / (2 - s))) := by
        rw [hid]
    _ = (2 - s) * ((1 - (2 - s) * infectedSusceptibleFrac R₀ s p) * (p - 1 / (2 - s))) := by
        ring

/-- Affine-in-`p` rewriting of the costless vaccination map:
`vaccinationMap R₀ 0 s p` equals
`infectedSusceptibleFrac R₀ s p + (1 - (2 - s) * infectedSusceptibleFrac R₀ s p) * p`. -/
theorem vaccinationMap_zero_cost_eq_add_mul (R₀ s p : ℝ) :
    vaccinationMap R₀ 0 s p =
      infectedSusceptibleFrac R₀ s p +
        (1 - (2 - s) * infectedSusceptibleFrac R₀ s p) * p := by
  rw [vaccinationMap_def]
  ring

end AnalyticalRatios

/-! ### 4. Unconditional Global Convergence in Region IV (`r = 0`) -/

section RegionIV

/-- **Region IV global convergence theorem** (Section 4.1, Figures 5–6, and Appendix): when
`r = 0`, `1 < R₀`, `s ∈ (0, 1]`, `criticalEfficacy R₀ ≤ s`, `p₀ ∈ [0, 1]`,
`p₀ < herdImmunityThreshold R₀ s`, and `vaccinationOrbit R₀ 0 s p₀ 1 < herdImmunityThreshold R₀ s`,
the sequence `(p_n)_{n ≥ 0}` is strictly increasing, remains strictly below
`herdImmunityThreshold R₀ s` for all `n`, and converges to `herdImmunityThreshold R₀ s`. -/
theorem regionIV_monotone_tendsto_herdImmunityThreshold {R₀ s p₀ : ℝ}
    (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) (hsc : criticalEfficacy R₀ ≤ s)
    (hp₀ : p₀ ∈ Icc 0 1) (hp₀_lt : p₀ < herdImmunityThreshold R₀ s)
    (hp₁_lt : vaccinationOrbit R₀ 0 s p₀ 1 < herdImmunityThreshold R₀ s) :
    StrictMono (vaccinationOrbit R₀ 0 s p₀) ∧
      (∀ n : ℕ, vaccinationOrbit R₀ 0 s p₀ n < herdImmunityThreshold R₀ s) ∧
      Tendsto (vaccinationOrbit R₀ 0 s p₀) atTop (𝓝 (herdImmunityThreshold R₀ s)) := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hs_mem : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  set p_crit : ℝ := herdImmunityThreshold R₀ s
  set p_star : ℝ := subthresholdFixedPoint s
  set G : ℝ → ℝ := vaccinationMap R₀ 0 s
  set p : ℕ → ℝ := vaccinationOrbit R₀ 0 s p₀
  have hpc_le_ps : p_crit ≤ p_star :=
    (herdImmunityThreshold_le_subthresholdFixedPoint_iff hR₀ hs).mpr hsc
  have hpc_lt1 : p_crit < 1 := herdImmunityThreshold_lt_one_of_criticalEfficacy_le hR₀ hs hsc
  have hf₀_pos : 0 < infectedSusceptibleFrac R₀ s p₀ :=
    infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hp₀ hp₀_lt
  have hf₀_lt1 : infectedSusceptibleFrac R₀ s p₀ < 1 :=
    infectedSusceptibleFrac_lt_one hR₀_pos hs_mem hp₀
  have hmargin₀ : 0 < (1 / (s * R₀)) *
      (auxRatio (infectedSusceptibleFrac R₀ s p₀) *
        (1 - (2 - s) * infectedSusceptibleFrac R₀ s p₀)) -
      (1 - (2 - s) * p_crit) := by
    have hdist₀ := herdImmunityThreshold_sub_vaccinationMap_zero_cost hR₀ hs hp₀ hp₀_lt
    change p_crit - p 1 = infectedSusceptibleFrac R₀ s p₀ *
      ((1 / (s * R₀)) * (auxRatio (infectedSusceptibleFrac R₀ s p₀) *
        (1 - (2 - s) * infectedSusceptibleFrac R₀ s p₀)) - (1 - (2 - s) * p_crit)) at hdist₀
    exact pos_of_mul_pos_right (by linarith [hdist₀]) hf₀_pos.le
  have hstep : ∀ q : ℝ, p₀ ≤ q → q < p_crit → q < G q ∧ G q < p_crit := by
    intro q hq₀ hq_lt
    have hq_mem : q ∈ Icc 0 1 := ⟨hp₀.1.trans hq₀, hq_lt.le.trans hpc_lt1.le⟩
    have hfq_pos : 0 < infectedSusceptibleFrac R₀ s q :=
      infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hq_mem hq_lt
    have hfq_lt1 : infectedSusceptibleFrac R₀ s q < 1 :=
      infectedSusceptibleFrac_lt_one hR₀_pos hs_mem hq_mem
    have hq_lt_ps : q < 1 / (2 - s) := hq_lt.trans_le hpc_le_ps
    have h2s_pos : 0 < 2 - s := by linarith [hs.2]
    have h1_2sq : 0 < 1 - (2 - s) * q := by
      have hm := (lt_div_iff₀ h2s_pos).mp hq_lt_ps
      linarith
    have hinc : q < G q := by
      have hres := vaccinationMap_zero_cost_sub_self R₀ s q
      change G q - q = infectedSusceptibleFrac R₀ s q * (1 - (2 - s) * q) at hres
      linarith [mul_pos hfq_pos h1_2sq]
    have hdec : G q < p_crit := by
      rcases eq_or_lt_of_le hq₀ with rfl | hq_gt₀
      · exact hp₁_lt
      · have hp₀_sub : p₀ ∈ Icc 0 (min 1 p_crit) :=
          ⟨hp₀.1, le_min hp₀.2 hp₀_lt.le⟩
        have hq_sub : q ∈ Icc 0 (min 1 p_crit) :=
          ⟨hq_mem.1, le_min hq_mem.2 hq_lt.le⟩
        have hfq_lt_f0 : infectedSusceptibleFrac R₀ s q < infectedSusceptibleFrac R₀ s p₀ :=
          infectedSusceptibleFrac_strictAntiOn hR₀ hs hp₀_sub hq_sub hq_gt₀
        have hQ_gt := one_sub_mul_auxRatio_strictAntiOn hs_mem
          ⟨hfq_pos, hfq_lt1⟩ ⟨hf₀_pos, hf₀_lt1⟩ hfq_lt_f0
        have hdistq := herdImmunityThreshold_sub_vaccinationMap_zero_cost hR₀ hs hq_mem hq_lt
        change p_crit - G q = infectedSusceptibleFrac R₀ s q *
          ((1 / (s * R₀)) * (auxRatio (infectedSusceptibleFrac R₀ s q) *
            (1 - (2 - s) * infectedSusceptibleFrac R₀ s q)) - (1 - (2 - s) * p_crit)) at hdistq
        have hsr_pos : 0 < 1 / (s * R₀) := one_div_pos.mpr (mul_pos hs.1 hR₀_pos)
        have hmarginq : 0 < (1 / (s * R₀)) *
            (auxRatio (infectedSusceptibleFrac R₀ s q) *
              (1 - (2 - s) * infectedSusceptibleFrac R₀ s q)) -
            (1 - (2 - s) * p_crit) := by
          linarith [mul_lt_mul_of_pos_left hQ_gt hsr_pos]
        linarith [mul_pos hfq_pos hmarginq, hdistq]
    exact ⟨hinc, hdec⟩
  have hinv : ∀ n : ℕ, p₀ ≤ p n ∧ p n < p_crit := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hp₀_lt⟩
    | succ n ih =>
      obtain ⟨hinc, hdec⟩ := hstep (p n) ih.1 ih.2
      rw [show p (n + 1) = G (p n) from vaccinationOrbit_succ R₀ 0 s p₀ n]
      exact ⟨ih.1.trans hinc.le, hdec⟩
  have hmono : StrictMono p := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [show p (n + 1) = G (p n) from vaccinationOrbit_succ R₀ 0 s p₀ n]
    exact (hstep (p n) (hinv n).1 (hinv n).2).1
  have hbdd : BddAbove (range p) := ⟨p_crit, by rintro _ ⟨n, rfl⟩; exact (hinv n).2.le⟩
  set L : ℝ := ⨆ n, p n
  have hlim : Tendsto p atTop (𝓝 L) := tendsto_atTop_ciSup hmono.monotone hbdd
  have hp₀_lt_L : p₀ < L := (hmono zero_lt_one).trans_le (le_ciSup hbdd 1)
  have hL_le_pc : L ≤ p_crit := ciSup_le fun n ↦ (hinv n).2.le
  have hL_mem : L ∈ Icc 0 1 := ⟨hp₀.1.trans hp₀_lt_L.le, hL_le_pc.trans hpc_lt1.le⟩
  have hGL : G L = L := by
    have hcontG : ContinuousWithinAt G (Icc 0 1) L :=
      continuousOn_vaccinationMap hR₀_pos hs_mem L hL_mem
    have hmem_all : ∀ n : ℕ, p n ∈ Icc 0 1 := fun n ↦
      ⟨hp₀.1.trans (hinv n).1, (hinv n).2.le.trans hpc_lt1.le⟩
    have hlim1 : Tendsto (fun n ↦ G (p n)) atTop (𝓝 (G L)) :=
      hcontG.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hmem_all⟩)
    have hlim2 : Tendsto (fun n ↦ G (p n)) atTop (𝓝 L) := by
      have hsuc : Tendsto (fun n ↦ p (n + 1)) atTop (𝓝 L) :=
        (tendsto_add_atTop_iff_nat 1).mpr hlim
      refine hsuc.congr fun n ↦ ?_
      exact vaccinationOrbit_succ R₀ 0 s p₀ n
    exact tendsto_nhds_unique hlim1 hlim2
  have hL_eq : L = p_crit := by
    rcases (vaccinationMap_zero_cost_fixedPoint_iff hR₀ hs hL_mem).mp hGL with hge | hps
    · exact le_antisymm hL_le_pc hge
    · exact le_antisymm hL_le_pc (hps ▸ hpc_le_ps)
  rw [hL_eq] at hlim
  exact ⟨hmono, fun n ↦ (hinv n).2, hlim⟩

end RegionIV

/-! ### 5. Global Convergence in Region I, Concrete Witnesses, and Appendix Erratum -/

section RegionIAndWitnesses

/-- **Region I geometric convergence theorem** (Appendix, line 297, with the required non-overshoot
guard `p₁ < herdImmunityThreshold R₀ s`): whenever `r = 0`, `1 < R₀`, `s ∈ (0, 1]`,
`s < criticalEfficacy R₀`, `p₀ ∈ [0, 1]`, `p₀ < herdImmunityThreshold R₀ s`, and
`vaccinationOrbit R₀ 0 s p₀ 1 < herdImmunityThreshold R₀ s`, the entire orbit stays strictly below
`herdImmunityThreshold R₀ s` and converges to `subthresholdFixedPoint s`. -/
theorem regionI_tendsto_subthresholdFixedPoint {R₀ s p₀ : ℝ}
    (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) (hsc : s < criticalEfficacy R₀)
    (hp₀ : p₀ ∈ Icc 0 1) (hp₀_lt : p₀ < herdImmunityThreshold R₀ s)
    (hp₁_lt : vaccinationOrbit R₀ 0 s p₀ 1 < herdImmunityThreshold R₀ s) :
    (∀ n : ℕ, vaccinationOrbit R₀ 0 s p₀ n < herdImmunityThreshold R₀ s) ∧
      Tendsto (vaccinationOrbit R₀ 0 s p₀) atTop (𝓝 (subthresholdFixedPoint s)) := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hs_mem : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  set p_crit : ℝ := herdImmunityThreshold R₀ s
  set p_star : ℝ := subthresholdFixedPoint s
  set G : ℝ → ℝ := vaccinationMap R₀ 0 s
  set p : ℕ → ℝ := vaccinationOrbit R₀ 0 s p₀
  have hps_lt_pc : p_star < p_crit :=
    (subthresholdFixedPoint_lt_herdImmunityThreshold_iff hR₀ hs).mpr hsc
  have hps_mem : p_star ∈ Ioo 0 1 := subthresholdFixedPoint_mem_unit_Ioo hR₀ hs hsc
  have hcontr_le : ∀ q : ℝ, q ∈ Icc 0 1 → q < p_crit → |G q - p_star| ≤ |q - p_star| := by
    intro q hq hq_lt
    have hfq_pos : 0 < infectedSusceptibleFrac R₀ s q :=
      infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hq hq_lt
    have hfq_lt1 : infectedSusceptibleFrac R₀ s q < 1 :=
      infectedSusceptibleFrac_lt_one hR₀_pos hs_mem hq
    have hmul_pos : 0 < (2 - s) * infectedSusceptibleFrac R₀ s q :=
      mul_pos (by linarith [hs.2]) hfq_pos
    have hmul_lt2 : (2 - s) * infectedSusceptibleFrac R₀ s q < 2 := by
      nlinarith [hs.1, hfq_lt1]
    have habs_lt1 : |1 - (2 - s) * infectedSusceptibleFrac R₀ s q| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [vaccinationMap_zero_cost_sub_subthresholdFixedPoint hs.2, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) habs_lt1.le
  have hexists_bound : (∀ n : ℕ, p n < p_crit) ∧
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b < p_crit ∧ ∀ k : ℕ, p (1 + k) ∈ Icc 0 b := by
    rcases le_or_gt p_star p₀ with hps_le | hp₀_lt_ps
    · have hinvA : ∀ n : ℕ, |p n - p_star| ≤ p₀ - p_star ∧ p n < p_crit := by
        intro n
        induction n with
        | zero =>
          change |p₀ - p_star| ≤ p₀ - p_star ∧ p₀ < p_crit
          rw [abs_of_nonneg (sub_nonneg.mpr hps_le)]
          exact ⟨le_rfl, hp₀_lt⟩
        | succ n ih =>
          have hpn_mem : p n ∈ Icc 0 1 := vaccinationOrbit_mem_unitInterval hR₀_pos
            ⟨le_rfl, zero_le_one⟩ hs_mem hp₀ n
          rw [show p (n + 1) = G (p n) from vaccinationOrbit_succ R₀ 0 s p₀ n]
          have hle1 : |G (p n) - p_star| ≤ p₀ - p_star :=
            (hcontr_le (p n) hpn_mem ih.2).trans ih.1
          have hle2 : G (p n) ≤ p₀ := by linarith [(abs_le.mp hle1).2]
          exact ⟨hle1, hle2.trans_lt hp₀_lt⟩
      refine ⟨fun n ↦ (hinvA n).2, p₀, hp₀.1, hp₀.2, hp₀_lt, fun k ↦ ?_⟩
      have hmem := vaccinationOrbit_mem_unitInterval hR₀_pos
        ⟨le_rfl, zero_le_one⟩ hs_mem hp₀ (1 + k)
      have hle : p (1 + k) ≤ p₀ := by linarith [(abs_le.mp (hinvA (1 + k)).1).2]
      exact ⟨hmem.1, hle⟩
    · rcases le_or_gt p_star (p 1) with hps_le1 | hp₁_lt_ps
      · have hp1_mem : p 1 ∈ Icc 0 1 :=
          vaccinationOrbit_mem_unitInterval hR₀_pos ⟨le_rfl, zero_le_one⟩ hs_mem hp₀ 1
        have hinvB : ∀ k : ℕ, |p (1 + k) - p_star| ≤ p 1 - p_star ∧ p (1 + k) < p_crit := by
          intro k
          induction k with
          | zero =>
            rw [Nat.add_zero, abs_of_nonneg (sub_nonneg.mpr hps_le1)]
            exact ⟨le_rfl, hp₁_lt⟩
          | succ k ih =>
            have hpk_mem : p (1 + k) ∈ Icc 0 1 := vaccinationOrbit_mem_unitInterval hR₀_pos
              ⟨le_rfl, zero_le_one⟩ hs_mem hp₀ (1 + k)
            rw [← Nat.add_assoc, show p (1 + k + 1) = G (p (1 + k)) from
              vaccinationOrbit_succ R₀ 0 s p₀ (1 + k)]
            have hle1 : |G (p (1 + k)) - p_star| ≤ p 1 - p_star :=
              (hcontr_le (p (1 + k)) hpk_mem ih.2).trans ih.1
            have hle2 : G (p (1 + k)) ≤ p 1 := by linarith [(abs_le.mp hle1).2]
            exact ⟨hle1, hle2.trans_lt hp₁_lt⟩
        refine ⟨fun n ↦ ?_, p 1, hp1_mem.1, hp1_mem.2, hp₁_lt, fun k ↦ ?_⟩
        · cases n with
          | zero => exact hp₀_lt
          | succ n =>
            rw [Nat.add_comm]
            exact (hinvB n).2
        · have hmem := vaccinationOrbit_mem_unitInterval hR₀_pos ⟨le_rfl, zero_le_one⟩ hs_mem hp₀
            (1 + k)
          have hle : p (1 + k) ≤ p 1 := by linarith [(abs_le.mp (hinvB k).1).2]
          exact ⟨hmem.1, hle⟩
      · have hfac₀_pos : 0 < 1 - (2 - s) * infectedSusceptibleFrac R₀ s p₀ := by
          have h1eq := vaccinationMap_zero_cost_sub_subthresholdFixedPoint (R₀ := R₀) (p := p₀) hs.2
          change p 1 - p_star = (1 - (2 - s) * infectedSusceptibleFrac R₀ s p₀) * (p₀ - p_star)
            at h1eq
          by_contra hle
          push Not at hle
          have hnn : 0 ≤ (1 - (2 - s) * infectedSusceptibleFrac R₀ s p₀) * (p₀ - p_star) :=
            mul_nonneg_of_nonpos_of_nonpos hle (by linarith)
          linarith
        have hinvC : ∀ k : ℕ, p₀ ≤ p (1 + k) ∧ p (1 + k) < p_star := by
          intro k
          induction k with
          | zero =>
            rw [Nat.add_zero]
            have h1eq := vaccinationMap_zero_cost_sub_subthresholdFixedPoint
              (R₀ := R₀) (p := p₀) hs.2
            change p 1 - p_star = (1 - (2 - s) * infectedSusceptibleFrac R₀ s p₀) * (p₀ - p_star)
              at h1eq
            have hf₀_pos : 0 < infectedSusceptibleFrac R₀ s p₀ :=
              infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hp₀ hp₀_lt
            have hfac₀_lt1 : 1 - (2 - s) * infectedSusceptibleFrac R₀ s p₀ < 1 := by
              nlinarith [hs.2, hf₀_pos]
            have hgt : p₀ - p_star < p 1 - p_star := by nlinarith
            exact ⟨by linarith, hp₁_lt_ps⟩
          | succ k ih =>
            have hpk_sub : p (1 + k) ∈ Icc 0 (min 1 p_crit) :=
              ⟨hp₀.1.trans ih.1, le_min (ih.2.le.trans hps_mem.2.le) (ih.2.le.trans hps_lt_pc.le)⟩
            have hp₀_sub : p₀ ∈ Icc 0 (min 1 p_crit) := ⟨hp₀.1, le_min hp₀.2 hp₀_lt.le⟩
            have hfk_le : infectedSusceptibleFrac R₀ s (p (1 + k)) ≤
                infectedSusceptibleFrac R₀ s p₀ :=
              (infectedSusceptibleFrac_strictAntiOn hR₀ hs).antitoneOn hp₀_sub hpk_sub ih.1
            have hfack_pos : 0 < 1 - (2 - s) * infectedSusceptibleFrac R₀ s (p (1 + k)) := by
              nlinarith [hs.2, hfk_le, hfac₀_pos]
            have hfk_pos : 0 < infectedSusceptibleFrac R₀ s (p (1 + k)) :=
              infectedSusceptibleFrac_pos_of_lt hR₀_pos hs
                ⟨hp₀.1.trans ih.1, ih.2.le.trans hps_mem.2.le⟩ (ih.2.trans hps_lt_pc)
            have hfack_lt1 : 1 - (2 - s) * infectedSusceptibleFrac R₀ s (p (1 + k)) < 1 := by
              nlinarith [hs.2, hfk_pos]
            rw [← Nat.add_assoc, show p (1 + k + 1) = G (p (1 + k)) from
              vaccinationOrbit_succ R₀ 0 s p₀ (1 + k)]
            have hkeq := vaccinationMap_zero_cost_sub_subthresholdFixedPoint
              (R₀ := R₀) (p := p (1 + k)) hs.2
            change G (p (1 + k)) - p_star =
              (1 - (2 - s) * infectedSusceptibleFrac R₀ s (p (1 + k))) * (p (1 + k) - p_star)
              at hkeq
            have hlt_ps : G (p (1 + k)) - p_star < 0 := by
              rw [hkeq]
              exact mul_neg_of_pos_of_neg hfack_pos (by linarith [ih.2])
            have hgt_pk : p (1 + k) - p_star < G (p (1 + k)) - p_star := by nlinarith [ih.2]
            exact ⟨by linarith [ih.1], by linarith⟩
        refine ⟨fun n ↦ ?_, p_star, hps_mem.1.le, hps_mem.2.le, hps_lt_pc, fun k ↦ ?_⟩
        · cases n with
          | zero => exact hp₀_lt
          | succ n =>
            rw [Nat.add_comm]
            exact (hinvC n).2.trans hps_lt_pc
        · exact ⟨hp₀.1.trans (hinvC k).1, (hinvC k).2.le⟩
  obtain ⟨hall_lt, b, hb0, hb_le1, hb_lt_pc, hmem_b⟩ := hexists_bound
  let rate : ℝ → ℝ := fun q ↦ |1 - (2 - s) * infectedSusceptibleFrac R₀ s q|
  have hrate_cont : ContinuousOn rate (Icc 0 b) := by
    refine Continuous.comp_continuousOn continuous_abs ?_
    exact continuousOn_const.sub (continuousOn_const.mul
      ((continuousOn_infectedSusceptibleFrac hR₀_pos hs_mem).mono (Icc_subset_Icc_right hb_le1)))
  obtain ⟨q_max, hq_max_mem, hq_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hb0⟩ hrate_cont
  set κ : ℝ := rate q_max
  have hκ_nn : 0 ≤ κ := abs_nonneg _
  have hκ_lt1 : κ < 1 := by
    have hq1 : q_max ∈ Icc 0 1 := ⟨hq_max_mem.1, hq_max_mem.2.trans hb_le1⟩
    have hq_pc : q_max < p_crit := hq_max_mem.2.trans_lt hb_lt_pc
    have hfq_pos : 0 < infectedSusceptibleFrac R₀ s q_max :=
      infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hq1 hq_pc
    have hfq_lt1 : infectedSusceptibleFrac R₀ s q_max < 1 :=
      infectedSusceptibleFrac_lt_one hR₀_pos hs_mem hq1
    have hmul_pos : 0 < (2 - s) * infectedSusceptibleFrac R₀ s q_max :=
      mul_pos (by linarith [hs.2]) hfq_pos
    have hmul_lt2 : (2 - s) * infectedSusceptibleFrac R₀ s q_max < 2 := by
      nlinarith [hs.1, hfq_lt1]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hgeom : ∀ k : ℕ, |p (1 + k) - p_star| ≤ κ ^ k * |p 1 - p_star| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, show p (1 + k + 1) = G (p (1 + k)) from
        vaccinationOrbit_succ R₀ 0 s p₀ (1 + k),
        vaccinationMap_zero_cost_sub_subthresholdFixedPoint hs.2, abs_mul]
      have hrate_le : rate (p (1 + k)) ≤ κ := hq_max (hmem_b k)
      calc rate (p (1 + k)) * |p (1 + k) - p_star|
        _ ≤ κ * |p (1 + k) - p_star| := mul_le_mul_of_nonneg_right hrate_le (abs_nonneg _)
        _ ≤ κ * (κ ^ k * |p 1 - p_star|) := mul_le_mul_of_nonneg_left ih hκ_nn
        _ = κ ^ (k + 1) * |p 1 - p_star| := by rw [pow_succ']; ring
  have hlim_sub : Tendsto (fun k ↦ p (k + 1)) atTop (𝓝 p_star) := by
    have h0 : Tendsto (fun k ↦ |p (k + 1) - p_star|) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun k ↦ κ ^ k * |p 1 - p_star|) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nn hκ_lt1).mul_const |p 1 - p_star|
      exact squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun k ↦ by rw [Nat.add_comm]; exact hgeom k) hmaj
    have hsub0 : Tendsto (fun k ↦ p (k + 1) - p_star) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
    simpa using hsub0.add_const p_star
  exact ⟨hall_lt, (tendsto_add_atTop_iff_nat 1).mp hlim_sub⟩

private lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ ↦ by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let g₂ : ℝ → ℝ := fun u ↦ (1 - u + u ^ 2 / 2) - Real.exp (-u)
    have hg₂_cont : ContinuousOn g₂ (Icc 0 t) :=
      (((continuous_const.sub continuous_id).add (continuous_id.pow 2 |>.div_const 2)).sub
        continuous_id.neg.rexp).continuousOn
    have hg₂_mono : MonotoneOn g₂ (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg₂_cont
        (fun u _ ↦ by fun_prop) (fun u hu ↦ ?_)
      rw [interior_Icc] at hu
      have hd : HasDerivAt g₂ (Real.exp (-u) - (1 - u)) u := by
        convert (((hasDerivAt_id' u).const_sub 1).add ((hasDerivAt_pow 2 u).div_const 2)).sub
          ((hasDerivAt_id' u).neg.exp) using 1
        simp only [Pi.neg_apply]
        ring
      rw [hd.deriv]
      linarith [h1 u hu.1.le]
    have h0t : g₂ 0 ≤ g₂ t := hg₂_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hg0 : g₂ 0 = 0 := by simp [g₂]
    rw [hg0] at h0t
    dsimp [g₂] at h0t
    linarith
  let g₃ : ℝ → ℝ := fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hg₃_cont : ContinuousOn g₃ (Icc 0 x) :=
    (continuous_id.neg.rexp.sub
      (((continuous_const.sub continuous_id).add (continuous_id.pow 2 |>.div_const 2)).sub
        (continuous_id.pow 3 |>.div_const 6))).continuousOn
  have hg₃_mono : MonotoneOn g₃ (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hg₃_cont
      (fun u _ ↦ by fun_prop) (fun u hu ↦ ?_)
    rw [interior_Icc] at hu
    have hd : HasDerivAt g₃ ((1 - u + u ^ 2 / 2) - Real.exp (-u)) u := by
      convert ((hasDerivAt_id' u).neg.exp).sub
        ((((hasDerivAt_id' u).const_sub 1).add ((hasDerivAt_pow 2 u).div_const 2)).sub
          ((hasDerivAt_pow 3 u).div_const 6)) using 1
      simp only [Pi.neg_apply]
      ring
    rw [hd.deriv]
    linarith [h2 u hu.1.le]
  have h0x : g₃ 0 ≤ g₃ x := hg₃_mono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have hg0 : g₃ 0 = 0 := by simp [g₃]
  rw [hg0] at h0x
  dsimp [g₃] at h0x
  linarith

private lemma exp_ge_quintic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t ≤ Real.exp t := fun t _ ↦ by
    linarith [Real.add_one_le_exp t]
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    let g₂ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
    have hg₂_mono : MonotoneOn g₂ (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by fun_prop)
        (fun u _ ↦ by fun_prop) (fun u hu ↦ ?_)
      rw [interior_Icc] at hu
      have hd : HasDerivAt g₂ (Real.exp u - (1 + u)) u := by
        convert (Real.hasDerivAt_exp u).sub
          (((hasDerivAt_id' u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)) using 1
        ring
      rw [hd.deriv]
      linarith [h1 u hu.1.le]
    have h0t : g₂ 0 ≤ g₂ t := hg₂_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hg0 : g₂ 0 = 0 := by simp [g₂]
    rw [hg0] at h0t; dsimp [g₂] at h0t; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
    intro t ht
    let g₃ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
    have hg₃_mono : MonotoneOn g₃ (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by fun_prop)
        (fun u _ ↦ by fun_prop) (fun u hu ↦ ?_)
      rw [interior_Icc] at hu
      have hd : HasDerivAt g₃ (Real.exp u - (1 + u + u ^ 2 / 2)) u := by
        convert (Real.hasDerivAt_exp u).sub
          ((((hasDerivAt_id' u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)).add
            ((hasDerivAt_pow 3 u).div_const 6)) using 1
        ring
      rw [hd.deriv]
      linarith [h2 u hu.1.le]
    have h0t : g₃ 0 ≤ g₃ t := hg₃_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hg0 : g₃ 0 = 0 := by simp [g₃]
    rw [hg0] at h0t; dsimp [g₃] at h0t; linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
    intro t ht
    let g₄ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)
    have hg₄_mono : MonotoneOn g₄ (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by fun_prop)
        (fun u _ ↦ by fun_prop) (fun u hu ↦ ?_)
      rw [interior_Icc] at hu
      have hd : HasDerivAt g₄ (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) u := by
        convert (Real.hasDerivAt_exp u).sub
          (((((hasDerivAt_id' u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)).add
            ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 4 u).div_const 24)) using 1
        ring
      rw [hd.deriv]
      linarith [h3 u hu.1.le]
    have h0t : g₄ 0 ≤ g₄ t := hg₄_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hg0 : g₄ 0 = 0 := by simp [g₄]
    rw [hg0] at h0t; dsimp [g₄] at h0t; linarith
  let g₅ : ℝ → ℝ := fun u ↦
    Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120)
  have hg₅_mono : MonotoneOn g₅ (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (by fun_prop)
      (fun u _ ↦ by fun_prop) (fun u hu ↦ ?_)
    rw [interior_Icc] at hu
    have hd : HasDerivAt g₅ (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)) u := by
      convert (Real.hasDerivAt_exp u).sub
        ((((((hasDerivAt_id' u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 4 u).div_const 24)).add
            ((hasDerivAt_pow 5 u).div_const 120)) using 1
      ring
    rw [hd.deriv]
    linarith [h4 u hu.1.le]
  have h0x : g₅ 0 ≤ g₅ x := hg₅_mono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have hg0 : g₅ 0 = 0 := by simp [g₅]
  rw [hg0] at h0x; dsimp [g₅] at h0x; linarith

/-- Upper bound `sirFinalSize (7 / 5) 0 < 3 / 5` on the unmitigated seasonal-influenza final
epidemic size at $\mathcal{R}_0 = 1.4 = 7 / 5$. -/
theorem sirFinalSize_seven_fifths_zero_lt :
    sirFinalSize (7 / 5) 0 < 3 / 5 := by
  by_contra hle
  push Not at hle
  set φ : ℝ := sirFinalSize (7 / 5) 0
  have hφ_lt1 : φ < 1 := by
    simpa using sirFinalSize_lt_sub_one (R₀ := 7 / 5) (x := 0) (by norm_num) ⟨le_rfl, zero_lt_one⟩
  have himp : φ = 1 - Real.exp (-(7 / 5) * φ) := by
    simpa using sirFinalSize_implicit_eq (R₀ := 7 / 5) (x := 0) (by norm_num) ⟨le_rfl, zero_le_one⟩
  have hcub := exp_neg_ge_cubic (x := (7 / 5) * φ) (by linarith)
  have hφ_le : φ ≤ (7 / 5) * φ - ((7 / 5) * φ) ^ 2 / 2 + ((7 / 5) * φ) ^ 3 / 6 := by
    have heq : -((7 / 5) * φ) = -(7 / 5) * φ := by ring
    rw [heq] at hcub
    linarith
  have hdiv : 1 ≤ (7 / 5) - (7 / 5) ^ 2 * φ / 2 + (7 / 5) ^ 3 * φ ^ 2 / 6 := by
    have hmul : φ * 1 ≤ φ * ((7 / 5) - (7 / 5) ^ 2 * φ / 2 + (7 / 5) ^ 3 * φ ^ 2 / 6) := by
      linarith [show φ * ((7 / 5) - (7 / 5) ^ 2 * φ / 2 + (7 / 5) ^ 3 * φ ^ 2 / 6) =
        (7 / 5) * φ - ((7 / 5) * φ) ^ 2 / 2 + ((7 / 5) * φ) ^ 3 / 6 by ring]
    exact le_of_mul_le_mul_left hmul (by linarith)
  have hquad : (7 / 5) - (7 / 5) ^ 2 * φ / 2 + (7 / 5) ^ 3 * φ ^ 2 / 6 ≤
      (7 / 5) - (7 / 5) ^ 2 * (3 / 5) / 2 + (7 / 5) ^ 3 * (3 / 5) ^ 2 / 6 := by
    nlinarith [sq_nonneg (φ - 3 / 5)]
  linarith [show (7 / 5 : ℝ) - (7 / 5) ^ 2 * (3 / 5) / 2 +
    (7 / 5) ^ 3 * (3 / 5) ^ 2 / 6 < 1 by norm_num]

/-- **Unconditional Region I convergence for seasonal influenza ($\mathcal{R}_0 = 7 / 5$,
Figure 5)**: at $\mathcal{R}_0 = 1.4 = 7 / 5$ and $r = 0$, for every `s ∈ (0, 1]` with
`s < criticalEfficacy (7 / 5)` (`= 4 / 9`) and every `p₀ ∈ [0, 1]` with
`p₀ < herdImmunityThreshold (7 / 5) s`, the trajectory never surpasses
`herdImmunityThreshold (7 / 5) s` and converges to `subthresholdFixedPoint s`. -/
theorem regionI_seven_fifths_unconditional {s p₀ : ℝ}
    (hs : s ∈ Ioc 0 1) (hsc : s < criticalEfficacy (7 / 5))
    (hp₀ : p₀ ∈ Icc 0 1) (hp₀_lt : p₀ < herdImmunityThreshold (7 / 5) s) :
    (∀ n : ℕ, vaccinationOrbit (7 / 5) 0 s p₀ n < herdImmunityThreshold (7 / 5) s) ∧
      Tendsto (vaccinationOrbit (7 / 5) 0 s p₀) atTop (𝓝 (subthresholdFixedPoint s)) := by
  have hR₀ : (1 : ℝ) < 7 / 5 := by norm_num
  have hR₀_pos : (0 : ℝ) < 7 / 5 := by norm_num
  set p_crit : ℝ := herdImmunityThreshold (7 / 5) s
  set p_star : ℝ := subthresholdFixedPoint s
  set f₀ : ℝ := infectedSusceptibleFrac (7 / 5) s p₀
  have hps_lt_pc : p_star < p_crit :=
    (subthresholdFixedPoint_lt_herdImmunityThreshold_iff hR₀ hs).mpr hsc
  have hf₀_pos : 0 < f₀ := infectedSusceptibleFrac_pos_of_lt hR₀_pos hs hp₀ hp₀_lt
  have hf₀_le_f00 : f₀ ≤ infectedSusceptibleFrac (7 / 5) s 0 :=
    (infectedSusceptibleFrac_strictAntiOn hR₀ hs).antitoneOn
      ⟨le_rfl, le_min zero_le_one (herdImmunityThreshold_pos hR₀ hs.1).le⟩
      ⟨hp₀.1, le_min hp₀.2 hp₀_lt.le⟩ hp₀.1
  have hf00_eq : infectedSusceptibleFrac (7 / 5) s 0 = sirFinalSize (7 / 5) 0 := by
    rw [infectedSusceptibleFrac_eq_div (by linarith : s * 0 < 1)]
    simp
  have hf₀_lt : f₀ < 3 / 5 :=
    (hf₀_le_f00.trans_eq hf00_eq).trans_lt sirFinalSize_seven_fifths_zero_lt
  have hp₁_lt : vaccinationOrbit (7 / 5) 0 s p₀ 1 < p_crit := by
    rw [vaccinationOrbit_succ, vaccinationOrbit_zero]
    rcases le_or_gt p_star p₀ with hps_le | hp₀_lt_ps
    · have h1eq := vaccinationMap_zero_cost_sub_subthresholdFixedPoint (R₀ := 7 / 5) (p := p₀) hs.2
      change vaccinationMap (7 / 5) 0 s p₀ - p_star = (1 - (2 - s) * f₀) * (p₀ - p_star) at h1eq
      have hmul_pos : 0 < (2 - s) * f₀ := mul_pos (by linarith [hs.2]) hf₀_pos
      have hmul_lt : (2 - s) * f₀ < 6 / 5 := by nlinarith [hs.1, hf₀_lt]
      have hle_p0 : vaccinationMap (7 / 5) 0 s p₀ ≤ p₀ := by nlinarith
      exact hle_p0.trans_lt hp₀_lt
    · rcases le_or_gt 0 (1 - (2 - s) * f₀) with hfac_nn | hfac_neg
      · have h1eq := vaccinationMap_zero_cost_sub_subthresholdFixedPoint
          (R₀ := 7 / 5) (p := p₀) hs.2
        change vaccinationMap (7 / 5) 0 s p₀ - p_star = (1 - (2 - s) * f₀) * (p₀ - p_star) at h1eq
        have hle_ps : vaccinationMap (7 / 5) 0 s p₀ ≤ p_star := by nlinarith
        exact hle_ps.trans_lt hps_lt_pc
      · have hadd := vaccinationMap_zero_cost_eq_add_mul (7 / 5) s p₀
        change vaccinationMap (7 / 5) 0 s p₀ = f₀ + (1 - (2 - s) * f₀) * p₀ at hadd
        have hle_f0 : vaccinationMap (7 / 5) 0 s p₀ ≤ f₀ := by nlinarith [hp₀.1]
        have hsc_val : criticalEfficacy (7 / 5) = 4 / 9 := by
          rw [criticalEfficacy_def]; norm_num
        have hs_lt : s < 4 / 9 := hsc_val ▸ hsc
        have hpc_gt : 3 / 5 < p_crit := by
          change 3 / 5 < herdImmunityThreshold (7 / 5) s
          rw [herdImmunityThreshold_def]
          have h1 : (1 : ℝ) - 1 / (7 / 5) = 2 / 7 := by norm_num
          rw [h1, show (1 / s) * (2 / 7) = 2 / (7 * s) by ring, lt_div_iff₀ (by linarith [hs.1])]
          linarith
        linarith
  exact regionI_tendsto_subthresholdFixedPoint hR₀ hs hsc hp₀ hp₀_lt hp₁_lt

/-- **Errata counterexample to the unguarded Region I claim in the Appendix**
(`arXiv:2101.07926v1`, line 297): at $\mathcal{R}_0 = 2$, $r = 0$, $s = 13/20$, and $p_0 = 0$,
both inequalities $p_0 < p_{\mathrm{crit}} = 10/13$ and $s < s_{\mathrm{crit}} = 2/3$ hold, yet
$p_1 = \phi(0) > 39/50 > 10/13 = p_{\mathrm{crit}}$, so the trajectory jumps into Region III in
one step and remains fixed at $p_1$ rather than converging to $p^* = 20/27$. -/
theorem appendix_regionI_overshoot_counterexample :
    1 < (2 : ℝ) ∧
    (13 / 20 : ℝ) ∈ Ioc 0 1 ∧
    (0 : ℝ) ∈ Icc 0 1 ∧
    (0 : ℝ) < herdImmunityThreshold 2 (13 / 20) ∧
    (13 / 20 : ℝ) < criticalEfficacy 2 ∧
    herdImmunityThreshold 2 (13 / 20) < vaccinationOrbit 2 0 (13 / 20) 0 1 ∧
    (∀ n : ℕ, 1 ≤ n →
      vaccinationOrbit 2 0 (13 / 20) 0 n = vaccinationOrbit 2 0 (13 / 20) 0 1) ∧
    ¬ Tendsto (vaccinationOrbit 2 0 (13 / 20) 0) atTop
      (𝓝 (subthresholdFixedPoint (13 / 20))) := by
  have hpc_val : herdImmunityThreshold 2 (13 / 20) = 10 / 13 := by
    rw [herdImmunityThreshold_def]; norm_num
  have hsc_val : criticalEfficacy 2 = 2 / 3 := by
    rw [criticalEfficacy_def]; norm_num
  have hps_val : subthresholdFixedPoint (13 / 20) = 20 / 27 := by
    rw [subthresholdFixedPoint_def]; norm_num
  have hp1_eq : vaccinationOrbit 2 0 (13 / 20) 0 1 = sirFinalSize 2 0 := by
    rw [vaccinationOrbit_succ, vaccinationOrbit_zero, vaccinationMap_def,
      infectedSusceptibleFrac_eq_div (by norm_num : (13 / 20 : ℝ) * 0 < 1)]
    simp
  have hphi_gt : 39 / 50 < sirFinalSize 2 0 := by
    let ψ : ℝ → ℝ := fun u ↦ 1 - Real.exp (-2 * u) - u
    have hψ_cont : ContinuousOn ψ (Icc (39 / 50) 1) :=
      ((continuous_const.sub (continuous_const.mul continuous_id).rexp).sub
        continuous_id).continuousOn
    have hψ1 : ψ 1 < 0 := by
      dsimp [ψ]
      rw [mul_one]
      linarith [exp_pos (-2 : ℝ)]
    have hψ0 : 0 < ψ (39 / 50) := by
      dsimp [ψ]
      have hqu := exp_ge_quintic (x := 39 / 25) (by norm_num)
      have hpoly_gt : (11 / 50 : ℝ)⁻¹ < 1 + (39 / 25 : ℝ) + (39 / 25) ^ 2 / 2 +
          (39 / 25) ^ 3 / 6 + (39 / 25) ^ 4 / 24 + (39 / 25) ^ 5 / 120 := by norm_num
      have hinv_lt : Real.exp (-2 * (39 / 50)) < 11 / 50 := by
        rw [show (-2 : ℝ) * (39 / 50) = -(39 / 25) by ring, Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (hpoly_gt.trans_le hqu)
      linarith
    obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc' (by norm_num : (39 / 50 : ℝ) ≤ 1)
      hψ_cont ⟨hψ1.le, hψ0.le⟩
    dsimp [ψ] at hy_zero
    have hy_pos : 0 < y := by linarith [hy_mem.1]
    have hy_imp : y = (1 - 0) * (1 - Real.exp (-2 * y)) := by linarith
    have hy_eq := (sirFinalSize_unique_pos (R₀ := 2) (x := 0) (y := y) (by norm_num)
      ⟨le_rfl, zero_le_one⟩ hy_pos hy_imp).2
    have h39_lt : 39 / 50 < y := lt_of_le_of_ne hy_mem.1 fun h ↦ by
      rw [← h] at hy_zero
      dsimp [ψ] at hψ0
      linarith
    linarith [hy_eq]
  have hp1_gt : herdImmunityThreshold 2 (13 / 20) < vaccinationOrbit 2 0 (13 / 20) 0 1 := by
    rw [hpc_val, hp1_eq]
    linarith
  have hspring := regionIII_springboard_herdImmunity (R₀ := 2) (s := 13 / 20) (p₀ := 0)
    (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩
    (by rw [hpc_val]; norm_num) hp1_gt.le
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩,
    by rw [hpc_val]; norm_num, by rw [hsc_val]; norm_num, hp1_gt, hspring.1, fun htend ↦ ?_⟩
  have heq := tendsto_nhds_unique hspring.2 htend
  rw [hps_val] at heq
  rw [hpc_val] at hp1_gt
  linarith

private lemma fig6_moderate_step_lt (p₀ b : ℝ) (hp₀ : p₀ ∈ Icc 0 1) (_hb : b ∈ Icc 0 1)
    (hp₀_lt : p₀ < 10 / 21)
    (hz_bound : ∀ t ∈ Icc b 1,
      let z := (7 / 5 : ℝ) * (1 - (3 / 5) * p₀)
      z - z ^ 2 * t / 2 + z ^ 3 * t ^ 2 / 6 < 1)
    (hstep_bound : (1 - (7 / 5) * p₀) * b + p₀ < 10 / 21)
    (hcoeff_pos : 0 ≤ 1 - (7 / 5) * p₀) :
    vaccinationOrbit (7 / 5) 0 (3 / 5) p₀ 1 < herdImmunityThreshold (7 / 5) (3 / 5) := by
  have hpc_val : herdImmunityThreshold (7 / 5) (3 / 5) = 10 / 21 := by
    rw [herdImmunityThreshold_def]; norm_num
  set z : ℝ := (7 / 5) * (1 - (3 / 5) * p₀)
  set f : ℝ := infectedSusceptibleFrac (7 / 5) (3 / 5) p₀
  have hsp_lt1 : (3 / 5 : ℝ) * p₀ < 1 := by nlinarith [hp₀.2]
  have h1sp_pos : 0 < 1 - (3 / 5 : ℝ) * p₀ := sub_pos.mpr hsp_lt1
  have hz_pos : 0 < z := mul_pos (by norm_num) h1sp_pos
  have hf_pos : 0 < f := infectedSusceptibleFrac_pos_of_lt (by norm_num) ⟨by norm_num, by norm_num⟩
    hp₀ (by rw [hpc_val]; exact hp₀_lt)
  have hf_lt1 : f < 1 := infectedSusceptibleFrac_lt_one (by norm_num)
    ⟨by norm_num, by norm_num⟩ hp₀
  have hf_lt_b : f < b := by
    by_contra hge
    push Not at hge
    have hphi_eq : sirFinalSize (7 / 5) ((3 / 5) * p₀) = f * (1 - (3 / 5) * p₀) := by
      have hdiv := infectedSusceptibleFrac_eq_div (R₀ := 7 / 5) (s := 3 / 5) (p := p₀) hsp_lt1
      change f = sirFinalSize (7 / 5) ((3 / 5) * p₀) / (1 - (3 / 5) * p₀) at hdiv
      exact (div_eq_iff h1sp_pos.ne').mp hdiv.symm
    have hexp_eq : f = 1 - Real.exp (-(z * f)) := by
      have hexp := infectedSusceptibleFrac_eq_one_sub_exp (s := 3 / 5) (p := p₀)
        (by norm_num : (0 : ℝ) < 7 / 5) ⟨by norm_num, by norm_num⟩ hp₀
      change f = 1 - Real.exp (-(7 / 5) * sirFinalSize (7 / 5) ((3 / 5) * p₀)) at hexp
      rw [hphi_eq] at hexp
      convert hexp using 3
      dsimp [z]
      ring
    have hcub := exp_neg_ge_cubic (x := z * f) (mul_nonneg hz_pos.le hf_pos.le)
    have hf_le : f ≤ z * f - (z * f) ^ 2 / 2 + (z * f) ^ 3 / 6 := by linarith
    have hdiv : 1 ≤ z - z ^ 2 * f / 2 + z ^ 3 * f ^ 2 / 6 := by
      have hmul : f * 1 ≤ f * (z - z ^ 2 * f / 2 + z ^ 3 * f ^ 2 / 6) := by
        linarith [show f * (z - z ^ 2 * f / 2 + z ^ 3 * f ^ 2 / 6) =
          z * f - (z * f) ^ 2 / 2 + (z * f) ^ 3 / 6 by ring]
      exact le_of_mul_le_mul_left hmul hf_pos
    have hlt1 := hz_bound f ⟨hge, hf_lt1.le⟩
    dsimp only at hlt1
    linarith
  rw [hpc_val, vaccinationOrbit_succ, vaccinationOrbit_zero, vaccinationMap_zero_cost_eq_add_mul]
  change f + (1 - (2 - 3 / 5) * f) * p₀ < 10 / 21
  have hid : f + (1 - (2 - 3 / 5) * f) * p₀ = (1 - (7 / 5) * p₀) * f + p₀ := by ring
  rw [hid]
  have hmul_le : (1 - (7 / 5) * p₀) * f ≤ (1 - (7 / 5) * p₀) * b :=
    mul_le_mul_of_nonneg_left hf_lt_b.le hcoeff_pos
  linarith

/-- **Concrete trajectories for Figure 6** (Section 4.1, $\mathcal{R}_0 = 7/5$, $r = 0$, $s = 3/5$,
where $p_{\mathrm{crit}} = 10/21$ and $s_{\mathrm{crit}} = 4/9 \le 3/5$):
1. Starting at $p_0 = 0$ (Region III, lighter curve), $p_1 > 10/21$ and $p_n = p_1$ for all
   $n \ge 1$ (inefficient sustained overvaccination).
2. Starting at moderate initial vaccination $p_0 = 1/5$ (Figure 6 darker curve, Region IV) or
   $p_0 = 3/10$ (Region IV), $p_1 < 10/21$, so the sequence $(p_n)_{n \ge 0}$ is strictly
   increasing and converges asymptotically to the optimal threshold $p_{\mathrm{crit}} = 10/21$. -/
theorem fig6_springboard_and_optimal_witness :
    let R₀ : ℝ := 7 / 5
    let s : ℝ := 3 / 5
    herdImmunityThreshold R₀ s = 10 / 21 ∧
    criticalEfficacy R₀ ≤ s ∧
    (10 / 21 < vaccinationOrbit R₀ 0 s 0 1 ∧
      ∀ n : ℕ, 1 ≤ n → vaccinationOrbit R₀ 0 s 0 n = vaccinationOrbit R₀ 0 s 0 1) ∧
    (StrictMono (vaccinationOrbit R₀ 0 s (1 / 5)) ∧
      Tendsto (vaccinationOrbit R₀ 0 s (1 / 5)) atTop (𝓝 (10 / 21))) ∧
    (StrictMono (vaccinationOrbit R₀ 0 s (3 / 10)) ∧
      Tendsto (vaccinationOrbit R₀ 0 s (3 / 10)) atTop (𝓝 (10 / 21))) := by
  intro R₀ s
  have hpc_val : herdImmunityThreshold R₀ s = 10 / 21 := by
    dsimp [R₀, s]; rw [herdImmunityThreshold_def]; norm_num
  have hsc_le : criticalEfficacy R₀ ≤ s := by
    dsimp [R₀, s]; rw [criticalEfficacy_def]; norm_num
  have hp1_zero : 10 / 21 < vaccinationOrbit R₀ 0 s 0 1 := by
    dsimp [R₀, s]
    rw [vaccinationOrbit_succ, vaccinationOrbit_zero, vaccinationMap_def,
      infectedSusceptibleFrac_eq_div (by norm_num : (3 / 5 : ℝ) * 0 < 1)]
    simp only [mul_zero, sub_zero, div_one, add_zero]
    let ψ : ℝ → ℝ := fun u ↦ 1 - Real.exp (-(7 / 5) * u) - u
    have hψ_cont : ContinuousOn ψ (Icc (1 / 2) 1) :=
      ((continuous_const.sub (continuous_const.mul continuous_id).rexp).sub
        continuous_id).continuousOn
    have hψ1 : ψ 1 < 0 := by
      dsimp [ψ]; rw [mul_one]; linarith [exp_pos (-(7 / 5 : ℝ))]
    have hψ0 : 0 < ψ (1 / 2) := by
      dsimp [ψ]
      have hqu := exp_ge_quintic (x := 7 / 10) (by norm_num)
      have hpoly_gt : (1 / 2 : ℝ)⁻¹ < 1 + (7 / 10 : ℝ) + (7 / 10) ^ 2 / 2 +
          (7 / 10) ^ 3 / 6 + (7 / 10) ^ 4 / 24 + (7 / 10) ^ 5 / 120 := by norm_num
      have hinv_lt : Real.exp (-(7 / 5) * (1 / 2)) < 1 / 2 := by
        rw [show -(7 / 5 : ℝ) * (1 / 2) = -(7 / 10) by ring, Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (hpoly_gt.trans_le hqu)
      linarith
    obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hψ_cont ⟨hψ1.le, hψ0.le⟩
    dsimp [ψ] at hy_zero
    have hy_pos : 0 < y := by linarith [hy_mem.1]
    have hy_imp : y = (1 - 0) * (1 - Real.exp (-(7 / 5) * y)) := by linarith
    have hy_eq := (sirFinalSize_unique_pos (R₀ := 7 / 5) (x := 0) (y := y) (by norm_num)
      ⟨le_rfl, zero_le_one⟩ hy_pos hy_imp).2
    linarith [hy_mem.1, hy_eq]
  have hp1_zero_ge : herdImmunityThreshold R₀ s ≤ vaccinationOrbit R₀ 0 s 0 1 := by
    rw [hpc_val]; exact hp1_zero.le
  have hspring := regionIII_springboard_herdImmunity (R₀ := R₀) (s := s) (p₀ := 0)
    (by dsimp [R₀]; norm_num) ⟨by dsimp [s]; norm_num, by dsimp [s]; norm_num⟩
    ⟨le_rfl, zero_le_one⟩ (by rw [hpc_val]; norm_num) hp1_zero_ge
  have hp1_fifth : vaccinationOrbit R₀ 0 s (1 / 5) 1 < herdImmunityThreshold R₀ s := by
    dsimp [R₀, s]
    refine fig6_moderate_step_lt (1 / 5) (9 / 25) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (fun t ht ↦ ?_) (by norm_num) (by norm_num)
    dsimp only
    nlinarith [ht.1, ht.2, sq_nonneg (t - 9 / 25)]
  have hregIV_fifth := regionIV_monotone_tendsto_herdImmunityThreshold (R₀ := R₀) (s := s)
    (p₀ := 1 / 5) (by dsimp [R₀]; norm_num) ⟨by dsimp [s]; norm_num, by dsimp [s]; norm_num⟩
    hsc_le ⟨by norm_num, by norm_num⟩ (by rw [hpc_val]; norm_num) hp1_fifth
  rw [hpc_val] at hregIV_fifth
  have hp1_three_tenths : vaccinationOrbit R₀ 0 s (3 / 10) 1 < herdImmunityThreshold R₀ s := by
    dsimp [R₀, s]
    refine fig6_moderate_step_lt (3 / 10) (13 / 50) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (fun t ht ↦ ?_) (by norm_num) (by norm_num)
    dsimp only
    nlinarith [ht.1, ht.2, sq_nonneg (t - 13 / 50)]
  have hregIV_three_tenths := regionIV_monotone_tendsto_herdImmunityThreshold (R₀ := R₀) (s := s)
    (p₀ := 3 / 10) (by dsimp [R₀]; norm_num) ⟨by dsimp [s]; norm_num, by dsimp [s]; norm_num⟩
    hsc_le ⟨by norm_num, by norm_num⟩ (by rw [hpc_val]; norm_num) hp1_three_tenths
  rw [hpc_val] at hregIV_three_tenths
  exact ⟨hpc_val, hsc_le, ⟨hp1_zero, hspring.1⟩,
    ⟨hregIV_fifth.1, hregIV_fifth.2.2⟩, ⟨hregIV_three_tenths.1, hregIV_three_tenths.2.2⟩⟩

end RegionIAndWitnesses

end Papers.arxiv_2101_07926
