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

public import PaperLib.Analysis.ODE.KermackMcKendrick

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coupled Seasonal Influenza and Vaccination Decision Discrete Dynamical System

This module formalizes the conceptual and mathematical model of Papst, O'Keeffe, and Strogatz
(`arXiv:2101.07926v1`, Sections 2–3 and Appendix Equation (A3)):

1. **Effective reproduction number and critical vaccination threshold**:
   `effectiveReproduction R₀ s p = R₀ * (1 - s * p)` and
   `herdImmunityThreshold R₀ s = (1 / s) * (1 - 1 / R₀)`, together with the herd-immunity
   characterization `effectiveReproduction_le_one_iff` and the vanishing criterion
   `sirFinalSize_mul_eq_zero_iff` ($\phi(s p) = 0 \iff p \ge p_{\mathrm{crit}}$ for $0 < s \le 1$,
   $1 < \mathcal{R}_0$, and $p \in [0, 1]$).
2. **Susceptible attack fraction and annual vaccination coverage map**:
   `infectedSusceptibleFrac R₀ s p` (defined as `ODE.sirFinalSize R₀ (s * p) / (1 - s * p)` for
   `s * p < 1` and `0` for `1 ≤ s * p`, avoiding division by zero at `s = p = 1` while agreeing
   with `1 - exp (-R₀ * ODE.sirFinalSize R₀ (s * p))` on `[0, 1]`), the 7-branch decision tree
   outcome accounting identity (`decisionTree_prob_sum_eq_one` and `decisionTree_vaccinate_eq`),
   and the discrete coverage map `vaccinationMap R₀ r s p`.
3. **Continuity, `[0, 1]`-invariance, and fixed-point algebraic decompositions**:
   continuity of `infectedSusceptibleFrac` and `vaccinationMap` on `[0, 1]`, forward invariance
   of `[0, 1]` (`vaccinationMap_mem_unitInterval` and `vaccinationOrbit_mem_unitInterval`), and
   the exact fixed-point residual factorizations for general cost $r$ (`vaccinationMap_sub_self`)
   and costless vaccination $r = 0$ (`vaccinationMap_zero_cost_sub_self`, Appendix Equation (A3)).

## Main declarations

* `Papers.arxiv_2101_07926.effectiveReproduction`, `effectiveReproduction_def`,
  `herdImmunityThreshold`, `herdImmunityThreshold_def`, `herdImmunityThreshold_pos`,
  `effectiveReproduction_herdImmunityThreshold`, `effectiveReproduction_le_one_iff`,
  `sirFinalSize_mul_eq_zero_iff`.
* `Papers.arxiv_2101_07926.infectedSusceptibleFrac`, `infectedSusceptibleFrac_def`,
  `infectedSusceptibleFrac_eq_div`, `infectedSusceptibleFrac_eq_one_sub_exp`,
  `infectedSusceptibleFrac_eq_zero_of_ge`, `infectedSusceptibleFrac_pos_of_lt`,
  `infectedSusceptibleFrac_nonneg`, `infectedSusceptibleFrac_lt_one`,
  `continuousOn_infectedSusceptibleFrac`, `infectedSusceptibleFrac_strictAntiOn`.
* `Papers.arxiv_2101_07926.vaccinationMap`, `vaccinationMap_def`, `vaccinationOrbit`,
  `vaccinationOrbit_zero`, `vaccinationOrbit_succ`, `decisionTree_prob_sum_eq_one`,
  `decisionTree_vaccinate_eq`, `vaccinationMap_eq_of_ge`, `continuousOn_vaccinationMap`,
  `vaccinationMap_mem_unitInterval`, `vaccinationOrbit_mem_unitInterval`,
  `vaccinationMap_sub_self`, `vaccinationMap_zero_cost_sub_self`.

## Source correspondence

* `Papst_etal_2021_flu-vaccine-decisions.tex` (`arXiv:2101.07926v1`):
  - Section 2 (``) & Figure 1 (``):
    `decisionTree_prob_sum_eq_one`, `decisionTree_vaccinate_eq`.
  - Section 3.3 (Critical vaccination threshold): `effectiveReproduction`,
    `herdImmunityThreshold`, `effectiveReproduction_herdImmunityThreshold`,
    `effectiveReproduction_le_one_iff`, `sirFinalSize_mul_eq_zero_iff`.
  - Section 3.5, Equation (3.7) & Equation (3.8) (``):
    `infectedSusceptibleFrac`, `vaccinationMap`, `vaccinationMap_mem_unitInterval`,
    `vaccinationOrbit_mem_unitInterval`.
  - Appendix (``), Equations (A1)–(A3) (``):
    `vaccinationMap_sub_self`, `vaccinationMap_zero_cost_sub_self`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter ODE Real Set
open scoped Topology

namespace Papers.arxiv_2101_07926

/-! ### 1. Effective Reproduction Number and Critical Vaccination Threshold -/

section HerdImmunity

/-- The effective reproduction number $\mathcal{R}_{\mathrm{eff}} = \mathcal{R}_0 (1 - s p)$
given basic reproduction number `R₀`, vaccine success probability `s`, and vaccination
coverage `p`. -/
def effectiveReproduction (R₀ s p : ℝ) : ℝ :=
  R₀ * (1 - s * p)

/-- Definitional unfolding of `effectiveReproduction`. -/
theorem effectiveReproduction_def (R₀ s p : ℝ) :
    effectiveReproduction R₀ s p = R₀ * (1 - s * p) := rfl

/-- The critical vaccination threshold
$p_{\mathrm{crit}} = \frac{1}{s}\left(1 - \frac{1}{\mathcal{R}_0}\right)$
for herd immunity. -/
def herdImmunityThreshold (R₀ s : ℝ) : ℝ :=
  (1 / s) * (1 - 1 / R₀)

/-- Definitional unfolding of `herdImmunityThreshold`. -/
theorem herdImmunityThreshold_def (R₀ s : ℝ) :
    herdImmunityThreshold R₀ s = (1 / s) * (1 - 1 / R₀) := rfl

/-- When `1 < R₀` and `0 < s`, the critical vaccination threshold `herdImmunityThreshold R₀ s` is
strictly positive. -/
theorem herdImmunityThreshold_pos {R₀ s : ℝ} (hR₀ : 1 < R₀) (hs : 0 < s) :
    0 < herdImmunityThreshold R₀ s := by
  rw [herdImmunityThreshold_def]
  have h1 : 0 < 1 - 1 / R₀ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hR₀)).mpr hR₀)
  exact mul_pos (one_div_pos.mpr hs) h1

/-- For `R₀ ≠ 0` and `s ≠ 0`, `effectiveReproduction R₀ s (herdImmunityThreshold R₀ s) = 1`. -/
theorem effectiveReproduction_herdImmunityThreshold {R₀ s : ℝ} (hR₀ : R₀ ≠ 0) (hs : s ≠ 0) :
    effectiveReproduction R₀ s (herdImmunityThreshold R₀ s) = 1 := by
  rw [effectiveReproduction_def, herdImmunityThreshold_def]
  field_simp [hR₀, hs]
  ring

/-- For `0 < R₀` and `0 < s`, `effectiveReproduction R₀ s p ≤ 1 ↔ herdImmunityThreshold R₀ s ≤ p`.
-/
theorem effectiveReproduction_le_one_iff {R₀ s p : ℝ} (hR₀ : 0 < R₀) (hs : 0 < s) :
    effectiveReproduction R₀ s p ≤ 1 ↔ herdImmunityThreshold R₀ s ≤ p := by
  rw [effectiveReproduction_def, herdImmunityThreshold_def]
  constructor <;> intro h
  · have hdiv : 1 - s * p ≤ 1 / R₀ := by
      rw [le_div_iff₀' hR₀]
      linarith
    have hsp : 1 - 1 / R₀ ≤ s * p := by linarith
    have hp : (1 - 1 / R₀) / s ≤ p := (div_le_iff₀ hs).mpr (by linarith [mul_comm s p])
    have hid : 1 / s * (1 - 1 / R₀) = (1 - 1 / R₀) / s := by ring
    linarith
  · have hsp : 1 - 1 / R₀ ≤ s * p := by
      have hm := mul_le_mul_of_nonneg_left h hs.le
      have hid : s * ((1 / s) * (1 - 1 / R₀)) = 1 - 1 / R₀ := by field_simp [hs.ne']
      linarith
    have h1 : 1 - s * p ≤ 1 / R₀ := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 hR₀.le
    have hid : R₀ * (1 / R₀) = 1 := by field_simp [hR₀.ne']
    linarith

/-- For `0 < R₀`, `s ∈ (0, 1]`, and `p ∈ [0, 1]`, the SIR final size `sirFinalSize R₀ (s * p)`
vanishes if and only if `herdImmunityThreshold R₀ s ≤ p`. -/
theorem sirFinalSize_mul_eq_zero_iff {R₀ s p : ℝ} (hR₀ : 0 < R₀) (hs : s ∈ Ioc 0 1)
    (hp : p ∈ Icc 0 1) :
    sirFinalSize R₀ (s * p) = 0 ↔ herdImmunityThreshold R₀ s ≤ p := by
  have hsp : s * p ∈ Icc 0 1 := ⟨mul_nonneg hs.1.le hp.1, by nlinarith [hs.2, hp.1, hp.2]⟩
  rw [sirFinalSize_eq_zero_iff hR₀ hsp, ← effectiveReproduction_def,
    effectiveReproduction_le_one_iff hR₀ hs.1]

end HerdImmunity

/-! ### 2. Susceptible Attack Fraction `f(φ(sp))` -/

section SusceptibleAttackFraction

/-- The fraction $f(\phi(sp))$ of susceptible individuals infected during an annual epidemic of
size $\phi(sp)$, given by `sirFinalSize R₀ (s * p) / (1 - s * p)` for `s * p < 1` and `0` for
`1 ≤ s * p` (matching the continuous limit `0` at `s * p = 1`). -/
def infectedSusceptibleFrac (R₀ s p : ℝ) : ℝ :=
  if s * p < 1 then sirFinalSize R₀ (s * p) / (1 - s * p) else 0

/-- Definitional unfolding of `infectedSusceptibleFrac`. -/
theorem infectedSusceptibleFrac_def (R₀ s p : ℝ) :
    infectedSusceptibleFrac R₀ s p =
      if s * p < 1 then sirFinalSize R₀ (s * p) / (1 - s * p) else 0 := rfl

/-- When `s * p < 1`, `infectedSusceptibleFrac R₀ s p = sirFinalSize R₀ (s * p) / (1 - s * p)`. -/
theorem infectedSusceptibleFrac_eq_div {R₀ s p : ℝ} (hsp : s * p < 1) :
    infectedSusceptibleFrac R₀ s p = sirFinalSize R₀ (s * p) / (1 - s * p) := by
  rw [infectedSusceptibleFrac_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hsp)]

/-- Exponential identity on `[0, 1]`: for `0 < R₀`, `s ∈ [0, 1]`, and `p ∈ [0, 1]`,
`infectedSusceptibleFrac R₀ s p = 1 - Real.exp (-R₀ * sirFinalSize R₀ (s * p))`. -/
theorem infectedSusceptibleFrac_eq_one_sub_exp {R₀ s p : ℝ} (hR₀ : 0 < R₀)
    (hs : s ∈ Icc 0 1) (hp : p ∈ Icc 0 1) :
    infectedSusceptibleFrac R₀ s p = 1 - Real.exp (-R₀ * sirFinalSize R₀ (s * p)) := by
  have hsp_nn : 0 ≤ s * p := mul_nonneg hs.1 hp.1
  have hsp_le : s * p ≤ 1 := by nlinarith [hs.1, hs.2, hp.1, hp.2]
  rcases lt_or_eq_of_le hsp_le with hlt | heq
  · rw [infectedSusceptibleFrac_eq_div hlt]
    exact sirFinalSize_div_sub_eq_one_sub_exp hR₀ ⟨hsp_nn, hlt⟩
  · have hnot : ¬s * p < 1 := not_lt.mpr heq.ge
    rw [infectedSusceptibleFrac_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
      heq, sirFinalSize_one]
    simp

/-- For `0 < R₀`, `s ∈ (0, 1]`, `p ∈ [0, 1]`, and `herdImmunityThreshold R₀ s ≤ p`,
`infectedSusceptibleFrac R₀ s p = 0`. -/
theorem infectedSusceptibleFrac_eq_zero_of_ge {R₀ s p : ℝ} (hR₀ : 0 < R₀)
    (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (hpc : herdImmunityThreshold R₀ s ≤ p) :
    infectedSusceptibleFrac R₀ s p = 0 := by
  rw [infectedSusceptibleFrac_eq_one_sub_exp hR₀ ⟨hs.1.le, hs.2⟩ hp,
    (sirFinalSize_mul_eq_zero_iff hR₀ hs hp).mpr hpc]
  simp

/-- For `0 < R₀`, `s ∈ (0, 1]`, `p ∈ [0, 1]`, and `p < herdImmunityThreshold R₀ s`,
`0 < infectedSusceptibleFrac R₀ s p`. -/
theorem infectedSusceptibleFrac_pos_of_lt {R₀ s p : ℝ} (hR₀ : 0 < R₀)
    (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (hpc : p < herdImmunityThreshold R₀ s) :
    0 < infectedSusceptibleFrac R₀ s p := by
  have hsp : s * p ∈ Icc 0 1 := ⟨mul_nonneg hs.1.le hp.1, by nlinarith [hs.2, hp.1, hp.2]⟩
  have hphi_pos : 0 < sirFinalSize R₀ (s * p) := by
    rw [sirFinalSize_pos_iff hR₀ hsp, ← effectiveReproduction_def]
    by_contra hle
    push Not at hle
    linarith [(effectiveReproduction_le_one_iff hR₀ hs.1).mp hle]
  rw [infectedSusceptibleFrac_eq_one_sub_exp hR₀ ⟨hs.1.le, hs.2⟩ hp]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

/-- For `0 < R₀`, `s ∈ [0, 1]`, and `p ∈ [0, 1]`, `0 ≤ infectedSusceptibleFrac R₀ s p`. -/
theorem infectedSusceptibleFrac_nonneg {R₀ s p : ℝ} (hR₀ : 0 < R₀)
    (hs : s ∈ Icc 0 1) (hp : p ∈ Icc 0 1) :
    0 ≤ infectedSusceptibleFrac R₀ s p := by
  have hsp : s * p ∈ Icc 0 1 := ⟨mul_nonneg hs.1 hp.1, by nlinarith [hs.1, hs.2, hp.1, hp.2]⟩
  rw [infectedSusceptibleFrac_eq_one_sub_exp hR₀ hs hp]
  have hphi := sirFinalSize_nonneg hR₀ hsp
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))

/-- For `0 < R₀`, `s ∈ [0, 1]`, and `p ∈ [0, 1]`, `infectedSusceptibleFrac R₀ s p < 1`. -/
theorem infectedSusceptibleFrac_lt_one {R₀ s p : ℝ} (hR₀ : 0 < R₀)
    (hs : s ∈ Icc 0 1) (hp : p ∈ Icc 0 1) :
    infectedSusceptibleFrac R₀ s p < 1 := by
  rw [infectedSusceptibleFrac_eq_one_sub_exp hR₀ hs hp]
  linarith [exp_pos (-R₀ * sirFinalSize R₀ (s * p))]

/-- `infectedSusceptibleFrac R₀ s` is continuous on `[0, 1]` for every `0 < R₀` and `s ∈ [0, 1]`.
-/
theorem continuousOn_infectedSusceptibleFrac {R₀ s : ℝ} (hR₀ : 0 < R₀) (hs : s ∈ Icc 0 1) :
    ContinuousOn (infectedSusceptibleFrac R₀ s) (Icc 0 1) := by
  have hmaps : MapsTo (fun p : ℝ ↦ s * p) (Icc 0 1) (Icc 0 1) := fun p hp ↦
    ⟨mul_nonneg hs.1 hp.1, by nlinarith [hs.1, hs.2, hp.1, hp.2]⟩
  have hphi : ContinuousOn (fun p : ℝ ↦ sirFinalSize R₀ (s * p)) (Icc 0 1) :=
    (continuousOn_sirFinalSize hR₀).comp (continuous_const.mul continuous_id).continuousOn hmaps
  have hexp : ContinuousOn (fun p : ℝ ↦ 1 - Real.exp (-R₀ * sirFinalSize R₀ (s * p))) (Icc 0 1) :=
    continuousOn_const.sub ((continuousOn_const.mul hphi).rexp)
  exact hexp.congr fun p hp ↦ infectedSusceptibleFrac_eq_one_sub_exp hR₀ hs hp

/-- When `1 < R₀` and `s ∈ (0, 1]`, `infectedSusceptibleFrac R₀ s` is strictly antitone on
`[0, min 1 (herdImmunityThreshold R₀ s)]`. -/
theorem infectedSusceptibleFrac_strictAntiOn {R₀ s : ℝ} (hR₀ : 1 < R₀) (hs : s ∈ Ioc 0 1) :
    StrictAntiOn (infectedSusceptibleFrac R₀ s)
      (Icc 0 (min 1 (herdImmunityThreshold R₀ s))) := by
  intro p hp q hq hpq
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hsp_lt : s * p < s * q := mul_lt_mul_of_pos_left hpq hs.1
  have hsq_le : s * q ≤ 1 - 1 / R₀ := by
    have hq_pc : q ≤ herdImmunityThreshold R₀ s := hq.2.trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left hq_pc hs.1.le
    rw [herdImmunityThreshold_def] at hm
    have hid : s * ((1 / s) * (1 - 1 / R₀)) = 1 - 1 / R₀ := by field_simp [hs.1.ne']
    linarith
  have hsp_mem : s * p ∈ Icc 0 (1 - 1 / R₀) :=
    ⟨mul_nonneg hs.1.le hp.1, hsp_lt.le.trans hsq_le⟩
  have hsq_mem : s * q ∈ Icc 0 (1 - 1 / R₀) := ⟨mul_nonneg hs.1.le hq.1, hsq_le⟩
  have h1 : s * p < 1 := hsp_mem.2.trans_lt (sub_lt_self 1 (one_div_pos.mpr hR₀_pos))
  have h2 : s * q < 1 := hsq_mem.2.trans_lt (sub_lt_self 1 (one_div_pos.mpr hR₀_pos))
  rw [infectedSusceptibleFrac_eq_div h1, infectedSusceptibleFrac_eq_div h2]
  exact sirFinalSize_div_sub_strictAntiOn hR₀ hsp_mem hsq_mem hsp_lt

end SusceptibleAttackFraction

/-! ### 3. Decision-Tree Accounting and Discrete Vaccination Coverage Map -/

section VaccinationMap

/-- The annual vaccination coverage map $p_{n+1} = G_{\mathcal{R}_0, r, s}(p_n)$ of Papst,
O'Keeffe, and Strogatz (Equation (3.8)):
`f * (1 - p) + (1 - r) * s * p + (1 - f) * (1 - r) * (1 - s) * p`,
where `f = infectedSusceptibleFrac R₀ s p`. -/
def vaccinationMap (R₀ r s p : ℝ) : ℝ :=
  let f := infectedSusceptibleFrac R₀ s p
  f * (1 - p) + (1 - r) * s * p + (1 - f) * (1 - r) * (1 - s) * p

/-- Definitional unfolding of `vaccinationMap`. -/
theorem vaccinationMap_def (R₀ r s p : ℝ) :
    vaccinationMap R₀ r s p =
      infectedSusceptibleFrac R₀ s p * (1 - p) + (1 - r) * s * p +
        (1 - infectedSusceptibleFrac R₀ s p) * (1 - r) * (1 - s) * p := rfl

/-- Discrete-time vaccination coverage trajectory $p_n = G_{\mathcal{R}_0, r, s}^{[n]}(p_0)$. -/
def vaccinationOrbit (R₀ r s p₀ : ℝ) (n : ℕ) : ℝ :=
  (vaccinationMap R₀ r s)^[n] p₀

/-- Zero-th iterate of `vaccinationOrbit`. -/
@[simp, grind =]
theorem vaccinationOrbit_zero (R₀ r s p₀ : ℝ) :
    vaccinationOrbit R₀ r s p₀ 0 = p₀ := rfl

/-- Step recurrence for `vaccinationOrbit`. -/
@[simp, grind =]
theorem vaccinationOrbit_succ (R₀ r s p₀ : ℝ) (n : ℕ) :
    vaccinationOrbit R₀ r s p₀ (n + 1) =
      vaccinationMap R₀ r s (vaccinationOrbit R₀ r s p₀ n) :=
  Function.iterate_succ_apply' (vaccinationMap R₀ r s) n p₀

/-- **Decision-tree probability partition** (Figure 1): the seven leaf outcomes for an individual
in year $n$ —
1. Vaccinate, succeeds, no reaction (`(1 - r) * s * p`),
2. Vaccinate, succeeds, bad reaction (`r * s * p`),
3. Vaccinate, fails, bad reaction (`r * (1 - s) * p`),
4. Vaccinate, fails, no reaction, sick (`f * (1 - r) * (1 - s) * p`),
5. Vaccinate, fails, no reaction, not sick (`(1 - f) * (1 - r) * (1 - s) * p`),
6. Do not vaccinate, sick (`f * (1 - p)`),
7. Do not vaccinate, not sick (`(1 - f) * (1 - p)`) —
sum identically to `1`. -/
theorem decisionTree_prob_sum_eq_one (r s p f : ℝ) :
    (1 - r) * s * p + r * s * p + r * (1 - s) * p +
      f * (1 - r) * (1 - s) * p + (1 - f) * (1 - r) * (1 - s) * p +
      f * (1 - p) + (1 - f) * (1 - p) = 1 := by
  ring

/-- **Decision-tree vaccination transition identity** (Figure 1 & Equation (3.8)): summing the
three "won/nudge-to-vaccinate" leaves (do not vaccinate + sick; vaccinate + succeeds + no reaction;
vaccinate + fails + no reaction + not sick) yields `vaccinationMap R₀ r s p`, while the remaining
four leaves sum to `1 - vaccinationMap R₀ r s p`. -/
theorem decisionTree_vaccinate_eq (R₀ r s p : ℝ) :
    let f := infectedSusceptibleFrac R₀ s p
    f * (1 - p) + (1 - r) * s * p + (1 - f) * (1 - r) * (1 - s) * p =
        vaccinationMap R₀ r s p ∧
      r * s * p + r * (1 - s) * p + f * (1 - r) * (1 - s) * p + (1 - f) * (1 - p) =
        1 - vaccinationMap R₀ r s p := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rw [vaccinationMap_def]
  ring

/-- Above the herd-immunity threshold (`herdImmunityThreshold R₀ s ≤ p`), no epidemic occurs and
`vaccinationMap R₀ r s p = (1 - r) * p`. -/
theorem vaccinationMap_eq_of_ge {R₀ r s p : ℝ} (hR₀ : 0 < R₀)
    (hs : s ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) (hpc : herdImmunityThreshold R₀ s ≤ p) :
    vaccinationMap R₀ r s p = (1 - r) * p := by
  rw [vaccinationMap_def, infectedSusceptibleFrac_eq_zero_of_ge hR₀ hs hp hpc]
  ring

/-- `vaccinationMap R₀ r s` is continuous on `[0, 1]` whenever `0 < R₀` and `s ∈ [0, 1]`. -/
theorem continuousOn_vaccinationMap {R₀ r s : ℝ} (hR₀ : 0 < R₀) (hs : s ∈ Icc 0 1) :
    ContinuousOn (vaccinationMap R₀ r s) (Icc 0 1) := by
  have hf := continuousOn_infectedSusceptibleFrac hR₀ hs
  unfold vaccinationMap
  fun_prop

/-- **Forward invariance of `[0, 1]`** (Section 3.5): if `0 < R₀` and `r, s, p ∈ [0, 1]`, then
`vaccinationMap R₀ r s p ∈ [0, 1]`. -/
theorem vaccinationMap_mem_unitInterval {R₀ r s p : ℝ} (hR₀ : 0 < R₀)
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hp : p ∈ Icc 0 1) :
    vaccinationMap R₀ r s p ∈ Icc 0 1 := by
  set f := infectedSusceptibleFrac R₀ s p
  have hf_nn : 0 ≤ f := infectedSusceptibleFrac_nonneg hR₀ hs hp
  have hf_lt : f < 1 := infectedSusceptibleFrac_lt_one hR₀ hs hp
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h1f : 0 ≤ 1 - f := sub_nonneg.mpr hf_lt.le
  rw [vaccinationMap_def]
  constructor
  · have ht1 : 0 ≤ f * (1 - p) := mul_nonneg hf_nn h1p
    have ht2 : 0 ≤ (1 - r) * s * p := mul_nonneg (mul_nonneg h1r hs.1) hp.1
    have ht3 : 0 ≤ (1 - f) * (1 - r) * (1 - s) * p :=
      mul_nonneg (mul_nonneg (mul_nonneg h1f h1r) h1s) hp.1
    linarith
  · have hsum := decisionTree_prob_sum_eq_one r s p f
    have hb1 : 0 ≤ r * s * p := mul_nonneg (mul_nonneg hr.1 hs.1) hp.1
    have hb2 : 0 ≤ r * (1 - s) * p := mul_nonneg (mul_nonneg hr.1 h1s) hp.1
    have hb3 : 0 ≤ f * (1 - r) * (1 - s) * p :=
      mul_nonneg (mul_nonneg (mul_nonneg hf_nn h1r) h1s) hp.1
    have hb4 : 0 ≤ (1 - f) * (1 - p) := mul_nonneg h1f h1p
    linarith

/-- Every iterate `vaccinationOrbit R₀ r s p₀ n` stays in `[0, 1]` for `p₀ ∈ [0, 1]`. -/
theorem vaccinationOrbit_mem_unitInterval {R₀ r s p₀ : ℝ} (hR₀ : 0 < R₀)
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hp₀ : p₀ ∈ Icc 0 1) (n : ℕ) :
    vaccinationOrbit R₀ r s p₀ n ∈ Icc 0 1 := by
  induction n with
  | zero => exact hp₀
  | succ n ih =>
    rw [vaccinationOrbit_succ]
    exact vaccinationMap_mem_unitInterval hR₀ hr hs ih

/-- **General fixed-point residual decomposition**:
`vaccinationMap R₀ r s p - p` equals
`infectedSusceptibleFrac R₀ s p * (1 - (1 + (1 - r) * (1 - s)) * p) - r * p`. -/
theorem vaccinationMap_sub_self (R₀ r s p : ℝ) :
    vaccinationMap R₀ r s p - p =
      infectedSusceptibleFrac R₀ s p * (1 - (1 + (1 - r) * (1 - s)) * p) - r * p := by
  rw [vaccinationMap_def]
  ring

/-- **Zero-cost fixed-point factorization** (Appendix Equation (A3), ``):
when `r = 0`, `vaccinationMap R₀ 0 s p - p = infectedSusceptibleFrac R₀ s p * (1 - (2 - s) * p)`.
-/
theorem vaccinationMap_zero_cost_sub_self (R₀ s p : ℝ) :
    vaccinationMap R₀ 0 s p - p = infectedSusceptibleFrac R₀ s p * (1 - (2 - s) * p) := by
  rw [vaccinationMap_sub_self]
  ring

end VaccinationMap

end Papers.arxiv_2101_07926
