module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06350.EpochCostHelpers

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bounded-Drift Regime (`|a| ≤ 1`)

Complete formalization of Section 5 ("When $|a|$ is bounded", ``) of
`arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley,
Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*),
establishing `` (ii): there exists $C > 0$ depending only on the horizon $T$
such that $S_*(a) \le C$ for all $|a| \le 1$ on every continuous filtered Brownian space.

1. **Unit dyadic bins and threshold epoch (`unitOverBin`, `nuStar`)**:
   defines $\widehat{A}_o^\ell = [2^\ell, 2^{\ell+1})$ and the horizon-dependent epoch threshold
   `nuStar T`, proving that reaching epoch `nuStar T` forces $a_{\nu_*} > 2^{\ell_\# + 1}$
   (`epochGainVar_gt_of_nuStar`) and consequently $a_{\nu-1} \ge 1$ on all subsequent epochs
   (`epochGainVar_prev_ge_one_of_gt_nuStar`, `epochExpectedCostENN_eq_cond_mul_of_gt_nuStar`).
2. **High-previous-gain decay (`setLIntegral_epochCostENN_prev_ge_one_le`)**:
   decomposes $(a_{\nu-1} \ge 1) \cap E_\nu$ across unit dyadic bins $\widehat{A}_o^{\ell_1}$ and
   relative-overcontrol bins $A_{o,\nu}^{\ell_2}$ ($\ell_2 \ge \ell_\#$), combines the stabilizing
   score bound with the negative-drift entry bound ($\ell_2 = \ell_\#$) and the upper-gain
   deviation bound ($\ell_2 > \ell_\#$), and proves $O(2^{-2\nu})$ decay for $\nu \ge 2$ and
   uniform tail summability above `nuStar T` (`tsum_epochExpectedCostENN_gt_nuStar_le`).
3. **Low-previous-gain bound (`setLIntegral_epochCostENN_prev_lt_one_le`) and bounded-drift main
   estimate (`lemmaMain2_bounded`)**:
   bounds the expected cost on $(a_{\nu-1} < 1)$ for $1 \le \nu \le \nu_*$ by splitting at
   $a_\nu \le 2^{\ell_\# + 1}$ vs. $a_\nu \in \widehat{A}_o^\ell$ ($\ell \ge \ell_\# + 1$),
   deduces the finite-epoch sum bound (`sum_epochExpectedCostENN_le_nuStar`), and assembles the
   full `expectedCostENN` and `expectedCost` upper bounds uniformly over $|a| \le 1$.

## Main declarations

* `Papers.arxiv_2109_06350.unitOverBin`, `Papers.arxiv_2109_06350.nuStar`
* `Papers.arxiv_2109_06350.epochGainVar_gt_of_nuStar`
* `Papers.arxiv_2109_06350.epochGainVar_prev_ge_one_of_gt_nuStar`
* `Papers.arxiv_2109_06350.epochExpectedCostENN_eq_cond_mul_of_gt_nuStar`
* `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_prev_ge_one_eq_tsum`
* `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_prev_ge_one_le`
* `Papers.arxiv_2109_06350.cond_mul_epochCostENN_prev_ge_one_le`
* `Papers.arxiv_2109_06350.tsum_epochExpectedCostENN_gt_nuStar_le`
* `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_prev_lt_one_le`
* `Papers.arxiv_2109_06350.cond_mul_epochCostENN_prev_lt_one_le`
* `Papers.arxiv_2109_06350.sum_epochExpectedCostENN_le_nuStar`
* `Papers.arxiv_2109_06350.lemmaMain2_bounded`

## Source correspondence

* `bounded_regret.tex`:
  * Section 2, `` (``) and Section 5
    (``, ``--``):
    * `nuStar`, `epochGainVar_gt_of_nuStar`, `epochGainVar_prev_ge_one_of_gt_nuStar`, and
      `` (`epochExpectedCostENN_eq_setLIntegral_prev_ge_one`,
      `epochExpectedCostENN_eq_cond_mul_of_gt_nuStar`).
    * `\widehat{A}_o^\ell` (`unitOverBin`), ``--``,
      `` (`setLIntegral_epochCostENN_prev_ge_one_eq_tsum`,
      `setLIntegral_epochCostENN_prev_ge_one_le`, `cond_mul_epochCostENN_prev_ge_one_le`), and
      `` (`tsum_epochExpectedCostENN_gt_nuStar_le`).
    * `` and ``--``
      (`setLIntegral_epochCostENN_prev_lt_one_le`, `cond_mul_epochCostENN_prev_lt_one_le`),
      `` (`sum_epochExpectedCostENN_le_nuStar`), and
      `` (ii) (`lemmaMain2_bounded`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Unit Dyadic Bins and Threshold Epoch `nuStar` -/

section UnitBinsAndNuStar

/-- Unit dyadic bin $\widehat{A}_o^\ell = [2^\ell, 2^{\ell+1})$ for $\ell \in \mathbb{N}$. -/
def unitOverBin (ℓ : ℕ) : Set ℝ :=
  Ico ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ (ℓ + 1))

/-- Definitional unfolding of `unitOverBin`. -/
theorem unitOverBin_def (ℓ : ℕ) :
    unitOverBin ℓ = Ico ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ (ℓ + 1)) := by rfl

/-- Membership characterization of `unitOverBin`. -/
@[simp, grind =]
theorem mem_unitOverBin_iff {ℓ : ℕ} {x : ℝ} :
    x ∈ unitOverBin ℓ ↔ (2 : ℝ) ^ ℓ ≤ x ∧ x < (2 : ℝ) ^ (ℓ + 1) := by rfl

/-- Borel measurability of `unitOverBin ℓ`. -/
theorem measurableSet_unitOverBin (ℓ : ℕ) : MeasurableSet (unitOverBin ℓ) :=
  measurableSet_Ico

private lemma two_pow_mem_unitOverBin (ℓ : ℕ) : (2 : ℝ) ^ ℓ ∈ unitOverBin ℓ := by
  rw [mem_unitOverBin_iff, pow_succ]
  exact ⟨le_rfl, by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) ℓ]⟩

private lemma pairwise_disjoint_unitOverBin :
    Pairwise fun i j : ℕ ↦ Disjoint (unitOverBin i) (unitOverBin j) := by
  intro i j hij
  have h := pairwise_disjoint_dyadic_Ico (x := 1) one_pos hij
  simpa [unitOverBin_def] using h

/-- Horizon-dependent epoch threshold
$\nu_* = \lceil \log(\max(1, T \cdot 2^{\ell_\#})) / \log C_1 \rceil + 2$, satisfying
`2 ≤ nuStar T` for every `T : ℝ≥0`. -/
def nuStar (T : ℝ≥0) : ℕ :=
  Nat.ceil (Real.log (max 1 ((T : ℝ) * (2 : ℝ) ^ ellSharp)) / Real.log C1) + 2

/-- Definitional unfolding of `nuStar`. -/
theorem nuStar_def (T : ℝ≥0) :
    nuStar T =
      Nat.ceil (Real.log (max 1 ((T : ℝ) * (2 : ℝ) ^ ellSharp)) / Real.log C1) + 2 := by rfl

/-- Uniform lower bound `2 ≤ nuStar T` for every horizon `T : ℝ≥0`. -/
theorem two_le_nuStar (T : ℝ≥0) : 2 ≤ nuStar T :=
  Nat.le_add_left 2 _

/-- Whenever `0 < T` and epoch `nuStar T` occurs (`ω ∈ epochOccurs T a W (nuStar T + 1)`), the
adaptive gain strictly exceeds $2^{\ell_\# + 1}$. -/
theorem epochGainVar_gt_of_nuStar {Ω : Type*} {T : ℝ≥0} (hT : 0 < T) (a : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω)) {ω : Ω}
    (hω : ω ∈ epochOccurs T a W (nuStar T + 1)) :
    (2 : ℝ) ^ (ellSharp + 1) < epochGainVar a W (nuStar T + 1) ω := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    linarith
  let L : ℝ := max 1 ((T : ℝ) * (2 : ℝ) ^ ellSharp)
  let m : ℕ := Nat.ceil (Real.log L / Real.log C1)
  have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hC1_gt_one : 1 < C1 := by rw [C1_def, ellSharp_def]; norm_num
  have hlogC1_pos : 0 < Real.log C1 := Real.log_pos hC1_gt_one
  have hlog_le : Real.log L ≤ Real.log (C1 ^ m) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlogC1_pos).mp (Nat.le_ceil _)
  have hpow_ge : (T : ℝ) * (2 : ℝ) ^ ellSharp ≤ C1 ^ m := calc
    (T : ℝ) * (2 : ℝ) ^ ellSharp ≤ L := le_max_right _ _
    _ = Real.exp (Real.log L) := (Real.exp_log hL_pos).symm
    _ ≤ Real.exp (Real.log (C1 ^ m)) := Real.exp_le_exp.mpr hlog_le
    _ = C1 ^ m := Real.exp_log (pow_pos C1_pos m)
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hdiv_lt : 2 / (T : ℝ) < C0 * Real.log 2 / (T : ℝ) :=
    div_lt_div_of_pos_right (by rw [C0_def]; linarith) hT_pos
  have hocc_le : epochStartPath a (fun s ↦ W s ω) (nuStar T + 1) ≤ (T : WithTop ℝ≥0) := by
    rw [epochOccurs_def, mem_ofPred_eq, epochStartTime_def] at hω
    exact hω.le
  have hgain := epochGainPath_ge_pow a (hcont ω) (k := nuStar T + 1)
    (by rw [nuStar_def]; omega) hocc_le
  have hexp_idx : nuStar T + 1 - 2 = m + 1 := by
    change m + 2 + 1 - 2 = m + 1
    omega
  rw [hexp_idx, pow_succ'] at hgain
  have hbase_lt : (2 : ℝ) ^ (ellSharp + 1) < 2 * C1 * (2 : ℝ) ^ ellSharp := by
    rw [C1_def, ellSharp_def]; norm_num
  have hprod_eq : C1 * ((T : ℝ) * (2 : ℝ) ^ ellSharp) * (2 / (T : ℝ)) =
      2 * C1 * (2 : ℝ) ^ ellSharp := by
    field_simp [hT_pos.ne']
  have hprod_le : C1 * ((T : ℝ) * (2 : ℝ) ^ ellSharp) * (2 / (T : ℝ)) ≤
      C1 * C1 ^ m * (2 / (T : ℝ)) := by gcongr
  have hprod_lt : C1 * C1 ^ m * (2 / (T : ℝ)) < C1 * C1 ^ m * (C0 * Real.log 2 / (T : ℝ)) :=
    mul_lt_mul_of_pos_left hdiv_lt (mul_pos C1_pos (pow_pos C1_pos m))
  rw [epochGainVar_def]
  linarith

/-- For `0 < T` and every `ν ≥ nuStar T + 1`, whenever epoch `ν` occurs
(`ω ∈ epochOccurs T a W (ν + 1)`), the previous adaptive gain satisfies
`1 ≤ epochGainVar a W ν ω`. -/
theorem epochGainVar_prev_ge_one_of_gt_nuStar {Ω : Type*} {T : ℝ≥0} (hT : 0 < T) (a : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω)) {ν : ℕ}
    (hν : nuStar T + 1 ≤ ν) {ω : Ω} (hω : ω ∈ epochOccurs T a W (ν + 1)) :
    1 ≤ epochGainVar a W ν ω := by
  have hocc_ν : ω ∈ epochOccurs T a W ν :=
    epochOccurs_subset_of_le T a W (Nat.le_succ ν) hω
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hν
  induction d with
  | zero =>
      rw [add_zero] at hocc_ν ⊢
      have hgt := epochGainVar_gt_of_nuStar hT a hcont hocc_ν
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ellSharp + 1) := one_le_pow₀ (by norm_num)
      linarith
  | succ k ih =>
      have hm_ge : 1 ≤ nuStar T + 1 + k := by omega
      have hocc_prev : ω ∈ epochOccurs T a W (nuStar T + 1 + k) :=
        epochOccurs_subset_of_le T a W (by omega) hocc_ν
      have ih_prev := ih (by omega) (epochOccurs_subset_of_le T a W (by omega) hω) hocc_prev
      have hstep := epochGainVar_succ_ge_C1_mul hcont hm_ge
        (show ω ∈ epochOccurs T a W (nuStar T + 1 + k + 1) by
          simpa [Nat.add_assoc] using hocc_ν)
      have hC1_ge : (1 : ℝ) ≤ C1 := by rw [C1_def, ellSharp_def]; norm_num
      have hmul : (1 : ℝ) ≤ C1 * epochGainVar a W (nuStar T + 1 + k) ω := by
        nlinarith
      simpa [Nat.add_assoc] using hmul.trans hstep

/-- For `0 < T` and `ν ≥ nuStar T + 1`, the expected cost of epoch `ν` equals its integral
restricted to `epochGainEvent T a W (ν - 1) (Ici 1)`. -/
theorem epochExpectedCostENN_eq_setLIntegral_prev_ge_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    {T : ℝ≥0} (hT : 0 < T) (a : ℝ) {ν : ℕ} (hν : nuStar T + 1 ≤ ν) :
    epochExpectedCostENN T a W (ν + 1) P =
      ∫⁻ ω in epochGainEvent T a W (ν - 1) (Ici 1), epochCostENN T a W (ν + 1) ω ∂P := by
  let B := epochGainEvent T a W (ν - 1) (Ici 1)
  have hB_meas : MeasurableSet B :=
    measurableSet_epochGainEvent hW_adp hcont T a (ν - 1) measurableSet_Ici
  have hν_idx : ν - 1 + 1 = ν := by omega
  have hzero_compl : ∫⁻ ω in Bᶜ, epochCostENN T a W (ν + 1) ω ∂P = 0 := by
    refine setLIntegral_eq_zero hB_meas.compl fun ω hω ↦ ?_
    apply epochCostENN_eq_zero_of_ge
    by_contra hlt
    rw [not_le] at hlt
    have hocc : ω ∈ epochOccurs T a W (ν + 1) := hlt
    have hocc_prev : ω ∈ epochOccurs T a W ν :=
      epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc
    have hge1 : 1 ≤ epochGainVar a W ν ω :=
      epochGainVar_prev_ge_one_of_gt_nuStar hT a hcont hν hocc
    have hmemB : ω ∈ B := by
      rw [mem_epochGainEvent_iff, hν_idx]
      exact ⟨hocc_prev, hge1⟩
    exact hω hmemB
  rw [epochExpectedCostENN_def, ← lintegral_add_compl _ hB_meas, hzero_compl, add_zero]

/-- Conditional-expectation form of `epochExpectedCostENN_eq_setLIntegral_prev_ge_one` for
`0 < T` and `ν ≥ nuStar T + 1`. -/
theorem epochExpectedCostENN_eq_cond_mul_of_gt_nuStar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {T : ℝ≥0} (hT : 0 < T) (a : ℝ) {ν : ℕ} (hν : nuStar T + 1 ≤ ν) :
    epochExpectedCostENN T a W (ν + 1) P =
      (∫⁻ ω, epochCostENN T a W (ν + 1) ω ∂(P[|epochGainEvent T a W (ν - 1) (Ici 1)])) *
        P (epochGainEvent T a W (ν - 1) (Ici 1)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [epochExpectedCostENN_eq_setLIntegral_prev_ge_one P hW.adapted hcont hT a hν,
    lintegral_cond_mul_eq_setLIntegral]

end UnitBinsAndNuStar

/-! ### 2. High-Previous-Gain Decay (`a_{ν-1} ≥ 1`) and Tail Summability -/

section HighPrevGain

/-- Double dyadic decomposition of the expected epoch cost over $(a_{\nu-1} \ge 1)$ into unit
previous-gain bins $\widehat{A}_o^{\ell_1}$ and relative-overcontrol bins $A_{o,\nu}^{\ell_2}$
with $\ell_2 = n + \ell_\# \ge \ell_\#$. -/
theorem setLIntegral_epochCostENN_prev_ge_one_eq_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) {ν : ℕ} (hν : 1 ≤ ν) :
    ∫⁻ ω in epochGainEvent T a W (ν - 1) (Ici 1), epochCostENN T a W (ν + 1) ω ∂P =
      ∑' ℓ₁ : ℕ, ∑' n : ℕ,
        ∫⁻ ω in epochRelOverEvent T a W ν (n + ellSharp) (unitOverBin ℓ₁),
          epochCostENN T a W (ν + 1) ω ∂P := by
  let E : Set Ω := epochOccurs T a W (ν + 1)
  let B : Set Ω := epochGainEvent T a W (ν - 1) (Ici 1)
  have hE_meas : MeasurableSet E :=
    (isStoppingTime_epochBoundedStop hW_adp hcont T a (ν + 1)).measurableSpace_le _
      (measurableSet_epochOccurs_stopped hW_adp hcont T a (ν + 1))
  have hν_idx : ν - 1 + 1 = ν := by omega
  have hrestrict_E : ∫⁻ ω in B, epochCostENN T a W (ν + 1) ω ∂P =
      ∫⁻ ω in E ∩ B, epochCostENN T a W (ν + 1) ω ∂P := by
    have hsplit : B = (E ∩ B) ∪ (Eᶜ ∩ B) := by
      ext ω; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
    have hdisj : Disjoint (E ∩ B) (Eᶜ ∩ B) :=
      disjoint_compl_right.mono inter_subset_left inter_subset_left
    have hB_meas : MeasurableSet B :=
      measurableSet_epochGainEvent hW_adp hcont T a (ν - 1) measurableSet_Ici
    have hzero : ∫⁻ ω in Eᶜ ∩ B, epochCostENN T a W (ν + 1) ω ∂P = 0 := by
      refine setLIntegral_eq_zero (hE_meas.compl.inter hB_meas) fun ω hω ↦ ?_
      apply epochCostENN_eq_zero_of_ge
      have hω1 : ω ∉ epochOccurs T a W (ν + 1) := hω.1
      rw [epochOccurs_def, mem_ofPred_eq, not_lt] at hω1
      exact hω1
    conv_lhs => rw [hsplit]
    rw [Measure.restrict_union hdisj (hE_meas.compl.inter hB_meas), lintegral_add_measure,
      hzero, add_zero]
  let F (ℓ₁ : ℕ) : Set Ω := E ∩ epochGainVar a W ν ⁻¹' unitOverBin ℓ₁
  have hF_meas (ℓ₁ : ℕ) : MeasurableSet (F ℓ₁) := by
    have heq : F ℓ₁ = epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' univ ∩
        epochGainVar a W ν ⁻¹' unitOverBin ℓ₁ := by
      ext ω; simp [F, E]
    rw [heq]
    exact measurableSet_epochOccurs_inter_gain_inter_prev hW_adp hcont T a ν MeasurableSet.univ
      (measurableSet_unitOverBin ℓ₁)
  have hF_disj : Pairwise fun i j ↦ Disjoint (F i) (F j) := fun i j hij ↦
    ((pairwise_disjoint_unitOverBin hij).preimage _).mono inter_subset_right inter_subset_right
  have hEB_eq : E ∩ B = ⋃ ℓ₁ : ℕ, F ℓ₁ := by
    ext ω
    simp only [mem_inter_iff, mem_iUnion, F, E, B, mem_epochGainEvent_iff, hν_idx, mem_preimage,
      mem_Ici]
    constructor
    · rintro ⟨hocc1, _, hx1⟩
      obtain ⟨ℓ₁, _, hlo, hhi⟩ := exists_dyadic_ge (k₀ := 0) one_pos (by simpa using hx1)
      exact ⟨ℓ₁, hocc1, by simpa using hlo, by simpa using hhi⟩
    · rintro ⟨ℓ₁, hocc1, hx_bin⟩
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ₁ := one_le_pow₀ (by norm_num)
      exact ⟨hocc1, epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1, h1.trans hx_bin.1⟩
  have hF_inner (ℓ₁ : ℕ) :
      ∫⁻ ω in F ℓ₁, epochCostENN T a W (ν + 1) ω ∂P =
        ∑' n : ℕ, ∫⁻ ω in epochRelOverEvent T a W ν (n + ellSharp) (unitOverBin ℓ₁),
          epochCostENN T a W (ν + 1) ω ∂P := by
    let G (n : ℕ) : Set Ω := epochRelOverEvent T a W ν (n + ellSharp) (unitOverBin ℓ₁)
    have hG_meas (n : ℕ) : MeasurableSet (G n) :=
      measurableSet_epochRelOverEvent hW_adp hcont T a ν (n + ellSharp)
        (measurableSet_unitOverBin ℓ₁)
    have hG_disj : Pairwise fun i j ↦ Disjoint (G i) (G j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro ω hωi hωj
      rw [mem_epochRelOverEvent_iff] at hωi hωj
      have hx_pos : 0 < epochGainVar a W ν ω :=
        lt_of_lt_of_le (by positivity) hωi.2.1.1
      have hne : i + ellSharp ≠ j + ellSharp := by omega
      have hdis := pairwise_disjoint_dyadic_Ico hx_pos hne
      exact Set.disjoint_left.mp hdis ⟨hωi.2.2.1, hωi.2.2.2⟩ ⟨hωj.2.2.1, hωj.2.2.2⟩
    have hF_eq : F ℓ₁ = ⋃ n : ℕ, G n := by
      ext ω
      simp only [F, E, G, mem_inter_iff, mem_preimage, mem_iUnion, mem_epochRelOverEvent_iff]
      constructor
      · rintro ⟨hocc1, hx_bin⟩
        have hx_pos : 0 < epochGainVar a W ν ω := lt_of_lt_of_le (by positivity) hx_bin.1
        have hy_ge : (2 : ℝ) ^ ellSharp * epochGainVar a W ν ω ≤ epochGainVar a W (ν + 1) ω := by
          rw [← C1_def]
          exact epochGainVar_succ_ge_C1_mul hcont hν hocc1
        obtain ⟨ℓ₂, hℓ₂, hlo, hhi⟩ := exists_dyadic_ge hx_pos hy_ge
        refine ⟨ℓ₂ - ellSharp, hocc1, hx_bin, ?_, ?_⟩
        · rwa [Nat.sub_add_cancel hℓ₂]
        · rwa [Nat.sub_add_cancel hℓ₂]
      · rintro ⟨n, hocc1, hx_bin, _, _⟩
        exact ⟨hocc1, hx_bin⟩
    rw [hF_eq, lintegral_iUnion hG_meas hG_disj]
  rw [hrestrict_E, hEB_eq, lintegral_iUnion hF_meas hF_disj]
  exact tsum_congr hF_inner

private lemma setLIntegral_epochRelOverEvent_cost_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) (ν ℓ₁ ℓ₂ : ℕ) :
    ∫⁻ ω in epochRelOverEvent T a W ν ℓ₂ (unitOverBin ℓ₁), epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (68 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂)) *
        P (epochRelOverEvent T a W ν ℓ₂ (unitOverBin ℓ₁)) := by
  let A := epochRelOverEvent T a W ν ℓ₂ (unitOverBin ℓ₁)
  let u : ℝ := (2 : ℝ) ^ (ℓ₁ + ℓ₂)
  let M : ℝ := (2 : ℝ) ^ (ℓ₁ + ℓ₂ + 2)
  have hu_pos : 0 < u := by positivity
  have hu_ge_one : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hM_nn : 0 ≤ M := by positivity
  have hA_eq : A ∩ epochOccurs T a W (ν + 1) = A :=
    inter_eq_left.mpr (epochRelOverEvent_subset_occurs T a W ν ℓ₂ (unitOverBin ℓ₁))
  let τ := epochBoundedStop T a W (ν + 1)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hA_meas : MeasurableSet[hτ.measurableSpace] (A ∩ epochOccurs T a W (ν + 1)) := by
    rw [hA_eq]
    exact measurableSet_epochRelOverEvent_stopped hW.adapted hcont T a ν ℓ₂
      (measurableSet_unitOverBin ℓ₁)
  have ha_le : a ≤ 1 := (le_abs_self a).trans ha
  have hlb : ∀ ω ∈ A ∩ epochOccurs T a W (ν + 1), (a + u) / 2 ≤ epochGainVar a W (ν + 1) ω := by
    intro ω hω
    have hmem : ω ∈ A := hω.1
    rw [mem_epochRelOverEvent_iff] at hmem
    have hy_ge : u ≤ epochGainVar a W (ν + 1) ω := by
      calc u = (2 : ℝ) ^ ℓ₂ * (2 : ℝ) ^ ℓ₁ := by dsimp only [u]; rw [pow_add]; ring
        _ ≤ (2 : ℝ) ^ ℓ₂ * epochGainVar a W ν ω :=
            mul_le_mul_of_nonneg_left hmem.2.1.1 (by positivity)
        _ ≤ epochGainVar a W (ν + 1) ω := hmem.2.2.1
    linarith
  have hub : ∀ ω ∈ A ∩ epochOccurs T a W (ν + 1), epochGainVar a W (ν + 1) ω ≤ M := by
    intro ω hω
    have hmem : ω ∈ A := hω.1
    rw [mem_epochRelOverEvent_iff] at hmem
    calc epochGainVar a W (ν + 1) ω
        ≤ (2 : ℝ) ^ (ℓ₂ + 1) * epochGainVar a W ν ω := hmem.2.2.2.le
      _ ≤ (2 : ℝ) ^ (ℓ₂ + 1) * (2 : ℝ) ^ (ℓ₁ + 1) :=
          mul_le_mul_of_nonneg_left hmem.2.1.2.le (by positivity)
      _ = M := by dsimp only [M]; rw [← pow_add]; congr 1; omega
  have hcost := setLIntegral_epochCostENN_le_mul hW hcont T a (ν + 1) hM_nn hu_pos hA_meas hlb hub
  refine hcost.trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
  have hM_eq : M = 4 * u := by
    dsimp only [M, u]; rw [pow_add]; norm_num; ring
  have hM2_le : 1 + M ^ 2 ≤ 17 * u ^ 2 := by
    rw [hM_eq]; nlinarith [hu_ge_one]
  have hq_le := one_add_epochLevel_succ_sq_le ν
  calc 2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
        (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2) / u
      ≤ 2 * (1 + (T : ℝ)) * (17 * u ^ 2) * (2 * (2 : ℝ) ^ (2 * ν)) / u := by
        refine div_le_div_of_nonneg_right ?_ hu_pos.le
        have h1 : 2 * (1 + (T : ℝ)) * (1 + M ^ 2) ≤ 2 * (1 + (T : ℝ)) * (17 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hM2_le (by positivity)
        exact mul_le_mul h1 hq_le (by positivity) (by positivity)
    _ = 68 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * u := by
        field_simp [hu_pos.ne']; ring

private lemma measure_epochRelOverEvent_ellSharp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) {ν : ℕ} (hν : 1 ≤ ν) (ℓ₁ : ℕ) :
    P (epochRelOverEvent T a W ν ellSharp (unitOverBin ℓ₁)) ≤
      ENNReal.ofReal ((32 * 6 * 40 ^ 3 : ℝ) * (1 + 10 * (T : ℝ)) /
        ((2 : ℝ) ^ (6 * ν) * (2 : ℝ) ^ (2 * ℓ₁))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let A₁ := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' unitOverBin ℓ₁
  have hsub : epochRelOverEvent T a W ν ellSharp (unitOverBin ℓ₁) ⊆
      A₁ ∩ epochOccurs T a W (ν + 1) := fun ω hω ↦ by
    rw [mem_epochRelOverEvent_iff] at hω
    exact ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hω.1, hω.2.1⟩, hω.1⟩
  let m' : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ₁
  let M' : ℝ := 8 * (2 : ℝ) ^ ℓ₁
  have hm'_pos : 0 < m' := by positivity
  have h1_pow : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ₁ := one_le_pow₀ (by norm_num)
  have hM'_one : 1 ≤ M' := by dsimp only [M']; linarith
  have ha_bounds := abs_le.mp ha
  have hX_bdd : ∀ x ∈ unitOverBin ℓ₁, m' < 2 * x - a ∧ 2 * x - a < M' := by
    intro x hx
    rw [mem_unitOverBin_iff, pow_succ] at hx
    dsimp only [m', M']
    exact ⟨by linarith, by linarith⟩
  have hprob := measure_inter_epochOccurs_of_neg_drift_le_of_one_le hW hcont T a hν hm'_pos
    hM'_one (measurableSet_unitOverBin ℓ₁) hX_bdd
  have hPA1 : P A₁ ≤ 1 := prob_le_one
  refine (measure_mono hsub).trans (hprob.trans ?_)
  calc ENNReal.ofReal (4 * (1 + 10 * (T : ℝ)) * M' *
          Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m')) * P A₁
      ≤ ENNReal.ofReal (4 * (1 + 10 * (T : ℝ)) * M' *
          Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m')) * 1 :=
        mul_le_mul_of_nonneg_left hPA1 bot_le
    _ = ENNReal.ofReal (4 * (1 + 10 * (T : ℝ)) * M' *
          Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m')) := mul_one _
    _ ≤ ENNReal.ofReal ((32 * 6 * 40 ^ 3 : ℝ) * (1 + 10 * (T : ℝ)) /
          ((2 : ℝ) ^ (6 * ν) * (2 : ℝ) ^ (2 * ℓ₁))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp_arg : -(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m' =
            -(1 / 40 : ℝ) * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁) := by
          dsimp only [m']; ring
        have hexp_le := exp_neg_mul_le_div_cube (c := 1 / 40)
          (x := (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁) (by norm_num) (by positivity)
        rw [hexp_arg]
        calc 4 * (1 + 10 * (T : ℝ)) * M' *
              Real.exp (-(1 / 40 : ℝ) * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁))
            ≤ 4 * (1 + 10 * (T : ℝ)) * M' *
                (6 / ((1 / 40 : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁) ^ 3)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (32 * 6 * 40 ^ 3 : ℝ) * (1 + 10 * (T : ℝ)) /
                ((2 : ℝ) ^ (6 * ν) * (2 : ℝ) ^ (2 * ℓ₁)) := by
              dsimp only [M']
              have hpow1 : ((2 : ℝ) ^ (2 * ν)) ^ 3 = (2 : ℝ) ^ (6 * ν) := by
                rw [← pow_mul]; congr 1; omega
              have hpow2 : ((2 : ℝ) ^ ℓ₁) ^ 3 = (2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ (2 * ℓ₁) := by
                rw [← pow_mul, ← pow_add]; congr 1; omega
              rw [mul_pow, hpow1, hpow2]
              have hp1 : (2 : ℝ) ^ (6 * ν) ≠ 0 := by positivity
              have hp2 : (2 : ℝ) ^ ℓ₁ ≠ 0 := by positivity
              have hp3 : (2 : ℝ) ^ (2 * ℓ₁) ≠ 0 := by positivity
              field_simp [hp1, hp2, hp3]; ring

private lemma measure_epochRelOverEvent_gt_ellSharp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) {ν : ℕ} (hν : 1 ≤ ν) (ℓ₁ : ℕ) {ℓ₂ : ℕ}
    (hℓ₂ : ellSharp < ℓ₂) :
    P (epochRelOverEvent T a W ν ℓ₂ (unitOverBin ℓ₁)) ≤
      ENNReal.ofReal ((4 * 180 ^ 2 : ℝ) /
        ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂)))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := unitOverBin ℓ₁
  let A₁ := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
  let γ : ℝ → ℝ := fun x ↦ 3 * x
  let β : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ (ℓ₂ - 1) * x
  have hℓ₂_pos : 1 ≤ ℓ₂ := by omega
  have h2_ell2 : (2 : ℝ) ^ ℓ₂ = 2 * (2 : ℝ) ^ (ℓ₂ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ₂_pos, pow_succ']
  have hC1_le : C1 ≤ (2 : ℝ) ^ (ℓ₂ - 1) := by
    rw [C1_def]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsub : epochRelOverEvent T a W ν ℓ₂ X ⊆
      A₁ ∩ (epochOccurs T a W (ν + 1) ∩
        {ω | β (epochGainVar a W ν ω) ≤
          epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω}) := by
    intro ω hω
    rw [mem_epochRelOverEvent_iff] at hω
    refine ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hω.1, hω.2.1⟩, hω.1, ?_⟩
    simp only [mem_ofPred_eq, β]
    have hx_nn : 0 ≤ epochGainVar a W ν ω := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ₁).trans
      hω.2.1.1
    have hgap : (2 : ℝ) ^ (ℓ₂ - 1) ≤ (2 : ℝ) ^ ℓ₂ - C1 := by linarith
    calc (2 : ℝ) ^ (ℓ₂ - 1) * epochGainVar a W ν ω
        ≤ ((2 : ℝ) ^ ℓ₂ - C1) * epochGainVar a W ν ω :=
          mul_le_mul_of_nonneg_right hgap hx_nn
      _ ≤ epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω := by linarith [hω.2.2.1]
  have ha_bounds := abs_le.mp ha
  have hγ_pos : ∀ x ∈ X, 0 < γ x := fun x hx ↦ by
    have : (0 : ℝ) < (2 : ℝ) ^ ℓ₁ := by positivity
    dsimp only [γ]; linarith [hx.1]
  have hβ_pos : ∀ x ∈ X, 0 < β x := fun x hx ↦
    mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hx.1)
  have hdiff : ∀ x ∈ X, |a - 2 * x| ≤ γ x := fun x hx ↦ by
    have h1 : (1 : ℝ) ≤ x := (one_le_pow₀ (by norm_num)).trans hx.1
    dsimp only [γ]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hratio : ∀ x ∈ X, γ x / β x < 1 / (10 * C0 * Real.log 2) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hdiv : γ x / β x = 3 / (2 : ℝ) ^ (ℓ₂ - 1) := by
      dsimp only [γ, β]; exact mul_div_mul_right 3 _ hx_pos.ne'
    have h4096 : (4096 : ℝ) ≤ (2 : ℝ) ^ (ℓ₂ - 1) := by
      have : (4096 : ℝ) = C1 := by rw [C1_def, ellSharp_def]; norm_num
      linarith
    have hle40 : 3 / (2 : ℝ) ^ (ℓ₂ - 1) ≤ 1 / 40 := by
      calc 3 / (2 : ℝ) ^ (ℓ₂ - 1) ≤ 3 / 4096 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4096
        _ ≤ 1 / 40 := by norm_num
    rw [hdiv]
    exact hle40.trans_lt inv_forty_lt_betaGamma_threshold
  have hprob := measure_inter_epochGainVar_sub_ge_le hW hcont T a hν
    (measurableSet_unitOverBin ℓ₁) γ β (measurable_const.mul measurable_id) hγ_pos hβ_pos hdiff
    hratio
  have hsInf_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) ≤ sInf (β '' X) := by
    refine le_csInf ⟨β ((2 : ℝ) ^ ℓ₁), (2 : ℝ) ^ ℓ₁, two_pow_mem_unitOverBin ℓ₁, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [β]
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (ℓ₁ + ℓ₂)
        = (2 : ℝ) ^ (ℓ₂ - 1) * (2 : ℝ) ^ ℓ₁ := by rw [pow_add, h2_ell2]; ring
      _ ≤ (2 : ℝ) ^ (ℓ₂ - 1) * x := mul_le_mul_of_nonneg_left hx.1 (by positivity)
  have hPA1 : P A₁ ≤ 1 := prob_le_one
  refine (measure_mono hsub).trans (hprob.trans ?_)
  calc ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X))) * P A₁
      ≤ ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X))) * 1 :=
        mul_le_mul_of_nonneg_left hPA1 bot_le
    _ = ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X))) :=
        mul_one _
    _ ≤ ENNReal.ofReal ((4 * 180 ^ 2 : ℝ) /
          ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp_mono : Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X)) ≤
            Real.exp (-(1 / 180 : ℝ) * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂))) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) := by positivity
          nlinarith
        have hexp_sq := exp_neg_mul_le_div_sq (c := 1 / 180)
          (x := (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂)) (by norm_num) (by positivity)
        calc 2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * sInf (β '' X))
            ≤ 2 * (2 / ((1 / 180 : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hexp_mono.trans hexp_sq) (by norm_num)
          _ = (4 * 180 ^ 2 : ℝ) / ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂))) := by
              have hp1 : ((2 : ℝ) ^ (2 * ν)) ^ 2 = (2 : ℝ) ^ (4 * ν) := by
                rw [← pow_mul]; congr 1; omega
              have hp2 : ((2 : ℝ) ^ (ℓ₁ + ℓ₂)) ^ 2 = (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂)) := by
                rw [← pow_mul]; congr 1; omega
              rw [mul_pow, hp1, hp2]
              have hne1 : (2 : ℝ) ^ (4 * ν) ≠ 0 := by positivity
              have hne2 : (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂)) ≠ 0 := by positivity
              field_simp [hne1, hne2]; ring

private def highPrevGainConst (T : ℝ≥0) : ℝ :=
  2 * ((68 * 32 * 6 * 40 ^ 3 : ℝ) * C1 * (1 + (T : ℝ)) * (1 + 10 * (T : ℝ))) +
    4 * ((68 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ)))

private lemma highPrevGainConst_pos (T : ℝ≥0) : 0 < highPrevGainConst T := by
  dsimp only [highPrevGainConst]
  have := C1_pos
  positivity

private theorem setLIntegral_epochCostENN_prev_ge_one_le_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) {ν : ℕ} (hν : 1 ≤ ν) :
    ∫⁻ ω in epochGainEvent T a W (ν - 1) (Ici 1), epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (highPrevGainConst T / (2 : ℝ) ^ (2 * ν)) := by
  let K₀ : ℝ := (68 * 32 * 6 * 40 ^ 3 : ℝ) * C1 * (1 + (T : ℝ)) * (1 + 10 * (T : ℝ))
  let K₁ : ℝ := (68 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ))
  have hK₀_nn : 0 ≤ K₀ := by have := C1_pos; positivity
  have hK₁_nn : 0 ≤ K₁ := by positivity
  rw [setLIntegral_epochCostENN_prev_ge_one_eq_tsum P hW.adapted hcont T a hν]
  have hinner_le (ℓ₁ : ℕ) :
      (∑' n : ℕ, ∫⁻ ω in epochRelOverEvent T a W ν (n + ellSharp) (unitOverBin ℓ₁),
          epochCostENN T a W (ν + 1) ω ∂P) ≤
        ENNReal.ofReal (((K₀ + 2 * K₁) / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) := by
    let f (n : ℕ) : ℝ≥0∞ :=
      ∫⁻ ω in epochRelOverEvent T a W ν (n + ellSharp) (unitOverBin ℓ₁),
        epochCostENN T a W (ν + 1) ω ∂P
    have hsplit : ∑' n : ℕ, f n = f 0 + ∑' m : ℕ, f (m + 1) :=
      tsum_eq_zero_add' CompleteLattice.summable
    have hf0 : f 0 ≤ ENNReal.ofReal ((K₀ / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) := by
      dsimp only [f]
      rw [zero_add]
      have hcost := setLIntegral_epochRelOverEvent_cost_le hW hcont T ha ν ℓ₁ ellSharp
      have hprob := measure_epochRelOverEvent_ellSharp_le hW hcont T ha hν ℓ₁
      refine (hcost.trans (mul_le_mul_of_nonneg_left hprob bot_le)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_ell : (2 : ℝ) ^ (ℓ₁ + ellSharp) = C1 * (2 : ℝ) ^ ℓ₁ := by
        rw [pow_add, C1_def]; ring
      have h2_le : (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ ≤ (2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ ℓ₁ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      calc 68 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ellSharp) *
            ((32 * 6 * 40 ^ 3 : ℝ) * (1 + 10 * (T : ℝ)) /
              ((2 : ℝ) ^ (6 * ν) * (2 : ℝ) ^ (2 * ℓ₁)))
          = K₀ / ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ ℓ₁) := by
            rw [hpow_ell]; dsimp only [K₀]
            have h6 : (2 : ℝ) ^ (6 * ν) = (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (4 * ν) := by
              rw [← pow_add]; congr 1; omega
            have h2l : (2 : ℝ) ^ (2 * ℓ₁) = (2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ ℓ₁ := by
              rw [← pow_add]; congr 1; omega
            rw [h6, h2l]
            have hn1 : (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
            have hn2 : (2 : ℝ) ^ (4 * ν) ≠ 0 := by positivity
            have hn3 : (2 : ℝ) ^ ℓ₁ ≠ 0 := by positivity
            field_simp [hn1, hn2, hn3]
        _ ≤ K₀ / ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁) :=
            div_le_div_of_nonneg_left hK₀_nn (by positivity) h2_le
        _ = (K₀ / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁ := (div_div _ _ _).symm
    have hfm (m : ℕ) :
        f (m + 1) ≤
          ENNReal.ofReal (((K₁ / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) / (2 : ℝ) ^ m) := by
      dsimp only [f]
      let ℓ₂ := m + 1 + ellSharp
      have hcost := setLIntegral_epochRelOverEvent_cost_le hW hcont T ha ν ℓ₁ ℓ₂
      have hprob := measure_epochRelOverEvent_gt_ellSharp_le hW hcont T ha hν ℓ₁
        (show ellSharp < ℓ₂ by omega)
      refine (hcost.trans (mul_le_mul_of_nonneg_left hprob bot_le)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_le : (2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (ℓ₁ + ℓ₂) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc 68 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) *
            ((4 * 180 ^ 2 : ℝ) / ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂))))
          = K₁ / ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂)) := by
            dsimp only [K₁]
            have h4 : (2 : ℝ) ^ (4 * ν) = (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (2 * ν) := by
              rw [← pow_add]; congr 1; omega
            have h2l : (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂)) =
                (2 : ℝ) ^ (ℓ₁ + ℓ₂) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) := by
              rw [← pow_add]; congr 1; omega
            rw [h4, h2l]
            have hn1 : (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
            have hn2 : (2 : ℝ) ^ (ℓ₁ + ℓ₂) ≠ 0 := by positivity
            field_simp [hn1, hn2]
        _ ≤ K₁ / ((2 : ℝ) ^ (2 * ν) * ((2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ m)) :=
            div_le_div_of_nonneg_left hK₁_nn (by positivity)
              (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        _ = ((K₁ / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) / (2 : ℝ) ^ m := by
            rw [div_div, div_div]
    calc ∑' n : ℕ, f n = f 0 + ∑' m : ℕ, f (m + 1) := hsplit
      _ ≤ ENNReal.ofReal ((K₀ / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) +
            ∑' m : ℕ, ENNReal.ofReal
              (((K₁ / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) / (2 : ℝ) ^ m) :=
          add_le_add hf0 (tsum_le_tsum hfm)
      _ = ENNReal.ofReal ((K₀ / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) +
            ENNReal.ofReal (2 * ((K₁ / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁)) := by
          rw [tsum_ofReal_div_pow_two]
      _ = ENNReal.ofReal (((K₀ + 2 * K₁) / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  calc (∑' ℓ₁ : ℕ, ∑' n : ℕ,
          ∫⁻ ω in epochRelOverEvent T a W ν (n + ellSharp) (unitOverBin ℓ₁),
            epochCostENN T a W (ν + 1) ω ∂P)
      ≤ ∑' ℓ₁ : ℕ, ENNReal.ofReal (((K₀ + 2 * K₁) / (2 : ℝ) ^ (2 * ν)) / (2 : ℝ) ^ ℓ₁) :=
        tsum_le_tsum hinner_le
    _ = ENNReal.ofReal (2 * ((K₀ + 2 * K₁) / (2 : ℝ) ^ (2 * ν))) :=
        tsum_ofReal_div_pow_two _
    _ = ENNReal.ofReal (highPrevGainConst T / (2 : ℝ) ^ (2 * ν)) := by
        congr 1
        dsimp only [highPrevGainConst, K₀, K₁]
        ring

/-- Uniform exponential-decay bound on the expected epoch cost over $(a_{\nu-1} \ge 1)$ when
$|a| \le 1$ and $\nu \ge 2$: there exists $C > 0$ depending only on $T$ such that
$$\int_{\{t_{\nu-1} < T,\; a_{\nu-1} \ge 1\}} S_\nu(a)\,dP \le \frac{C}{2^{2\nu}}.$$ -/
theorem setLIntegral_epochCostENN_prev_ge_one_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, |a| ≤ 1 → ∀ ν : ℕ, 2 ≤ ν →
        ∫⁻ ω in epochGainEvent T a W (ν - 1) (Ici 1), epochCostENN T a W (ν + 1) ω ∂P ≤
          ENNReal.ofReal (C / (2 : ℝ) ^ (2 * ν)) :=
  ⟨highPrevGainConst T, highPrevGainConst_pos T, fun hW hcont _ ha _ hν ↦
    setLIntegral_epochCostENN_prev_ge_one_le_const hW hcont T ha (by omega)⟩

/-- Conditional-expectation product form of `setLIntegral_epochCostENN_prev_ge_one_le` for
$|a| \le 1$ and $\nu \ge 2$. -/
theorem cond_mul_epochCostENN_prev_ge_one_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, |a| ≤ 1 → ∀ ν : ℕ, 2 ≤ ν →
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W (ν - 1) (Ici 1)])) *
          P (epochGainEvent T a W (ν - 1) (Ici 1)) ≤
          ENNReal.ofReal (C / (2 : ℝ) ^ (2 * ν)) :=
  ⟨highPrevGainConst T, highPrevGainConst_pos T, fun {Ω mΩ ℱ W P} hW hcont a ha ν hν ↦ by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    rw [lintegral_cond_mul_eq_setLIntegral]
    exact setLIntegral_epochCostENN_prev_ge_one_le_const hW hcont T ha (by omega)⟩

private theorem tsum_epochExpectedCostENN_gt_nuStar_le_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : |a| ≤ 1) :
    ∑' n : ℕ, epochExpectedCostENN T a W (n + (nuStar T + 2)) P ≤
      ENNReal.ofReal (4 * highPrevGainConst T / 3) := by
  have hterm (n : ℕ) :
      epochExpectedCostENN T a W (n + (nuStar T + 2)) P ≤
        ENNReal.ofReal (highPrevGainConst T / (2 : ℝ) ^ (2 * n)) := by
    let ν := n + (nuStar T + 1)
    have hidx : n + (nuStar T + 2) = ν + 1 := by omega
    rw [hidx, epochExpectedCostENN_eq_setLIntegral_prev_ge_one P hW.adapted hcont hT a (by omega)]
    refine (setLIntegral_epochCostENN_prev_ge_one_le_const hW hcont T ha (by omega)).trans ?_
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (highPrevGainConst_pos T).le
      (by positivity) ?_)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (tsum_le_tsum hterm).trans_eq (tsum_ofReal_div_pow_two_double _)

/-- Uniform tail summability of expected epoch costs for all epochs strictly after `nuStar T` when
`0 < T` and `|a| ≤ 1`. -/
theorem tsum_epochExpectedCostENN_gt_nuStar_le {T : ℝ≥0} (hT : 0 < T) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, |a| ≤ 1 →
        ∑' n : ℕ, epochExpectedCostENN T a W (n + (nuStar T + 2)) P ≤ ENNReal.ofReal C :=
  ⟨4 * highPrevGainConst T / 3, by linarith [highPrevGainConst_pos T],
    fun hW hcont _ ha ↦ tsum_epochExpectedCostENN_gt_nuStar_le_const hW hcont hT ha⟩

end HighPrevGain

/-! ### 3. Low-Previous-Gain Bound (`a_{ν-1} < 1`) and Bounded-Drift Main Estimate -/

section LowPrevGainAndMain

private def lowPrevGainConst (T : ℝ≥0) : ℝ :=
  (1 + (T : ℝ)) * (1 + 4 * ((2 : ℝ) ^ (ellSharp + 1)) ^ 2) *
      (2 : ℝ) ^ (2 * (nuStar T + 1)) +
    (40 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ))

private lemma lowPrevGainConst_pos (T : ℝ≥0) : 0 < lowPrevGainConst T := by
  dsimp only [lowPrevGainConst]
  positivity

private lemma setLIntegral_prev_lt_one_bin_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) {ν : ℕ} (hν : 1 ≤ ν) (m : ℕ) :
    let ℓ := m + (ellSharp + 1)
    ∫⁻ ω in (epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' unitOverBin ℓ ∩
        epochGainVar a W ν ⁻¹' Ico 0 1),
        epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal ((20 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ)) / (2 : ℝ) ^ m) := by
  intro ℓ
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H := epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' unitOverBin ℓ ∩
    epochGainVar a W ν ⁻¹' Ico 0 1
  have hH_eq : H ∩ epochOccurs T a W (ν + 1) = H := by
    ext ω; simp only [H, mem_inter_iff]; tauto
  let τ := epochBoundedStop T a W (ν + 1)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hH_meas : MeasurableSet[hτ.measurableSpace] (H ∩ epochOccurs T a W (ν + 1)) := by
    rw [hH_eq]
    exact measurableSet_epochOccurs_inter_gain_inter_prev_stopped hW.adapted hcont T a ν
      (measurableSet_unitOverBin ℓ) measurableSet_Ico
  let u : ℝ := (2 : ℝ) ^ ℓ
  let M : ℝ := (2 : ℝ) ^ (ℓ + 1)
  have hu_pos : 0 < u := by positivity
  have hu_ge_one : 1 ≤ u := one_le_pow₀ (by norm_num)
  have ha_bounds := abs_le.mp ha
  have hlb : ∀ ω ∈ H ∩ epochOccurs T a W (ν + 1), (a + u) / 2 ≤ epochGainVar a W (ν + 1) ω := by
    intro ω hω
    have hy : u ≤ epochGainVar a W (ν + 1) ω := hω.1.1.2.1
    linarith [ha_bounds.2, hu_ge_one]
  have hub : ∀ ω ∈ H ∩ epochOccurs T a W (ν + 1), epochGainVar a W (ν + 1) ω ≤ M :=
    fun _ hω ↦ hω.1.1.2.2.le
  have hcost := setLIntegral_epochCostENN_le_mul hW hcont T a (ν + 1) (by positivity) hu_pos
    hH_meas hlb hub
  have hcost_simp : 2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
        (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2) / u ≤
      20 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * u := by
    have hM_eq : M = 2 * u := by dsimp only [M, u]; rw [pow_succ]; ring
    have hM2 : 1 + M ^ 2 ≤ 5 * u ^ 2 := by rw [hM_eq]; nlinarith [hu_ge_one]
    have hq := one_add_epochLevel_succ_sq_le ν
    calc 2 * (1 + (T : ℝ)) * (1 + M ^ 2) *
          (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2) / u
        ≤ 2 * (1 + (T : ℝ)) * (5 * u ^ 2) * (2 * (2 : ℝ) ^ (2 * ν)) / u := by
          refine div_le_div_of_nonneg_right ?_ hu_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hM2 (by positivity)) hq
            (by positivity) (by positivity)
      _ = 20 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * u := by field_simp [hu_pos.ne']; ring
  let A_prev := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Ico 0 1
  let γ : ℝ → ℝ := fun _ ↦ 3
  let β : ℝ → ℝ := fun _ ↦ (2 : ℝ) ^ (ℓ - 1)
  have hℓ_pos : 1 ≤ ℓ := by omega
  have h2_ell : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ_pos, pow_succ']
  have hC1_le : C1 ≤ (2 : ℝ) ^ (ℓ - 1) := by
    rw [C1_def]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsub_prob : H ⊆ A_prev ∩ (epochOccurs T a W (ν + 1) ∩
      {ω | β (epochGainVar a W ν ω) ≤
        epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω}) := by
    intro ω hω
    refine ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hω.1.1, hω.2⟩, hω.1.1, ?_⟩
    simp only [mem_ofPred_eq, β]
    have hx_lt1 : epochGainVar a W ν ω < 1 := hω.2.2
    have hC1x : C1 * epochGainVar a W ν ω ≤ C1 := by
      have := C1_pos; nlinarith
    have hy_ge : (2 : ℝ) ^ ℓ ≤ epochGainVar a W (ν + 1) ω := hω.1.2.1
    linarith
  have hdiff : ∀ x ∈ Ico (0 : ℝ) 1, |a - 2 * x| ≤ γ x := fun x hx ↦ by
    dsimp only [γ]
    exact abs_le.mpr
      ⟨by linarith [hx.1, hx.2, ha_bounds.1], by linarith [hx.1, hx.2, ha_bounds.2]⟩
  have hratio : ∀ x ∈ Ico (0 : ℝ) 1, γ x / β x < 1 / (10 * C0 * Real.log 2) := fun _ _ ↦ by
    dsimp only [γ, β]
    have h4096 : (4096 : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1) := by
      have : (4096 : ℝ) = C1 := by rw [C1_def, ellSharp_def]; norm_num
      linarith
    have hle40 : (3 : ℝ) / (2 : ℝ) ^ (ℓ - 1) ≤ 1 / 40 := by
      calc (3 : ℝ) / (2 : ℝ) ^ (ℓ - 1) ≤ 3 / 4096 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4096
        _ ≤ 1 / 40 := by norm_num
    exact hle40.trans_lt inv_forty_lt_betaGamma_threshold
  have hprob := measure_inter_epochGainVar_sub_ge_le hW hcont T a hν measurableSet_Ico γ β
    measurable_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by positivity) hdiff hratio
  have hsInf_eq : sInf (β '' Ico (0 : ℝ) 1) = (2 : ℝ) ^ (ℓ - 1) := by
    have himg : β '' Ico (0 : ℝ) 1 = {(2 : ℝ) ^ (ℓ - 1)} :=
      Set.Nonempty.image_const ⟨0, by norm_num⟩ _
    rw [himg, csInf_singleton]
  have hPH : P H ≤ ENNReal.ofReal ((4 * 180 ^ 2 : ℝ) / ((2 : ℝ) ^ (4 * ν) * u ^ 2)) := by
    have hPA : P A_prev ≤ 1 := prob_le_one
    refine (measure_mono hsub_prob).trans (hprob.trans ?_)
    calc ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) *
            sInf (β '' Ico 0 1))) * P A_prev
        ≤ ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) *
            sInf (β '' Ico 0 1))) * 1 := mul_le_mul_of_nonneg_left hPA bot_le
      _ = ENNReal.ofReal (2 * Real.exp (-(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) *
            sInf (β '' Ico 0 1))) := mul_one _
      _ ≤ ENNReal.ofReal ((4 * 180 ^ 2 : ℝ) / ((2 : ℝ) ^ (4 * ν) * u ^ 2)) := by
          rw [hsInf_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          have harg : -(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ - 1) =
              -(1 / 180 : ℝ) * ((2 : ℝ) ^ (2 * ν) * u) := by
            dsimp only [u]; rw [h2_ell]; ring
          rw [harg]
          have hsq := exp_neg_mul_le_div_sq (c := 1 / 180) (x := (2 : ℝ) ^ (2 * ν) * u)
            (by norm_num) (by positivity)
          calc 2 * Real.exp (-(1 / 180 : ℝ) * ((2 : ℝ) ^ (2 * ν) * u))
              ≤ 2 * (2 / ((1 / 180 : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * ν) * u) ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = (4 * 180 ^ 2 : ℝ) / ((2 : ℝ) ^ (4 * ν) * u ^ 2) := by
                have hp : ((2 : ℝ) ^ (2 * ν)) ^ 2 = (2 : ℝ) ^ (4 * ν) := by
                  rw [← pow_mul]; congr 1; omega
                rw [mul_pow, hp]
                have hne1 : (2 : ℝ) ^ (4 * ν) ≠ 0 := by positivity
                have hne2 : u ^ 2 ≠ 0 := by positivity
                field_simp [hne1, hne2]; ring
  calc ∫⁻ ω in H, epochCostENN T a W (ν + 1) ω ∂P
      ≤ ENNReal.ofReal (20 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * u) * P H :=
        hcost.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcost_simp) bot_le)
    _ ≤ ENNReal.ofReal (20 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * u) *
          ENNReal.ofReal ((4 * 180 ^ 2 : ℝ) / ((2 : ℝ) ^ (4 * ν) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hPH bot_le
    _ = ENNReal.ofReal (20 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * u *
          ((4 * 180 ^ 2 : ℝ) / ((2 : ℝ) ^ (4 * ν) * u ^ 2))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ((20 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ)) / (2 : ℝ) ^ m) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * ν) * u := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ν) := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ^ m ≤ u := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        calc 20 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * u *
              ((4 * 180 ^ 2 : ℝ) / ((2 : ℝ) ^ (4 * ν) * u ^ 2))
            = (20 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ)) / ((2 : ℝ) ^ (2 * ν) * u) := by
              have h4 : (2 : ℝ) ^ (4 * ν) = (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (2 * ν) := by
                rw [← pow_add]; congr 1; omega
              rw [h4, sq u]
              have hn1 : (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
              field_simp [hn1, hu_pos.ne']
          _ ≤ (20 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ)) / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le

private theorem setLIntegral_epochCostENN_prev_lt_one_le_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) {ν : ℕ} (hν : 1 ≤ ν) (hν_le : ν ≤ nuStar T) :
    ∫⁻ ω in (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio 1),
        epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (lowPrevGainConst T) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let L_prev := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio 1
  let E1 := epochOccurs T a W (ν + 1)
  let S_le := E1 ∩ epochGainVar a W (ν + 1) ⁻¹' Iic ((2 : ℝ) ^ (ellSharp + 1))
  let H (m : ℕ) := E1 ∩ epochGainVar a W (ν + 1) ⁻¹' unitOverBin (m + (ellSharp + 1)) ∩
    epochGainVar a W ν ⁻¹' Ico 0 1
  have hE1_meas : MeasurableSet E1 :=
    (isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)).measurableSpace_le _
      (measurableSet_epochOccurs_stopped hW.adapted hcont T a (ν + 1))
  have hcov : L_prev ⊆ E1ᶜ ∪ S_le ∪ ⋃ m : ℕ, H m := by
    intro ω hω
    by_cases hocc1 : ω ∈ E1
    · rcases le_or_gt (epochGainVar a W (ν + 1) ω) ((2 : ℝ) ^ (ellSharp + 1)) with hle | hgt
      · exact Or.inl (Or.inr ⟨hocc1, hle⟩)
      · refine Or.inr ?_
        rw [mem_iUnion]
        obtain ⟨ℓ, hℓ, hlo, hhi⟩ := exists_dyadic_ge (k₀ := ellSharp + 1) one_pos
          (by simpa using hgt.le)
        refine ⟨ℓ - (ellSharp + 1), ⟨⟨hocc1, ?_⟩, epochGainVar_nonneg a hcont ν ω, hω.2⟩⟩
        rw [Nat.sub_add_cancel hℓ]
        exact ⟨by simpa using hlo, by simpa using hhi⟩
    · exact Or.inl (Or.inl hocc1)
  have hzero_compl : ∫⁻ ω in E1ᶜ, epochCostENN T a W (ν + 1) ω ∂P = 0 := by
    refine setLIntegral_eq_zero hE1_meas.compl fun ω hω ↦ ?_
    apply epochCostENN_eq_zero_of_ge
    change ω ∉ epochOccurs T a W (ν + 1) at hω
    rw [epochOccurs_def, mem_ofPred_eq, not_lt] at hω
    exact hω
  have hSle_meas : MeasurableSet (S_le ∩ E1) := by
    rw [show S_le ∩ E1 = S_le by exact inter_eq_left.mpr inter_subset_left]
    exact measurableSet_epochOccurs_inter_gain hW.adapted hcont T a (ν + 1) measurableSet_Iic
  have hSle_bound : ∫⁻ ω in S_le, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal ((1 + (T : ℝ)) * (1 + 4 * ((2 : ℝ) ^ (ellSharp + 1)) ^ 2) *
        (2 : ℝ) ^ (2 * (nuStar T + 1))) := by
    have h1 := setLIntegral_epochCostENN_le_of_gain_le_mul P hW.adapted hcont T a (ν + 1)
      (M := (2 : ℝ) ^ (ellSharp + 1)) (by positivity) hSle_meas fun ω hω ↦ hω.1.2
    have hP : P S_le ≤ 1 := prob_le_one
    refine (h1.trans (mul_le_mul_of_nonneg_left hP bot_le)).trans ?_
    rw [mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (2 : ℝ) ^ (2 * (ν + 1)) ≤ (2 : ℝ) ^ (2 * (nuStar T + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hT1 : (T : ℝ) ≤ 1 + (T : ℝ) := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hT1 (by positivity)) hpow
      (by positivity) (by positivity)
  have hH_sum : ∫⁻ ω in ⋃ m : ℕ, H m, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal ((40 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ))) := by
    calc ∫⁻ ω in ⋃ m : ℕ, H m, epochCostENN T a W (ν + 1) ω ∂P
        ≤ ∑' m : ℕ, ∫⁻ ω in H m, epochCostENN T a W (ν + 1) ω ∂P :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((20 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ)) / (2 : ℝ) ^ m) :=
          tsum_le_tsum fun m ↦ setLIntegral_prev_lt_one_bin_le hW hcont T ha hν m
      _ = ENNReal.ofReal (2 * ((20 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ)))) :=
          tsum_ofReal_div_pow_two _
      _ = ENNReal.ofReal ((40 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ))) := by congr 1; ring
  calc ∫⁻ ω in L_prev, epochCostENN T a W (ν + 1) ω ∂P
      ≤ ∫⁻ ω in E1ᶜ ∪ S_le ∪ ⋃ m : ℕ, H m, epochCostENN T a W (ν + 1) ω ∂P :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ ω in E1ᶜ ∪ S_le, epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in ⋃ m : ℕ, H m, epochCostENN T a W (ν + 1) ω ∂P :=
        lintegral_union_le _ _ _
    _ ≤ ((∫⁻ ω in E1ᶜ, epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in S_le, epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in ⋃ m : ℕ, H m, epochCostENN T a W (ν + 1) ω ∂P :=
        add_le_add (lintegral_union_le _ _ _) le_rfl
    _ ≤ ENNReal.ofReal ((1 + (T : ℝ)) * (1 + 4 * ((2 : ℝ) ^ (ellSharp + 1)) ^ 2) *
          (2 : ℝ) ^ (2 * (nuStar T + 1))) +
          ENNReal.ofReal ((40 * 4 * 180 ^ 2 : ℝ) * (1 + (T : ℝ))) := by
        rw [hzero_compl, zero_add]
        exact add_le_add hSle_bound hH_sum
    _ = ENNReal.ofReal (lowPrevGainConst T) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        rfl

/-- Uniform upper bound on the expected epoch cost over $(a_{\nu-1} < 1)$ when $|a| \le 1$ and
$1 \le \nu \le \nu_*$: there exists $C > 0$ depending only on $T$ such that
$$\int_{\{t_{\nu-1} < T,\; a_{\nu-1} < 1\}} S_\nu(a)\,dP \le C.$$ -/
theorem setLIntegral_epochCostENN_prev_lt_one_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, |a| ≤ 1 → ∀ ν : ℕ, 1 ≤ ν → ν ≤ nuStar T →
        ∫⁻ ω in (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio 1),
          epochCostENN T a W (ν + 1) ω ∂P ≤ ENNReal.ofReal C :=
  ⟨lowPrevGainConst T, lowPrevGainConst_pos T, fun hW hcont _ ha _ hν hν_le ↦
    setLIntegral_epochCostENN_prev_lt_one_le_const hW hcont T ha hν hν_le⟩

/-- Conditional-expectation product form of `setLIntegral_epochCostENN_prev_lt_one_le` for
$|a| \le 1$ and $1 \le \nu \le \nu_*$. -/
theorem cond_mul_epochCostENN_prev_lt_one_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, |a| ≤ 1 → ∀ ν : ℕ, 1 ≤ ν → ν ≤ nuStar T →
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W (ν - 1) (Iio 1)])) *
          P (epochGainEvent T a W (ν - 1) (Iio 1)) ≤ ENNReal.ofReal C :=
  ⟨lowPrevGainConst T, lowPrevGainConst_pos T, fun {Ω mΩ ℱ W P} hW hcont a ha ν hν hν_le ↦ by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    rw [lintegral_cond_mul_eq_setLIntegral, epochGainEvent_def, show ν - 1 + 1 = ν by omega]
    exact setLIntegral_epochCostENN_prev_lt_one_le_const hW hcont T ha hν hν_le⟩

private theorem epochExpectedCostENN_le_of_le_nuStar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) {ν : ℕ} (hν : 1 ≤ ν) (hν_le : ν ≤ nuStar T) :
    epochExpectedCostENN T a W (ν + 1) P ≤
      ENNReal.ofReal (lowPrevGainConst T + highPrevGainConst T) := by
  let E1 := epochOccurs T a W (ν + 1)
  let L_lt := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio 1
  let L_ge := epochGainEvent T a W (ν - 1) (Ici 1)
  have hE1_meas : MeasurableSet E1 :=
    (isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)).measurableSpace_le _
      (measurableSet_epochOccurs_stopped hW.adapted hcont T a (ν + 1))
  have hzero_compl : ∫⁻ ω in E1ᶜ, epochCostENN T a W (ν + 1) ω ∂P = 0 := by
    refine setLIntegral_eq_zero hE1_meas.compl fun ω hω ↦ ?_
    apply epochCostENN_eq_zero_of_ge
    change ω ∉ epochOccurs T a W (ν + 1) at hω
    rw [epochOccurs_def, mem_ofPred_eq, not_lt] at hω
    exact hω
  have hcov : univ ⊆ E1ᶜ ∪ L_lt ∪ L_ge := by
    intro ω _
    by_cases hocc1 : ω ∈ E1
    · have hocc0 : ω ∈ epochOccurs T a W ν := epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1
      rcases lt_or_ge (epochGainVar a W ν ω) 1 with hlt | hge
      · exact Or.inl (Or.inr ⟨hocc0, hlt⟩)
      · refine Or.inr ?_
        rw [mem_epochGainEvent_iff, show ν - 1 + 1 = ν by omega]
        exact ⟨hocc0, hge⟩
    · exact Or.inl (Or.inl hocc1)
  have hlt_bound := setLIntegral_epochCostENN_prev_lt_one_le_const hW hcont T ha hν hν_le
  have hge_bound : ∫⁻ ω in L_ge, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (highPrevGainConst T) := by
    refine (setLIntegral_epochCostENN_prev_ge_one_le_const hW hcont T ha hν).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ν) := one_le_pow₀ (by norm_num)
    exact div_le_self (highPrevGainConst_pos T).le h1
  rw [epochExpectedCostENN_def, ← setLIntegral_univ]
  calc ∫⁻ ω in univ, epochCostENN T a W (ν + 1) ω ∂P
      ≤ ∫⁻ ω in E1ᶜ ∪ L_lt ∪ L_ge, epochCostENN T a W (ν + 1) ω ∂P := lintegral_mono_set hcov
    _ ≤ (∫⁻ ω in E1ᶜ ∪ L_lt, epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in L_ge, epochCostENN T a W (ν + 1) ω ∂P := lintegral_union_le _ _ _
    _ ≤ ((∫⁻ ω in E1ᶜ, epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in L_lt, epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in L_ge, epochCostENN T a W (ν + 1) ω ∂P :=
        add_le_add (lintegral_union_le _ _ _) le_rfl
    _ ≤ ENNReal.ofReal (lowPrevGainConst T) + ENNReal.ofReal (highPrevGainConst T) := by
        rw [hzero_compl, zero_add]
        exact add_le_add hlt_bound hge_bound
    _ = ENNReal.ofReal (lowPrevGainConst T + highPrevGainConst T) :=
        (ENNReal.ofReal_add (lowPrevGainConst_pos T).le (highPrevGainConst_pos T).le).symm

private theorem sum_epochExpectedCostENN_le_nuStar_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : |a| ≤ 1) :
    (∑ j ∈ Finset.range (nuStar T), epochExpectedCostENN T a W (j + 2) P) ≤
      ENNReal.ofReal ((nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T)) := by
  calc ∑ j ∈ Finset.range (nuStar T), epochExpectedCostENN T a W (j + 2) P
      ≤ ∑ _ ∈ Finset.range (nuStar T),
          ENNReal.ofReal (lowPrevGainConst T + highPrevGainConst T) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < nuStar T := Finset.mem_range.mp hj
        simpa [Nat.add_assoc] using
          epochExpectedCostENN_le_of_le_nuStar hW hcont T ha (ν := j + 1) (by omega) (by omega)
    _ = ((nuStar T : ℕ) : ℝ≥0∞) * ENNReal.ofReal (lowPrevGainConst T + highPrevGainConst T) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal ((nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

/-- Uniform upper bound on the finite sum $\sum_{\nu=1}^{\nu_*} \mathbb{E}[S_\nu(a)]$ when
$|a| \le 1$. -/
theorem sum_epochExpectedCostENN_le_nuStar (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, |a| ≤ 1 →
        (∑ j ∈ Finset.range (nuStar T), epochExpectedCostENN T a W (j + 2) P) ≤
          ENNReal.ofReal C := by
  refine ⟨(nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T), ?_,
    fun hW hcont _ ha ↦ sum_epochExpectedCostENN_le_nuStar_const hW hcont T ha⟩
  have hnu : (0 : ℝ) < (nuStar T : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_two (two_le_nuStar T))
  exact mul_pos hnu (add_pos (lowPrevGainConst_pos T) (highPrevGainConst_pos T))

private def boundedRegimeConst (T : ℝ≥0) : ℝ :=
  5 * (T : ℝ) + (nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T) +
    4 * highPrevGainConst T / 3

private lemma boundedRegimeConst_pos (T : ℝ≥0) : 0 < boundedRegimeConst T := by
  dsimp only [boundedRegimeConst]
  have h1 := lowPrevGainConst_pos T
  have h2 := highPrevGainConst_pos T
  positivity

/-- Uniform expected-cost upper bound for $\sigma_*$ in the bounded-drift regime $|a| \le 1$:
for every horizon `T : ℝ≥0`, there exists `C > 0` depending only on `T` such that on any
continuous filtered Brownian space `(ℱ, W, P)` and for all `a` with `|a| ≤ 1`,
`expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤ ENNReal.ofReal C` and
`expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤ C`. -/
theorem lemmaMain2_bounded (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, |a| ≤ 1 →
        expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
          ENNReal.ofReal C ∧
        expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤ C := by
  refine ⟨boundedRegimeConst T, boundedRegimeConst_pos T, fun {Ω mΩ ℱ W P} hW hcont a ha ↦ ?_⟩
  have hC_pos := boundedRegimeConst_pos T
  have hENN : expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
      ENNReal.ofReal (boundedRegimeConst T) := by
    by_cases hT : 0 < T
    · rw [expectedCostENN_starProcess_eq_tsum_epochExpectedCostENN hW.adapted hcont T a,
        ← ennreal_sum_range_add_tsum_nat_add (fun k ↦ epochExpectedCostENN T a W k P)
          (2 + nuStar T)]
      have hprefix :
          (∑ k ∈ Finset.range (2 + nuStar T), epochExpectedCostENN T a W k P) ≤
            ENNReal.ofReal (5 * (T : ℝ) +
              (nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T)) := by
        rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
        have h0 := epochExpectedCostENN_zero_le hW hcont T a
        have h1 := epochExpectedCostENN_one_le hW hcont T a
        have hmid : (∑ x ∈ Finset.range (nuStar T), epochExpectedCostENN T a W (2 + x) P) ≤
            ENNReal.ofReal ((nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T)) := by
          simpa [Nat.add_comm 2] using sum_epochExpectedCostENN_le_nuStar_const hW hcont T ha
        calc epochExpectedCostENN T a W 0 P + epochExpectedCostENN T a W 1 P +
              ∑ x ∈ Finset.range (nuStar T), epochExpectedCostENN T a W (2 + x) P
            ≤ ENNReal.ofReal (T : ℝ) + ENNReal.ofReal (4 * (T : ℝ)) +
                ENNReal.ofReal ((nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T)) :=
              add_le_add (add_le_add h0 h1) hmid
          _ = ENNReal.ofReal (5 * (T : ℝ) +
                (nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity)
                  (mul_nonneg (Nat.cast_nonneg _)
                    (add_nonneg (lowPrevGainConst_pos T).le (highPrevGainConst_pos T).le))]
              congr 1; ring
      have htail :
          (∑' n : ℕ, epochExpectedCostENN T a W (n + (2 + nuStar T)) P) ≤
            ENNReal.ofReal (4 * highPrevGainConst T / 3) := by
        simpa [Nat.add_comm 2 (nuStar T)] using
          tsum_epochExpectedCostENN_gt_nuStar_le_const hW hcont hT ha
      calc (∑ k ∈ Finset.range (2 + nuStar T), epochExpectedCostENN T a W k P) +
            ∑' n : ℕ, epochExpectedCostENN T a W (n + (2 + nuStar T)) P
          ≤ ENNReal.ofReal (5 * (T : ℝ) +
              (nuStar T : ℝ) * (lowPrevGainConst T + highPrevGainConst T)) +
              ENNReal.ofReal (4 * highPrevGainConst T / 3) :=
            add_le_add hprefix htail
        _ = ENNReal.ofReal (boundedRegimeConst T) := by
            rw [← ENNReal.ofReal_add
              (add_nonneg (by positivity)
                (mul_nonneg (Nat.cast_nonneg _)
                  (add_nonneg (lowPrevGainConst_pos T).le (highPrevGainConst_pos T).le)))
              (by linarith [highPrevGainConst_pos T])]
            rfl
    · have hT0 : T = 0 := le_antisymm (not_lt.mp hT) zero_le
      subst hT0
      have hzero : expectedCostENN 0 (starStateProcess a W) (starCtrlProcess a W) P = 0 := by
        rw [expectedCostENN_def]
        refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all P fun ω ↦ ?_)
        · exact Measurable.aemeasurable <| by
            have h0 : pathCostENN 0 (starStateProcess a W) (starCtrlProcess a W) = fun _ ↦ 0 := by
              ext ω; simp [pathCostENN_def]
            rw [h0]; exact measurable_const
        · simp [pathCostENN_def]
      rw [hzero]
      exact bot_le
  refine ⟨hENN, ?_⟩
  rw [expectedCost_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN).trans_eq
    (ENNReal.toReal_ofReal hC_pos.le)

end LowPrevGainAndMain

end Papers.arxiv_2109_06350

end
