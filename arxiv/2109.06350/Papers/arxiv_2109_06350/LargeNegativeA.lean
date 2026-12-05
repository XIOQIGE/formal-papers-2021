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
# Large-Negative-Drift Regime ($a \le -1$)

Complete formalization of Section 6 ("When $a$ is large and negative", ``) of
`arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley,
Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*),
establishing Lemma `` (iii) (`lemmaMain2_large_neg`): for every horizon
`T : ℝ≥0`, there exists `C > 0` depending only on `T` such that for every continuous filtered
Brownian space `(ℱ, W, P)` and every `a ≤ -1`, the adaptive strategy `(q_*, u_*)` achieves
expected quadratic cost at most `C / |a|`.

1. **Scaled dyadic gain bins and Prologue / Epoch-`0` stability**:
   `negOverBin` ($B_o^\ell = [2^\ell |a|, 2^{\ell+1} |a|)$) and
   `epochExpectedCostENN_zero_add_one_le_of_le_neg_one` bounding $\mathbb{E}[S_{-1}(a) + S_0(a)]$
   by `6 * (1 + T) / |a|`.
2. **High-previous-gain decomposition and geometric series bound**:
   `setLIntegral_epochCostENN_negOverBin_eq_tsum_relOver`,
   `cond_epochCostENN_relOver_negOverBin_le`, `measure_epochRelOverEvent_negOverBin_le_of_gt`,
   `measure_epochRelOverEvent_ellSharp_negOverBin_le`,
   `tsum_cond_mul_epochCostENN_negOverBin_le`, and `setLIntegral_epochCostENN_prev_ge_abs_le`.
3. **Low-previous-gain decomposition and geometric series bound**:
   `cond_epochCostENN_negOverBin_inter_prev_lt_abs_le`,
   `measure_negOverBin_inter_prev_lt_abs_le_of_gt`,
   `measure_prev_lt_abs_inter_epochOccurs_succ_le`, and
   `setLIntegral_epochCostENN_prev_lt_abs_le` (covering both the sub-threshold region
   $a_\nu < 2^{\ell_\# + 1} |a|$ and the dyadic tail $\ell_1 \ge \ell_\# + 1$).
4. **Epoch summation and main large-negative-`a` cost theorem**:
   `epochExpectedCostENN_succ_le_tsum_negOverBin_add_prev_lt_abs`,
   `epochExpectedCostENN_two_eq_setLIntegral_prev_lt_abs`,
   `tsum_epochExpectedCostENN_succ_le_of_le_neg_one`, and `lemmaMain2_large_neg`.

## Main declarations

* `Papers.arxiv_2109_06350.negOverBin`
* `Papers.arxiv_2109_06350.epochExpectedCostENN_zero_add_one_le_of_le_neg_one`
* `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_negOverBin_eq_tsum_relOver`
* `Papers.arxiv_2109_06350.cond_epochCostENN_relOver_negOverBin_le`
* `Papers.arxiv_2109_06350.measure_epochRelOverEvent_negOverBin_le_of_gt`
* `Papers.arxiv_2109_06350.measure_epochRelOverEvent_ellSharp_negOverBin_le`
* `Papers.arxiv_2109_06350.tsum_cond_mul_epochCostENN_negOverBin_le`
* `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_prev_ge_abs_le`
* `Papers.arxiv_2109_06350.setLIntegral_epochCostENN_prev_lt_abs_le`
* `Papers.arxiv_2109_06350.tsum_epochExpectedCostENN_succ_le_of_le_neg_one`
* `Papers.arxiv_2109_06350.lemmaMain2_large_neg`

## Source correspondence

* `bounded_regret.tex`, Section 6 (``,
  lines 1226--1360):
  * Prologue and Epoch-`0` bound (lines 1231--1234):
    `epochExpectedCostENN_zero_add_one_le_of_le_neg_one`.
  * Scaled dyadic bins $B_o^\ell$ (line 1241): `negOverBin`.
  * Per-epoch decompositions `\eqref{eq: a large neg main decomp}` and
    `\eqref{eq: a large neg nu 1}` (lines 1243--1253):
    `epochExpectedCostENN_succ_le_tsum_negOverBin_add_prev_lt_abs`,
    `epochExpectedCostENN_two_eq_setLIntegral_prev_lt_abs`.
  * High-previous-gain estimates `\eqref{eq: a neg 0}`--`\eqref{eq: a neg *}` (lines 1254--1303):
    `setLIntegral_epochCostENN_negOverBin_eq_tsum_relOver`,
    `cond_epochCostENN_relOver_negOverBin_le`,
    `measure_epochRelOverEvent_negOverBin_le_of_gt`,
    `measure_epochRelOverEvent_ellSharp_negOverBin_le`,
    `tsum_cond_mul_epochCostENN_negOverBin_le`,
    `setLIntegral_epochCostENN_prev_ge_abs_le`,
    `cond_mul_epochCostENN_prev_ge_abs_le`.
  * Low-previous-gain estimates `\eqref{eq: a neg ***}` and
    `\eqref{eq: a neg 4}`--`\eqref{eq: a neg **}` (lines 1304--1359, partitioning $a_\nu \ge 0$
    exhaustively into $[0, 2^{\ell_\# + 1} |a|)$ and
    $\bigcup_{\ell_1 \ge \ell_\# + 1} B_o^{\ell_1}$ so sub-threshold outcomes when
    $a_{\nu-1} < |a|$ are included):
    `cond_epochCostENN_negOverBin_inter_prev_lt_abs_le`,
    `measure_negOverBin_inter_prev_lt_abs_le_of_gt`,
    `measure_prev_lt_abs_inter_epochOccurs_succ_le`,
    `setLIntegral_epochCostENN_prev_lt_abs_le`,
    `cond_mul_epochCostENN_prev_lt_abs_le`.
  * Lemma `` (iii) (lines 1226--1313):
    `tsum_epochExpectedCostENN_succ_le_of_le_neg_one`, `lemmaMain2_large_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Scaled Dyadic Bins and Prologue / Epoch-`0` Cost Bounds -/

section BinsAndInitialEpochs

/-- Scaled dyadic gain bin `[2 ^ ℓ * |a|, 2 ^ (ℓ + 1) * |a|)` for large-negative-drift
analysis. -/
def negOverBin (a : ℝ) (ℓ : ℕ) : Set ℝ :=
  Ico ((2 : ℝ) ^ ℓ * |a|) ((2 : ℝ) ^ (ℓ + 1) * |a|)

/-- Definitional unfolding of `negOverBin`. -/
theorem negOverBin_def (a : ℝ) (ℓ : ℕ) :
    negOverBin a ℓ = Ico ((2 : ℝ) ^ ℓ * |a|) ((2 : ℝ) ^ (ℓ + 1) * |a|) := by rfl

/-- Membership characterization for `negOverBin`. -/
@[simp, grind =]
theorem mem_negOverBin_iff {a x : ℝ} {ℓ : ℕ} :
    x ∈ negOverBin a ℓ ↔ (2 : ℝ) ^ ℓ * |a| ≤ x ∧ x < (2 : ℝ) ^ (ℓ + 1) * |a| := by rfl

/-- Borel measurability of `negOverBin a ℓ`. -/
theorem measurableSet_negOverBin (a : ℝ) (ℓ : ℕ) : MeasurableSet (negOverBin a ℓ) :=
  measurableSet_Ico

private lemma abs_eq_neg_of_le_neg_one {a : ℝ} (ha : a ≤ -1) : |a| = -a :=
  abs_of_neg (by linarith)

private lemma one_le_abs_of_le_neg_one {a : ℝ} (ha : a ≤ -1) : 1 ≤ |a| := by
  rw [abs_eq_neg_of_le_neg_one ha]; linarith

private lemma abs_pos_of_le_neg_one {a : ℝ} (ha : a ≤ -1) : 0 < |a| :=
  zero_lt_one.trans_le (one_le_abs_of_le_neg_one ha)

private lemma abs_sub_two_mul_of_le_neg_one {a x : ℝ} (ha : a ≤ -1) (hx : 0 ≤ x) :
    |a - 2 * x| = |a| + 2 * x := by
  rw [abs_of_nonpos (by linarith), abs_eq_neg_of_le_neg_one ha]
  ring

private lemma two_pow_sq (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
  rw [← pow_mul, mul_comm k 2]

private lemma two_pow_four_eq_mul (ν : ℕ) :
    (2 : ℝ) ^ (4 * ν) = (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (2 * ν) := by
  rw [← pow_add]; congr 1; omega

private lemma setLIntegral_epochCostENN_eq_inter_occurs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) (B : Set Ω) :
    ∫⁻ ω in B, epochCostENN T a W k ω ∂P =
      ∫⁻ ω in B ∩ epochOccurs T a W k, epochCostENN T a W k ω ∂P := by
  refine le_antisymm ?_ (lintegral_mono_set inter_subset_left)
  let E : Set Ω := epochOccurs T a W k
  have hE_amb : MeasurableSet E :=
    (isStoppingTime_epochBoundedStop hW_adp hcont T a k).measurableSpace_le _
      (measurableSet_epochOccurs_stopped hW_adp hcont T a k)
  have hsub : B ⊆ (B ∩ E) ∪ Eᶜ := fun ω hω ↦ by
    by_cases hE : ω ∈ E
    · exact Or.inl ⟨hω, hE⟩
    · exact Or.inr hE
  have hdisj : Disjoint (B ∩ E) Eᶜ := disjoint_compl_right.mono_left inter_subset_right
  have hzero : ∫⁻ ω in Eᶜ, epochCostENN T a W k ω ∂P = 0 := by
    refine setLIntegral_eq_zero hE_amb.compl fun ω hω ↦ ?_
    apply epochCostENN_eq_zero_of_ge
    change ω ∉ epochOccurs T a W k at hω
    rw [epochOccurs_def, mem_ofPred_eq, not_lt] at hω
    exact hω
  calc ∫⁻ ω in B, epochCostENN T a W k ω ∂P
      ≤ ∫⁻ ω in (B ∩ E) ∪ Eᶜ, epochCostENN T a W k ω ∂P := lintegral_mono_set hsub
    _ = (∫⁻ ω in B ∩ E, epochCostENN T a W k ω ∂P) +
          ∫⁻ ω in Eᶜ, epochCostENN T a W k ω ∂P := by
          rw [Measure.restrict_union hdisj hE_amb.compl, lintegral_add_measure]
    _ = ∫⁻ ω in B ∩ E, epochCostENN T a W k ω ∂P := by rw [hzero, add_zero]

/-- Combined expected quadratic cost bound for the Prologue (`k = 0`) and Epoch `0` (`k = 1`)
under strong negative open-loop drift `a ≤ -1`, where zero feedback gain leaves closed-loop
stabilizing drift `a = -|a|`. -/
theorem epochExpectedCostENN_zero_add_one_le_of_le_neg_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) :
    epochExpectedCostENN T a W 0 P + epochExpectedCostENN T a W 1 P ≤
      ENNReal.ofReal (6 * (1 + (T : ℝ)) / |a|) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have hsum_zero : (a + |a|) / 2 = 0 := by rw [abs_eq_neg_of_le_neg_one ha]; ring
  have hmeas (k : ℕ) :
      MeasurableSet[(isStoppingTime_epochBoundedStop hW.adapted hcont T a k).measurableSpace]
        (univ ∩ epochOccurs T a W k) := by
    rw [univ_inter]; exact measurableSet_epochOccurs_stopped hW.adapted hcont T a k
  have h0 : epochExpectedCostENN T a W 0 P ≤ ENNReal.ofReal (2 * (1 + (T : ℝ)) / |a|) := by
    rw [epochExpectedCostENN_def, ← setLIntegral_univ]
    refine (setLIntegral_epochCostENN_le_mul hW hcont T a 0 (M := 0) (m := |a|) le_rfl habs_pos
      (hmeas 0)
      (fun ω _ ↦ by rw [hsum_zero, epochGainVar_def, epochGainPath_zero])
      (fun ω _ ↦ by rw [epochGainVar_def, epochGainPath_zero])).trans_eq ?_
    rw [measure_univ, mul_one]; congr 1; simp [epochLevel_neg_one]
  have h1 : epochExpectedCostENN T a W 1 P ≤ ENNReal.ofReal (4 * (1 + (T : ℝ)) / |a|) := by
    rw [epochExpectedCostENN_def, ← setLIntegral_univ]
    refine (setLIntegral_epochCostENN_le_mul hW hcont T a 1 (M := 0) (m := |a|) le_rfl habs_pos
      (hmeas 1)
      (fun ω _ ↦ by rw [hsum_zero, epochGainVar_def, epochGainPath_one])
      (fun ω _ ↦ by rw [epochGainVar_def, epochGainPath_one])).trans_eq ?_
    rw [measure_univ, mul_one]; congr 1
    have hlev : epochLevel (((1 : ℕ) : ℤ) - 1) = 1 := by simpa using epochLevel_natCast 0
    rw [hlev]; ring
  calc epochExpectedCostENN T a W 0 P + epochExpectedCostENN T a W 1 P
      ≤ ENNReal.ofReal (2 * (1 + (T : ℝ)) / |a|) +
          ENNReal.ofReal (4 * (1 + (T : ℝ)) / |a|) := add_le_add h0 h1
    _ = ENNReal.ofReal (6 * (1 + (T : ℝ)) / |a|) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end BinsAndInitialEpochs

/-! ### 2. High-Previous-Gain Regime (`a_{ν-1} ≥ |a|`) -/

section HighPreviousGain

/-- Exact countable decomposition of the expected epoch cost over `epochGainEvent` in bin
`negOverBin a ℓ₁` across relative-overcontrol cells `ℓ₂ = ellSharp + j` (`j : ℕ`). -/
theorem setLIntegral_epochCostENN_negOverBin_eq_tsum_relOver {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) {ν : ℕ} (hν : 1 ≤ ν) (ℓ₁ : ℕ) :
    ∫⁻ ω in epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁),
        epochCostENN T a W (ν + 1) ω ∂P =
      ∑' j : ℕ, ∫⁻ ω in epochRelOverEvent T a W ν (ellSharp + j) (negOverBin a ℓ₁),
        epochCostENN T a W (ν + 1) ω ∂P := by
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have hν_idx : ν - 1 + 1 = ν := Nat.sub_add_cancel hν
  rw [setLIntegral_epochCostENN_eq_inter_occurs P hW_adp hcont T a (ν + 1)]
  have heq : epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁) ∩ epochOccurs T a W (ν + 1) =
      ⋃ j : ℕ, epochRelOverEvent T a W ν (ellSharp + j) (negOverBin a ℓ₁) := by
    ext ω
    simp only [mem_inter_iff, mem_epochGainEvent_iff, hν_idx, mem_iUnion,
      mem_epochRelOverEvent_iff]
    constructor
    · rintro ⟨⟨_, hg_bin⟩, hocc1⟩
      have hg_pos : 0 < epochGainVar a W ν ω := lt_of_lt_of_le (by positivity) hg_bin.1
      have hstep : (2 : ℝ) ^ ellSharp * epochGainVar a W ν ω ≤ epochGainVar a W (ν + 1) ω := by
        rw [← C1_def]; exact epochGainVar_succ_ge_C1_mul hcont hν hocc1
      obtain ⟨ℓ₂, hℓ₂_ge, hlo, hhi⟩ := exists_dyadic_ge hg_pos hstep
      exact ⟨ℓ₂ - ellSharp, hocc1, hg_bin, by rwa [Nat.add_sub_of_le hℓ₂_ge],
        by rwa [Nat.add_sub_of_le hℓ₂_ge]⟩
    · rintro ⟨_, hocc1, hg_bin, _, _⟩
      exact ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1, hg_bin⟩, hocc1⟩
  have hmeas (j : ℕ) :
      MeasurableSet (epochRelOverEvent T a W ν (ellSharp + j) (negOverBin a ℓ₁)) :=
    measurableSet_epochRelOverEvent hW_adp hcont T a ν (ellSharp + j)
      (measurableSet_negOverBin a ℓ₁)
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint (epochRelOverEvent T a W ν (ellSharp + i) (negOverBin a ℓ₁))
        (epochRelOverEvent T a W ν (ellSharp + j) (negOverBin a ℓ₁)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rw [mem_epochRelOverEvent_iff] at hωi hωj
    have hg_pos : 0 < epochGainVar a W ν ω := lt_of_lt_of_le (by positivity) hωi.2.1.1
    have hne : ellSharp + i ≠ ellSharp + j := fun h ↦ hij (Nat.add_left_cancel h)
    exact Set.disjoint_left.mp (pairwise_disjoint_dyadic_Ico hg_pos hne)
      ⟨hωi.2.2.1, hωi.2.2.2⟩ ⟨hωj.2.2.1, hωj.2.2.2⟩
  rw [heq, lintegral_iUnion hmeas hdisj]

private lemma relOver_negOverBin_gain_bounds {Ω : Type*} {T : ℝ≥0} {a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (ha : a ≤ -1) {ν ℓ₁ ℓ₂ : ℕ} {ω : Ω}
    (hω : ω ∈ epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)) :
    (a + (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|) / 2 ≤ epochGainVar a W (ν + 1) ω ∧
      epochGainVar a W (ν + 1) ω ≤ (2 : ℝ) ^ (ℓ₁ + ℓ₂ + 2) * |a| := by
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  rw [mem_epochRelOverEvent_iff] at hω
  obtain ⟨_, ⟨hg_lo, hg_hi⟩, hrel_lo, hrel_hi⟩ := hω
  have hlo : (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a| ≤ epochGainVar a W (ν + 1) ω :=
    calc (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|
        = (2 : ℝ) ^ ℓ₂ * ((2 : ℝ) ^ ℓ₁ * |a|) := by rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ ℓ₂ * epochGainVar a W ν ω := mul_le_mul_of_nonneg_left hg_lo (by positivity)
      _ ≤ epochGainVar a W (ν + 1) ω := hrel_lo
  have hhi : epochGainVar a W (ν + 1) ω ≤ (2 : ℝ) ^ (ℓ₁ + ℓ₂ + 2) * |a| :=
    calc epochGainVar a W (ν + 1) ω
        ≤ (2 : ℝ) ^ (ℓ₂ + 1) * epochGainVar a W ν ω := hrel_hi.le
      _ ≤ (2 : ℝ) ^ (ℓ₂ + 1) * ((2 : ℝ) ^ (ℓ₁ + 1) * |a|) :=
          mul_le_mul_of_nonneg_left hg_hi.le (by positivity)
      _ = (2 : ℝ) ^ (ℓ₁ + ℓ₂ + 2) * |a| := by
          rw [show ℓ₁ + ℓ₂ + 2 = (ℓ₂ + 1) + (ℓ₁ + 1) by omega, pow_add]; ring
  have h1 : (a + (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|) / 2 ≤ (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a| := by
    have : 0 < (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a| := by positivity
    linarith
  exact ⟨h1.trans hlo, hhi⟩

private lemma relOver_negOverBin_cost_prefactor_le (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1)
    (ν ℓ₁ ℓ₂ : ℕ) :
    2 * (1 + (T : ℝ)) * (1 + ((2 : ℝ) ^ (ℓ₁ + ℓ₂ + 2) * |a|) ^ 2) *
        (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2) / ((2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|) ≤
      128 * (1 + (T : ℝ)) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) * (2 : ℝ) ^ (2 * ν) * |a| := by
  have habs_one : 1 ≤ |a| := one_le_abs_of_le_neg_one ha
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  let m : ℝ := (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|
  have hm_pos : 0 < m := by positivity
  have hM_eq : (2 : ℝ) ^ (ℓ₁ + ℓ₂ + 2) * |a| = 4 * m := by
    dsimp only [m]; rw [pow_add]; ring
  have hm_one : 1 ≤ m := by
    dsimp only [m]
    nlinarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ₁ + ℓ₂))]
  have hM_sq : 1 + (4 * m) ^ 2 ≤ 32 * m ^ 2 := by nlinarith
  rw [hM_eq, div_le_iff₀ hm_pos]
  calc 2 * (1 + (T : ℝ)) * (1 + (4 * m) ^ 2) *
        (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2)
      ≤ 2 * (1 + (T : ℝ)) * (32 * m ^ 2) * (2 * (2 : ℝ) ^ (2 * ν)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_sq (by positivity))
          (one_add_epochLevel_succ_sq_le ν) (by positivity) (by positivity)
    _ = 128 * (1 + (T : ℝ)) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) * (2 : ℝ) ^ (2 * ν) * |a| * m := by
        dsimp only [m]; ring

/-- Integrated expected cost bound on a relative-overcontrol cell
`epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)` for `a ≤ -1`. -/
theorem setLIntegral_epochCostENN_relOver_negOverBin_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) (ν ℓ₁ ℓ₂ : ℕ) :
    ∫⁻ ω in epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁),
        epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (128 * (1 + (T : ℝ)) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) * (2 : ℝ) ^ (2 * ν) * |a|) *
        P (epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)) := by
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  let R := epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)
  have hR_inter : R ∩ epochOccurs T a W (ν + 1) = R :=
    inter_eq_self_of_subset_left (epochRelOverEvent_subset_occurs T a W ν ℓ₂ _)
  let hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hR_meas : MeasurableSet[hτ.measurableSpace] (R ∩ epochOccurs T a W (ν + 1)) := by
    rw [hR_inter]
    exact measurableSet_epochRelOverEvent_stopped hW.adapted hcont T a ν ℓ₂
      (measurableSet_negOverBin a ℓ₁)
  have h := setLIntegral_epochCostENN_le_mul hW hcont T a (ν + 1)
    (M := (2 : ℝ) ^ (ℓ₁ + ℓ₂ + 2) * |a|) (m := (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|)
    (by positivity) (by positivity) hR_meas
    (fun ω hω ↦ (relOver_negOverBin_gain_bounds ha (hR_inter ▸ hω)).1)
    (fun ω hω ↦ (relOver_negOverBin_gain_bounds ha (hR_inter ▸ hω)).2)
  exact h.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (relOver_negOverBin_cost_prefactor_le T ha ν ℓ₁ ℓ₂)) bot_le)

/-- Conditional expected cost bound on `epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)` for
`a ≤ -1`. -/
theorem cond_epochCostENN_relOver_negOverBin_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) (ν ℓ₁ ℓ₂ : ℕ) :
    ∫⁻ ω, epochCostENN T a W (ν + 1) ω
        ∂(P[|epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)]) ≤
      ENNReal.ofReal (128 * (1 + (T : ℝ)) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) * (2 : ℝ) ^ (2 * ν) * |a|) := by
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  let R := epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)
  have hR_inter : R ∩ epochOccurs T a W (ν + 1) = R :=
    inter_eq_self_of_subset_left (epochRelOverEvent_subset_occurs T a W ν ℓ₂ _)
  let hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hR_meas : MeasurableSet[hτ.measurableSpace] (R ∩ epochOccurs T a W (ν + 1)) := by
    rw [hR_inter]
    exact measurableSet_epochRelOverEvent_stopped hW.adapted hcont T a ν ℓ₂
      (measurableSet_negOverBin a ℓ₁)
  exact (cond_epochCostENN_le hW hcont T a (ν + 1)
    (M := (2 : ℝ) ^ (ℓ₁ + ℓ₂ + 2) * |a|) (m := (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|)
    (by positivity) (by positivity) hR_meas
    (fun ω hω ↦ (relOver_negOverBin_gain_bounds ha (hR_inter ▸ hω)).1)
    (fun ω hω ↦ (relOver_negOverBin_gain_bounds ha (hR_inter ▸ hω)).2)).trans
    (ENNReal.ofReal_le_ofReal (relOver_negOverBin_cost_prefactor_le T ha ν ℓ₁ ℓ₂))

/-- Tail probability bound on `epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)` when
`ellSharp < ℓ₂`, `1 ≤ ν`, and `a ≤ -1`. -/
theorem measure_epochRelOverEvent_negOverBin_le_of_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) {ν ℓ₁ ℓ₂ : ℕ} (hν : 1 ≤ ν) (hℓ₂ : ellSharp < ℓ₂) :
    P (epochRelOverEvent T a W ν ℓ₂ (negOverBin a ℓ₁)) ≤
      ENNReal.ofReal
        (129600 / ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂)) * |a| ^ 2)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  let X := negOverBin a ℓ₁
  have hX_ne : X.Nonempty := ⟨(2 : ℝ) ^ ℓ₁ * |a|, le_rfl, by
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ℓ₁]⟩
  let γ : ℝ → ℝ := fun _ ↦ (2 : ℝ) ^ (ℓ₁ + 3) * |a|
  let β : ℝ → ℝ := fun _ ↦ (2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) * |a|
  have hdiff : ∀ x ∈ X, |a - 2 * x| ≤ γ x := by
    intro x hx
    rw [mem_negOverBin_iff] at hx
    rw [abs_sub_two_mul_of_le_neg_one ha (le_trans (by positivity) hx.1)]
    have h2x : 2 * x ≤ (2 : ℝ) ^ (ℓ₁ + 2) * |a| := by
      have h1 : (2 : ℝ) ^ (ℓ₁ + 2) = 2 * (2 : ℝ) ^ (ℓ₁ + 1) := by rw [pow_succ']
      rw [h1]; linarith [hx.2]
    have h1_le : |a| ≤ (2 : ℝ) ^ (ℓ₁ + 2) * |a| := by
      nlinarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ₁ + 2))]
    dsimp only [γ]
    have hpow3 : (2 : ℝ) ^ (ℓ₁ + 3) = 2 * (2 : ℝ) ^ (ℓ₁ + 2) := by rw [pow_succ']
    rw [hpow3]; linarith
  have hratio : ∀ x ∈ X, γ x / β x < 1 / (10 * C0 * Real.log 2) := by
    intro x _
    have hle_exp : ℓ₁ + 12 ≤ ℓ₁ + ℓ₂ - 1 := by rw [ellSharp_def] at hℓ₂; omega
    have hβ_ge : 512 * γ x ≤ β x := by
      dsimp only [γ, β]
      have hpow : 512 * (2 : ℝ) ^ (ℓ₁ + 3) ≤ (2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) :=
        calc 512 * (2 : ℝ) ^ (ℓ₁ + 3)
            = (2 : ℝ) ^ (ℓ₁ + 12) := by
              rw [show ℓ₁ + 12 = 9 + (ℓ₁ + 3) by omega, pow_add]; ring
          _ ≤ (2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) := pow_le_pow_right₀ (by norm_num) hle_exp
      calc 512 * ((2 : ℝ) ^ (ℓ₁ + 3) * |a|)
          = (512 * (2 : ℝ) ^ (ℓ₁ + 3)) * |a| := by ring
        _ ≤ (2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) * |a| := mul_le_mul_of_nonneg_right hpow habs_pos.le
    have hγ_pos : 0 < γ x := by dsimp only [γ]; positivity
    have hβ_pos : 0 < β x := by dsimp only [β]; positivity
    have h40 : γ x / β x < 1 / 40 := by
      rw [div_lt_div_iff₀ hβ_pos (by norm_num)]; linarith
    exact h40.trans inv_forty_lt_betaGamma_threshold
  have hsub : epochRelOverEvent T a W ν ℓ₂ X ⊆
      (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X) ∩
        (epochOccurs T a W (ν + 1) ∩
          {ω | β (epochGainVar a W ν ω) ≤
            epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω}) := by
    intro ω hω
    rw [mem_epochRelOverEvent_iff] at hω
    obtain ⟨hocc1, hgX, hrel_lo, _⟩ := hω
    refine ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1, hgX⟩, hocc1, ?_⟩
    change (2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) * |a| ≤
      epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω
    have hℓ₂_pos : 1 ≤ ℓ₂ := by rw [ellSharp_def] at hℓ₂; omega
    have hC1_le : C1 ≤ (2 : ℝ) ^ (ℓ₂ - 1) := by
      rw [C1_def]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_split : (2 : ℝ) ^ ℓ₂ = 2 * (2 : ℝ) ^ (ℓ₂ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ₂_pos, pow_succ']
    have hg_nn : 0 ≤ epochGainVar a W ν ω := le_trans (by positivity) hgX.1
    calc (2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) * |a|
        = (2 : ℝ) ^ (ℓ₂ - 1) * ((2 : ℝ) ^ ℓ₁ * |a|) := by
          rw [show ℓ₁ + ℓ₂ - 1 = (ℓ₂ - 1) + ℓ₁ by omega, pow_add]; ring
      _ ≤ (2 : ℝ) ^ (ℓ₂ - 1) * epochGainVar a W ν ω :=
          mul_le_mul_of_nonneg_left hgX.1 (by positivity)
      _ ≤ ((2 : ℝ) ^ ℓ₂ - C1) * epochGainVar a W ν ω :=
          mul_le_mul_of_nonneg_right (by linarith) hg_nn
      _ ≤ epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω := by linarith
  have hbg := measure_inter_epochGainVar_sub_ge_le hW hcont T a hν
    (measurableSet_negOverBin a ℓ₁) γ β measurable_const
    (fun _ _ ↦ by dsimp only [γ]; positivity)
    (fun _ _ ↦ by dsimp only [β]; positivity) hdiff hratio
  have hsInf : sInf (β '' X) = (2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) * |a| := by
    rw [hX_ne.image_const, csInf_singleton]
  have h1 := (measure_mono hsub).trans (hbg.trans
    (mul_le_of_le_one_right bot_le (prob_le_one (μ := P))))
  rw [hsInf] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hℓ₂_pos : 1 ≤ ℓ₂ := by rw [ellSharp_def] at hℓ₂; omega
  have harg : -(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * ((2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) * |a|) =
      -(1 / 180 : ℝ) * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|) := by
    have hp : (2 : ℝ) ^ (ℓ₁ + ℓ₂) = 2 * (2 : ℝ) ^ (ℓ₁ + ℓ₂ - 1) := by
      conv_lhs => rw [show ℓ₁ + ℓ₂ = (ℓ₁ + ℓ₂ - 1) + 1 by omega, pow_succ']
    rw [hp]; ring
  rw [harg]
  have hexp := exp_neg_mul_le_div_sq (by norm_num : (0 : ℝ) < 1 / 180)
    (by positivity : 0 < (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|)
  calc 2 * Real.exp (-(1 / 180 : ℝ) * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|))
      ≤ 2 * (2 / ((1 / 180 : ℝ) ^ 2 *
          ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (ℓ₁ + ℓ₂) * |a|) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = 129600 / ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * (ℓ₁ + ℓ₂)) * |a| ^ 2) := by
        rw [mul_pow, mul_pow, two_pow_sq (2 * ν), two_pow_sq (ℓ₁ + ℓ₂),
          show 2 * (2 * ν) = 4 * ν by omega]
        ring

/-- Tail probability bound on the minimal relative-overcontrol cell
`epochRelOverEvent T a W ν ellSharp (negOverBin a ℓ₁)` for `1 ≤ ν` and `a ≤ -1`. -/
theorem measure_epochRelOverEvent_ellSharp_negOverBin_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) {ν ℓ₁ : ℕ} (hν : 1 ≤ ν) :
    P (epochRelOverEvent T a W ν ellSharp (negOverBin a ℓ₁)) ≤
      ENNReal.ofReal
        (192000 * (1 + 10 * (T : ℝ)) /
          ((2 : ℝ) ^ (6 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have habs_one : 1 ≤ |a| := one_le_abs_of_le_neg_one ha
  have habs_eq : |a| = -a := abs_eq_neg_of_le_neg_one ha
  let X := negOverBin a ℓ₁
  let m' : ℝ := (2 : ℝ) ^ (ℓ₁ + 1) * |a|
  let M' : ℝ := (2 : ℝ) ^ (ℓ₁ + 3) * |a|
  have hm'_pos : 0 < m' := by positivity
  have hM'_one : 1 ≤ M' := by
    dsimp only [M']
    nlinarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ₁ + 3))]
  have hX_bdd : ∀ x ∈ X, m' < 2 * x - a ∧ 2 * x - a < M' := by
    intro x hx
    rw [mem_negOverBin_iff] at hx
    have hlo : m' < 2 * x - a := by
      dsimp only [m']; rw [pow_succ']; linarith [hx.1, habs_eq]
    have hhi : 2 * x - a < M' := by
      dsimp only [M']
      have hp2 : (2 : ℝ) ^ (ℓ₁ + 2) = 2 * (2 : ℝ) ^ (ℓ₁ + 1) := by rw [pow_succ']
      have hp3 : (2 : ℝ) ^ (ℓ₁ + 3) = 2 * (2 : ℝ) ^ (ℓ₁ + 2) := by rw [pow_succ']
      have h1 : |a| ≤ (2 : ℝ) ^ (ℓ₁ + 2) * |a| := by
        nlinarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ₁ + 2))]
      rw [hp2] at h1
      rw [hp3, hp2]; linarith [hx.2, habs_eq, h1]
    exact ⟨hlo, hhi⟩
  have hsub : epochRelOverEvent T a W ν ellSharp X ⊆
      (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X) ∩ epochOccurs T a W (ν + 1) := by
    intro ω hω
    rw [mem_epochRelOverEvent_iff] at hω
    exact ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hω.1, hω.2.1⟩, hω.1⟩
  have hnd := measure_inter_epochOccurs_of_neg_drift_le_of_one_le hW hcont T a hν hm'_pos hM'_one
    (measurableSet_negOverBin a ℓ₁) hX_bdd
  have h1 := (measure_mono hsub).trans (hnd.trans
    (mul_le_of_le_one_right bot_le (prob_le_one (μ := P))))
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp := exp_neg_mul_le_div_cube (by norm_num : (0 : ℝ) < 1 / 20)
    (by positivity : 0 < (2 : ℝ) ^ (2 * ν) * m')
  have hM'_eq : M' = 4 * m' := by
    dsimp only [M', m']; rw [show ℓ₁ + 3 = 2 + (ℓ₁ + 1) by omega, pow_add]; ring
  have hm'_eq : m' = 2 * (2 : ℝ) ^ ℓ₁ * |a| := by
    dsimp only [m']; rw [pow_succ']
  calc 4 * (1 + 10 * (T : ℝ)) * M' *
        Real.exp (-(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * m')
      ≤ 4 * (1 + 10 * (T : ℝ)) * M' *
          (6 / ((1 / 20 : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * ν) * m') ^ 3)) := by
        rw [mul_assoc (-(1 / 20 : ℝ))]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 192000 * (1 + 10 * (T : ℝ)) /
          ((2 : ℝ) ^ (6 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2) := by
        have hp_nu : ((2 : ℝ) ^ (2 * ν)) ^ 3 = (2 : ℝ) ^ (6 * ν) := by
          rw [← pow_mul]; congr 1; omega
        rw [hM'_eq, mul_pow ((2 : ℝ) ^ (2 * ν)) m', hp_nu]
        have hm'_ne : m' ≠ 0 := hm'_pos.ne'
        have heq1 : 4 * (1 + 10 * (T : ℝ)) * (4 * m') *
              (6 / ((1 / 20 : ℝ) ^ 3 * ((2 : ℝ) ^ (6 * ν) * m' ^ 3))) =
            768000 * (1 + 10 * (T : ℝ)) / ((2 : ℝ) ^ (6 * ν) * m' ^ 2) := by
          field_simp [hm'_ne]; ring
        rw [heq1, hm'_eq, mul_pow, mul_pow, two_pow_sq ℓ₁]
        ring

private def highGainBinConst (T : ℝ≥0) : ℝ :=
  128 * (1 + (T : ℝ)) * (2 : ℝ) ^ ellSharp * (192000 * (1 + 10 * (T : ℝ))) +
    2 * (128 * (1 + (T : ℝ)) * 129600)

private lemma highGainBinConst_pos (T : ℝ≥0) : 0 < highGainBinConst T := by
  dsimp only [highGainBinConst]; positivity

private lemma setLIntegral_epochCostENN_negOverBin_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) {ν : ℕ} (hν : 1 ≤ ν) (ℓ₁ : ℕ) :
    ∫⁻ ω in epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁),
        epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal
        ((highGainBinConst T / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁) := by
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have habs_ne : |a| ≠ 0 := habs_pos.ne'
  rw [setLIntegral_epochCostENN_negOverBin_eq_tsum_relOver P hW.adapted hcont T ha hν ℓ₁,
    tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ∫⁻ ω in epochRelOverEvent T a W ν (ellSharp + 0) (negOverBin a ℓ₁),
      epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal
        ((128 * (1 + (T : ℝ)) * (2 : ℝ) ^ ellSharp * (192000 * (1 + 10 * (T : ℝ))) /
          ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁) := by
    rw [Nat.add_zero]
    have hc := setLIntegral_epochCostENN_relOver_negOverBin_le hW hcont T ha ν ℓ₁ ellSharp
    have hp := measure_epochRelOverEvent_ellSharp_negOverBin_le hW hcont T ha (ℓ₁ := ℓ₁) hν
    refine (hc.trans (mul_le_mul_of_nonneg_left hp bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden_le : (2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2 ≤
        (2 : ℝ) ^ (6 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
        (sq_nonneg |a|)
    calc 128 * (1 + (T : ℝ)) * (2 : ℝ) ^ (ℓ₁ + ellSharp) * (2 : ℝ) ^ (2 * ν) * |a| *
          (192000 * (1 + 10 * (T : ℝ)) /
            ((2 : ℝ) ^ (6 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2))
        ≤ 128 * (1 + (T : ℝ)) * (2 : ℝ) ^ (ℓ₁ + ellSharp) * (2 : ℝ) ^ (2 * ν) * |a| *
            (192000 * (1 + 10 * (T : ℝ)) /
              ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le) (by positivity)
      _ = (128 * (1 + (T : ℝ)) * (2 : ℝ) ^ ellSharp * (192000 * (1 + 10 * (T : ℝ))) /
            ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁ := by
          have hp2l : (2 : ℝ) ^ (2 * ℓ₁) = (2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ ℓ₁ := by
            rw [← pow_add]; congr 1; omega
          rw [pow_add, two_pow_four_eq_mul ν, hp2l]
          have h2nu_ne : (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
          have h2l_ne : (2 : ℝ) ^ ℓ₁ ≠ 0 := by positivity
          field_simp [habs_ne, h2nu_ne, h2l_ne]
  have hsucc (j : ℕ) :
      ∫⁻ ω in epochRelOverEvent T a W ν (ellSharp + (j + 1)) (negOverBin a ℓ₁),
        epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal
        (((128 * (1 + (T : ℝ)) * 129600 / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁) /
          (2 : ℝ) ^ (j + (ellSharp + 1))) := by
    have hc := setLIntegral_epochCostENN_relOver_negOverBin_le hW hcont T ha ν ℓ₁
      (ellSharp + (j + 1))
    have hp := measure_epochRelOverEvent_negOverBin_le_of_gt hW hcont T ha
      (ℓ₁ := ℓ₁) (ℓ₂ := ellSharp + (j + 1)) hν (by omega)
    refine (hc.trans (mul_le_mul_of_nonneg_left hp bot_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hL_eq : ℓ₁ + (ellSharp + (j + 1)) = ℓ₁ + (j + (ellSharp + 1)) := by omega
    have hp2L : (2 : ℝ) ^ (2 * (ℓ₁ + (j + (ellSharp + 1)))) =
        (2 : ℝ) ^ (ℓ₁ + (j + (ellSharp + 1))) * (2 : ℝ) ^ (ℓ₁ + (j + (ellSharp + 1))) := by
      rw [← pow_add]; congr 1; omega
    rw [hL_eq, two_pow_four_eq_mul ν, hp2L, pow_add (2 : ℝ) ℓ₁ (j + (ellSharp + 1))]
    have h2nu_ne : (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
    have h2l_ne : (2 : ℝ) ^ ℓ₁ ≠ 0 := by positivity
    have h2j_ne : (2 : ℝ) ^ (j + (ellSharp + 1)) ≠ 0 := by positivity
    field_simp [habs_ne, h2nu_ne, h2l_ne, h2j_ne]
  have htail : ∑' j : ℕ,
      ∫⁻ ω in epochRelOverEvent T a W ν (ellSharp + (j + 1)) (negOverBin a ℓ₁),
        epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal
        ((2 * (128 * (1 + (T : ℝ)) * 129600) / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁) := by
    refine (tsum_le_tsum hsucc).trans ?_
    rw [tsum_ofReal_div_pow_two_shift]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_one : (1 : ℝ) ≤ (2 : ℝ) ^ (ellSharp + 1) := one_le_pow₀ (by norm_num)
    calc 2 * ((128 * (1 + (T : ℝ)) * 129600 / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁) /
          (2 : ℝ) ^ (ellSharp + 1)
        ≤ 2 * ((128 * (1 + (T : ℝ)) * 129600 / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hpow_one
      _ = (2 * (128 * (1 + (T : ℝ)) * 129600) / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁ := by
          ring
  refine (add_le_add h0 htail).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; dsimp only [highGainBinConst]; ring

/-- Summed conditional-expectation product bound across all dyadic bins `negOverBin a ℓ₁` for
`2 ≤ ν` and `a ≤ -1`. -/
theorem tsum_cond_mul_epochCostENN_negOverBin_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, a ≤ -1 → ∀ {ν : ℕ}, 2 ≤ ν →
        ∑' ℓ₁ : ℕ,
          (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁)])) *
            P (epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁)) ≤
          ENNReal.ofReal (C / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
  refine ⟨2 * highGainBinConst T, by positivity [highGainBinConst_pos T], ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hν1 : 1 ≤ ν := by omega
  have hterm (ℓ₁ : ℕ) :
      (∫⁻ ω, epochCostENN T a W (ν + 1) ω
        ∂(P[|epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁)])) *
        P (epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁)) ≤
      ENNReal.ofReal ((highGainBinConst T / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁) := by
    rw [lintegral_cond_mul_eq_setLIntegral]
    exact setLIntegral_epochCostENN_negOverBin_le hW hcont T ha hν1 ℓ₁
  refine (tsum_le_tsum hterm).trans_eq ?_
  rw [tsum_ofReal_div_pow_two]; congr 1; ring

/-- Expected epoch-`ν` cost bound on the high-previous-gain event
`epochGainEvent T a W (ν - 1) (Ici |a|)` for `2 ≤ ν` and `a ≤ -1`, with constant `C > 0`
depending only on `T`. -/
theorem setLIntegral_epochCostENN_prev_ge_abs_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, a ≤ -1 → ∀ {ν : ℕ}, 2 ≤ ν →
        ∫⁻ ω in epochGainEvent T a W (ν - 1) (Ici |a|),
          epochCostENN T a W (ν + 1) ω ∂P ≤
          ENNReal.ofReal (C / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
  refine ⟨2 * highGainBinConst T, by positivity [highGainBinConst_pos T], ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have hν1 : 1 ≤ ν := by omega
  have hν_idx : ν - 1 + 1 = ν := Nat.sub_add_cancel hν1
  have hcov : epochGainEvent T a W (ν - 1) (Ici |a|) ⊆
      ⋃ ℓ₁ : ℕ, epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁) := by
    intro ω hω
    rw [mem_epochGainEvent_iff, hν_idx] at hω
    have hge : (2 : ℝ) ^ 0 * |a| ≤ epochGainVar a W ν ω := by simpa using hω.2
    obtain ⟨ℓ₁, _, hlo, hhi⟩ := exists_dyadic_ge habs_pos hge
    exact mem_iUnion.mpr ⟨ℓ₁, by rw [mem_epochGainEvent_iff, hν_idx]; exact ⟨hω.1, hlo, hhi⟩⟩
  calc ∫⁻ ω in epochGainEvent T a W (ν - 1) (Ici |a|), epochCostENN T a W (ν + 1) ω ∂P
      ≤ ∫⁻ ω in ⋃ ℓ₁ : ℕ, epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁),
          epochCostENN T a W (ν + 1) ω ∂P := lintegral_mono_set hcov
    _ ≤ ∑' ℓ₁ : ℕ, ∫⁻ ω in epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁),
          epochCostENN T a W (ν + 1) ω ∂P := lintegral_iUnion_le _ _
    _ ≤ ∑' ℓ₁ : ℕ,
          ENNReal.ofReal ((highGainBinConst T / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁) :=
        tsum_le_tsum fun ℓ₁ ↦ setLIntegral_epochCostENN_negOverBin_le hW hcont T ha hν1 ℓ₁
    _ = ENNReal.ofReal ((2 * highGainBinConst T) / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
        rw [tsum_ofReal_div_pow_two]; congr 1; ring

/-- Conditional-product corollary of `setLIntegral_epochCostENN_prev_ge_abs_le`. -/
theorem cond_mul_epochCostENN_prev_ge_abs_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, a ≤ -1 → ∀ {ν : ℕ}, 2 ≤ ν →
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
          ∂(P[|epochGainEvent T a W (ν - 1) (Ici |a|)])) *
          P (epochGainEvent T a W (ν - 1) (Ici |a|)) ≤
          ENNReal.ofReal (C / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
  obtain ⟨C, hC_pos, hC⟩ := setLIntegral_epochCostENN_prev_ge_abs_le T
  refine ⟨C, hC_pos, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [lintegral_cond_mul_eq_setLIntegral]
  exact hC hW hcont ha hν

end HighPreviousGain

/-! ### 3. Low-Previous-Gain Regime (`a_{ν-1} < |a|`) -/

section LowPreviousGain

private def lowPrevBinEvent {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν ℓ₁ : ℕ) :
    Set Ω :=
  epochGainEvent T a W ν (negOverBin a ℓ₁) ∩ epochGainVar a W ν ⁻¹' Iio |a|

private lemma lowPrevBin_cost_prefactor_le (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) (ν ℓ₁ : ℕ) :
    2 * (1 + (T : ℝ)) * (1 + ((2 : ℝ) ^ (ℓ₁ + 1) * |a|) ^ 2) *
        (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2) / ((2 : ℝ) ^ (ℓ₁ + 1) * |a|) ≤
      16 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ * |a| := by
  have habs_one : 1 ≤ |a| := one_le_abs_of_le_neg_one ha
  let m : ℝ := (2 : ℝ) ^ (ℓ₁ + 1) * |a|
  have hm_pos : 0 < m := by positivity
  have hm_one : 1 ≤ m := by
    dsimp only [m]
    nlinarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ₁ + 1))]
  have hM_sq : 1 + m ^ 2 ≤ 2 * m ^ 2 := by nlinarith
  rw [div_le_iff₀ hm_pos]
  calc 2 * (1 + (T : ℝ)) * (1 + m ^ 2) * (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2)
      ≤ 2 * (1 + (T : ℝ)) * (2 * m ^ 2) * (2 * (2 : ℝ) ^ (2 * ν)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_sq (by positivity))
          (one_add_epochLevel_succ_sq_le ν) (by positivity) (by positivity)
    _ = 16 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ * |a| * m := by
        dsimp only [m]; rw [pow_succ']; ring

/-- Conditional expected cost bound on the event where epoch `ν` occurs with
`a_ν ∈ negOverBin a ℓ₁` and `a_{ν-1} < |a|` for `a ≤ -1`. -/
theorem cond_epochCostENN_negOverBin_inter_prev_lt_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) (ν ℓ₁ : ℕ) :
    let B := epochGainEvent T a W ν (negOverBin a ℓ₁) ∩ epochGainVar a W ν ⁻¹' Iio |a|
    ∫⁻ ω, epochCostENN T a W (ν + 1) ω ∂(P[|B]) ≤
      ENNReal.ofReal (16 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ * |a|) := by
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have habs_eq : |a| = -a := abs_eq_neg_of_le_neg_one ha
  intro B
  have hB_eq : B ∩ epochOccurs T a W (ν + 1) =
      epochOccurs T a W (ν + 1) ∩ epochGainVar a W (ν + 1) ⁻¹' negOverBin a ℓ₁ ∩
        epochGainVar a W ν ⁻¹' Iio |a| := by
    ext ω; simp only [B, epochGainEvent_def, mem_inter_iff]; tauto
  let hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hB_meas : MeasurableSet[hτ.measurableSpace] (B ∩ epochOccurs T a W (ν + 1)) := by
    rw [hB_eq]
    exact measurableSet_epochOccurs_inter_gain_inter_prev_stopped hW.adapted hcont T a ν
      (measurableSet_negOverBin a ℓ₁) measurableSet_Iio
  refine (cond_epochCostENN_le hW hcont T a (ν + 1)
    (M := (2 : ℝ) ^ (ℓ₁ + 1) * |a|) (m := (2 : ℝ) ^ (ℓ₁ + 1) * |a|)
    (by positivity) (by positivity) hB_meas (fun ω hω ↦ ?_) (fun ω hω ↦ ?_)).trans
    (ENNReal.ofReal_le_ofReal (lowPrevBin_cost_prefactor_le T ha ν ℓ₁))
  · rw [hB_eq] at hω
    have hg_lo : (2 : ℝ) ^ ℓ₁ * |a| ≤ epochGainVar a W (ν + 1) ω := hω.1.2.1
    have hpow : (2 : ℝ) ^ (ℓ₁ + 1) * |a| = 2 * ((2 : ℝ) ^ ℓ₁ * |a|) := by rw [pow_succ']; ring
    linarith [habs_eq]
  · rw [hB_eq] at hω
    exact hω.1.2.2.le

private lemma setLIntegral_lowPrevBinEvent_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) (ν ℓ₁ : ℕ) :
    ∫⁻ ω in lowPrevBinEvent T a W ν ℓ₁, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (16 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ * |a|) *
        P (lowPrevBinEvent T a W ν ℓ₁) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [lowPrevBinEvent, ← lintegral_cond_mul_eq_setLIntegral]
  exact mul_le_mul_of_nonneg_right
    (cond_epochCostENN_negOverBin_inter_prev_lt_abs_le hW hcont T ha ν ℓ₁) bot_le

/-- Tail probability bound on `{a_ν ∈ negOverBin a ℓ₁} ∩ {a_{ν-1} < |a|}` when `ellSharp < ℓ₁`,
`1 ≤ ν`, and `a ≤ -1`. -/
theorem measure_negOverBin_inter_prev_lt_abs_le_of_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) {ν ℓ₁ : ℕ} (hν : 1 ≤ ν) (hℓ₁ : ellSharp < ℓ₁) :
    P (epochGainEvent T a W ν (negOverBin a ℓ₁) ∩ epochGainVar a W ν ⁻¹' Iio |a|) ≤
      ENNReal.ofReal (129600 / ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  let X₀ : Set ℝ := Ico 0 |a|
  have hX₀_ne : X₀.Nonempty := ⟨0, le_rfl, habs_pos⟩
  let γ : ℝ → ℝ := fun _ ↦ 3 * |a|
  let β : ℝ → ℝ := fun _ ↦ (2 : ℝ) ^ (ℓ₁ - 1) * |a|
  have hdiff : ∀ x ∈ X₀, |a - 2 * x| ≤ γ x := by
    intro x hx
    rw [mem_Ico] at hx
    rw [abs_sub_two_mul_of_le_neg_one ha hx.1]
    dsimp only [γ]; linarith [hx.2]
  have hratio : ∀ x ∈ X₀, γ x / β x < 1 / (10 * C0 * Real.log 2) := by
    intro x _
    have hle_exp : 12 ≤ ℓ₁ - 1 := by rw [ellSharp_def] at hℓ₁; omega
    have hpow : (4096 : ℝ) ≤ (2 : ℝ) ^ (ℓ₁ - 1) :=
      calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
        _ ≤ (2 : ℝ) ^ (ℓ₁ - 1) := pow_le_pow_right₀ (by norm_num) hle_exp
    have hβ_pos : 0 < β x := by dsimp only [β]; positivity
    have h40 : γ x / β x < 1 / 40 := by
      rw [div_lt_div_iff₀ hβ_pos (by norm_num)]; dsimp only [γ, β]; nlinarith
    exact h40.trans inv_forty_lt_betaGamma_threshold
  have hsub : epochGainEvent T a W ν (negOverBin a ℓ₁) ∩ epochGainVar a W ν ⁻¹' Iio |a| ⊆
      (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X₀) ∩
        (epochOccurs T a W (ν + 1) ∩
          {ω | β (epochGainVar a W ν ω) ≤
            epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω}) := by
    intro ω hω
    obtain ⟨hge_ev, hg_lt⟩ := hω
    rw [mem_epochGainEvent_iff] at hge_ev
    obtain ⟨hocc1, hg_bin⟩ := hge_ev
    have hg_nn : 0 ≤ epochGainVar a W ν ω := epochGainVar_nonneg a hcont ν ω
    refine ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1, hg_nn, hg_lt⟩, hocc1, ?_⟩
    change (2 : ℝ) ^ (ℓ₁ - 1) * |a| ≤ epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω
    have hℓ₁_pos : 1 ≤ ℓ₁ := by rw [ellSharp_def] at hℓ₁; omega
    have hC1_le : C1 ≤ (2 : ℝ) ^ (ℓ₁ - 1) := by
      rw [C1_def]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hC1_mul : C1 * epochGainVar a W ν ω ≤ (2 : ℝ) ^ (ℓ₁ - 1) * |a| :=
      calc C1 * epochGainVar a W ν ω
          ≤ C1 * |a| := mul_le_mul_of_nonneg_left (le_of_lt hg_lt) C1_pos.le
        _ ≤ (2 : ℝ) ^ (ℓ₁ - 1) * |a| := mul_le_mul_of_nonneg_right hC1_le habs_pos.le
    have hpow_split : (2 : ℝ) ^ ℓ₁ * |a| = 2 * ((2 : ℝ) ^ (ℓ₁ - 1) * |a|) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ₁_pos, pow_succ']
      ring
    linarith [hg_bin.1]
  have hbg := measure_inter_epochGainVar_sub_ge_le hW hcont T a hν measurableSet_Ico γ β
    measurable_const (fun _ _ ↦ by dsimp only [γ]; positivity)
    (fun _ _ ↦ by dsimp only [β]; positivity) hdiff hratio
  have hsInf : sInf (β '' X₀) = (2 : ℝ) ^ (ℓ₁ - 1) * |a| := by
    rw [hX₀_ne.image_const, csInf_singleton]
  have h1 := (measure_mono hsub).trans (hbg.trans
    (mul_le_of_le_one_right bot_le (prob_le_one (μ := P))))
  rw [hsInf] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hℓ₁_pos : 1 ≤ ℓ₁ := by rw [ellSharp_def] at hℓ₁; omega
  have harg : -(1 / 90 : ℝ) * (2 : ℝ) ^ (2 * ν) * ((2 : ℝ) ^ (ℓ₁ - 1) * |a|) =
      -(1 / 180 : ℝ) * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ * |a|) := by
    have hp : (2 : ℝ) ^ ℓ₁ = 2 * (2 : ℝ) ^ (ℓ₁ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ₁_pos, pow_succ']
    rw [hp]; ring
  rw [harg]
  have hexp := exp_neg_mul_le_div_sq (by norm_num : (0 : ℝ) < 1 / 180)
    (by positivity : 0 < (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ * |a|)
  calc 2 * Real.exp (-(1 / 180 : ℝ) * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ * |a|))
      ≤ 2 * (2 / ((1 / 180 : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ ℓ₁ * |a|) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = 129600 / ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2) := by
        rw [mul_pow, mul_pow, two_pow_sq (2 * ν), two_pow_sq ℓ₁,
          show 2 * (2 * ν) = 4 * ν by omega]
        ring

/-- Epoch-`ν` occurrence probability bound when `a_{ν-1} < |a|`, `1 ≤ ν`, and `a ≤ -1`. -/
theorem measure_prev_lt_abs_inter_epochOccurs_succ_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) {ν : ℕ} (hν : 1 ≤ ν) :
    P ((epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|) ∩ epochOccurs T a W (ν + 1)) ≤
      ENNReal.ofReal (6144000 * (1 + 10 * (T : ℝ)) / ((2 : ℝ) ^ (6 * ν) * |a| ^ 2)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have habs_one : 1 ≤ |a| := one_le_abs_of_le_neg_one ha
  have habs_eq : |a| = -a := abs_eq_neg_of_le_neg_one ha
  have hsub : (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|) ∩
        epochOccurs T a W (ν + 1) ⊆
      (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Ico 0 |a|) ∩ epochOccurs T a W (ν + 1) :=
    fun ω ⟨⟨hocc, hlt⟩, hocc1⟩ ↦ ⟨⟨hocc, epochGainVar_nonneg a hcont ν ω, hlt⟩, hocc1⟩
  have hX_bdd : ∀ x ∈ Ico (0 : ℝ) |a|, |a| / 2 < 2 * x - a ∧ 2 * x - a < 4 * |a| := by
    intro x hx
    rw [mem_Ico] at hx
    exact ⟨by linarith [hx.1, habs_eq], by linarith [hx.2, habs_eq]⟩
  have hnd := measure_inter_epochOccurs_of_neg_drift_le_of_one_le hW hcont T a hν
    (m := |a| / 2) (M := 4 * |a|) (by positivity) (by linarith) measurableSet_Ico hX_bdd
  have h1 := (measure_mono hsub).trans (hnd.trans
    (mul_le_of_le_one_right bot_le (prob_le_one (μ := P))))
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have harg : -(1 / 20 : ℝ) * (2 : ℝ) ^ (2 * ν) * (|a| / 2) =
      -(1 / 40 : ℝ) * ((2 : ℝ) ^ (2 * ν) * |a|) := by ring
  rw [harg]
  have hexp := exp_neg_mul_le_div_cube (by norm_num : (0 : ℝ) < 1 / 40)
    (by positivity : 0 < (2 : ℝ) ^ (2 * ν) * |a|)
  calc 4 * (1 + 10 * (T : ℝ)) * (4 * |a|) *
        Real.exp (-(1 / 40 : ℝ) * ((2 : ℝ) ^ (2 * ν) * |a|))
      ≤ 4 * (1 + 10 * (T : ℝ)) * (4 * |a|) *
          (6 / ((1 / 40 : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * ν) * |a|) ^ 3)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 6144000 * (1 + 10 * (T : ℝ)) / ((2 : ℝ) ^ (6 * ν) * |a| ^ 2) := by
        have hp_nu : ((2 : ℝ) ^ (2 * ν)) ^ 3 = (2 : ℝ) ^ (6 * ν) := by
          rw [← pow_mul]; congr 1; omega
        rw [mul_pow, hp_nu]
        have habs_ne : |a| ≠ 0 := habs_pos.ne'
        field_simp [habs_ne]; ring

private def lowGainConst (T : ℝ≥0) : ℝ :=
  8 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * (ellSharp + 1)) * (6144000 * (1 + 10 * (T : ℝ))) +
    2 * (16 * (1 + (T : ℝ)) * 129600)

private lemma lowGainConst_pos (T : ℝ≥0) : 0 < lowGainConst T := by
  dsimp only [lowGainConst]; positivity

/-- Expected epoch-`ν` cost bound on the low-previous-gain event
`epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|` for `1 ≤ ν` and `a ≤ -1`, with constant
`C > 0` depending only on `T`. -/
theorem setLIntegral_epochCostENN_prev_lt_abs_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, a ≤ -1 → ∀ {ν : ℕ}, 1 ≤ ν →
        ∫⁻ ω in epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|,
          epochCostENN T a W (ν + 1) ω ∂P ≤
          ENNReal.ofReal (C / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
  refine ⟨lowGainConst T, lowGainConst_pos T, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have habs_one : 1 ≤ |a| := one_le_abs_of_le_neg_one ha
  have habs_ne : |a| ≠ 0 := habs_pos.ne'
  have hsum_zero : (a + |a|) / 2 = 0 := by rw [abs_eq_neg_of_le_neg_one ha]; ring
  let L := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|
  let pieceA : Set Ω :=
    epochOccurs T a W (ν + 1) ∩
      epochGainVar a W (ν + 1) ⁻¹' Iio ((2 : ℝ) ^ (ellSharp + 1) * |a|) ∩
      epochGainVar a W ν ⁻¹' Iio |a|
  have hcov : L ∩ epochOccurs T a W (ν + 1) ⊆
      pieceA ∪ ⋃ j : ℕ, lowPrevBinEvent T a W ν (j + (ellSharp + 1)) := by
    rintro ω ⟨⟨_, hg_lt⟩, hocc1⟩
    by_cases hlt : epochGainVar a W (ν + 1) ω < (2 : ℝ) ^ (ellSharp + 1) * |a|
    · exact Or.inl ⟨⟨hocc1, hlt⟩, hg_lt⟩
    · obtain ⟨ℓ₁, hge, hlo, hhi⟩ := exists_dyadic_ge habs_pos (not_lt.mp hlt)
      refine Or.inr (mem_iUnion.mpr ⟨ℓ₁ - (ellSharp + 1), ?_⟩)
      rw [Nat.sub_add_cancel hge, lowPrevBinEvent, mem_inter_iff, mem_epochGainEvent_iff]
      exact ⟨⟨hocc1, hlo, hhi⟩, hg_lt⟩
  have hA_inter : pieceA ∩ epochOccurs T a W (ν + 1) = pieceA :=
    inter_eq_self_of_subset_left fun _ hω ↦ hω.1.1
  let hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hA_meas : MeasurableSet[hτ.measurableSpace] (pieceA ∩ epochOccurs T a W (ν + 1)) := by
    rw [hA_inter]
    exact measurableSet_epochOccurs_inter_gain_inter_prev_stopped hW.adapted hcont T a ν
      measurableSet_Iio measurableSet_Iio
  have hA_cost : ∫⁻ ω in pieceA, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal
        ((8 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * (ellSharp + 1)) *
          (6144000 * (1 + 10 * (T : ℝ)))) / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
    have hc := setLIntegral_epochCostENN_le_mul hW hcont T a (ν + 1)
      (M := (2 : ℝ) ^ (ellSharp + 1) * |a|) (m := |a|) (by positivity) habs_pos hA_meas
      (fun ω _ ↦ by rw [hsum_zero]; exact epochGainVar_nonneg a hcont (ν + 1) ω)
      (fun ω hω ↦ le_of_lt (hA_inter ▸ hω).1.2)
    have hA_sub_L : pieceA ⊆ L ∩ epochOccurs T a W (ν + 1) :=
      fun _ hω ↦ ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hω.1.1, hω.2⟩, hω.1.1⟩
    have hp := (measure_mono hA_sub_L).trans
      (measure_prev_lt_abs_inter_epochOccurs_succ_le hW hcont T ha hν)
    refine (hc.trans (mul_le_mul_of_nonneg_left hp bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    let M₀ : ℝ := (2 : ℝ) ^ (ellSharp + 1) * |a|
    have hM₀_one : 1 ≤ M₀ := by
      dsimp only [M₀]
      nlinarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ (ellSharp + 1))]
    have hM₀_sq : 1 + M₀ ^ 2 ≤ 2 * M₀ ^ 2 := by nlinarith
    have hpref : 2 * (1 + (T : ℝ)) * (1 + M₀ ^ 2) *
          (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2) / |a| ≤
        8 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * (ellSharp + 1)) * (2 : ℝ) ^ (2 * ν) * |a| := by
      rw [div_le_iff₀ habs_pos]
      calc 2 * (1 + (T : ℝ)) * (1 + M₀ ^ 2) * (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2)
          ≤ 2 * (1 + (T : ℝ)) * (2 * M₀ ^ 2) * (2 * (2 : ℝ) ^ (2 * ν)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM₀_sq (by positivity))
              (one_add_epochLevel_succ_sq_le ν) (by positivity) (by positivity)
        _ = 8 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * (ellSharp + 1)) * (2 : ℝ) ^ (2 * ν) *
              |a| * |a| := by
            dsimp only [M₀]; rw [mul_pow, two_pow_sq (ellSharp + 1)]; ring
    have hden_le : (2 : ℝ) ^ (4 * ν) * |a| ^ 2 ≤ (2 : ℝ) ^ (6 * ν) * |a| ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg |a|)
    calc (2 * (1 + (T : ℝ)) * (1 + M₀ ^ 2) *
          (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2) / |a|) *
          (6144000 * (1 + 10 * (T : ℝ)) / ((2 : ℝ) ^ (6 * ν) * |a| ^ 2))
        ≤ (8 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * (ellSharp + 1)) * (2 : ℝ) ^ (2 * ν) * |a|) *
            (6144000 * (1 + 10 * (T : ℝ)) / ((2 : ℝ) ^ (4 * ν) * |a| ^ 2)) :=
          mul_le_mul hpref
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
            (by positivity) (by positivity)
      _ = (8 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * (ellSharp + 1)) *
            (6144000 * (1 + 10 * (T : ℝ)))) / ((2 : ℝ) ^ (2 * ν) * |a|) := by
          rw [two_pow_four_eq_mul ν]
          have h2nu_ne : (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
          field_simp [habs_ne, h2nu_ne]
  have hB_cell (j : ℕ) :
      ∫⁻ ω in lowPrevBinEvent T a W ν (j + (ellSharp + 1)), epochCostENN T a W (ν + 1) ω ∂P ≤
        ENNReal.ofReal
          ((16 * (1 + (T : ℝ)) * 129600 / ((2 : ℝ) ^ (2 * ν) * |a|)) /
            (2 : ℝ) ^ (j + (ellSharp + 1))) := by
    let ℓ₁ := j + (ellSharp + 1)
    have hc := setLIntegral_lowPrevBinEvent_le hW hcont T ha ν ℓ₁
    have hp : P (lowPrevBinEvent T a W ν ℓ₁) ≤
        ENNReal.ofReal (129600 / ((2 : ℝ) ^ (4 * ν) * (2 : ℝ) ^ (2 * ℓ₁) * |a| ^ 2)) :=
      measure_negOverBin_inter_prev_lt_abs_le_of_gt hW hcont T ha (ℓ₁ := ℓ₁) hν (by omega)
    refine (hc.trans (mul_le_mul_of_nonneg_left hp bot_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hp2l : (2 : ℝ) ^ (2 * ℓ₁) = (2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ ℓ₁ := by
      rw [← pow_add]; congr 1; omega
    rw [two_pow_four_eq_mul ν, hp2l]
    have h2nu_ne : (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
    have h2l_ne : (2 : ℝ) ^ ℓ₁ ≠ 0 := by positivity
    change _ = (16 * (1 + (T : ℝ)) * 129600 / ((2 : ℝ) ^ (2 * ν) * |a|)) / (2 : ℝ) ^ ℓ₁
    field_simp [habs_ne, h2nu_ne, h2l_ne]
  have hB_cost :
      ∑' j : ℕ, ∫⁻ ω in lowPrevBinEvent T a W ν (j + (ellSharp + 1)),
        epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal ((2 * (16 * (1 + (T : ℝ)) * 129600)) / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
    refine (tsum_le_tsum hB_cell).trans ?_
    rw [tsum_ofReal_div_pow_two_shift]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_one : (1 : ℝ) ≤ (2 : ℝ) ^ (ellSharp + 1) := one_le_pow₀ (by norm_num)
    calc 2 * (16 * (1 + (T : ℝ)) * 129600 / ((2 : ℝ) ^ (2 * ν) * |a|)) /
          (2 : ℝ) ^ (ellSharp + 1)
        ≤ 2 * (16 * (1 + (T : ℝ)) * 129600 / ((2 : ℝ) ^ (2 * ν) * |a|)) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hpow_one
      _ = (2 * (16 * (1 + (T : ℝ)) * 129600)) / ((2 : ℝ) ^ (2 * ν) * |a|) := by ring
  calc ∫⁻ ω in L, epochCostENN T a W (ν + 1) ω ∂P
      = ∫⁻ ω in L ∩ epochOccurs T a W (ν + 1), epochCostENN T a W (ν + 1) ω ∂P :=
        setLIntegral_epochCostENN_eq_inter_occurs P hW.adapted hcont T a (ν + 1) L
    _ ≤ ∫⁻ ω in pieceA ∪ ⋃ j : ℕ, lowPrevBinEvent T a W ν (j + (ellSharp + 1)),
          epochCostENN T a W (ν + 1) ω ∂P := lintegral_mono_set hcov
    _ ≤ (∫⁻ ω in pieceA, epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in ⋃ j : ℕ, lowPrevBinEvent T a W ν (j + (ellSharp + 1)),
            epochCostENN T a W (ν + 1) ω ∂P := lintegral_union_le _ _ _
    _ ≤ (∫⁻ ω in pieceA, epochCostENN T a W (ν + 1) ω ∂P) +
          ∑' j : ℕ, ∫⁻ ω in lowPrevBinEvent T a W ν (j + (ellSharp + 1)),
            epochCostENN T a W (ν + 1) ω ∂P := add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal
          ((8 * (1 + (T : ℝ)) * (2 : ℝ) ^ (2 * (ellSharp + 1)) *
            (6144000 * (1 + 10 * (T : ℝ)))) / ((2 : ℝ) ^ (2 * ν) * |a|)) +
        ENNReal.ofReal
          ((2 * (16 * (1 + (T : ℝ)) * 129600)) / ((2 : ℝ) ^ (2 * ν) * |a|)) :=
        add_le_add hA_cost hB_cost
    _ = ENNReal.ofReal (lowGainConst T / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [lowGainConst]; ring

/-- Conditional-product corollary of `setLIntegral_epochCostENN_prev_lt_abs_le`. -/
theorem cond_mul_epochCostENN_prev_lt_abs_le (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, a ≤ -1 → ∀ {ν : ℕ}, 1 ≤ ν →
        let B := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω ∂(P[|B])) * P B ≤
          ENNReal.ofReal (C / ((2 : ℝ) ^ (2 * ν) * |a|)) := by
  obtain ⟨C, hC_pos, hC⟩ := setLIntegral_epochCostENN_prev_lt_abs_le T
  refine ⟨C, hC_pos, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  dsimp only
  rw [lintegral_cond_mul_eq_setLIntegral]
  exact hC hW hcont ha hν

end LowPreviousGain

/-! ### 4. Per-Epoch Decomposition, Summation, and Main Large-Negative-`a` Theorem -/

section MainLargeNegativeA

/-- Decomposition of `epochExpectedCostENN T a W (ν + 1) P` for `2 ≤ ν` and `a ≤ -1` into the
sum over dyadic bins `negOverBin a ℓ₁` plus the low-previous-gain event `a_{ν-1} < |a|`. -/
theorem epochExpectedCostENN_succ_le_tsum_negOverBin_add_prev_lt_abs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) {ν : ℕ} (hν : 2 ≤ ν) :
    epochExpectedCostENN T a W (ν + 1) P ≤
      (∑' ℓ₁ : ℕ, ∫⁻ ω in epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁),
          epochCostENN T a W (ν + 1) ω ∂P) +
        ∫⁻ ω in epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|,
          epochCostENN T a W (ν + 1) ω ∂P := by
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have hν_idx : ν - 1 + 1 = ν := by omega
  rw [epochExpectedCostENN_def, ← setLIntegral_univ,
    setLIntegral_epochCostENN_eq_inter_occurs P hW_adp hcont T a (ν + 1)]
  have hcov : univ ∩ epochOccurs T a W (ν + 1) ⊆
      (⋃ ℓ₁ : ℕ, epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁)) ∪
        (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|) := by
    rintro ω ⟨_, hocc1⟩
    have hocc0 : ω ∈ epochOccurs T a W ν :=
      epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1
    by_cases hlt : epochGainVar a W ν ω < |a|
    · exact Or.inr ⟨hocc0, hlt⟩
    · have hge : (2 : ℝ) ^ 0 * |a| ≤ epochGainVar a W ν ω := by simpa using not_lt.mp hlt
      obtain ⟨ℓ₁, _, hlo, hhi⟩ := exists_dyadic_ge habs_pos hge
      refine Or.inl (mem_iUnion.mpr ⟨ℓ₁, ?_⟩)
      rw [mem_epochGainEvent_iff, hν_idx]
      exact ⟨hocc0, hlo, hhi⟩
  calc ∫⁻ ω in univ ∩ epochOccurs T a W (ν + 1), epochCostENN T a W (ν + 1) ω ∂P
      ≤ ∫⁻ ω in (⋃ ℓ₁ : ℕ, epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁)) ∪
            (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|),
          epochCostENN T a W (ν + 1) ω ∂P := lintegral_mono_set hcov
    _ ≤ (∫⁻ ω in ⋃ ℓ₁ : ℕ, epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁),
            epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|,
            epochCostENN T a W (ν + 1) ω ∂P := lintegral_union_le _ _ _
    _ ≤ (∑' ℓ₁ : ℕ, ∫⁻ ω in epochGainEvent T a W (ν - 1) (negOverBin a ℓ₁),
            epochCostENN T a W (ν + 1) ω ∂P) +
          ∫⁻ ω in epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|,
            epochCostENN T a W (ν + 1) ω ∂P := add_le_add (lintegral_iUnion_le _ _) le_rfl

/-- Exact reduction of `epochExpectedCostENN T a W 2 P` ($\nu = 1$) to the low-previous-gain event
`epochOccurs T a W 1 ∩ epochGainVar a W 1 ⁻¹' Iio |a|` when `a ≤ -1`, since `a_0 = 0 < |a|`. -/
theorem epochExpectedCostENN_two_eq_setLIntegral_prev_lt_abs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : a ≤ -1) :
    epochExpectedCostENN T a W 2 P =
      ∫⁻ ω in epochOccurs T a W 1 ∩ epochGainVar a W 1 ⁻¹' Iio |a|,
        epochCostENN T a W 2 ω ∂P := by
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  rw [epochExpectedCostENN_def, ← setLIntegral_univ,
    setLIntegral_epochCostENN_eq_inter_occurs P hW_adp hcont T a 2 univ,
    setLIntegral_epochCostENN_eq_inter_occurs P hW_adp hcont T a 2
      (epochOccurs T a W 1 ∩ epochGainVar a W 1 ⁻¹' Iio |a|)]
  have heq_set : univ ∩ epochOccurs T a W 2 =
      (epochOccurs T a W 1 ∩ epochGainVar a W 1 ⁻¹' Iio |a|) ∩ epochOccurs T a W 2 := by
    ext ω
    simp only [mem_inter_iff, mem_univ, true_and, mem_preimage, mem_Iio]
    refine ⟨fun hocc2 ↦ ⟨⟨epochOccurs_subset_of_le T a W (by omega) hocc2, ?_⟩, hocc2⟩,
      fun h ↦ h.2⟩
    rw [epochGainVar_def, epochGainPath_one]
    exact habs_pos
  rw [heq_set]

/-- Summed expected cost bound across all post-initial epochs (`k = n + 2`, corresponding to
$\nu = n + 1 \ge 1$) for `a ≤ -1`, with constant `C > 0` depending only on `T`. -/
theorem tsum_epochExpectedCostENN_succ_le_of_le_neg_one (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, a ≤ -1 →
        ∑' n : ℕ, epochExpectedCostENN T a W (n + 2) P ≤ ENNReal.ofReal (C / |a|) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := setLIntegral_epochCostENN_prev_ge_abs_le T
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := setLIntegral_epochCostENN_prev_lt_abs_le T
  refine ⟨(C₁ + C₂) / 3, by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha
  have hterm (n : ℕ) :
      epochExpectedCostENN T a W (n + 2) P ≤
        ENNReal.ofReal (((C₁ + C₂) / |a|) / (2 : ℝ) ^ (2 * (n + 1))) := by
    cases n with
    | zero =>
        rw [show 0 + 2 = 2 by rfl,
          epochExpectedCostENN_two_eq_setLIntegral_prev_lt_abs hW.adapted hcont T ha]
        refine (hC₂ hW hcont ha (ν := 1) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
        have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
        have heq : ((C₁ + C₂) / |a|) / (2 : ℝ) ^ (2 * (0 + 1)) =
            (C₁ + C₂) / ((2 : ℝ) ^ (2 * 1) * |a|) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    | succ m =>
        let ν := m + 2
        have hν : 2 ≤ ν := by omega
        have hν_idx : ν - 1 + 1 = ν := by omega
        rw [show m + 1 + 2 = ν + 1 by omega]
        have hcov : univ ∩ epochOccurs T a W (ν + 1) ⊆
            epochGainEvent T a W (ν - 1) (Ici |a|) ∪
              (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|) := by
          rintro ω ⟨_, hocc1⟩
          have hocc0 : ω ∈ epochOccurs T a W ν :=
            epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1
          by_cases hlt : epochGainVar a W ν ω < |a|
          · exact Or.inr ⟨hocc0, hlt⟩
          · refine Or.inl ?_
            rw [mem_epochGainEvent_iff, hν_idx]
            exact ⟨hocc0, not_lt.mp hlt⟩
        calc epochExpectedCostENN T a W (ν + 1) P
            = ∫⁻ ω in univ ∩ epochOccurs T a W (ν + 1), epochCostENN T a W (ν + 1) ω ∂P := by
              rw [epochExpectedCostENN_def, ← setLIntegral_univ,
                setLIntegral_epochCostENN_eq_inter_occurs P hW.adapted hcont T a (ν + 1)]
          _ ≤ ∫⁻ ω in epochGainEvent T a W (ν - 1) (Ici |a|) ∪
                  (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|),
                epochCostENN T a W (ν + 1) ω ∂P := lintegral_mono_set hcov
          _ ≤ (∫⁻ ω in epochGainEvent T a W (ν - 1) (Ici |a|),
                  epochCostENN T a W (ν + 1) ω ∂P) +
                ∫⁻ ω in epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Iio |a|,
                  epochCostENN T a W (ν + 1) ω ∂P := lintegral_union_le _ _ _
          _ ≤ ENNReal.ofReal (C₁ / ((2 : ℝ) ^ (2 * ν) * |a|)) +
                ENNReal.ofReal (C₂ / ((2 : ℝ) ^ (2 * ν) * |a|)) :=
              add_le_add (hC₁ hW hcont ha hν) (hC₂ hW hcont ha (by omega))
          _ = ENNReal.ofReal (((C₁ + C₂) / |a|) / (2 : ℝ) ^ (2 * (m + 1 + 1))) := by
              have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              change C₁ / ((2 : ℝ) ^ (2 * (m + 2)) * |a|) +
                  C₂ / ((2 : ℝ) ^ (2 * (m + 2)) * |a|) =
                ((C₁ + C₂) / |a|) / (2 : ℝ) ^ (2 * (m + 2))
              ring
  refine (tsum_le_tsum hterm).trans_eq ?_
  rw [tsum_ofReal_div_pow_two_double_succ]; congr 1; ring

/-- Uniform inverse-drift expected quadratic cost bound for the adaptive strategy
`(starStateProcess a W, starCtrlProcess a W)` in the large-negative-drift regime `a ≤ -1`, with
constant `C > 0` depending solely on the horizon `T`. -/
theorem lemmaMain2_large_neg (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, a ≤ -1 →
        expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
          ENNReal.ofReal (C / |a|) ∧
        expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤ C / |a| := by
  obtain ⟨C_tail, hC_tail_pos, hC_tail⟩ := tsum_epochExpectedCostENN_succ_le_of_le_neg_one T
  let C : ℝ := 6 * (1 + (T : ℝ)) + C_tail
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha
  have habs_pos : 0 < |a| := abs_pos_of_le_neg_one ha
  have hENN : expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
      ENNReal.ofReal (C / |a|) := by
    rw [expectedCostENN_starProcess_split hW.adapted hcont T a]
    calc epochExpectedCostENN T a W 0 P + epochExpectedCostENN T a W 1 P +
          ∑' n : ℕ, epochExpectedCostENN T a W (n + 2) P
        ≤ ENNReal.ofReal (6 * (1 + (T : ℝ)) / |a|) + ENNReal.ofReal (C_tail / |a|) :=
          add_le_add (epochExpectedCostENN_zero_add_one_le_of_le_neg_one hW hcont T ha)
            (hC_tail hW hcont ha)
      _ = ENNReal.ofReal (C / |a|) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [C]; ring
  refine ⟨hENN, ?_⟩
  rw [expectedCost_def]
  calc (expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P).toReal
      ≤ (ENNReal.ofReal (C / |a|)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
    _ = C / |a| := ENNReal.toReal_ofReal (by positivity)

end MainLargeNegativeA

end Papers.arxiv_2109_06350

end
