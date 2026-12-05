module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Valid
   inferential models for prediction in supervised learning problems", arXiv:2112.10234v2,
   https://arxiv.org/abs/2112.10234, DOI: https://doi.org/10.1016/j.ijar.2022.08.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2112_10234.Implications
public import Papers.arxiv_2112_10234.InferentialModel

/-!
# Probabilistic Prediction in Classification: Conditioning and Stretching Adjustments

Formalizes discrete classification prediction from Leonardo Cella and Ryan Martin, *Valid
inferential models for prediction in supervised learning problems* (`arXiv:2112.10234v2`,
Section 7). On finite `𝒴`, `imCombinedFocal (rankAssoc Ψ) z x (prefixRandomSet u')` is empty with
positive `unifRankMeasure (n + 1)`-probability iff `1 < minAchievedRank Ψ z x` (`sSup < 1` for
`conformalTransducer`). Conditioning (`condRankMeasure`, `rescaledTransducer`,
`conditionedConformalPredictor`) and stretching (`stretchedPRS`, `stretchedTransducer`,
`stretchedConformalPredictor`) restore consonance and uniform validity, with stretching dominating
conditioning in efficiency across contours, prediction sets, capacities, and `dontKnowGap`.

## Main declarations

* `achievedRanks`, `minAchievedRank`, `rescaledTransducer`, `condRankMeasure`,
  `conditionedConformalPredictor`, `stretchedRandomSet`, `optimalStretch`, `stretchedPRS`,
  `stretchedTransducer`, `stretchedConformalPredictor`, `nnConditionedPredictor`,
  `nnStretchedPredictor`, `exists_nnNonconformityScore_conflict`, `alligatorPairsCm`,
  `alligatorData`, `rankAssoc_alligatorData_zero`, `rankAssoc_alligatorData_one`,
  `rankAssoc_alligatorData_two`, `rankAssoc_alligatorData_zero_ne_seventeen`,
  `achievedRanks_alligatorData`, `achievedRanks_alligatorData_ne`, `minAchievedRank_alligatorData`,
  `alligatorData_benchmark`.

## Source correspondence

* Section 7 (`\label{S:Classification}`), `\eqref{eq:UU}`: `achievedRanks`, `minAchievedRank`,
  `imCombinedFocal_rankAssoc_eq_empty_iff_disjoint_achievedRanks`,
  `imCombinedFocal_prefixRandomSet_eq_empty_iff`, `sSup_conformalTransducer_eq_of_minAchievedRank`,
  `sSup_conformalTransducer_lt_one_iff`, `setOf_lt_conformalTransducer_eq_empty_of_sSup_le`.
* Section 7, conditioning (`\dot{\pi}_x^n`) and stretching (`\mathcal{U}_{\hat e}`,
  `\ddot{\pi}_x^n`): `rescaledTransducer`, `condRankMeasure`, `condRankMeasure_eq_uniformOn_Icc`,
  `imContour_condRankMeasure_eq_rescaledTransducer`, `conditionedConformalPredictor`,
  `stretchedRandomSet`, `optimalStretch`, `isLeast_optimalStretch`, `stretchedPRS`,
  `stretchedTransducer`, `imContour_stretchedPRS_eq_stretchedTransducer`,
  `stretchedConformalPredictor`.
* Section 7, Table 1 (`\label{tab:data}`), `\eqref{eq:nonconform_class}`, `\eqref{eq:YY_example}`:
  `stretchedConformalPredictor_dontKnowGap_le_conditioned`, `nnConditionedPredictor`,
  `nnStretchedPredictor`, `euclidean_nnStretchedPredictor_valid_and_inhabited`,
  `exists_nnNonconformityScore_conflict`, `alligatorPairsCm`, `alligatorData`,
  `rankAssoc_alligatorData_zero`, `rankAssoc_alligatorData_one`, `rankAssoc_alligatorData_two`,
  `rankAssoc_alligatorData_zero_ne_seventeen`, `achievedRanks_alligatorData`,
  `achievedRanks_alligatorData_ne`, `minAchievedRank_alligatorData`, `alligatorData_benchmark`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2112_10234
/-! ### 1. Achievable rank set, minimum achieved rank, and conflict characterization -/
section AchievedRanks
variable {𝒳 𝒴 β : Type*} [LT β] {n : ℕ}
/-- Set `\mathcal{U}_x^n` of ascending ranks achievable across labels `y : 𝒴` at `(z, x)`. -/
noncomputable def achievedRanks (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    Set ℕ := Set.range fun y : 𝒴 ↦ rankAssoc Ψ z (x, y)
theorem achievedRanks_def (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    achievedRanks Ψ z x = Set.range fun y : 𝒴 ↦ rankAssoc Ψ z (x, y) := rfl
@[simp, grind =] theorem mem_achievedRanks_iff {Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β}
    {z : Fin n → 𝒳 × 𝒴} {x : 𝒳} {u : ℕ} :
    u ∈ achievedRanks Ψ z x ↔ ∃ y : 𝒴, rankAssoc Ψ z (x, y) = u := Iff.rfl
variable (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
/-- On nonempty `𝒴`, `achievedRanks Ψ z x` is nonempty. -/
theorem achievedRanks_nonempty [Nonempty 𝒴] : (achievedRanks Ψ z x).Nonempty := Set.range_nonempty _
/-- On finite `𝒴`, `achievedRanks Ψ z x` is finite. -/
theorem achievedRanks_finite [Finite 𝒴] : (achievedRanks Ψ z x).Finite := Set.finite_range _
/-- Minimum ascending rank `\min \mathcal{U}_x^n` achieved across candidate labels `y : 𝒴`. -/
noncomputable def minAchievedRank : ℕ := sInf (achievedRanks Ψ z x)
theorem minAchievedRank_def : minAchievedRank Ψ z x = sInf (achievedRanks Ψ z x) := rfl
/-- On nonempty `𝒴`, `minAchievedRank Ψ z x` belongs to `achievedRanks Ψ z x`. -/
theorem minAchievedRank_mem_achievedRanks [Nonempty 𝒴] :
    minAchievedRank Ψ z x ∈ achievedRanks Ψ z x :=
  minAchievedRank_def Ψ z x ▸ Nat.sInf_mem (achievedRanks_nonempty Ψ z x)
/-- `minAchievedRank Ψ z x` bounds `rankAssoc Ψ z (x, y)` below for every `y : 𝒴`. -/
theorem minAchievedRank_le_rankAssoc (y : 𝒴) : minAchievedRank Ψ z x ≤ rankAssoc Ψ z (x, y) :=
  minAchievedRank_def Ψ z x ▸ Nat.sInf_le ⟨y, rfl⟩
private lemma one_le_minAchievedRank [Nonempty 𝒴] : 1 ≤ minAchievedRank Ψ z x := by
  obtain ⟨y, hy⟩ := (mem_achievedRanks_iff).mp (minAchievedRank_mem_achievedRanks Ψ z x)
  rw [← hy, rankAssoc_apply]; exact one_le_ascendingRank _ _
/-- Conflict equivalence: `imCombinedFocal … = ∅` iff `Disjoint S (achievedRanks Ψ z x)`. -/
theorem imCombinedFocal_rankAssoc_eq_empty_iff_disjoint_achievedRanks {S : Set ℕ} :
    imCombinedFocal (rankAssoc Ψ) z x S = ∅ ↔ Disjoint S (achievedRanks Ψ z x) := by
  rw [Set.disjoint_left]
  refine ⟨fun hEmpty u huS huAch ↦ ?_, fun hDisj ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (mem_achievedRanks_iff).mp huAch
    exact Set.notMem_empty y (hEmpty ▸ mem_imCombinedFocal_iff.mpr (hy.symm ▸ huS))
  · ext y; simp only [mem_imCombinedFocal_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hy ↦ hDisj hy ⟨y, rfl⟩
/-- On nonempty `𝒴`, the prefix focal set at `u'` is empty iff `u' < minAchievedRank Ψ z x`. -/
theorem imCombinedFocal_prefixRandomSet_eq_empty_iff [Nonempty 𝒴] {u' : ℕ} :
    imCombinedFocal (rankAssoc Ψ) z x (prefixRandomSet u') = ∅ ↔ u' < minAchievedRank Ψ z x := by
  rw [imCombinedFocal_rankAssoc_eq_empty_iff_disjoint_achievedRanks, Set.disjoint_left]
  refine ⟨fun h ↦ lt_of_not_ge fun hle ↦
    h ⟨one_le_minAchievedRank Ψ z x, hle⟩ (minAchievedRank_mem_achievedRanks Ψ z x),
    fun hlt u hu huAch ↦ ?_⟩
  obtain ⟨y, hy⟩ := (mem_achievedRanks_iff).mp huAch
  exact not_lt_of_ge ((hy ▸ minAchievedRank_le_rankAssoc Ψ z x y).trans
    (mem_prefixRandomSet_iff.mp hu).2) hlt
/-- On nonempty `𝒴`, the prefix focal set at `u'` is nonempty iff `minAchievedRank Ψ z x ≤ u'`. -/
theorem imCombinedFocal_prefixRandomSet_nonempty_iff [Nonempty 𝒴] {u' : ℕ} :
    (imCombinedFocal (rankAssoc Ψ) z x (prefixRandomSet u')).Nonempty ↔
      minAchievedRank Ψ z x ≤ u' := by
  rw [Set.nonempty_iff_ne_empty, Ne, imCombinedFocal_prefixRandomSet_eq_empty_iff, not_lt]
end AchievedRanks
/-- `Set.range (conformalTransducer Ψ z x)` is bounded above by `1`. -/
theorem bddAbove_range_conformalTransducer {𝒳 𝒴 β : Type*} [LE β] {n : ℕ}
    (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    BddAbove (Set.range (conformalTransducer Ψ z x)) :=
  ⟨1, by rintro _ ⟨y, rfl⟩; exact conformalTransducer_le_one Ψ z x y⟩
section PreorderRanks
variable {𝒳 𝒴 β : Type*} [Preorder β] {n : ℕ}
variable (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
/-- On any preorder `β`, every achieved rank lies in `{1, …, n + 1}`. -/
theorem achievedRanks_subset_Icc : achievedRanks Ψ z x ⊆ Set.Icc 1 (n + 1) := by
  intro u hu; obtain ⟨y, rfl⟩ := (mem_achievedRanks_iff).mp hu
  rw [rankAssoc_apply]; exact ⟨one_le_ascendingRank _ _, ascendingRank_le _ _⟩
/-- On nonempty `𝒴` and preorder `β`, `minAchievedRank Ψ z x ∈ Set.Icc 1 (n + 1)`. -/
theorem minAchievedRank_mem_Icc [Nonempty 𝒴] : minAchievedRank Ψ z x ∈ Set.Icc 1 (n + 1) :=
  achievedRanks_subset_Icc Ψ z x (minAchievedRank_mem_achievedRanks Ψ z x)
/-- On nonempty `𝒴`, `1 / (n + 1) ≤ sSup (Set.range (conformalTransducer Ψ z x))`. -/
theorem one_div_le_sSup_conformalTransducer [Nonempty 𝒴] :
    (1 : ℝ) / (n + 1) ≤ sSup (Set.range (conformalTransducer Ψ z x)) :=
  let y₀ : 𝒴 := Classical.arbitrary 𝒴
  (one_div_le_conformalTransducer Ψ z x y₀).trans
    (le_csSup (bddAbove_range_conformalTransducer Ψ z x) ⟨y₀, rfl⟩)
/-- On nonempty `𝒴`, `sSup (Set.range (conformalTransducer Ψ z x))` is strictly positive. -/
theorem sSup_conformalTransducer_pos [Nonempty 𝒴] :
    0 < sSup (Set.range (conformalTransducer Ψ z x)) :=
  lt_of_lt_of_le (by positivity) (one_div_le_sSup_conformalTransducer Ψ z x)
end PreorderRanks
/-- Unadjusted conformal level sets above `sSup (Set.range (conformalTransducer Ψ z x))` vanish. -/
theorem setOf_lt_conformalTransducer_eq_empty_of_sSup_le {𝒳 𝒴 β : Type*} [LE β] {n : ℕ}
    (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {α : ℝ}
    (hα : sSup (Set.range (conformalTransducer Ψ z x)) ≤ α) :
    {y : 𝒴 | α < conformalTransducer Ψ z x y} = ∅ := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  exact (le_csSup (bddAbove_range_conformalTransducer Ψ z x) ⟨y, rfl⟩).trans hα
section LinearOrderRanks
variable {𝒳 𝒴 β : Type*} [LinearOrder β] {n : ℕ}
variable (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
private lemma conformalTransducer_eq_sub_rankAssoc_div (y : 𝒴) :
    conformalTransducer Ψ z x y = ((n + 2 - rankAssoc Ψ z (x, y) : ℕ) : ℝ) / (n + 1) := by
  rw [conformalTransducer_apply, geScoreCount_eq_sub_ascendingRank, rankAssoc_apply]
/-- The unadjusted IM upper probability of `Set.univ` equals `sSup` of `conformalTransducer`. -/
theorem imUpper_prefixPRS_univ_eq_sSup_conformalTransducer :
    imUpper (unifRankMeasure (n + 1)) (rankAssoc Ψ) (prefixPRS n) z x Set.univ =
      sSup (Set.range (conformalTransducer Ψ z x)) := by
  rw [imUpper_rankAssoc_prefixPRS_eq_sSup_conformalTransducer, Set.image_univ]
/-- On nonempty `𝒴`, `sSup (range (conformalTransducer …)) = (n + 2 - minAchievedRank) / (n+1)`. -/
theorem sSup_conformalTransducer_eq_of_minAchievedRank [Nonempty 𝒴] :
    sSup (Set.range (conformalTransducer Ψ z x)) =
      ((n + 2 - minAchievedRank Ψ z x : ℕ) : ℝ) / (n + 1) := by
  obtain ⟨y₀, hy₀⟩ := (mem_achievedRanks_iff).mp (minAchievedRank_mem_achievedRanks Ψ z x)
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨y, rfl⟩; rw [conformalTransducer_eq_sub_rankAssoc_div]
    gcongr; exact minAchievedRank_le_rankAssoc Ψ z x y
  · rw [← hy₀, ← conformalTransducer_eq_sub_rankAssoc_div]
    exact le_csSup (bddAbove_range_conformalTransducer Ψ z x) ⟨y₀, rfl⟩
/-- On nonempty `𝒴`, `sSup (range (conformalTransducer Ψ z x)) < 1 ↔ 1 < minAchievedRank Ψ z x`. -/
theorem sSup_conformalTransducer_lt_one_iff [Nonempty 𝒴] :
    sSup (Set.range (conformalTransducer Ψ z x)) < 1 ↔ 1 < minAchievedRank Ψ z x := by
  obtain ⟨_, hmn⟩ := minAchievedRank_mem_Icc Ψ z x
  rw [sSup_conformalTransducer_eq_of_minAchievedRank, div_lt_one (by positivity),
    show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.cast_lt]; omega
end LinearOrderRanks
/-- Joint measurability of `(z, x) ↦ minAchievedRank Ψ z x` on countable nonempty `𝒴`. -/
theorem measurable_minAchievedRank {𝒳 𝒴 β : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Countable 𝒴] [Nonempty 𝒴] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β} (hΨ : Measurable (Function.uncurry Ψ))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ minAchievedRank Ψ p.1 p.2) := by
  have hCoord : ∀ y : 𝒴, Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ rankAssoc Ψ p.1 (p.2, y)) :=
    fun y ↦ (show (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ rankAssoc Ψ p.1 (p.2, y)) =
      Function.uncurry (rankAssoc Ψ) ∘ fun p ↦ (p.1, (p.2, y)) by funext p; rfl) ▸
      (measurable_rankAssoc hΨ hOrd).comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  refine measurable_to_countable' fun k ↦ ?_
  have hEq : (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ minAchievedRank Ψ p.1 p.2) ⁻¹' {k} =
      (⋃ y : 𝒴, {p | rankAssoc Ψ p.1 (p.2, y) = k}) ∩
        (⋂ y : 𝒴, {p | k ≤ rankAssoc Ψ p.1 (p.2, y)}) := by
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hk ↦ ?_, fun ⟨⟨y₀, hy₀⟩, hle⟩ ↦ le_antisymm
      (hy₀ ▸ minAchievedRank_le_rankAssoc Ψ p.1 p.2 y₀) (minAchievedRank_def Ψ p.1 p.2 ▸
        le_csInf (achievedRanks_nonempty Ψ p.1 p.2) fun _ ⟨y, hy⟩ ↦ hy ▸ hle y)⟩
    obtain ⟨y₀, hy₀⟩ := (mem_achievedRanks_iff).mp (minAchievedRank_mem_achievedRanks Ψ p.1 p.2)
    exact ⟨⟨y₀, hy₀.trans hk⟩, fun y ↦ hk ▸ minAchievedRank_le_rankAssoc Ψ p.1 p.2 y⟩
  rw [hEq]
  exact (MeasurableSet.iUnion fun y ↦ (measurableSet_singleton k).preimage (hCoord y)).inter
    (MeasurableSet.iInter fun y ↦ (MeasurableSet.of_discrete (s := Set.Ici k)).preimage (hCoord y))
/-! ### 2. Adjustment 1: Conditioning / Dempster's rule and rescaled transducer -/
/-- Rescaled plausibility transducer `\dot{\pi}_x^n(y) = \pi_x^n(y) / \sup_{y'} \pi_x^n(y')`. -/
noncomputable def rescaledTransducer {𝒳 𝒴 : Type*}
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    ℝ := π n z x y / sSup (Set.range (π n z x))
theorem rescaledTransducer_def {𝒳 𝒴 : Type*} (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) (n : ℕ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    rescaledTransducer π n z x y = π n z x y / sSup (Set.range (π n z x)) := rfl
@[simp, grind =] theorem rescaledTransducer_apply {𝒳 𝒴 : Type*}
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    rescaledTransducer π n z x y = π n z x y / sSup (Set.range (π n z x)) := rfl
private lemma sSup_image_div_of_bddAbove {S : Set ℝ} (hBdd : BddAbove S) {c : ℝ} (hc : 0 < c) :
    sSup ((fun r : ℝ ↦ r / c) '' S) = sSup S / c := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · obtain ⟨M, hM⟩ := hBdd
    have hImgBdd : BddAbove ((fun r : ℝ ↦ r / c) '' S) :=
      ⟨M / c, Set.forall_mem_image.2 fun r hr ↦ div_le_div_of_nonneg_right (hM hr) hc.le⟩
    refine le_antisymm (csSup_le (hSne.image _) (Set.forall_mem_image.2 fun r hr ↦
      div_le_div_of_nonneg_right (le_csSup ⟨M, hM⟩ hr) hc.le)) ((div_le_iff₀ hc).mpr ?_)
    exact csSup_le hSne fun r hr ↦ (div_le_iff₀ hc).mp (le_csSup hImgBdd ⟨r, hr, rfl⟩)
/-- Conditioned auxiliary rank measure `(unifRankMeasure (n + 1))[|{u' | 𝒴_x^n(U(u')) ≠ ∅}]`. -/
noncomputable def condRankMeasure {𝒳 𝒴 β : Type*} [LT β] {n : ℕ}
    (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) : Measure ℕ :=
  (unifRankMeasure (n + 1))[|{u' : ℕ |
    (imCombinedFocal (rankAssoc Ψ) z x (prefixRandomSet u')).Nonempty}]
theorem condRankMeasure_def {𝒳 𝒴 β : Type*} [LT β] {n : ℕ}
    (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    condRankMeasure Ψ z x = (unifRankMeasure (n + 1))[|{u' : ℕ |
      (imCombinedFocal (rankAssoc Ψ) z x (prefixRandomSet u')).Nonempty}] := rfl
section ConditionedMeasure
variable {𝒳 𝒴 β : Type*} [Nonempty 𝒴] [Preorder β] {n : ℕ}
variable (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
private lemma inter_nonempty_focal_eq_Icc :
    (Finset.Icc 1 (n + 1) : Set ℕ) ∩
        {u' : ℕ | (imCombinedFocal (rankAssoc Ψ) z x (prefixRandomSet u')).Nonempty} =
      (Finset.Icc (minAchievedRank Ψ z x) (n + 1) : Set ℕ) := by
  obtain ⟨hm1, _⟩ := minAchievedRank_mem_Icc Ψ z x
  ext u'; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq,
    imCombinedFocal_prefixRandomSet_nonempty_iff]; omega
private lemma unifRankMeasure_nonempty_focal_ne_zero :
    unifRankMeasure (n + 1)
      {u' : ℕ | (imCombinedFocal (rankAssoc Ψ) z x (prefixRandomSet u')).Nonempty} ≠ 0 := by
  obtain ⟨_, hmn⟩ := minAchievedRank_mem_Icc Ψ z x
  rw [unifRankMeasure_def, Ne, uniformOn_eq_zero_iff (Finset.finite_toSet _),
    inter_nonempty_focal_eq_Icc]
  exact Set.nonempty_iff_ne_empty.mp (Finset.coe_nonempty.mpr (Finset.nonempty_Icc.mpr hmn))
/-- On nonempty `𝒴` and preorder `β`, `condRankMeasure Ψ z x` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_condRankMeasure : IsProbabilityMeasure (condRankMeasure Ψ z x) := by
  have := isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
  exact condRankMeasure_def Ψ z x ▸
    cond_isProbabilityMeasure (unifRankMeasure_nonempty_focal_ne_zero Ψ z x)
/-- Conditioning `unifRankMeasure (n + 1)` on non-empty combined focal sets yields the discrete
uniform distribution on `{minAchievedRank Ψ z x, …, n + 1}`. -/
theorem condRankMeasure_eq_uniformOn_Icc :
    condRankMeasure Ψ z x = uniformOn (Finset.Icc (minAchievedRank Ψ z x) (n + 1) : Set ℕ) := by
  have := isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
  let E : Set ℕ := {u' : ℕ | (imCombinedFocal (rankAssoc Ψ) z x (prefixRandomSet u')).Nonempty}
  ext B _
  rw [condRankMeasure_def, cond_apply (MeasurableSet.of_discrete (s := E)), unifRankMeasure_def,
    uniformOn_inter (Finset.finite_toSet _), inter_nonempty_focal_eq_Icc, ← unifRankMeasure_def,
    mul_comm (uniformOn _ B), ← mul_assoc,
    ENNReal.inv_mul_cancel (unifRankMeasure_nonempty_focal_ne_zero Ψ z x) (measure_ne_top _ E),
    one_mul]
end ConditionedMeasure
section ConditionedEquivalence
variable {𝒳 𝒴 β : Type*} [Nonempty 𝒴] [LinearOrder β]
variable (Ψ : ∀ m : ℕ, (Fin m → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
/-- Exact IM–conformal conditioning equivalence on upper probabilities for every `A : Set 𝒴`. -/
theorem imUpper_condRankMeasure_eq_sSup_rescaledTransducer (A : Set 𝒴) :
    imUpper (condRankMeasure (Ψ n) z x) (rankAssoc (Ψ n)) (prefixPRS n) z x A =
      sSup (rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x '' A) := by
  let R : Measure ℕ := unifRankMeasure (n + 1)
  let E : Set ℕ := {u' : ℕ | (imCombinedFocal (rankAssoc (Ψ n)) z x (prefixRandomSet u')).Nonempty}
  let H : Set ℕ :=
    {u' : ℕ | (imCombinedFocal (rankAssoc (Ψ n)) z x ((prefixPRS n).carrier u') ∩ A).Nonempty}
  have hHE : E ∩ H = H := Set.inter_eq_right.mpr fun u' ⟨y, hy, _⟩ ↦ ⟨y, by simpa using hy⟩
  have hCond : (condRankMeasure (Ψ n) z x).real H = R.real H / R.real E := by
    rw [measureReal_def, condRankMeasure_def, cond_apply (MeasurableSet.of_discrete (s := E)), hHE,
      mul_comm, ← div_eq_mul_inv, ENNReal.toReal_div]; rfl
  have hRE : R.real E = sSup (Set.range (conformalTransducer (Ψ n) z x)) := by
    rw [show R.real E = imUpper R (rankAssoc (Ψ n)) (prefixPRS n) z x Set.univ by
      rw [imUpper_apply]; simp [E], imUpper_prefixPRS_univ_eq_sSup_conformalTransducer]
  have hRH : R.real H = sSup (conformalTransducer (Ψ n) z x '' A) := by
    rw [← imUpper_rankAssoc_prefixPRS_eq_sSup_conformalTransducer]; rfl
  have hImg : rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x '' A =
      (fun r : ℝ ↦ r / sSup (Set.range (conformalTransducer (Ψ n) z x))) ''
        (conformalTransducer (Ψ n) z x '' A) := by ext r; simp [rescaledTransducer_apply]
  rw [imUpper_apply, hCond, hRH, hRE, hImg, sSup_image_div_of_bddAbove
    ((bddAbove_range_conformalTransducer (Ψ n) z x).mono (Set.image_subset_range _ _))
    (sSup_conformalTransducer_pos (Ψ n) z x)]
/-- Exact IM–conformal conditioning equivalence on contours. -/
theorem imContour_condRankMeasure_eq_rescaledTransducer (y : 𝒴) :
    imContour (condRankMeasure (Ψ n) z x) (rankAssoc (Ψ n)) (prefixPRS n) z x y =
      rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x y := by
  rw [imContour_eq_imUpper_singleton, imUpper_condRankMeasure_eq_sSup_rescaledTransducer,
    Set.image_singleton, csSup_singleton]
/-- Conjugate IM lower probability under `condRankMeasure` for every `A : Set 𝒴`. -/
theorem imLower_condRankMeasure_eq_one_sub_sSup_compl (A : Set 𝒴) :
    imLower (condRankMeasure (Ψ n) z x) (rankAssoc (Ψ n)) (prefixPRS n) z x A =
      1 - sSup (rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x '' Aᶜ) := by
  have := isProbabilityMeasure_condRankMeasure (Ψ n) z x
  rw [imLower_eq_one_sub_imUpper_compl _ _ _ _ _ A MeasurableSet.of_discrete,
    imUpper_condRankMeasure_eq_sSup_rescaledTransducer]
end ConditionedEquivalence
/-! ### 3. Adjustment 2: Stretching IM `\mathcal{U}_{\hat e}` and mode-promoted transducer -/
/-- Stretched prefix random set `\mathcal{U}_e(u') = \{1, …, u' + e\}` with parameter `e : ℕ`. -/
def stretchedRandomSet (e u' : ℕ) : Set ℕ := Set.Icc 1 (u' + e)
theorem stretchedRandomSet_def (e u' : ℕ) : stretchedRandomSet e u' = Set.Icc 1 (u' + e) := rfl
@[simp, grind =] theorem mem_stretchedRandomSet_iff {e u' u : ℕ} :
    u ∈ stretchedRandomSet e u' ↔ 1 ≤ u ∧ u ≤ u' + e := Iff.rfl
section StretchingIM
variable {𝒳 𝒴 β : Type*} [LT β] {n : ℕ}
variable (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
/-- Minimal stretching parameter `\hat e` making `\mathcal{U}_e(u') ∩ \mathcal{U}_x^n` nonempty. -/
noncomputable def optimalStretch (u' : ℕ) : ℕ :=
  if u' < minAchievedRank Ψ z x then minAchievedRank Ψ z x - u' else 0
theorem optimalStretch_def (u' : ℕ) : optimalStretch Ψ z x u' =
    if u' < minAchievedRank Ψ z x then minAchievedRank Ψ z x - u' else 0 := rfl
/-- Explicit piecewise formula for the stretched random set `\mathcal{U}_{\hat e}(u')`. -/
theorem stretchedRandomSet_optimalStretch_eq (u' : ℕ) :
    stretchedRandomSet (optimalStretch Ψ z x u') u' =
      if u' < minAchievedRank Ψ z x then Set.Icc 1 (minAchievedRank Ψ z x) else Set.Icc 1 u' := by
  rw [stretchedRandomSet_def, optimalStretch_def]; split_ifs
  · congr 1; omega
  · rw [add_zero]
private lemma stretchedRandomSet_optimalStretch_eq_Icc_max (u' : ℕ) :
    stretchedRandomSet (optimalStretch Ψ z x u') u' =
      Set.Icc 1 (max u' (minAchievedRank Ψ z x)) := by
  rw [stretchedRandomSet_optimalStretch_eq]; split_ifs <;> congr 1 <;> omega
/-- On nonempty `𝒴`, `optimalStretch Ψ z x u'` is the least `e` for which `stretchedRandomSet e u'`
intersects `achievedRanks Ψ z x`. -/
theorem isLeast_optimalStretch [Nonempty 𝒴] (u' : ℕ) :
    IsLeast {e : ℕ | (stretchedRandomSet e u' ∩ achievedRanks Ψ z x).Nonempty}
      (optimalStretch Ψ z x u') := by
  refine ⟨⟨minAchievedRank Ψ z x, ?_, minAchievedRank_mem_achievedRanks Ψ z x⟩, ?_⟩
  · rw [stretchedRandomSet_optimalStretch_eq_Icc_max]
    exact ⟨one_le_minAchievedRank Ψ z x, le_max_right u' _⟩
  · rintro e ⟨u, huS, huAch⟩; obtain ⟨y, rfl⟩ := (mem_achievedRanks_iff).mp huAch
    have hle1 := minAchievedRank_le_rankAssoc Ψ z x y
    have hle2 := (mem_stretchedRandomSet_iff.mp huS).2
    rw [optimalStretch_def]; split_ifs <;> omega
/-- Data-dependent stretched predictive random set `\mathcal{U}_{\hat e}`. -/
noncomputable def stretchedPRS : PredictiveRandomSet ℕ ℕ :=
  ⟨fun u' ↦ stretchedRandomSet (optimalStretch Ψ z x u') u',
    Set.range fun u' ↦ stretchedRandomSet (optimalStretch Ψ z x u') u'⟩
theorem stretchedPRS_def : stretchedPRS Ψ z x =
    ⟨fun u' ↦ stretchedRandomSet (optimalStretch Ψ z x u') u',
      Set.range fun u' ↦ stretchedRandomSet (optimalStretch Ψ z x u') u'⟩ := rfl
@[simp, grind =] theorem stretchedPRS_carrier (u' : ℕ) :
    (stretchedPRS Ψ z x).carrier u' = stretchedRandomSet (optimalStretch Ψ z x u') u' := rfl
@[simp, grind =] theorem stretchedPRS_support : (stretchedPRS Ψ z x).support =
    Set.range fun u' ↦ stretchedRandomSet (optimalStretch Ψ z x u') u' := rfl
/-- Any image of `(stretchedPRS Ψ z x).carrier` is a nested family (`IsNestedFamily`). -/
theorem isNestedFamily_stretchedPRS_image (S : Set ℕ) :
    IsNestedFamily ((stretchedPRS Ψ z x).carrier '' S) := by
  refine isNestedFamily_range_prefixRandomSet.mono ?_; rintro _ ⟨u', _, rfl⟩
  exact ⟨max u' (minAchievedRank Ψ z x),
    (stretchedRandomSet_optimalStretch_eq_Icc_max Ψ z x u').symm⟩
/-- On nonempty `𝒴`, the stretched combined focal set is nonempty at every `u' : ℕ`. -/
theorem imCombinedFocal_stretchedPRS_nonempty [Nonempty 𝒴] (u' : ℕ) :
    (imCombinedFocal (rankAssoc Ψ) z x ((stretchedPRS Ψ z x).carrier u')).Nonempty := by
  obtain ⟨u, huS, huAch⟩ := (isLeast_optimalStretch Ψ z x u').1
  obtain ⟨y, rfl⟩ := (mem_achievedRanks_iff).mp huAch
  exact ⟨y, mem_imCombinedFocal_iff.mpr huS⟩
end StretchingIM
/-- Mode-promoted transducer `\ddot{\pi}_x^n(y)` assigning `1` at `sSup`-maximizers. -/
noncomputable def stretchedTransducer {𝒳 𝒴 : Type*}
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    ℝ := @ite ℝ (π n z x y = sSup (Set.range (π n z x))) (Classical.propDecidable _) 1 (π n z x y)
theorem stretchedTransducer_def {𝒳 𝒴 : Type*} (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) (n : ℕ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) : stretchedTransducer π n z x y =
      @ite ℝ (π n z x y = sSup (Set.range (π n z x))) (Classical.propDecidable _) 1 (π n z x y) :=
  rfl
/-- At any label `y` attaining `sSup (Set.range (π n z x))`, `stretchedTransducer` equals `1`. -/
theorem stretchedTransducer_of_eq_sSup {𝒳 𝒴 : Type*}
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) {n : ℕ} {z : Fin n → 𝒳 × 𝒴} {x : 𝒳} {y : 𝒴}
    (h : π n z x y = sSup (Set.range (π n z x))) : stretchedTransducer π n z x y = 1 :=
  ite_eq_left h
/-- At any non-maximal label `y` (`π n z x y ≠ sSup …`), `stretchedTransducer` is `π n z x y`. -/
theorem stretchedTransducer_of_ne_sSup {𝒳 𝒴 : Type*}
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) {n : ℕ} {z : Fin n → 𝒳 × 𝒴} {x : 𝒳} {y : 𝒴}
    (h : π n z x y ≠ sSup (Set.range (π n z x))) : stretchedTransducer π n z x y = π n z x y :=
  ite_eq_right h
/-- When `π n z x` has a strict unique maximizer `yHat`, `stretchedTransducer` assigns `1` at `yHat`
and `π n z x y` at every `y ≠ yHat`. -/
theorem stretchedTransducer_eq_ite_of_unique_max {𝒳 𝒴 : Type*}
    (π : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ) {n : ℕ} {z : Fin n → 𝒳 × 𝒴} {x : 𝒳} {yHat : 𝒴}
    (hMax : ∀ y ≠ yHat, π n z x y < π n z x yHat) (y : 𝒴) : stretchedTransducer π n z x y =
      @ite ℝ (y = yHat) (Classical.propDecidable _) 1 (π n z x y) := by
  have hLe : ∀ y' : 𝒴, π n z x y' ≤ π n z x yHat := fun y' ↦ by
    by_cases hy' : y' = yHat
    · exact hy' ▸ le_rfl
    · exact (hMax y' hy').le
  have hSup : sSup (Set.range (π n z x)) = π n z x yHat :=
    le_antisymm (csSup_le ⟨_, yHat, rfl⟩ (by rintro _ ⟨y', rfl⟩; exact hLe y'))
      (le_csSup ⟨π n z x yHat, by rintro _ ⟨y', rfl⟩; exact hLe y'⟩ ⟨yHat, rfl⟩)
  by_cases hy : y = yHat
  · rw [hy, ite_eq_left rfl, stretchedTransducer_of_eq_sSup _ hSup.symm]
  · rw [ite_eq_right hy, stretchedTransducer_of_ne_sSup _ (hSup ▸ (hMax y hy).ne)]
section StretchedEquivalence
variable {𝒳 𝒴 β : Type*} [Nonempty 𝒴] [LinearOrder β]
variable (Ψ : ∀ m : ℕ, (Fin m → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
private lemma conformalTransducer_eq_sSup_iff_rankAssoc_eq_minAchievedRank {y : 𝒴} :
    conformalTransducer (Ψ n) z x y = sSup (Set.range (conformalTransducer (Ψ n) z x)) ↔
      rankAssoc (Ψ n) z (x, y) = minAchievedRank (Ψ n) z x := by
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hu : rankAssoc (Ψ n) z (x, y) ≤ n + 1 := by rw [rankAssoc_apply]; exact ascendingRank_le _ _
  obtain ⟨_, hmn⟩ := minAchievedRank_mem_Icc (Ψ n) z x
  rw [conformalTransducer_eq_sub_rankAssoc_div, sSup_conformalTransducer_eq_of_minAchievedRank,
    div_left_inj₀ hn0, Nat.cast_inj]; omega
/-- Exact IM–conformal stretching equivalence on contours. -/
theorem imContour_stretchedPRS_eq_stretchedTransducer (y : 𝒴) :
    imContour (unifRankMeasure (n + 1)) (rankAssoc (Ψ n)) (stretchedPRS (Ψ n) z x) z x y =
      stretchedTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x y := by
  have := isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
  by_cases hEq : conformalTransducer (Ψ n) z x y = sSup (Set.range (conformalTransducer (Ψ n) z x))
  · have hRank := (conformalTransducer_eq_sSup_iff_rankAssoc_eq_minAchievedRank Ψ n z x).mp hEq
    rw [stretchedTransducer_of_eq_sSup _ hEq, imContour_eq_prsContour, prsContour_apply]
    have hUniv : {u' : ℕ | rankAssoc (Ψ n) z (x, y) ∈ (stretchedPRS (Ψ n) z x).carrier u'} =
        Set.univ := by
      ext u'; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, stretchedPRS_carrier,
        stretchedRandomSet_optimalStretch_eq_Icc_max, hRank, Set.mem_Icc]
      exact ⟨one_le_minAchievedRank (Ψ n) z x, le_max_right u' _⟩
    rw [hUniv, probReal_univ]
  · have hNe := mt (conformalTransducer_eq_sSup_iff_rankAssoc_eq_minAchievedRank Ψ n z x).mpr hEq
    have hLtRank : minAchievedRank (Ψ n) z x < rankAssoc (Ψ n) z (x, y) :=
      lt_of_le_of_ne (minAchievedRank_le_rankAssoc (Ψ n) z x y) (Ne.symm hNe)
    rw [stretchedTransducer_of_ne_sSup _ hEq,
      ← imContour_rankAssoc_prefixPRS_eq_conformalTransducer,
      imContour_eq_prsContour, imContour_eq_prsContour, prsContour_apply, prsContour_apply]
    congr 1; ext u'; simp only [Set.mem_ofPred_eq, stretchedPRS_carrier,
      stretchedRandomSet_optimalStretch_eq_Icc_max, Set.mem_Icc, prefixPRS_carrier,
      mem_prefixRandomSet_iff, le_max_iff]; omega
/-- Exact IM–conformal stretching equivalence on upper probabilities for every `A : Set 𝒴`. -/
theorem imUpper_stretchedPRS_eq_sSup_stretchedTransducer (A : Set 𝒴) :
    imUpper (unifRankMeasure (n + 1)) (rankAssoc (Ψ n)) (stretchedPRS (Ψ n) z x) z x A =
      sSup (stretchedTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x '' A) := by
  have := isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
  have hSupp : unifRankMeasure (n + 1) (Finset.Icc 1 (n + 1) : Set ℕ)ᶜ = 0 := by
    rw [unifRankMeasure_def, ← uniformOn_inter_self (Finset.finite_toSet _),
      Set.inter_compl_self, measure_empty]
  rw [imUpper_eq_sSup_imContour_of_finite_nested (unifRankMeasure (n + 1)) (rankAssoc (Ψ n))
    (stretchedPRS (Ψ n) z x) hSupp
    (isNestedFamily_stretchedPRS_image (Ψ n) z x (Finset.Icc 1 (n + 1) : Set ℕ)) z x A,
    funext fun y ↦ imContour_stretchedPRS_eq_stretchedTransducer Ψ n z x y]
end StretchedEquivalence
/-! ### 4. Bundled predictors, validity, and efficiency dominance of stretching -/
/-- Coordinatewise measurability of `(z, x) ↦ conformalTransducer Ψ z x y` for fixed `y : 𝒴`. -/
theorem measurable_conformalTransducer_coord {𝒳 𝒴 β : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β} (hΨ : Measurable (Function.uncurry Ψ))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) (y : 𝒴) :
    Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ conformalTransducer Ψ p.1 p.2 y) :=
  (show (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ conformalTransducer Ψ p.1 p.2 y) =
    (fun q : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ conformalTransducer Ψ q.1 q.2.1 q.2.2) ∘
      fun p ↦ (p.1, p.2, y) by funext p; rfl) ▸
    (measurable_conformalTransducer hΨ hOrd).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
/-- Joint measurability of `(z, x) ↦ sSup (Set.range (conformalTransducer Ψ z x))`. -/
theorem measurable_sSup_conformalTransducer {𝒳 𝒴 β : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Countable 𝒴] [Nonempty 𝒴] [MeasurableSpace β] [LinearOrder β] {n : ℕ}
    {Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β} (hΨ : Measurable (Function.uncurry Ψ))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦
      sSup (Set.range (conformalTransducer Ψ p.1 p.2))) := by
  have hEq : (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (Set.range (conformalTransducer Ψ p.1 p.2))) =
      (fun m : ℕ ↦ ((n + 2 - m : ℕ) : ℝ) / (n + 1)) ∘
        (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ minAchievedRank Ψ p.1 p.2) :=
    funext fun p ↦ sSup_conformalTransducer_eq_of_minAchievedRank Ψ p.1 p.2
  rw [hEq]; exact (measurable_of_countable _).comp (measurable_minAchievedRank hΨ hOrd)
private lemma isUniformlyValidPredictor_of_contour_ge {𝒳 𝒴 β : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSpace β] [LinearOrder β]
    {Ψ : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β} {pred : ProbabilisticPredictor 𝒳 𝒴}
    (hΨ_meas : ∀ n, Measurable (Function.uncurry (Ψ n)))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
    (hΨ_symm : ∀ n ≥ 1, IsSymmetricNonconformity (Ψ n))
    (hLe : ∀ n z x y, conformalTransducer (Ψ n) z x y ≤ pred.contour n z x y) :
    IsUniformlyValidPredictor (exchangeableModels 𝒳 𝒴) pred := by
  rw [isUniformlyValidPredictor_iff]; intro α hα n hn P hP
  have := isProbabilityMeasure_of_mem_exchangeableModels hP
  exact (measureReal_mono fun ω hω ↦ (hLe n _ _ _).trans hω).trans
    (measureReal_conformalTransducer_le (hΨ_symm n hn) (hΨ_meas n) hOrd hP hα)
section AdjustedPredictors
variable {𝒳 𝒴 β : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒴] [Nonempty 𝒴]
variable [MeasurableSpace β] [LinearOrder β] (Ψ : ∀ n : ℕ, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β)
variable (hΨ_meas : ∀ n, Measurable (Function.uncurry (Ψ n)))
variable (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
/-- Consonant probabilistic predictor obtained by Dempster conditioning (`rescaledTransducer`). -/
noncomputable def conditionedConformalPredictor : ProbabilisticPredictor 𝒳 𝒴 :=
  consonantPredictorOfCountable (rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)))
    (fun n z x y ↦ div_nonneg (conformalTransducer_nonneg (Ψ n) z x y)
      (sSup_conformalTransducer_pos (Ψ n) z x).le)
    (fun n z x y ↦ (div_le_one (sSup_conformalTransducer_pos (Ψ n) z x)).mpr
      (le_csSup (bddAbove_range_conformalTransducer (Ψ n) z x) ⟨y, rfl⟩))
    (fun n z x ↦ by
      have hPos := sSup_conformalTransducer_pos (Ψ n) z x
      have hRange : Set.range (rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x) =
          (fun r : ℝ ↦ r / sSup (Set.range (conformalTransducer (Ψ n) z x))) ''
            Set.range (conformalTransducer (Ψ n) z x) := by ext r; simp [rescaledTransducer_apply]
      rw [hRange, sSup_image_div_of_bddAbove (bddAbove_range_conformalTransducer (Ψ n) z x) hPos,
        div_self hPos.ne'])
    (fun n y ↦ (measurable_conformalTransducer_coord (hΨ_meas n) hOrd y).div
      (measurable_sSup_conformalTransducer (hΨ_meas n) hOrd))
@[simp, grind =] theorem conditionedConformalPredictor_upper (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : (conditionedConformalPredictor Ψ hΨ_meas hOrd).upper n z x A =
      sSup (rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x '' A) := rfl
@[simp, grind =] theorem conditionedConformalPredictor_contour (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (y : 𝒴) : (conditionedConformalPredictor Ψ hΨ_meas hOrd).contour n z x y =
      rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x y :=
  consonantPredictorOfCountable_contour _ _ _ _ _ n z x y
/-- `conditionedConformalPredictor` is a consonant probabilistic predictor. -/
theorem isConsonantPredictor_conditionedConformalPredictor :
    IsConsonantPredictor (conditionedConformalPredictor Ψ hΨ_meas hOrd) :=
  isConsonantPredictor_consonantPredictorOfCountable _ _ _ _ _
/-- Conditioning never decreases the unadjusted conformal transducer at any label. -/
theorem conformalTransducer_le_conditionedConformalPredictor_contour (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (y : 𝒴) : conformalTransducer (Ψ n) z x y ≤
      (conditionedConformalPredictor Ψ hΨ_meas hOrd).contour n z x y := by
  have hSupLe : sSup (Set.range (conformalTransducer (Ψ n) z x)) ≤ 1 := csSup_le
    (Set.range_nonempty _) (by rintro _ ⟨y', rfl⟩; exact conformalTransducer_le_one _ _ _ _)
  rw [conditionedConformalPredictor_contour, rescaledTransducer_apply]
  exact le_div_self (conformalTransducer_nonneg (Ψ n) z x y)
    (sSup_conformalTransducer_pos (Ψ n) z x) hSupLe
/-- Consonant probabilistic predictor obtained from `stretchedPRS` (`stretchedTransducer`). -/
noncomputable def stretchedConformalPredictor : ProbabilisticPredictor 𝒳 𝒴 :=
  consonantPredictorOfCountable (stretchedTransducer (fun m ↦ conformalTransducer (Ψ m)))
    (fun n z x y ↦ by classical rw [stretchedTransducer_def]; split_ifs; exacts [zero_le_one,
      conformalTransducer_nonneg (Ψ n) z x y])
    (fun n z x y ↦ by classical rw [stretchedTransducer_def]; split_ifs; exacts [le_rfl,
      conformalTransducer_le_one (Ψ n) z x y])
    (fun n z x ↦ by
      obtain ⟨y₀, hy₀⟩ := (mem_achievedRanks_iff).mp (minAchievedRank_mem_achievedRanks (Ψ n) z x)
      have hy₀Sup := (conformalTransducer_eq_sSup_iff_rankAssoc_eq_minAchievedRank Ψ n z x).mpr hy₀
      have hLe1 : ∀ y : 𝒴,
          stretchedTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x y ≤ 1 := fun y ↦ by
        classical rw [stretchedTransducer_def]; split_ifs
        exacts [le_rfl, conformalTransducer_le_one (Ψ n) z x y]
      have hOne : stretchedTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x y₀ = 1 :=
        stretchedTransducer_of_eq_sSup (fun m ↦ conformalTransducer (Ψ m)) hy₀Sup
      exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hLe1 y))
        (hOne ▸ le_csSup ⟨1, by rintro _ ⟨y, rfl⟩; exact hLe1 y⟩ ⟨y₀, rfl⟩))
    (fun n y ↦ by
      have hCoord := measurable_conformalTransducer_coord (hΨ_meas n) hOrd y
      have hSup := measurable_sSup_conformalTransducer (hΨ_meas n) hOrd
      have hEq0 : {p : (Fin n → 𝒳 × 𝒴) × 𝒳 | conformalTransducer (Ψ n) p.1 p.2 y =
          sSup (Set.range (conformalTransducer (Ψ n) p.1 p.2))} =
          (fun p ↦ conformalTransducer (Ψ n) p.1 p.2 y -
            sSup (Set.range (conformalTransducer (Ψ n) p.1 p.2))) ⁻¹' {0} := by
        ext p; simp [sub_eq_zero]
      exact Measurable.ite (hEq0 ▸ (measurableSet_singleton (0 : ℝ)).preimage (hCoord.sub hSup))
        measurable_const hCoord)
@[simp, grind =] theorem stretchedConformalPredictor_upper (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : (stretchedConformalPredictor Ψ hΨ_meas hOrd).upper n z x A =
      sSup (stretchedTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x '' A) := rfl
@[simp, grind =] theorem stretchedConformalPredictor_contour (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (y : 𝒴) : (stretchedConformalPredictor Ψ hΨ_meas hOrd).contour n z x y =
      stretchedTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x y :=
  consonantPredictorOfCountable_contour _ _ _ _ _ n z x y
/-- `stretchedConformalPredictor` is a consonant probabilistic predictor. -/
theorem isConsonantPredictor_stretchedConformalPredictor :
    IsConsonantPredictor (stretchedConformalPredictor Ψ hΨ_meas hOrd) :=
  isConsonantPredictor_consonantPredictorOfCountable _ _ _ _ _
/-- Stretching never decreases the unadjusted conformal transducer at any label `y`. -/
theorem conformalTransducer_le_stretchedConformalPredictor_contour (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (y : 𝒴) : conformalTransducer (Ψ n) z x y ≤
      (stretchedConformalPredictor Ψ hΨ_meas hOrd).contour n z x y := by
  classical rw [stretchedConformalPredictor_contour, stretchedTransducer_def]; split_ifs
  exacts [conformalTransducer_le_one (Ψ n) z x y, le_rfl]
section SymmetricValidity
variable {Ψ} (hΨ_symm : ∀ n ≥ 1, IsSymmetricNonconformity (Ψ n))
include hΨ_symm
/-- Uniform predictive validity of `conditionedConformalPredictor` over `exchangeableModels 𝒳 𝒴`. -/
theorem isUniformlyValidPredictor_conditionedConformalPredictor : IsUniformlyValidPredictor
    (exchangeableModels 𝒳 𝒴) (conditionedConformalPredictor Ψ hΨ_meas hOrd) :=
  isUniformlyValidPredictor_of_contour_ge hΨ_meas hOrd hΨ_symm
    (conformalTransducer_le_conditionedConformalPredictor_contour Ψ hΨ_meas hOrd)
/-- Marginal predictive validity of `conditionedConformalPredictor` over `exchangeableModels`. -/
theorem isValidPredictor_conditionedConformalPredictor [MeasurableSingletonClass 𝒴] :
    IsValidPredictor (exchangeableModels 𝒳 𝒴) (conditionedConformalPredictor Ψ hΨ_meas hOrd) :=
  (isUniformlyValidPredictor_conditionedConformalPredictor hΨ_meas hOrd hΨ_symm).isValidPredictor
    fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels
/-- `conditionedConformalPredictor` avoids one-sided contraction over `exchangeableModels 𝒳 𝒴`. -/
theorem not_hasOneSidedContraction_conditionedConformalPredictor [Nonempty 𝒳]
    [MeasurableSingletonClass 𝒴] : ¬ HasOneSidedContraction (exchangeableModels 𝒳 𝒴)
      (conditionedConformalPredictor Ψ hΨ_meas hOrd) :=
  (isValidPredictor_conditionedConformalPredictor
    hΨ_meas hOrd hΨ_symm).not_hasOneSidedContraction_exchangeableModels
/-- `conditionedConformalPredictor` avoids sure loss over `exchangeableModels 𝒳 𝒴`. -/
theorem not_hasSureLoss_conditionedConformalPredictor [Nonempty 𝒳] [MeasurableSingletonClass 𝒴] :
    ¬ HasSureLoss (exchangeableModels 𝒳 𝒴) (conditionedConformalPredictor Ψ hΨ_meas hOrd) :=
  (isValidPredictor_conditionedConformalPredictor
    hΨ_meas hOrd hΨ_symm).not_hasSureLoss_exchangeableModels
/-- Prediction sets of `conditionedConformalPredictor` achieve nominal `1 - α` coverage. -/
theorem isValidPredictionSetFamily_conditionedConformalPredictor : IsValidPredictionSetFamily
    (exchangeableModels 𝒳 𝒴) (conditionedConformalPredictor Ψ hΨ_meas hOrd).predictionSet :=
  (isUniformlyValidPredictor_conditionedConformalPredictor
    hΨ_meas hOrd hΨ_symm).isValidPredictionSetFamily
    fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels
/-- Uniform predictive validity of `stretchedConformalPredictor` over `exchangeableModels 𝒳 𝒴`. -/
theorem isUniformlyValidPredictor_stretchedConformalPredictor : IsUniformlyValidPredictor
    (exchangeableModels 𝒳 𝒴) (stretchedConformalPredictor Ψ hΨ_meas hOrd) :=
  isUniformlyValidPredictor_of_contour_ge hΨ_meas hOrd hΨ_symm
    (conformalTransducer_le_stretchedConformalPredictor_contour Ψ hΨ_meas hOrd)
/-- Marginal predictive validity of `stretchedConformalPredictor` over `exchangeableModels 𝒳 𝒴`. -/
theorem isValidPredictor_stretchedConformalPredictor [MeasurableSingletonClass 𝒴] :
    IsValidPredictor (exchangeableModels 𝒳 𝒴) (stretchedConformalPredictor Ψ hΨ_meas hOrd) :=
  (isUniformlyValidPredictor_stretchedConformalPredictor hΨ_meas hOrd hΨ_symm).isValidPredictor
    fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels
/-- `stretchedConformalPredictor` avoids one-sided contraction over `exchangeableModels 𝒳 𝒴`. -/
theorem not_hasOneSidedContraction_stretchedConformalPredictor [Nonempty 𝒳]
    [MeasurableSingletonClass 𝒴] : ¬ HasOneSidedContraction (exchangeableModels 𝒳 𝒴)
      (stretchedConformalPredictor Ψ hΨ_meas hOrd) :=
  (isValidPredictor_stretchedConformalPredictor
    hΨ_meas hOrd hΨ_symm).not_hasOneSidedContraction_exchangeableModels
/-- `stretchedConformalPredictor` avoids sure loss over `exchangeableModels 𝒳 𝒴`. -/
theorem not_hasSureLoss_stretchedConformalPredictor [Nonempty 𝒳] [MeasurableSingletonClass 𝒴] :
    ¬ HasSureLoss (exchangeableModels 𝒳 𝒴) (stretchedConformalPredictor Ψ hΨ_meas hOrd) :=
  (isValidPredictor_stretchedConformalPredictor
    hΨ_meas hOrd hΨ_symm).not_hasSureLoss_exchangeableModels
/-- Prediction sets of `stretchedConformalPredictor` achieve nominal `1 - α` coverage. -/
theorem isValidPredictionSetFamily_stretchedConformalPredictor : IsValidPredictionSetFamily
    (exchangeableModels 𝒳 𝒴) (stretchedConformalPredictor Ψ hΨ_meas hOrd).predictionSet :=
  (isUniformlyValidPredictor_stretchedConformalPredictor
    hΨ_meas hOrd hΨ_symm).isValidPredictionSetFamily
    fun _ ↦ isProbabilityMeasure_of_mem_exchangeableModels
end SymmetricValidity
/-- Pointwise contour dominance of `stretchedConformalPredictor` over conditioning. -/
theorem stretchedConformalPredictor_contour_le_conditioned (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (y : 𝒴) : (stretchedConformalPredictor Ψ hΨ_meas hOrd).contour n z x y ≤
      (conditionedConformalPredictor Ψ hΨ_meas hOrd).contour n z x y := by
  have hPos := sSup_conformalTransducer_pos (Ψ n) z x
  by_cases hEq : conformalTransducer (Ψ n) z x y = sSup (Set.range (conformalTransducer (Ψ n) z x))
  · rw [stretchedConformalPredictor_contour, conditionedConformalPredictor_contour,
      rescaledTransducer_apply, stretchedTransducer_of_eq_sSup _ hEq, hEq, div_self hPos.ne']
  · rw [stretchedConformalPredictor_contour, stretchedTransducer_of_ne_sSup _ hEq]
    exact conformalTransducer_le_conditionedConformalPredictor_contour Ψ hΨ_meas hOrd n z x y
/-- Strict contour dominance on non-modal labels under conflict (`sSup … < 1`). -/
theorem stretchedConformalPredictor_contour_lt_conditioned {n : ℕ} {z : Fin n → 𝒳 × 𝒴} {x : 𝒳}
    {y : 𝒴}
    (hy : conformalTransducer (Ψ n) z x y < sSup (Set.range (conformalTransducer (Ψ n) z x)))
    (hSupLt : sSup (Set.range (conformalTransducer (Ψ n) z x)) < 1) :
    (stretchedConformalPredictor Ψ hΨ_meas hOrd).contour n z x y <
      (conditionedConformalPredictor Ψ hΨ_meas hOrd).contour n z x y := by
  have hPosY : 0 < conformalTransducer (Ψ n) z x y :=
    lt_of_lt_of_le (by positivity) (one_div_le_conformalTransducer (Ψ n) z x y)
  rw [stretchedConformalPredictor_contour, conditionedConformalPredictor_contour,
    stretchedTransducer_of_ne_sSup _ hy.ne, rescaledTransducer_apply,
    lt_div_iff₀ (sSup_conformalTransducer_pos (Ψ n) z x)]
  exact (mul_lt_mul_of_pos_left hSupLt hPosY).trans_eq (mul_one _)
/-- For every threshold `α < 1`, the prediction set of `stretchedConformalPredictor` is nonempty. -/
theorem predictionSet_stretchedConformalPredictor_nonempty (n : ℕ) {α : ℝ} (hα : α < 1)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    ((stretchedConformalPredictor Ψ hΨ_meas hOrd).predictionSet n α z x).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := (mem_achievedRanks_iff).mp (minAchievedRank_mem_achievedRanks (Ψ n) z x)
  have hy₀Sup := (conformalTransducer_eq_sSup_iff_rankAssoc_eq_minAchievedRank Ψ n z x).mpr hy₀
  refine ⟨y₀, ?_⟩; rw [ProbabilisticPredictor.mem_predictionSet_iff,
    stretchedConformalPredictor_contour, stretchedTransducer_of_eq_sSup _ hy₀Sup]; exact hα
/-- For every `α < 1`, the prediction set of `conditionedConformalPredictor` is nonempty. -/
theorem predictionSet_conditionedConformalPredictor_nonempty (n : ℕ) {α : ℝ} (hα : α < 1)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    ((conditionedConformalPredictor Ψ hΨ_meas hOrd).predictionSet n α z x).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := predictionSet_stretchedConformalPredictor_nonempty Ψ hΨ_meas hOrd n hα z x
  exact ⟨y₀, (ProbabilisticPredictor.mem_predictionSet_iff.mp hy₀).trans_le
    (stretchedConformalPredictor_contour_le_conditioned Ψ hΨ_meas hOrd n z x y₀)⟩
/-- At every level `α`, the stretched prediction set is contained in the conditioned one. -/
theorem predictionSet_stretchedConformalPredictor_subset_conditioned (n : ℕ) (α : ℝ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    (stretchedConformalPredictor Ψ hΨ_meas hOrd).predictionSet n α z x ⊆
      (conditionedConformalPredictor Ψ hΨ_meas hOrd).predictionSet n α z x := fun y hy ↦
  (ProbabilisticPredictor.mem_predictionSet_iff.mp hy).trans_le
    (stretchedConformalPredictor_contour_le_conditioned Ψ hΨ_meas hOrd n z x y)
/-- At every level `α`, the stretched prediction set has cardinality at most the conditioned one. -/
theorem card_predictionSet_stretchedConformalPredictor_le_conditioned (n : ℕ) (α : ℝ)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    Nat.card ((stretchedConformalPredictor Ψ hΨ_meas hOrd).predictionSet n α z x) ≤
      Nat.card ((conditionedConformalPredictor Ψ hΨ_meas hOrd).predictionSet n α z x) :=
  Nat.card_mono (Set.toFinite _)
    (predictionSet_stretchedConformalPredictor_subset_conditioned Ψ hΨ_meas hOrd n α z x)
/-- For every assertion `A : Set 𝒴`, `stretchedConformalPredictor.upper ≤ conditioned.upper`. -/
theorem stretchedConformalPredictor_upper_le_conditioned (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : (stretchedConformalPredictor Ψ hΨ_meas hOrd).upper n z x A ≤
      (conditionedConformalPredictor Ψ hΨ_meas hOrd).upper n z x A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · have hBdd : BddAbove (rescaledTransducer (fun m ↦ conformalTransducer (Ψ m)) n z x '' A) :=
      ⟨1, Set.forall_mem_image.2 fun y _ ↦ (div_le_one (sSup_conformalTransducer_pos (Ψ n) z x)).mpr
        (le_csSup (bddAbove_range_conformalTransducer (Ψ n) z x) ⟨y, rfl⟩)⟩
    rw [stretchedConformalPredictor_upper, conditionedConformalPredictor_upper]
    refine csSup_le (hAne.image _) (Set.forall_mem_image.2 fun y hy ↦ ?_)
    have hLe := stretchedConformalPredictor_contour_le_conditioned Ψ hΨ_meas hOrd n z x y
    rw [stretchedConformalPredictor_contour, conditionedConformalPredictor_contour] at hLe
    exact hLe.trans (le_csSup hBdd ⟨y, hy, rfl⟩)
/-- For every assertion `A : Set 𝒴`, `conditionedConformalPredictor.lower ≤ stretched.lower`. -/
theorem conditionedConformalPredictor_lower_le_stretched (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : (conditionedConformalPredictor Ψ hΨ_meas hOrd).lower n z x A ≤
      (stretchedConformalPredictor Ψ hΨ_meas hOrd).lower n z x A := by
  rw [ProbabilisticPredictor.lower_def, ProbabilisticPredictor.lower_def]
  linarith [stretchedConformalPredictor_upper_le_conditioned Ψ hΨ_meas hOrd n z x Aᶜ]
/-- For every assertion `A : Set 𝒴`, `stretchedConformalPredictor` has smaller `dontKnowGap`. -/
theorem stretchedConformalPredictor_dontKnowGap_le_conditioned (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (A : Set 𝒴) : (stretchedConformalPredictor Ψ hΨ_meas hOrd).dontKnowGap n z x A ≤
      (conditionedConformalPredictor Ψ hΨ_meas hOrd).dontKnowGap n z x A := by
  rw [ProbabilisticPredictor.dontKnowGap_def, ProbabilisticPredictor.dontKnowGap_def]
  linarith [stretchedConformalPredictor_upper_le_conditioned Ψ hΨ_meas hOrd n z x A,
    conditionedConformalPredictor_lower_le_stretched Ψ hΨ_meas hOrd n z x A]
end AdjustedPredictors
/-! ### 5. Concrete 1-nearest-neighbor classification predictors and Euclidean specialization -/
section NearestNeighborClassification
variable (𝒳 𝒴 : Type*) [PseudoEMetricSpace 𝒳] [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳]
  [SecondCountableTopology 𝒳] [MeasurableSpace 𝒴] [Finite 𝒴] [Nonempty 𝒴]
  [MeasurableSingletonClass 𝒴]
/-- Concrete Dempster-conditioned 1-nearest-neighbor probabilistic classifier. -/
noncomputable def nnConditionedPredictor : ProbabilisticPredictor 𝒳 𝒴 :=
  conditionedConformalPredictor (fun _ ↦ nnNonconformityScoreReal)
    (fun _ ↦ measurable_nnNonconformityScoreReal) measurableSet_lt_real_prod
theorem nnConditionedPredictor_def : nnConditionedPredictor 𝒳 𝒴 =
    conditionedConformalPredictor (fun _ ↦ nnNonconformityScoreReal)
      (fun _ ↦ measurable_nnNonconformityScoreReal) measurableSet_lt_real_prod := rfl
/-- Concrete stretched 1-nearest-neighbor probabilistic classifier. -/
noncomputable def nnStretchedPredictor : ProbabilisticPredictor 𝒳 𝒴 :=
  stretchedConformalPredictor (fun _ ↦ nnNonconformityScoreReal)
    (fun _ ↦ measurable_nnNonconformityScoreReal) measurableSet_lt_real_prod
theorem nnStretchedPredictor_def : nnStretchedPredictor 𝒳 𝒴 =
    stretchedConformalPredictor (fun _ ↦ nnNonconformityScoreReal)
      (fun _ ↦ measurable_nnNonconformityScoreReal) measurableSet_lt_real_prod := rfl
/-- `nnConditionedPredictor 𝒳 𝒴` is a consonant probabilistic predictor. -/
theorem isConsonantPredictor_nnConditionedPredictor :
    IsConsonantPredictor (nnConditionedPredictor 𝒳 𝒴) :=
  isConsonantPredictor_conditionedConformalPredictor _ _ _
/-- `nnStretchedPredictor 𝒳 𝒴` is a consonant probabilistic predictor. -/
theorem isConsonantPredictor_nnStretchedPredictor :
    IsConsonantPredictor (nnStretchedPredictor 𝒳 𝒴) :=
  isConsonantPredictor_stretchedConformalPredictor _ _ _
/-- `nnConditionedPredictor 𝒳 𝒴` is uniformly valid over `exchangeableModels 𝒳 𝒴`. -/
theorem isUniformlyValidPredictor_nnConditionedPredictor :
    IsUniformlyValidPredictor (exchangeableModels 𝒳 𝒴) (nnConditionedPredictor 𝒳 𝒴) :=
  isUniformlyValidPredictor_conditionedConformalPredictor _ _
    fun _ _ ↦ isSymmetricNonconformity_nnNonconformityScoreReal
/-- `nnStretchedPredictor 𝒳 𝒴` is uniformly valid over `exchangeableModels 𝒳 𝒴`. -/
theorem isUniformlyValidPredictor_nnStretchedPredictor :
    IsUniformlyValidPredictor (exchangeableModels 𝒳 𝒴) (nnStretchedPredictor 𝒳 𝒴) :=
  isUniformlyValidPredictor_stretchedConformalPredictor _ _
    fun _ _ ↦ isSymmetricNonconformity_nnNonconformityScoreReal
/-- Prediction sets of `nnStretchedPredictor 𝒳 𝒴` achieve nominal `1 - α` coverage. -/
theorem isValidPredictionSetFamily_nnStretchedPredictor : IsValidPredictionSetFamily
    (exchangeableModels 𝒳 𝒴) (nnStretchedPredictor 𝒳 𝒴).predictionSet :=
  isValidPredictionSetFamily_stretchedConformalPredictor _ _
    fun _ _ ↦ isSymmetricNonconformity_nnNonconformityScoreReal
/-- `nnStretchedPredictor` dominates `nnConditionedPredictor` in Dempster `dontKnowGap`. -/
theorem nnStretchedPredictor_dontKnowGap_le_nnConditionedPredictor (n : ℕ) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (A : Set 𝒴) : (nnStretchedPredictor 𝒳 𝒴).dontKnowGap n z x A ≤
      (nnConditionedPredictor 𝒳 𝒴).dontKnowGap n z x A :=
  stretchedConformalPredictor_dontKnowGap_le_conditioned _ _ _ n z x A
end NearestNeighborClassification
/-- Concrete Euclidean `k`-class 1-NN classification theorem on `EuclideanSpace ℝ (Fin d)` and
`Fin k` (`k ≠ 0`), inhabited by a continuous-feature × uniform-label i.i.d. product law. -/
theorem euclidean_nnStretchedPredictor_valid_and_inhabited (d k : ℕ) [NeZero k] :
    IsConsonantPredictor (nnStretchedPredictor (EuclideanSpace ℝ (Fin d)) (Fin k)) ∧
      IsUniformlyValidPredictor (exchangeableModels (EuclideanSpace ℝ (Fin d)) (Fin k))
        (nnStretchedPredictor (EuclideanSpace ℝ (Fin d)) (Fin k)) ∧
      IsValidPredictionSetFamily (exchangeableModels (EuclideanSpace ℝ (Fin d)) (Fin k))
        (nnStretchedPredictor (EuclideanSpace ℝ (Fin d)) (Fin k)).predictionSet ∧
      (∃ P ∈ exchangeableModels (EuclideanSpace ℝ (Fin d)) (Fin k),
        ∃ μX : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μX ∧
          P = Measure.infinitePi
            (fun _ : ℕ ↦ μX.prod (uniformOn (Set.univ : Set (Fin k))))) := by
  refine ⟨isConsonantPredictor_nnStretchedPredictor _ _,
    isUniformlyValidPredictor_nnStretchedPredictor _ _,
    isValidPredictionSetFamily_nnStretchedPredictor _ _, ?_⟩
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let μX : Measure (EuclideanSpace ℝ (Fin d)) :=
    (Measure.pi fun _ : Fin d ↦ ν).map (WithLp.toLp 2)
  have hμX : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply (WithLp.measurable_toLp 2 _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact ⟨_, infinitePi_mem_exchangeableModels (μX.prod (uniformOn (Set.univ : Set (Fin k)))),
    μX, hμX, rfl⟩
/-! ### 6. Concrete 1-NN conflict witness and explicit 39-observation alligator benchmark -/
private lemma unifRankMeasure_real_of_iff_Icc {m a b : ℕ} {p : ℕ → Prop}
    (h : ∀ u', 1 ≤ u' → u' ≤ m → (p u' ↔ a ≤ u' ∧ u' ≤ b))
    (ha : 1 ≤ a := by omega) (hb : b ≤ m := by omega) :
    (unifRankMeasure m).real {u' : ℕ | p u'} = ((b + 1 - a : ℕ) : ℝ) / m := by
  classical
  let S : Finset ℕ := Finset.Icc 1 m; let T : Finset ℕ := Finset.Icc a b
  have hInter : (S : Set ℕ) ∩ {u' : ℕ | p u'} = (S : Set ℕ) ∩ (T : Set ℕ) := by
    ext u'; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq, S, T]
    exact ⟨fun ⟨h1m, hp⟩ ↦ ⟨h1m, (h u' h1m.1 h1m.2).mp hp⟩,
      fun ⟨h1m, hab⟩ ↦ ⟨h1m, (h u' h1m.1 h1m.2).mpr hab⟩⟩
  have hST : S ∩ T = T := Finset.inter_eq_right.mpr fun u' hu' ↦ by
    simp only [Finset.mem_Icc, S, T] at hu' ⊢; exact ⟨ha.trans hu'.1, hu'.2.trans hb⟩
  rw [measureReal_def, unifRankMeasure_def, ← uniformOn_inter_self S.finite_toSet, hInter,
    uniformOn_inter_self S.finite_toSet, uniformOn_apply_finset, hST, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [S, T, Nat.card_Icc, add_tsub_cancel_right]
private def natDist (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b
private def nnNatMin? {m : ℕ} (q : Fin 3 → Fin 3 → Bool) (p : Fin (m + 1) → ℕ × Fin 3)
    (i : Fin (m + 1)) : Option ℕ :=
  (((List.finRange (m + 1)).filter fun j ↦ decide (j ≠ i) && q (p j).2 (p i).2).map
    fun j ↦ natDist (p j).1 (p i).1).min?
private def nnLtBool : Option ℕ → Option ℕ → ℕ → ℕ → Bool
  | some s, some d, sL, dL => decide (s = 0 ∨ (d ≠ 0 ∧ s * dL < sL * d))
  | none, some _, _, _ => false
  | _, none, _, _ => true
private noncomputable def optNatHundredth : Option ℕ → ℝ≥0∞
  | none => ⊤ | some d => (d : ℝ≥0∞) / 100
private lemma edist_natCast_div_hundred (a b : ℕ) :
    edist ((a : ℝ) / 100) ((b : ℝ) / 100) = (natDist a b : ℝ≥0∞) / 100 := by
  have habs : |(a : ℝ) / 100 - (b : ℝ) / 100| = (natDist a b : ℝ) / 100 := by
    dsimp only [natDist]; split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr (by gcongr)), Nat.cast_sub h]; ring
    · have hle : b ≤ a := le_of_not_ge h
      rw [abs_of_nonneg (sub_nonneg.mpr (by gcongr)), Nat.cast_sub hle]; ring
  rw [edist_dist, Real.dist_eq, habs, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
private lemma sInf_edist_removeNth_scaled {m : ℕ} (q : Fin 3 → Fin 3 → Bool)
    (p : Fin (m + 1) → ℕ × Fin 3) (i : Fin (m + 1)) :
    let z : Fin (m + 1) → ℝ × Fin 3 := fun k ↦ (((p k).1 : ℝ) / 100, (p k).2)
    sInf ((fun j : Fin m ↦ edist (i.removeNth z j).1 (z i).1) ''
      {j : Fin m | q (i.removeNth z j).2 (z i).2 = true}) =
      optNatHundredth (nnNatMin? q p i) := by
  intro z
  let xs := ((List.finRange (m + 1)).filter fun k ↦ decide (k ≠ i) && q (p k).2 (p i).2).map
    fun k ↦ natDist (p k).1 (p i).1
  have hmem_xs : ∀ j : Fin m, q (p (i.succAbove j)).2 (p i).2 = true →
      natDist (p (i.succAbove j)).1 (p i).1 ∈ xs := fun j hq ↦
    List.mem_map.mpr ⟨i.succAbove j, List.mem_filter.mpr ⟨List.mem_finRange _,
      by simp [Fin.succAbove_ne, hq]⟩, rfl⟩
  change _ = optNatHundredth xs.min?; rcases hmin : xs.min? with _ | d
  · have hnil : xs = [] := List.min?_eq_none_iff.mp hmin
    have hEmpty : {j : Fin m | q (i.removeNth z j).2 (z i).2 = true} = ∅ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Fin.removeNth_apply]
      exact fun hq ↦ List.not_mem_nil (hnil ▸ hmem_xs j hq)
    simp [hEmpty, optNatHundredth]
  · obtain ⟨hd_mem, hd_le⟩ := List.min?_eq_some_iff.mp hmin
    obtain ⟨k, hk_flt, hdist⟩ := List.mem_map.mp hd_mem
    obtain ⟨_, hk_cond⟩ := List.mem_filter.mp hk_flt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_cond
    obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hk_cond.1
    refine le_antisymm (sInf_le ⟨j₀, by simpa [Fin.removeNth_apply, z] using hk_cond.2,
      by simp [Fin.removeNth_apply, z, edist_natCast_div_hundred, hdist, optNatHundredth]⟩)
      (le_sInf ?_)
    rintro _ ⟨j, hj, rfl⟩; simp only [Set.mem_ofPred_eq, Fin.removeNth_apply, z] at hj ⊢
    rw [edist_natCast_div_hundred, optNatHundredth]; gcongr; exact_mod_cast hd_le _ (hmem_xs j hj)
private lemma optNatHundredth_div_lt_iff {sL dL : ℕ} (hsL : sL ≠ 0) (hdL : dL ≠ 0) :
    ∀ oi di : Option ℕ, optNatHundredth oi / optNatHundredth di <
      optNatHundredth (some sL) / optNatHundredth (some dL) ↔ nnLtBool oi di sL dL = true := by
  have hCancel : ∀ a b : ℝ≥0∞, (a / 100) / (b / 100) = a / b := fun a b ↦ by
    simp only [div_eq_mul_inv]; rw [← div_eq_mul_inv (a * _), ← div_eq_mul_inv a]
    exact ENNReal.mul_div_mul_right a b (by simp) (by simp)
  have hRpos : (0 : ℝ≥0∞) < (sL : ℝ≥0∞) / (dL : ℝ≥0∞) :=
    ENNReal.div_pos (Nat.cast_ne_zero.mpr hsL) (ENNReal.natCast_ne_top dL)
  have hRtop : (sL : ℝ≥0∞) / (dL : ℝ≥0∞) < ⊤ :=
    ENNReal.div_lt_top (ENNReal.natCast_ne_top sL) (Nat.cast_ne_zero.mpr hdL)
  rintro (_ | s) (_ | d) <;> dsimp only [optNatHundredth, nnLtBool] <;> rw [hCancel]
  · simp [hRpos]
  · rw [ENNReal.top_div_of_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top d) (by simp))]
    simp [not_lt_of_gt hRtop]
  · simp [hRpos]
  · rw [hCancel, decide_eq_true_eq]; rcases eq_or_ne s 0 with rfl | hs0
    · simp [hRpos]
    · rcases eq_or_ne d 0 with rfl | hd0
      · rw [Nat.cast_zero, ENNReal.div_zero (Nat.cast_ne_zero.mpr hs0)]
        simp [not_lt_of_gt hRtop, hs0]
      · have hd' : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        have hdL' : (dL : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hdL
        simp only [hs0, hd0, ne_eq, not_false_eq_true, false_or, true_and]
        change ((s : ℝ≥0) : ℝ≥0∞) / (d : ℝ≥0) < (sL : ℝ≥0) / (dL : ℝ≥0) ↔ _
        rw [← ENNReal.coe_div hd', ← ENNReal.coe_div hdL', ENNReal.coe_lt_coe,
          div_lt_div_iff₀ (pos_iff_ne_zero.mpr hd') (pos_iff_ne_zero.mpr hdL')]
        norm_cast
private def augPairs {m : ℕ} (v : Vector (ℕ × Fin 3) m) (xCm : ℕ) (c : Fin 3)
    (i : Fin (m + 1)) : ℕ × Fin 3 :=
  if h : i.val < m then v[i.val] else (xCm, c)
private lemma rankAssoc_scaled_eq {m : ℕ} (v : Vector (ℕ × Fin 3) m) {z : Fin m → ℝ × Fin 3}
    (hz : ∀ j : Fin m, z j = ((v[j].1 : ℝ) / 100, v[j].2)) {x : ℝ} (xCm : ℕ)
    (hx : x = (xCm : ℝ) / 100) (c : Fin 3) (sL dL : ℕ) (hsL : sL ≠ 0) (hdL : dL ≠ 0)
    (hSameL : nnNatMin? (· == ·) (augPairs v xCm c) (Fin.last m) = some sL)
    (hDiffL : nnNatMin? (· != ·) (augPairs v xCm c) (Fin.last m) = some dL) :
    rankAssoc nnNonconformityScoreReal z (x, c) =
      1 + ((List.finRange (m + 1)).filter fun i ↦
        nnLtBool (nnNatMin? (· == ·) (augPairs v xCm c) i)
          (nnNatMin? (· != ·) (augPairs v xCm c) i) sL dL).length := by
  let p := augPairs v xCm c
  let w : Fin (m + 1) → ℝ × Fin 3 := fun k ↦ (((p k).1 : ℝ) / 100, (p k).2)
  have hSnoc : Fin.snoc z (x, c) = w := by
    ext k : 1; refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [Fin.snoc_last]; simp [w, p, augPairs, hx]
    · simp [w, p, augPairs, hz, Fin.val_castSucc]
  have hScore : ∀ i : Fin (m + 1), nnNonconformityScore (i.removeNth w) (w i) =
      optNatHundredth (nnNatMin? (· == ·) p i) / optNatHundredth (nnNatMin? (· != ·) p i) :=
    fun i ↦ by
      rw [nnNonconformityScore_def, nnSameDist_def, nnDiffDist_def]
      exact congrArg₂ (· / ·)
        (by simpa only [beq_iff_eq] using sInf_edist_removeNth_scaled (· == ·) p i)
        (by simpa only [bne_iff_ne] using sInf_edist_removeNth_scaled (· != ·) p i)
  rw [rankAssoc_apply, hSnoc, ascendingRank_nnNonconformityScoreReal,
    ascendingRank_eq_one_add_card_filter]; congr 1
  have hFilt : (Finset.univ.filter fun i : Fin (m + 1) ↦
      nonconformityVec nnNonconformityScore w i <
        nonconformityVec nnNonconformityScore w (Fin.last m)) =
      Finset.univ.filter fun i : Fin (m + 1) ↦
        nnLtBool (nnNatMin? (· == ·) p i) (nnNatMin? (· != ·) p i) sL dL = true := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonconformityVec_apply, hScore]
    dsimp only [p]; rw [hSameL, hDiffL, optNatHundredth_div_lt_iff hsL hdL]
  rw [hFilt, ← List.toFinset_finRange, ← List.toFinset_filter,
    List.toFinset_card_of_nodup ((List.nodup_finRange (m + 1)).filter _)]
/-- Concrete 1-NN conflict witness on `𝒳 = ℝ`, `𝒴 = Fin 3`, `n = 6`: duplicate same-class training
pairs yield `T_i = 0` while `(5, y)` has strictly positive 1-NN score for all `y : Fin 3`, forcing
`minAchievedRank = 7 > 1`, conflict probability `6 / 7`, and `sSup conformalTransducer = 1 / 7`. -/
theorem exists_nnNonconformityScore_conflict :
    ∃ (z : Fin 6 → ℝ × Fin 3) (x : ℝ),
      (∀ y : Fin 3, rankAssoc nnNonconformityScoreReal z (x, y) = 7) ∧
      achievedRanks nnNonconformityScoreReal z x = {7} ∧
      minAchievedRank nnNonconformityScoreReal z x = 7 ∧
      (unifRankMeasure 7).real {u' : ℕ |
        imCombinedFocal (rankAssoc nnNonconformityScoreReal) z x (prefixRandomSet u') = ∅} = 6 / 7 ∧
      sSup (Set.range (conformalTransducer nnNonconformityScoreReal z x)) = 1 / 7 := by
  let v : Vector (ℕ × Fin 3) 6 :=
    #v[(0, 0), (0, 0), (1000, 1), (1000, 1), (2000, 2), (2000, 2)]
  let z : Fin 6 → ℝ × Fin 3 := fun j ↦ ((v[j].1 : ℝ) / 100, v[j].2)
  have hRank : ∀ y : Fin 3, rankAssoc nnNonconformityScoreReal z (5, y) = 7 := fun y ↦ by
    fin_cases y
    · exact (rankAssoc_scaled_eq v (fun _ ↦ rfl) 500 (by norm_num) 0 500 500
        (by decide) (by decide) (by decide) (by decide)).trans (by decide)
    · exact (rankAssoc_scaled_eq v (fun _ ↦ rfl) 500 (by norm_num) 1 500 500
        (by decide) (by decide) (by decide) (by decide)).trans (by decide)
    · exact (rankAssoc_scaled_eq v (fun _ ↦ rfl) 500 (by norm_num) 2 1500 500
        (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  have hAch : achievedRanks nnNonconformityScoreReal z 5 = {7} := by
    ext u; simp only [mem_achievedRanks_iff, Set.mem_singleton_iff, hRank, exists_const, eq_comm]
  have hMin : minAchievedRank nnNonconformityScoreReal z 5 = 7 := by
    rw [minAchievedRank_def, hAch, csInf_singleton]
  refine ⟨z, 5, hRank, hAch, hMin, ?_, ?_⟩
  · rw [unifRankMeasure_real_of_iff_Icc (a := 1) (b := 6) fun u' _ _ ↦ by
      rw [imCombinedFocal_prefixRandomSet_eq_empty_iff, hMin]; omega]; norm_num
  · rw [sSup_conformalTransducer_eq_of_minAchievedRank, hMin]; norm_num
/-- Centimeter-length and three-category primary food-choice pairs (`0` for invertebrates, `1` for
fish, `2` for other) for the 39-observation male alligator dataset. -/
def alligatorPairsCm : Vector (ℕ × Fin 3) 39 :=
  #v[(130, 0), (132, 1), (132, 1), (140, 1), (142, 0), (142, 1), (147, 0), (147, 1), (150, 0),
     (152, 0), (163, 0), (165, 2), (165, 2), (165, 0), (165, 1), (168, 1), (170, 0), (173, 2),
     (178, 1), (178, 2), (180, 1), (185, 1), (193, 0), (193, 1), (198, 0), (203, 1), (203, 1),
     (231, 1), (236, 1), (246, 1), (325, 2), (328, 2), (333, 1), (356, 1), (358, 1), (366, 1),
     (368, 2), (371, 1), (389, 1)]
theorem alligatorPairsCm_def : alligatorPairsCm =
    #v[(130, 0), (132, 1), (132, 1), (140, 1), (142, 0), (142, 1), (147, 0), (147, 1), (150, 0),
       (152, 0), (163, 0), (165, 2), (165, 2), (165, 0), (165, 1), (168, 1), (170, 0), (173, 2),
       (178, 1), (178, 2), (180, 1), (185, 1), (193, 0), (193, 1), (198, 0), (203, 1), (203, 1),
       (231, 1), (236, 1), (246, 1), (325, 2), (328, 2), (333, 1), (356, 1), (358, 1), (366, 1),
       (368, 2), (371, 1), (389, 1)] := rfl
/-- Meter-length and three-category food-choice observations `(length_m, choice) : ℝ × Fin 3` for
the 39-observation alligator dataset obtained by scaling `alligatorPairsCm` by `1 / 100`. -/
noncomputable def alligatorData (i : Fin 39) : ℝ × Fin 3 :=
  ((alligatorPairsCm[i].1 : ℝ) / 100, alligatorPairsCm[i].2)
theorem alligatorData_def :
    alligatorData = fun i ↦ ((alligatorPairsCm[i].1 : ℝ) / 100, alligatorPairsCm[i].2) := rfl
@[simp, grind =] theorem alligatorData_apply (i : Fin 39) :
    alligatorData i = ((alligatorPairsCm[i].1 : ℝ) / 100, alligatorPairsCm[i].2) := rfl
/-- Exact 1-NN ascending rank at length `2` for choice `0` (invertebrates) on `alligatorData`. -/
theorem rankAssoc_alligatorData_zero :
    rankAssoc nnNonconformityScoreReal alligatorData (2, 0) = 16 :=
  (rankAssoc_scaled_eq alligatorPairsCm alligatorData_apply 200 (by norm_num) 0 2 3
    (by decide) (by decide) (by decide) (by decide)).trans (by decide)
/-- Exact 1-NN ascending rank at length `2` for choice `1` (fish) on `alligatorData`. -/
theorem rankAssoc_alligatorData_one :
    rankAssoc nnNonconformityScoreReal alligatorData (2, 1) = 21 :=
  (rankAssoc_scaled_eq alligatorPairsCm alligatorData_apply 200 (by norm_num) 1 3 2
    (by decide) (by decide) (by decide) (by decide)).trans (by decide)
/-- Exact 1-NN ascending rank at length `2` for choice `2` (other) on `alligatorData`. -/
theorem rankAssoc_alligatorData_two :
    rankAssoc nnNonconformityScoreReal alligatorData (2, 2) = 29 :=
  (rankAssoc_scaled_eq alligatorPairsCm alligatorData_apply 200 (by norm_num) 2 22 2
    (by decide) (by decide) (by decide) (by decide)).trans (by decide)
/-- On `alligatorData` at length `2`, the 1-NN ascending rank of `0` is `16` (`≠ 17`, due to the
exact tie `2 / 3 = 2 / 3` with `(1.50, 0)`). -/
theorem rankAssoc_alligatorData_zero_ne_seventeen :
    rankAssoc nnNonconformityScoreReal alligatorData (2, 0) ≠ 17 := by
  rw [rankAssoc_alligatorData_zero]; decide
/-- Exact set `{16, 21, 29}` of achievable 1-NN ascending ranks at length `2` on `alligatorData`. -/
theorem achievedRanks_alligatorData :
    achievedRanks nnNonconformityScoreReal alligatorData 2 = {16, 21, 29} := by
  ext u; simp only [mem_achievedRanks_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases y; exacts [Or.inl (hy ▸ rankAssoc_alligatorData_zero),
      Or.inr (Or.inl (hy ▸ rankAssoc_alligatorData_one)),
      Or.inr (Or.inr (hy ▸ rankAssoc_alligatorData_two))]
  · rcases h with rfl | rfl | rfl; exacts [⟨0, rankAssoc_alligatorData_zero⟩,
      ⟨1, rankAssoc_alligatorData_one⟩, ⟨2, rankAssoc_alligatorData_two⟩]
/-- On `alligatorData` at length `2`, `achievedRanks` equals `{16, 21, 29}`, not `{17, 21, 29}`. -/
theorem achievedRanks_alligatorData_ne :
    achievedRanks nnNonconformityScoreReal alligatorData 2 ≠ {17, 21, 29} := fun h ↦ by
  have h16 : (16 : ℕ) ∈ ({17, 21, 29} : Set ℕ) := h ▸ by rw [achievedRanks_alligatorData]; simp
  simp at h16
/-- Minimum achieved 1-nearest-neighbor ascending rank on `alligatorData` at test length `2`. -/
theorem minAchievedRank_alligatorData :
    minAchievedRank nnNonconformityScoreReal alligatorData 2 = 16 :=
  le_antisymm (rankAssoc_alligatorData_zero ▸ minAchievedRank_le_rankAssoc _ alligatorData 2 0) <|
    by rw [minAchievedRank_def, achievedRanks_alligatorData]
       exact le_csInf ⟨16, by simp⟩ fun u hu ↦ by rcases hu with rfl | rfl | rfl <;> omega
private lemma focal_Icc_alligatorData (k : ℕ) :
    (imCombinedFocal (rankAssoc nnNonconformityScoreReal) alligatorData 2 (Set.Icc 1 k) = {0} ↔
        16 ≤ k ∧ k < 21) ∧
      (imCombinedFocal (rankAssoc nnNonconformityScoreReal) alligatorData 2 (Set.Icc 1 k) = {0, 1} ↔
        21 ≤ k ∧ k < 29) ∧
      (imCombinedFocal (rankAssoc nnNonconformityScoreReal) alligatorData 2 (Set.Icc 1 k) =
        {0, 1, 2} ↔ 29 ≤ k) := by
  let F := imCombinedFocal (rankAssoc nnNonconformityScoreReal) alligatorData 2 (Set.Icc 1 k)
  have h0 : (0 : Fin 3) ∈ F ↔ 16 ≤ k := by
    rw [mem_imCombinedFocal_iff, Set.mem_Icc, rankAssoc_alligatorData_zero]; omega
  have h1 : (1 : Fin 3) ∈ F ↔ 21 ≤ k := by
    rw [mem_imCombinedFocal_iff, Set.mem_Icc, rankAssoc_alligatorData_one]; omega
  have h2 : (2 : Fin 3) ∈ F ↔ 29 ≤ k := by
    rw [mem_imCombinedFocal_iff, Set.mem_Icc, rankAssoc_alligatorData_two]; omega
  have hExt (S : Set (Fin 3)) (b0 b1 b2 : Prop)
      (hS : ((0 : Fin 3) ∈ S ↔ b0) ∧ ((1 : Fin 3) ∈ S ↔ b1) ∧ ((2 : Fin 3) ∈ S ↔ b2)) :
      (F = S) ↔ (16 ≤ k ↔ b0) ∧ (21 ≤ k ↔ b1) ∧ (29 ≤ k ↔ b2) := by
    rw [Set.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, h0, h1, h2, hS.1, hS.2.1, hS.2.2]
  change (F = {0} ↔ _) ∧ (F = {0, 1} ↔ _) ∧ (F = {0, 1, 2} ↔ _)
  rw [hExt _ True False False (by decide), hExt _ True True False (by decide),
    hExt _ True True True (by decide)]
  simp only [iff_true, iff_false]; refine ⟨?_, ?_, ?_⟩ <;> omega
private lemma dontKnowGap_singleton_of_isConsonantPredictor {𝒳 : Type*} [MeasurableSpace 𝒳]
    {pred : ProbabilisticPredictor 𝒳 (Fin 3)} (hCons : IsConsonantPredictor pred)
    (n : ℕ) (z : Fin n → 𝒳 × Fin 3) (x : 𝒳) (y a b : Fin 3)
    (hCompl : ({y} : Set (Fin 3))ᶜ = {a, b}) :
    pred.dontKnowGap n z x {y} =
      pred.contour n z x y - (1 - max (pred.contour n z x a) (pred.contour n z x b)) := by
  rw [ProbabilisticPredictor.dontKnowGap_apply, ← ProbabilisticPredictor.contour_def,
    ProbabilisticPredictor.lower_def, hCompl, (hCons n z x).2 MeasurableSet.of_discrete,
    Set.image_insert_eq, Set.image_singleton,
    csSup_insert ⟨_, Set.forall_mem_singleton.2 le_rfl⟩ (Set.singleton_nonempty _), csSup_singleton]
/-- Unconditional exact focal-distribution, contour, and `dontKnowGap` benchmark on `alligatorData`
at test length `2` for `nnStretchedPredictor ℝ (Fin 3)` and `nnConditionedPredictor ℝ (Fin 3)`. -/
theorem alligatorData_benchmark :
    (unifRankMeasure 40).real {u' | imCombinedFocal (rankAssoc nnNonconformityScoreReal)
      alligatorData 2 (prefixRandomSet u') = {0}} = 1 / 8 ∧
    (unifRankMeasure 40).real {u' | imCombinedFocal (rankAssoc nnNonconformityScoreReal)
      alligatorData 2 (prefixRandomSet u') = {0, 1}} = 1 / 5 ∧
    (unifRankMeasure 40).real {u' | imCombinedFocal (rankAssoc nnNonconformityScoreReal)
      alligatorData 2 (prefixRandomSet u') = {0, 1, 2}} = 3 / 10 ∧
    (unifRankMeasure 40).real {u' | imCombinedFocal (rankAssoc nnNonconformityScoreReal)
      alligatorData 2 (prefixRandomSet u') = ∅} = 3 / 8 ∧
    (unifRankMeasure 40).real {u' | imCombinedFocal (rankAssoc nnNonconformityScoreReal)
      alligatorData 2 ((stretchedPRS nnNonconformityScoreReal alligatorData 2).carrier u') = {0}} =
        1 / 2 ∧
    (unifRankMeasure 40).real {u' | imCombinedFocal (rankAssoc nnNonconformityScoreReal)
      alligatorData 2 ((stretchedPRS nnNonconformityScoreReal alligatorData 2).carrier u') =
        {0, 1}} = 1 / 5 ∧
    (unifRankMeasure 40).real {u' | imCombinedFocal (rankAssoc nnNonconformityScoreReal)
      alligatorData 2 ((stretchedPRS nnNonconformityScoreReal alligatorData 2).carrier u') =
        {0, 1, 2}} = 3 / 10 ∧
    (unifRankMeasure 40).real {u' | imCombinedFocal (rankAssoc nnNonconformityScoreReal)
      alligatorData 2 ((stretchedPRS nnNonconformityScoreReal alligatorData 2).carrier u') = ∅} =
        0 ∧
    (∀ α : ℝ, 5 / 8 ≤ α →
      {y : Fin 3 | α < conformalTransducer nnNonconformityScoreReal alligatorData 2 y} = ∅) ∧
    (nnStretchedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 0 = 1 ∧
    (nnConditionedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 0 = 1 ∧
    (nnStretchedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 1 = 1 / 2 ∧
    (nnConditionedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 1 = 4 / 5 ∧
    (nnStretchedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 2 = 3 / 10 ∧
    (nnConditionedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 2 = 12 / 25 ∧
    (nnStretchedPredictor ℝ (Fin 3)).dontKnowGap 39 alligatorData 2 {0} <
      (nnConditionedPredictor ℝ (Fin 3)).dontKnowGap 39 alligatorData 2 {0} ∧
    (nnStretchedPredictor ℝ (Fin 3)).dontKnowGap 39 alligatorData 2 {1} <
      (nnConditionedPredictor ℝ (Fin 3)).dontKnowGap 39 alligatorData 2 {1} ∧
    (nnStretchedPredictor ℝ (Fin 3)).dontKnowGap 39 alligatorData 2 {2} <
      (nnConditionedPredictor ℝ (Fin 3)).dontKnowGap 39 alligatorData 2 {2} := by
  have hSup : sSup (Set.range (conformalTransducer nnNonconformityScoreReal alligatorData 2)) =
      5 / 8 := by
    rw [sSup_conformalTransducer_eq_of_minAchievedRank, minAchievedRank_alligatorData]; norm_num
  have hC0 : conformalTransducer nnNonconformityScoreReal alligatorData 2 0 = 5 / 8 := by
    rw [conformalTransducer_eq_sub_rankAssoc_div, rankAssoc_alligatorData_zero]; norm_num
  have hC1 : conformalTransducer nnNonconformityScoreReal alligatorData 2 1 = 1 / 2 := by
    rw [conformalTransducer_eq_sub_rankAssoc_div, rankAssoc_alligatorData_one]; norm_num
  have hC2 : conformalTransducer nnNonconformityScoreReal alligatorData 2 2 = 3 / 10 := by
    rw [conformalTransducer_eq_sub_rankAssoc_div, rankAssoc_alligatorData_two]; norm_num
  let πNN := fun m : ℕ ↦ conformalTransducer (𝒳 := ℝ) (𝒴 := Fin 3) (n := m) nnNonconformityScoreReal
  have hS0 : (nnStretchedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 0 = 1 := by
    rw [nnStretchedPredictor_def, stretchedConformalPredictor_contour]
    exact stretchedTransducer_of_eq_sSup πNN (by dsimp only [πNN]; rw [hC0, hSup])
  have hS1 : (nnStretchedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 1 = 1 / 2 := by
    rw [nnStretchedPredictor_def, stretchedConformalPredictor_contour]
    exact (stretchedTransducer_of_ne_sSup πNN (by dsimp only [πNN]; rw [hC1, hSup]; norm_num)).trans
      hC1
  have hS2 : (nnStretchedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 2 = 3 / 10 := by
    rw [nnStretchedPredictor_def, stretchedConformalPredictor_contour]
    exact (stretchedTransducer_of_ne_sSup πNN (by dsimp only [πNN]; rw [hC2, hSup]; norm_num)).trans
      hC2
  have hR (y : Fin 3) : (nnConditionedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 y =
      conformalTransducer nnNonconformityScoreReal alligatorData 2 y / (5 / 8) := by
    rw [nnConditionedPredictor_def, conditionedConformalPredictor_contour, rescaledTransducer_apply,
      hSup]
  have hR0 : (nnConditionedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 0 = 1 := by
    rw [hR, hC0]; norm_num
  have hR1 : (nnConditionedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 1 = 4 / 5 := by
    rw [hR, hC1]; norm_num
  have hR2 : (nnConditionedPredictor ℝ (Fin 3)).contour 39 alligatorData 2 2 = 12 / 25 := by
    rw [hR, hC2]; norm_num
  have hGap {p} (hp : IsConsonantPredictor p) :=
    dontKnowGap_singleton_of_isConsonantPredictor hp 39 alligatorData 2
  have hCS := isConsonantPredictor_nnStretchedPredictor ℝ (Fin 3)
  have hCC := isConsonantPredictor_nnConditionedPredictor ℝ (Fin 3)
  let u40 := @unifRankMeasure_real_of_iff_Icc 40
  have hF := focal_Icc_alligatorData
  have hSt (u' : ℕ) : (stretchedPRS nnNonconformityScoreReal alligatorData 2).carrier u' =
      Set.Icc 1 (max u' 16) := by
    rw [stretchedPRS_carrier, stretchedRandomSet_optimalStretch_eq_Icc_max,
      minAchievedRank_alligatorData]
  have hE : {u' : ℕ | imCombinedFocal (rankAssoc nnNonconformityScoreReal) alligatorData 2
      ((stretchedPRS nnNonconformityScoreReal alligatorData 2).carrier u') = ∅} = ∅ :=
    Set.eq_empty_of_forall_notMem fun u' h ↦ Set.nonempty_iff_ne_empty.mp
      (imCombinedFocal_stretchedPRS_nonempty nnNonconformityScoreReal alligatorData 2 u') h
  have hPr := prefixRandomSet_def
  exact ⟨by rw [u40 (a := 16) (b := 20) fun u' _ _ ↦ by rw [hPr, (hF u').1]; omega]; norm_num,
    by rw [u40 (a := 21) (b := 28) fun u' _ _ ↦ by rw [hPr, (hF u').2.1]; omega]; norm_num,
    by rw [u40 (a := 29) (b := 40) fun u' _ _ ↦ by rw [hPr, (hF u').2.2]; omega]; norm_num,
    by rw [u40 (a := 1) (b := 15) fun u' _ _ ↦ by
         rw [imCombinedFocal_prefixRandomSet_eq_empty_iff, minAchievedRank_alligatorData]
         omega]; norm_num,
    by rw [u40 (a := 1) (b := 20) fun u' _ _ ↦ by rw [hSt, (hF (max u' 16)).1]; omega]; norm_num,
    by rw [u40 (a := 21) (b := 28) fun u' _ _ ↦ by rw [hSt, (hF (max u' 16)).2.1]; omega]; norm_num,
    by rw [u40 (a := 29) (b := 40) fun u' _ _ ↦ by rw [hSt, (hF (max u' 16)).2.2]; omega]; norm_num,
    by rw [hE, measureReal_empty],
    fun _ hα ↦
      setOf_lt_conformalTransducer_eq_empty_of_sSup_le _ alligatorData 2 (hSup.trans_le hα),
    hS0, hR0, hS1, hR1, hS2, hR2,
    by rw [hGap hCS 0 1 2 (by ext y; fin_cases y <;> decide),
         hGap hCC 0 1 2 (by ext y; fin_cases y <;> decide), hS0, hS1, hS2, hR0, hR1, hR2]; norm_num,
    by rw [hGap hCS 1 0 2 (by ext y; fin_cases y <;> decide),
         hGap hCC 1 0 2 (by ext y; fin_cases y <;> decide), hS0, hS1, hS2, hR0, hR1, hR2]; norm_num,
    by rw [hGap hCS 2 0 1 (by ext y; fin_cases y <;> decide),
         hGap hCC 2 0 1 (by ext y; fin_cases y <;> decide), hS0, hS1, hS2, hR0, hR1, hR2]; norm_num⟩
end Papers.arxiv_2112_10234
end
