module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Govindan, Wei Xie, "On the
   Stratification of Product Portfolios", arXiv:2106.02917, https://arxiv.org/abs/2106.02917.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02917.Hierarchy
public import Papers.arxiv_2106_02917.Productivity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Challenges 2–4, Stage-2 Remainder Threshold Rescaling, and Endogenous Thresholds

Formalizes Challenges 2–4 and Equation (4) Stage-2 remainder stratification from Section
"Segmentation Along Product Hierarchy Dimensions", together with the endogenous first-pass threshold
maximization bridge from Section "Productivity", of Vikram Govindan and Wei Xie, *On the
Stratification of Product Portfolios* (`arXiv:2106.02917v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_02917.new_vs_inline_pass_guarantees`: Challenge 2 new-product vs. in-line
  split representation guarantees.
* `Papers.arxiv_2106_02917.large_slice_unconstrained_capture`,
  `Papers.arxiv_2106_02917.large_slice_unconstrained_capture_witness`: Challenge 3 capture of
  large-slice high-revenue items by the unconstrained first pass.
* `Papers.arxiv_2106_02917.partitionTierAPass_bot`,
  `Papers.arxiv_2106_02917.intersection_eq_univ_of_eq_bot`,
  `Papers.arxiv_2106_02917.multiPassTierASet_card_le_intersection`: Challenge 4 limiting-case
  discrete-partition promotion (`⊥`) and general multi-pass intersection cardinality bounds.
* `Papers.arxiv_2106_02917.rescaledThreshold`, `Papers.arxiv_2106_02917.remainderShare`,
  `Papers.arxiv_2106_02917.twoStageABCDClass`,
  `Papers.arxiv_2106_02917.twoStageABCDClass_eq_abcdClass`,
  `Papers.arxiv_2106_02917.twoStageABCDClass_eq_abcdClass_witness`: Equation (4) affine threshold
  rescaling, straddle shift, and exact two-stage classification equivalence.
* `Papers.arxiv_2106_02917.firstPassBlendedProductivity`,
  `Papers.arxiv_2106_02917.multiPassTierASet_blendedProductivity_eq`,
  `Papers.arxiv_2106_02917.exists_endogenous_ta_maximizing_blendedProductivity`,
  `Papers.arxiv_2106_02917.table5_endogenous_ta_maximizer`: endogenous $t_a^*$ maximization.
-/

public section

namespace Papers.arxiv_2106_02917

/-! ### Challenges 2–4: Split, Unconstrained First Pass, and Intersection Bounds -/

/-- Challenge 2 (New-product vs. in-line split): splitting along `isNew : Fin n → Bool` and
running `partitionTierAPass r ta (Finpartition.ker isNew) ∅` eliminates under-representation on
both segments and recovers `sliceAClassSet r New ta ∪ sliceAClassSet r Inline ta` when positive. -/
theorem new_vs_inline_pass_guarantees {n : ℕ} (r : Fin n → ℝ) (isNew : Fin n → Bool) {ta : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hta : ta ≤ 1) :
    let New := hierarchySlice isNew true
    let Inline := hierarchySlice isNew false
    let T := partitionTierAPass r ta (Finpartition.ker isNew) ∅
    Disjoint New Inline ∧ New ∪ Inline = Finset.univ ∧
      ¬ IsSliceUnderRepresented r New T ta ∧ ¬ IsSliceUnderRepresented r Inline T ta ∧
      (0 < ta → 0 < sliceRevenue r New → 0 < sliceRevenue r Inline →
        T = sliceAClassSet r New ta ∪ sliceAClassSet r Inline ta ∧
          T ∩ New = sliceAClassSet r New ta ∧ T ∩ Inline = sliceAClassSet r Inline ta ∧
          ta ≤ sliceAShare r New T ∧ ta ≤ sliceAShare r Inline T) := by
  dsimp only
  set New := hierarchySlice isNew true
  set Inline := hierarchySlice isNew false
  set T := partitionTierAPass r ta (Finpartition.ker isNew) ∅
  have hdisj : Disjoint New Inline := disjoint_hierarchySlice isNew (by decide)
  have huniv : New ∪ Inline = Finset.univ := by
    ext i; simp only [Finset.mem_union, mem_hierarchySlice, Finset.mem_univ, iff_true, New, Inline]
    cases isNew i <;> simp
  have hnot : ∀ b : Bool, ¬ IsSliceUnderRepresented r (hierarchySlice isNew b) T ta := fun b ↦ by
    by_cases hne : (hierarchySlice isNew b).Nonempty
    · obtain ⟨i, hi⟩ := hne
      exact not_isSliceUnderRepresented_partitionTierAPass r hr hta ∅
        ((mem_parts_ker_iff_hierarchySlice isNew _).mpr
          ⟨b, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (mem_hierarchySlice isNew b i).mp hi⟩,
            rfl⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, isSliceUnderRepresented_iff, Finset.empty_inter, Finset.sum_empty,
        sliceRevenue_empty, mul_zero]; exact lt_irrefl 0
  refine ⟨hdisj, huniv, hnot true, hnot false, fun hta_pos hNew_pos hInline_pos ↦ ?_⟩
  have hpart : ∀ b : Bool, 0 < sliceRevenue r (hierarchySlice isNew b) →
      hierarchySlice isNew b ∈ (Finpartition.ker isNew).parts := fun b hbpos ↦ by
    have hne : (hierarchySlice isNew b).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, sliceRevenue_empty] at hbpos; exact lt_irrefl 0 hbpos
    obtain ⟨i, hi⟩ := hne
    exact (mem_parts_ker_iff_hierarchySlice isNew _).mpr
      ⟨b, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (mem_hierarchySlice isNew b i).mp hi⟩, rfl⟩
  have hTeq : T = sliceAClassSet r New ta ∪ sliceAClassSet r Inline ta := by
    ext i; simp only [T, mem_partitionTierAPass_iff, Finset.notMem_empty, false_or,
      Finset.mem_union]
    constructor
    · rintro ⟨S, hS, _, hiS⟩; obtain ⟨b, _, rfl⟩ := (mem_parts_ker_iff_hierarchySlice isNew S).mp hS
      cases b <;> [exact Or.inr hiS; exact Or.inl hiS]
    · rintro (hi | hi)
      · exact ⟨New, hpart true hNew_pos,
          isSliceUnderRepresented_of_disjoint (Finset.disjoint_empty_right New) hta_pos hNew_pos,
          hi⟩
      · exact ⟨Inline, hpart false hInline_pos, isSliceUnderRepresented_of_disjoint
          (Finset.disjoint_empty_right Inline) hta_pos hInline_pos, hi⟩
  have hT_New : T ∩ New = sliceAClassSet r New ta := by
    rw [hTeq, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr (sliceAClassSet_subset r New ta),
      Finset.disjoint_iff_inter_eq_empty.mp
        (hdisj.symm.mono_left (sliceAClassSet_subset r Inline ta)), Finset.union_empty]
  have hT_Inline : T ∩ Inline = sliceAClassSet r Inline ta := by
    rw [hTeq, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr (sliceAClassSet_subset r Inline ta),
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left (sliceAClassSet_subset r New ta)),
      Finset.empty_union]
  exact ⟨hTeq, hT_New, hT_Inline,
    not_lt.mp ((isSliceUnderRepresented_iff_div hNew_pos).not.mp (hnot true)),
    not_lt.mp ((isSliceUnderRepresented_iff_div hInline_pos).not.mp (hnot false))⟩

/-- Challenge 3 (Unconstrained first pass + over-represented slice preservation). -/
theorem unconstrained_pass_subset_multiPass {n : ℕ} (r : Fin n → ℝ) {ta : ℝ} (tb tc : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hta : ta ≤ 1)
    (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    let T₀ := sliceAClassSet r Finset.univ ta
    let T := multiPassTierASet r ta T₀ Ps
    T₀ = Finset.univ.filter (fun i ↦ abcdClass r ta tb tc i = .classA) ∧ T₀ ⊆ T ∧
      (∀ P ∈ Ps, ∀ S ∈ P.parts, ¬ IsSliceUnderRepresented r S T ta) ∧
      (∀ (P : Finpartition (Finset.univ : Finset (Fin n))), ∀ S ∈ P.parts,
        ¬ IsSliceUnderRepresented r S T₀ ta → partitionTierAPass r ta P T₀ ∩ S = T₀ ∩ S) :=
  ⟨sliceAClassSet_univ r ta tb tc, subset_multiPassTierASet r ta _ Ps,
    fun _ hP _ hS ↦ not_isSliceUnderRepresented_multiPassTierASet r hr hta _ hP hS,
    fun _ _ hS hnot ↦ tierA_inter_slice_eq_of_not_underRepresented r ta _ hS hnot⟩

/-- Challenge 3 (Large-slice high-revenue capture): an item `i` whose global cumulative share
lies below `ta` (`cumRevenueShare r i.1 < ta`) is captured as `.classA` in the unconstrained
first pass `T₀ = sliceAClassSet r Finset.univ ta` and retained across any multi-pass sequence `Ps`,
even when its within-slice cumulative share in a large slice `Q` exceeds `ta`
(`ta ≤ sliceCumShare r Q i.1`). -/
theorem large_slice_unconstrained_capture {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n))
    {ta : ℝ} (tb tc : ℝ)
    (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) {i : Fin n}
    (hglob : cumRevenueShare r i.1 < ta) (hslice : ta ≤ sliceCumShare r Q i.1) :
    let T₀ := sliceAClassSet r Finset.univ ta
    let T := multiPassTierASet r ta T₀ Ps
    abcdClass r ta tb tc i = .classA ∧ i ∈ T₀ ∧ i ∉ sliceAClassSet r Q ta ∧ i ∈ T := by
  dsimp only
  have hiT₀ : i ∈ sliceAClassSet r Finset.univ ta := by
    rw [mem_sliceAClassSet_iff, sliceCumShare_univ]
    exact ⟨Finset.mem_univ i, hglob⟩
  have hiNotQ : i ∉ sliceAClassSet r Q ta := fun hi ↦
    not_lt_of_ge hslice ((mem_sliceAClassSet_iff r Q ta i).mp hi).2
  exact ⟨(abcdClass_eq_classA_iff r ta tb tc i).mpr hglob, hiT₀, hiNotQ,
    subset_multiPassTierASet r ta _ Ps hiT₀⟩

/-- Explicit non-vacuity witness for `large_slice_unconstrained_capture` on a strictly sorted
positive 5-item portfolio `r = ![100, 90, 60, 50, 40]` with large slice `Q = {0, 1}` at
`ta = 0.45`: item `1` (`r 1 = 90`) has global share `100 / 340 < 0.45` yet slice share
`100 / 190 ≥ 0.45`. -/
theorem large_slice_unconstrained_capture_witness :
    let r : Fin 5 → ℝ := ![100, 90, 60, 50, 40]
    let Q : Finset (Fin 5) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let i : Fin 5 := ⟨1, by omega⟩
    StrictAnti r ∧ (∀ k, 0 < r k) ∧
      cumRevenueShare r 1 = 100 / 340 ∧ cumRevenueShare r 1 < 0.45 ∧
      sliceCumShare r Q 1 = 100 / 190 ∧ 0.45 ≤ sliceCumShare r Q 1 ∧
      ∀ Ps : List (Finpartition (Finset.univ : Finset (Fin 5))),
        abcdClass r 0.45 0.65 0.95 i = .classA ∧
          i ∈ sliceAClassSet r Finset.univ 0.45 ∧
          i ∉ sliceAClassSet r Q 0.45 ∧
          i ∈ multiPassTierASet r 0.45 (sliceAClassSet r Finset.univ 0.45) Ps := by
  dsimp only
  set r : Fin 5 → ℝ := ![100, 90, 60, 50, 40]
  set Q : Finset (Fin 5) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  set i : Fin 5 := ⟨1, by omega⟩
  have hanti : StrictAnti r := by
    have hstep : ∀ k : Fin 4, r k.succ < r k.castSucc := fun k ↦ by fin_cases k <;> norm_num [r]
    have haux : ∀ b a : Fin 5, a < b → r b < r a := fun b ↦ Fin.induction
      (fun _ ha ↦ absurd ha (Fin.not_lt_zero _))
      (fun k ih a ha ↦ (eq_or_lt_of_le (Fin.le_castSucc_iff.mpr ha)).elim
        (fun h ↦ h ▸ hstep k) fun hlt ↦ (hstep k).trans (ih a hlt)) b
    exact fun _ _ hab ↦ haux _ _ hab
  have hpos : ∀ k, 0 < r k := fun k ↦ by fin_cases k <;> norm_num [r]
  have htot : totalRevenue r = 340 := by
    rw [totalRevenue_def, Fin.sum_univ_five]; norm_num [r]
  have hcum1 : cumRevenue r 1 = 100 := by
    rw [cumRevenue_succ (by omega), cumRevenue_zero]; norm_num [r]
  have hglob_eq : cumRevenueShare r 1 = 100 / 340 := by
    rw [cumRevenueShare_def, hcum1, htot]
  have hglob_lt : cumRevenueShare r 1 < 0.45 := by rw [hglob_eq]; norm_num
  have hslice_tot : sliceRevenue r Q = 190 := by
    rw [sliceRevenue_def, Finset.sum_pair (by decide)]; norm_num [r]
  have hslice_cum1 : sliceCumRevenue r Q 1 = 100 := by
    rw [sliceCumRevenue_def]
    have hfilt : Q.filter (fun j : Fin 5 ↦ (j : ℕ) < 1) = {⟨0, by omega⟩} := by
      ext j; fin_cases j <;> simp [Q]
    rw [hfilt, Finset.sum_singleton]; norm_num [r]
  have hslice_eq : sliceCumShare r Q 1 = 100 / 190 := by
    rw [sliceCumShare_def, hslice_cum1, hslice_tot]
  have hslice_ge : 0.45 ≤ sliceCumShare r Q 1 := by rw [hslice_eq]; norm_num
  exact ⟨hanti, hpos, hglob_eq, hglob_lt, hslice_eq, hslice_ge,
    fun Ps ↦ large_slice_unconstrained_capture r Q 0.65 0.95 Ps hglob_lt hslice_ge⟩

/-- Challenge 4 (Arbitrary-dimension discrete intersection `⊥`): running `partitionTierAPass`
on the discrete singleton partition `⊥ : Finpartition Finset.univ` promotes every item in
`Finset.univ` whenever all item revenues and `ta` are strictly positive. -/
theorem partitionTierAPass_bot {n : ℕ} (r : Fin n → ℝ) {ta : ℝ} (hr : ∀ i, 0 < r i)
    (hta : 0 < ta) (T₀ : Finset (Fin n)) :
    partitionTierAPass r ta ⊥ T₀ = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]; intro i
  have hi_mem : ({i} : Finset (Fin n)) ∈
      (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨i, Finset.mem_univ i, rfl⟩
  by_cases hiT₀ : i ∈ T₀
  · exact subset_partitionTierAPass r ta ⊥ T₀ hiT₀
  · have hRQ : 0 < sliceRevenue r {i} := by
      rw [sliceRevenue_def, Finset.sum_singleton]; exact hr i
    have hunder : IsSliceUnderRepresented r {i} T₀ ta :=
      isSliceUnderRepresented_of_disjoint (Finset.disjoint_singleton_left.mpr hiT₀) hta hRQ
    have hi_slice : i ∈ sliceAClassSet r {i} ta := by
      rw [mem_sliceAClassSet_iff]; refine ⟨Finset.mem_singleton_self i, ?_⟩
      have hempty : ({i} : Finset (Fin n)).filter (fun j : Fin n ↦ (j : ℕ) < i.1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl; exact lt_irrefl _
      rw [sliceCumShare_def, sliceCumRevenue_def, hempty, Finset.sum_empty, zero_div]
      exact hta
    exact (mem_partitionTierAPass_iff r ta ⊥ T₀ i).mpr (Or.inr ⟨{i}, hi_mem, hunder, hi_slice⟩)

/-- Refinement cardinality monotonicity recalled from `Optimization`. -/
theorem card_partitionTierAPass_le_of_le {n : ℕ} (r : Fin n → ℝ) {ta : ℝ}
    (hr_anti : Antitone r) (hr_nonneg : ∀ i, 0 ≤ r i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    (hT₀ : ∃ k₀ : ℕ, T₀ = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀)
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} (hQP : Q ≤ P) :
    (partitionTierAPass r ta P T₀).card ≤ (partitionTierAPass r ta Q T₀).card :=
  Optimization.card_partitionTierAPass_le_of_le r hr_anti hr_nonneg hta T₀ hT₀ hQP

/-- Single-dimension pass cardinality domination recalled from `Optimization`. -/
theorem card_singlePass_le_intersection {n : ℕ} {α₁ α₂ : Type*} [DecidableEq α₁]
    [DecidableEq α₂] (r : Fin n → ℝ) {ta : ℝ} (hr_anti : Antitone r)
    (hr_nonneg : ∀ i, 0 ≤ r i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    (hT₀ : ∃ k₀ : ℕ, T₀ = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀)
    (dim₁ : Fin n → α₁) (dim₂ : Fin n → α₂) :
    (partitionTierAPass r ta (Finpartition.ker dim₁) T₀).card ≤
        (partitionTierAPass r ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀).card ∧
      (partitionTierAPass r ta (Finpartition.ker dim₂) T₀).card ≤
        (partitionTierAPass r ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀).card :=
  Optimization.card_singlePass_le_intersection r hr_anti hr_nonneg hta T₀ hT₀ dim₁ dim₂

/-- Two-pass union bound recalled from `Optimization.multiPassTierASet_two_le_union`. -/
theorem multiPassTierASet_two_le_union {n : ℕ} (r : Fin n → ℝ) {ta : ℝ}
    (hr : ∀ i, 0 ≤ r i) (T₀ : Finset (Fin n))
    (P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))) :
    multiPassTierASet r ta T₀ [P₁, P₂] ≤
      partitionTierAPass r ta P₁ T₀ ∪ partitionTierAPass r ta P₂ T₀ :=
  Optimization.multiPassTierASet_two_le_union r hr T₀ P₁ P₂

/-- Full intersection promotion when `ker dim₁ ⊓ ker dim₂ = ⊥`, recalled from `Optimization`. -/
theorem intersection_eq_univ_of_eq_bot {n : ℕ} {α₁ α₂ : Type*} [DecidableEq α₁]
    [DecidableEq α₂] (r : Fin n → ℝ) {ta : ℝ} (hr : ∀ i, 0 < r i) (hta : 0 < ta)
    (T₀ : Finset (Fin n)) (dim₁ : Fin n → α₁) (dim₂ : Fin n → α₂)
    (hbot : Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥) :
    partitionTierAPass r ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀ = Finset.univ :=
  Optimization.intersection_eq_univ_of_eq_bot r hr hta T₀ dim₁ dim₂ hbot

/-- Limiting-case union inclusion recalled from `Optimization`. -/
theorem tierA_union_passes_le_intersection {n : ℕ} {α₁ α₂ : Type*} [DecidableEq α₁]
    [DecidableEq α₂] (r : Fin n → ℝ) {ta : ℝ} (hr : ∀ i, 0 < r i) (hta : 0 < ta)
    (T₀ : Finset (Fin n)) (dim₁ : Fin n → α₁) (dim₂ : Fin n → α₂)
    (hbot : Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥) :
    partitionTierAPass r ta (Finpartition.ker dim₁) T₀ ∪
        partitionTierAPass r ta (Finpartition.ker dim₂) T₀ ≤
      partitionTierAPass r ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀ :=
  Optimization.tierA_union_passes_le_intersection r hr hta T₀ dim₁ dim₂ hbot

/-- Strict inflation witness recalled from `Optimization`. -/
theorem exists_intersection_strictly_more_tierA_than_sequential :
    ∃ (r : Fin 4 → ℝ) (ta : ℝ) (dim₁ dim₂ : Fin 4 → Fin 2),
      Antitone r ∧ (∀ i, 0 < r i) ∧ 0 < ta ∧ ta ≤ 1 ∧
      let T₀ := sliceAClassSet r Finset.univ ta
      multiPassTierASet r ta T₀ [Finpartition.ker dim₁, Finpartition.ker dim₂] ⊂
        partitionTierAPass r ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀ ∧
      (multiPassTierASet r ta T₀ [Finpartition.ker dim₁, Finpartition.ker dim₂]).card <
        (partitionTierAPass r ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀).card :=
  Optimization.exists_intersection_strictly_more_tierA_than_sequential

/-- Non-injective separation witness recalled from `Optimization`. -/
theorem exists_non_injective_union_passes_not_le_intersection :
    ∃ (r : Fin 5 → ℝ) (ta : ℝ) (dim₁ dim₂ : Fin 5 → Fin 2),
      Antitone r ∧ (∀ i, 0 < r i) ∧ 0 < ta ∧ ta ≤ 1 ∧
      let T₀ := sliceAClassSet r Finset.univ ta
      ¬ (partitionTierAPass r ta (Finpartition.ker dim₁) T₀ ∪
          partitionTierAPass r ta (Finpartition.ker dim₂) T₀ ≤
        partitionTierAPass r ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀) :=
  Optimization.exists_non_injective_union_passes_not_le_intersection

/-- General $m$-pass union bound over all visited partitions `Ps`. -/
theorem multiPassTierASet_le_biUnion {n : ℕ} (r : Fin n → ℝ) {ta : ℝ} (hr : ∀ i, 0 ≤ r i)
    (T₀ : Finset (Fin n)) (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    multiPassTierASet r ta T₀ Ps ⊆
      T₀ ∪ (Finset.univ : Finset (Fin Ps.length)).biUnion fun j ↦
        partitionTierAPass r ta Ps[j] T₀ := by
  induction Ps using List.reverseRecOn with
  | nil => simp
  | append_singleton Ps' P ih =>
    intro i hi
    rw [multiPassTierASet_append, multiPassTierASet_cons, multiPassTierASet_nil,
      mem_partitionTierAPass_iff] at hi
    rcases hi with hi_prev | ⟨S, hS, hunder, hiS⟩
    · rcases Finset.mem_union.mp (ih hi_prev) with hi0 | hiU
      · exact Finset.mem_union_left _ hi0
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hiU
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨⟨j.1, by simp⟩, Finset.mem_univ _, ?_⟩)
        simpa [List.getElem_append_left j.isLt] using hj
    · have hunder₀ : IsSliceUnderRepresented r S T₀ ta := by
        have hsub : S ∩ T₀ ⊆ S ∩ multiPassTierASet r ta T₀ Ps' :=
          Finset.inter_subset_inter_left (subset_multiPassTierASet r ta T₀ Ps')
        rw [isSliceUnderRepresented_iff] at hunder ⊢
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hr x).trans_lt hunder
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨Ps'.length, by simp⟩, Finset.mem_univ _, ?_⟩)
      change i ∈ partitionTierAPass r ta (Ps' ++ [P])[Ps'.length] T₀
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        mem_partitionTierAPass_iff]
      exact Or.inr ⟨S, hS, hunder₀, hiS⟩

/-- General $m$-pass / $k$-dimension intersection cardinality bound: for any common refinement `Q`
of a nonempty list `Ps` (`∀ P ∈ Ps, Q ≤ P`), `(multiPassTierASet r ta T₀ Ps).card ≤ Ps.length *
(partitionTierAPass r ta Q T₀).card`. -/
theorem multiPassTierASet_card_le_intersection {n : ℕ} (r : Fin n → ℝ) {ta : ℝ}
    (hr_anti : Antitone r) (hr_nonneg : ∀ i, 0 ≤ r i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    (hT₀ : ∃ k₀ : ℕ, T₀ = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀)
    {Ps : List (Finpartition (Finset.univ : Finset (Fin n)))} (hPs : Ps ≠ [])
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (hQ : ∀ P ∈ Ps, Q ≤ P) :
    (multiPassTierASet r ta T₀ Ps).card ≤ Ps.length * (partitionTierAPass r ta Q T₀).card := by
  have hlen : 0 < Ps.length := List.length_pos_of_ne_nil hPs
  have hsub : multiPassTierASet r ta T₀ Ps ⊆
      (Finset.univ : Finset (Fin Ps.length)).biUnion fun j ↦ partitionTierAPass r ta Ps[j] T₀ :=
    fun i hi ↦ (Finset.mem_union.mp (multiPassTierASet_le_biUnion r hr_nonneg T₀ Ps hi)).elim
      (fun hi0 ↦ Finset.mem_biUnion.mpr
        ⟨⟨0, hlen⟩, Finset.mem_univ _, subset_partitionTierAPass r ta _ T₀ hi0⟩) id
  calc (multiPassTierASet r ta T₀ Ps).card
      ≤ ((Finset.univ : Finset (Fin Ps.length)).biUnion fun j ↦
          partitionTierAPass r ta Ps[j] T₀).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin Ps.length, (partitionTierAPass r ta Ps[j] T₀).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin Ps.length, (partitionTierAPass r ta Q T₀).card :=
        Finset.sum_le_sum fun j _ ↦ card_partitionTierAPass_le_of_le r hr_anti hr_nonneg hta T₀
          hT₀ (hQ Ps[j] (List.getElem_mem j.isLt))
    _ = Ps.length * (partitionTierAPass r ta Q T₀).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### Eq. (4) Two-Stage Remainder Stratification and Threshold Rescaling -/

/-- Rescaled Stage-2 threshold `(t - ta) / (1 - ta)`, recalled from `Optimization`. -/
public noncomputable abbrev rescaledThreshold (ta t : ℝ) : ℝ := Optimization.rescaledThreshold ta t

/-- Definitional unfolding of `rescaledThreshold`. -/
theorem rescaledThreshold_def (ta t : ℝ) :
    rescaledThreshold ta t = (t - ta) / (1 - ta) := Optimization.rescaledThreshold_def ta t

theorem rescaledThreshold_self (ta : ℝ) : rescaledThreshold ta ta = 0 :=
  Optimization.rescaledThreshold_self ta

theorem rescaledThreshold_one {ta : ℝ} (hta : ta ≠ 1) : rescaledThreshold ta 1 = 1 :=
  Optimization.rescaledThreshold_one hta

/-- For `ta < 1`, `rescaledThreshold ta` is strictly increasing. -/
theorem rescaledThreshold_strictMono {ta : ℝ} (hta : ta < 1) :
    StrictMono (rescaledThreshold ta) := Optimization.rescaledThreshold_strictMono hta

/-- Strict threshold ordering is preserved under `rescaledThreshold` when `ta < 1`. -/
theorem rescaledThreshold_lt_rescaledThreshold {ta tb tc : ℝ} (hta : ta < 1) (hbc : tb < tc) :
    rescaledThreshold ta tb < rescaledThreshold ta tc := rescaledThreshold_strictMono hta hbc

/-- Weak threshold ordering is preserved under `rescaledThreshold` when `ta < 1`. -/
theorem rescaledThreshold_le_rescaledThreshold {ta tb tc : ℝ} (hta : ta < 1) (hbc : tb ≤ tc) :
    rescaledThreshold ta tb ≤ rescaledThreshold ta tc :=
  (rescaledThreshold_strictMono hta).monotone hbc

/-- Any threshold strictly between `ta` and `1` rescales into `(0, 1)`. -/
theorem rescaledThreshold_mem_Ioo {ta tb : ℝ} (hab : ta < tb) (hb1 : tb < 1) :
    rescaledThreshold ta tb ∈ Set.Ioo (0 : ℝ) 1 := by
  have hta1 : ta < 1 := hab.trans hb1
  exact ⟨(rescaledThreshold_self ta) ▸ rescaledThreshold_strictMono hta1 hab,
    (rescaledThreshold_one (ne_of_lt hta1)) ▸ rescaledThreshold_strictMono hta1 hb1⟩

/-- Remainder share `(∑ i ∈ R, r i) / ∑ i ∈ Finset.univ \ A, r i`, recalled from `Optimization`. -/
public noncomputable abbrev remainderShare {n : ℕ} (r : Fin n → ℝ) (A R : Finset (Fin n)) : ℝ :=
  Optimization.remainderShare r A R

/-- Definitional unfolding of `remainderShare`. -/
theorem remainderShare_def {n : ℕ} (r : Fin n → ℝ) (A R : Finset (Fin n)) :
    remainderShare r A R = (∑ i ∈ R, r i) / ∑ i ∈ Finset.univ \ A, r i :=
  Optimization.remainderShare_def r A R

/-- Exact rescaled-threshold identity on a prefix cutoff and subsequent segment. -/
theorem prefixRemainderShare_eq_rescaledThreshold {n : ℕ} (r : Fin n → ℝ) (k m : ℕ)
    (hsum : totalRevenue r ≠ 0) :
    remainderShare r (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < k + m) =
      rescaledThreshold (cumRevenueShare r k) (cumRevenueShare r (k + m)) :=
  Optimization.prefixRemainderShare_eq_rescaledThreshold r k m hsum

/-- Exact rescaled threshold discrepancy identity recalled from `Optimization`. -/
theorem rescaledThreshold_sub_realized (ta sa t : ℝ) (hta : ta ≠ 1) (hsa : sa ≠ 1) :
    rescaledThreshold ta t - rescaledThreshold sa t =
      (sa - ta) * (1 - t) / ((1 - ta) * (1 - sa)) :=
  Optimization.rescaledThreshold_sub_realized ta sa t hta hsa

/-- General remainder-share shift equivalence (`≤`) recalled from `Optimization`. -/
theorem remainderShare_le_iff_rescaled_shift {n : ℕ} (r : Fin n → ℝ) (A R : Finset (Fin n))
    (ta t : ℝ) (hsum : 0 < totalRevenue r) (hrem : ∑ i ∈ A, r i < totalRevenue r)
    (hta : ta < 1) :
    let sa := (∑ i ∈ A, r i) / totalRevenue r
    remainderShare r A R ≤ rescaledThreshold ta t ↔
      (∑ i ∈ A, r i + ∑ i ∈ R, r i) / totalRevenue r ≤ t + (sa - ta) * (1 - t) / (1 - ta) :=
  Optimization.remainderShare_le_iff_rescaled_shift r A R ta t hsum hrem hta

/-- Borderline `B`/`C` classification shift theorem recalled from `Optimization`. -/
theorem borderline_tierB_shift_of_straddle {n : ℕ} (r : Fin n → ℝ) (A R : Finset (Fin n))
    {ta tb : ℝ} (hsum : 0 < totalRevenue r) (hrem : ∑ i ∈ A, r i < totalRevenue r)
    (htasa : ta < (∑ i ∈ A, r i) / totalRevenue r) (htb : tb < 1)
    (hlo : tb ≤ (∑ i ∈ A, r i + ∑ i ∈ R, r i) / totalRevenue r)
    (hhi : (∑ i ∈ A, r i + ∑ i ∈ R, r i) / totalRevenue r <
      tb + ((∑ i ∈ A, r i) / totalRevenue r - ta) * (1 - tb) / (1 - ta)) :
    let sa := (∑ i ∈ A, r i) / totalRevenue r
    0 < (sa - ta) * (1 - tb) / (1 - ta) ∧
      ¬ ((∑ i ∈ A, r i + ∑ i ∈ R, r i) / totalRevenue r < tb) ∧
      remainderShare r A R < rescaledThreshold ta tb :=
  Optimization.borderline_tierB_shift_of_straddle r A R hsum hrem htasa htb hlo hhi

/-- Concrete straddle borderline shift witness recalled from `Optimization`. -/
theorem exists_straddle_borderline_shift :
    ∃ (r : Fin 3 → ℝ) (ta tb tc : ℝ),
      Antitone r ∧ (∀ i, 0 < r i) ∧ 0 < ta ∧ ta < tb ∧ tb < tc ∧ tc < 1 ∧
      abcdClass r ta tb tc 2 = .classC ∧ remainderShare r {0} {1} < rescaledThreshold ta tb :=
  Optimization.exists_straddle_borderline_shift

/-- Algebraic remainder-share identity `(Rcum - RA) / (R - RA) = rescaledThreshold ta (Rcum / R)`.
-/
theorem remainder_share_eq_rescaledThreshold {R RA Rcum ta : ℝ} (hR : 0 < R) (hta : ta < 1)
    (hRA : RA / R = ta) : (Rcum - RA) / (R - RA) = rescaledThreshold ta (Rcum / R) := by
  have hRA_eq : RA = ta * R := (div_eq_iff (ne_of_gt hR)).mp hRA
  have hden_ne : 1 - ta ≠ 0 := sub_ne_zero.mpr (ne_of_gt hta)
  rw [rescaledThreshold_def, hRA_eq]; field_simp [ne_of_gt hR, hden_ne]

/-- Non-strict threshold preservation under Stage-2 remainder rescaling. -/
theorem remainder_share_le_rescaledThreshold_iff {R RA Rcum ta t : ℝ} (hR : 0 < R) (hta : ta < 1)
    (hRA : RA / R = ta) : (Rcum - RA) / (R - RA) ≤ rescaledThreshold ta t ↔ Rcum / R ≤ t := by
  rw [remainder_share_eq_rescaledThreshold hR hta hRA]
  exact (rescaledThreshold_strictMono hta).le_iff_le

/-- Strict threshold preservation under Stage-2 remainder rescaling. -/
theorem remainder_share_lt_rescaledThreshold_iff {R RA Rcum ta t : ℝ} (hR : 0 < R) (hta : ta < 1)
    (hRA : RA / R = ta) : (Rcum - RA) / (R - RA) < rescaledThreshold ta t ↔ Rcum / R < t := by
  rw [remainder_share_eq_rescaledThreshold hR hta hRA]
  exact (rescaledThreshold_strictMono hta).lt_iff_lt

/-- Two-stage `ABCD` classifier fixing `A` and stratifying `Aᶜ` via `tb', tc'`. -/
noncomputable def twoStageABCDClass {n : ℕ} (r : Fin n → ℝ) (A : Finset (Fin n)) (tb' tc' : ℝ)
    (i : Fin n) : ABCDClass := by
  classical
  exact if i ∈ A then .classA
  else
    let cPrev := sliceCumShare r Aᶜ i.1
    let cCurr := sliceCumShare r Aᶜ (i.1 + 1)
    if cCurr ≤ tb' ∨ (cPrev < tb' ∧ tb' < cCurr) then .classB
    else if (tb' ≤ cPrev ∧ cCurr ≤ tc') ∨ (cPrev < tc' ∧ tc' < cCurr) then .classC
    else .classD

/-- Definitional unfolding of `twoStageABCDClass`. -/
theorem twoStageABCDClass_def {n : ℕ} (r : Fin n → ℝ) (A : Finset (Fin n)) (tb' tc' : ℝ)
    (i : Fin n) :
    twoStageABCDClass r A tb' tc' i =
      if i ∈ A then .classA
      else
        let cPrev := sliceCumShare r Aᶜ i.1
        let cCurr := sliceCumShare r Aᶜ (i.1 + 1)
        if cCurr ≤ tb' ∨ (cPrev < tb' ∧ tb' < cCurr) then .classB
        else if (tb' ≤ cPrev ∧ cCurr ≤ tc') ∨ (cPrev < tc' ∧ tc' < cCurr) then .classC
        else .classD := by
  classical
  rfl

@[simp, grind =]
theorem twoStageABCDClass_eq_classA_iff {n : ℕ} (r : Fin n → ℝ) (A : Finset (Fin n)) (tb' tc' : ℝ)
    (i : Fin n) : twoStageABCDClass r A tb' tc' i = .classA ↔ i ∈ A := by
  classical
  rw [twoStageABCDClass_def]
  by_cases hA : i ∈ A
  · simp [hA]
  · simp only [hA, ↓reduceIte, iff_false]; split_ifs <;> decide

private theorem slice_prev_lt_iff_le_or_straddle {cPrev cCurr t : ℝ} (hlt : cPrev < cCurr) :
    (cCurr ≤ t ∨ (cPrev < t ∧ t < cCurr)) ↔ cPrev < t :=
  ⟨fun h ↦ h.elim (lt_of_lt_of_le hlt) And.left,
    fun h ↦ (le_or_gt cCurr t).elim Or.inl fun hgt ↦ Or.inr ⟨h, hgt⟩⟩

private theorem slice_band_iff_prev_lt {cPrev cCurr tLow tHigh : ℝ} (hlt : cPrev < cCurr)
    (hlow : tLow ≤ cPrev) :
    ((tLow ≤ cPrev ∧ cCurr ≤ tHigh) ∨ (cPrev < tHigh ∧ tHigh < cCurr)) ↔ cPrev < tHigh :=
  ⟨fun h ↦ h.elim (fun ⟨_, hle⟩ ↦ lt_of_lt_of_le hlt hle) And.left,
    fun h ↦ (le_or_gt cCurr tHigh).elim (fun hle ↦ Or.inl ⟨hlow, hle⟩) fun hgt ↦ Or.inr ⟨h, hgt⟩⟩

private theorem sliceCumShare_compl_eq_of_prefix {n : ℕ} (r : Fin n → ℝ) {A : Finset (Fin n)}
    (hpref : A = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < A.card) {k : ℕ}
    (hk : A.card ≤ k) :
    sliceCumShare r Aᶜ k =
      (cumRevenue r k - cumRevenue r A.card) / (totalRevenue r - cumRevenue r A.card) := by
  rw [sliceCumShare_def, sliceCumRevenue_def, sliceRevenue_def, cumRevenue_def, cumRevenue_def,
    totalRevenue_def]
  have hsum_compl : ∑ j ∈ Aᶜ, r j = (∑ j : Fin n, r j) - ∑ j ∈ A, r j := by
    have := Finset.sum_add_sum_compl A r; linarith
  have hsum_A :
      ∑ j ∈ A, r j = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < A.card), r j := by
    conv_lhs => rw [hpref]
  have hfilter : Aᶜ.filter (fun j : Fin n ↦ (j : ℕ) < k) =
      (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)) \ A := by
    ext j; simp [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_compl, and_comm]
  have hA_sub : A ⊆ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) := fun j hj ↦ by
    rw [hpref] at hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Nat.lt_of_lt_of_le hj hk
  rw [hfilter, Finset.sum_sdiff_eq_sub hA_sub, hsum_compl, hsum_A]

/-- Exact equivalence between two-stage rescaled stratification and single-stage `abcdClass`. -/
theorem twoStageABCDClass_eq_abcdClass {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ}
    (hr : ∀ i, 0 < r i) (hta1 : ta < 1) (hab : ta < tb) (hbc : tb < tc)
    (hexact : cumRevenueShare r
      (Finset.univ.filter fun j : Fin n ↦ abcdClass r ta tb tc j = .classA).card = ta)
    (i : Fin n) :
    twoStageABCDClass r
        (Finset.univ.filter fun j : Fin n ↦ abcdClass r ta tb tc j = .classA)
        (rescaledThreshold ta tb) (rescaledThreshold ta tc) i =
      abcdClass r ta tb tc i := by
  classical
  set A := Finset.univ.filter fun j : Fin n ↦ abcdClass r ta tb tc j = .classA
  have hr0 : ∀ j, 0 ≤ r j := fun j ↦ le_of_lt (hr j)
  have hR : 0 < totalRevenue r := totalRevenue_pos_of_pos (Nat.zero_lt_of_lt i.isLt) hr
  have hpref : A = Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < A.card) := by
    ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_filter_classA_iff_lt_card hr0 j
  by_cases hiA : i ∈ A
  · rw [(Finset.mem_filter.mp hiA).2, twoStageABCDClass_eq_classA_iff]; exact hiA
  · have hi_compl : i ∈ Aᶜ := Finset.mem_compl.mpr hiA
    have hi_ge : A.card ≤ i.1 := by
      have : ¬ i.1 < A.card := fun hlt ↦ hiA (by rw [hpref]; simp [hlt]); omega
    have hlt_share : sliceCumShare r Aᶜ i.1 < sliceCumShare r Aᶜ (i.1 + 1) :=
      sliceCumShare_lt_succ_of_mem hi_compl (hr i)
        (sliceRevenue_pos_of_pos ⟨i, hi_compl⟩ (fun j _ ↦ hr j))
    have hrem_i : sliceCumShare r Aᶜ i.1 = rescaledThreshold ta (cumRevenueShare r i.1) := by
      rw [sliceCumShare_compl_eq_of_prefix r hpref hi_ge,
        remainder_share_eq_rescaledThreshold hR hta1 (by rw [← cumRevenueShare_def]; exact hexact),
        cumRevenueShare_def]
    have hge_ta : ta ≤ cumRevenueShare r i.1 :=
      not_lt.mp (mt (abcdClass_eq_classA_iff r ta tb tc i).mpr
      fun h ↦ hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    have hmono := rescaledThreshold_strictMono hta1
    have hB_iff : (sliceCumShare r Aᶜ (i.1 + 1) ≤ rescaledThreshold ta tb ∨
          (sliceCumShare r Aᶜ i.1 < rescaledThreshold ta tb ∧
            rescaledThreshold ta tb < sliceCumShare r Aᶜ (i.1 + 1))) ↔
        cumRevenueShare r i.1 < tb := by
      rw [slice_prev_lt_iff_le_or_straddle hlt_share, hrem_i, hmono.lt_iff_lt]
    rw [twoStageABCDClass_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiA]
    by_cases hltB : cumRevenueShare r i.1 < tb
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hB_iff.mpr hltB) h]
      exact ((abcdClass_eq_classB_iff r ta tb tc i).mpr ⟨hge_ta, hltB⟩).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hltB (hB_iff.mp h'))]
      have hge_tb : tb ≤ cumRevenueShare r i.1 := not_lt.mp hltB
      have hC_iff : ((rescaledThreshold ta tb ≤ sliceCumShare r Aᶜ i.1 ∧
              sliceCumShare r Aᶜ (i.1 + 1) ≤ rescaledThreshold ta tc) ∨
            (sliceCumShare r Aᶜ i.1 < rescaledThreshold ta tc ∧
              rescaledThreshold ta tc < sliceCumShare r Aᶜ (i.1 + 1))) ↔
          cumRevenueShare r i.1 < tc := by
        rw [slice_band_iff_prev_lt hlt_share (hrem_i ▸ hmono.monotone hge_tb), hrem_i,
          hmono.lt_iff_lt]
      by_cases hltC : cumRevenueShare r i.1 < tc
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hC_iff.mpr hltC) h]
        exact ((abcdClass_eq_classC_iff r (le_of_lt hab) tc i).mpr ⟨hge_tb, hltC⟩).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hltC (hC_iff.mp h'))]
        exact ((abcdClass_eq_classD_iff r (le_of_lt hab) (le_of_lt hbc) i).mpr
          (not_lt.mp hltC)).symm

/-- Explicit non-vacuity witness for `twoStageABCDClass_eq_abcdClass` on the sorted positive
portfolio `r = ![25, 25, 20, 15, 15]` (`totalRevenue = 100`) at `(ta, tb, tc) = (0.25, 0.65, 0.95)`,
where `A = {0}` achieves exact Stage-1 revenue share `cumRevenueShare r 1 = 0.25`. -/
theorem twoStageABCDClass_eq_abcdClass_witness :
    let r : Fin 5 → ℝ := ![25, 25, 20, 15, 15]
    let A := Finset.univ.filter fun i : Fin 5 ↦ abcdClass r 0.25 0.65 0.95 i = .classA
    Antitone r ∧ (∀ i, 0 < r i) ∧ totalRevenue r = 100 ∧
      A = {⟨0, by omega⟩} ∧ cumRevenueShare r A.card = 0.25 ∧
      ∀ i : Fin 5,
        twoStageABCDClass r A (rescaledThreshold 0.25 0.65) (rescaledThreshold 0.25 0.95) i =
          abcdClass r 0.25 0.65 0.95 i := by
  dsimp only
  set r : Fin 5 → ℝ := ![25, 25, 20, 15, 15]
  set A := Finset.univ.filter fun i : Fin 5 ↦ abcdClass r 0.25 0.65 0.95 i = .classA
  have hanti : Antitone r := by
    have hstep : ∀ k : Fin 4, r k.succ ≤ r k.castSucc := fun k ↦ by fin_cases k <;> norm_num [r]
    have haux : ∀ b a : Fin 5, a ≤ b → r b ≤ r a := fun b ↦ Fin.induction
      (fun a ha ↦ (Fin.ext (Nat.eq_zero_of_le_zero ha) : a = 0) ▸ le_rfl)
      (fun k ih a ha ↦ (eq_or_lt_of_le ha).elim (fun h ↦ h ▸ le_rfl)
        fun hlt ↦ (hstep k).trans (ih a (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hlt)))) b
    exact fun _ _ hij ↦ haux _ _ hij
  have hpos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have htot : totalRevenue r = 100 := by
    rw [totalRevenue_def, Fin.sum_univ_five]; norm_num [r]
  have hcum1 : cumRevenue r 1 = 25 := by
    rw [cumRevenue_succ (by omega), cumRevenue_zero]; norm_num [r]
  have hshare1 : cumRevenueShare r 1 = 0.25 := by
    rw [cumRevenueShare_def, hcum1, htot]; norm_num
  have hA : A = {⟨0, by omega⟩} := by
    ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact abcdClass_eq_classA_iff_eq_zero 0.65 0.95 (by omega) hpos (by norm_num)
      (le_of_eq hshare1.symm) i
  have hcard : A.card = 1 := by rw [hA, Finset.card_singleton]
  have hexact : cumRevenueShare r A.card = 0.25 := by rw [hcard, hshare1]
  exact ⟨hanti, hpos, htot, hA, hexact,
    twoStageABCDClass_eq_abcdClass hpos (by norm_num) (by norm_num) (by norm_num) hexact⟩

/-! ### Endogenous First-Pass Threshold Bridge to Productivity Maximization -/

/-- Exact prefix recovery by setting `ta := cumRevenueShare r p` for `1 ≤ p ≤ n`. -/
theorem abcdClass_classA_filter_at_cumRevenueShare {n p : ℕ} {r : Fin n → ℝ} (tb tc : ℝ)
    (hr : ∀ i, 0 < r i) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    Finset.univ.filter (fun i : Fin n ↦ abcdClass r (cumRevenueShare r p) tb tc i = .classA) =
      Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < p := by
  have hR : 0 < totalRevenue r := totalRevenue_pos_of_pos (by omega) hr
  have hstrict : StrictMonoOn (cumRevenueShare r) (Set.Icc 0 n) := by
    intro a _ b hb hab
    have haux : ∀ m, a < m → m ≤ n → cumRevenueShare r a < cumRevenueShare r m := fun m ham hmn ↦ by
      induction m with
      | zero => omega
      | succ k ih =>
        have hk : k < n := Nat.lt_of_succ_le hmn
        have hs := cumRevenueShare_lt_succ hk (hr ⟨k, hk⟩) hR
        exact (eq_or_lt_of_le (Nat.le_of_lt_succ ham)).elim (fun h ↦ h ▸ hs)
          fun h ↦ (ih h (Nat.le_of_lt hk)).trans hs
    exact haux b hab hb.2
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [abcdClass_eq_classA_iff r (cumRevenueShare r p) tb tc i]
  exact hstrict.lt_iff_lt ⟨Nat.zero_le _, Nat.le_of_lt i.isLt⟩ ⟨Nat.zero_le _, hpn⟩

/-- Cardinality of the class-`A` set at `ta = cumRevenueShare r p` equals `p`. -/
theorem card_classA_at_cumRevenueShare {n p : ℕ} {r : Fin n → ℝ} (tb tc : ℝ)
    (hr : ∀ i, 0 < r i) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦
        abcdClass r (cumRevenueShare r p) tb tc i = .classA).card = p := by
  rw [abcdClass_classA_filter_at_cumRevenueShare tb tc hr hp1 hpn]
  have heq : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < p) =
      (Finset.range p).attach.map
        ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) hpn⟩,
          fun _ _ h ↦ Subtype.ext (Fin.mk.inj_iff.mp h)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.1, hi, rfl⟩, fun ⟨_, hm, h⟩ ↦ h ▸ hm⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Combined revenue per item when blending the Stage-1 first-pass class-`A` set at `ta` with `j`
later-pass class-`A` items of combined revenue `J`. -/
noncomputable def firstPassBlendedProductivity {n : ℕ} (r : Fin n → ℝ) (j : ℕ) (J ta tb tc : ℝ) :
    ℝ :=
  let A := Finset.univ.filter fun i : Fin n ↦ abcdClass r ta tb tc i = .classA
  ((∑ i ∈ A, r i) + J) / ((A.card : ℝ) + (j : ℝ))

/-- Definitional unfolding of `firstPassBlendedProductivity`. -/
theorem firstPassBlendedProductivity_def {n : ℕ} (r : Fin n → ℝ) (j : ℕ) (J ta tb tc : ℝ) :
    firstPassBlendedProductivity r j J ta tb tc =
      let A := Finset.univ.filter fun i : Fin n ↦ abcdClass r ta tb tc i = .classA
      ((∑ i ∈ A, r i) + J) / ((A.card : ℝ) + (j : ℝ)) := by
  rfl

/-- Multi-pass blended productivity bridge: combining the Stage-1 first-pass class-`A` set `A₁`
with a disjoint set `B` of `j` later-pass class-`A` items of total revenue `J` yields average
item revenue equal to `firstPassBlendedProductivity r j J ta tb tc`. -/
theorem multiPassTierASet_blendedProductivity_eq {n j : ℕ} (r : Fin n → ℝ) (ta tb tc : ℝ)
    (B : Finset (Fin n)) (hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦
      abcdClass r ta tb tc i = .classA) B) (hj : B.card = j) (J : ℝ)
    (hJ : ∑ i ∈ B, r i = J) :
    let A₁ := Finset.univ.filter fun i : Fin n ↦ abcdClass r ta tb tc i = .classA
    (∑ i ∈ A₁ ∪ B, r i) / ((A₁ ∪ B).card : ℝ) =
      firstPassBlendedProductivity r j J ta tb tc := by
  dsimp only
  rw [firstPassBlendedProductivity_def, Finset.sum_union hdisj,
    Finset.card_union_of_disjoint hdisj, Nat.cast_add, hJ, hj]

/-- For nonnegative `r`, `firstPassBlendedProductivity` equals `blendedProductivity r j J A.card`.
-/
theorem firstPassBlendedProductivity_eq_blendedProductivity {n : ℕ} {r : Fin n → ℝ} (j : ℕ)
    (J ta tb tc : ℝ) (hr : ∀ i, 0 ≤ r i) :
    firstPassBlendedProductivity r j J ta tb tc =
      blendedProductivity r j J
        (Finset.univ.filter fun i : Fin n ↦ abcdClass r ta tb tc i = .classA).card := by
  rw [firstPassBlendedProductivity_def, blendedProductivity_def]
  dsimp only; rw [sum_classA_eq_cumRevenue hr, cumRevenue_def]

/-- At `ta = cumRevenueShare r p`, `firstPassBlendedProductivity` equals
`blendedProductivity r j J p`. -/
theorem firstPassBlendedProductivity_at_cumRevenueShare {n p : ℕ} {r : Fin n → ℝ} (j : ℕ)
    (J tb tc : ℝ) (hr : ∀ i, 0 < r i) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    firstPassBlendedProductivity r j J (cumRevenueShare r p) tb tc =
      blendedProductivity r j J p := by
  rw [firstPassBlendedProductivity_eq_blendedProductivity j J (cumRevenueShare r p) tb tc
    (fun i ↦ le_of_lt (hr i)), card_classA_at_cumRevenueShare tb tc hr hp1 hpn]

/-- Endogenous first-pass threshold maximization theorem. -/
theorem exists_endogenous_ta_maximizing_blendedProductivity {n : ℕ} {r : Fin n → ℝ}
    (hn : 0 < n) (hr_anti : Antitone r) (hr : ∀ i, 0 < r i) {j : ℕ} (hj : 0 < j) (J tb tc : ℝ) :
    ∃ (pStar : ℕ) (hpStar : pStar ∈ Set.Icc 1 n) (taStar : ℝ),
      taStar ∈ Set.Ioc (0 : ℝ) 1 ∧ taStar = cumRevenueShare r pStar ∧
        IsMaxOn (blendedProductivity r j J) (Set.Icc 1 n) pStar ∧
        (∀ hp1 : 1 < pStar, blendedProductivity r j J pStar ≤
          r ⟨pStar - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos) hpStar.2⟩) ∧
        (∀ hpn : pStar < n, r ⟨pStar, hpn⟩ ≤ blendedProductivity r j J pStar) ∧
        firstPassBlendedProductivity r j J taStar tb tc = blendedProductivity r j J pStar ∧
        ∀ ta : ℝ, 0 < ta →
          firstPassBlendedProductivity r j J ta tb tc ≤
            firstPassBlendedProductivity r j J taStar tb tc := by
  obtain ⟨p0, hp0_Icc, hp0_max, hp0_left, hp0_right⟩ :=
    exists_crossing_max_blendedProductivity hr_anti hj J
  have hR : 0 < totalRevenue r := totalRevenue_pos_of_pos hn hr
  have h0_pos : 0 < cumRevenueShare r 1 := by
    rw [cumRevenueShare_def, cumRevenue_one r hn]; exact div_pos (hr ⟨0, hn⟩) hR
  have hta_mem : ∀ p, 1 ≤ p → p ≤ n → cumRevenueShare r p ∈ Set.Ioc (0 : ℝ) 1 := fun p hp1 _ ↦
    ⟨lt_of_lt_of_le h0_pos (cumRevenueShare_mono (fun i ↦ le_of_lt (hr i)) hp1),
      cumRevenueShare_le_one (fun i ↦ le_of_lt (hr i)) p⟩
  rcases eq_or_lt_of_le hp0_Icc.1 with rfl | hp0_pos
  · have hp1_Icc : 1 ∈ Set.Icc 1 n := ⟨le_rfl, hn⟩
    have hr0_le := hp0_right hn
    have hr0_le_one : r ⟨0, hn⟩ ≤ blendedProductivity r j J 1 := by
      rw [blendedProductivity_zero, secondProductivity_def] at hr0_le
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [blendedProductivity_def, Nat.cast_one, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + j),
        show (∑ i : Fin n with i.val < 1, r i) =
          r ⟨0, hn⟩ by rw [← cumRevenue_def, cumRevenue_one r hn]]
      linarith [(le_div_iff₀ hj_pos).mp hr0_le]
    have hright1 : ∀ hn1 : 1 < n, r ⟨1, hn1⟩ ≤ blendedProductivity r j J 1 := fun hn1 ↦
      (hr_anti (Fin.mk_le_mk.mpr (by omega : 0 ≤ 1))).trans hr0_le_one
    have hmax1 : IsMaxOn (blendedProductivity r j J) (Set.Icc 1 n) 1 := fun q hq ↦
      blendedProductivity_antitoneOn_above_crossing hr_anti hj J hright1 hp1_Icc hq hq.1
    have hval1 := firstPassBlendedProductivity_at_cumRevenueShare j J tb tc hr le_rfl hn
    refine ⟨1, hp1_Icc, cumRevenueShare r 1, hta_mem 1 le_rfl hn, rfl, hmax1,
      fun hlt ↦ absurd hlt (by omega), hright1, hval1, fun ta hta ↦ ?_⟩
    rw [firstPassBlendedProductivity_eq_blendedProductivity j J ta tb tc (fun i ↦ le_of_lt (hr i)),
      hval1]
    exact hmax1 ⟨Finset.card_pos.mpr (classA_nonempty r tb tc hn hta),
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩
  · have hp0_Icc1 : p0 ∈ Set.Icc 1 n := ⟨hp0_pos, hp0_Icc.2⟩
    have hmax0 : IsMaxOn (blendedProductivity r j J) (Set.Icc 1 n) p0 := fun q hq ↦
      hp0_max ⟨Nat.zero_le q, hq.2⟩
    have hval0 :=
      firstPassBlendedProductivity_at_cumRevenueShare j J tb tc hr hp0_Icc1.1 hp0_Icc1.2
    refine ⟨p0, hp0_Icc1, cumRevenueShare r p0, hta_mem p0 hp0_Icc1.1 hp0_Icc1.2, rfl, hmax0,
      fun hp1 ↦ hp0_left (Nat.lt_trans Nat.zero_lt_one hp1), hp0_right, hval0, fun ta hta ↦ ?_⟩
    rw [firstPassBlendedProductivity_eq_blendedProductivity j J ta tb tc (fun i ↦ le_of_lt (hr i)),
      hval0]
    exact hmax0 ⟨Finset.card_pos.mpr (classA_nonempty r tb tc hn hta),
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩

/-- Instantiation of endogenous first-pass threshold maximization on `table5Revenue`. -/
theorem table5_endogenous_ta_maximizer (tb tc : ℝ) :
    totalRevenue table5Revenue = 540 ∧ cumRevenueShare table5Revenue 5 = 20 / 27 ∧
      (20 / 27 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      Finset.univ.filter (fun i : Fin 9 ↦ abcdClass table5Revenue (20 / 27) tb tc i = .classA) =
        Finset.univ.filter (fun i : Fin 9 ↦ (i : ℕ) < 5) ∧
      firstPassBlendedProductivity table5Revenue 3 60 (20 / 27) tb tc = 115 / 2 ∧
      ∀ ta : ℝ, 0 < ta →
        firstPassBlendedProductivity table5Revenue 3 60 ta tb tc ≤ 115 / 2 := by
  have hsum_all : totalRevenue table5Revenue = 540 := by
    have h9 := table5_prefixProductivity_values.2.2.2.2.2.2.2.2
    rw [prefixProductivity_self, ← totalRevenue_def] at h9; linarith
  have hcum5 : cumRevenue table5Revenue 5 = 400 := by
    have h5 := table5_prefixProductivity_values.2.2.2.2.1
    have hmul := mul_prefixProductivity table5Revenue 5
    rw [h5] at hmul; norm_num at hmul; rw [cumRevenue_def, ← hmul]
  have hshare5 : cumRevenueShare table5Revenue 5 = 20 / 27 := by
    rw [cumRevenueShare_def, hcum5, hsum_all]; norm_num
  have hblend5 : blendedProductivity table5Revenue 3 60 5 = 115 / 2 := by
    linarith [table5_blendedProductivity_values.2.2.2.2.2.1]
  refine ⟨hsum_all, hshare5, ⟨by norm_num, by norm_num⟩,
    hshare5 ▸ abcdClass_classA_filter_at_cumRevenueShare tb tc table5Revenue_pos
      (by omega) (by omega),
    by rw [← hshare5, firstPassBlendedProductivity_at_cumRevenueShare 3 60 tb tc
      table5Revenue_pos (by omega) (by omega), hblend5], fun ta hta ↦ ?_⟩
  rw [firstPassBlendedProductivity_eq_blendedProductivity 3 60 ta tb tc
    (fun i ↦ le_of_lt (table5Revenue_pos i)), ← hblend5]
  exact table5_isMaxOn_Icc_one
    ⟨Finset.card_pos.mpr (classA_nonempty table5Revenue tb tc (by omega) hta),
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 9)⟩

end Papers.arxiv_2106_02917

end
