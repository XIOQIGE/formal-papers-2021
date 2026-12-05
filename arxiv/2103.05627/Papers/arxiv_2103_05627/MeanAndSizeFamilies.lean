module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, "Survival functions versus conditional aggregation-based survival functions
   on discrete space", arXiv:2103.05627v2, https://arxiv.org/abs/2103.05627v2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2103_05627.AggregationFamilies

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Power-Mean, Sum, Hybrid, and Size-Based Conditional Aggregation Families

This module formalizes the additive, power-mean, hybrid, and outer-size families of conditional
aggregation operators together with the introductory coincidence identities and Table 1 visual
benchmark from Sections 1 and 2 of Basarik, Borzová, and Halčinová (`arXiv:2103.05627v2`) under
standard Lean axioms:

- additive sum size (`sumSize`) and counting-normalized power-mean size (`powerMeanSize`) satisfying
  `IsSizeOp`;
- conditional `p`-means (`pMeanOn`, `pMean`), conditional sums (`sumOn`, `sum`), disjunctiveness of
  `sum`, hybrid max-sum FCA (`hybridMaxSum`, `hybridMaxSum_eq_sum`), and outer-size families
  (`sizeOn`, `size`);
- coincidence identities for singleton-containing power-mean size families
  (`size_powerMeanSize_eq_max`) and `sum` under weakest monotone set measures
  (`genSurvivalFun_sum_weakest`), plus the sample measure and vector on `Fin 3`
  (`tableZeroMeasure`, `tableZeroVec`, `tableZeroMeasure_survivalFun_five_halves`).

## Main declarations

- `Papers.«arxiv-2103.05627».sumSize`, `Papers.«arxiv-2103.05627».powerMeanSize`
- `Papers.«arxiv-2103.05627».CondAggregationFamily.pMeanOn`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.pMeanOn_one_op_of_nonempty`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.pMean`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.pMean_one_op_of_nonempty`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.sumOn`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.sum`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.hybridMaxSum`
- `Papers.«arxiv-2103.05627».CondAggregationFamily.sizeOn`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.size`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.sizeOn_sum_eq_sum`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.size_powerMeanSize_eq_max`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.genSurvivalFun_sum_weakest`
- `Papers.«arxiv-2103.05627».tableZeroMeasure`, `Papers.«arxiv-2103.05627».tableZeroVec`,
  `Papers.«arxiv-2103.05627».isNormalized_tableZeroMeasure`,
  `Papers.«arxiv-2103.05627».tableZeroMeasure_survivalFun_five_halves`

## Source correspondence

Compiled source `main_rev_clear.tex` (Sections 1–2):
- `\label{tabulka_0}`: `tableZeroMeasure`, `tableZeroVec`, `isNormalized_tableZeroMeasure`,
  `tableZeroMeasure_survivalFun_five_halves`.
- Section 1 introductory coincidence list & Footnotes 1–2: `powerMeanSize`,
  `isSizeOp_powerMeanSize`, `CondAggregationFamily.size_powerMeanSize_eq_max`,
  `CondAggregationFamily.genSurvivalFun_sum_weakest`.
- `\label{pr aggr}` (items iv–v) & `p = 1` arithmetic-mean remark: `CondAggregationFamily.pMeanOn`,
  `CondAggregationFamily.pMeanOn_one_op_of_nonempty`, `CondAggregationFamily.pMean`,
  `CondAggregationFamily.pMean_one_op_of_nonempty`, `CondAggregationFamily.sizeOn`, `sumSize`,
  `CondAggregationFamily.sizeOn_sum_eq_sum`.
- Section 2 hybrid FCA & Section 4 disjunctiveness: `CondAggregationFamily.hybridMaxSum`,
  `CondAggregationFamily.setMax_le_sum_op`, `CondAggregationFamily.isDisjunctiveOn_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal

private lemma indicator_indicator_compl_eq_zero {α : Type*} (B : Set α) (y : α → ℝ≥0) :
    B.indicator (Bᶜ.indicator y) = 0 := by
  funext i
  by_cases hi : i ∈ B <;> simp [hi]

private lemma sum_indicator_singleton {α : Type*} [Fintype α] (i : α) (f : α → ℝ≥0) :
    ∑ j : α, ({i} : Set α).indicator f j = f i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_indicator_const {α : Type*} [Fintype α] (D : Set α) (c : ℝ≥0) :
    ∑ i : α, D.indicator (fun _ ↦ c) i = (D.ncard : ℝ≥0) * c := by
  classical
  have hfilter : ∑ i : α, D.indicator (fun _ ↦ c) i = ∑ _i ∈ D.toFinset, c := by
    rw [← Finset.sum_subset (Finset.subset_univ D.toFinset)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [indicator_of_mem (Set.mem_toFinset.mp hi)]
    · intro i _ hi
      rw [indicator_of_notMem (fun h ↦ hi (Set.mem_toFinset.mpr h))]
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']

/-! ### 1. Sum Size and Power-Mean Size -/

/-- Additive *sum size* `s_{\mathrm{sum}}(x)(G) = ∑ i, G.indicator x i` on a finite type `α`. -/
noncomputable def sumSize {α : Type*} [Fintype α] (x : α → ℝ≥0) (G : Set α) : ℝ≥0 :=
  ∑ i : α, G.indicator x i

/-- Definitional unfolding of `sumSize`. -/
lemma sumSize_def {α : Type*} [Fintype α] (x : α → ℝ≥0) :
    sumSize x = fun G ↦ ∑ i : α, G.indicator x i := rfl

@[simp, grind =]
lemma sumSize_apply {α : Type*} [Fintype α] (x : α → ℝ≥0) (G : Set α) :
    sumSize x G = ∑ i : α, G.indicator x i := rfl

/-- `sumSize` satisfies `IsSizeOp`. -/
theorem isSizeOp_sumSize {α : Type*} [Fintype α] : IsSizeOp (sumSize (α := α)) where
  apply_empty _ := by simp
  zero_apply _ := by simp
  mono_vec _ _ hxy D := Finset.sum_le_sum fun i _ ↦ indicator_le_indicator (hxy i)

/-- Counting-normalized *power-mean size* `s_{\#, p}(x)(D)` (`p > 0`), equal to
`((∑ i, D.indicator (x · ^ p) i) / D.ncard) ^ (1 / p)` on nonempty `D` and `0` on `∅`. -/
noncomputable def powerMeanSize {α : Type*} [Fintype α] (p : ℝ) (x : α → ℝ≥0) (D : Set α) :
    ℝ≥0 := by
  classical
  exact if D.Nonempty then
    ((∑ i : α, D.indicator (fun j ↦ (x j) ^ p) i) / (D.ncard : ℝ≥0)) ^ (1 / p)
  else 0

/-- Definitional unfolding of `powerMeanSize`. -/
lemma powerMeanSize_def {α : Type*} [Fintype α] (p : ℝ) (x : α → ℝ≥0) (D : Set α)
    [Decidable D.Nonempty] :
    powerMeanSize p x D =
      if D.Nonempty then
        ((∑ i : α, D.indicator (fun j ↦ (x j) ^ p) i) / (D.ncard : ℝ≥0)) ^ (1 / p)
      else 0 :=
  ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Evaluation of `powerMeanSize` on a nonempty subset `D`. -/
lemma powerMeanSize_of_nonempty {α : Type*} [Fintype α] (p : ℝ) (x : α → ℝ≥0) {D : Set α}
    (hD : D.Nonempty) :
    powerMeanSize p x D =
      ((∑ i : α, D.indicator (fun j ↦ (x j) ^ p) i) / (D.ncard : ℝ≥0)) ^ (1 / p) := by
  classical
  rw [powerMeanSize_def, ite_eq_left_iff.mpr fun h ↦ absurd hD h]

@[simp, grind =]
lemma powerMeanSize_empty {α : Type*} [Fintype α] (p : ℝ) (x : α → ℝ≥0) :
    powerMeanSize p x ∅ = 0 := by
  classical
  rw [powerMeanSize_def, ite_eq_right_iff.mpr fun h ↦ absurd h Set.not_nonempty_empty]

/-- On any singleton `{i}` and `p > 0`, `powerMeanSize p x {i} = x i`. -/
@[simp]
lemma powerMeanSize_singleton {α : Type*} [Fintype α] {p : ℝ} (hp : 0 < p) (x : α → ℝ≥0) (i : α) :
    powerMeanSize p x {i} = x i := by
  rw [powerMeanSize_of_nonempty p x (singleton_nonempty i), sum_indicator_singleton,
    Set.ncard_singleton, Nat.cast_one, div_one, NNReal.rpow_inv_rpow_self hp.ne']

/-- For `p > 0`, `powerMeanSize p` satisfies `IsSizeOp`. -/
theorem isSizeOp_powerMeanSize {α : Type*} [Fintype α] {p : ℝ} (hp : 0 < p) :
    IsSizeOp (powerMeanSize (α := α) p) where
  apply_empty x := powerMeanSize_empty p x
  zero_apply D := by
    rcases D.eq_empty_or_nonempty with rfl | hD
    · exact powerMeanSize_empty p 0
    · rw [powerMeanSize_of_nonempty p 0 hD]
      have hsum : ∑ i : α, D.indicator (fun j ↦ ((0 : α → ℝ≥0) j) ^ p) i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i ∈ D
        · simp [hi, NNReal.zero_rpow hp.ne']
        · simp [hi]
      rw [hsum, zero_div, NNReal.zero_rpow (one_div_ne_zero hp.ne')]
  mono_vec x y hxy D := by
    rcases D.eq_empty_or_nonempty with rfl | hD
    · simp
    · rw [powerMeanSize_of_nonempty p x hD, powerMeanSize_of_nonempty p y hD]
      have hsum :
          ∑ i : α, D.indicator (fun j ↦ (x j) ^ p) i ≤
            ∑ i : α, D.indicator (fun j ↦ (y j) ^ p) i :=
        Finset.sum_le_sum fun i _ ↦
          indicator_le_indicator (NNReal.rpow_le_rpow (hxy i) hp.le)
      exact NNReal.rpow_le_rpow (div_le_div_of_nonneg_right hsum zero_le) (by positivity)

/-- Pointwise upper bound `powerMeanSize p y D ≤ setMax D y` for `p > 0`. -/
lemma powerMeanSize_le_setMax {α : Type*} [Fintype α] {p : ℝ} (hp : 0 < p) (y : α → ℝ≥0)
    (D : Set α) :
    powerMeanSize p y D ≤ setMax D y := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  · rw [powerMeanSize_of_nonempty p y hD]
    have hcard_pos : 0 < D.ncard := (Set.ncard_pos D.toFinite).mpr hD
    have hcard_ne : (D.ncard : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hsum :
        ∑ i : α, D.indicator (fun j ↦ (y j) ^ p) i ≤ (D.ncard : ℝ≥0) * (setMax D y) ^ p := by
      rw [← sum_indicator_const D ((setMax D y) ^ p)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ D
      · rw [indicator_of_mem hi, indicator_of_mem hi]
        exact NNReal.rpow_le_rpow (le_setMax hi) hp.le
      · rw [indicator_of_notMem hi, indicator_of_notMem hi]
    have hdiv :
        (∑ i : α, D.indicator (fun j ↦ (y j) ^ p) i) / (D.ncard : ℝ≥0) ≤ (setMax D y) ^ p :=
      (div_le_div_of_nonneg_right hsum zero_le).trans_eq (mul_div_cancel_left₀ _ hcard_ne)
    exact (NNReal.rpow_le_rpow hdiv (by positivity)).trans_eq
      (NNReal.rpow_inv_rpow_self hp.ne' (setMax D y))

/-! ### 2. Conditional `p`-Mean, Sum, Hybrid, and Size-Based Families -/

namespace CondAggregationFamily

section PMeanFamilies

/-- Conditional `p`-mean FCA `𝒜^{p\text{-}\mathrm{mean}, ℰ}` (`p > 0`) on a finite type `α`. -/
noncomputable def pMeanOn {α : Type*} [Fintype α] (p : ℝ) (hp : 0 < p) (ℰ : Set (Set α))
    (hempty : ∅ ∈ ℰ) : CondAggregationFamily α where
  sets := ℰ
  op E x := powerMeanSize p x E
  empty_mem := hempty
  op_empty x := powerMeanSize_empty p x
  isCondAggregationOp E _ hne :=
    { mono_on := fun x y hxy ↦ by
        have h1 : powerMeanSize p (E.indicator x) E ≤ powerMeanSize p (E.indicator y) E :=
          (isSizeOp_powerMeanSize hp).mono_vec (fun i ↦ indicator_le_indicator' (hxy i)) E
        have hEq : ∀ z : α → ℝ≥0, powerMeanSize p (E.indicator z) E = powerMeanSize p z E := by
          intro z
          rw [powerMeanSize_of_nonempty p _ hne, powerMeanSize_of_nonempty p z hne]
          congr 2
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ E <;> simp [hi]
        rwa [hEq x, hEq y] at h1
      indicator_compl_one := by
        rw [powerMeanSize_of_nonempty p _ hne]
        have hsum : ∑ i : α, E.indicator (fun j ↦ (Eᶜ.indicator (1 : α → ℝ≥0) j) ^ p) i = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i ∈ E
          · simp [hi, NNReal.zero_rpow hp.ne']
          · simp [hi]
        rw [hsum, zero_div, NNReal.zero_rpow (one_div_ne_zero hp.ne')] }

variable {α : Type*} [Fintype α]

@[simp, grind =]
lemma pMeanOn_sets (p : ℝ) (hp : 0 < p) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    (pMeanOn p hp ℰ hempty).sets = ℰ := rfl

@[simp, grind =]
lemma pMeanOn_op (p : ℝ) (hp : 0 < p) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) (E : Set α)
    (x : α → ℝ≥0) :
    (pMeanOn p hp ℰ hempty).op E x = powerMeanSize p x E := rfl

/-- Evaluation of `(pMeanOn p hp ℰ hempty).op E x` on any nonempty `E : Set α`. -/
lemma pMeanOn_op_of_nonempty (p : ℝ) (hp : 0 < p) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) {E : Set α}
    (hE : E.Nonempty) (x : α → ℝ≥0) :
    (pMeanOn p hp ℰ hempty).op E x =
      ((∑ i : α, E.indicator (fun j ↦ (x j) ^ p) i) / (E.ncard : ℝ≥0)) ^ (1 / p) :=
  powerMeanSize_of_nonempty p x hE

lemma pMeanOn_op_singleton (p : ℝ) (hp : 0 < p) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) (i : α)
    (x : α → ℝ≥0) :
    (pMeanOn p hp ℰ hempty).op {i} x = x i :=
  powerMeanSize_singleton hp x i

/-- For `p = 1`, the conditional `p`-mean on a nonempty subset `E` reduces to the conditional
arithmetic mean `(∑ i, E.indicator x i) / E.ncard`. -/
theorem pMeanOn_one_op_of_nonempty (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) {E : Set α}
    (hE : E.Nonempty) (x : α → ℝ≥0) :
    (pMeanOn 1 zero_lt_one ℰ hempty).op E x = (∑ i : α, E.indicator x i) / (E.ncard : ℝ≥0) := by
  rw [pMeanOn_op_of_nonempty 1 zero_lt_one ℰ hempty hE x]
  simp only [div_one, NNReal.rpow_one]

end PMeanFamilies

section PMeanUniv

/-- Full power-set conditional `p`-mean FCA `𝒜^{p\text{-}\mathrm{mean}}` (`p > 0`). -/
noncomputable def pMean (α : Type*) [Fintype α] (p : ℝ) (hp : 0 < p) : CondAggregationFamily α :=
  pMeanOn p hp Set.univ (Set.mem_univ ∅)

/-- Definitional unfolding of `CondAggregationFamily.pMean`. -/
lemma pMean_def (α : Type*) [Fintype α] (p : ℝ) (hp : 0 < p) :
    pMean α p hp = pMeanOn p hp Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =]
lemma pMean_sets (α : Type*) [Fintype α] (p : ℝ) (hp : 0 < p) :
    (pMean α p hp).sets = Set.univ := rfl

@[simp, grind =]
lemma pMean_op {α : Type*} [Fintype α] (p : ℝ) (hp : 0 < p) (E : Set α) (x : α → ℝ≥0) :
    (pMean α p hp).op E x = powerMeanSize p x E := rfl

/-- Evaluation of `(pMean α p hp).op E x` on a nonempty subset `E`. -/
lemma pMean_op_of_nonempty {α : Type*} [Fintype α] (p : ℝ) (hp : 0 < p) {E : Set α}
    (hE : E.Nonempty) (x : α → ℝ≥0) :
    (pMean α p hp).op E x =
      ((∑ i : α, E.indicator (fun j ↦ (x j) ^ p) i) / (E.ncard : ℝ≥0)) ^ (1 / p) :=
  pMeanOn_op_of_nonempty p hp Set.univ (Set.mem_univ ∅) hE x

lemma pMean_op_singleton {α : Type*} [Fintype α] (p : ℝ) (hp : 0 < p) (i : α) (x : α → ℝ≥0) :
    (pMean α p hp).op {i} x = x i :=
  pMeanOn_op_singleton p hp Set.univ (Set.mem_univ ∅) i x

/-- For `p = 1`, the full power-set conditional `p`-mean on a nonempty subset `E` reduces to the
conditional arithmetic mean `(∑ i, E.indicator x i) / E.ncard`. -/
theorem pMean_one_op_of_nonempty {α : Type*} [Fintype α] {E : Set α} (hE : E.Nonempty)
    (x : α → ℝ≥0) :
    (pMean α 1 zero_lt_one).op E x = (∑ i : α, E.indicator x i) / (E.ncard : ℝ≥0) :=
  pMeanOn_one_op_of_nonempty Set.univ (Set.mem_univ ∅) hE x

end PMeanUniv

section SumOnFamilies

/-- Conditional-sum FCA `𝒜^{\mathrm{sum}, ℰ}` on a finite type `α`, sending `(E, x)` to
`∑ i : α, E.indicator x i`. -/
noncomputable def sumOn {α : Type*} [Fintype α] (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    CondAggregationFamily α where
  sets := ℰ
  op E x := ∑ i : α, E.indicator x i
  empty_mem := hempty
  op_empty _ := by simp
  isCondAggregationOp E _ _ :=
    ⟨fun _ _ hxy ↦ Finset.sum_le_sum fun i _ ↦ indicator_le_indicator' (hxy i),
      by rw [indicator_indicator_compl_eq_zero]; simp⟩

variable {α : Type*} [Fintype α]

@[simp, grind =]
lemma sumOn_sets (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) : (sumOn ℰ hempty).sets = ℰ := rfl

@[simp, grind =]
lemma sumOn_op (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) (E : Set α) (x : α → ℝ≥0) :
    (sumOn ℰ hempty).op E x = ∑ i : α, E.indicator x i := rfl

/-- Singleton evaluation of `CondAggregationFamily.sumOn`. -/
lemma sumOn_op_singleton (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) (i : α) (x : α → ℝ≥0) :
    (sumOn ℰ hempty).op {i} x = x i :=
  sum_indicator_singleton i x

/-- `CondAggregationFamily.sumOn` is set-monotone. -/
theorem isSetMonotone_sumOn (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    (sumOn ℰ hempty).IsSetMonotone :=
  fun _ _ _ _ hEF x ↦
    Finset.sum_le_sum fun i _ ↦ indicator_le_indicator_of_subset (f := x) hEF (fun _ ↦ zero_le) i

end SumOnFamilies

section SumAndHybridUniv

/-- Full power-set conditional-sum FCA `𝒜^{\mathrm{sum}}` on a finite type `α`. -/
noncomputable def sum (α : Type*) [Fintype α] : CondAggregationFamily α :=
  sumOn Set.univ (Set.mem_univ ∅)

/-- Definitional unfolding of `CondAggregationFamily.sum`. -/
lemma sum_def (α : Type*) [Fintype α] :
    CondAggregationFamily.sum α = sumOn Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =]
lemma sum_sets (α : Type*) [Fintype α] : (CondAggregationFamily.sum α).sets = Set.univ := rfl

@[simp, grind =]
lemma sum_op {α : Type*} [Fintype α] (E : Set α) (x : α → ℝ≥0) :
    (CondAggregationFamily.sum α).op E x = ∑ i : α, E.indicator x i := rfl

/-- Singleton evaluation of `CondAggregationFamily.sum`. -/
lemma sum_op_singleton {α : Type*} [Fintype α] (i : α) (x : α → ℝ≥0) :
    (CondAggregationFamily.sum α).op {i} x = x i :=
  sum_indicator_singleton i x

/-- `CondAggregationFamily.sum` is set-monotone. -/
theorem isSetMonotone_sum (α : Type*) [Fintype α] : (CondAggregationFamily.sum α).IsSetMonotone :=
  isSetMonotone_sumOn Set.univ (Set.mem_univ ∅)

/-- Pointwise disjunctiveness bound `setMax E x ≤ (CondAggregationFamily.sum α).op E x`. -/
theorem setMax_le_sum_op {α : Type*} [Fintype α] (E : Set α) (x : α → ℝ≥0) :
    setMax E x ≤ (CondAggregationFamily.sum α).op E x := by
  refine setMax_le_iff.mpr fun i hi ↦ ?_
  calc x i = E.indicator x i := (indicator_of_mem hi x).symm
    _ ≤ ∑ j : α, E.indicator x j :=
      Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)

/-- Every conditional-sum operator `(sumOn ℰ hempty).op E` is disjunctive on `E`. -/
theorem isDisjunctiveOn_sumOn {α : Type*} [Fintype α] (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ)
    (E : Set α) :
    IsDisjunctiveOn E ((sumOn ℰ hempty).op E) :=
  setMax_le_sum_op E

/-- `(CondAggregationFamily.sum α).op E` is disjunctive on `E` for every `E : Set α`. -/
theorem isDisjunctiveOn_sum {α : Type*} [Fintype α] (E : Set α) :
    IsDisjunctiveOn E ((CondAggregationFamily.sum α).op E) :=
  setMax_le_sum_op E

/-- Hybrid piecewise FCA on `Set.univ`, defined explicitly as `0` on `∅`, `setMax` on singletons,
and `sum` on all remaining subsets. -/
noncomputable def hybridMaxSum (α : Type*) [Fintype α] : CondAggregationFamily α where
  sets := Set.univ
  op E x := by
    classical
    exact if E = ∅ then 0 else if ∃ i : α, E = {i} then setMax E x else ∑ i : α, E.indicator x i
  empty_mem := Set.mem_univ ∅
  op_empty _ := by
    classical
    simp
  isCondAggregationOp E _ hne := by
    classical
    refine ⟨fun x y hxy ↦ ?_, ?_⟩
    · simp only [hne.ne_empty, ↓reduceIte]
      split_ifs with hsing
      · exact (maxOn (α := α) Set.univ (mem_univ ∅)).op_mono_on (mem_univ E) hxy
      · exact (sum α).op_mono_on (mem_univ E) hxy
    · simp only [hne.ne_empty, ↓reduceIte]
      split_ifs with hsing
      · exact setMax_indicator_compl_eq_zero E 1
      · rw [indicator_indicator_compl_eq_zero]
        simp

@[simp, grind =]
lemma hybridMaxSum_sets (α : Type*) [Fintype α] : (hybridMaxSum α).sets = Set.univ := rfl

@[simp]
lemma hybridMaxSum_op_singleton {α : Type*} [Fintype α] (i : α) (x : α → ℝ≥0) :
    (hybridMaxSum α).op {i} x = setMax {i} x := by
  classical
  change (if ({i} : Set α) = ∅ then 0
    else if ∃ j : α, ({i} : Set α) = {j} then setMax {i} x
    else ∑ j : α, ({i} : Set α).indicator x j) = setMax {i} x
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (singleton_ne_empty i),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, rfl⟩ h]

/-- Evaluation of `CondAggregationFamily.hybridMaxSum` on nonempty non-singleton subsets. -/
lemma hybridMaxSum_op_of_not_singleton {α : Type*} [Fintype α] {E : Set α} (hne : E.Nonempty)
    (hsing : ¬ ∃ i : α, E = {i}) (x : α → ℝ≥0) :
    (hybridMaxSum α).op E x = ∑ i : α, E.indicator x i := by
  classical
  change (if E = ∅ then 0 else if ∃ j : α, E = {j} then setMax E x else ∑ j : α, E.indicator x j) =
    ∑ i : α, E.indicator x i
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne.ne_empty,
    ite_eq_right_iff.mpr fun h ↦ absurd h hsing]

/-- Because `setMax` and `sum` agree on `∅` and on singletons, `hybridMaxSum α` coincides
extensionally with `CondAggregationFamily.sum α`. -/
theorem hybridMaxSum_eq_sum (α : Type*) [Fintype α] :
    hybridMaxSum α = CondAggregationFamily.sum α := by
  classical
  refine CondAggregationFamily.ext rfl (funext₂ fun E x ↦ ?_)
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  · by_cases hsing : ∃ i : α, E = {i}
    · rcases hsing with ⟨i, rfl⟩
      rw [hybridMaxSum_op_singleton, setMax_singleton, sum_op_singleton]
    · rw [hybridMaxSum_op_of_not_singleton hne hsing, sum_op]

/-- `CondAggregationFamily.hybridMaxSum` is set-monotone. -/
theorem isSetMonotone_hybridMaxSum (α : Type*) [Fintype α] : (hybridMaxSum α).IsSetMonotone := by
  rw [hybridMaxSum_eq_sum]
  exact isSetMonotone_sum α

/-- Under the weakest monotone set measure `μ.weakest`, the generalized survival function of
`CondAggregationFamily.sum α` coincides with `μ.weakest.survivalFun` for every vector `x` and
threshold `t`. -/
@[simp]
theorem genSurvivalFun_sum_weakest {α : Type*} [Fintype α] (μ : MonotoneMeasure α)
    (x : α → ℝ≥0) (t : ℝ≥0) :
    (CondAggregationFamily.sum α).genSurvivalFun μ.weakest x t = μ.weakest.survivalFun x t := by
  classical
  by_cases hall : ∀ i : α, t < x i
  · have huniv : {i : α | t < x i} = Set.univ := eq_univ_of_forall hall
    rw [μ.weakest.survivalFun_apply, huniv, μ.weakest_univ]
    refine le_antisymm ((genSurvivalFun_le_univ _ μ.weakest x t).trans_eq (μ.weakest_univ)) ?_
    refine le_genSurvivalFun_iff.mpr fun E _ hop ↦ ?_
    rcases E.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    · have hle : x i₀ ≤ t :=
        ((le_setMax hi₀).trans (setMax_le_sum_op E x)).trans hop
      exact absurd (hall i₀) (not_lt.mpr hle)
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have hne_univ : {i : α | t < x i} ≠ Set.univ := fun heq ↦
      not_lt_of_ge hi₀ (eq_univ_iff_forall.mp heq i₀)
    rw [μ.weakest.survivalFun_apply, μ.weakest_of_ne_univ hne_univ]
    refine le_antisymm ?_ zero_le
    have hop₀ : (CondAggregationFamily.sum α).op {i₀} x ≤ t := by
      rwa [sum_op_singleton]
    have hcompl_ne : ({i₀} : Set α)ᶜ ≠ Set.univ := fun heq ↦
      (mem_compl_singleton_iff.mp (eq_univ_iff_forall.mp heq i₀)) rfl
    exact ((CondAggregationFamily.sum α).genSurvivalFun_le_of_op_le μ.weakest
      (mem_univ {i₀}) hop₀).trans_eq (μ.weakest_of_ne_univ hcompl_ne)

end SumAndHybridUniv

section SizeFamilies

/-- Outer-size conditional aggregation family `𝒜^{\mathrm{size}, ℰ}` on a finite type `α` with
respect to a size operator `s` and a collection `𝒟 : Set (Set α)`, sending `(E, x)` to
`sSup (s (E.indicator x) '' 𝒟)`. -/
noncomputable def sizeOn {α : Type*} [Finite α] (s : (α → ℝ≥0) → Set α → ℝ≥0) (hs : IsSizeOp s)
    (𝒟 : Set (Set α)) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) : CondAggregationFamily α where
  sets := ℰ
  op E x := sSup (s (E.indicator x) '' 𝒟)
  empty_mem := hempty
  op_empty _ := by
    refine le_antisymm ((csSup_le_iff' (𝒟.toFinite.image _).bddAbove).mpr ?_) zero_le
    rintro _ ⟨D, _, rfl⟩
    rw [indicator_empty', hs.zero_apply D]
  isCondAggregationOp E _ _ :=
    { mono_on := fun x y hxy ↦ by
        refine (csSup_le_iff' (𝒟.toFinite.image _).bddAbove).mpr ?_
        rintro _ ⟨D, hD, rfl⟩
        exact (hs.mono_vec (fun i ↦ indicator_le_indicator' (hxy i)) D).trans
          (le_csSup (𝒟.toFinite.image _).bddAbove (mem_image_of_mem _ hD))
      indicator_compl_one := by
        rw [indicator_indicator_compl_eq_zero]
        refine le_antisymm ((csSup_le_iff' (𝒟.toFinite.image _).bddAbove).mpr ?_) zero_le
        rintro _ ⟨D, _, rfl⟩
        rw [hs.zero_apply D] }

@[simp, grind =] lemma sizeOn_sets {α : Type*} [Finite α] (s : (α → ℝ≥0) → Set α → ℝ≥0)
    (hs : IsSizeOp s) (𝒟 ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    (sizeOn s hs 𝒟 ℰ hempty).sets = ℰ := rfl

@[simp, grind =] lemma sizeOn_op {α : Type*} [Finite α] (s : (α → ℝ≥0) → Set α → ℝ≥0)
    (hs : IsSizeOp s) (𝒟 ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) (E : Set α) (x : α → ℝ≥0) :
    (sizeOn s hs 𝒟 ℰ hempty).op E x = sSup (s (E.indicator x) '' 𝒟) := rfl

/-- `CondAggregationFamily.sizeOn` is set-monotone for every size operator `s`. -/
theorem isSetMonotone_sizeOn {α : Type*} [Finite α] (s : (α → ℝ≥0) → Set α → ℝ≥0)
    (hs : IsSizeOp s) (𝒟 ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    (sizeOn s hs 𝒟 ℰ hempty).IsSetMonotone := by
  intro E F _ _ hEF x
  refine (csSup_le_iff' (𝒟.toFinite.image _).bddAbove).mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  exact (hs.mono_vec (indicator_le_indicator_of_subset hEF fun _ ↦ zero_le) D).trans
    (le_csSup (𝒟.toFinite.image _).bddAbove (mem_image_of_mem _ hD))

/-- Full power-set outer-size FCA `𝒜^{\mathrm{size}}` on a finite type `α`. -/
noncomputable def size {α : Type*} [Finite α] (s : (α → ℝ≥0) → Set α → ℝ≥0) (hs : IsSizeOp s)
    (𝒟 : Set (Set α)) : CondAggregationFamily α :=
  sizeOn s hs 𝒟 Set.univ (Set.mem_univ ∅)

lemma size_def {α : Type*} [Finite α] (s : (α → ℝ≥0) → Set α → ℝ≥0) (hs : IsSizeOp s)
    (𝒟 : Set (Set α)) :
    size s hs 𝒟 = sizeOn s hs 𝒟 Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =] lemma size_sets {α : Type*} [Finite α] (s : (α → ℝ≥0) → Set α → ℝ≥0)
    (hs : IsSizeOp s) (𝒟 : Set (Set α)) : (size s hs 𝒟).sets = Set.univ := rfl

@[simp, grind =] lemma size_op {α : Type*} [Finite α] (s : (α → ℝ≥0) → Set α → ℝ≥0)
    (hs : IsSizeOp s) (𝒟 : Set (Set α)) (E : Set α) (x : α → ℝ≥0) :
    (size s hs 𝒟).op E x = sSup (s (E.indicator x) '' 𝒟) := rfl

/-- When `𝒟` contains a superset `C ⊇ B`, the outer-size operator for `sumSize` on `B` equals the
conditional sum `∑ i, B.indicator x i`. -/
theorem sizeOn_sum_op_eq {α : Type*} [Fintype α] {𝒟 ℰ : Set (Set α)} (hempty : ∅ ∈ ℰ) {B : Set α}
    (hB : ∃ C ∈ 𝒟, B ⊆ C) (x : α → ℝ≥0) :
    (sizeOn sumSize isSizeOp_sumSize 𝒟 ℰ hempty).op B x = (sumOn ℰ hempty).op B x := by
  rw [sizeOn_op, sumOn_op]
  refine le_antisymm ((csSup_le_iff' (𝒟.toFinite.image _).bddAbove).mpr ?_) ?_
  · rintro _ ⟨D, _, rfl⟩
    rw [sumSize_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hiD : i ∈ D <;> simp [hiD]
  · rcases hB with ⟨C, hC𝒟, hBC⟩
    have hCeq : sumSize (B.indicator x) C = ∑ i : α, B.indicator x i := by
      rw [sumSize_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hiB : i ∈ B
      · simp [hiB, hBC hiB]
      · simp [hiB]
    rw [← hCeq]
    exact le_csSup (𝒟.toFinite.image _).bddAbove (mem_image_of_mem _ hC𝒟)

/-- When every `E` has a superset `C ∈ 𝒟` (for instance `Set.univ ∈ 𝒟`), the outer-size FCA for
`sumSize` coincides identically with `sumOn ℰ hempty`. -/
theorem sizeOn_sum_eq_sum {α : Type*} [Fintype α] {𝒟 ℰ : Set (Set α)} (hempty : ∅ ∈ ℰ)
    (hcov : ∀ E : Set α, ∃ C ∈ 𝒟, E ⊆ C) :
    sizeOn sumSize isSizeOp_sumSize 𝒟 ℰ hempty = sumOn ℰ hempty :=
  CondAggregationFamily.ext rfl (funext₂ fun E x ↦ sizeOn_sum_op_eq hempty (hcov E) x)

/-- When every `E ∈ ℰ` has a superset `C ∈ 𝒟`, the generalized survival functions of
`sizeOn sumSize` and `sumOn` on `ℰ` coincide identically. -/
theorem genSurvivalFun_sizeOn_sum_eq {α : Type*} [Fintype α] {𝒟 ℰ : Set (Set α)} (hempty : ∅ ∈ ℰ)
    (hcov : ∀ E ∈ ℰ, ∃ C ∈ 𝒟, E ⊆ C) (μ : MonotoneMeasure α) (x : α → ℝ≥0) (t : ℝ≥0) :
    (sizeOn sumSize isSizeOp_sumSize 𝒟 ℰ hempty).genSurvivalFun μ x t =
      (sumOn ℰ hempty).genSurvivalFun μ x t := by
  refine genSurvivalFun_congr_op ?_ (fun E hE ↦ sizeOn_sum_op_eq hempty (hcov E hE) x) μ t
  rfl

/-- When `p > 0` and `𝒟` contains every singleton `{i}` (`i : α`), the outer-size FCA associated
with `powerMeanSize p` on any collection `ℰ` coincides identically with `maxOn ℰ hempty`. -/
theorem sizeOn_powerMeanSize_eq_maxOn {α : Type*} [Fintype α] {p : ℝ} (hp : 0 < p)
    {𝒟 : Set (Set α)} (hsing : ∀ i : α, {i} ∈ 𝒟) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    sizeOn (powerMeanSize p) (isSizeOp_powerMeanSize hp) 𝒟 ℰ hempty = maxOn ℰ hempty := by
  refine CondAggregationFamily.ext rfl (funext₂ fun E x ↦ ?_)
  rw [sizeOn_op, maxOn_op]
  refine le_antisymm ((csSup_le_iff' (𝒟.toFinite.image _).bddAbove).mpr ?_) ?_
  · rintro _ ⟨D, _, rfl⟩
    refine (powerMeanSize_le_setMax hp (E.indicator x) D).trans ?_
    refine setMax_le_iff.mpr fun i _ ↦ ?_
    by_cases hiE : i ∈ E
    · rw [indicator_of_mem hiE]
      exact le_setMax hiE
    · rw [indicator_of_notMem hiE]
      exact zero_le
  · refine setMax_le_iff.mpr fun i hiE ↦ ?_
    have hval : powerMeanSize p (E.indicator x) {i} = x i := by
      rw [powerMeanSize_singleton hp (E.indicator x) i, indicator_of_mem hiE]
    rw [← hval]
    exact le_csSup (𝒟.toFinite.image _).bddAbove (mem_image_of_mem _ (hsing i))

/-- On `ℰ = Set.univ`, the outer-size FCA with counting-normalized `p`-mean size (`p > 0`) and
singleton-containing collection `𝒟` equals `CondAggregationFamily.max α`. -/
theorem size_powerMeanSize_eq_max {α : Type*} [Fintype α] {p : ℝ} (hp : 0 < p) {𝒟 : Set (Set α)}
    (hsing : ∀ i : α, {i} ∈ 𝒟) :
    size (powerMeanSize p) (isSizeOp_powerMeanSize hp) 𝒟 = CondAggregationFamily.max α :=
  sizeOn_powerMeanSize_eq_maxOn hp hsing Set.univ (Set.mem_univ ∅)

end SizeFamilies

end CondAggregationFamily

/-! ### 3. Sample Measure and Vector on `Fin 3` -/

section TableZero

/-- Sample normalized monotone set measure on `Fin 3` assigning `0` to `∅`, `1 / 4` to `{0}` and
`{1}`, `2 / 5` to `{2}`, `3 / 4` to all two-element subsets, and `1` to `Set.univ`. -/
noncomputable def tableZeroMeasure : MonotoneMeasure (Fin 3) where
  toFun S := by
    classical
    exact if S.ncard = 0 then 0
      else if S.ncard = 1 then (if (2 : Fin 3) ∈ S then 2 / 5 else 1 / 4)
      else if S.ncard = 2 then 3 / 4
      else 1
  empty' := by simp
  mono' S T hST := by
    classical
    dsimp only
    have hle : S.ncard ≤ T.ncard := Set.ncard_le_ncard hST T.toFinite
    have hT3 : T.ncard ≤ 3 :=
      (Set.ncard_le_ncard (subset_univ T) Set.univ.toFinite).trans_eq (by simp)
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hST_eq : S = T := Set.eq_of_subset_of_ncard_le hST heq.ge T.toFinite
      subst hST_eq
      exact le_rfl
    · split_ifs <;>
        first
        | omega
        | exact zero_le
        | exact (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr (by norm_num)
        | exact (div_le_one (by norm_num)).mpr (by norm_num)

/-- Pointwise evaluation of `tableZeroMeasure`. -/
lemma tableZeroMeasure_apply (S : Set (Fin 3)) [Decidable ((2 : Fin 3) ∈ S)] :
    tableZeroMeasure S =
      if S.ncard = 0 then 0
      else if S.ncard = 1 then (if (2 : Fin 3) ∈ S then 2 / 5 else 1 / 4)
      else if S.ncard = 2 then 3 / 4
      else 1 := by
  change (if S.ncard = 0 then (0 : ℝ≥0)
    else if S.ncard = 1 then @ite ℝ≥0 ((2 : Fin 3) ∈ S) (Classical.propDecidable _) (2 / 5) (1 / 4)
    else if S.ncard = 2 then 3 / 4 else 1) = _
  split_ifs <;> rfl

/-- `tableZeroMeasure` is a normalized monotone set measure (`μ Set.univ = 1`). -/
theorem isNormalized_tableZeroMeasure : tableZeroMeasure.IsNormalized := by
  classical
  rw [MonotoneMeasure.isNormalized_iff, tableZeroMeasure_apply]
  have hcard : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
  rw [hcard]
  norm_num

/-- Sample three-component input vector `![2, 3, 4] : Fin 3 → ℝ≥0`. -/
def tableZeroVec : Fin 3 → ℝ≥0 := ![2, 3, 4]

/-- Definitional unfolding of `tableZeroVec`. -/
lemma tableZeroVec_def : tableZeroVec = ![2, 3, 4] := rfl

@[simp, grind =] lemma tableZeroVec_zero : tableZeroVec 0 = 2 := rfl
@[simp, grind =] lemma tableZeroVec_one : tableZeroVec 1 = 3 := rfl
@[simp, grind =] lemma tableZeroVec_two : tableZeroVec 2 = 4 := rfl

/-- At threshold `5 / 2` (`2.5`), the standard survival function of `tableZeroVec = ![2, 3, 4]`
with respect to `tableZeroMeasure` evaluates to `3 / 4` (`0.75`). -/
theorem tableZeroMeasure_survivalFun_five_halves :
    tableZeroMeasure.survivalFun tableZeroVec (5 / 2) = 3 / 4 := by
  classical
  rw [MonotoneMeasure.survivalFun_apply]
  have h0 : ¬ ((5 : ℝ≥0) / 2 < 2) :=
    not_lt.mpr ((le_div_iff₀ (show (0 : ℝ≥0) < 2 by norm_num)).mpr (by norm_num))
  have h1 : (5 : ℝ≥0) / 2 < 3 :=
    (div_lt_iff₀ (show (0 : ℝ≥0) < 2 by norm_num)).mpr (by norm_num)
  have h2 : (5 : ℝ≥0) / 2 < 4 :=
    (div_lt_iff₀ (show (0 : ℝ≥0) < 2 by norm_num)).mpr (by norm_num)
  have hset : {i : Fin 3 | (5 / 2 : ℝ≥0) < tableZeroVec i} = {(1 : Fin 3), 2} := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  have hcard : ({(1 : Fin 3), 2} : Set (Fin 3)).ncard = 2 :=
    Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)
  rw [hset, tableZeroMeasure_apply, hcard]
  norm_num

end TableZero

end Papers.arxiv_2103_05627
