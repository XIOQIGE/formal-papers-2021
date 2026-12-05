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

public import PaperLib.MeasureTheory.Capacity.Nonadditive.Integrals
public import Papers.arxiv_2103_05627.Defs

/-!
# Maximum, Essential-Supremum, Integral, and Weighted-Maximum Aggregation Families

This module formalizes the order-theoretic and nonadditive-integral conditional aggregation
families from Sections 1 and 2 of Basarik, Borzová, and Halčinová (`arXiv:2103.05627v2`) under
standard Lean axioms:

- conditional-maximum families (`maxOn`, `max`, `singletonMax`, `emptyOnlyMax`) and coincidence of
  `max` with the standard survival function (`genSurvivalFun_max`);
- strong-null-set essential-supremum families (`essSupOn`, `essSup`) and coincidence of `essSup μ`
  with `μ.survivalFun` (`genSurvivalFun_essSup_self`);
- discrete Choquet, Shilkret, and Sugeno integral families (`choquetOn`, `choquet`, `shilkretOn`,
  `shilkret`, `sugenoOn`, `sugeno`) together with set-monotonicity and sorting-permutation
  expansions;
- weighted-maximum ratio families (`weightedMaxOn`, `weightedMax`) and reduction to `max` at unit
  weights.

## Main declarations

- `Papers.«arxiv-2103.05627».CondAggregationFamily.maxOn`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.max`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.singletonMax`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.emptyOnlyMax`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.genSurvivalFun_max`
- `Papers.«arxiv-2103.05627».CondAggregationFamily.essSupOn`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.essSup`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.genSurvivalFun_essSup_self`
- `Papers.«arxiv-2103.05627».CondAggregationFamily.choquetOn`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.shilkretOn`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.sugenoOn`
- `Papers.«arxiv-2103.05627».CondAggregationFamily.weightedMaxOn`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.weightedMax`

## Source correspondence

Compiled source `main_rev_clear.tex` (Sections 1–2):
- `\label{prepis2}` & Section 1 coincidence list: `CondAggregationFamily.genSurvivalFun_max`,
  `CondAggregationFamily.genSurvivalFun_essSup_self`.
- `\label{pr aggr}` (items i–iii): `CondAggregationFamily.essSupOn`,
  `CondAggregationFamily.choquetOn`, `CondAggregationFamily.choquetOn_op_eq_sum`,
  `CondAggregationFamily.shilkretOn`, `CondAggregationFamily.shilkretOn_op_eq_sup`,
  `CondAggregationFamily.sugenoOn`, `CondAggregationFamily.sugenoOn_op_eq_sup`,
  `CondAggregationFamily.weightedMaxOn`, `CondAggregationFamily.weightedMaxOn_ones_eq_maxOn`.
- Section 2 FCA examples & set-monotonicity: `CondAggregationFamily.singletonMax`,
  `CondAggregationFamily.emptyOnlyMax`, `CondAggregationFamily.isSetMonotone_essSupOn`,
  `CondAggregationFamily.isSetMonotone_choquetOn`,
  `CondAggregationFamily.isSetMonotone_shilkretOn`,
  `CondAggregationFamily.isSetMonotone_sugenoOn`,
  `CondAggregationFamily.isSetMonotone_maxOn`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal

private lemma indicator_indicator_compl_eq_zero {α : Type*} (B : Set α) (y : α → ℝ≥0) :
    B.indicator (Bᶜ.indicator y) = 0 := by
  funext i
  by_cases hi : i ∈ B <;> simp [hi]

namespace CondAggregationFamily

/-! ### 1. Conditional Maximum Families -/

section MaxFamilies

/-- Conditional-maximum FCA `𝒜^{\max, ℰ}` on a finite type `α` over a conditioning collection `ℰ`
containing `∅`. -/
noncomputable def maxOn {α : Type*} [Finite α] (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    CondAggregationFamily α where
  sets := ℰ
  op := setMax
  empty_mem := hempty
  op_empty := setMax_empty
  isCondAggregationOp E _ _ :=
    ⟨fun _ _ hxy ↦ setMax_le_iff.mpr fun i hi ↦ (hxy i hi).trans (le_setMax hi),
      setMax_indicator_compl_eq_zero E 1⟩

variable {α : Type*} [Finite α]

@[simp, grind =]
lemma maxOn_sets (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) : (maxOn ℰ hempty).sets = ℰ := rfl

@[simp, grind =]
lemma maxOn_op (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) : (maxOn ℰ hempty).op = setMax := rfl

/-- `CondAggregationFamily.maxOn` is nondecreasing with respect to set inclusion. -/
theorem isSetMonotone_maxOn (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    (maxOn ℰ hempty).IsSetMonotone :=
  fun _ _ _ _ hEF x ↦ setMax_mono_set hEF x

/-- On any collection `ℰ` containing `∅`, `(maxOn ℰ hempty).genSurvivalFun μ x t` bounds
`μ.survivalFun x t` from above. -/
lemma survivalFun_le_genSurvivalFun_maxOn (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ)
    (μ : MonotoneMeasure α) (x : α → ℝ≥0) (t : ℝ≥0) :
    μ.survivalFun x t ≤ (maxOn ℰ hempty).genSurvivalFun μ x t :=
  le_genSurvivalFun_iff.mpr fun _ _ hop ↦ μ.survivalFun_le_apply_compl_of_setMax_le hop

end MaxFamilies

section MaxSpecializations

/-- Full power-set conditional-maximum FCA `𝒜^{\max}` on a finite type `α`. -/
noncomputable def max (α : Type*) [Finite α] : CondAggregationFamily α :=
  maxOn Set.univ (Set.mem_univ ∅)

/-- Definitional unfolding of `CondAggregationFamily.max`. -/
lemma max_def (α : Type*) [Finite α] :
    CondAggregationFamily.max α = maxOn Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =] lemma max_sets (α : Type*) [Finite α] :
    (CondAggregationFamily.max α).sets = Set.univ := rfl

@[simp, grind =] lemma max_op (α : Type*) [Finite α] :
    (CondAggregationFamily.max α).op = setMax := rfl

/-- `CondAggregationFamily.max` is set-monotone. -/
theorem isSetMonotone_max (α : Type*) [Finite α] : (CondAggregationFamily.max α).IsSetMonotone :=
  isSetMonotone_maxOn Set.univ (Set.mem_univ ∅)

/-- For the full power-set conditional-maximum family `CondAggregationFamily.max α`, the
generalized survival function coincides identically with the standard survival function. -/
@[simp]
theorem genSurvivalFun_max {α : Type*} [Finite α] (μ : MonotoneMeasure α) (x : α → ℝ≥0)
    (t : ℝ≥0) :
    (CondAggregationFamily.max α).genSurvivalFun μ x t = μ.survivalFun x t := by
  rw [genSurvivalFun_apply, max_sets, max_op, μ.survivalFun_eq_sInf_compl]
  simp

/-- Conditional-maximum FCA restricted to `∅` and all singletons `{i}` (`i : α`). -/
noncomputable def singletonMax (α : Type*) [Finite α] : CondAggregationFamily α :=
  maxOn ({∅} ∪ Set.range singleton) (Set.mem_union_left _ rfl)

/-- Definitional unfolding of `CondAggregationFamily.singletonMax`. -/
lemma singletonMax_def (α : Type*) [Finite α] :
    singletonMax α = maxOn ({∅} ∪ Set.range singleton) (Set.mem_union_left _ rfl) := rfl

@[simp, grind =] lemma singletonMax_sets (α : Type*) [Finite α] :
    (singletonMax α).sets = {∅} ∪ Set.range singleton := rfl

@[simp, grind =] lemma singletonMax_op (α : Type*) [Finite α] : (singletonMax α).op = setMax := rfl

/-- `CondAggregationFamily.singletonMax` is set-monotone. -/
theorem isSetMonotone_singletonMax (α : Type*) [Finite α] : (singletonMax α).IsSetMonotone :=
  isSetMonotone_maxOn _ _

/-- Trivial conditional-maximum FCA `\widehat{𝒜}^{\max}` supported solely on `{∅}`. -/
noncomputable def emptyOnlyMax (α : Type*) [Finite α] : CondAggregationFamily α :=
  maxOn {∅} rfl

/-- Definitional unfolding of `CondAggregationFamily.emptyOnlyMax`. -/
lemma emptyOnlyMax_def (α : Type*) [Finite α] : emptyOnlyMax α = maxOn {∅} rfl := rfl

@[simp, grind =] lemma emptyOnlyMax_sets (α : Type*) [Finite α] : (emptyOnlyMax α).sets = {∅} := rfl

@[simp, grind =] lemma emptyOnlyMax_op (α : Type*) [Finite α] : (emptyOnlyMax α).op = setMax := rfl

/-- `CondAggregationFamily.emptyOnlyMax` is set-monotone. -/
theorem isSetMonotone_emptyOnlyMax (α : Type*) [Finite α] : (emptyOnlyMax α).IsSetMonotone :=
  isSetMonotone_maxOn _ _

/-- The generalized survival function of `CondAggregationFamily.emptyOnlyMax α` is the constant
total mass `μ Set.univ`. -/
@[simp]
theorem genSurvivalFun_emptyOnlyMax {α : Type*} [Finite α] (μ : MonotoneMeasure α) (x : α → ℝ≥0)
    (t : ℝ≥0) :
    (emptyOnlyMax α).genSurvivalFun μ x t = μ Set.univ := by
  refine le_antisymm (genSurvivalFun_le_univ _ μ x t) (le_genSurvivalFun_iff.mpr fun E hE _ ↦ ?_)
  rw [emptyOnlyMax_sets, mem_singleton_iff] at hE
  subst hE
  simp

end MaxSpecializations

/-! ### 2. Strong-Null-Set Essential Supremum Families -/

section EssSupFamilies

/-- Conditional `m`-essential-supremum FCA `𝒜^{m\text{-}\mathrm{ess}, ℰ}` on a finite type `α`,
sending `(E, x)` to `m.essSup (E.indicator x)`. -/
noncomputable def essSupOn {α : Type*} [Finite α] (m : MonotoneMeasure α) (ℰ : Set (Set α))
    (hempty : ∅ ∈ ℰ) : CondAggregationFamily α where
  sets := ℰ
  op E x := m.essSup (E.indicator x)
  empty_mem := hempty
  op_empty _ := by rw [indicator_empty', m.essSup_zero]
  isCondAggregationOp E _ _ :=
    ⟨fun _ _ hxy ↦ m.essSup_mono_fun fun i ↦ indicator_le_indicator' (hxy i),
      m.essSup_indicator_compl_eq_zero E 1⟩

variable {α : Type*} [Finite α]

@[simp, grind =]
lemma essSupOn_sets (m : MonotoneMeasure α) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    (essSupOn m ℰ hempty).sets = ℰ := rfl

@[simp, grind =]
lemma essSupOn_op (m : MonotoneMeasure α) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) (E : Set α)
    (x : α → ℝ≥0) :
    (essSupOn m ℰ hempty).op E x = m.essSup (E.indicator x) := rfl

/-- `CondAggregationFamily.essSupOn` is set-monotone. -/
theorem isSetMonotone_essSupOn (m : MonotoneMeasure α) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    (essSupOn m ℰ hempty).IsSetMonotone :=
  fun _ _ _ _ hEF x ↦ m.essSup_indicator_mono_set hEF x

/-- Full power-set `m`-essential-supremum FCA `𝒜^{m\text{-}\mathrm{ess}}` on a finite type `α`. -/
noncomputable def essSup (m : MonotoneMeasure α) : CondAggregationFamily α :=
  essSupOn m Set.univ (Set.mem_univ ∅)

/-- Definitional unfolding of `CondAggregationFamily.essSup`. -/
lemma essSup_def (m : MonotoneMeasure α) :
    essSup m = essSupOn m Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =]
lemma essSup_sets (m : MonotoneMeasure α) : (essSup m).sets = Set.univ := rfl

@[simp, grind =]
lemma essSup_op (m : MonotoneMeasure α) (E : Set α) (x : α → ℝ≥0) :
    (essSup m).op E x = m.essSup (E.indicator x) := rfl

/-- `CondAggregationFamily.essSup` is set-monotone. -/
theorem isSetMonotone_essSup (m : MonotoneMeasure α) : (essSup m).IsSetMonotone :=
  isSetMonotone_essSupOn m Set.univ (Set.mem_univ ∅)

/-- For any monotone set measure `μ` on a finite type `α`, the generalized survival function with
respect to `CondAggregationFamily.essSup μ` coincides identically with `μ.survivalFun`. -/
@[simp]
theorem genSurvivalFun_essSup_self (μ : MonotoneMeasure α) (x : α → ℝ≥0) (t : ℝ≥0) :
    (essSup μ).genSurvivalFun μ x t = μ.survivalFun x t := by
  refine le_antisymm ?_ (le_genSurvivalFun_iff.mpr fun E _ hop ↦ ?_)
  · let E₀ : Set α := {i : α | x i ≤ t}
    have hop₀ : (essSup μ).op E₀ x ≤ t := by
      rw [essSup_op, μ.essSup_le_iff]
      have hemp : {i : α | t < E₀.indicator x i} = ∅ := by
        ext i
        by_cases hi : i ∈ E₀
        · have hle : x i ≤ t := hi
          simp [hi, hle]
        · simp [hi]
      rw [hemp]
      exact μ.empty_mem_nullSets
    have hE₀ : E₀ ∈ (essSup μ).sets := by simp
    have hle := (essSup μ).genSurvivalFun_le_of_op_le μ hE₀ hop₀
    have hcompl : E₀ᶜ = {i : α | t < x i} := by ext i; simp [E₀]
    rwa [hcompl, ← μ.survivalFun_apply] at hle
  · rw [essSup_op, μ.essSup_le_iff] at hop
    have hsub : {i : α | t < x i} ⊆ Eᶜ ∪ {i : α | t < E.indicator x i} := by
      intro i hi
      by_cases hiE : i ∈ E
      · exact Or.inr (by simpa [hiE] using hi)
      · exact Or.inl hiE
    rw [μ.survivalFun_apply]
    exact (μ.apply_mono hsub).trans_eq (μ.mem_nullSets_iff.mp hop Eᶜ)

end EssSupFamilies

/-! ### 3. Discrete Choquet, Shilkret, and Sugeno Integral Families -/

section NonlinearIntegralFamilies

/-- Conditional Choquet-integral FCA `𝒜^{\mathrm{Ch}_m, ℰ}` on `Fin n`, sending `(E, x)` to
`m.choquetIntegral (E.indicator x)`. -/
noncomputable def choquetOn {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) : CondAggregationFamily (Fin n) where
  sets := ℰ
  op E x := m.choquetIntegral (E.indicator x)
  empty_mem := hempty
  op_empty _ := by rw [indicator_empty', m.choquetIntegral_zero]
  isCondAggregationOp E _ _ :=
    ⟨fun _ _ hxy ↦ m.choquetIntegral_mono_fun fun i ↦ indicator_le_indicator' (hxy i),
      by rw [indicator_indicator_compl_eq_zero, m.choquetIntegral_zero]⟩

@[simp, grind =] lemma choquetOn_sets {n : ℕ} (m : MonotoneMeasure (Fin n))
    (ℰ : Set (Set (Fin n))) (hempty : ∅ ∈ ℰ) : (choquetOn m ℰ hempty).sets = ℰ := rfl

@[simp, grind =] lemma choquetOn_op {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) (E : Set (Fin n)) (x : Fin n → ℝ≥0) :
    (choquetOn m ℰ hempty).op E x = m.choquetIntegral (E.indicator x) := rfl

/-- `CondAggregationFamily.choquetOn` is set-monotone. -/
theorem isSetMonotone_choquetOn {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) : (choquetOn m ℰ hempty).IsSetMonotone :=
  fun _ _ _ _ hEF x ↦ m.choquetIntegral_indicator_mono_set hEF x

/-- Sorting-permutation expansion of `(choquetOn m ℰ hempty).op B x` along any permutation `σ` with
`Monotone (x ∘ σ)`. -/
theorem choquetOn_op_eq_sum {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) (B : Set (Fin n)) {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) :
    (choquetOn m ℰ hempty).op B x =
      ∑ i : Fin n,
        x (σ i) * (m (permUpperSet σ (i.val + 1) ∩ B) - m (permUpperSet σ (i.val + 2) ∩ B)) :=
  m.choquetIntegral_indicator_eq_sum B hσ

/-- Full power-set Choquet-integral FCA `𝒜^{\mathrm{Ch}_m}` on `Fin n`. -/
noncomputable def choquet {n : ℕ} (m : MonotoneMeasure (Fin n)) : CondAggregationFamily (Fin n) :=
  choquetOn m Set.univ (Set.mem_univ ∅)

lemma choquet_def {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    choquet m = choquetOn m Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =] lemma choquet_sets {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    (choquet m).sets = Set.univ := rfl

@[simp, grind =] lemma choquet_op {n : ℕ} (m : MonotoneMeasure (Fin n)) (E : Set (Fin n))
    (x : Fin n → ℝ≥0) : (choquet m).op E x = m.choquetIntegral (E.indicator x) := rfl

/-- `CondAggregationFamily.choquet` is set-monotone. -/
theorem isSetMonotone_choquet {n : ℕ} (m : MonotoneMeasure (Fin n)) : (choquet m).IsSetMonotone :=
  isSetMonotone_choquetOn m Set.univ (Set.mem_univ ∅)

/-- Conditional Shilkret-integral FCA `𝒜^{\mathrm{Sh}_m, ℰ}` on `Fin n`, sending `(E, x)` to
`m.shilkretIntegral (E.indicator x)`. -/
noncomputable def shilkretOn {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) : CondAggregationFamily (Fin n) where
  sets := ℰ
  op E x := m.shilkretIntegral (E.indicator x)
  empty_mem := hempty
  op_empty _ := by rw [indicator_empty', m.shilkretIntegral_zero]
  isCondAggregationOp E _ _ :=
    ⟨fun _ _ hxy ↦ m.shilkretIntegral_mono_fun fun i ↦ indicator_le_indicator' (hxy i),
      by rw [indicator_indicator_compl_eq_zero, m.shilkretIntegral_zero]⟩

@[simp, grind =] lemma shilkretOn_sets {n : ℕ} (m : MonotoneMeasure (Fin n))
    (ℰ : Set (Set (Fin n))) (hempty : ∅ ∈ ℰ) : (shilkretOn m ℰ hempty).sets = ℰ := rfl

@[simp, grind =] lemma shilkretOn_op {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) (E : Set (Fin n)) (x : Fin n → ℝ≥0) :
    (shilkretOn m ℰ hempty).op E x = m.shilkretIntegral (E.indicator x) := rfl

/-- `CondAggregationFamily.shilkretOn` is set-monotone. -/
theorem isSetMonotone_shilkretOn {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) : (shilkretOn m ℰ hempty).IsSetMonotone :=
  fun _ _ _ _ hEF x ↦ m.shilkretIntegral_indicator_mono_set hEF x

/-- Sorting-permutation supremum formula for `(shilkretOn m ℰ hempty).op B x` along any
permutation `σ` with `Monotone (x ∘ σ)`. -/
theorem shilkretOn_op_eq_sup {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) (B : Set (Fin n)) {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) :
    (shilkretOn m ℰ hempty).op B x =
      Finset.univ.sup fun i : Fin n ↦ x (σ i) * m (permUpperSet σ (i.val + 1) ∩ B) :=
  m.shilkretIntegral_indicator_eq_sup B hσ

/-- Full power-set Shilkret-integral FCA `𝒜^{\mathrm{Sh}_m}` on `Fin n`. -/
noncomputable def shilkret {n : ℕ} (m : MonotoneMeasure (Fin n)) : CondAggregationFamily (Fin n) :=
  shilkretOn m Set.univ (Set.mem_univ ∅)

lemma shilkret_def {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    shilkret m = shilkretOn m Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =] lemma shilkret_sets {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    (shilkret m).sets = Set.univ := rfl

@[simp, grind =] lemma shilkret_op {n : ℕ} (m : MonotoneMeasure (Fin n)) (E : Set (Fin n))
    (x : Fin n → ℝ≥0) : (shilkret m).op E x = m.shilkretIntegral (E.indicator x) := rfl

/-- `CondAggregationFamily.shilkret` is set-monotone. -/
theorem isSetMonotone_shilkret {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    (shilkret m).IsSetMonotone :=
  isSetMonotone_shilkretOn m Set.univ (Set.mem_univ ∅)

/-- Conditional Sugeno-integral FCA `𝒜^{\mathrm{Su}_m, ℰ}` on `Fin n`, sending `(E, x)` to
`m.sugenoIntegral (E.indicator x)`. -/
noncomputable def sugenoOn {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) : CondAggregationFamily (Fin n) where
  sets := ℰ
  op E x := m.sugenoIntegral (E.indicator x)
  empty_mem := hempty
  op_empty _ := by rw [indicator_empty', m.sugenoIntegral_zero]
  isCondAggregationOp E _ _ :=
    ⟨fun _ _ hxy ↦ m.sugenoIntegral_mono_fun fun i ↦ indicator_le_indicator' (hxy i),
      by rw [indicator_indicator_compl_eq_zero, m.sugenoIntegral_zero]⟩

@[simp, grind =] lemma sugenoOn_sets {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) : (sugenoOn m ℰ hempty).sets = ℰ := rfl

@[simp, grind =] lemma sugenoOn_op {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) (E : Set (Fin n)) (x : Fin n → ℝ≥0) :
    (sugenoOn m ℰ hempty).op E x = m.sugenoIntegral (E.indicator x) := rfl

/-- `CondAggregationFamily.sugenoOn` is set-monotone. -/
theorem isSetMonotone_sugenoOn {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) : (sugenoOn m ℰ hempty).IsSetMonotone :=
  fun _ _ _ _ hEF x ↦ m.sugenoIntegral_indicator_mono_set hEF x

/-- Sorting-permutation supremum formula for `(sugenoOn m ℰ hempty).op B x` along any
permutation `σ` with `Monotone (x ∘ σ)`. -/
theorem sugenoOn_op_eq_sup {n : ℕ} (m : MonotoneMeasure (Fin n)) (ℰ : Set (Set (Fin n)))
    (hempty : ∅ ∈ ℰ) (B : Set (Fin n)) {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) :
    (sugenoOn m ℰ hempty).op B x =
      Finset.univ.sup fun i : Fin n ↦ min (x (σ i)) (m (permUpperSet σ (i.val + 1) ∩ B)) :=
  m.sugenoIntegral_indicator_eq_sup B hσ

/-- Full power-set Sugeno-integral FCA `𝒜^{\mathrm{Su}_m}` on `Fin n`. -/
noncomputable def sugeno {n : ℕ} (m : MonotoneMeasure (Fin n)) : CondAggregationFamily (Fin n) :=
  sugenoOn m Set.univ (Set.mem_univ ∅)

lemma sugeno_def {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    sugeno m = sugenoOn m Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =] lemma sugeno_sets {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    (sugeno m).sets = Set.univ := rfl

@[simp, grind =] lemma sugeno_op {n : ℕ} (m : MonotoneMeasure (Fin n)) (E : Set (Fin n))
    (x : Fin n → ℝ≥0) : (sugeno m).op E x = m.sugenoIntegral (E.indicator x) := rfl

/-- `CondAggregationFamily.sugeno` is set-monotone. -/
theorem isSetMonotone_sugeno {n : ℕ} (m : MonotoneMeasure (Fin n)) : (sugeno m).IsSetMonotone :=
  isSetMonotone_sugenoOn m Set.univ (Set.mem_univ ∅)

end NonlinearIntegralFamilies

/-! ### 4. Weighted Maximum Ratio Families -/

section WeightedMaxFamilies

/-- Positivity of the denominator `setMax E z` on every nonempty subset `E` when `∀ i, 0 < z i`. -/
lemma setMax_pos_of_nonempty {α : Type*} [Finite α] {z : α → ℝ≥0} (hz : ∀ i, 0 < z i) {E : Set α}
    (hE : E.Nonempty) : 0 < setMax E z := by
  rcases hE with ⟨i, hi⟩
  exact (hz i).trans_le (le_setMax hi)

/-- Weighted-maximum ratio FCA sending `(E, x)` to
`setMax E (fun i ↦ x i * w i) / setMax E z` for weight vectors `w, z : α → ℝ≥0` with `0 < z i`
for all `i` (so `0 < setMax E z` on every nonempty conditioning set `E`, and `0 / 0 = 0` on `∅`). -/
noncomputable def weightedMaxOn {α : Type*} [Finite α] (w z : α → ℝ≥0) (hz : ∀ i, 0 < z i)
    (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) : CondAggregationFamily α where
  sets := ℰ
  op E x := setMax E (fun i ↦ x i * w i) / setMax E z
  empty_mem := hempty
  op_empty _ := by simp
  isCondAggregationOp E _ hne :=
    { mono_on := fun x y hxy ↦ by
        have hmax : setMax E (fun i ↦ x i * w i) ≤ setMax E (fun i ↦ y i * w i) :=
          setMax_le_iff.mpr fun i hi ↦
            (mul_le_mul_of_nonneg_right (hxy i hi) zero_le).trans
              (le_setMax (x := fun j ↦ y j * w j) hi)
        exact (div_le_div_iff_of_pos_right (setMax_pos_of_nonempty hz hne)).mpr hmax
      indicator_compl_one := by
        have hzero : setMax E (fun i ↦ Eᶜ.indicator (1 : α → ℝ≥0) i * w i) = 0 :=
          (setMax_congr rfl fun i hi ↦ by simp [hi]).trans (setMax_zero E)
        rw [hzero, zero_div] }

variable {α : Type*} [Finite α]

@[simp, grind =]
lemma weightedMaxOn_sets (w z : α → ℝ≥0) (hz : ∀ i, 0 < z i) (ℰ : Set (Set α))
    (hempty : ∅ ∈ ℰ) : (weightedMaxOn w z hz ℰ hempty).sets = ℰ := rfl

@[simp, grind =]
lemma weightedMaxOn_op (w z : α → ℝ≥0) (hz : ∀ i, 0 < z i) (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ)
    (E : Set α) (x : α → ℝ≥0) :
    (weightedMaxOn w z hz ℰ hempty).op E x = setMax E (fun i ↦ x i * w i) / setMax E z := rfl

/-- When both weight vectors equal `1`, `weightedMaxOn` reduces identically to `maxOn`. -/
theorem weightedMaxOn_ones_eq_maxOn (ℰ : Set (Set α)) (hempty : ∅ ∈ ℰ) :
    weightedMaxOn 1 1 (fun _ ↦ zero_lt_one) ℰ hempty = maxOn ℰ hempty := by
  refine CondAggregationFamily.ext rfl (funext₂ fun E x ↦ ?_)
  rcases E.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  · have hz1 : setMax E (1 : α → ℝ≥0) = 1 :=
      le_antisymm (setMax_le_iff.mpr fun _ _ ↦ le_rfl) (le_setMax (x := (1 : α → ℝ≥0)) hi₀)
    simp [hz1]

/-- Full power-set weighted-maximum ratio FCA on a finite type `α`. -/
noncomputable def weightedMax (w z : α → ℝ≥0) (hz : ∀ i, 0 < z i) : CondAggregationFamily α :=
  weightedMaxOn w z hz Set.univ (Set.mem_univ ∅)

/-- Definitional unfolding of `CondAggregationFamily.weightedMax`. -/
lemma weightedMax_def (w z : α → ℝ≥0) (hz : ∀ i, 0 < z i) :
    weightedMax w z hz = weightedMaxOn w z hz Set.univ (Set.mem_univ ∅) := rfl

@[simp, grind =]
lemma weightedMax_sets (w z : α → ℝ≥0) (hz : ∀ i, 0 < z i) :
    (weightedMax w z hz).sets = Set.univ := rfl

@[simp, grind =]
lemma weightedMax_op (w z : α → ℝ≥0) (hz : ∀ i, 0 < z i) (E : Set α) (x : α → ℝ≥0) :
    (weightedMax w z hz).op E x = setMax E (fun i ↦ x i * w i) / setMax E z := rfl

/-- When `w = 1` and `z = 1`, `weightedMax` reduces to `CondAggregationFamily.max α`. -/
theorem weightedMax_ones_eq_max :
    weightedMax (1 : α → ℝ≥0) 1 (fun _ ↦ zero_lt_one) = CondAggregationFamily.max α :=
  weightedMaxOn_ones_eq_maxOn Set.univ (Set.mem_univ ∅)

end WeightedMaxFamilies

end CondAggregationFamily

end Papers.arxiv_2103_05627
