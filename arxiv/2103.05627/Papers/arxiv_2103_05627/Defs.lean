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

public import PaperLib.MeasureTheory.Capacity.Nonadditive.Basic

/-!
# Conditional Aggregation Operators and Generalized Survival Functions

This module formalizes the foundational definitions and basic properties from Sections 1, 2, and 4
of Basarik, Borzová, and Halčinová (`arXiv:2103.05627v2`) under standard Lean axioms, building on
`PaperLib.MeasureTheory.Capacity.Nonadditive.Basic`:

- conditional aggregation operators (`IsCondAggregationOp`), disjunctiveness (`IsDisjunctiveOn`),
  size operators (`IsSizeOp`), families of conditional aggregation operators
  (`CondAggregationFamily`), and set-monotonicity (`CondAggregationFamily.IsSetMonotone`);
- conditional aggregation-based generalized survival functions
  (`CondAggregationFamily.genSurvivalFun`) with finite-minimum attainment, threshold/measure/domain
  monotonicity, and sublevel-set characterizations.

## Main declarations

- `Papers.«arxiv-2103.05627».IsCondAggregationOp`, `Papers.«arxiv-2103.05627».IsDisjunctiveOn`,
  `Papers.«arxiv-2103.05627».IsSizeOp`
- `Papers.«arxiv-2103.05627».CondAggregationFamily`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.IsSetMonotone`
- `Papers.«arxiv-2103.05627».CondAggregationFamily.genSurvivalFun`,
  `Papers.«arxiv-2103.05627».CondAggregationFamily.exists_mem_sets_genSurvivalFun_eq`

## Source correspondence

Compiled source `main_rev_clear.tex` (Sections 2 and 4):
- `\label{def: cao}`: `IsCondAggregationOp`, `IsCondAggregationOp.apply_indicator_self`,
  `IsCondAggregationOp.apply_indicator_compl`, `IsCondAggregationOp.apply_zero`.
- `\label{pr aggr}` (item v): `IsSizeOp`, `isSizeOp_def`, `isSizeOp_iff`.
- Section 2 FCA & set-monotonicity: `CondAggregationFamily`, `CondAggregationFamily.IsSetMonotone`.
- `\label{def: gsf}`: `CondAggregationFamily.genSurvivalFun`,
  `CondAggregationFamily.nonempty_sublevelSets`,
  `CondAggregationFamily.exists_mem_sets_genSurvivalFun_eq`.
- Section 4 disjunctiveness (`\label{lema_char}`): `IsDisjunctiveOn`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal

/-! ### 1. Conditional Aggregation Operators and Disjunctiveness -/

section IsCondAggregationOp

/-- A *conditional aggregation operator* with respect to a subset `B : Set α` is a functional
`A : (α → ℝ≥0) → ℝ≥0` that is monotone with respect to pointwise inequalities on `B` and vanishes
on the complement unit indicator `Bᶜ.indicator 1`. -/
structure IsCondAggregationOp {α : Type*} (B : Set α) (A : (α → ℝ≥0) → ℝ≥0) : Prop where
  /-- Conditional monotonicity: if `x i ≤ y i` for all `i ∈ B`, then `A x ≤ A y`. -/
  mono_on : ∀ ⦃x y : α → ℝ≥0⦄, (∀ i ∈ B, x i ≤ y i) → A x ≤ A y
  /-- Vanishing on the complement unit indicator: `A (Bᶜ.indicator 1) = 0`. -/
  indicator_compl_one : A (Bᶜ.indicator 1) = 0

variable {α : Type*}

/-- Definitional unfolding of `IsCondAggregationOp`. -/
lemma isCondAggregationOp_def (B : Set α) (A : (α → ℝ≥0) → ℝ≥0) :
    IsCondAggregationOp B A ↔
      (∀ ⦃x y : α → ℝ≥0⦄, (∀ i ∈ B, x i ≤ y i) → A x ≤ A y) ∧ A (Bᶜ.indicator 1) = 0 :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Logical characterization of `IsCondAggregationOp`. -/
lemma isCondAggregationOp_iff {B : Set α} {A : (α → ℝ≥0) → ℝ≥0} :
    IsCondAggregationOp B A ↔
      (∀ ⦃x y : α → ℝ≥0⦄, (∀ i ∈ B, x i ≤ y i) → A x ≤ A y) ∧ A (Bᶜ.indicator 1) = 0 :=
  isCondAggregationOp_def B A

/-- Global monotonicity of a conditional aggregation operator with respect to `x ≤ y`. -/
lemma IsCondAggregationOp.mono {B : Set α} {A : (α → ℝ≥0) → ℝ≥0} (hA : IsCondAggregationOp B A)
    {x y : α → ℝ≥0} (hxy : x ≤ y) : A x ≤ A y :=
  hA.mono_on fun i _ ↦ hxy i

/-- Two vectors agreeing pointwise on `B` have equal conditional aggregate under `A`. -/
lemma IsCondAggregationOp.congr_on {B : Set α} {A : (α → ℝ≥0) → ℝ≥0}
    (hA : IsCondAggregationOp B A) {x y : α → ℝ≥0} (hxy : ∀ i ∈ B, x i = y i) : A x = A y :=
  le_antisymm (hA.mono_on fun i hi ↦ (hxy i hi).le) (hA.mono_on fun i hi ↦ (hxy i hi).ge)

/-- Restricting an input vector to `B` via `B.indicator x` preserves its conditional aggregate. -/
lemma IsCondAggregationOp.apply_indicator_self {B : Set α} {A : (α → ℝ≥0) → ℝ≥0}
    (hA : IsCondAggregationOp B A) (x : α → ℝ≥0) : A (B.indicator x) = A x :=
  hA.congr_on fun _ hi ↦ indicator_of_mem hi x

/-- Any vector supported on `Bᶜ` aggregates to `0` under a conditional aggregation operator on
`B`. -/
lemma IsCondAggregationOp.apply_indicator_compl {B : Set α} {A : (α → ℝ≥0) → ℝ≥0}
    (hA : IsCondAggregationOp B A) (y : α → ℝ≥0) : A (Bᶜ.indicator y) = 0 := by
  rw [hA.congr_on (y := Bᶜ.indicator 1) fun i hi ↦ by simp [hi], hA.indicator_compl_one]

/-- Every conditional aggregation operator vanishes at `0`. -/
lemma IsCondAggregationOp.apply_zero {B : Set α} {A : (α → ℝ≥0) → ℝ≥0}
    (hA : IsCondAggregationOp B A) : A 0 = 0 := by
  simpa using hA.apply_indicator_compl 0

end IsCondAggregationOp

section IsDisjunctiveOn

/-- A functional `A : (α → ℝ≥0) → ℝ≥0` on a finite type `α` is *disjunctive* on `B : Set α` if it
pointwise dominates the conditional maximum `setMax B`. -/
def IsDisjunctiveOn {α : Type*} [Finite α] (B : Set α) (A : (α → ℝ≥0) → ℝ≥0) : Prop :=
  ∀ x, setMax B x ≤ A x

/-- Definitional unfolding of `IsDisjunctiveOn`. -/
lemma isDisjunctiveOn_def {α : Type*} [Finite α] (B : Set α) (A : (α → ℝ≥0) → ℝ≥0) :
    IsDisjunctiveOn B A ↔ ∀ x, setMax B x ≤ A x := Iff.rfl

@[simp, grind =]
lemma isDisjunctiveOn_iff {α : Type*} [Finite α] {B : Set α} {A : (α → ℝ≥0) → ℝ≥0} :
    IsDisjunctiveOn B A ↔ ∀ x, setMax B x ≤ A x := Iff.rfl

end IsDisjunctiveOn

section IsSizeOp

/-- A *size* operator `s : (α → ℝ≥0) → Set α → ℝ≥0` assigns nonnegative magnitudes to vector-set
pairs, vanishing on `∅` and on the zero vector `0`, and monotone in the vector argument. -/
structure IsSizeOp {α : Type*} (s : (α → ℝ≥0) → Set α → ℝ≥0) : Prop where
  /-- Every input vector has size `0` on `∅`. -/
  apply_empty : ∀ x, s x ∅ = 0
  /-- The zero vector has size `0` on every subset `D`. -/
  zero_apply : ∀ D, s 0 D = 0
  /-- Monotonicity in the vector argument (`x ≤ y → s x D ≤ s y D`). -/
  mono_vec : ∀ ⦃x y : α → ℝ≥0⦄, x ≤ y → ∀ D, s x D ≤ s y D

/-- Definitional unfolding of `IsSizeOp`. -/
lemma isSizeOp_def {α : Type*} (s : (α → ℝ≥0) → Set α → ℝ≥0) :
    IsSizeOp s ↔
      (∀ x, s x ∅ = 0) ∧ (∀ D, s 0 D = 0) ∧ ∀ ⦃x y : α → ℝ≥0⦄, x ≤ y → ∀ D, s x D ≤ s y D :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Logical characterization of `IsSizeOp`. -/
lemma isSizeOp_iff {α : Type*} {s : (α → ℝ≥0) → Set α → ℝ≥0} :
    IsSizeOp s ↔
      (∀ x, s x ∅ = 0) ∧ (∀ D, s 0 D = 0) ∧ ∀ ⦃x y : α → ℝ≥0⦄, x ≤ y → ∀ D, s x D ≤ s y D :=
  isSizeOp_def s

end IsSizeOp

/-! ### 2. Families of Conditional Aggregation Operators -/

/-- A *family of conditional aggregation operators* (FCA) on `α` consists of a conditioning set
collection `sets` containing `∅` together with an indexed family of functionals `op E` vanishing on
`∅` and satisfying `IsCondAggregationOp E (op E)` on every nonempty `E ∈ sets`. -/
@[ext]
structure CondAggregationFamily (α : Type*) where
  /-- Collection of admissible conditioning subsets of `α`. -/
  sets : Set (Set α)
  /-- Conditional aggregation functional indexed by `E : Set α`. -/
  op : Set α → (α → ℝ≥0) → ℝ≥0
  /-- The empty set belongs to `sets`. -/
  empty_mem : ∅ ∈ sets
  /-- Every vector aggregates to `0` over `∅`. -/
  op_empty : ∀ x, op ∅ x = 0
  /-- On every nonempty `E ∈ sets`, `op E` is a conditional aggregation operator on `E`. -/
  isCondAggregationOp : ∀ ⦃E : Set α⦄, E ∈ sets → E.Nonempty → IsCondAggregationOp E (op E)

namespace CondAggregationFamily

section Basic

variable {α : Type*}

@[simp]
lemma empty_mem_sets (𝒜 : CondAggregationFamily α) : ∅ ∈ 𝒜.sets := 𝒜.empty_mem

@[simp, grind =]
lemma op_empty_apply (𝒜 : CondAggregationFamily α) (x : α → ℝ≥0) : 𝒜.op ∅ x = 0 :=
  𝒜.op_empty x

/-- Uniform conditional-aggregation-operator property for every `E ∈ 𝒜.sets` (empty or nonempty). -/
lemma isCondAggregationOp_of_mem (𝒜 : CondAggregationFamily α) {E : Set α} (hE : E ∈ 𝒜.sets) :
    IsCondAggregationOp E (𝒜.op E) := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ _ _ ↦ by simp, by simp⟩
  · exact 𝒜.isCondAggregationOp hE hne

/-- Conditional monotonicity of `𝒜.op E` for every `E ∈ 𝒜.sets`. -/
lemma op_mono_on (𝒜 : CondAggregationFamily α) {E : Set α} (hE : E ∈ 𝒜.sets) {x y : α → ℝ≥0}
    (hxy : ∀ i ∈ E, x i ≤ y i) : 𝒜.op E x ≤ 𝒜.op E y :=
  (𝒜.isCondAggregationOp_of_mem hE).mono_on hxy

/-- Global vector monotonicity of `𝒜.op E` for every `E ∈ 𝒜.sets`. -/
@[gcongr]
lemma op_mono (𝒜 : CondAggregationFamily α) {E : Set α} (hE : E ∈ 𝒜.sets) {x y : α → ℝ≥0}
    (hxy : x ≤ y) : 𝒜.op E x ≤ 𝒜.op E y :=
  (𝒜.isCondAggregationOp_of_mem hE).mono hxy

/-- Conditional congruence of `𝒜.op E` for vectors agreeing on `E ∈ 𝒜.sets`. -/
lemma op_congr_on (𝒜 : CondAggregationFamily α) {E : Set α} (hE : E ∈ 𝒜.sets) {x y : α → ℝ≥0}
    (hxy : ∀ i ∈ E, x i = y i) : 𝒜.op E x = 𝒜.op E y :=
  (𝒜.isCondAggregationOp_of_mem hE).congr_on hxy

@[simp]
lemma op_indicator_self (𝒜 : CondAggregationFamily α) {E : Set α} (hE : E ∈ 𝒜.sets)
    (x : α → ℝ≥0) : 𝒜.op E (E.indicator x) = 𝒜.op E x :=
  (𝒜.isCondAggregationOp_of_mem hE).apply_indicator_self x

@[simp]
lemma op_indicator_compl (𝒜 : CondAggregationFamily α) {E : Set α} (hE : E ∈ 𝒜.sets)
    (y : α → ℝ≥0) : 𝒜.op E (Eᶜ.indicator y) = 0 :=
  (𝒜.isCondAggregationOp_of_mem hE).apply_indicator_compl y

@[simp]
lemma op_zero (𝒜 : CondAggregationFamily α) {E : Set α} (hE : E ∈ 𝒜.sets) : 𝒜.op E 0 = 0 :=
  (𝒜.isCondAggregationOp_of_mem hE).apply_zero

/-- A family of conditional aggregation operators `𝒜` is *nondecreasing with respect to sets*
(set-monotone) when `E ⊆ F` for `E, F ∈ 𝒜.sets` implies `𝒜.op E x ≤ 𝒜.op F x` for all `x`. -/
def IsSetMonotone (𝒜 : CondAggregationFamily α) : Prop :=
  ∀ ⦃E F : Set α⦄, E ∈ 𝒜.sets → F ∈ 𝒜.sets → E ⊆ F → ∀ x, 𝒜.op E x ≤ 𝒜.op F x

/-- Definitional unfolding of `CondAggregationFamily.IsSetMonotone`. -/
lemma isSetMonotone_def (𝒜 : CondAggregationFamily α) :
    𝒜.IsSetMonotone ↔
      ∀ ⦃E F : Set α⦄, E ∈ 𝒜.sets → F ∈ 𝒜.sets → E ⊆ F → ∀ x, 𝒜.op E x ≤ 𝒜.op F x :=
  Iff.rfl

/-- Logical characterization of `CondAggregationFamily.IsSetMonotone`. -/
lemma isSetMonotone_iff {𝒜 : CondAggregationFamily α} :
    𝒜.IsSetMonotone ↔
      ∀ ⦃E F : Set α⦄, E ∈ 𝒜.sets → F ∈ 𝒜.sets → E ⊆ F → ∀ x, 𝒜.op E x ≤ 𝒜.op F x :=
  Iff.rfl

/-- Set-inclusion monotonicity projection for `CondAggregationFamily.IsSetMonotone`. -/
lemma IsSetMonotone.op_mono {𝒜 : CondAggregationFamily α} (h𝒜 : 𝒜.IsSetMonotone)
    {E F : Set α} (hE : E ∈ 𝒜.sets) (hF : F ∈ 𝒜.sets) (hEF : E ⊆ F) (x : α → ℝ≥0) :
    𝒜.op E x ≤ 𝒜.op F x :=
  h𝒜 hE hF hEF x

/-- The sublevel collection `{F ∈ 𝒜.sets | 𝒜.op F x ≤ t}` is always nonempty, witnessed by `∅`. -/
lemma nonempty_sublevelSets (𝒜 : CondAggregationFamily α) (x : α → ℝ≥0) (t : ℝ≥0) :
    {F ∈ 𝒜.sets | 𝒜.op F x ≤ t}.Nonempty :=
  ⟨∅, 𝒜.empty_mem, by simp⟩

end Basic

/-! ### 3. Generalized Survival Functions -/

section GenSurvivalFun

/-- The *generalized survival function* `t ↦ sInf {μ Eᶜ | E ∈ {F ∈ 𝒜.sets | 𝒜.op F x ≤ t}}` of an
input vector `x : α → ℝ≥0` with respect to a monotone set measure `μ` and a family of conditional
aggregation operators `𝒜`. -/
noncomputable def genSurvivalFun {α : Type*} (𝒜 : CondAggregationFamily α)
    (μ : MonotoneMeasure α) (x : α → ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  sInf {μ Eᶜ | E ∈ {F ∈ 𝒜.sets | 𝒜.op F x ≤ t}}

/-- Function-level unfolding of `CondAggregationFamily.genSurvivalFun`. -/
lemma genSurvivalFun_def {α : Type*} (𝒜 : CondAggregationFamily α) (μ : MonotoneMeasure α)
    (x : α → ℝ≥0) :
    𝒜.genSurvivalFun μ x = fun t ↦ sInf {μ Eᶜ | E ∈ {F ∈ 𝒜.sets | 𝒜.op F x ≤ t}} := rfl

/-- Pointwise evaluation of `CondAggregationFamily.genSurvivalFun`. -/
lemma genSurvivalFun_apply {α : Type*} (𝒜 : CondAggregationFamily α) (μ : MonotoneMeasure α)
    (x : α → ℝ≥0) (t : ℝ≥0) :
    𝒜.genSurvivalFun μ x t = sInf {μ Eᶜ | E ∈ {F ∈ 𝒜.sets | 𝒜.op F x ≤ t}} := rfl

/-- Any admissible conditioning set `E ∈ 𝒜.sets` with `𝒜.op E x ≤ t` bounds `𝒜.genSurvivalFun μ x t`
from above by `μ Eᶜ`. -/
lemma genSurvivalFun_le_of_op_le {α : Type*} (𝒜 : CondAggregationFamily α) (μ : MonotoneMeasure α)
    {E : Set α} (hE : E ∈ 𝒜.sets) {x : α → ℝ≥0} {t : ℝ≥0} (h : 𝒜.op E x ≤ t) :
    𝒜.genSurvivalFun μ x t ≤ μ Eᶜ :=
  csInf_le' ⟨E, ⟨hE, h⟩, rfl⟩

@[simp]
lemma genSurvivalFun_zero_measure {α : Type*} (𝒜 : CondAggregationFamily α) (x : α → ℝ≥0)
    (t : ℝ≥0) :
    𝒜.genSurvivalFun 0 x t = 0 :=
  le_antisymm ((𝒜.genSurvivalFun_le_of_op_le 0 𝒜.empty_mem (by simp)).trans_eq rfl) zero_le

/-- Global upper bound `𝒜.genSurvivalFun μ x t ≤ μ Set.univ`, witnessed by `E = ∅`. -/
lemma genSurvivalFun_le_univ {α : Type*} (𝒜 : CondAggregationFamily α) (μ : MonotoneMeasure α)
    (x : α → ℝ≥0) (t : ℝ≥0) :
    𝒜.genSurvivalFun μ x t ≤ μ Set.univ := by
  simpa using 𝒜.genSurvivalFun_le_of_op_le μ 𝒜.empty_mem (x := x) (t := t) (by simp)

@[simp]
lemma genSurvivalFun_zero_vec {α : Type*} {𝒜 : CondAggregationFamily α} (huniv : Set.univ ∈ 𝒜.sets)
    (μ : MonotoneMeasure α) (t : ℝ≥0) :
    𝒜.genSurvivalFun μ 0 t = 0 := by
  refine le_antisymm ?_ zero_le
  have hle := 𝒜.genSurvivalFun_le_of_op_le μ huniv (x := 0) (t := t) (by simp [𝒜.op_zero huniv])
  simpa using hle

variable {α : Type*} [Finite α]

/-- Finite-minimum attainment: on a finite type `α`, there exists `E ∈ 𝒜.sets` with `𝒜.op E x ≤ t`
attaining `μ Eᶜ = 𝒜.genSurvivalFun μ x t`. -/
theorem exists_mem_sets_genSurvivalFun_eq (𝒜 : CondAggregationFamily α) (μ : MonotoneMeasure α)
    (x : α → ℝ≥0) (t : ℝ≥0) :
    ∃ E ∈ 𝒜.sets, 𝒜.op E x ≤ t ∧ μ Eᶜ = 𝒜.genSurvivalFun μ x t := by
  let S : Set (Set α) := {F ∈ 𝒜.sets | 𝒜.op F x ≤ t}
  let I : Set ℝ≥0 := {μ Eᶜ | E ∈ S}
  have hfin : S.Finite := S.toFinite
  have hne : hfin.toFinset.Nonempty :=
    (hfin.toFinset_nonempty).mpr (𝒜.nonempty_sublevelSets x t)
  obtain ⟨E₀, hE₀_mem, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun E ↦ μ Eᶜ) hne
  rcases hfin.mem_toFinset.mp hE₀_mem with ⟨hE₀_sets, hE₀_op⟩
  have hI : μ E₀ᶜ ∈ I := ⟨E₀, ⟨hE₀_sets, hE₀_op⟩, rfl⟩
  refine ⟨E₀, hE₀_sets, hE₀_op, le_antisymm ?_ (𝒜.genSurvivalFun_le_of_op_le μ hE₀_sets hE₀_op)⟩
  rw [genSurvivalFun_apply]
  refine (le_csInf_iff' ⟨μ E₀ᶜ, hI⟩).mpr ?_
  rintro _ ⟨E, hES, rfl⟩
  exact hmin E (hfin.mem_toFinset.mpr hES)

/-- Universal lower-bound characterization of `CondAggregationFamily.genSurvivalFun`. -/
lemma le_genSurvivalFun_iff {𝒜 : CondAggregationFamily α} {μ : MonotoneMeasure α} {x : α → ℝ≥0}
    {t c : ℝ≥0} :
    c ≤ 𝒜.genSurvivalFun μ x t ↔ ∀ E ∈ 𝒜.sets, 𝒜.op E x ≤ t → c ≤ μ Eᶜ := by
  refine ⟨fun hc E hE hop ↦ hc.trans (𝒜.genSurvivalFun_le_of_op_le μ hE hop), fun h ↦ ?_⟩
  obtain ⟨E, hE, hop, heq⟩ := 𝒜.exists_mem_sets_genSurvivalFun_eq μ x t
  exact heq ▸ h E hE hop

/-- Existential upper-bound characterization of `CondAggregationFamily.genSurvivalFun`. -/
lemma genSurvivalFun_le_iff {𝒜 : CondAggregationFamily α} {μ : MonotoneMeasure α} {x : α → ℝ≥0}
    {t c : ℝ≥0} :
    𝒜.genSurvivalFun μ x t ≤ c ↔ ∃ E ∈ 𝒜.sets, 𝒜.op E x ≤ t ∧ μ Eᶜ ≤ c := by
  refine ⟨fun h ↦ ?_, fun ⟨E, hE, hop, hle⟩ ↦ (𝒜.genSurvivalFun_le_of_op_le μ hE hop).trans hle⟩
  obtain ⟨E, hE, hop, heq⟩ := 𝒜.exists_mem_sets_genSurvivalFun_eq μ x t
  exact ⟨E, hE, hop, heq.le.trans h⟩

/-- Strict lower-bound characterization of `CondAggregationFamily.genSurvivalFun`. -/
lemma lt_genSurvivalFun_iff {𝒜 : CondAggregationFamily α} {μ : MonotoneMeasure α} {x : α → ℝ≥0}
    {t c : ℝ≥0} :
    c < 𝒜.genSurvivalFun μ x t ↔ ∀ E ∈ 𝒜.sets, 𝒜.op E x ≤ t → c < μ Eᶜ := by
  refine ⟨fun hc E hE hop ↦ hc.trans_le (𝒜.genSurvivalFun_le_of_op_le μ hE hop), fun h ↦ ?_⟩
  obtain ⟨E, hE, hop, heq⟩ := 𝒜.exists_mem_sets_genSurvivalFun_eq μ x t
  exact heq ▸ h E hE hop

/-- Strict upper-bound characterization of `CondAggregationFamily.genSurvivalFun`. -/
lemma genSurvivalFun_lt_iff {𝒜 : CondAggregationFamily α} {μ : MonotoneMeasure α} {x : α → ℝ≥0}
    {t c : ℝ≥0} :
    𝒜.genSurvivalFun μ x t < c ↔ ∃ E ∈ 𝒜.sets, 𝒜.op E x ≤ t ∧ μ Eᶜ < c := by
  refine ⟨fun h ↦ ?_, fun ⟨E, hE, hop, hlt⟩ ↦ (𝒜.genSurvivalFun_le_of_op_le μ hE hop).trans_lt hlt⟩
  obtain ⟨E, hE, hop, heq⟩ := 𝒜.exists_mem_sets_genSurvivalFun_eq μ x t
  exact ⟨E, hE, hop, heq.le.trans_lt h⟩

/-- Threshold antitonicity of `CondAggregationFamily.genSurvivalFun`. -/
theorem genSurvivalFun_antitone (𝒜 : CondAggregationFamily α) (μ : MonotoneMeasure α)
    (x : α → ℝ≥0) : Antitone (𝒜.genSurvivalFun μ x) :=
  fun _ _ hst ↦ le_genSurvivalFun_iff.mpr fun _ hE hop ↦
    𝒜.genSurvivalFun_le_of_op_le μ hE (hop.trans hst)

/-- Monotonicity of `CondAggregationFamily.genSurvivalFun` in the monotone set measure `μ`. -/
@[gcongr]
theorem genSurvivalFun_mono_measure (𝒜 : CondAggregationFamily α) {μ₁ μ₂ : MonotoneMeasure α}
    (hμ : μ₁ ≤ μ₂) (x : α → ℝ≥0) (t : ℝ≥0) :
    𝒜.genSurvivalFun μ₁ x t ≤ 𝒜.genSurvivalFun μ₂ x t :=
  le_genSurvivalFun_iff.mpr fun E hE hop ↦
    (𝒜.genSurvivalFun_le_of_op_le μ₁ hE hop).trans (hμ Eᶜ)

/-- Enlarging the conditioning collection `𝒜.sets` while preserving `op · x` on the smaller
collection decreases `genSurvivalFun`. -/
theorem genSurvivalFun_anti_sets {𝒜₁ 𝒜₂ : CondAggregationFamily α} (hsets : 𝒜₁.sets ⊆ 𝒜₂.sets)
    {x : α → ℝ≥0} (hop : ∀ E ∈ 𝒜₁.sets, 𝒜₁.op E x = 𝒜₂.op E x) (μ : MonotoneMeasure α)
    (t : ℝ≥0) :
    𝒜₂.genSurvivalFun μ x t ≤ 𝒜₁.genSurvivalFun μ x t :=
  le_genSurvivalFun_iff.mpr fun E hE hle ↦
    𝒜₂.genSurvivalFun_le_of_op_le μ (hsets hE) ((hop E hE).symm.trans_le hle)

/-- Pointwise operator congruence of `CondAggregationFamily.genSurvivalFun` at a fixed vector
`x`. -/
lemma genSurvivalFun_congr_op {𝒜₁ 𝒜₂ : CondAggregationFamily α} (hsets : 𝒜₁.sets = 𝒜₂.sets)
    {x : α → ℝ≥0} (hop : ∀ E ∈ 𝒜₁.sets, 𝒜₁.op E x = 𝒜₂.op E x) (μ : MonotoneMeasure α)
    (t : ℝ≥0) :
    𝒜₁.genSurvivalFun μ x t = 𝒜₂.genSurvivalFun μ x t :=
  le_antisymm
    (genSurvivalFun_anti_sets hsets.symm.subset (fun E hE ↦ (hop E (hsets.symm ▸ hE)).symm) μ t)
    (genSurvivalFun_anti_sets hsets.subset hop μ t)

end GenSurvivalFun

end CondAggregationFamily

end Papers.arxiv_2103_05627
