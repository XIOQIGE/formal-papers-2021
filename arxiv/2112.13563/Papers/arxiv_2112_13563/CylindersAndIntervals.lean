/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soon-Mo Jung, "Extension of isometries in
   real Hilbert spaces", arXiv:2112.13563 (v1), https://arxiv.org/abs/2112.13563. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13563.HigherOrderSpans

/-!
# Basic Cylinders, Basic Intervals, and Second-Order Span Representations

This module formalizes Section 6 of Soon-Mo Jung, *"Extension of isometries in real Hilbert
spaces"* (`arXiv:2112.13563v1`).

We define infinite-dimensional intervals (`BasicInterval`), classify them into non-degenerate basic
cylinders, degenerate basic cylinders, and basic intervals together with their translations
(`IsTranslatedBasic`), establish coordinate-product closure, boundedness, nonemptiness, and index
set characterizations, prove the closed series representation of $\mathrm{GS}(J, p)$ for translated
basic cylinders and intervals, formalize the repaired series representation of
$\mathrm{GS}^2(E, p)$ together with its sharpness witness, prove the inclusion
$J \subseteq \mathrm{GS}(J, p') \subseteq \mathrm{GS}^2(E, p)$, and characterize non-degeneracy
$\Lambda(\mathrm{GS}^2(E, p)) = \mathbb{N}$ by $\mathrm{GS}^2(E, p) = M_a$.

## Main declarations

* `Papers.arxiv_2112_13563.BasicInterval`, `BasicInterval.coordSet`, `BasicInterval.toSet`,
  `BasicInterval.ofCoordSet`: infinite-dimensional intervals in $M_a$, coordinate projections, and
  canonical instantiation on coordinate-constrained subsets of $[0, 1]^\mathbb{N}$.
* `Papers.arxiv_2112_13563.IsNonDegenerateBasicCylinder`,
  `Papers.arxiv_2112_13563.IsDegenerateBasicCylinder`,
  `Papers.arxiv_2112_13563.IsBasicCylinder`, `Papers.arxiv_2112_13563.IsBasicInterval`,
  `Papers.arxiv_2112_13563.IsTranslatedBasic`: classification of basic cylinders, basic
  intervals, and their translations, together with `isCoordProd`, `isBounded`, `nonempty`,
  `indexSet` characterizations, and coordinate-step witnesses.
* `Papers.arxiv_2112_13563.genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.genSpan_eq_series_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.isClosed_genSpan_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.genSpanTwo_eq_genSpan_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.indexSet_genSpan_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.indexSet_genSpanTwo_of_isTranslatedBasic`: exact coordinate and series
  description, closedness, and index-set invariance for $\mathrm{GS}(J, p)$.
* `Papers.arxiv_2112_13563.forall_coord_eq_subset_genSpanTwo`,
  `Papers.arxiv_2112_13563.series_subset_genSpanTwo`,
  `Papers.arxiv_2112_13563.genSpanTwo_eq_forall_coord_of_isCoordProd`,
  `Papers.arxiv_2112_13563.genSpanTwo_eq_series_of_isCoordProd`: unconditional $(\supseteq)$
  series inclusion, repaired $(\subseteq)$ equality under `IsCoordProd (genSpanTwo E p)`, and
  sharpness witness on the diagonal two-point set.
* `Papers.arxiv_2112_13563.subset_genSpan_subset_genSpanTwo_of_isTranslatedBasic`,
  `Papers.arxiv_2112_13563.indexSet_genSpanTwo_eq_univ_iff`,
  `Papers.arxiv_2112_13563.isNonDegenerate_genSpanTwo_iff_eq_univ`: inclusion of translated basic
  cylinders/intervals in $\mathrm{GS}^2(E, p)$ and characterization of
  $\Lambda(\mathrm{GS}^2(E, p)) = \mathbb{N}$ by $\mathrm{GS}^2(E, p) = M_a$.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`, Section 6):
  - `def:basic`: `BasicInterval`, `IsNonDegenerateBasicCylinder`, `IsDegenerateBasicCylinder`,
    `IsBasicCylinder`, `IsBasicInterval`, `IsTranslatedBasic`
  - `thm:set9`: `genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic`,
    `genSpan_eq_series_of_isTranslatedBasic`, `isClosed_genSpan_of_isTranslatedBasic`,
    `genSpanTwo_eq_genSpan_of_isTranslatedBasic`, `indexSet_genSpan_of_isTranslatedBasic`,
    `indexSet_genSpanTwo_of_isTranslatedBasic`
  - `thm:3.7` (repaired): `series_subset_genSpanTwo`, `forall_coord_eq_subset_genSpanTwo`,
    `genSpanTwo_eq_series_of_isCoordProd`, `genSpanTwo_eq_forall_coord_of_isCoordProd`
  - `thm:setten`: `subset_genSpan_subset_genSpanTwo_of_isTranslatedBasic`
  - `thm:setsib`: `indexSet_genSpanTwo_eq_univ_iff`, `isNonDegenerate_genSpanTwo_iff_eq_univ`

## Formalization Notes

* Theorem 6.2 (`thm:3.7`) asserts that every bounded set $E \subseteq M_a$ with at least two
  elements and $p \in E$ satisfies
  $\mathrm{GS}^2(E, p) = \{ p + \sum_{i \in \Lambda(\mathrm{GS}^2(E, p))} \alpha_i e_i \in M_a \}$.
  The $(\supseteq)$ inclusion holds unconditionally from $p \in E$, whereas the $(\subseteq)$
  inclusion fails without coordinate-product closure `IsCoordProd (genSpanTwo E p)` (for instance,
  on the bounded two-point diagonal set $\{0, e_0 + e_1\}$ where $\Lambda(\mathrm{GS}^2(E, 0)) =
  \emptyset$; see `README.md#formalization-notes`). Under `IsCoordProd (genSpanTwo E p)`, both
  inclusions hold.
-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2112_13563

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-! ### Section 1: Basic intervals, basic cylinders, and translations -/

section BasicIntervals

/-- Data specifying an infinite-dimensional interval
$\prod_{i=0}^\infty J_i \subseteq [0, 1]^\mathbb{N}$ with finitely many left/two-sided/right
boundary constraints $\Lambda_1, \Lambda_2, \Lambda_3$, singleton coordinate constraints
$\Lambda_4$, and $[0, 1]$ elsewhere. -/
structure BasicInterval : Type where
  /-- Upper bound on the finite constraint indices $\Lambda_1, \Lambda_2, \Lambda_3$. -/
  n : ℕ
  /-- Indices with interval $[0, p_{2i}]$. -/
  Λ₁ : Finset ℕ
  /-- Indices with interval $[p_{1i}, p_{2i}]$. -/
  Λ₂ : Finset ℕ
  /-- Indices with interval $[p_{1i}, 1]$. -/
  Λ₃ : Finset ℕ
  /-- Indices pinned to a singleton $\{p_{1i}\}$. -/
  Λ₄ : Set ℕ
  /-- Lower endpoint sequence $p_1$. -/
  p₁ : ℕ → ℝ
  /-- Upper endpoint sequence $p_2$. -/
  p₂ : ℕ → ℝ
  /-- $\Lambda_1 \subseteq \{0, \ldots, n - 1\}$. -/
  subset_range₁ : Λ₁ ⊆ Finset.range n
  /-- $\Lambda_2 \subseteq \{0, \ldots, n - 1\}$. -/
  subset_range₂ : Λ₂ ⊆ Finset.range n
  /-- $\Lambda_3 \subseteq \{0, \ldots, n - 1\}$. -/
  subset_range₃ : Λ₃ ⊆ Finset.range n
  /-- Disjointness of $\Lambda_1$ and $\Lambda_2$. -/
  disjoint₁₂ : Disjoint Λ₁ Λ₂
  /-- Disjointness of $\Lambda_1$ and $\Lambda_3$. -/
  disjoint₁₃ : Disjoint Λ₁ Λ₃
  /-- Disjointness of $\Lambda_2$ and $\Lambda_3$. -/
  disjoint₂₃ : Disjoint Λ₂ Λ₃
  /-- Disjointness of $\Lambda_1$ and $\Lambda_4$. -/
  disjoint₁₄ : Disjoint (Λ₁ : Set ℕ) Λ₄
  /-- Disjointness of $\Lambda_2$ and $\Lambda_4$. -/
  disjoint₂₄ : Disjoint (Λ₂ : Set ℕ) Λ₄
  /-- Disjointness of $\Lambda_3$ and $\Lambda_4$. -/
  disjoint₃₄ : Disjoint (Λ₃ : Set ℕ) Λ₄
  /-- Strict ordering $0 < p_{1i} < p_{2i} < 1$ on $\Lambda_1 \cup \Lambda_2 \cup \Lambda_3$. -/
  bounds₁₂₃ : ∀ i ∈ Λ₁ ∪ Λ₂ ∪ Λ₃, 0 < p₁ i ∧ p₁ i < p₂ i ∧ p₂ i < 1
  /-- Unit-interval bounds $0 \le p_{1i} \le 1$ on $\Lambda_4$. -/
  bounds₄ : ∀ i ∈ Λ₄, p₁ i ∈ Set.Icc (0 : ℝ) 1

namespace BasicInterval

private lemma notMem_Λ₂_of_mem_Λ₁ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₁) :
    i ∉ B.Λ₂ :=
  Finset.disjoint_left.mp B.disjoint₁₂ hi

private lemma notMem_Λ₃_of_mem_Λ₁ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₁) :
    i ∉ B.Λ₃ :=
  Finset.disjoint_left.mp B.disjoint₁₃ hi

private lemma notMem_Λ₄_of_mem_Λ₁ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₁) :
    i ∉ B.Λ₄ :=
  Set.disjoint_left.mp B.disjoint₁₄ hi

private lemma notMem_Λ₁_of_mem_Λ₂ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₂) :
    i ∉ B.Λ₁ :=
  Finset.disjoint_right.mp B.disjoint₁₂ hi

private lemma notMem_Λ₃_of_mem_Λ₂ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₂) :
    i ∉ B.Λ₃ :=
  Finset.disjoint_left.mp B.disjoint₂₃ hi

private lemma notMem_Λ₄_of_mem_Λ₂ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₂) :
    i ∉ B.Λ₄ :=
  Set.disjoint_left.mp B.disjoint₂₄ hi

private lemma notMem_Λ₁_of_mem_Λ₃ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₃) :
    i ∉ B.Λ₁ :=
  Finset.disjoint_right.mp B.disjoint₁₃ hi

private lemma notMem_Λ₂_of_mem_Λ₃ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₃) :
    i ∉ B.Λ₂ :=
  Finset.disjoint_right.mp B.disjoint₂₃ hi

private lemma notMem_Λ₄_of_mem_Λ₃ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₃) :
    i ∉ B.Λ₄ :=
  Set.disjoint_left.mp B.disjoint₃₄ hi

private lemma notMem_Λ₁_of_mem_Λ₄ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₄) :
    i ∉ B.Λ₁ :=
  Set.disjoint_right.mp B.disjoint₁₄ hi

private lemma notMem_Λ₂_of_mem_Λ₄ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₄) :
    i ∉ B.Λ₂ :=
  Set.disjoint_right.mp B.disjoint₂₄ hi

private lemma notMem_Λ₃_of_mem_Λ₄ {B : BasicInterval} {i : ℕ} (hi : i ∈ B.Λ₄) :
    i ∉ B.Λ₃ :=
  Set.disjoint_right.mp B.disjoint₃₄ hi

/-- The $i$-th coordinate factor $J_i \subseteq [0, 1]$ of `B : BasicInterval`. -/
def coordSet (B : BasicInterval) (i : ℕ) : Set ℝ :=
  if i ∈ B.Λ₁ then Set.Icc 0 (B.p₂ i)
  else if i ∈ B.Λ₂ then Set.Icc (B.p₁ i) (B.p₂ i)
  else if i ∈ B.Λ₃ then Set.Icc (B.p₁ i) 1
  else {r : ℝ | (i ∈ B.Λ₄ → r = B.p₁ i) ∧ (i ∉ B.Λ₄ → r ∈ Set.Icc 0 1)}

/-- Coordinate factor for `i ∈ B.Λ₁`. -/
theorem coordSet_of_mem_Λ₁ (B : BasicInterval) {i : ℕ} (hi : i ∈ B.Λ₁) :
    B.coordSet i = Set.Icc 0 (B.p₂ i) := by
  simp [coordSet, hi]

/-- Coordinate factor for `i ∈ B.Λ₂`. -/
theorem coordSet_of_mem_Λ₂ (B : BasicInterval) {i : ℕ} (hi : i ∈ B.Λ₂) :
    B.coordSet i = Set.Icc (B.p₁ i) (B.p₂ i) := by
  simp [coordSet, hi, notMem_Λ₁_of_mem_Λ₂ hi]

/-- Coordinate factor for `i ∈ B.Λ₃`. -/
theorem coordSet_of_mem_Λ₃ (B : BasicInterval) {i : ℕ} (hi : i ∈ B.Λ₃) :
    B.coordSet i = Set.Icc (B.p₁ i) 1 := by
  simp [coordSet, hi, notMem_Λ₁_of_mem_Λ₃ hi, notMem_Λ₂_of_mem_Λ₃ hi]

/-- Coordinate factor for `i ∈ B.Λ₄`. -/
theorem coordSet_of_mem_Λ₄ (B : BasicInterval) {i : ℕ} (hi : i ∈ B.Λ₄) :
    B.coordSet i = {B.p₁ i} := by
  have h₁ : i ∉ B.Λ₁ := notMem_Λ₁_of_mem_Λ₄ hi
  have h₂ : i ∉ B.Λ₂ := notMem_Λ₂_of_mem_Λ₄ hi
  have h₃ : i ∉ B.Λ₃ := notMem_Λ₃_of_mem_Λ₄ hi
  ext r
  simp [coordSet, h₁, h₂, h₃, hi]

/-- Coordinate factor for indices outside $\Lambda_1 \cup \Lambda_2 \cup \Lambda_3 \cup \Lambda_4$.
-/
theorem coordSet_of_notMem (B : BasicInterval) {i : ℕ} (h₁ : i ∉ B.Λ₁) (h₂ : i ∉ B.Λ₂)
    (h₃ : i ∉ B.Λ₃) (h₄ : i ∉ B.Λ₄) : B.coordSet i = Set.Icc (0 : ℝ) 1 := by
  ext r
  simp [coordSet, h₁, h₂, h₃, h₄]

/-- Realization of `B : BasicInterval` as a subset of `MaSpace a ha`. -/
def toSet {a : ℕ → ℝ} {ha : ∀ i, 0 < a i} (B : BasicInterval) : Set (MaSpace a ha) :=
  {x | ∀ i, x i ∈ B.coordSet i}

/-- Membership characterization for `BasicInterval.toSet`. -/
@[simp, grind =]
theorem mem_toSet_iff (B : BasicInterval) (x : MaSpace a ha) :
    x ∈ B.toSet (a := a) (ha := ha) ↔ ∀ i, x i ∈ B.coordSet i :=
  Iff.rfl

/-- Every coordinate factor of `BasicInterval` lies in `[0, 1]`. -/
theorem coordSet_subset_Icc (B : BasicInterval) (i : ℕ) :
    B.coordSet i ⊆ Set.Icc (0 : ℝ) 1 := by
  by_cases h₁ : i ∈ B.Λ₁
  · have hb := B.bounds₁₂₃ i (Finset.mem_union_left _ (Finset.mem_union_left _ h₁))
    rw [B.coordSet_of_mem_Λ₁ h₁]
    exact Set.Icc_subset_Icc le_rfl hb.2.2.le
  · by_cases h₂ : i ∈ B.Λ₂
    · have hb := B.bounds₁₂₃ i (Finset.mem_union_left _ (Finset.mem_union_right _ h₂))
      rw [B.coordSet_of_mem_Λ₂ h₂]
      exact Set.Icc_subset_Icc hb.1.le hb.2.2.le
    · by_cases h₃ : i ∈ B.Λ₃
      · have hb := B.bounds₁₂₃ i (Finset.mem_union_right _ h₃)
        rw [B.coordSet_of_mem_Λ₃ h₃]
        exact Set.Icc_subset_Icc hb.1.le le_rfl
      · by_cases h₄ : i ∈ B.Λ₄
        · rw [B.coordSet_of_mem_Λ₄ h₄]
          exact Set.singleton_subset_iff.mpr (B.bounds₄ i h₄)
        · rw [B.coordSet_of_notMem h₁ h₂ h₃ h₄]

/-- Every `BasicInterval` lies inside the Hilbert cube `unitCube a ha`. -/
theorem toSet_subset_unitCube (B : BasicInterval) :
    B.toSet (a := a) (ha := ha) ⊆ unitCube a ha := by
  intro x hx
  rw [mem_unitCube_iff]
  intro i
  exact B.coordSet_subset_Icc i (hx i)

/-- Boundedness of `B.toSet` when $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem isBounded_toSet (hsum : Summable fun i ↦ a i ^ 2) (B : BasicInterval) :
    Bornology.IsBounded (B.toSet (a := a) (ha := ha)) :=
  (isBounded_unitCube hsum).subset B.toSet_subset_unitCube

/-- Nonemptiness of `B.toSet` when $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem nonempty_toSet (hsum : Summable fun i ↦ a i ^ 2) (B : BasicInterval) :
    (B.toSet (a := a) (ha := ha)).Nonempty := by
  classical
  let y : ℕ → ℝ := fun i ↦ if i ∈ B.Λ₁ ∨ i ∈ B.Λ₂ ∨ i ∈ B.Λ₃ ∨ i ∈ B.Λ₄ then B.p₁ i else 0
  have hy : ∀ i, y i ∈ B.coordSet i := by
    intro i
    by_cases h₁ : i ∈ B.Λ₁
    · have hb := B.bounds₁₂₃ i (Finset.mem_union_left _ (Finset.mem_union_left _ h₁))
      have hyi : y i = B.p₁ i := by simp [y, h₁]
      rw [B.coordSet_of_mem_Λ₁ h₁, hyi]
      exact ⟨hb.1.le, hb.2.1.le⟩
    · by_cases h₂ : i ∈ B.Λ₂
      · have hb := B.bounds₁₂₃ i (Finset.mem_union_left _ (Finset.mem_union_right _ h₂))
        have hyi : y i = B.p₁ i := by simp [y, h₂]
        rw [B.coordSet_of_mem_Λ₂ h₂, hyi]
        exact ⟨le_rfl, hb.2.1.le⟩
      · by_cases h₃ : i ∈ B.Λ₃
        · have hb := B.bounds₁₂₃ i (Finset.mem_union_right _ h₃)
          have hyi : y i = B.p₁ i := by simp [y, h₃]
          rw [B.coordSet_of_mem_Λ₃ h₃, hyi]
          exact ⟨le_rfl, (hb.2.1.trans hb.2.2).le⟩
        · by_cases h₄ : i ∈ B.Λ₄
          · have hyi : y i = B.p₁ i := by simp [y, h₄]
            rw [B.coordSet_of_mem_Λ₄ h₄, hyi]
            rfl
          · have hyi : y i = 0 := by simp [y, h₁, h₂, h₃, h₄]
            rw [B.coordSet_of_notMem h₁ h₂ h₃ h₄, hyi]
            exact ⟨le_rfl, zero_le_one⟩
  have hy_icc : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ B.coordSet_subset_Icc i (hy i)
  refine ⟨WeightedLp.ofUnitIntervalSeq ha hsum y hy_icc, fun i ↦ ?_⟩
  rw [WeightedLp.ofUnitIntervalSeq_apply]
  exact hy i

/-- Every `BasicInterval.toSet` is closed under coordinate-product replacement. -/
theorem isCoordProd_toSet (B : BasicInterval) :
    IsCoordProd (B.toSet (a := a) (ha := ha)) := by
  intro x hx y hy i j
  by_cases hji : j = i
  · subst hji
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true,
      smul_eq_mul, mul_one, add_sub_cancel]
    exact hy j
  · simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, hji, ite_false,
      smul_eq_mul, mul_zero, add_zero]
    exact hx j

/-- Every index in `indexSet B.toSet` lies outside `B.Λ₄`. -/
theorem indexSet_toSet_subset (B : BasicInterval) :
    indexSet (B.toSet (a := a) (ha := ha)) ⊆ B.Λ₄ᶜ := by
  intro i hi
  rw [mem_indexSet_iff] at hi
  obtain ⟨x, hx, α, hα, hx'⟩ := hi
  intro hi₄
  have h1 : x i = B.p₁ i := by
    have hxi := hx i
    rwa [B.coordSet_of_mem_Λ₄ hi₄, Set.mem_singleton_iff] at hxi
  have h2 : (x + α • basisVec a ha i) i = B.p₁ i := by
    have hxi' := hx' i
    rwa [B.coordSet_of_mem_Λ₄ hi₄, Set.mem_singleton_iff] at hxi'
  simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true,
    smul_eq_mul, mul_one] at h2
  have : α = 0 := by linarith
  exact hα this

private lemma exists_add_smul_mem_Icc {u v : ℝ} (t : ℝ) (huv : u < v) :
    ∃ β : ℝ, β ≠ 0 ∧ t + β ∈ Set.Icc u v := by
  by_cases htu : t = u
  · refine ⟨v - t, ?_, ?_⟩
    · linarith
    · rw [add_sub_cancel]
      exact ⟨huv.le, le_rfl⟩
  · refine ⟨u - t, sub_ne_zero.mpr (Ne.symm htu), ?_⟩
    rw [add_sub_cancel]
    exact ⟨le_rfl, huv.le⟩

/-- From any point `x ∈ B.toSet` and any non-singleton coordinate `i ∉ B.Λ₄`, one can move by a
nonzero scalar multiple of `basisVec a ha i` inside `B.toSet`. -/
theorem exists_add_smul_basisVec_mem_toSet_of_notMem {B : BasicInterval} {x : MaSpace a ha}
    (hx : x ∈ B.toSet (a := a) (ha := ha)) {i : ℕ} (hi : i ∉ B.Λ₄) :
    ∃ β : ℝ, β ≠ 0 ∧ x + β • basisVec a ha i ∈ B.toSet (a := a) (ha := ha) := by
  have hstep : ∃ β : ℝ, β ≠ 0 ∧ x i + β ∈ B.coordSet i := by
    by_cases h₁ : i ∈ B.Λ₁
    · have hb := B.bounds₁₂₃ i (Finset.mem_union_left _ (Finset.mem_union_left _ h₁))
      simpa [B.coordSet_of_mem_Λ₁ h₁] using exists_add_smul_mem_Icc (x i) (hb.1.trans hb.2.1)
    · by_cases h₂ : i ∈ B.Λ₂
      · have hb := B.bounds₁₂₃ i (Finset.mem_union_left _ (Finset.mem_union_right _ h₂))
        simpa [B.coordSet_of_mem_Λ₂ h₂] using exists_add_smul_mem_Icc (x i) hb.2.1
      · by_cases h₃ : i ∈ B.Λ₃
        · have hb := B.bounds₁₂₃ i (Finset.mem_union_right _ h₃)
          simpa [B.coordSet_of_mem_Λ₃ h₃] using exists_add_smul_mem_Icc (x i) (hb.2.1.trans hb.2.2)
        · simpa [B.coordSet_of_notMem h₁ h₂ h₃ hi] using exists_add_smul_mem_Icc (x i) zero_lt_one
  obtain ⟨β, hβ, hmem⟩ := hstep
  refine ⟨β, hβ, fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji
    simpa [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply] using hmem
  · simpa [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, hji] using hx j

/-- From any point `x ∈ B.toSet` and `i ∈ indexSet B.toSet`, there exists `β ≠ 0` such that
`x + β • basisVec a ha i ∈ B.toSet`. -/
theorem exists_add_smul_basisVec_mem_toSet {B : BasicInterval} {x : MaSpace a ha}
    (hx : x ∈ B.toSet (a := a) (ha := ha)) {i : ℕ}
    (hi : i ∈ indexSet (B.toSet (a := a) (ha := ha))) :
    ∃ β : ℝ, β ≠ 0 ∧ x + β • basisVec a ha i ∈ B.toSet (a := a) (ha := ha) :=
  exists_add_smul_basisVec_mem_toSet_of_notMem hx (B.indexSet_toSet_subset hi)

/-- Exact identification of the index set of a basic interval or cylinder:
$\Lambda(B) = \mathbb{N} \setminus \Lambda_4$ whenever $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem indexSet_toSet (hsum : Summable fun i ↦ a i ^ 2) (B : BasicInterval) :
    indexSet (B.toSet (a := a) (ha := ha)) = B.Λ₄ᶜ := by
  refine Set.Subset.antisymm B.indexSet_toSet_subset fun i hi ↦ ?_
  obtain ⟨x, hx⟩ := B.nonempty_toSet hsum
  obtain ⟨β, hβ, hx'⟩ := exists_add_smul_basisVec_mem_toSet_of_notMem hx hi
  exact (mem_indexSet_iff _ _).mpr ⟨x, hx, β, hβ, hx'⟩

/-- Construct a `BasicInterval` pinning coordinates outside `Λ` to those of a sequence `p` in
`[0, 1]^ℕ` and leaving coordinates in `Λ` free in `[0, 1]`. -/
def ofCoordSet (Λ : Set ℕ) (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : BasicInterval where
  n := 0
  Λ₁ := ∅
  Λ₂ := ∅
  Λ₃ := ∅
  Λ₄ := Λᶜ
  p₁ := p
  p₂ := fun _ ↦ 0
  subset_range₁ := Finset.empty_subset _
  subset_range₂ := Finset.empty_subset _
  subset_range₃ := Finset.empty_subset _
  disjoint₁₂ := Finset.disjoint_empty_left _
  disjoint₁₃ := Finset.disjoint_empty_left _
  disjoint₂₃ := Finset.disjoint_empty_left _
  disjoint₁₄ := by simp
  disjoint₂₄ := by simp
  disjoint₃₄ := by simp
  bounds₁₂₃ := by simp
  bounds₄ := fun i _ ↦ hp i

/-- Set realization of `BasicInterval.ofCoordSet Λ p hp` in `MaSpace a ha`. -/
theorem toSet_ofCoordSet (Λ : Set ℕ) (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (ofCoordSet Λ p hp).toSet (a := a) (ha := ha) =
      {x : MaSpace a ha | (∀ i, i ∉ Λ → x i = p i) ∧ (∀ i ∈ Λ, x i ∈ Set.Icc (0 : ℝ) 1)} := by
  ext x
  rw [mem_toSet_iff]
  constructor
  · intro hx
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hxi := hx i
      have hi₄ : i ∈ (ofCoordSet Λ p hp).Λ₄ := hi
      rw [coordSet_of_mem_Λ₄ _ hi₄, Set.mem_singleton_iff] at hxi
      exact hxi
    · have hxi := hx i
      have h₁ : i ∉ (ofCoordSet Λ p hp).Λ₁ := Finset.notMem_empty i
      have h₂ : i ∉ (ofCoordSet Λ p hp).Λ₂ := Finset.notMem_empty i
      have h₃ : i ∉ (ofCoordSet Λ p hp).Λ₃ := Finset.notMem_empty i
      have h₄ : i ∉ (ofCoordSet Λ p hp).Λ₄ := by simpa [ofCoordSet] using hi
      rw [coordSet_of_notMem _ h₁ h₂ h₃ h₄] at hxi
      exact hxi
  · rintro ⟨hfix, hfree⟩ i
    by_cases hi : i ∈ Λ
    · have h₁ : i ∉ (ofCoordSet Λ p hp).Λ₁ := Finset.notMem_empty i
      have h₂ : i ∉ (ofCoordSet Λ p hp).Λ₂ := Finset.notMem_empty i
      have h₃ : i ∉ (ofCoordSet Λ p hp).Λ₃ := Finset.notMem_empty i
      have h₄ : i ∉ (ofCoordSet Λ p hp).Λ₄ := by simpa [ofCoordSet] using hi
      rw [coordSet_of_notMem _ h₁ h₂ h₃ h₄]
      exact hfree i hi
    · have hi₄ : i ∈ (ofCoordSet Λ p hp).Λ₄ := hi
      rw [coordSet_of_mem_Λ₄ _ hi₄, Set.mem_singleton_iff]
      exact hfix i hi

/-- The base point `p` belongs to `(BasicInterval.ofCoordSet Λ p _).toSet`. -/
theorem mem_toSet_ofCoordSet_self (Λ : Set ℕ) (p : MaSpace a ha) (hp : p ∈ unitCube a ha) :
    p ∈ (ofCoordSet Λ p ((mem_unitCube_iff p).mp hp)).toSet (a := a) (ha := ha) := by
  rw [toSet_ofCoordSet]
  exact ⟨fun _ _ ↦ rfl, fun i _ ↦ (mem_unitCube_iff p).mp hp i⟩

/-- Index set of `(BasicInterval.ofCoordSet Λ p hp).toSet` equals `Λ` under square-summable
weights. -/
theorem indexSet_toSet_ofCoordSet (hsum : Summable fun i ↦ a i ^ 2) (Λ : Set ℕ)
    (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    indexSet ((ofCoordSet Λ p hp).toSet (a := a) (ha := ha)) = Λ := by
  rw [indexSet_toSet hsum]
  simp [ofCoordSet]

end BasicInterval

/-- A subset $J \subseteq M_a$ is a non-degenerate basic cylinder if it arises from a
`BasicInterval` with $\Lambda_4 = \emptyset$. -/
def IsNonDegenerateBasicCylinder (J : Set (MaSpace a ha)) : Prop :=
  ∃ B : BasicInterval, B.Λ₄ = ∅ ∧ J = B.toSet

/-- Unfolding lemma for `IsNonDegenerateBasicCylinder`. -/
theorem isNonDegenerateBasicCylinder_iff (J : Set (MaSpace a ha)) :
    IsNonDegenerateBasicCylinder J ↔ ∃ B : BasicInterval, B.Λ₄ = ∅ ∧ J = B.toSet :=
  Iff.rfl

/-- A subset $J \subseteq M_a$ is a degenerate basic cylinder if it arises from a `BasicInterval`
with nonempty finite $\Lambda_4$. -/
def IsDegenerateBasicCylinder (J : Set (MaSpace a ha)) : Prop :=
  ∃ B : BasicInterval, B.Λ₄.Nonempty ∧ B.Λ₄.Finite ∧ J = B.toSet

/-- Unfolding lemma for `IsDegenerateBasicCylinder`. -/
theorem isDegenerateBasicCylinder_iff (J : Set (MaSpace a ha)) :
    IsDegenerateBasicCylinder J ↔
      ∃ B : BasicInterval, B.Λ₄.Nonempty ∧ B.Λ₄.Finite ∧ J = B.toSet :=
  Iff.rfl

/-- A subset $J \subseteq M_a$ is a basic cylinder if it arises from a `BasicInterval` with finite
$\Lambda_4$. -/
def IsBasicCylinder (J : Set (MaSpace a ha)) : Prop :=
  ∃ B : BasicInterval, B.Λ₄.Finite ∧ J = B.toSet

/-- Unfolding lemma for `IsBasicCylinder`. -/
theorem isBasicCylinder_iff (J : Set (MaSpace a ha)) :
    IsBasicCylinder J ↔ ∃ B : BasicInterval, B.Λ₄.Finite ∧ J = B.toSet :=
  Iff.rfl

/-- A basic cylinder is either a non-degenerate basic cylinder or a degenerate basic cylinder. -/
theorem isBasicCylinder_iff_nonDegenerate_or_degenerate (J : Set (MaSpace a ha)) :
    IsBasicCylinder J ↔ IsNonDegenerateBasicCylinder J ∨ IsDegenerateBasicCylinder J := by
  constructor
  · rintro ⟨B, hfin, rfl⟩
    rcases B.Λ₄.eq_empty_or_nonempty with h0 | hne
    · exact Or.inl ⟨B, h0, rfl⟩
    · exact Or.inr ⟨B, hne, hfin, rfl⟩
  · rintro (⟨B, h0, rfl⟩ | ⟨B, _, hfin, rfl⟩)
    · exact ⟨B, by simp [h0], rfl⟩
    · exact ⟨B, hfin, rfl⟩

/-- A subset $J \subseteq M_a$ is a basic interval if it arises from a `BasicInterval` with
infinite $\Lambda_4$. -/
def IsBasicInterval (J : Set (MaSpace a ha)) : Prop :=
  ∃ B : BasicInterval, B.Λ₄.Infinite ∧ J = B.toSet

/-- Unfolding lemma for `IsBasicInterval`. -/
theorem isBasicInterval_iff (J : Set (MaSpace a ha)) :
    IsBasicInterval J ↔ ∃ B : BasicInterval, B.Λ₄.Infinite ∧ J = B.toSet :=
  Iff.rfl

/-- A subset $J \subseteq M_a$ is a translated basic cylinder or translated basic interval. -/
def IsTranslatedBasic (J : Set (MaSpace a ha)) : Prop :=
  ∃ (B : BasicInterval) (c : MaSpace a ha), J = translation c '' B.toSet

/-- Unfolding lemma for `IsTranslatedBasic`. -/
theorem isTranslatedBasic_iff (J : Set (MaSpace a ha)) :
    IsTranslatedBasic J ↔
      ∃ (B : BasicInterval) (c : MaSpace a ha), J = translation c '' B.toSet :=
  Iff.rfl

/-- Every `IsTranslatedBasic` set is a translation of a basic cylinder or a basic interval. -/
theorem isTranslatedBasic_iff_cylinder_or_interval (J : Set (MaSpace a ha)) :
    IsTranslatedBasic J ↔
      (∃ J₀ c, IsBasicCylinder J₀ ∧ J = translation c '' J₀) ∨
        (∃ J₀ c, IsBasicInterval J₀ ∧ J = translation c '' J₀) := by
  constructor
  · rintro ⟨B, c, rfl⟩
    rcases B.Λ₄.finite_or_infinite with hfin | hinf
    · exact Or.inl ⟨B.toSet, c, ⟨B, hfin, rfl⟩, rfl⟩
    · exact Or.inr ⟨B.toSet, c, ⟨B, hinf, rfl⟩, rfl⟩
  · rintro (⟨J₀, c, ⟨B, _, rfl⟩, rfl⟩ | ⟨J₀, c, ⟨B, _, rfl⟩, rfl⟩)
    · exact ⟨B, c, rfl⟩
    · exact ⟨B, c, rfl⟩

/-- Every basic cylinder belongs to `IsTranslatedBasic`. -/
theorem IsBasicCylinder.isTranslatedBasic {J : Set (MaSpace a ha)} (hJ : IsBasicCylinder J) :
    IsTranslatedBasic J :=
  (isTranslatedBasic_iff_cylinder_or_interval J).mpr
    (Or.inl ⟨J, 0, hJ, by ext y; simp [translation_apply]⟩)

/-- Every basic interval belongs to `IsTranslatedBasic`. -/
theorem IsBasicInterval.isTranslatedBasic {J : Set (MaSpace a ha)} (hJ : IsBasicInterval J) :
    IsTranslatedBasic J :=
  (isTranslatedBasic_iff_cylinder_or_interval J).mpr
    (Or.inr ⟨J, 0, hJ, by ext y; simp [translation_apply]⟩)

/-- Membership in `translation c '' E` in terms of `y - c ∈ E`. -/
theorem mem_translation_image_iff (c : MaSpace a ha) (E : Set (MaSpace a ha))
    (y : MaSpace a ha) : y ∈ translation c '' E ↔ y - c ∈ E := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [translation_apply] using hx
  · intro hy
    exact ⟨y - c, hy, by simp [translation_apply]⟩

/-- Translations preserve index sets: $\Lambda(T_c(E)) = \Lambda(E)$. -/
theorem indexSet_translation_image (c : MaSpace a ha) (E : Set (MaSpace a ha)) :
    indexSet (translation c '' E) = indexSet E := by
  ext i
  simp only [mem_indexSet_iff, mem_translation_image_iff]
  constructor
  · rintro ⟨x, hx, α, hα, hx'⟩
    refine ⟨x - c, hx, α, hα, ?_⟩
    have hEq : x - c + α • basisVec a ha i = x + α • basisVec a ha i - c := by abel
    rwa [hEq]
  · rintro ⟨x, hx, α, hα, hx'⟩
    refine ⟨x + c, by simpa using hx, α, hα, ?_⟩
    have hEq : x + c + α • basisVec a ha i - c = x + α • basisVec a ha i := by abel
    rwa [hEq]

/-- Every `IsTranslatedBasic` set is closed under coordinate-product replacement. -/
theorem IsTranslatedBasic.isCoordProd {J : Set (MaSpace a ha)} (hJ : IsTranslatedBasic J) :
    IsCoordProd J := by
  obtain ⟨B, c, rfl⟩ := hJ
  intro x hx y hy i
  rw [mem_translation_image_iff] at hx hy ⊢
  have hEq : (x + (y i - x i) • basisVec a ha i) - c =
      (x - c) + ((y - c) i - (x - c) i) • basisVec a ha i := by
    ext j
    simp only [WeightedLp.sub_apply, WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply]
    split_ifs <;> ring
  rw [hEq]
  exact B.isCoordProd_toSet (x - c) hx (y - c) hy i

/-- Every `IsTranslatedBasic` set is bounded when $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsTranslatedBasic.isBounded (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsTranslatedBasic J) : Bornology.IsBounded J := by
  obtain ⟨B, c, rfl⟩ := hJ
  rw [Metric.isBounded_iff]
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (B.isBounded_toSet hsum)
  refine ⟨C, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := hy₂
  rw [(isometry_translation c).dist_eq x₁ x₂]
  exact hC hx₁ hx₂

/-- Every `IsTranslatedBasic` set is nonempty when $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsTranslatedBasic.nonempty (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsTranslatedBasic J) : J.Nonempty := by
  obtain ⟨B, c, rfl⟩ := hJ
  exact (B.nonempty_toSet hsum).image (translation c)

/-- From any point `p ∈ J` of an `IsTranslatedBasic` set and `i ∈ indexSet J`, one can step along
`basisVec a ha i` by a nonzero scalar while remaining inside `J`. -/
theorem IsTranslatedBasic.exists_add_smul_basisVec_mem {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) {i : ℕ}
    (hi : i ∈ indexSet J) : ∃ β : ℝ, β ≠ 0 ∧ p + β • basisVec a ha i ∈ J := by
  obtain ⟨B, c, rfl⟩ := hJ
  rw [mem_translation_image_iff] at hp
  rw [indexSet_translation_image] at hi
  obtain ⟨β, hβ, hmem⟩ := B.exists_add_smul_basisVec_mem_toSet hp hi
  refine ⟨β, hβ, ?_⟩
  rw [mem_translation_image_iff]
  have hEq : p + β • basisVec a ha i - c = (p - c) + β • basisVec a ha i := by abel
  rwa [hEq]

/-- A non-degenerate basic cylinder has index set `Set.univ` (hence is non-degenerate) when
$\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsNonDegenerateBasicCylinder.indexSet_eq_univ (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsNonDegenerateBasicCylinder J) : indexSet J = Set.univ := by
  obtain ⟨B, h4, rfl⟩ := hJ
  rw [B.indexSet_toSet hsum, h4, Set.compl_empty]

/-- A non-degenerate basic cylinder satisfies `IsNonDegenerate J` when
$\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsNonDegenerateBasicCylinder.isNonDegenerate (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsNonDegenerateBasicCylinder J) : IsNonDegenerate J :=
  hJ.indexSet_eq_univ hsum

/-- The complement of the index set of a degenerate basic cylinder is nonempty when
$\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsDegenerateBasicCylinder.indexSet_compl_nonempty (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsDegenerateBasicCylinder J) : (indexSet J)ᶜ.Nonempty := by
  obtain ⟨B, hne, _, rfl⟩ := hJ
  simpa [B.indexSet_toSet hsum] using hne

/-- The complement of the index set of a degenerate basic cylinder is finite when
$\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsDegenerateBasicCylinder.indexSet_compl_finite (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsDegenerateBasicCylinder J) : (indexSet J)ᶜ.Finite := by
  obtain ⟨B, _, hfin, rfl⟩ := hJ
  simpa [B.indexSet_toSet hsum] using hfin

/-- Every degenerate basic cylinder satisfies `IsDegenerate J` when
$\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsDegenerateBasicCylinder.isDegenerate (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsDegenerateBasicCylinder J) : IsDegenerate J := by
  intro heq
  have hne := hJ.indexSet_compl_nonempty hsum
  simp [heq] at hne

/-- The complement of the index set of a basic cylinder is finite when
$\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsBasicCylinder.indexSet_compl_finite (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsBasicCylinder J) : (indexSet J)ᶜ.Finite := by
  obtain ⟨B, hfin, rfl⟩ := hJ
  simpa [B.indexSet_toSet hsum] using hfin

/-- The complement of the index set of a basic interval is infinite when
$\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsBasicInterval.indexSet_compl_infinite (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsBasicInterval J) : (indexSet J)ᶜ.Infinite := by
  obtain ⟨B, hinf, rfl⟩ := hJ
  simpa [B.indexSet_toSet hsum] using hinf

/-- The complement of the index set of a basic interval is nonempty when
$\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsBasicInterval.indexSet_compl_nonempty (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsBasicInterval J) : (indexSet J)ᶜ.Nonempty :=
  (hJ.indexSet_compl_infinite hsum).nonempty

/-- Every basic interval satisfies `IsDegenerate J` when $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsBasicInterval.isDegenerate (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsBasicInterval J) : IsDegenerate J := by
  intro heq
  have hne := hJ.indexSet_compl_nonempty hsum
  simp [heq] at hne

/-- An `IsTranslatedBasic` set is a translated basic cylinder iff `(indexSet J)ᶜ` is finite,
when $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsTranslatedBasic.exists_cylinder_iff_indexSet_compl_finite
    (hsum : Summable fun i ↦ a i ^ 2) {J : Set (MaSpace a ha)} (hJ : IsTranslatedBasic J) :
    (∃ J₀ c, IsBasicCylinder J₀ ∧ J = translation c '' J₀) ↔ (indexSet J)ᶜ.Finite := by
  constructor
  · rintro ⟨J₀, c, hcyl, rfl⟩
    rw [indexSet_translation_image]
    exact hcyl.indexSet_compl_finite hsum
  · intro hfin
    obtain ⟨B, c, rfl⟩ := hJ
    rw [indexSet_translation_image, B.indexSet_toSet hsum, compl_compl] at hfin
    exact ⟨B.toSet, c, ⟨B, hfin, rfl⟩, rfl⟩

/-- An `IsTranslatedBasic` set is a translated basic interval iff `(indexSet J)ᶜ` is infinite,
when $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsTranslatedBasic.exists_interval_iff_indexSet_compl_infinite
    (hsum : Summable fun i ↦ a i ^ 2) {J : Set (MaSpace a ha)} (hJ : IsTranslatedBasic J) :
    (∃ J₀ c, IsBasicInterval J₀ ∧ J = translation c '' J₀) ↔ (indexSet J)ᶜ.Infinite := by
  constructor
  · rintro ⟨J₀, c, hint, rfl⟩
    rw [indexSet_translation_image]
    exact hint.indexSet_compl_infinite hsum
  · intro hinf
    obtain ⟨B, c, rfl⟩ := hJ
    rw [indexSet_translation_image, B.indexSet_toSet hsum, compl_compl] at hinf
    exact ⟨B.toSet, c, ⟨B, hinf, rfl⟩, rfl⟩

/-- An `IsTranslatedBasic` set is a translated degenerate basic cylinder or translated basic
interval iff `(indexSet J)ᶜ` is nonempty, when $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsTranslatedBasic.indexSet_compl_nonempty_iff (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsTranslatedBasic J) :
    (∃ J₀ c, (IsDegenerateBasicCylinder J₀ ∨ IsBasicInterval J₀) ∧ J = translation c '' J₀) ↔
      (indexSet J)ᶜ.Nonempty := by
  constructor
  · rintro ⟨J₀, c, hdeg | hint, rfl⟩
    · rw [indexSet_translation_image]
      exact hdeg.indexSet_compl_nonempty hsum
    · rw [indexSet_translation_image]
      exact hint.indexSet_compl_nonempty hsum
  · intro hne
    obtain ⟨B, c, rfl⟩ := hJ
    rw [indexSet_translation_image, B.indexSet_toSet hsum, compl_compl] at hne
    rcases B.Λ₄.finite_or_infinite with hfin | hinf
    · exact ⟨B.toSet, c, Or.inl ⟨B, hne, hfin, rfl⟩, rfl⟩
    · exact ⟨B.toSet, c, Or.inr ⟨B, hinf, rfl⟩, rfl⟩

/-- An `IsTranslatedBasic` set that is not a translated non-degenerate basic cylinder has
nonempty `(indexSet J)ᶜ` whenever $\sum_{i=0}^\infty a_i^2 < \infty$. -/
theorem IsTranslatedBasic.indexSet_compl_nonempty (hsum : Summable fun i ↦ a i ^ 2)
    {J : Set (MaSpace a ha)} (hJ : IsTranslatedBasic J)
    (hnot : ¬ ∃ J₀ c, IsNonDegenerateBasicCylinder J₀ ∧ J = translation c '' J₀) :
    (indexSet J)ᶜ.Nonempty := by
  obtain ⟨B, c, rfl⟩ := hJ
  have hne : B.Λ₄.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    exact hnot ⟨B.toSet, c, ⟨B, h0, rfl⟩, rfl⟩
  simpa [indexSet_translation_image, B.indexSet_toSet hsum] using hne

end BasicIntervals

/-! ### Section 2: Generalized linear spans of translated basic cylinders and intervals -/

section TranslatedBasicGenSpan

private lemma setOf_forall_coord_eq_eq_series (S : Set ℕ) (p : MaSpace a ha) :
    {u : MaSpace a ha | ∀ i, i ∉ S → u i = p i} =
      {u : MaSpace a ha | ∃ α : ℕ → ℝ,
        HasSum (fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _)
          (α i • basisVec a ha i) 0) (u - p)} := by
  classical
  ext u
  constructor
  · intro hu
    refine ⟨fun i ↦ u i - p i, ?_⟩
    refine (hasSum_basisVec (u - p)).congr_fun fun i ↦ ?_
    by_cases hi : i ∈ S
    · simp [hi, WeightedLp.sub_apply]
    · simp [hi, WeightedLp.sub_apply, hu i hi]
  · rintro ⟨α, hsum⟩ i hi
    have hcont : Continuous
        (WeightedLp.evalCLM ℝ (p := (2 : ℝ≥0∞)) (w := a) (hw := ha) (X := ℝ) i) :=
      (WeightedLp.evalCLM ℝ (p := (2 : ℝ≥0∞)) (w := a) (hw := ha) (X := ℝ) i).continuous
    have hcoord := hsum.map
      (WeightedLp.evalCLM ℝ (p := (2 : ℝ≥0∞)) (w := a) (hw := ha) (X := ℝ) i) hcont
    have hzero : (fun j : ℕ ↦
        (WeightedLp.evalCLM ℝ (p := (2 : ℝ≥0∞)) (w := a) (hw := ha) (X := ℝ) i)
          (@ite _ (j ∈ S) (Classical.propDecidable _) (α j • basisVec a ha j) 0)) =
        fun _ ↦ (0 : ℝ) := by
      ext j
      rw [WeightedLp.evalCLM_apply]
      split_ifs with hj
      · have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
        simp [WeightedLp.smul_apply, basisVec_apply, hij]
      · simp [WeightedLp.zero_apply]
    dsimp only [Function.comp_def] at hcoord
    rw [hzero, WeightedLp.evalCLM_apply, WeightedLp.sub_apply] at hcoord
    exact sub_eq_zero.mp (hcoord.unique hasSum_zero)

private lemma isClosed_setOf_forall_coord_eq (S : Set ℕ) (p : MaSpace a ha) :
    IsClosed {u : MaSpace a ha | ∀ i, i ∉ S → u i = p i} := by
  have hpre : {u : MaSpace a ha | ∀ i, i ∉ S → u i = p i} =
      (fun u : MaSpace a ha ↦ u - p) ⁻¹'
        (WeightedLp.supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) ℝ S :
          Set (MaSpace a ha)) := by
    ext u
    simp only [mem_preimage, SetLike.mem_coe, WeightedLp.mem_supportSubmodule_iff,
      WeightedLp.sub_apply, sub_eq_zero, mem_ofPred_eq]
  rw [hpre]
  exact (WeightedLp.isClosed_supportSubmodule (p := 2) (w := a) (hw := ha) (X := ℝ) S).preimage
    (continuous_id.sub continuous_const)

/-- Coordinate characterization of $\mathrm{GS}(J, p)$ for any translated basic cylinder or
basic interval $J$ with $p \in J$. -/
theorem genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) :
    genSpan J p = {u : MaSpace a ha | ∀ i, i ∉ indexSet J → u i = p i} := by
  classical
  ext u
  constructor
  · intro hu i hi
    exact (notMem_indexSet_iff_forall_coord_eq_of_isCoordProd hJ.isCoordProd hp i).mp hi u hu
  · intro hu
    choose β hβ_spec using fun i (hi : i ∈ indexSet J) ↦ hJ.exists_add_smul_basisVec_mem hp hi
    let uSeq : ℕ → MaSpace a ha := fun j ↦
      if hj : j ∈ indexSet J then p + β j hj • basisVec a ha j else p
    let γ : ℕ → ℝ := fun j ↦
      if hj : j ∈ indexSet J then (u j - p j) / β j hj else 0
    have huSeq_mem : ∀ j, uSeq j ∈ J := by
      intro j
      dsimp only [uSeq]
      split_ifs with hj
      · exact (hβ_spec j hj).2
      · exact hp
    have hterm : ∀ j, γ j • (uSeq j - p) = (u - p) j • basisVec a ha j := by
      intro j
      dsimp only [uSeq, γ]
      split_ifs with hj
      · have hne : β j hj ≠ 0 := (hβ_spec j hj).1
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hne, WeightedLp.sub_apply]
      · simp [WeightedLp.sub_apply, hu j hj]
    have hlim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, γ j • (uSeq j - p))
        atTop (nhds (u - p)) := by
      have hhas : HasSum (fun j ↦ γ j • (uSeq j - p)) (u - p) :=
        (hasSum_basisVec (u - p)).congr_fun fun j ↦ hterm j
      exact hhas.tendsto_sum_nat
    rw [mem_genSpan_iff]
    refine ⟨0, fun _ j ↦ uSeq j, fun _ j ↦ γ j, fun _ j ↦ huSeq_mem j, ?_⟩
    simpa [Fin.sum_univ_one] using hlim

/-- Exact series characterization of $\mathrm{GS}(J, p)$ for any translated basic cylinder or
basic interval $J$ with $p \in J$. -/
theorem genSpan_eq_series_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) :
    genSpan J p =
      {u : MaSpace a ha | ∃ α : ℕ → ℝ,
        HasSum (fun i ↦ @ite _ (i ∈ indexSet J) (Classical.propDecidable _)
          (α i • basisVec a ha i) 0) (u - p)} := by
  rw [genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic hJ hp]
  exact setOf_forall_coord_eq_eq_series (indexSet J) p

/-- $\mathrm{GS}(J, p)$ is closed in $M_a$ for any translated basic cylinder or basic interval $J$
with $p \in J$. -/
theorem isClosed_genSpan_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) :
    IsClosed (genSpan J p) := by
  rw [genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic hJ hp]
  exact isClosed_setOf_forall_coord_eq (indexSet J) p

/-- Stabilization at order $1$: $\mathrm{GS}^2(J, p) = \mathrm{GS}(J, p)$ for any translated
basic cylinder or basic interval $J$ with $p \in J$. -/
theorem genSpanTwo_eq_genSpan_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) :
    genSpanTwo J p = genSpan J p := by
  rw [genSpanTwo_eq_closure hp, (isClosed_genSpan_of_isTranslatedBasic hJ hp).closure_eq]

/-- Index-set invariance $\Lambda(\mathrm{GS}(J, p)) = \Lambda(J)$ for any translated basic
cylinder or basic interval $J$ with $p \in J$. -/
theorem indexSet_genSpan_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) :
    indexSet (genSpan J p) = indexSet J := by
  refine Set.Subset.antisymm ?_ (indexSet_mono (subset_genSpan hp))
  intro i hi
  by_contra hi_not
  rw [mem_indexSet_iff] at hi
  obtain ⟨x, hx, α, hα, hx'⟩ := hi
  have h1 : x i = p i :=
    (genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic hJ hp ▸ hx) i hi_not
  have h2 : (x + α • basisVec a ha i) i = p i :=
    (genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic hJ hp ▸ hx') i hi_not
  simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true,
    smul_eq_mul, mul_one] at h2
  have : α = 0 := by linarith
  exact hα this

/-- Index-set invariance $\Lambda(\mathrm{GS}^2(J, p)) = \Lambda(J)$ for any translated basic
cylinder or basic interval $J$ with $p \in J$. -/
theorem indexSet_genSpanTwo_of_isTranslatedBasic {J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p : MaSpace a ha} (hp : p ∈ J) :
    indexSet (genSpanTwo J p) = indexSet J := by
  rw [genSpanTwo_eq_genSpan_of_isTranslatedBasic hJ hp,
    indexSet_genSpan_of_isTranslatedBasic hJ hp]

end TranslatedBasicGenSpan

/-! ### Section 3: Series representation of $\mathrm{GS}^2(E, p)$ and sharpness -/

section GenSpanTwoSeries

/-- Unconditional $(\supseteq)$ coordinate characterization of $\mathrm{GS}^2(E, p)$ assuming only
$p \in E$. -/
theorem forall_coord_eq_subset_genSpanTwo {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) :
    {u : MaSpace a ha | ∀ i, i ∉ indexSet (genSpanTwo E p) → u i = p i} ⊆ genSpanTwo E p := by
  intro u hu
  let xSeq : ℕ → MaSpace a ha :=
    fun N ↦ p + ∑ i ∈ Finset.range N, (u i - p i) • basisVec a ha i
  have hxSeq_mem : ∀ N : ℕ, xSeq N ∈ genSpanTwo E p := by
    intro N
    dsimp only [xSeq]
    rw [← mem_genSpanTwoSubmodule_iff E p hp]
    refine (genSpanTwoSubmodule E p hp).sum_mem fun i _ ↦ ?_
    by_cases hi : i ∈ indexSet (genSpanTwo E p)
    · rw [mem_genSpanTwoSubmodule_iff]
      exact add_smul_basisVec_mem_genSpanTwo_of_mem_genSpanTwo hp hi (mem_genSpanTwo_self hp)
        (u i - p i)
    · have hzero : u i - p i = 0 := sub_eq_zero.mpr (hu i hi)
      rw [hzero, zero_smul]
      exact (genSpanTwoSubmodule E p hp).zero_mem
  have hxSeq_lim : Tendsto xSeq atTop (nhds u) := by
    have hhas : HasSum (fun i : ℕ ↦ (u i - p i) • basisVec a ha i) (u - p) :=
      (hasSum_basisVec (u - p)).congr_fun fun i ↦ by simp [WeightedLp.sub_apply]
    have hsum_lim := hhas.tendsto_sum_nat.const_add p
    have hEq : p + (u - p) = u := by abel
    rwa [hEq] at hsum_lim
  exact (isClosed_genSpanTwo hp).mem_of_tendsto hxSeq_lim (Eventually.of_forall hxSeq_mem)

/-- Unconditional $(\supseteq)$ series inclusion for $\mathrm{GS}^2(E, p)$ assuming only
$p \in E$. -/
theorem series_subset_genSpanTwo {E : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E) :
    {u : MaSpace a ha | ∃ α : ℕ → ℝ,
      HasSum (fun i ↦ @ite _ (i ∈ indexSet (genSpanTwo E p)) (Classical.propDecidable _)
        (α i • basisVec a ha i) 0) (u - p)} ⊆
      genSpanTwo E p := by
  rw [← setOf_forall_coord_eq_eq_series (indexSet (genSpanTwo E p)) p]
  exact forall_coord_eq_subset_genSpanTwo hp

/-- Exact coordinate description of $\mathrm{GS}^2(E, p)$ under `IsCoordProd (genSpanTwo E p)`.
-/
theorem genSpanTwo_eq_forall_coord_of_isCoordProd {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) (hCoord : IsCoordProd (genSpanTwo E p)) :
    genSpanTwo E p = {u : MaSpace a ha | ∀ i, i ∉ indexSet (genSpanTwo E p) → u i = p i} := by
  refine Set.Subset.antisymm (fun u hu i hi ↦ ?_) (forall_coord_eq_subset_genSpanTwo hp)
  by_contra hne
  have hmem : p + (u i - p i) • basisVec a ha i ∈ genSpanTwo E p :=
    hCoord p (mem_genSpanTwo_self hp) u hu i
  exact hi ((mem_indexSet_iff _ _).mpr ⟨p, mem_genSpanTwo_self hp, u i - p i,
    sub_ne_zero.mpr hne, hmem⟩)

/-- Exact series description of $\mathrm{GS}^2(E, p)$ under `IsCoordProd (genSpanTwo E p)`. -/
theorem genSpanTwo_eq_series_of_isCoordProd {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) (hCoord : IsCoordProd (genSpanTwo E p)) :
    genSpanTwo E p =
      {u : MaSpace a ha | ∃ α : ℕ → ℝ,
        HasSum (fun i ↦ @ite _ (i ∈ indexSet (genSpanTwo E p)) (Classical.propDecidable _)
          (α i • basisVec a ha i) 0) (u - p)} :=
  (genSpanTwo_eq_forall_coord_of_isCoordProd hp hCoord).trans
    (setOf_forall_coord_eq_eq_series (indexSet (genSpanTwo E p)) p)

/-- The two-point diagonal set $\{0, e_0 + e_1\}$ in $M_a$ used to demonstrate sharpness of
coordinate-product closure in the series representation of $\mathrm{GS}^2(E, p)$. -/
def diagTwoPointSet (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) : Set (MaSpace a ha) :=
  {0, basisVec a ha 0 + basisVec a ha 1}

/-- Membership of `0` in `diagTwoPointSet a ha`. -/
theorem zero_mem_diagTwoPointSet : (0 : MaSpace a ha) ∈ diagTwoPointSet a ha :=
  Set.mem_insert _ _

/-- Boundedness of `diagTwoPointSet a ha`. -/
theorem isBounded_diagTwoPointSet : Bornology.IsBounded (diagTwoPointSet a ha) :=
  ((Set.finite_singleton _).insert _).isBounded

/-- Nontriviality of `diagTwoPointSet a ha`. -/
theorem nontrivial_diagTwoPointSet : (diagTwoPointSet a ha).Nontrivial := by
  refine ⟨0, zero_mem_diagTwoPointSet, basisVec a ha 0 + basisVec a ha 1,
    Set.mem_insert_of_mem _ rfl, ?_⟩
  intro heq
  have h0 := congrArg (fun x : MaSpace a ha ↦ x 0) heq
  simp [WeightedLp.zero_apply, WeightedLp.add_apply, basisVec_apply] at h0

private lemma diagTwoPointSet_genSpanTwo_subset :
    genSpanTwo (diagTwoPointSet a ha) 0 ⊆
      {u : MaSpace a ha | u 0 = u 1 ∧ ∀ k, 2 ≤ k → u k = 0} := by
  let K : Set (MaSpace a ha) := {u : MaSpace a ha | u 0 = u 1 ∧ ∀ k, 2 ≤ k → u k = 0}
  have hK_closed : IsClosed K := by
    have hEq : K = (fun u : MaSpace a ha ↦ u 0 - u 1) ⁻¹' {0} ∩
        ⋂ k : ℕ, ⋂ (_ : 2 ≤ k), (fun u : MaSpace a ha ↦ u k) ⁻¹' {0} := by
      ext u
      simp only [K, mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero,
        mem_iInter, mem_ofPred_eq]
    rw [hEq]
    have heval : ∀ k : ℕ, Continuous (fun u : MaSpace a ha ↦ u k) := fun k ↦
      (continuous_apply k).comp continuous_coe_maSpace
    exact (isClosed_singleton.preimage ((heval 0).sub (heval 1))).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage (heval k))
  have hE_sub_K : diagTwoPointSet a ha ⊆ K := by
    rintro x (rfl | rfl)
    · exact ⟨rfl, fun _ _ ↦ rfl⟩
    · refine ⟨by simp [WeightedLp.add_apply, basisVec_apply], fun k hk ↦ ?_⟩
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      simp [WeightedLp.add_apply, basisVec_apply, h0, h1]
  have hGS_sub_K : genSpan (diagTwoPointSet a ha) 0 ⊆ K := by
    intro u hu
    rw [mem_genSpan_iff] at hu
    obtain ⟨m, xRep, α, hxRep, hlim⟩ := hu
    have hseq : ∀ N : ℕ,
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - 0)) ∈ K := by
      intro N
      have hadd : ∀ x y : MaSpace a ha, x ∈ K → y ∈ K → x + y ∈ K := by
        intro x y hx hy
        refine ⟨?_, fun k hk ↦ ?_⟩
        · simp [WeightedLp.add_apply, hx.1, hy.1]
        · simp [WeightedLp.add_apply, hx.2 k hk, hy.2 k hk]
      have hsmul : ∀ (c : ℝ) (x : MaSpace a ha), x ∈ K → c • x ∈ K := by
        intro c x hx
        refine ⟨?_, fun k hk ↦ ?_⟩
        · simp [WeightedLp.smul_apply, hx.1]
        · simp [WeightedLp.smul_apply, hx.2 k hk]
      have h0 : (0 : MaSpace a ha) ∈ K := ⟨rfl, fun _ _ ↦ rfl⟩
      have hsum : ∀ {κ : Type} (s : Finset κ) (F : κ → MaSpace a ha),
          (∀ k ∈ s, F k ∈ K) → (∑ k ∈ s, F k) ∈ K := by
        intro κ s F hF
        classical
        induction s using Finset.induction_on with
        | empty => simpa using h0
        | @insert k s hks ih =>
          rw [Finset.sum_insert hks]
          exact hadd _ _ (hF k (Finset.mem_insert_self k s))
            (ih fun y hy ↦ hF y (Finset.mem_insert_of_mem hy))
      refine hsum Finset.univ _ fun i _ ↦ hsum (Finset.range N) _ fun j _ ↦ ?_
      have hxi : xRep i j ∈ K := hE_sub_K (hxRep i j)
      simpa using hsmul (α i j) (xRep i j) hxi
    have hlim' : Tendsto
        (fun N : ℕ ↦ ∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - 0))
        atTop (nhds u) := by
      simpa using hlim
    exact hK_closed.mem_of_tendsto hlim' (Eventually.of_forall hseq)
  rw [genSpanTwo_eq_closure zero_mem_diagTwoPointSet]
  exact closure_minimal hGS_sub_K hK_closed

/-- The second-order span of `diagTwoPointSet a ha` has empty index set. -/
theorem indexSet_genSpanTwo_diagTwoPointSet :
    indexSet (genSpanTwo (diagTwoPointSet a ha) 0) = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hi
  rw [mem_indexSet_iff] at hi
  obtain ⟨x, hx, α, hα, hx'⟩ := hi
  have hxK := diagTwoPointSet_genSpanTwo_subset hx
  have hx'K := diagTwoPointSet_genSpanTwo_subset hx'
  rcases Nat.lt_trichotomy i 1 with hi0 | hi1 | hi2
  · have hi_eq : i = 0 := by omega
    subst hi_eq
    have h01 := hx'K.1
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true,
      smul_eq_mul, mul_one, show (1 : ℕ) ≠ 0 by decide, ite_false, mul_zero, add_zero] at h01
    have : α = 0 := by linarith [hxK.1]
    exact hα this
  · subst hi1
    have h01 := hx'K.1
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true,
      smul_eq_mul, mul_one, show (0 : ℕ) ≠ 1 by decide, ite_false, mul_zero, add_zero] at h01
    have : α = 0 := by linarith [hxK.1]
    exact hα this
  · have hik : 2 ≤ i := by omega
    have hkk := hx'K.2 i hik
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, ite_true,
      smul_eq_mul, mul_one] at hkk
    have : α = 0 := by linarith [hxK.2 i hik]
    exact hα this

/-- Sharpness witness: on `diagTwoPointSet a ha` (which is bounded, nontrivial, and contains `0`),
the series inclusion $(\subseteq)$ fails and `IsCoordProd (genSpanTwo (diagTwoPointSet a ha) 0)`
fails. -/
theorem not_genSpanTwo_subset_series_diagTwoPointSet :
    ¬ genSpanTwo (diagTwoPointSet a ha) 0 ⊆
        {u : MaSpace a ha | ∃ α : ℕ → ℝ,
          HasSum (fun i ↦ @ite _ (i ∈ indexSet (genSpanTwo (diagTwoPointSet a ha) 0))
            (Classical.propDecidable _) (α i • basisVec a ha i) 0) (u - 0)} ∧
      ¬ IsCoordProd (genSpanTwo (diagTwoPointSet a ha) 0) := by
  have hnot_sub : ¬ genSpanTwo (diagTwoPointSet a ha) 0 ⊆
      {u : MaSpace a ha | ∃ α : ℕ → ℝ,
        HasSum (fun i ↦ @ite _ (i ∈ indexSet (genSpanTwo (diagTwoPointSet a ha) 0))
          (Classical.propDecidable _) (α i • basisVec a ha i) 0) (u - 0)} := by
    intro hsub
    have hx₀ : basisVec a ha 0 + basisVec a ha 1 ∈ genSpanTwo (diagTwoPointSet a ha) 0 :=
      subset_genSpanTwo zero_mem_diagTwoPointSet (Set.mem_insert_of_mem _ rfl)
    obtain ⟨α, hhas⟩ := hsub hx₀
    rw [indexSet_genSpanTwo_diagTwoPointSet] at hhas
    have hzero : (fun i : ℕ ↦ @ite _ (i ∈ (∅ : Set ℕ)) (Classical.propDecidable _)
        (α i • basisVec a ha i) 0) = fun _ ↦ 0 := by
      ext i; simp
    rw [hzero, sub_zero] at hhas
    have heq : basisVec a ha 0 + basisVec a ha 1 = 0 := hhas.unique hasSum_zero
    have h0 := congrArg (fun z : MaSpace a ha ↦ z 0) heq
    simp [WeightedLp.add_apply, WeightedLp.zero_apply, basisVec_apply] at h0
  refine ⟨hnot_sub, fun hCoord ↦ hnot_sub ?_⟩
  exact (genSpanTwo_eq_series_of_isCoordProd zero_mem_diagTwoPointSet hCoord).subset

end GenSpanTwoSeries

/-! ### Section 4: Inclusion of translated basic sets and non-degeneracy -/

section InclusionAndNonDegeneracy

/-- For any translated basic cylinder or basic interval $J$ with $p' \in J \cap E$ and
$\Lambda(J) \subseteq \Lambda(\mathrm{GS}^2(E, p))$, one has
$J \subseteq \mathrm{GS}(J, p') \subseteq \mathrm{GS}^2(E, p)$. -/
theorem subset_genSpan_subset_genSpanTwo_of_isTranslatedBasic {E J : Set (MaSpace a ha)}
    (hJ : IsTranslatedBasic J) {p p' : MaSpace a ha} (hp : p ∈ E) (hp'J : p' ∈ J)
    (hp'E : p' ∈ E) (hidx : indexSet J ⊆ indexSet (genSpanTwo E p)) :
    J ⊆ genSpan J p' ∧ genSpan J p' ⊆ genSpanTwo E p := by
  refine ⟨subset_genSpan hp'J, fun x hx ↦ ?_⟩
  have hcoord : ∀ i, i ∉ indexSet J → x i = p' i := by
    rw [genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic hJ hp'J] at hx
    exact hx
  let S := genSpanTwoShiftSubmodule E p p' hp (subset_genSpanTwo hp hp'E)
  let xSeq : ℕ → MaSpace a ha :=
    fun N ↦ p' + ∑ i ∈ Finset.range N, (x i - p' i) • basisVec a ha i
  have hxSeq_mem : ∀ N : ℕ, xSeq N ∈ genSpanTwo E p := by
    intro N
    dsimp only [xSeq]
    rw [← mem_genSpanTwoShiftSubmodule_iff E p p' hp (subset_genSpanTwo hp hp'E)]
    refine S.sum_mem fun i _ ↦ ?_
    by_cases hi : i ∈ indexSet J
    · rw [mem_genSpanTwoShiftSubmodule_iff]
      exact add_smul_basisVec_mem_genSpanTwo hp (hidx hi) (subset_genSpan hp hp'E) (x i - p' i)
    · have hzero : x i - p' i = 0 := sub_eq_zero.mpr (hcoord i hi)
      rw [hzero, zero_smul]
      exact S.zero_mem
  have hxSeq_lim : Tendsto xSeq atTop (nhds x) := by
    have hhas : HasSum (fun i : ℕ ↦ (x i - p' i) • basisVec a ha i) (x - p') :=
      (hasSum_basisVec (x - p')).congr_fun fun i ↦ by simp [WeightedLp.sub_apply]
    have hsum_lim := hhas.tendsto_sum_nat.const_add p'
    have hEq : p' + (x - p') = x := by abel
    rwa [hEq] at hsum_lim
  exact (isClosed_genSpanTwo hp).mem_of_tendsto hxSeq_lim (Eventually.of_forall hxSeq_mem)

/-- $\Lambda(\mathrm{GS}^2(E, p)) = \mathbb{N}$ if and only if $\mathrm{GS}^2(E, p) = M_a$. -/
theorem indexSet_genSpanTwo_eq_univ_iff {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) :
    indexSet (genSpanTwo E p) = Set.univ ↔ genSpanTwo E p = Set.univ := by
  constructor
  · intro hidx
    refine Set.eq_univ_iff_forall.mpr fun u ↦ ?_
    exact forall_coord_eq_subset_genSpanTwo hp (fun i hi ↦ by simp [hidx] at hi)
  · intro huniv
    refine Set.eq_univ_iff_forall.mpr fun i ↦ ?_
    rw [mem_indexSet_iff]
    refine ⟨0, ?_, 1, one_ne_zero, ?_⟩ <;> simp [huniv]

/-- `IsNonDegenerate (genSpanTwo E p)` if and only if `genSpanTwo E p = Set.univ`. -/
theorem isNonDegenerate_genSpanTwo_iff_eq_univ {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) :
    IsNonDegenerate (genSpanTwo E p) ↔ genSpanTwo E p = Set.univ :=
  indexSet_genSpanTwo_eq_univ_iff hp

end InclusionAndNonDegeneracy

end Papers.arxiv_2112_13563
