module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Beining Zhou, Guoqiang Xiao,
   "On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array
   Configuration", arXiv:2108.10425 (v1), https://arxiv.org/abs/2108.10425. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Shared Definitions for Diophantine Sampling and Shifted Sparse Arrays

This module defines the shared mathematical objects for `arXiv:2108.10425v1` (*On the Foundation
of Sparse Sensing (Part II): Diophantine Sampling and Array Configuration* by Hanshen Xiao,
Beining Zhou, and Guoqiang Xiao): integer-grid and physical-unit (`d : ℝ`) array scaling, $2q$-th
symmetric difference sets, $m$-fold cross sums, shifted nested and shifted co-prime arrays, the
third-, fourth-, and sixth-order Diophantine/shifted array families, array layering, minimal
sensor spacing, and the multi-sinusoid complex signal model.

## Main declarations

- `scaleInt`, `scaleReal`: scaling integer sensor grids by an integer factor or physical half-
  wavelength spacing `d : ℝ`, with pointwise sum/difference/negation/symmetric-difference lemmas.
- `symDiffSet`, `injSymDiffSet`: the $2q$-th symmetric difference set (both with replacement,
  matching Kronecker-product co-arrays and layering, and with injective distinct-sensor indices).
- `crossSum`, `symCrossDiff`: $m$-fold cross sum $\mathbb{C}(\mathbb{S}_1, \dots, \mathbb{S}_m)$
  and symmetric cross-difference $(\mathbb{S}_1 - \mathbb{S}_2) \cup (\mathbb{S}_2 - \mathbb{S}_1)$.
- `shiftedNestedSubarray₁`, `shiftedNestedSubarray₂`, `shiftedNestedArray`,
  `shiftedCoprimeSubarray₁`, `shiftedCoprimeSubarray₂`, `shiftedCoprimeArray`,
  `coprimeProdSubarray₁`, `coprimeProdSubarray₂`: shifted nested and shifted co-prime subarrays.
- `thirdOrderSubarray₁`, `thirdOrderSubarray₂`, `thirdOrderSubarray₃`,
  `thirdOrderDiophantineArray`, `thirdOrderDiffSet`: third-order Diophantine array (``).
- `fourthOrderSubarray₁₁`, `fourthOrderSubarray₁₂`, `fourthOrderSubarray₂₁`,
  `fourthOrderSubarray₂₂`, `fourthOrderShiftedArray`, `fourthOrderMaxLag`: fourth-order shifted
  co-array construction.
- `sixthOrderSubarray₁₁`, `sixthOrderSubarray₁₂`, `sixthOrderSubarray₁₃`,
  `sixthOrderSubarray₂₁`, `sixthOrderSubarray₂₂`, `sixthOrderSubarray₂₃`,
  `sixthOrderShiftedArray`, `sixthOrderMaxLag`: sixth-order shifted co-array construction.
- `layerArray`, `HasMinSpacing`: layering transformation and minimal pairwise sensor separation.
- `complexSignal`, `autocorrelation`, `thirdOrderCorrelationSum`: complex waveform and third-order
  sample correlation average.

## Source correspondence

- `Coprime.tex` (`arXiv:2108.10425v1`):
  - Sec. 2.1–2.2 (`Coprime.tex:154-290`): `complexSignal`, `autocorrelation`,
    `thirdOrderCorrelationSum`.
  - Sec. 3.2 (`Coprime.tex:408-419`): `thirdOrderSubarray₁`, `thirdOrderSubarray₂`,
    `thirdOrderSubarray₃`, `thirdOrderDiophantineArray`, `thirdOrderDiffSet`, `HasMinSpacing`.
  - Sec. 4.2 (`Coprime.tex:465-476`): `symDiffSet`, `injSymDiffSet`, `crossSum`.
  - Sec. 5.1–5.3 (`Coprime.tex:495-601`): `shiftedNestedSubarray₁`, `shiftedNestedSubarray₂`,
    `shiftedNestedArray`, `shiftedCoprimeSubarray₁`, `shiftedCoprimeSubarray₂`,
    `shiftedCoprimeArray`, `coprimeProdSubarray₁`, `coprimeProdSubarray₂`, `symCrossDiff`.
  - Sec. 6.1 (`Coprime.tex:616-631`): `fourthOrderSubarray₁₁`–`₂₂`, `fourthOrderShiftedArray`,
    `fourthOrderMaxLag`.
  - Sec. 6.2 (`Coprime.tex:673-687`): `sixthOrderSubarray₁₁`–`₂₃`, `sixthOrderShiftedArray`,
    `sixthOrderMaxLag`.
  - Sec. 7 (`Coprime.tex:792`): `layerArray`.

## Source discrepancies

None in definitions; statement discrepancies in downstream sections are tracked in `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2108_10425

open scoped Pointwise

/-! ### Scaling integer grids to integer multiples or physical coordinates -/

/-- Scale an integer grid `S : Set ℤ` by an integer step `M : ℤ`. -/
def scaleInt (M : ℤ) (S : Set ℤ) : Set ℤ :=
  (fun z : ℤ ↦ M * z) '' S

theorem scaleInt_def (M : ℤ) (S : Set ℤ) :
    scaleInt M S = (fun z : ℤ ↦ M * z) '' S := by rfl

@[simp]
theorem mem_scaleInt_iff {M : ℤ} {S : Set ℤ} {x : ℤ} :
    x ∈ scaleInt M S ↔ ∃ z ∈ S, M * z = x := by
  rfl

theorem mul_mem_scaleInt {M : ℤ} {S : Set ℤ} {z : ℤ} (hz : z ∈ S) :
    M * z ∈ scaleInt M S :=
  ⟨z, hz, rfl⟩

@[simp]
theorem scaleInt_union (M : ℤ) (S₁ S₂ : Set ℤ) :
    scaleInt M (S₁ ∪ S₂) = scaleInt M S₁ ∪ scaleInt M S₂ := by
  simpa only [scaleInt_def] using Set.image_union _ S₁ S₂

@[simp]
theorem scaleInt_neg (M : ℤ) (S : Set ℤ) :
    scaleInt M (-S) = -scaleInt M S := by
  ext x
  simp only [mem_scaleInt_iff, Set.mem_neg]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-z, by simpa using hz, by ring⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨-z, by simpa using hz, by linear_combination -h⟩

@[simp]
theorem scaleInt_add (M : ℤ) (S₁ S₂ : Set ℤ) :
    scaleInt M (S₁ + S₂) = scaleInt M S₁ + scaleInt M S₂ := by
  ext x
  simp only [mem_scaleInt_iff, Set.mem_add]
  constructor
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨M * a, ⟨a, ha, rfl⟩, M * b, ⟨b, hb, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩

@[simp]
theorem scaleInt_sub (M : ℤ) (S₁ S₂ : Set ℤ) :
    scaleInt M (S₁ - S₂) = scaleInt M S₁ - scaleInt M S₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, scaleInt_add, scaleInt_neg]

/-- Scale an integer grid `S : Set ℤ` to physical positions `z * d` in `ℝ` with unit spacing `d`.
In DoA estimation (`Coprime.tex:387, 437`), `d = λ / 2`. -/
def scaleReal (d : ℝ) (S : Set ℤ) : Set ℝ :=
  (fun z : ℤ ↦ (z : ℝ) * d) '' S

theorem scaleReal_def (d : ℝ) (S : Set ℤ) :
    scaleReal d S = (fun z : ℤ ↦ (z : ℝ) * d) '' S := by rfl

@[simp]
theorem mem_scaleReal_iff {d : ℝ} {S : Set ℤ} {x : ℝ} :
    x ∈ scaleReal d S ↔ ∃ z ∈ S, (z : ℝ) * d = x := by
  rfl

theorem cast_mul_mem_scaleReal {d : ℝ} {S : Set ℤ} {z : ℤ} (hz : z ∈ S) :
    (z : ℝ) * d ∈ scaleReal d S :=
  ⟨z, hz, rfl⟩

theorem scaleReal_mono {d : ℝ} {S₁ S₂ : Set ℤ} (h : S₁ ⊆ S₂) :
    scaleReal d S₁ ⊆ scaleReal d S₂ := by
  simpa only [scaleReal_def] using Set.image_mono h

@[simp]
theorem scaleReal_union (d : ℝ) (S₁ S₂ : Set ℤ) :
    scaleReal d (S₁ ∪ S₂) = scaleReal d S₁ ∪ scaleReal d S₂ := by
  simpa only [scaleReal_def] using Set.image_union _ S₁ S₂

@[simp]
theorem scaleReal_neg (d : ℝ) (S : Set ℤ) :
    scaleReal d (-S) = -scaleReal d S := by
  ext x
  simp only [mem_scaleReal_iff, Set.mem_neg]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨-z, by simpa using hz, ?_⟩
    push_cast
    ring
  · rintro ⟨z, hz, h⟩
    refine ⟨-z, by simpa using hz, ?_⟩
    push_cast
    linear_combination -h

@[simp]
theorem scaleReal_add (d : ℝ) (S₁ S₂ : Set ℤ) :
    scaleReal d (S₁ + S₂) = scaleReal d S₁ + scaleReal d S₂ := by
  ext x
  simp only [mem_scaleReal_iff, Set.mem_add]
  constructor
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨(a : ℝ) * d, ⟨a, ha, rfl⟩, (b : ℝ) * d, ⟨b, hb, rfl⟩, ?_⟩
    push_cast
    ring
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    push_cast
    ring

@[simp]
theorem scaleReal_sub (d : ℝ) (S₁ S₂ : Set ℤ) :
    scaleReal d (S₁ - S₂) = scaleReal d S₁ - scaleReal d S₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, scaleReal_add, scaleReal_neg]

/-! ### Symmetric difference sets and cross sums -/

/-- The $2q$-th symmetric difference set $\mathbb{C}^{2q}(\mathbb{S})$ of an array `S`, allowing
repeated sensor selections (matching the $2q$-th order Kronecker steering entries and the
layering construction in `Coprime.tex:452-457, 797-805`). -/
def symDiffSet {α : Type*} [AddCommGroup α] (q : ℕ) (S : Set α) : Set α :=
  {x | ∃ a b : Fin q → α, (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ S) ∧ x = (∑ i, a i) - ∑ i, b i}

theorem symDiffSet_def {α : Type*} [AddCommGroup α] (q : ℕ) (S : Set α) :
    symDiffSet q S =
      {x | ∃ a b : Fin q → α, (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ S) ∧ x = (∑ i, a i) - ∑ i, b i} := by
  rfl

@[simp]
theorem mem_symDiffSet_iff {α : Type*} [AddCommGroup α] {q : ℕ} {S : Set α} {x : α} :
    x ∈ symDiffSet q S ↔
      ∃ a b : Fin q → α, (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ S) ∧ x = (∑ i, a i) - ∑ i, b i := by
  rfl

/-- Strict permutation variant of the $2q$-th symmetric difference set (`Coprime.tex:465-468`),
requiring the $2q$ chosen elements of `S` to be pairwise distinct. -/
def injSymDiffSet {α : Type*} [AddCommGroup α] (q : ℕ) (S : Set α) : Set α :=
  {x | ∃ f : Fin (q + q) → α, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    x = (∑ i : Fin q, f (Fin.castAdd q i)) - ∑ i : Fin q, f (Fin.natAdd q i)}

theorem injSymDiffSet_def {α : Type*} [AddCommGroup α] (q : ℕ) (S : Set α) :
    injSymDiffSet q S = {x | ∃ f : Fin (q + q) → α, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      x = (∑ i : Fin q, f (Fin.castAdd q i)) - ∑ i : Fin q, f (Fin.natAdd q i)} := by
  rfl

@[simp]
theorem mem_injSymDiffSet_iff {α : Type*} [AddCommGroup α] {q : ℕ} {S : Set α} {x : α} :
    x ∈ injSymDiffSet q S ↔ ∃ f : Fin (q + q) → α, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      x = (∑ i : Fin q, f (Fin.castAdd q i)) - ∑ i : Fin q, f (Fin.natAdd q i) := by
  rfl

theorem injSymDiffSet_subset_symDiffSet {α : Type*} [AddCommGroup α] (q : ℕ) (S : Set α) :
    injSymDiffSet q S ⊆ symDiffSet q S := by
  rintro x ⟨f, _, hf, rfl⟩
  exact ⟨fun i ↦ f (Fin.castAdd q i), fun i ↦ f (Fin.natAdd q i),
    fun i ↦ hf _, fun i ↦ hf _, rfl⟩

theorem scaleInt_symDiffSet (M : ℤ) (q : ℕ) (S : Set ℤ) :
    scaleInt M (symDiffSet q S) = symDiffSet q (scaleInt M S) := by
  ext x
  simp only [mem_scaleInt_iff, mem_symDiffSet_iff]
  constructor
  · rintro ⟨z, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    refine ⟨fun i ↦ M * a i, fun i ↦ M * b i, fun i ↦ ⟨a i, ha i, rfl⟩,
      fun i ↦ ⟨b i, hb i, rfl⟩, ?_⟩
    simp [Finset.mul_sum, mul_sub]
  · rintro ⟨a, b, ha, hb, rfl⟩
    choose a' ha' hMa using ha
    choose b' hb' hMb using hb
    refine ⟨(∑ i, a' i) - ∑ i, b' i, ⟨a', b', ha', hb', rfl⟩, ?_⟩
    simp [Finset.mul_sum, mul_sub, hMa, hMb]

theorem scaleReal_symDiffSet (d : ℝ) (q : ℕ) (S : Set ℤ) :
    scaleReal d (symDiffSet q S) = symDiffSet q (scaleReal d S) := by
  ext x
  simp only [mem_scaleReal_iff, mem_symDiffSet_iff]
  constructor
  · rintro ⟨z, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    refine ⟨fun i ↦ (a i : ℝ) * d, fun i ↦ (b i : ℝ) * d, fun i ↦ ⟨a i, ha i, rfl⟩,
      fun i ↦ ⟨b i, hb i, rfl⟩, ?_⟩
    push_cast
    simp [Finset.sum_mul, sub_mul]
  · rintro ⟨a, b, ha, hb, rfl⟩
    choose a' ha' hda using ha
    choose b' hb' hdb using hb
    refine ⟨(∑ i, a' i) - ∑ i, b' i, ⟨a', b', ha', hb', rfl⟩, ?_⟩
    push_cast
    simp [Finset.sum_mul, sub_mul, hda, hdb]

/-- The $m$-fold cross sum $\mathbb{C}(\mathbb{S}_1, \dots, \mathbb{S}_m)$ (`Coprime.tex:473`). -/
def crossSum {α : Type*} [AddCommMonoid α] {m : ℕ} (S : Fin m → Set α) : Set α :=
  {x | ∃ p : Fin m → α, (∀ i, p i ∈ S i) ∧ x = ∑ i, p i}

theorem crossSum_def {α : Type*} [AddCommMonoid α] {m : ℕ} (S : Fin m → Set α) :
    crossSum S = {x | ∃ p : Fin m → α, (∀ i, p i ∈ S i) ∧ x = ∑ i, p i} := by
  rfl

@[simp]
theorem mem_crossSum_iff {α : Type*} [AddCommMonoid α] {m : ℕ} {S : Fin m → Set α} {x : α} :
    x ∈ crossSum S ↔ ∃ p : Fin m → α, (∀ i, p i ∈ S i) ∧ x = ∑ i, p i := by
  rfl

/-- Symmetric cross-difference `(S₁ - S₂) ∪ (S₂ - S₁)` (i.e. `±(S₁ - S₂)`). -/
def symCrossDiff {α : Type*} [AddCommGroup α] (S₁ S₂ : Set α) : Set α :=
  (S₁ - S₂) ∪ (S₂ - S₁)

theorem symCrossDiff_def {α : Type*} [AddCommGroup α] (S₁ S₂ : Set α) :
    symCrossDiff S₁ S₂ = (S₁ - S₂) ∪ (S₂ - S₁) := by rfl

@[simp]
theorem mem_symCrossDiff_iff {α : Type*} [AddCommGroup α] {S₁ S₂ : Set α} {x : α} :
    x ∈ symCrossDiff S₁ S₂ ↔ x ∈ S₁ - S₂ ∨ x ∈ S₂ - S₁ := by
  rfl

@[simp]
theorem scaleReal_symCrossDiff (d : ℝ) (S₁ S₂ : Set ℤ) :
    scaleReal d (symCrossDiff S₁ S₂) = symCrossDiff (scaleReal d S₁) (scaleReal d S₂) := by
  rw [symCrossDiff_def, scaleReal_union, scaleReal_sub, scaleReal_sub, symCrossDiff_def]

/-! ### Shifted nested and shifted co-prime arrays (`Coprime.tex` Sec. 5) -/

/-- First subarray $\mathbb{S}_1 = \{n_1 N_2 + \delta_1 \mid 0 \le n_1 \le N_1\}$ of a shifted
nested array (`Coprime.tex:498`). -/
def shiftedNestedSubarray₁ (N₁ N₂ : ℕ) (δ₁ : ℤ) : Set ℤ :=
  {x | ∃ n₁ : ℕ, n₁ ≤ N₁ ∧ x = (n₁ : ℤ) * (N₂ : ℤ) + δ₁}

/-- Second subarray $\mathbb{S}_2 = \{n_2 + \delta_2 \mid 0 \le n_2 \le N_2\}$ of a shifted
nested array (`Coprime.tex:499`). -/
def shiftedNestedSubarray₂ (N₂ : ℕ) (δ₂ : ℤ) : Set ℤ :=
  {x | ∃ n₂ : ℕ, n₂ ≤ N₂ ∧ x = (n₂ : ℤ) + δ₂}

/-- Shifted nested array $\mathbb{S}_1 \cup \mathbb{S}_2$ (`Coprime.tex:495-502`). -/
def shiftedNestedArray (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) : Set ℤ :=
  shiftedNestedSubarray₁ N₁ N₂ δ₁ ∪ shiftedNestedSubarray₂ N₂ δ₂

theorem shiftedNestedArray_def (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    shiftedNestedArray N₁ N₂ δ₁ δ₂ =
      shiftedNestedSubarray₁ N₁ N₂ δ₁ ∪ shiftedNestedSubarray₂ N₂ δ₂ := by rfl

@[simp]
theorem mem_shiftedNestedSubarray₁_iff {N₁ N₂ : ℕ} {δ₁ x : ℤ} :
    x ∈ shiftedNestedSubarray₁ N₁ N₂ δ₁ ↔ ∃ n₁ : ℕ, n₁ ≤ N₁ ∧ x = (n₁ : ℤ) * (N₂ : ℤ) + δ₁ := by
  rfl

@[simp]
theorem mem_shiftedNestedSubarray₂_iff {N₂ : ℕ} {δ₂ x : ℤ} :
    x ∈ shiftedNestedSubarray₂ N₂ δ₂ ↔ ∃ n₂ : ℕ, n₂ ≤ N₂ ∧ x = (n₂ : ℤ) + δ₂ := by
  rfl

/-- First subarray $\mathbb{S}_1 = \{(n_1 + \delta_1) M_1 \mid 0 \le n_1 \le N_1\}$ of a shifted
co-prime array (`Coprime.tex:545`). -/
def shiftedCoprimeSubarray₁ (N₁ : ℕ) (M₁ δ₁ : ℤ) : Set ℤ :=
  {x | ∃ n₁ : ℕ, n₁ ≤ N₁ ∧ x = ((n₁ : ℤ) + δ₁) * M₁}

/-- Second subarray $\mathbb{S}_2 = \{(n_2 + \delta_2) M_2 \mid 0 \le n_2 \le N_2\}$ of a shifted
co-prime array (`Coprime.tex:546`). -/
def shiftedCoprimeSubarray₂ (N₂ : ℕ) (M₂ δ₂ : ℤ) : Set ℤ :=
  {x | ∃ n₂ : ℕ, n₂ ≤ N₂ ∧ x = ((n₂ : ℤ) + δ₂) * M₂}

/-- Shifted co-prime array $\mathbb{S}_1 \cup \mathbb{S}_2$ (`Coprime.tex:542-549`). -/
def shiftedCoprimeArray (N₁ N₂ : ℕ) (M₁ M₂ δ₁ δ₂ : ℤ) : Set ℤ :=
  shiftedCoprimeSubarray₁ N₁ M₁ δ₁ ∪ shiftedCoprimeSubarray₂ N₂ M₂ δ₂

theorem shiftedCoprimeArray_def (N₁ N₂ : ℕ) (M₁ M₂ δ₁ δ₂ : ℤ) :
    shiftedCoprimeArray N₁ N₂ M₁ M₂ δ₁ δ₂ =
      shiftedCoprimeSubarray₁ N₁ M₁ δ₁ ∪ shiftedCoprimeSubarray₂ N₂ M₂ δ₂ := by rfl

@[simp]
theorem mem_shiftedCoprimeSubarray₁_iff {N₁ : ℕ} {M₁ δ₁ x : ℤ} :
    x ∈ shiftedCoprimeSubarray₁ N₁ M₁ δ₁ ↔ ∃ n₁ : ℕ, n₁ ≤ N₁ ∧ x = ((n₁ : ℤ) + δ₁) * M₁ := by
  rfl

@[simp]
theorem mem_shiftedCoprimeSubarray₂_iff {N₂ : ℕ} {M₂ δ₂ x : ℤ} :
    x ∈ shiftedCoprimeSubarray₂ N₂ M₂ δ₂ ↔ ∃ n₂ : ℕ, n₂ ≤ N₂ ∧ x = ((n₂ : ℤ) + δ₂) * M₂ := by
  rfl

/-- First subarray $\mathbb{S}_1 = \{n_1 M_1 \mid 0 \le n_1 \le N_1\}$ in Lemma 10
(`Coprime.tex:596`, ``). -/
def coprimeProdSubarray₁ (N₁ : ℕ) (M₁ : ℤ) : Set ℤ :=
  {x | ∃ n₁ : ℕ, n₁ ≤ N₁ ∧ x = (n₁ : ℤ) * M₁}

/-- Second centered subarray $\mathbb{S}_2 = \{n_2 M_2 \mid \lfloor -M_1/2 \rfloor \le n_2 \le
\lfloor M_1/2 \rfloor\}$ in Lemma 10 (`Coprime.tex:597`). Note `-(M₁ / 2 : ℤ) - M₁ % 2` equals
`⌊-(M₁ : ℚ) / 2⌋` for `M₁ : ℕ`. -/
def coprimeProdSubarray₂ (M₁ : ℕ) (M₂ : ℤ) : Set ℤ :=
  {x | ∃ n₂ : ℤ, -((M₁ : ℤ) / 2) - (M₁ : ℤ) % 2 ≤ n₂ ∧ n₂ ≤ (M₁ : ℤ) / 2 ∧ x = n₂ * M₂}

@[simp]
theorem mem_coprimeProdSubarray₁_iff {N₁ : ℕ} {M₁ x : ℤ} :
    x ∈ coprimeProdSubarray₁ N₁ M₁ ↔ ∃ n₁ : ℕ, n₁ ≤ N₁ ∧ x = (n₁ : ℤ) * M₁ := by
  rfl

@[simp]
theorem mem_coprimeProdSubarray₂_iff {M₁ : ℕ} {M₂ x : ℤ} :
    x ∈ coprimeProdSubarray₂ M₁ M₂ ↔
      ∃ n₂ : ℤ, -((M₁ : ℤ) / 2) - (M₁ : ℤ) % 2 ≤ n₂ ∧ n₂ ≤ (M₁ : ℤ) / 2 ∧ x = n₂ * M₂ := by
  rfl

/-! ### Third-order Diophantine array (`Coprime.tex` Sec. 3.2) -/

/-- First sub-ULA `{m₁ * (p₃ * p₁) | 0 ≤ m₁ < 2 * p₂}` of the third-order array (`Coprime.tex:410`).
-/
def thirdOrderSubarray₁ (p₁ p₂ p₃ : ℕ) : Finset ℤ :=
  (Finset.range (2 * p₂)).image fun m₁ : ℕ ↦ (m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ))

/-- Second sub-ULA `{m₂ * (p₃ * p₂) | 0 ≤ m₂ < p₁}` of the third-order array (`Coprime.tex:410`).
-/
def thirdOrderSubarray₂ (p₁ p₂ p₃ : ℕ) : Finset ℤ :=
  (Finset.range p₁).image fun m₂ : ℕ ↦ (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ))

/-- Third sub-ULA `{m₃ * (p₁ * p₂) | 0 ≤ m₃ < p₃}` of the third-order array (`Coprime.tex:410`).
-/
def thirdOrderSubarray₃ (p₁ p₂ p₃ : ℕ) : Finset ℤ :=
  (Finset.range p₃).image fun m₃ : ℕ ↦ (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ))

/-- Combined third-order Diophantine array (`Coprime.tex:410`). -/
def thirdOrderDiophantineArray (p₁ p₂ p₃ : ℕ) : Finset ℤ :=
  thirdOrderSubarray₁ p₁ p₂ p₃ ∪ thirdOrderSubarray₂ p₁ p₂ p₃ ∪ thirdOrderSubarray₃ p₁ p₂ p₃

theorem thirdOrderDiophantineArray_def (p₁ p₂ p₃ : ℕ) :
    thirdOrderDiophantineArray p₁ p₂ p₃ =
      thirdOrderSubarray₁ p₁ p₂ p₃ ∪ thirdOrderSubarray₂ p₁ p₂ p₃ ∪
        thirdOrderSubarray₃ p₁ p₂ p₃ := by rfl

@[simp]
theorem mem_thirdOrderSubarray₁_iff {p₁ p₂ p₃ : ℕ} {x : ℤ} :
    x ∈ thirdOrderSubarray₁ p₁ p₂ p₃ ↔
      ∃ m₁ : ℕ, m₁ < 2 * p₂ ∧ (m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) = x := by
  simp [thirdOrderSubarray₁]

@[simp]
theorem mem_thirdOrderSubarray₂_iff {p₁ p₂ p₃ : ℕ} {x : ℤ} :
    x ∈ thirdOrderSubarray₂ p₁ p₂ p₃ ↔
      ∃ m₂ : ℕ, m₂ < p₁ ∧ (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ)) = x := by
  simp [thirdOrderSubarray₂]

@[simp]
theorem mem_thirdOrderSubarray₃_iff {p₁ p₂ p₃ : ℕ} {x : ℤ} :
    x ∈ thirdOrderSubarray₃ p₁ p₂ p₃ ↔
      ∃ m₃ : ℕ, m₃ < p₃ ∧ (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)) = x := by
  simp [thirdOrderSubarray₃]

/-- The triple difference set `{ ±(s₁ - s₂) ± s₃ | sᵢ ∈ thirdOrderSubarrayᵢ }` (`Coprime.tex:410`).
-/
def thirdOrderDiffSet (p₁ p₂ p₃ : ℕ) : Set ℤ :=
  {x | ∃ s₁ ∈ thirdOrderSubarray₁ p₁ p₂ p₃, ∃ s₂ ∈ thirdOrderSubarray₂ p₁ p₂ p₃,
    ∃ s₃ ∈ thirdOrderSubarray₃ p₁ p₂ p₃,
    ∃ ε₁ ε₂ : Bool,
      x = (if ε₁ then (1 : ℤ) else -1) * (s₁ - s₂) + (if ε₂ then (1 : ℤ) else -1) * s₃}

@[simp]
theorem mem_thirdOrderDiffSet_iff {p₁ p₂ p₃ : ℕ} {x : ℤ} :
    x ∈ thirdOrderDiffSet p₁ p₂ p₃ ↔
      ∃ s₁ ∈ thirdOrderSubarray₁ p₁ p₂ p₃, ∃ s₂ ∈ thirdOrderSubarray₂ p₁ p₂ p₃,
      ∃ s₃ ∈ thirdOrderSubarray₃ p₁ p₂ p₃,
      ∃ ε₁ ε₂ : Bool,
        x = (if ε₁ then (1 : ℤ) else -1) * (s₁ - s₂) +
          (if ε₂ then (1 : ℤ) else -1) * s₃ := by
  rfl

/-! ### Fourth-order and sixth-order shifted arrays (`Coprime.tex` Sec. 6) -/

/-- Subarray $\mathbb{M}_{11} = \{(n_1 N_2 + M_2) M_1 \mid 0 \le n_1 \le N_1\}$ (`Coprime.tex:618`).
-/
def fourthOrderSubarray₁₁ (N₁ N₂ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₁ (shiftedNestedSubarray₁ N₁ N₂ M₂)

/-- Subarray $\mathbb{M}_{12} = \{(n_2 + \lfloor M_2/2 \rfloor) M_1 \mid 0 \le n_2 \le N_2\}$
(`Coprime.tex:620`). -/
def fourthOrderSubarray₁₂ (N₂ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₁ (shiftedNestedSubarray₂ N₂ (M₂ / 2))

/-- Subarray $\mathbb{M}_{21} = \{(n_3 N_4 - \lfloor M_1/2 \rfloor) M_2 \mid 0 \le n_3 \le N_3\}$
(`Coprime.tex:622`). -/
def fourthOrderSubarray₂₁ (N₃ N₄ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₂ (shiftedNestedSubarray₁ N₃ N₄ (-(M₁ / 2)))

/-- Subarray $\mathbb{M}_{22} = \{(n_4 - \lfloor M_1/2 \rfloor) M_2 \mid 0 \le n_4 \le N_4\}$
(`Coprime.tex:624`). -/
def fourthOrderSubarray₂₂ (N₄ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₂ (shiftedNestedSubarray₂ N₄ (-(M₁ / 2)))

/-- Fourth-order shifted array $\mathbb{S} = \mathbb{M}_{11} \cup \mathbb{M}_{12} \cup
\mathbb{M}_{21} \cup \mathbb{M}_{22}$ (`Coprime.tex:616-624`). -/
def fourthOrderShiftedArray (N₁ N₂ N₃ N₄ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  fourthOrderSubarray₁₁ N₁ N₂ M₁ M₂ ∪ fourthOrderSubarray₁₂ N₂ M₁ M₂ ∪
    fourthOrderSubarray₂₁ N₃ N₄ M₁ M₂ ∪ fourthOrderSubarray₂₂ N₄ M₁ M₂

theorem fourthOrderSubarray₁₁_def (N₁ N₂ : ℕ) (M₁ M₂ : ℤ) :
    fourthOrderSubarray₁₁ N₁ N₂ M₁ M₂ = scaleInt M₁ (shiftedNestedSubarray₁ N₁ N₂ M₂) := by rfl

theorem fourthOrderSubarray₁₂_def (N₂ : ℕ) (M₁ M₂ : ℤ) :
    fourthOrderSubarray₁₂ N₂ M₁ M₂ = scaleInt M₁ (shiftedNestedSubarray₂ N₂ (M₂ / 2)) := by rfl

theorem fourthOrderSubarray₂₁_def (N₃ N₄ : ℕ) (M₁ M₂ : ℤ) :
    fourthOrderSubarray₂₁ N₃ N₄ M₁ M₂ =
      scaleInt M₂ (shiftedNestedSubarray₁ N₃ N₄ (-(M₁ / 2))) := by rfl

theorem fourthOrderSubarray₂₂_def (N₄ : ℕ) (M₁ M₂ : ℤ) :
    fourthOrderSubarray₂₂ N₄ M₁ M₂ = scaleInt M₂ (shiftedNestedSubarray₂ N₄ (-(M₁ / 2))) := by rfl

theorem fourthOrderShiftedArray_def (N₁ N₂ N₃ N₄ : ℕ) (M₁ M₂ : ℤ) :
    fourthOrderShiftedArray N₁ N₂ N₃ N₄ M₁ M₂ =
      fourthOrderSubarray₁₁ N₁ N₂ M₁ M₂ ∪ fourthOrderSubarray₁₂ N₂ M₁ M₂ ∪
        fourthOrderSubarray₂₁ N₃ N₄ M₁ M₂ ∪ fourthOrderSubarray₂₂ N₄ M₁ M₂ := by rfl

/-- Maximum consecutive lag $M_{\max}^4$ of the fourth-order shifted array (`Coprime.tex:629`). -/
def fourthOrderMaxLag (M₁ M₂ : ℤ) : ℤ :=
  if M₂ % 2 = 0 then (5 * M₁ * M₂) / 2 else (5 * M₁ * M₂) / 2 - M₂

theorem fourthOrderMaxLag_def (M₁ M₂ : ℤ) :
    fourthOrderMaxLag M₁ M₂ =
      if M₂ % 2 = 0 then (5 * M₁ * M₂) / 2 else (5 * M₁ * M₂) / 2 - M₂ := by
  rfl

/-- Subarray $\mathbb{M}_{11} = \{(n_1 N_2 N_3) M_1 \mid 0 \le n_1 \le N_1\}$ (`Coprime.tex:675`).
-/
def sixthOrderSubarray₁₁ (N₁ N₂ N₃ : ℕ) (M₁ : ℤ) : Set ℤ :=
  scaleInt M₁ (shiftedNestedSubarray₁ N₁ (N₂ * N₃) 0)

/-- Subarray $\mathbb{M}_{12} = \{(n_2 N_3 + M_2) M_1 \mid 0 \le n_2 \le N_2\}$ (`Coprime.tex:677`).
-/
def sixthOrderSubarray₁₂ (N₂ N₃ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₁ (shiftedNestedSubarray₁ N₂ N₃ M₂)

/-- Subarray $\mathbb{M}_{13} = \{(n_3 + \lfloor 3 M_2/2 \rfloor) M_1 \mid 0 \le n_3 \le N_3\}$
(`Coprime.tex:679`). -/
def sixthOrderSubarray₁₃ (N₃ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₁ (shiftedNestedSubarray₂ N₃ ((3 * M₂) / 2))

/-- Subarray $\mathbb{M}_{21} = \{(n_4 N_5 N_6 - \lfloor 5 M_1/2 \rfloor) M_2 \mid
0 \le n_4 \le N_4\}$ (`Coprime.tex:681`). -/
def sixthOrderSubarray₂₁ (N₄ N₅ N₆ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₂ (shiftedNestedSubarray₁ N₄ (N₅ * N₆) (-((5 * M₁) / 2)))

/-- Subarray $\mathbb{M}_{22} = \{(n_5 N_6 - \lfloor 7 M_1/2 \rfloor) M_2 \mid 0 \le n_5 \le N_5\}$
(`Coprime.tex:683`). -/
def sixthOrderSubarray₂₂ (N₅ N₆ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₂ (shiftedNestedSubarray₁ N₅ N₆ (-((7 * M₁) / 2)))

/-- Subarray $\mathbb{M}_{23} = \{(n_6 - 5 M_1) M_2 \mid 0 \le n_6 \le N_6\}$
(`Coprime.tex:685`). -/
def sixthOrderSubarray₂₃ (N₆ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  scaleInt M₂ (shiftedNestedSubarray₂ N₆ (-(5 * M₁)))

/-- Sixth-order shifted array (`Coprime.tex:673-685`). -/
def sixthOrderShiftedArray (N₁ N₂ N₃ N₄ N₅ N₆ : ℕ) (M₁ M₂ : ℤ) : Set ℤ :=
  sixthOrderSubarray₁₁ N₁ N₂ N₃ M₁ ∪ sixthOrderSubarray₁₂ N₂ N₃ M₁ M₂ ∪
    sixthOrderSubarray₁₃ N₃ M₁ M₂ ∪ sixthOrderSubarray₂₁ N₄ N₅ N₆ M₁ M₂ ∪
    sixthOrderSubarray₂₂ N₅ N₆ M₁ M₂ ∪ sixthOrderSubarray₂₃ N₆ M₁ M₂

theorem sixthOrderSubarray₁₁_def (N₁ N₂ N₃ : ℕ) (M₁ : ℤ) :
    sixthOrderSubarray₁₁ N₁ N₂ N₃ M₁ =
      scaleInt M₁ (shiftedNestedSubarray₁ N₁ (N₂ * N₃) 0) := by rfl

theorem sixthOrderSubarray₁₂_def (N₂ N₃ : ℕ) (M₁ M₂ : ℤ) :
    sixthOrderSubarray₁₂ N₂ N₃ M₁ M₂ =
      scaleInt M₁ (shiftedNestedSubarray₁ N₂ N₃ M₂) := by rfl

theorem sixthOrderSubarray₁₃_def (N₃ : ℕ) (M₁ M₂ : ℤ) :
    sixthOrderSubarray₁₃ N₃ M₁ M₂ =
      scaleInt M₁ (shiftedNestedSubarray₂ N₃ ((3 * M₂) / 2)) := by rfl

theorem sixthOrderSubarray₂₁_def (N₄ N₅ N₆ : ℕ) (M₁ M₂ : ℤ) :
    sixthOrderSubarray₂₁ N₄ N₅ N₆ M₁ M₂ =
      scaleInt M₂ (shiftedNestedSubarray₁ N₄ (N₅ * N₆) (-((5 * M₁) / 2))) := by rfl

theorem sixthOrderSubarray₂₂_def (N₅ N₆ : ℕ) (M₁ M₂ : ℤ) :
    sixthOrderSubarray₂₂ N₅ N₆ M₁ M₂ =
      scaleInt M₂ (shiftedNestedSubarray₁ N₅ N₆ (-((7 * M₁) / 2))) := by rfl

theorem sixthOrderSubarray₂₃_def (N₆ : ℕ) (M₁ M₂ : ℤ) :
    sixthOrderSubarray₂₃ N₆ M₁ M₂ =
      scaleInt M₂ (shiftedNestedSubarray₂ N₆ (-(5 * M₁))) := by rfl

theorem sixthOrderShiftedArray_def (N₁ N₂ N₃ N₄ N₅ N₆ : ℕ) (M₁ M₂ : ℤ) :
    sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ =
      sixthOrderSubarray₁₁ N₁ N₂ N₃ M₁ ∪ sixthOrderSubarray₁₂ N₂ N₃ M₁ M₂ ∪
        sixthOrderSubarray₁₃ N₃ M₁ M₂ ∪ sixthOrderSubarray₂₁ N₄ N₅ N₆ M₁ M₂ ∪
        sixthOrderSubarray₂₂ N₅ N₆ M₁ M₂ ∪ sixthOrderSubarray₂₃ N₆ M₁ M₂ := by rfl

/-- Maximum consecutive lag $M_{\max}^6 = \lfloor \frac{17}{2} M_1 M_2 \rfloor$ of the sixth-order
shifted array (`Coprime.tex:687`). -/
def sixthOrderMaxLag (M₁ M₂ : ℤ) : ℤ :=
  (17 * M₁ * M₂) / 2

theorem sixthOrderMaxLag_def (M₁ M₂ : ℤ) :
    sixthOrderMaxLag M₁ M₂ = (17 * M₁ * M₂) / 2 := by rfl

/-! ### Layering and minimal sensor spacing (`Coprime.tex` Sec. 7 & 8.2) -/

/-- Layering of two arrays $\mathbb{S}_1 \cup 2 \mu_1 \mathbb{S}_2$ (`Coprime.tex:792`). -/
def layerArray (μ₁ : ℤ) (S₁ S₂ : Set ℤ) : Set ℤ :=
  S₁ ∪ scaleInt (2 * μ₁) S₂

theorem layerArray_def (μ₁ : ℤ) (S₁ S₂ : Set ℤ) :
    layerArray μ₁ S₁ S₂ = S₁ ∪ scaleInt (2 * μ₁) S₂ := by rfl

@[simp]
theorem mem_layerArray_iff {μ₁ : ℤ} {S₁ S₂ : Set ℤ} {x : ℤ} :
    x ∈ layerArray μ₁ S₁ S₂ ↔ x ∈ S₁ ∨ ∃ β ∈ S₂, 2 * μ₁ * β = x := by
  simp [layerArray_def, mem_scaleInt_iff]

/-- Predicate asserting that every pair of distinct sensor locations in `S : Set ℤ` is separated
by at least `δ : ℕ` grid units. -/
def HasMinSpacing (S : Set ℤ) (δ : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (δ : ℤ) ≤ |x - y|

theorem hasMinSpacing_def (S : Set ℤ) (δ : ℕ) :
    HasMinSpacing S δ ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (δ : ℤ) ≤ |x - y| := by rfl

@[simp]
theorem hasMinSpacing_iff {S : Set ℤ} {δ : ℕ} :
    HasMinSpacing S δ ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (δ : ℤ) ≤ |x - y| := by rfl

/-! ### Complex waveform signal model (`Coprime.tex` Sec. 2.1–2.2) -/

/-- Multi-sinusoid complex signal $x(t) = \sum_{i=1}^D A_i e^{j(\omega_i t + \phi_i)}$ in
noiseless form (`Coprime.tex:154`). -/
noncomputable def complexSignal {D : ℕ} (A ω φ : Fin D → ℝ) (t : ℝ) : ℂ :=
  ∑ i : Fin D, (A i : ℂ) * Complex.exp (Complex.I * ((ω i * t + φ i : ℝ) : ℂ))

theorem complexSignal_def {D : ℕ} (A ω φ : Fin D → ℝ) (t : ℝ) :
    complexSignal A ω φ t =
      ∑ i : Fin D, (A i : ℂ) * Complex.exp (Complex.I * ((ω i * t + φ i : ℝ) : ℂ)) := by
  rfl

/-- Signal autocorrelation $R_x[k] = \sum_{i=1}^D A_i^2 e^{j \omega_i k}$ at integer lag `k`
(`Coprime.tex:178`). -/
noncomputable def autocorrelation {D : ℕ} (A ω : Fin D → ℝ) (k : ℤ) : ℂ :=
  ∑ i : Fin D, ((A i ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ))

theorem autocorrelation_def {D : ℕ} (A ω : Fin D → ℝ) (k : ℤ) :
    autocorrelation A ω k =
      ∑ i : Fin D, ((A i ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω i * (k : ℝ) : ℝ) : ℂ)) := by
  rfl

/-- Third-order empirical correlation average over `L` snapshots `l ∈ {1, ..., L}` at sampler
rates `M` and Diophantine coefficients `a, b` (`Coprime.tex:277, 288`). -/
noncomputable def thirdOrderCorrelationSum {D : ℕ} (A ω φ : Fin D → ℝ)
    (M a b : Fin 3 → ℤ) (k : ℤ) (L : ℕ) : ℂ :=
  (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
    complexSignal A ω φ (((M 0 : ℝ) * ((k * b 0 + (l : ℤ) * a 0 : ℤ) : ℝ))) *
      star (complexSignal A ω φ (((M 1 : ℝ) * ((-(k * b 1 + (l : ℤ) * a 1) : ℤ) : ℝ)))) *
      complexSignal A ω φ (((M 2 : ℝ) * ((k * b 2 + (l : ℤ) * a 2 : ℤ) : ℝ)))

theorem thirdOrderCorrelationSum_def {D : ℕ} (A ω φ : Fin D → ℝ)
    (M a b : Fin 3 → ℤ) (k : ℤ) (L : ℕ) :
    thirdOrderCorrelationSum A ω φ M a b k L =
      (1 / (L : ℂ)) * ∑ l ∈ Finset.Icc 1 L,
        complexSignal A ω φ (((M 0 : ℝ) * ((k * b 0 + (l : ℤ) * a 0 : ℤ) : ℝ))) *
          star (complexSignal A ω φ (((M 1 : ℝ) * ((-(k * b 1 + (l : ℤ) * a 1) : ℤ) : ℝ)))) *
          complexSignal A ω φ (((M 2 : ℝ) * ((k * b 2 + (l : ℤ) * a 2 : ℤ) : ℝ))) := by
  rfl

end Papers.arxiv_2108_10425
