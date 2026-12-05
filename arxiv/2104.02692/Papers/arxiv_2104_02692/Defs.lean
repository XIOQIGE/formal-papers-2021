module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "Exact
   Limit Theorems for Restricted Integer Partitions", arXiv:2104.02692,
   https://arxiv.org/abs/2104.02692. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Combinatorics.Partition.LogAsymptotic
public import PaperLib.Combinatorics.Partition.Restricted
public import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Extremal Block Set Constructions for Restricted Integer Partitions

This module defines the two sparse interval-block extremal sets constructed in
*Exact Limit Theorems for Restricted Integer Partitions* (`arXiv:2104.02692v1`) by Asaf Cohen and
Asaf Shapira, together with their defining recurrences, membership characterizations, and basic
monotonicity and disjointness properties.

## Main declarations

- **Doubly-exponential lower-density extremal set** (``):
  `Papers.arxiv_2104_02692.lowerExtremalScale`,
  `Papers.arxiv_2104_02692.lowerExtremalBlock`,
  `Papers.arxiv_2104_02692.lowerExtremalSet`, and basic API lemmas.
- **Tower-exponential upper-density extremal set** (``):
  `Papers.arxiv_2104_02692.upperExtremalScale`,
  `Papers.arxiv_2104_02692.upperExtremalBlock`,
  `Papers.arxiv_2104_02692.upperExtremalSet`, and basic API lemmas.

## Source correspondence

- `main.tex` (``, p. 9):
  `lowerExtremalScale`, `lowerExtremalBlock`, `lowerExtremalSet`.
- `main.tex` (``, p. 14):
  `upperExtremalScale`, `upperExtremalBlock`, `upperExtremalSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition

/-! ### 1. Doubly-Exponential Lower-Density Extremal Set -/

section LowerExtremalSet

/-- Scale sequence $f(0) = 1$, $f(i + 1) = n_0^{2^i}$ satisfying $f(i + 2) = f(i + 1)^2$. -/
@[expose] def lowerExtremalScale (n₀ : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => n₀ ^ (2 ^ i)

/-- At index $0$, `lowerExtremalScale n₀ 0 = 1`. -/
@[simp, grind =]
theorem lowerExtremalScale_zero (n₀ : ℕ) : lowerExtremalScale n₀ 0 = 1 := rfl

/-- Explicit power formula `lowerExtremalScale n₀ (i + 1) = n₀ ^ (2 ^ i)`. -/
theorem lowerExtremalScale_succ (n₀ i : ℕ) : lowerExtremalScale n₀ (i + 1) = n₀ ^ (2 ^ i) := rfl

/-- At index $1$, `lowerExtremalScale n₀ 1 = n₀`. -/
@[simp, grind =]
theorem lowerExtremalScale_one (n₀ : ℕ) : lowerExtremalScale n₀ 1 = n₀ := by
  simp [lowerExtremalScale_succ]

/-- Squaring recurrence `lowerExtremalScale n₀ (i + 2) = (lowerExtremalScale n₀ (i + 1)) ^ 2`. -/
@[simp, grind =]
theorem lowerExtremalScale_succ_succ (n₀ i : ℕ) :
    lowerExtremalScale n₀ (i + 2) = (lowerExtremalScale n₀ (i + 1)) ^ 2 := by
  rw [lowerExtremalScale_succ, lowerExtremalScale_succ, pow_succ, pow_mul]

/-- Every term of `lowerExtremalScale n₀` is positive when $0 < n_0$. -/
theorem lowerExtremalScale_pos {n₀ : ℕ} (hn₀ : 0 < n₀) (i : ℕ) :
    0 < lowerExtremalScale n₀ i := by
  cases i with
  | zero => simp
  | succ _ => exact Nat.pow_pos hn₀

/-- For every $i \in \mathbb{N}$, $n_0 \le \mathrm{lowerExtremalScale}(n_0, i + 1)$. -/
theorem le_lowerExtremalScale_succ (n₀ i : ℕ) :
    n₀ ≤ lowerExtremalScale n₀ (i + 1) := by
  rcases eq_or_ne n₀ 0 with rfl | hn₀
  · simp [lowerExtremalScale_succ]
  · exact (pow_one n₀).symm.le.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn₀)
      Nat.one_le_two_pow)

/-- For $n_0 \ge 2$, the scale sequence `lowerExtremalScale n₀` is strictly increasing. -/
theorem strictMono_lowerExtremalScale {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    StrictMono (lowerExtremalScale n₀) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  cases i with
  | zero => simp; omega
  | succ i =>
    have h2 : 2 ≤ lowerExtremalScale n₀ (i + 1) := hn₀.trans (le_lowerExtremalScale_succ n₀ i)
    rw [lowerExtremalScale_succ_succ]; nlinarith

/-- The $i$-th block $[f(i), \lfloor \alpha f(i + 1) \rfloor]$ of the lower-density extremal set. -/
noncomputable def lowerExtremalBlock (α : ℝ) (n₀ i : ℕ) : Set ℕ :=
  Set.Icc (lowerExtremalScale n₀ i) ⌊α * (lowerExtremalScale n₀ (i + 1) : ℝ)⌋₊

/-- Definitional expansion of `lowerExtremalBlock`. -/
theorem lowerExtremalBlock_def (α : ℝ) (n₀ i : ℕ) :
    lowerExtremalBlock α n₀ i =
      Set.Icc (lowerExtremalScale n₀ i) ⌊α * (lowerExtremalScale n₀ (i + 1) : ℝ)⌋₊ := by
  rw [lowerExtremalBlock]

/-- Membership characterization for `lowerExtremalBlock`. -/
@[simp, grind =]
theorem mem_lowerExtremalBlock_iff {α : ℝ} {n₀ i k : ℕ} :
    k ∈ lowerExtremalBlock α n₀ i ↔
      lowerExtremalScale n₀ i ≤ k ∧ k ≤ ⌊α * (lowerExtremalScale n₀ (i + 1) : ℝ)⌋₊ := by
  rw [lowerExtremalBlock_def]; rfl

/-- Union $A = \bigcup_{i \in \mathbb{N}} [f(i), \lfloor \alpha f(i + 1) \rfloor]$ attaining lower
asymptotic density $\alpha$ while having large restricted partition counts. -/
noncomputable def lowerExtremalSet (α : ℝ) (n₀ : ℕ) : Set ℕ :=
  ⋃ i : ℕ, lowerExtremalBlock α n₀ i

/-- Definitional expansion of `lowerExtremalSet` as a countable union of blocks. -/
theorem lowerExtremalSet_def (α : ℝ) (n₀ : ℕ) :
    lowerExtremalSet α n₀ = ⋃ i : ℕ, lowerExtremalBlock α n₀ i := by
  rw [lowerExtremalSet]

/-- Membership characterization for `lowerExtremalSet`. -/
@[simp, grind =]
theorem mem_lowerExtremalSet_iff {α : ℝ} {n₀ k : ℕ} :
    k ∈ lowerExtremalSet α n₀ ↔ ∃ i : ℕ, k ∈ lowerExtremalBlock α n₀ i := by
  rw [lowerExtremalSet_def]; exact Set.mem_iUnion

/-- Every individual block `lowerExtremalBlock α n₀ i` is contained in `lowerExtremalSet α n₀`. -/
theorem subset_lowerExtremalSet (α : ℝ) (n₀ i : ℕ) :
    lowerExtremalBlock α n₀ i ⊆ lowerExtremalSet α n₀ := by
  rw [lowerExtremalSet_def]; exact Set.subset_iUnion _ i

/-- Every element of `lowerExtremalSet α n₀` is positive when $0 < n_0$. -/
theorem pos_of_mem_lowerExtremalSet {α : ℝ} {n₀ k : ℕ} (hn₀ : 0 < n₀)
    (hk : k ∈ lowerExtremalSet α n₀) : 0 < k := by
  obtain ⟨i, hi⟩ := mem_lowerExtremalSet_iff.mp hk
  exact (lowerExtremalScale_pos hn₀ i).trans_le (mem_lowerExtremalBlock_iff.mp hi).1

/-- When $0 < \alpha$ and $1 / \alpha < n_0$, the integer $1$ belongs to `lowerExtremalSet α n₀`. -/
theorem one_mem_lowerExtremalSet {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α) (hn₀ : 1 / α < (n₀ : ℝ)) :
    1 ∈ lowerExtremalSet α n₀ := by
  refine subset_lowerExtremalSet α n₀ 0 (mem_lowerExtremalBlock_iff.mpr ⟨le_rfl, ?_⟩)
  rw [lowerExtremalScale_one, Nat.one_le_floor_iff]
  linarith [(div_lt_iff₀ hα0).mp hn₀]

/-- When $0 < \alpha$ and $1 / \alpha < n_0$,
$\{1\} \cup \mathrm{lowerExtremalBlock}(\alpha, n_0, i)$ is contained in `lowerExtremalSet α n₀`
for every $i \in \mathbb{N}$. -/
theorem insert_one_lowerExtremalBlock_subset {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α)
    (hn₀ : 1 / α < (n₀ : ℝ)) (i : ℕ) :
    insert 1 (lowerExtremalBlock α n₀ i) ⊆ lowerExtremalSet α n₀ :=
  Set.insert_subset (one_mem_lowerExtremalSet hα0 hn₀) (subset_lowerExtremalSet α n₀ i)

private lemma floor_mul_lowerExtremalScale_succ_lt {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn₀ : 2 ≤ n₀) (i : ℕ) :
    ⌊α * (lowerExtremalScale n₀ (i + 1) : ℝ)⌋₊ < lowerExtremalScale n₀ (i + 1) := by
  have hpos : (0 : ℝ) < lowerExtremalScale n₀ (i + 1) :=
    Nat.cast_pos.mpr (lowerExtremalScale_pos (by omega) (i + 1))
  have hlt : (⌊α * (lowerExtremalScale n₀ (i + 1) : ℝ)⌋₊ : ℝ) < lowerExtremalScale n₀ (i + 1) :=
    (Nat.floor_le (by positivity)).trans_lt (by nlinarith)
  exact_mod_cast hlt

/-- For $0 < \alpha < 1$ and $2 \le n_0$, $\{1\} \cup B_i$ and $B_{i + 1}$ are disjoint for every
$i \in \mathbb{N}$. -/
theorem disjoint_insert_one_lowerExtremalBlock_succ {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn₀ : 2 ≤ n₀) (i : ℕ) :
    Disjoint (insert 1 (lowerExtremalBlock α n₀ i)) (lowerExtremalBlock α n₀ (i + 1)) := by
  rw [Set.disjoint_left]
  intro k hk1 hk2
  have hge := (mem_lowerExtremalBlock_iff.mp hk2).1
  rcases Set.mem_insert_iff.mp hk1 with rfl | hk_block
  · have := hn₀.trans (le_lowerExtremalScale_succ n₀ i); omega
  · have := (mem_lowerExtremalBlock_iff.mp hk_block).2
    have := floor_mul_lowerExtremalScale_succ_lt hα0 hα1 hn₀ i; omega

end LowerExtremalSet

/-! ### 2. Tower-Exponential Upper-Density Extremal Set -/

section UpperExtremalSet

/-- Tower-exponential scale sequence $f(0) = \lceil 1 / \beta \rceil_+$,
$f(i + 1) = 2^{f(i)}$. -/
noncomputable def upperExtremalScale (β : ℝ) : ℕ → ℕ
  | 0 => ⌈1 / β⌉₊
  | i + 1 => 2 ^ upperExtremalScale β i

/-- At index $0$, `upperExtremalScale β 0 = ⌈1 / β⌉₊`. -/
@[simp, grind =]
theorem upperExtremalScale_zero (β : ℝ) : upperExtremalScale β 0 = ⌈1 / β⌉₊ := by
  simp [upperExtremalScale]

/-- Exponential recurrence `upperExtremalScale β (i + 1) = 2 ^ upperExtremalScale β i`. -/
@[simp, grind =]
theorem upperExtremalScale_succ (β : ℝ) (i : ℕ) :
    upperExtremalScale β (i + 1) = 2 ^ upperExtremalScale β i := by
  simp [upperExtremalScale]

/-- When $0 < \beta < 1$, the initial scale satisfies $2 \le \lceil 1 / \beta \rceil_+$. -/
theorem two_le_upperExtremalScale_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    2 ≤ upperExtremalScale β 0 :=
  Nat.succ_le_of_lt (Nat.one_lt_cast.mp
    ((one_lt_one_div hβ0 hβ1).trans_le (Nat.le_ceil (1 / β))))

/-- For every $\beta \in \mathbb{R}$, the scale sequence `upperExtremalScale β` is strictly
increasing. -/
theorem strictMono_upperExtremalScale (β : ℝ) : StrictMono (upperExtremalScale β) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [upperExtremalScale_succ]; exact Nat.lt_two_pow_self

/-- When $0 < \beta < 1$, every term `upperExtremalScale β i` satisfies $2 \le f(i)$. -/
theorem two_le_upperExtremalScale {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (i : ℕ) :
    2 ≤ upperExtremalScale β i :=
  (two_le_upperExtremalScale_zero hβ0 hβ1).trans
    ((strictMono_upperExtremalScale β).monotone (Nat.zero_le i))

/-- The $i$-th block $[\lceil (1 - \beta) f(i) + 1 \rceil_+, f(i)]$ of the upper-density extremal
set. -/
noncomputable def upperExtremalBlock (β : ℝ) (i : ℕ) : Set ℕ :=
  Set.Icc ⌈(1 - β) * (upperExtremalScale β i : ℝ) + 1⌉₊ (upperExtremalScale β i)

/-- Definitional expansion of `upperExtremalBlock`. -/
theorem upperExtremalBlock_def (β : ℝ) (i : ℕ) :
    upperExtremalBlock β i =
      Set.Icc ⌈(1 - β) * (upperExtremalScale β i : ℝ) + 1⌉₊ (upperExtremalScale β i) := by
  rw [upperExtremalBlock]

/-- Membership characterization for `upperExtremalBlock`. -/
@[simp, grind =]
theorem mem_upperExtremalBlock_iff {β : ℝ} {i k : ℕ} :
    k ∈ upperExtremalBlock β i ↔
      ⌈(1 - β) * (upperExtremalScale β i : ℝ) + 1⌉₊ ≤ k ∧ k ≤ upperExtremalScale β i := by
  rw [upperExtremalBlock_def]; rfl

/-- Union $A = \bigcup_{i \in \mathbb{N}} [\lceil (1 - \beta) f(i) + 1 \rceil_+, f(i)]$ attaining
upper natural density $\beta$ while having small restricted partition counts. -/
noncomputable def upperExtremalSet (β : ℝ) : Set ℕ :=
  ⋃ i : ℕ, upperExtremalBlock β i

/-- Definitional expansion of `upperExtremalSet` as a countable union of blocks. -/
theorem upperExtremalSet_def (β : ℝ) :
    upperExtremalSet β = ⋃ i : ℕ, upperExtremalBlock β i := by
  rw [upperExtremalSet]

/-- Membership characterization for `upperExtremalSet`. -/
@[simp, grind =]
theorem mem_upperExtremalSet_iff {β : ℝ} {k : ℕ} :
    k ∈ upperExtremalSet β ↔ ∃ i : ℕ, k ∈ upperExtremalBlock β i := by
  rw [upperExtremalSet_def]; exact Set.mem_iUnion

/-- Every individual block `upperExtremalBlock β i` is contained in `upperExtremalSet β`. -/
theorem subset_upperExtremalSet (β : ℝ) (i : ℕ) :
    upperExtremalBlock β i ⊆ upperExtremalSet β := by
  rw [upperExtremalSet_def]; exact Set.subset_iUnion _ i

/-- When $\beta < 1$, every element of `upperExtremalSet β` is positive. -/
theorem pos_of_mem_upperExtremalSet {β : ℝ} {k : ℕ} (hβ1 : β < 1)
    (hk : k ∈ upperExtremalSet β) : 0 < k := by
  obtain ⟨i, hi⟩ := mem_upperExtremalSet_iff.mp hk
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  exact (Nat.ceil_pos.mpr (by positivity)).trans_le (mem_upperExtremalBlock_iff.mp hi).1

end UpperExtremalSet

end Papers.arxiv_2104_02692
