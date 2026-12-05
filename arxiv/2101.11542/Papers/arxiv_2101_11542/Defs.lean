module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "On
   Erd\H{o}s's Method for Bounding the Partition Function", arXiv:2101.11542,
   https://arxiv.org/abs/2101.11542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.Restricted
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Residue-Class Summand Sets, Restricted Counts, and Double-Counting Recurrence

This module develops, under standard Lean axioms, the combinatorial foundations for bounding
restricted partition functions over residue-class summand sets following Cohen Antonir and Shapira
(`arXiv:2101.11542`). Using `Nat.Partition.restrictedCount` from
`PaperLib.Combinatorics.Partition.Restricted`, we define the residue-class sets $A(m, R)$,
$A^+(m, R)$, $A_r^+$, and $R^+ = R \setminus \{0\}$ together with explicit arithmetic progression
bijections, specialize the convolution decomposition and finite-part polynomial bound to these
residue-class sets, and prove the double-counting recurrence for $n \cdot p_S(n)$.

## Main declarations

* `Papers.arxiv_2101_11542.residueParts`, `Papers.arxiv_2101_11542.shiftedResidueParts`,
  `Papers.arxiv_2101_11542.shiftedSingleResidueParts`,
  `Papers.arxiv_2101_11542.nonzeroResidues`: the sets $A(m, R)$, $A^+(m, R)$, $A_r^+$, and
  $R^+ = R \setminus \{0\}$, together with the bijections `shiftedSingleResiduePartsEquiv` and
  `shiftedResiduePartsEquiv`.
* `Papers.arxiv_2101_11542.restrictedCount_shiftedResidueParts_one_zero`: Footnote 2 identity
  recovering the classical partition count $p(n)$ at $m = 1$, $R = \{0\}$.
* `Papers.arxiv_2101_11542.restrictedCount_nonzeroResidues_le`: the multiplicity bound
  $p_{R^+}(n') \le (n' + 1)^{|R|}$.
* `Papers.arxiv_2101_11542.restrictedCount_residueParts_eq_sum`: the convolution identity
  $p_A(n) = \sum_{n'=0}^n p_{R^+}(n') p_{A^+}(n - n')$.
* `Papers.arxiv_2101_11542.pos_restrictedCount_mul`: positivity $0 < p_S(k \cdot a)$ for a
  positive summand $a \in S$.
* `Papers.arxiv_2101_11542.partitionCountExact`,
  `Papers.arxiv_2101_11542.partitionCountAtLeast`: auxiliary counts $p_S(n, s, t)$ and
  $p_S'(n, s, t)$ of partitions of $n$ in $S$ with part $s$ occurring $= t$ or $\ge t$ times.
* `Papers.arxiv_2101_11542.mul_restrictedCount_eq_finsum` and
  `Papers.arxiv_2101_11542.mul_restrictedCount_eq_sum_filter`: the recurrence
  $n \cdot p_S(n) = \sum_{s \in S \cap [1, n]} s \sum_{1 \le k \le n / s} p_S(n - s k)$.

## Source correspondence

* Section 1 (`main.tex`, lines 152–176): definitions of $A(m, R)$, $A^+(m, R) = A \setminus R$,
  and $R^+ = R \setminus \{0\}$; Footnote 2 ($m = 1, R = \{0\}$ recovers $p(n)$,
  `restrictedCount_shiftedResidueParts_one_zero`); the bound $p_{R^+}(n') \le (n' + 1)^{|R|}$
  (`restrictedCount_nonzeroResidues_le`); and the decomposition
  $p_A(n) = \sum_{0 \le n' \le n} p_{R^+}(n') p_{A^+}(n - n')$
  (`restrictedCount_residueParts_eq_sum`).
* Section 2 (`main.tex`, lines 182–190 and 221–230): decomposition of $A^+(m, R)$ into
  arithmetic progressions $A_r^+ = \{r + m, r + 2m, \dots\}$ and double-counting proof of
  Equation (6) (``) via `partitionCountExact`, `partitionCountAtLeast`,
  `mul_restrictedCount_eq_finsum`, and `mul_restrictedCount_eq_sum_filter`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_11542

open scoped Finset

/-! ### Residue-class part sets and arithmetic progression bijections -/

/-- The set $A(m, R)$ of positive integers whose remainder modulo `m` belongs to `R`. -/
def residueParts (m : ℕ) (R : Finset ℕ) : Set ℕ :=
  {a : ℕ | 1 ≤ a ∧ a % m ∈ R}

/-- Definitional unfolding of `residueParts`. -/
theorem residueParts_def (m : ℕ) (R : Finset ℕ) :
    residueParts m R = {a : ℕ | 1 ≤ a ∧ a % m ∈ R} :=
  rfl

/-- Membership in `residueParts m R`. -/
@[simp, grind =]
theorem mem_residueParts {m : ℕ} {R : Finset ℕ} {a : ℕ} :
    a ∈ residueParts m R ↔ 1 ≤ a ∧ a % m ∈ R :=
  Iff.rfl

/-- Decidable membership in `residueParts m R`. -/
instance instDecidablePredMemResidueParts (m : ℕ) (R : Finset ℕ) :
    DecidablePred (· ∈ residueParts m R) :=
  fun a => inferInstanceAs (Decidable (1 ≤ a ∧ a % m ∈ R))

/-- Over an empty residue set, `residueParts` is empty. -/
@[simp]
theorem residueParts_empty (m : ℕ) : residueParts m ∅ = ∅ := by
  ext a
  simp

/-- The shifted residue-class set $A^+(m, R)$ of integers `a ≥ m` with `a % m ∈ R`. -/
def shiftedResidueParts (m : ℕ) (R : Finset ℕ) : Set ℕ :=
  {a : ℕ | m ≤ a ∧ a % m ∈ R}

/-- Definitional unfolding of `shiftedResidueParts`. -/
theorem shiftedResidueParts_def (m : ℕ) (R : Finset ℕ) :
    shiftedResidueParts m R = {a : ℕ | m ≤ a ∧ a % m ∈ R} :=
  rfl

/-- Membership in `shiftedResidueParts m R`. -/
@[simp, grind =]
theorem mem_shiftedResidueParts {m : ℕ} {R : Finset ℕ} {a : ℕ} :
    a ∈ shiftedResidueParts m R ↔ m ≤ a ∧ a % m ∈ R :=
  Iff.rfl

/-- Decidable membership in `shiftedResidueParts m R`. -/
instance instDecidablePredMemShiftedResidueParts (m : ℕ) (R : Finset ℕ) :
    DecidablePred (· ∈ shiftedResidueParts m R) :=
  fun a => inferInstanceAs (Decidable (m ≤ a ∧ a % m ∈ R))

/-- Over an empty residue set, `shiftedResidueParts` is empty. -/
@[simp]
theorem shiftedResidueParts_empty (m : ℕ) : shiftedResidueParts m ∅ = ∅ := by
  ext a
  simp

/-- For `1 ≤ m`, `shiftedResidueParts m R` is contained in `residueParts m R`. -/
theorem shiftedResidueParts_subset_residueParts {m : ℕ} (hm : 1 ≤ m) (R : Finset ℕ) :
    shiftedResidueParts m R ⊆ residueParts m R :=
  fun _ ha => ⟨hm.trans ha.1, ha.2⟩

/-- The single-residue arithmetic progression $A_r^+$ of integers `a ≥ m` with `a % m = r`. -/
def shiftedSingleResidueParts (m r : ℕ) : Set ℕ :=
  {a : ℕ | m ≤ a ∧ a % m = r}

/-- Definitional unfolding of `shiftedSingleResidueParts`. -/
theorem shiftedSingleResidueParts_def (m r : ℕ) :
    shiftedSingleResidueParts m r = {a : ℕ | m ≤ a ∧ a % m = r} :=
  rfl

/-- Membership in `shiftedSingleResidueParts m r`. -/
@[simp, grind =]
theorem mem_shiftedSingleResidueParts {m r a : ℕ} :
    a ∈ shiftedSingleResidueParts m r ↔ m ≤ a ∧ a % m = r :=
  Iff.rfl

/-- Decidable membership in `shiftedSingleResidueParts m r`. -/
instance instDecidablePredMemShiftedSingleResidueParts (m r : ℕ) :
    DecidablePred (· ∈ shiftedSingleResidueParts m r) :=
  fun a => inferInstanceAs (Decidable (m ≤ a ∧ a % m = r))

/-- `shiftedResidueParts` on a singleton `{r}` agrees with `shiftedSingleResidueParts m r`. -/
theorem shiftedResidueParts_singleton (m r : ℕ) :
    shiftedResidueParts m {r} = shiftedSingleResidueParts m r := by
  ext a
  simp

/-- `shiftedResidueParts m R` is the indexed union of `shiftedSingleResidueParts m r` over
`r ∈ R`. -/
theorem shiftedResidueParts_eq_biUnion (m : ℕ) (R : Finset ℕ) :
    shiftedResidueParts m R = ⋃ r ∈ (R : Set ℕ), shiftedSingleResidueParts m r := by
  ext a
  simp only [mem_shiftedResidueParts, Set.mem_iUnion, Finset.mem_coe,
    mem_shiftedSingleResidueParts, exists_prop]
  exact ⟨fun h => ⟨a % m, h.2, h.1, rfl⟩, fun ⟨r, hr, hma, hmod⟩ => ⟨hma, hmod ▸ hr⟩⟩

/-- Bijection between `ℕ` and the shifted residue class $A_r^+ = \{r + m, r + 2m, \dots\}$ for
`r < m`, sending `k` to `r + (k + 1) * m`. -/
def shiftedSingleResiduePartsEquiv {m r : ℕ} (hr : r < m) :
    ℕ ≃ shiftedSingleResidueParts m r where
  toFun k := ⟨r + (k + 1) * m, by
    rw [mem_shiftedSingleResidueParts]
    refine ⟨?_, ?_⟩
    · exact (Nat.le_mul_of_pos_left m (Nat.succ_pos k)).trans (Nat.le_add_left _ r)
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  invFun a := (a : ℕ) / m - 1
  left_inv k := by
    dsimp only
    have hm : 0 < m := Nat.zero_lt_of_lt hr
    rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add, Nat.add_sub_cancel]
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨hx1, hx2⟩ := mem_shiftedSingleResidueParts.mp hx
    apply Subtype.ext
    dsimp only
    have hm : 0 < m := Nat.zero_lt_of_lt hr
    have hdiv : 1 ≤ x / m := Nat.div_pos hx1 hm
    rw [← hx2, Nat.sub_add_cancel hdiv, Nat.mod_add_div']

/-- Coercion to `ℕ` of `shiftedSingleResiduePartsEquiv hr k`. -/
@[simp]
theorem shiftedSingleResiduePartsEquiv_apply_coe {m r : ℕ} (hr : r < m) (k : ℕ) :
    ((shiftedSingleResiduePartsEquiv hr k : shiftedSingleResidueParts m r) : ℕ) =
      r + (k + 1) * m :=
  rfl

/-- Inverse evaluation of `shiftedSingleResiduePartsEquiv hr`. -/
@[simp]
theorem shiftedSingleResiduePartsEquiv_symm_apply {m r : ℕ} (hr : r < m)
    (a : shiftedSingleResidueParts m r) :
    (shiftedSingleResiduePartsEquiv hr).symm a = (a : ℕ) / m - 1 :=
  rfl

/-- Bijection between `R × ℕ` and $A^+(m, R)$ for `R ⊆ Finset.range m`, sending `(r, k)` to
`r + (k + 1) * m`. -/
def shiftedResiduePartsEquiv {m : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.range m) :
    (R × ℕ) ≃ shiftedResidueParts m R where
  toFun rk := ⟨(rk.1 : ℕ) + (rk.2 + 1) * m, by
    rw [mem_shiftedResidueParts]
    have hr : (rk.1 : ℕ) < m := Finset.mem_range.mp (hR rk.1.2)
    refine ⟨(Nat.le_mul_of_pos_left m (Nat.succ_pos rk.2)).trans (Nat.le_add_left _ _), ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    exact rk.1.2⟩
  invFun a := (⟨(a : ℕ) % m, (mem_shiftedResidueParts.mp a.2).2⟩, (a : ℕ) / m - 1)
  left_inv rk := by
    have hr : (rk.1 : ℕ) < m := Finset.mem_range.mp (hR rk.1.2)
    have hm : 0 < m := Nat.zero_lt_of_lt hr
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · dsimp only
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add, Nat.add_sub_cancel]
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨hx1, hx2⟩ := mem_shiftedResidueParts.mp hx
    apply Subtype.ext
    dsimp only
    have hr : x % m < m := Finset.mem_range.mp (hR hx2)
    have hm : 0 < m := Nat.zero_lt_of_lt hr
    have hdiv : 1 ≤ x / m := Nat.div_pos hx1 hm
    rw [Nat.sub_add_cancel hdiv, Nat.mod_add_div']

/-- Coercion to `ℕ` of `shiftedResiduePartsEquiv hR rk`. -/
@[simp]
theorem shiftedResiduePartsEquiv_apply_coe {m : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.range m)
    (rk : R × ℕ) :
    ((shiftedResiduePartsEquiv hR rk : shiftedResidueParts m R) : ℕ) =
      (rk.1 : ℕ) + (rk.2 + 1) * m :=
  rfl

/-- First coordinate of the inverse of `shiftedResiduePartsEquiv hR`, coerced to `ℕ`. -/
@[simp]
theorem shiftedResiduePartsEquiv_symm_apply_fst_coe {m : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.range m) (a : shiftedResidueParts m R) :
    (((shiftedResiduePartsEquiv hR).symm a).1 : ℕ) = (a : ℕ) % m :=
  rfl

/-- Second coordinate of the inverse of `shiftedResiduePartsEquiv hR`. -/
@[simp]
theorem shiftedResiduePartsEquiv_symm_apply_snd {m : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.range m) (a : shiftedResidueParts m R) :
    ((shiftedResiduePartsEquiv hR).symm a).2 = (a : ℕ) / m - 1 :=
  rfl

/-- The finite set $R^+ = R \setminus \{0\}$ of nonzero residues in `R`. -/
def nonzeroResidues (R : Finset ℕ) : Finset ℕ :=
  R.erase 0

/-- Definitional unfolding of `nonzeroResidues`. -/
theorem nonzeroResidues_def (R : Finset ℕ) : nonzeroResidues R = R.erase 0 :=
  rfl

/-- Membership in `nonzeroResidues R`. -/
@[simp, grind =]
theorem mem_nonzeroResidues {R : Finset ℕ} {r : ℕ} :
    r ∈ nonzeroResidues R ↔ r ≠ 0 ∧ r ∈ R :=
  Finset.mem_erase

/-- Set coercion of `nonzeroResidues R` equals `(R : Set ℕ) \ {0}`. -/
theorem coe_nonzeroResidues_eq_diff_zero (R : Finset ℕ) :
    ((nonzeroResidues R : Finset ℕ) : Set ℕ) = (R : Set ℕ) \ {0} := by
  rw [nonzeroResidues_def, Finset.coe_erase]

/-- `nonzeroResidues R` has cardinality at most `R.card`. -/
theorem card_nonzeroResidues_le (R : Finset ℕ) : (nonzeroResidues R).card ≤ R.card :=
  Finset.card_erase_le

/-- For `R ⊆ {0, …, m - 1}`, the shifted residue set $A^+(m, R)$ equals $A(m, R) \setminus R$. -/
theorem shiftedResidueParts_eq_diff {m : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.range m) :
    shiftedResidueParts m R = residueParts m R \ (R : Set ℕ) := by
  ext a
  simp only [mem_shiftedResidueParts, Set.mem_sdiff, mem_residueParts, Finset.mem_coe]
  refine ⟨fun ⟨hma, hmod⟩ => ?_, fun ⟨⟨_, hmod⟩, haR⟩ => ?_⟩
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr <|
      Nat.ne_of_gt (Nat.zero_lt_of_lt (Finset.mem_range.mp (hR hmod)))
    exact ⟨⟨hm.trans hma, hmod⟩, fun haR => Nat.not_lt.mpr hma (Finset.mem_range.mp (hR haR))⟩
  · refine ⟨?_, hmod⟩
    by_contra! hlt
    exact haR (Nat.mod_eq_of_lt hlt ▸ hmod)

/-- For `R ⊆ {0, …, m - 1}`, `nonzeroResidues R` and `shiftedResidueParts m R` are disjoint. -/
theorem disjoint_nonzeroResidues_shiftedResidueParts {m : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Finset.range m) :
    Disjoint (nonzeroResidues R : Set ℕ) (shiftedResidueParts m R) := by
  rw [Set.disjoint_left]
  intro a ha ha'
  have halt : a < m := Finset.mem_range.mp (hR (mem_nonzeroResidues.mp ha).2)
  exact Nat.not_le.mpr halt ha'.1

/-- For `R ⊆ {0, …, m - 1}`, $A(m, R) = R^+ \cup A^+(m, R)$. -/
theorem residueParts_eq_union {m : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.range m) :
    residueParts m R = (nonzeroResidues R : Set ℕ) ∪ shiftedResidueParts m R := by
  ext a
  simp only [mem_residueParts, Set.mem_union, Finset.mem_coe, mem_nonzeroResidues,
    mem_shiftedResidueParts]
  refine ⟨fun ⟨ha1, hmod⟩ => ?_, fun h => ?_⟩
  · by_cases hlt : a < m
    · exact Or.inl ⟨Nat.ne_of_gt ha1, Nat.mod_eq_of_lt hlt ▸ hmod⟩
    · exact Or.inr ⟨Nat.le_of_not_lt hlt, hmod⟩
  · rcases h with ⟨hne, haR⟩ | ⟨hma, hmod⟩
    · have hlt : a < m := Finset.mem_range.mp (hR haR)
      exact ⟨Nat.one_le_iff_ne_zero.mpr hne, (Nat.mod_eq_of_lt hlt).symm ▸ haR⟩
    · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr <|
        Nat.ne_of_gt (Nat.zero_lt_of_lt (Finset.mem_range.mp (hR hmod)))
      exact ⟨hm.trans hma, hmod⟩

/-- When `m = 1` and `R = {0}`, `shiftedResidueParts 1 {0}` is the set of all positive integers. -/
theorem shiftedResidueParts_one_zero : shiftedResidueParts 1 {0} = {a : ℕ | 1 ≤ a} := by
  ext a
  simp [Nat.mod_one]

/-- When `m = 1` and `R = {0}`, `Nat.Partition.restrictedCount (shiftedResidueParts 1 {0}) n`
equals the classical unrestricted partition count `Fintype.card n.Partition`. -/
theorem restrictedCount_shiftedResidueParts_one_zero (n : ℕ) :
    Nat.Partition.restrictedCount (shiftedResidueParts 1 {0}) n = Fintype.card n.Partition := by
  have hset : shiftedResidueParts 1 {0} = (Set.univ : Set ℕ) \ {0} := by
    rw [shiftedResidueParts_one_zero]
    ext a
    simp [Nat.one_le_iff_ne_zero]
  rw [hset, Nat.Partition.restrictedCount_diff_zero, Nat.Partition.restrictedCount_univ]

/-- Upper bound $p_{R^+}(n') \le (n' + 1)^{|R|}$ on partitions with summands in $R^+$. -/
theorem restrictedCount_nonzeroResidues_le (R : Finset ℕ) (n' : ℕ) :
    Nat.Partition.restrictedCount (nonzeroResidues R : Set ℕ) n' ≤ (n' + 1) ^ R.card :=
  (Nat.Partition.restrictedCount_finset_le_pow (nonzeroResidues R) n').trans
    (Nat.pow_le_pow_right (Nat.succ_pos n') (card_nonzeroResidues_le R))

/-- Convolution decomposition $p_A(n) = \sum_{n'=0}^n p_{R^+}(n') p_{A^+}(n - n')$ for
`R ⊆ Finset.range m`. -/
theorem restrictedCount_residueParts_eq_sum {m : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.range m)
    (n : ℕ) :
    Nat.Partition.restrictedCount (residueParts m R) n =
      ∑ n' ∈ Finset.range (n + 1),
        Nat.Partition.restrictedCount (nonzeroResidues R : Set ℕ) n' *
          Nat.Partition.restrictedCount (shiftedResidueParts m R) (n - n') := by
  have hdisj :
      Disjoint ((nonzeroResidues R : Set ℕ) \ {0}) (shiftedResidueParts m R \ {0}) :=
    (disjoint_nonzeroResidues_shiftedResidueParts hR).mono Set.sdiff_subset Set.sdiff_subset
  rw [residueParts_eq_union hR, Nat.Partition.restrictedCount_union_eq_sum hdisj n]

/-- Any multiple `k * a` of a positive element `a ∈ S` admits at least one partition in `S`,
given by repeating `a` `k` times. -/
theorem pos_restrictedCount_mul {S : Set ℕ} {a : ℕ} (ha1 : 1 ≤ a) (haS : a ∈ S) (k : ℕ) :
    0 < Nat.Partition.restrictedCount S (k * a) := by
  have h1 : 0 < Nat.Partition.restrictedCount ({a} : Set ℕ) (k * a) := by
    rw [Nat.Partition.restrictedCount_singleton ha1 (k * a)]
    simp [dvd_mul_left]
  exact h1.trans_le (Nat.Partition.restrictedCount_mono (Set.singleton_subset_iff.mpr haS) (k * a))

/-! ### Double-counting recurrence for restricted partitions -/

/-- The number $p_S(n, s, t)$ of partitions of `n` with summands in `S` in which `s` occurs
exactly `t` times. -/
noncomputable def partitionCountExact (S : Set ℕ) (n s t : ℕ) : ℕ :=
  Nat.card {p : n.Partition // (∀ a ∈ p.parts, a ∈ S) ∧ p.parts.count s = t}

/-- Definitional unfolding of `partitionCountExact`. -/
theorem partitionCountExact_def (S : Set ℕ) (n s t : ℕ) :
    partitionCountExact S n s t =
      Nat.card {p : n.Partition // (∀ a ∈ p.parts, a ∈ S) ∧ p.parts.count s = t} :=
  rfl

/-- The number $p_S'(n, s, t)$ of partitions of `n` with summands in `S` in which `s` occurs
at least `t` times. -/
noncomputable def partitionCountAtLeast (S : Set ℕ) (n s t : ℕ) : ℕ :=
  Nat.card {p : n.Partition // (∀ a ∈ p.parts, a ∈ S) ∧ t ≤ p.parts.count s}

/-- Definitional unfolding of `partitionCountAtLeast`. -/
theorem partitionCountAtLeast_def (S : Set ℕ) (n s t : ℕ) :
    partitionCountAtLeast S n s t =
      Nat.card {p : n.Partition // (∀ a ∈ p.parts, a ∈ S) ∧ t ≤ p.parts.count s} :=
  rfl

private theorem partitionCountExact_eq_card_filter (S : Set ℕ) [DecidablePred (· ∈ S)]
    (n s t : ℕ) :
    partitionCountExact S n s t =
      #((Nat.Partition.restricted n (· ∈ S)).filter fun p => p.parts.count s = t) := by
  set F := (Nat.Partition.restricted n (· ∈ S)).filter fun p => p.parts.count s = t
  have hcoe : (F : Set n.Partition) =
      {p : n.Partition | (∀ a ∈ p.parts, a ∈ S) ∧ p.parts.count s = t} := by
    ext p
    simp [F, Nat.Partition.restricted]
  rw [partitionCountExact_def, ← Set.coe_ofPred, ← hcoe, Nat.card_eq_fintype_card]
  simp

private theorem partitionCountAtLeast_eq_card_filter (S : Set ℕ) [DecidablePred (· ∈ S)]
    (n s t : ℕ) :
    partitionCountAtLeast S n s t =
      #((Nat.Partition.restricted n (· ∈ S)).filter fun p => t ≤ p.parts.count s) := by
  set F := (Nat.Partition.restricted n (· ∈ S)).filter fun p => t ≤ p.parts.count s
  have hcoe : (F : Set n.Partition) =
      {p : n.Partition | (∀ a ∈ p.parts, a ∈ S) ∧ t ≤ p.parts.count s} := by
    ext p
    simp [F, Nat.Partition.restricted]
  rw [partitionCountAtLeast_def, ← Set.coe_ofPred, ← hcoe, Nat.card_eq_fintype_card]
  simp

private theorem sum_count_restricted_eq (S : Set ℕ) [DecidablePred (· ∈ S)] {n s m : ℕ}
    (hm : ∀ p ∈ Nat.Partition.restricted n (· ∈ S), p.parts.count s ≤ m) :
    ∑ p ∈ Nat.Partition.restricted n (· ∈ S), p.parts.count s =
      ∑ t ∈ Finset.Icc 1 m, t * partitionCountExact S n s t := by
  let P := Nat.Partition.restricted n (· ∈ S)
  have hmaps : ∀ p ∈ P, p.parts.count s ∈ Finset.range (m + 1) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hm p hp))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := fun t ht =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [partitionCountExact_eq_card_filter]
    calc
      ∑ p ∈ P with p.parts.count s = t, p.parts.count s
        = ∑ p ∈ P with p.parts.count s = t, t :=
          Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
      _ = t * #(P.filter fun p => p.parts.count s = t) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro t ht hnot
    have ht0 : t = 0 := by
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Icc, not_and_or] at hnot
      omega
    subst ht0
    exact Finset.sum_eq_zero fun p hp => (Finset.mem_filter.mp hp).2

/-- Double-counting decomposition of `n * p_S(n)` by part size `s` and exact multiplicity `t`. -/
theorem mul_restrictedCount_eq_finsum_exact (S : Set ℕ) (n : ℕ) :
    n * Nat.Partition.restrictedCount S n =
      ∑ᶠ s ∈ S ∩ Set.Icc 1 n, s * ∑ t ∈ Finset.Icc 1 n, t * partitionCountExact S n s t := by
  classical
  let P := Nat.Partition.restricted n (· ∈ S)
  let A := (Finset.Icc 1 n).filter (· ∈ S)
  have hset : S ∩ Set.Icc 1 n = (A : Set ℕ) := by
    ext s
    simp only [A, Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc, and_comm]
  rw [hset, finsum_mem_coe_finset, Nat.Partition.restrictedCount_eq_card_restricted,
    Fintype.card_coe]
  have hp_sum : ∀ p ∈ P, n = ∑ s ∈ A, s * p.parts.count s := by
    intro p hp
    simp only [P, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hsub : p.parts.toFinset ⊆ A := by
      intro s hs
      rw [Multiset.mem_toFinset] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos hs, p.le_of_mem_parts hs⟩,
        hp s hs⟩
    refine p.parts_sum.symm.trans ?_
    rw [Finset.sum_multiset_count]
    refine (Finset.sum_congr rfl fun s _ => mul_comm _ _).trans ?_
    refine Finset.sum_subset hsub fun s _ hsnot => ?_
    rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hsnot), mul_zero]
  calc
    n * #P = ∑ p ∈ P, n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ p ∈ P, ∑ s ∈ A, s * p.parts.count s := Finset.sum_congr rfl hp_sum
    _ = ∑ s ∈ A, ∑ p ∈ P, s * p.parts.count s := Finset.sum_comm
    _ = ∑ s ∈ A, s * ∑ p ∈ P, p.parts.count s := by
        refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ s ∈ A, s * ∑ t ∈ Finset.Icc 1 n, t * partitionCountExact S n s t := by
        refine Finset.sum_congr rfl fun s _ => congrArg (s * ·) <|
          sum_count_restricted_eq S fun p _ =>
            (Multiset.count_le_card s p.parts).trans p.card_parts_le

/-- Re-indexing the multiplicity sum $\sum_{t=1}^n t \cdot p_S(n, s, t)$ as the tail sum
$\sum_{k=1}^{\lfloor n / s \rfloor} p_S'(n, s, k)$. -/
theorem sum_mul_partitionCountExact_eq_sum_atLeast (S : Set ℕ) {n s : ℕ} (hs1 : 1 ≤ s)
    (hsn : s ≤ n) :
    ∑ t ∈ Finset.Icc 1 n, t * partitionCountExact S n s t =
      ∑ k ∈ Finset.Icc 1 (n / s), partitionCountAtLeast S n s k := by
  classical
  let P := Nat.Partition.restricted n (· ∈ S)
  have hcount_le : ∀ p : n.Partition, p.parts.count s ≤ n / s := by
    intro p
    rw [Nat.le_div_iff_mul_le hs1]
    obtain ⟨q, hq⟩ := Multiset.le_iff_exists_add.mp
      (Multiset.le_count_iff_replicate_le.mp (le_rfl : p.parts.count s ≤ p.parts.count s))
    have hsum := congrArg Multiset.sum hq
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
    omega
  have hsub_top : Finset.Icc 1 (n / s) ⊆ Finset.Icc 1 n :=
    (Finset.Icc_subset_Icc_iff (Nat.div_pos hsn hs1)).mpr ⟨le_rfl, Nat.div_le_self n s⟩
  rw [← Finset.sum_subset hsub_top]
  · rw [← sum_count_restricted_eq S (fun p _ => hcount_le p)]
    symm
    simp_rw [partitionCountAtLeast_eq_card_filter, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 (n / s)).filter (fun k => k ≤ p.parts.count s) =
        Finset.Icc 1 (p.parts.count s) := by
      ext k
      have hple := hcount_le p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]
  · intro t ht hnot
    have htgt : n / s < t := by
      rw [Finset.mem_Icc] at ht hnot
      omega
    rw [partitionCountExact_eq_card_filter]
    have hempty : (P.filter fun p => p.parts.count s = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hpt
      exact absurd (hpt ▸ hcount_le p) (not_le.mpr htgt)
    change t * #(P.filter fun p => p.parts.count s = t) = 0
    rw [hempty, Finset.card_empty, mul_zero]

private def removeOnePartEquiv {S : Set ℕ} {n s m : ℕ} (hs : s ∈ S) (hs1 : 1 ≤ s)
    (hsn : s ≤ n) :
    {p : n.Partition // (∀ a ∈ p.parts, a ∈ S) ∧ m + 1 ≤ p.parts.count s} ≃
      {q : (n - s).Partition // (∀ a ∈ q.parts, a ∈ S) ∧ m ≤ q.parts.count s} where
  toFun p := by
    have hmem : s ∈ p.1.parts := Multiset.count_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos m) p.2.2)
    refine ⟨⟨p.1.parts.erase s, fun ha => p.1.parts_pos (Multiset.mem_of_mem_erase ha), ?_⟩,
      fun a ha => p.2.1 a (Multiset.mem_of_mem_erase ha), ?_⟩
    · have hsum : s + (p.1.parts.erase s).sum = n := by
        simpa [p.1.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hmem)
      omega
    · dsimp only
      rw [Multiset.count_erase_self]
      exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) p.2.2)
  invFun q :=
    ⟨⟨s ::ₘ q.1.parts,
      fun ha => by
        rcases Multiset.mem_cons.mp ha with rfl | hq
        · exact hs1
        · exact q.1.parts_pos hq,
      by simp [q.1.parts_sum, Nat.add_sub_of_le hsn]⟩,
      fun a ha => by
        rcases Multiset.mem_cons.mp ha with rfl | hq
        · exact hs
        · exact q.2.1 a hq,
      by
        dsimp only
        rw [Multiset.count_cons_self]
        exact Nat.add_le_add_right q.2.2 1⟩
  left_inv p :=
    Subtype.ext (Nat.Partition.ext (Multiset.cons_erase
      (Multiset.count_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos m) p.2.2))))
  right_inv q :=
    Subtype.ext (Nat.Partition.ext (Multiset.erase_cons_head s q.1.parts))

/-- Removing `k` copies of `s ∈ S` identifies partitions of `n` in `S` containing `s` at least `k`
times with partitions of `n - s * k` in `S`. -/
theorem partitionCountAtLeast_eq_restrictedCount_sub {S : Set ℕ} {n s k : ℕ}
    (hs : s ∈ S) (hs1 : 1 ≤ s) (hk1 : 1 ≤ k) (hkn : k ≤ n / s) :
    partitionCountAtLeast S n s k = Nat.Partition.restrictedCount S (n - s * k) := by
  induction k, hk1 using Nat.le_induction generalizing n with
  | base =>
    have hsn : s ≤ n := by
      have hmul := (Nat.le_div_iff_mul_le hs1).mp hkn
      omega
    rw [partitionCountAtLeast_def, Nat.Partition.restrictedCount_def, Set.ncard_def, Nat.mul_one]
    refine Nat.card_congr ((removeOnePartEquiv (m := 0) hs hs1 hsn).trans ?_)
    exact
      { toFun := fun q => ⟨q.1, q.2.1⟩
        invFun := fun q => ⟨q.1, q.2, Nat.zero_le _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  | succ k _ ih =>
    have hmul : (k + 1) * s ≤ n := (Nat.le_div_iff_mul_le hs1).mp hkn
    rw [Nat.succ_mul] at hmul
    have hsn : s ≤ n := by omega
    have hkn' : k ≤ (n - s) / s := by
      rw [Nat.le_div_iff_mul_le hs1]
      omega
    have hstep : partitionCountAtLeast S n s (k + 1) =
        partitionCountAtLeast S (n - s) s k :=
      Nat.card_congr (removeOnePartEquiv hs hs1 hsn)
    have hsub : n - s - s * k = n - s * (k + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [hstep, ih hkn', hsub]

/-- Double-counting recurrence $n \cdot p_S(n) = \sum_{s \in S \cap [1, n]} s \sum_{k=1}^{n / s}
p_S(n - s k)$ expressed with `finsum`. -/
theorem mul_restrictedCount_eq_finsum (S : Set ℕ) (n : ℕ) :
    n * Nat.Partition.restrictedCount S n =
      ∑ᶠ s ∈ S ∩ Set.Icc 1 n,
        s * ∑ k ∈ Finset.Icc 1 (n / s), Nat.Partition.restrictedCount S (n - s * k) := by
  rw [mul_restrictedCount_eq_finsum_exact]
  refine finsum_mem_congr rfl fun s hs => ?_
  rcases hs with ⟨hsS, hs1, hsn⟩
  rw [sum_mul_partitionCountExact_eq_sum_atLeast S hs1 hsn]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact partitionCountAtLeast_eq_restrictedCount_sub hsS hs1 hk.1 hk.2

/-- Double-counting recurrence $n \cdot p_S(n) = \sum_{s \in [1, n], s \in S} s \sum_{k=1}^{n / s}
p_S(n - s k)$ expressed as a filtered `Finset` sum when membership in `S` is decidable. -/
theorem mul_restrictedCount_eq_sum_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (n : ℕ) :
    n * Nat.Partition.restrictedCount S n =
      ∑ s ∈ (Finset.Icc 1 n).filter (· ∈ S),
        s * ∑ k ∈ Finset.Icc 1 (n / s), Nat.Partition.restrictedCount S (n - s * k) := by
  have hset : S ∩ Set.Icc 1 n = (((Finset.Icc 1 n).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      and_comm]
  rw [mul_restrictedCount_eq_finsum, hset, finsum_mem_coe_finset]

end Papers.arxiv_2101_11542
